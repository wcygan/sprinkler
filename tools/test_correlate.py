#!/usr/bin/env python3
"""Unit tests for tools/correlate.py attribution hardening and offline reconciliation."""

from __future__ import annotations

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import correlate  # noqa: E402


def _make_tx_records(
    session_id: int,
    seqs: list[int],
    *,
    base_ns: int = 1_765_300_000_000_000_000,
    interval_ns: int = 2_500_000,
    late_by_seq: dict[int, int] | None = None,
) -> list[dict]:
    late_map = late_by_seq or {}
    out = []
    for seq in seqs:
        sched = base_ns + seq * interval_ns
        late_us = late_map.get(seq, 20)
        out.append(
            {
                "seq": seq,
                "session_id": session_id,
                "scheduled_unix_ns": sched,
                "actual_unix_ns": sched + late_us * 1_000,
                "send_late_us": late_us,
                "payload_bytes": 41,
                "dscp": 8,
            }
        )
    return out


class TestClassifyEventMirror(unittest.TestCase):
    def setUp(self) -> None:
        self.th = dict(
            tx_late_threshold_us=2_500,
            rx_gap_threshold_us=5_000,
            vm_queue_threshold_us=2_500,
        )

    def _clean_kwargs(self) -> dict:
        return dict(
            send_late_us=20,
            rx_delta_us=2_500,
            rx_queue_delay_us=50,
            missing_seq=0,
            recovered_seq=0,
            rx_socket_drops=0,
            rx_clock_step=False,
            tx_matched=True,
            verified_wire_timing=False,
            **self.th,
        )

    def test_all_ten_classes_and_disjoint_partition(self) -> None:
        base = self._clean_kwargs()
        cases = [
            ("Clean", {}),
            ("RxSocketDrop", dict(rx_socket_drops=1, rx_clock_step=True, send_late_us=9_000, missing_seq=2)),
            ("ClockStep", dict(rx_clock_step=True, send_late_us=9_000, rx_queue_delay_us=9_000, missing_seq=2)),
            ("LateTx", dict(send_late_us=9_000, rx_queue_delay_us=9_000, missing_seq=2, verified_wire_timing=True)),
            ("VmReadDelay", dict(rx_queue_delay_us=9_000, missing_seq=2, verified_wire_timing=True)),
            ("UnmatchedTx", dict(tx_matched=False, rx_delta_us=50_000, verified_wire_timing=True)),
            ("WireLossH4", dict(missing_seq=2, recovered_seq=1, rx_delta_us=50_000, verified_wire_timing=True)),
            ("RecoveredReorder", dict(recovered_seq=1, rx_delta_us=50_000, verified_wire_timing=False)),
            ("WireBurstH3", dict(rx_delta_us=50_000, verified_wire_timing=True)),
            ("UnverifiedRxGap", dict(rx_delta_us=50_000, verified_wire_timing=False)),
        ]
        seen = set()
        for expected, overrides in cases:
            kw = dict(base)
            kw.update(overrides)
            got = correlate.classify_event(**kw)
            self.assertEqual(got, expected, f"overrides={overrides}")
            seen.add(got)

        self.assertEqual(seen, set(correlate.ATTRIBUTION_CLASSES))
        self.assertEqual(len(correlate.ATTRIBUTION_CLASSES), 10)

        for cls in correlate.ATTRIBUTION_CLASSES:
            flags = (
                int(correlate.is_wire_attributed(cls))
                + int(correlate.is_host_attributed(cls))
                + int(correlate.is_indeterminate(cls))
            )
            if cls == "Clean":
                self.assertEqual(flags, 0)
            else:
                self.assertEqual(flags, 1, f"class {cls} broke disjoint partition")

    def test_unmatched_tx_never_triggers_late_tx_or_wire_classes(self) -> None:
        base = self._clean_kwargs()
        # Even with high send_late_us, unmatched TX cannot claim LateTx or WireLossH4.
        cls = correlate.classify_event(
            **{
                **base,
                "tx_matched": False,
                "send_late_us": 50_000,
                "missing_seq": 2,
                "rx_delta_us": 50_000,
                "verified_wire_timing": True,
            }
        )
        self.assertEqual(cls, "UnmatchedTx")

        # VmReadDelay still beats UnmatchedTx because RX host stall is observed locally.
        cls_vm = correlate.classify_event(
            **{
                **base,
                "tx_matched": False,
                "rx_queue_delay_us": 10_000,
                "rx_delta_us": 50_000,
            }
        )
        self.assertEqual(cls_vm, "VmReadDelay")

        # Recovered hole with verified compressed burst -> WireBurstH3; with small delta -> RecoveredReorder.
        cls_burst = correlate.classify_event(
            **{
                **base,
                "recovered_seq": 1,
                "rx_delta_us": 20_000,
                "verified_wire_timing": True,
            }
        )
        self.assertEqual(cls_burst, "WireBurstH3")

        cls_small = correlate.classify_event(
            **{
                **base,
                "recovered_seq": 1,
                "rx_delta_us": 2_500,
                "verified_wire_timing": True,
            }
        )
        self.assertEqual(cls_small, "RecoveredReorder")


class TestAdversarialRepros(unittest.TestCase):
    def setUp(self) -> None:
        self.sid = 101
        self.base_ns = 1_765_300_000_000_000_000
        self.interval_ns = 2_500_000

    def test_repro1_clock_step_never_becomes_wire_burst_or_zero_loss_hold(self) -> None:
        tx_records = _make_tx_records(self.sid, list(range(20)), base_ns=self.base_ns)
        ev_ns = self.base_ns + 10 * self.interval_ns
        rx_records = [
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 10,
                "unix_ns": ev_ns,
                "userspace_rx_unix_ns": ev_ns,
                "rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 1_000.0,
                "rx_socket_drops": 0,
                "attribution": "clock_step",
                "utc": "2026-12-08T12:00:00.025000000Z",
            }
        ]
        stalls = [{"start_ns": ev_ns - 5_000_000, "end_ns": ev_ns + 5_000_000, "peak_ms": 50.0}]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_counts"]["ClockStep"], 1)
        self.assertEqual(seq_res["attribution_counts"]["WireBurstH3"], 0)
        self.assertEqual(seq_res["attribution_counts"]["UnverifiedRxGap"], 0)
        self.assertTrue(seq_res["events"][0]["rx_clock_step"])
        self.assertFalse(seq_res["events"][0]["verified_wire_timing"])

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 250.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["clock_step"], 1)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["zero_loss_network_hold"], 0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["unverified_rx_gap"], 0)
        self.assertEqual(utc_res["stall_classifications"]["clock_step_artifact"], 1)
        self.assertEqual(utc_res["stall_classifications"]["zero_loss_hold_or_burst"], 0)
        self.assertEqual(utc_res["stalls"][0]["classification"], "clock_step_artifact")

    def test_repro1_backward_dequeue_timestamps_detect_clock_step_without_label(self) -> None:
        tx_records = _make_tx_records(self.sid, list(range(20)), base_ns=self.base_ns)
        ev_ns = self.base_ns + 10 * self.interval_ns
        rx_records = [
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 10,
                "unix_ns": ev_ns,
                "userspace_rx_unix_ns": ev_ns,
                "kernel_rx_unix_ns": ev_ns + 5_000_000,  # backward dequeue!
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            }
        ]
        stalls = [{"start_ns": ev_ns, "end_ns": ev_ns + 10_000_000, "peak_ms": 50.0}]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_counts"]["ClockStep"], 1)
        self.assertEqual(seq_res["attribution_counts"]["WireBurstH3"], 0)

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 250.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["clock_step"], 1)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["zero_loss_network_hold"], 0)
        self.assertEqual(utc_res["stalls"][0]["classification"], "clock_step_artifact")

    def test_repro2_bare_app_rx_gap_without_kernel_or_burst_is_unverified(self) -> None:
        tx_records = _make_tx_records(self.sid, list(range(20)), base_ns=self.base_ns)
        ev_ns = self.base_ns + 10 * self.interval_ns
        rx_records = [
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 10,
                "unix_ns": ev_ns,
                "userspace_rx_unix_ns": ev_ns,
                "rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 1_000.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
            {
                # Kernel saw normal 2.5 ms inter-arrival while userspace saw 50 ms -> unverified!
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 11,
                "unix_ns": ev_ns + 50_000_000,
                "userspace_rx_unix_ns": ev_ns + 50_000_000,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 2_500.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 1_000.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
        ]
        stalls = [{"start_ns": ev_ns, "end_ns": ev_ns + 10_000_000, "peak_ms": 50.0}]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_counts"]["UnverifiedRxGap"], 2)
        self.assertEqual(seq_res["attribution_counts"]["WireBurstH3"], 0)
        self.assertFalse(seq_res["events"][0]["verified_wire_timing"])
        self.assertFalse(seq_res["events"][1]["verified_wire_timing"])

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 250.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["unverified_rx_gap"], 2)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["zero_loss_network_hold"], 0)
        self.assertEqual(utc_res["stall_classifications"]["unverified_rx_gap"], 1)
        self.assertEqual(utc_res["stall_classifications"]["zero_loss_hold_or_burst"], 0)

    def test_repro3_unmatched_tx_blocks_wire_burst_and_wire_loss(self) -> None:
        # TX log only has seq 0..4 in session 101; RX reports anomalies on seq 50..55 and wrong session 202.
        tx_records = _make_tx_records(self.sid, list(range(5)), base_ns=self.base_ns)
        ev_ns = self.base_ns + 50 * self.interval_ns
        rx_records = [
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 50,
                "unix_ns": ev_ns,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            },
            {
                "event": "rx_burst",
                "wire_session_id": self.sid,
                "seq": 52,
                "from_seq": 51,
                "to_seq": 55,
                "burst_count": 5,
                "tx_span_us": 10_000.0,
                "burst_span_us": 500.0,
                "unix_ns": ev_ns + 5_000_000,
                "rx_socket_drops": 0,
            },
            {
                "event": "missing_seq",
                "wire_session_id": self.sid,
                "from_seq": 60,
                "to_seq": 62,
                "missing_count": 3,
                "unix_ns": ev_ns + 10_000_000,
                "rx_socket_drops": 0,
            },
            {
                # Wrong session ID (202 instead of 101) on seq 2 must remain unmatched.
                "event": "rx_long_gap",
                "wire_session_id": 202,
                "seq": 2,
                "unix_ns": ev_ns + 15_000_000,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "rx_socket_drops": 0,
            },
        ]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["unmatched_rx_events"], 4)
        self.assertEqual(seq_res["attribution_counts"]["UnmatchedTx"], 4)
        self.assertEqual(seq_res["attribution_counts"]["WireBurstH3"], 0)
        self.assertEqual(seq_res["attribution_counts"]["WireLossH4"], 0)

    def test_repro4_utc_mode_recovered_hole_labeled_recovered_reorder_not_path_drop(self) -> None:
        ev_ns = self.base_ns + 10 * self.interval_ns
        for recovery_kind in ("late_recovery", "stale_session_packet"):
            with self.subTest(recovery_kind=recovery_kind):
                tx_records = _make_tx_records(self.sid, list(range(15)), base_ns=self.base_ns)
                rx_records = [
                    {
                        "event": "missing_seq",
                        "wire_session_id": self.sid,
                        "seq": 6,
                        "from_seq": 5,
                        "to_seq": 5,
                        "missing_count": 1,
                        "unix_ns": ev_ns,
                        "rx_gap_us": 45_000.0,
                        "tx_gap_us": 5_000.0,
                        "rx_socket_drops": 0,
                        "attribution": "wire_loss",
                    },
                    {
                        "event": "rx_long_gap",
                        "wire_session_id": self.sid,
                        "seq": 6,
                        "unix_ns": ev_ns,
                        "rx_gap_us": 45_000.0,
                        "tx_gap_us": 7_500.0,  # jumped across skipped sequence
                        "rx_socket_drops": 0,
                        "attribution": "on_time",
                    },
                    {
                        "event": recovery_kind,
                        "wire_session_id": self.sid,
                        "seq": 5,
                        "unix_ns": ev_ns + 2_000_000,
                        "recovered_missing": True,
                        "rx_socket_drops": 0,
                        "attribution": "on_time",
                    },
                ]
                stalls = [{"start_ns": ev_ns - 5_000_000, "end_ns": ev_ns + 5_000_000, "peak_ms": 45.0}]

                utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 250.0)
                self.assertEqual(utc_res["rx_unrecovered_missing_pkts"], 0)
                self.assertEqual(utc_res["unrecovered_missing_pkts"], 0)
                self.assertEqual(utc_res["rx_recovered_missing_pkts"], 1)
                self.assertEqual(utc_res["reconciled_missing_pkts"], 1)
                self.assertEqual(utc_res["rx_unrecovered_missing_events"], 0)
                self.assertEqual(utc_res["rx_recovered_missing_events"], 1)
                self.assertEqual(utc_res["rx_long_gap_breakdown"]["loss_associated"], 0)
                self.assertEqual(utc_res["rx_long_gap_breakdown"]["recovered_reorder"], 1)
                self.assertEqual(utc_res["rx_long_gap_breakdown"]["zero_loss_network_hold"], 0)
                self.assertEqual(utc_res["stall_classifications"]["path_drop_with_loss"], 0)
                self.assertEqual(utc_res["stall_classifications"]["recovered_reorder"], 1)
                self.assertEqual(utc_res["stalls"][0]["classification"], "recovered_reorder")
                self.assertFalse(utc_res["live_ledger_overflow_detected"])

                seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
                self.assertEqual(seq_res["unrecovered_missing_pkts"], 0)
                self.assertEqual(seq_res["reconciled_missing_pkts"], 1)
                self.assertEqual(seq_res["attribution_counts"]["WireLossH4"], 0)
                self.assertEqual(seq_res["attribution_counts"]["WireBurstH3"], 0)
                self.assertEqual(seq_res["attribution_counts"]["RecoveredReorder"], 2)

    def test_repro5_257_delayed_boundary_packets_reconcile_past_256_cap(self) -> None:
        # Sequence: A0, A258 (missing 1..=257), B0 (session reset), A1..=A257 (A257 has recovered_missing=False), B1.
        tx_records = _make_tx_records(101, list(range(259)), base_ns=self.base_ns) + _make_tx_records(
            202, [0, 1], base_ns=self.base_ns + 700_000_000
        )
        miss_ns = self.base_ns + 258 * self.interval_ns
        rx_records: list[dict] = [
            {
                "event": "missing_seq",
                "wire_session_id": 101,
                "seq": 258,
                "from_seq": 1,
                "to_seq": 257,
                "missing_count": 257,
                "unix_ns": miss_ns,
                "rx_socket_drops": 0,
                "attribution": "wire_loss",
            },
            {
                "event": "session_reset",
                "wire_session_id": 202,
                "seq": 0,
                "from_seq": 258,
                "unix_ns": miss_ns + 5_000_000,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
        ]
        for s in range(1, 258):
            rx_records.append(
                {
                    "event": "stale_session_packet",
                    "wire_session_id": 101,
                    "seq": s,
                    "unix_ns": miss_ns + 10_000_000 + s * 10_000,
                    "recovered_missing": s <= 256,  # 257th overflowed live 256-entry ledger!
                    "rx_socket_drops": 0,
                    "attribution": "on_time",
                }
            )
        stalls = [{"start_ns": miss_ns, "end_ns": miss_ns + 10_000_000, "peak_ms": 60.0}]

        for rx_summary in (
            {"loss_accounting_provisional": True, "closing_ledger_overflow": 1, "missing_window_overflow": 0},
            None,
        ):
            with self.subTest(has_summary=rx_summary is not None):
                seq_res = correlate.analyze_seq_matched(
                    tx_records, {"interval_us": 2500.0}, rx_records, rx_summary
                )
                self.assertEqual(seq_res["unrecovered_missing_pkts"], 0)
                self.assertEqual(seq_res["reconciled_missing_pkts"], 257)
                self.assertTrue(seq_res["live_ledger_overflow_detected"])
                self.assertEqual(seq_res["attribution_counts"]["WireLossH4"], 0)
                self.assertEqual(seq_res["attribution_counts"]["RecoveredReorder"], 1)

                utc_res = correlate.analyze(
                    [], {"interval_us": 2500.0}, rx_records, rx_summary, stalls, None, 250.0
                )
                self.assertEqual(utc_res["rx_unrecovered_missing_pkts"], 0)
                self.assertEqual(utc_res["unrecovered_missing_pkts"], 0)
                self.assertEqual(utc_res["rx_recovered_missing_pkts"], 257)
                self.assertEqual(utc_res["reconciled_missing_pkts"], 257)
                self.assertTrue(utc_res["live_ledger_overflow_detected"])
                self.assertEqual(utc_res["stall_classifications"]["path_drop_with_loss"], 0)
                self.assertEqual(utc_res["stall_classifications"]["recovered_reorder"], 1)

    def test_repro5_wrong_session_isolation_duplicate_dedup_and_unholed_receipts(self) -> None:
        tx_records = _make_tx_records(101, [0, 1, 2, 3], base_ns=self.base_ns) + _make_tx_records(
            202, [0, 1, 2], base_ns=self.base_ns + 50_000_000
        )
        miss_ns = self.base_ns + 3 * self.interval_ns
        rx_records = [
            {
                "event": "missing_seq",
                "wire_session_id": 101,
                "seq": 3,
                "from_seq": 1,
                "to_seq": 2,
                "missing_count": 2,
                "unix_ns": miss_ns,
                "rx_socket_drops": 0,
            },
            # Wrong session (202/2) MUST NOT clear hole (101/2).
            {
                "event": "stale_session_packet",
                "wire_session_id": 202,
                "seq": 2,
                "unix_ns": miss_ns + 1_000_000,
                "recovered_missing": True,
                "rx_socket_drops": 0,
            },
            # Valid recovery for (101/1) followed by a duplicate (101/1) -> credits only once!
            {
                "event": "late_recovery",
                "wire_session_id": 101,
                "seq": 1,
                "unix_ns": miss_ns + 2_000_000,
                "recovered_missing": True,
                "rx_socket_drops": 0,
            },
            {
                "event": "late_recovery",
                "wire_session_id": 101,
                "seq": 1,
                "unix_ns": miss_ns + 3_000_000,
                "recovered_missing": False,
                "rx_socket_drops": 0,
            },
            # Un-holed packet (101/999) MUST NOT reduce loss count or falsely flag overflow.
            {
                "event": "stale_session_packet",
                "wire_session_id": 101,
                "seq": 999,
                "unix_ns": miss_ns + 4_000_000,
                "recovered_missing": False,
                "rx_socket_drops": 0,
            },
        ]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["reconciled_missing_pkts"], 1)
        self.assertEqual(seq_res["unrecovered_missing_pkts"], 1)
        self.assertFalse(seq_res["live_ledger_overflow_detected"])
        self.assertEqual(seq_res["attribution_counts"]["WireLossH4"], 1)
        self.assertEqual(seq_res["events"][0]["missing_seq"], 1)
        self.assertEqual(seq_res["events"][0]["recovered_seq"], 1)

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, [], None, 250.0)
        self.assertEqual(utc_res["rx_recovered_missing_pkts"], 1)
        self.assertEqual(utc_res["reconciled_missing_pkts"], 1)
        self.assertEqual(utc_res["rx_unrecovered_missing_pkts"], 1)
        self.assertEqual(utc_res["unrecovered_missing_pkts"], 1)
        self.assertFalse(utc_res["live_ledger_overflow_detected"])

    def test_summary_missing_window_overflow_flag_sets_overflow_detected(self) -> None:
        recon = correlate.reconcile_missing_holes(
            [],
            rx_summary={"missing_window_overflow": 2, "closing_ledger_overflow": 0},
        )
        self.assertTrue(recon["live_ledger_overflow_detected"])

    def test_positive_controls_wire_burst_kernel_hold_and_wire_loss(self) -> None:
        tx_records = _make_tx_records(self.sid, list(range(30)), base_ns=self.base_ns)
        t_burst = self.base_ns + 5 * self.interval_ns
        t_hold = self.base_ns + 15 * self.interval_ns
        t_loss = self.base_ns + 25 * self.interval_ns
        rx_records = [
            {
                # 1. Compressed rx_burst -> WireBurstH3 / zero_loss_hold_or_burst
                "event": "rx_burst",
                "wire_session_id": self.sid,
                "seq": 5,
                "from_seq": 5,
                "to_seq": 9,
                "burst_count": 5,
                "tx_span_us": 10_000.0,
                "burst_span_us": 600.0,
                "unix_ns": t_burst,
                "rx_queue_delay_us": 50.0,
                "rx_socket_drops": 0,
                "attribution": "wire_burst",
            },
            {
                # 2. Kernel-timestamped rx_long_gap -> WireBurstH3 / zero_loss_network_hold
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 15,
                "unix_ns": t_hold,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 40.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
            {
                # 3. Unrecovered missing_seq -> WireLossH4 / path_drop_with_loss
                "event": "missing_seq",
                "wire_session_id": self.sid,
                "seq": 26,
                "from_seq": 24,
                "to_seq": 25,
                "missing_count": 2,
                "unix_ns": t_loss,
                "rx_queue_delay_us": 30.0,
                "rx_socket_drops": 0,
                "attribution": "wire_loss",
            },
        ]
        stalls = [
            {"start_ns": t_burst, "end_ns": t_burst + 1_000_000, "peak_ms": 40.0},
            {"start_ns": t_hold, "end_ns": t_hold + 1_000_000, "peak_ms": 50.0},
            {"start_ns": t_loss, "end_ns": t_loss + 1_000_000, "peak_ms": 45.0},
        ]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_counts"]["WireBurstH3"], 2)
        self.assertEqual(seq_res["attribution_counts"]["WireLossH4"], 1)
        self.assertEqual(seq_res["unrecovered_missing_pkts"], 2)

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 10.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["zero_loss_network_hold"], 1)
        self.assertEqual(utc_res["stall_classifications"]["zero_loss_hold_or_burst"], 2)
        self.assertEqual(utc_res["stall_classifications"]["path_drop_with_loss"], 1)

        md = correlate.format_seq_matched_markdown(seq_res)
        txt = correlate.format_seq_matched_text(seq_res)
        for cls in correlate.ATTRIBUTION_CLASSES:
            self.assertIn(cls, md)
            self.assertIn(cls, txt)
        self.assertNotIn("H3:", md)
        self.assertNotIn("H4:", md)

    def test_cli_roundtrip_sequence_and_utc_modes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            tx_path = tmp_dir / "tx.jsonl"
            rx_path = tmp_dir / "rx.jsonl"
            stalls_path = tmp_dir / "stalls.jsonl"

            tx_records = _make_tx_records(self.sid, list(range(10)), base_ns=self.base_ns)
            ev_ns = self.base_ns + 5 * self.interval_ns
            rx_records = [
                {
                    "event": "rx_long_gap",
                    "wire_session_id": self.sid,
                    "seq": 5,
                    "unix_ns": ev_ns,
                    "rx_gap_us": 50_000.0,
                    "tx_gap_us": 2_500.0,
                    "rx_queue_delay_us": 500.0,
                    "rx_socket_drops": 0,
                    "attribution": "clock_step",
                }
            ]
            stalls = [{"start_unix_ns": ev_ns, "end_unix_ns": ev_ns + 10_000_000, "peak_ms": 50.0}]

            tx_path.write_text(
                "\n".join(json.dumps(r) for r in tx_records)
                + "\n"
                + json.dumps({"summary": {"interval_us": 2500.0}})
                + "\n",
                encoding="utf-8",
            )
            rx_path.write_text("\n".join(json.dumps(r) for r in rx_records) + "\n", encoding="utf-8")
            stalls_path.write_text("\n".join(json.dumps(s) for s in stalls) + "\n", encoding="utf-8")

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = correlate.main(["--tx-log", str(tx_path), "--rx-log", str(rx_path), "--json"])
            self.assertEqual(rc, 0)
            seq_json = json.loads(buf.getvalue())
            self.assertEqual(seq_json["attribution_counts"]["ClockStep"], 1)
            self.assertEqual(seq_json["attribution_counts"]["WireBurstH3"], 0)

            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc2 = correlate.main(
                    ["--event-log", str(rx_path), "--stalls", str(stalls_path), "--json"]
                )
            self.assertEqual(rc2, 0)
            utc_json = json.loads(buf2.getvalue())
            self.assertEqual(utc_json["rx_long_gap_breakdown"]["clock_step"], 1)
            self.assertEqual(utc_json["stall_classifications"]["clock_step_artifact"], 1)

    def test_huge_missing_range_reconciles_without_memory_blowup(self) -> None:
        rx_records = [
            {
                "event": "missing_seq",
                "wire_session_id": self.sid,
                "seq": 10_000_000_001,
                "from_seq": 1,
                "to_seq": 10_000_000_000,
                "missing_count": 10_000_000_000,
                "unix_ns": self.base_ns,
            },
            {
                "event": "late_recovery",
                "wire_session_id": self.sid,
                "seq": 42,
                "recovered_missing": False,
                "unix_ns": self.base_ns + 1_000_000,
            },
            {
                "event": "late_recovery",
                "wire_session_id": self.sid,
                "seq": 42,  # duplicate must not double-credit
                "recovered_missing": False,
                "unix_ns": self.base_ns + 2_000_000,
            },
            {
                "event": "late_recovery",
                "wire_session_id": self.sid,
                "seq": 9_999_999_999,
                "recovered_missing": False,
                "unix_ns": self.base_ns + 3_000_000,
            },
        ]
        rx_summary = {
            "missing_window_overflow": 10_000_000_000,
            "closing_ledger_overflow": 0,
            "loss_accounting_provisional": True,
        }
        recon = correlate.reconcile_missing_holes(rx_records, rx_summary=rx_summary)
        self.assertEqual(recon["observed_missing_pkts"], 10_000_000_000)
        self.assertEqual(recon["reconciled_missing_pkts"], 2)
        self.assertEqual(recon["unrecovered_missing_pkts"], 9_999_999_998)
        self.assertTrue(recon["live_ledger_overflow_detected"])


if __name__ == "__main__":
    unittest.main()
