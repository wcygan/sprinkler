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
    actual_offset_ns_by_seq: dict[int, int] | None = None,
) -> list[dict]:
    late_map = late_by_seq or {}
    offset_map = actual_offset_ns_by_seq or {}
    out = []
    for seq in seqs:
        sched = base_ns + seq * interval_ns + offset_map.get(seq, 0)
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
            expected_interval_us=2_500,
            tx_late_threshold_us=2_500,
            rx_gap_threshold_us=5_000,
            vm_queue_threshold_us=2_500,
        )

    def _clean_kwargs(self) -> dict:
        return dict(
            send_late_us=20,
            tx_delta_us=2_500,
            tx_delta_known=True,
            rx_delta_us=2_500,
            rx_queue_delay_us=50,
            missing_seq=0,
            unconfirmed_missing_seq=0,
            recovered_seq=0,
            rx_socket_drops=0,
            rx_clock_step=False,
            tx_matched=True,
            verified_kernel_burst=False,
            verified_kernel_gap=False,
            app_burst_observed=False,
            rx_adjacency_valid=True,
            duplicate_or_reorder=False,
            **self.th,
        )

    def test_pure_gap_and_hold_helpers(self) -> None:
        self.assertEqual(correlate.compute_added_rx_gap_us(50_000, 2_500), 47_500)
        self.assertEqual(correlate.compute_added_rx_gap_us(50_000, 50_000), 0)
        self.assertEqual(correlate.compute_added_rx_gap_us(2_000, 5_000), 0)

        self.assertEqual(correlate.added_gap_threshold_us(2_500, 5_000), 2_500)
        self.assertEqual(correlate.added_gap_threshold_us(5_000, 2_500), 0)

        self.assertFalse(correlate.is_sender_gap(5_000, 2_500, 2_500))
        self.assertTrue(correlate.is_sender_gap(5_001, 2_500, 2_500))
        self.assertTrue(correlate.is_sender_gap(50_000, 2_500, 2_500))

        self.assertTrue(correlate.has_confirmed_added_rx_gap(50_000, 2_500, 2_500, 5_000))
        self.assertFalse(correlate.has_confirmed_added_rx_gap(50_000, 50_000, 2_500, 5_000))
        self.assertFalse(correlate.has_confirmed_added_rx_gap(5_100, 4_500, 2_500, 5_000))
        self.assertTrue(correlate.has_confirmed_added_rx_gap(7_001, 4_500, 2_500, 5_000))

        # is_valid_rx_adjacency checks same_session, prev_seq < cur_seq, clock_continuous, not dup/reorder
        self.assertTrue(correlate.is_valid_rx_adjacency(True, 1, 2, True, False))
        self.assertFalse(correlate.is_valid_rx_adjacency(False, 1, 2, True, False))
        self.assertFalse(correlate.is_valid_rx_adjacency(True, 1, 1, True, False))
        self.assertFalse(correlate.is_valid_rx_adjacency(True, 2, 1, True, False))
        self.assertFalse(correlate.is_valid_rx_adjacency(True, 1, 2, False, False))
        self.assertFalse(correlate.is_valid_rx_adjacency(True, 1, 2, True, True))

        # has_verified_path_hold requires tx_delta_known, rx_adjacency_valid, and not duplicate_or_reorder
        self.assertFalse(
            correlate.has_verified_path_hold(False, True, True, 50_000, 2_500, 2_500, 5_000, True, False)
        )
        self.assertFalse(
            correlate.has_verified_path_hold(True, True, True, 50_000, 2_500, 2_500, 5_000, False, False)
        )
        self.assertFalse(
            correlate.has_verified_path_hold(True, True, True, 50_000, 2_500, 2_500, 5_000, True, True)
        )
        self.assertTrue(
            correlate.has_verified_path_hold(True, True, False, 0, 2_500, 2_500, 5_000, True, False)
        )
        self.assertTrue(
            correlate.has_verified_path_hold(True, False, True, 50_000, 2_500, 2_500, 5_000, True, False)
        )
        self.assertFalse(
            correlate.has_verified_path_hold(True, False, True, 5_100, 4_500, 2_500, 5_000, True, False)
        )

    def test_all_thirteen_classes_and_disjoint_partition(self) -> None:
        base = self._clean_kwargs()
        cases = [
            ("Clean", {}),
            (
                "RxSocketDrop",
                dict(
                    rx_socket_drops=1,
                    rx_clock_step=True,
                    send_late_us=9_000,
                    tx_delta_us=50_000,
                    duplicate_or_reorder=True,
                    missing_seq=2,
                ),
            ),
            (
                "ClockStep",
                dict(
                    rx_clock_step=True,
                    send_late_us=9_000,
                    tx_delta_us=50_000,
                    rx_queue_delay_us=9_000,
                    duplicate_or_reorder=True,
                    missing_seq=2,
                ),
            ),
            (
                "LateTx",
                dict(
                    send_late_us=9_000,
                    tx_delta_us=50_000,
                    rx_queue_delay_us=9_000,
                    missing_seq=2,
                    verified_kernel_burst=True,
                ),
            ),
            (
                "SenderGap",
                dict(
                    tx_delta_us=50_000,
                    rx_delta_us=50_000,
                    rx_queue_delay_us=9_000,
                    missing_seq=2,
                    verified_kernel_gap=True,
                ),
            ),
            (
                "VmReadDelay",
                dict(
                    rx_queue_delay_us=9_000,
                    duplicate_or_reorder=True,
                    missing_seq=2,
                    unconfirmed_missing_seq=1,
                    verified_kernel_burst=True,
                ),
            ),
            (
                "DuplicateOrReorder",
                dict(
                    duplicate_or_reorder=True,
                    rx_adjacency_valid=False,
                    send_late_us=9_000,
                    tx_delta_us=50_000,
                    tx_matched=False,
                    rx_delta_us=50_000,
                    missing_seq=2,
                    unconfirmed_missing_seq=1,
                    verified_kernel_gap=True,
                ),
            ),
            (
                "UnmatchedTx",
                dict(
                    tx_matched=False,
                    rx_delta_us=50_000,
                    verified_kernel_gap=True,
                ),
            ),
            (
                "ConfirmedSendLoss",
                dict(
                    missing_seq=2,
                    recovered_seq=1,
                    rx_delta_us=50_000,
                    verified_kernel_burst=True,
                ),
            ),
            (
                "VerifiedPathHold",
                dict(
                    rx_delta_us=50_000,
                    verified_kernel_gap=True,
                    recovered_seq=1,
                ),
            ),
            (
                "RecoveredReorder",
                dict(
                    recovered_seq=1,
                    rx_delta_us=50_000,
                    app_burst_observed=True,
                ),
            ),
            (
                "AppObservedBurst",
                dict(
                    app_burst_observed=True,
                    rx_delta_us=50_000,
                ),
            ),
            (
                "UnverifiedRxGap",
                dict(
                    rx_delta_us=50_000,
                ),
            ),
        ]
        seen = set()
        for expected, overrides in cases:
            kw = dict(base)
            kw.update(overrides)
            got = correlate.classify_event(**kw)
            self.assertEqual(got, expected, f"overrides={overrides}")
            seen.add(got)

        self.assertEqual(seen, set(correlate.ATTRIBUTION_CLASSES))
        self.assertEqual(len(correlate.ATTRIBUTION_CLASSES), 13)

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

    def test_unmatched_tx_partial_missing_and_borderline_added_gap(self) -> None:
        base = self._clean_kwargs()

        # Unmatched TX cannot claim LateTx, SenderGap, ConfirmedSendLoss, or VerifiedPathHold.
        cls = correlate.classify_event(
            **{
                **base,
                "tx_matched": False,
                "send_late_us": 50_000,
                "tx_delta_us": 50_000,
                "missing_seq": 2,
                "rx_delta_us": 50_000,
                "verified_kernel_burst": True,
                "verified_kernel_gap": True,
            }
        )
        self.assertEqual(cls, "UnmatchedTx")

        # Partial TX coverage on missing hole (unconfirmed_missing_seq > 0) beats ConfirmedSendLoss.
        cls_partial = correlate.classify_event(
            **{
                **base,
                "tx_matched": True,
                "missing_seq": 1,
                "unconfirmed_missing_seq": 1,
            }
        )
        self.assertEqual(cls_partial, "UnmatchedTx")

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

        # Borderline tx_delta=4500, rx_delta=5100 (added 600 <= 2500) -> UnverifiedRxGap, NOT VerifiedPathHold.
        cls_borderline = correlate.classify_event(
            **{
                **base,
                "tx_delta_us": 4_500,
                "tx_delta_known": True,
                "rx_delta_us": 5_100,
                "verified_kernel_gap": True,
            }
        )
        self.assertEqual(cls_borderline, "UnverifiedRxGap")

        # Recovered hole with verified kernel burst -> VerifiedPathHold; with app-only burst -> RecoveredReorder.
        cls_kburst = correlate.classify_event(
            **{
                **base,
                "recovered_seq": 1,
                "rx_delta_us": 0,
                "verified_kernel_burst": True,
            }
        )
        self.assertEqual(cls_kburst, "VerifiedPathHold")

        cls_app_recov = correlate.classify_event(
            **{
                **base,
                "recovered_seq": 1,
                "rx_delta_us": 0,
                "app_burst_observed": True,
            }
        )
        self.assertEqual(cls_app_recov, "RecoveredReorder")


class TestAdversarialRepros(unittest.TestCase):
    def setUp(self) -> None:
        self.sid = 101
        self.base_ns = 1_765_300_000_000_000_000
        self.interval_ns = 2_500_000

    def test_repro1_clock_step_never_becomes_verified_path_hold(self) -> None:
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
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)
        self.assertEqual(seq_res["attribution_counts"]["UnverifiedRxGap"], 0)
        self.assertTrue(seq_res["events"][0]["rx_clock_step"])
        self.assertFalse(seq_res["events"][0]["verified_kernel_gap"])
        self.assertFalse(seq_res["events"][0]["verified_wire_timing"])

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 250.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["clock_step"], 1)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["unverified_rx_gap"], 0)
        self.assertEqual(utc_res["stall_classifications"]["clock_step_artifact"], 1)
        self.assertEqual(utc_res["stall_classifications"]["kernel_verified_hold_or_burst_association"], 0)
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
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 250.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["clock_step"], 1)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 0)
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
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)
        self.assertFalse(seq_res["events"][0]["verified_kernel_gap"])
        self.assertFalse(seq_res["events"][1]["verified_kernel_gap"])

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 250.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["unverified_rx_gap"], 2)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 0)
        self.assertEqual(utc_res["stall_classifications"]["unverified_rx_gap_association"], 1)
        self.assertEqual(utc_res["stall_classifications"]["kernel_verified_hold_or_burst_association"], 0)

    def test_repro3_unmatched_tx_blocks_verified_path_hold_and_confirmed_send_loss(self) -> None:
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
                "seq": 51,
                "from_seq": 51,
                "to_seq": 55,
                "burst_count": 5,
                "tx_span_us": 10_000.0,
                "burst_span_us": 500.0,
                "kernel_burst_span_us": 500.0,
                "kernel_ts_count": 5,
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
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)
        self.assertEqual(seq_res["attribution_counts"]["ConfirmedSendLoss"], 0)
        self.assertEqual(seq_res["confirmed_sent_unrecovered_missing_pkts"], 0)
        self.assertEqual(seq_res["unknown_send_unrecovered_missing_pkts"], 3)

    def test_repro4_utc_mode_recovered_hole_labeled_recovered_reorder_not_hole(self) -> None:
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
                self.assertEqual(utc_res["rx_long_gap_breakdown"]["rx_hole_associated"], 0)
                self.assertEqual(utc_res["rx_long_gap_breakdown"]["recovered_reorder_associated"], 1)
                self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 0)
                self.assertEqual(utc_res["stall_classifications"]["unverified_rx_hole_association"], 0)
                self.assertEqual(utc_res["stall_classifications"]["recovered_reorder_association"], 1)
                self.assertEqual(utc_res["stalls"][0]["classification"], "recovered_reorder_association")
                self.assertFalse(utc_res["live_ledger_overflow_detected"])

                seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
                self.assertEqual(seq_res["unrecovered_missing_pkts"], 0)
                self.assertEqual(seq_res["reconciled_missing_pkts"], 1)
                self.assertEqual(seq_res["attribution_counts"]["ConfirmedSendLoss"], 0)
                self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)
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
                self.assertEqual(seq_res["confirmed_sent_unrecovered_missing_pkts"], 0)
                self.assertEqual(seq_res["unknown_send_unrecovered_missing_pkts"], 0)
                self.assertEqual(seq_res["reconciled_missing_pkts"], 257)
                self.assertTrue(seq_res["live_ledger_overflow_detected"])
                self.assertEqual(seq_res["attribution_counts"]["ConfirmedSendLoss"], 0)
                self.assertEqual(seq_res["attribution_counts"]["RecoveredReorder"], 1)

                utc_res = correlate.analyze(
                    [], {"interval_us": 2500.0}, rx_records, rx_summary, stalls, None, 250.0
                )
                self.assertEqual(utc_res["rx_unrecovered_missing_pkts"], 0)
                self.assertEqual(utc_res["unrecovered_missing_pkts"], 0)
                self.assertEqual(utc_res["rx_recovered_missing_pkts"], 257)
                self.assertEqual(utc_res["reconciled_missing_pkts"], 257)
                self.assertTrue(utc_res["live_ledger_overflow_detected"])
                self.assertEqual(utc_res["stall_classifications"]["unverified_rx_hole_association"], 0)
                self.assertEqual(utc_res["stall_classifications"]["recovered_reorder_association"], 1)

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
        self.assertEqual(seq_res["confirmed_sent_unrecovered_missing_pkts"], 1)
        self.assertEqual(seq_res["unknown_send_unrecovered_missing_pkts"], 0)
        self.assertFalse(seq_res["live_ledger_overflow_detected"])
        self.assertEqual(seq_res["attribution_counts"]["ConfirmedSendLoss"], 1)
        self.assertEqual(seq_res["events"][0]["missing_seq"], 1)
        self.assertEqual(seq_res["events"][0]["confirmed_sent_missing_seq"], 1)
        self.assertEqual(seq_res["events"][0]["unknown_send_missing_seq"], 0)
        self.assertEqual(seq_res["events"][0]["recovered_seq"], 1)
        self.assertEqual(seq_res["events"][0]["tx_coverage"], "complete")

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, [], None, 250.0)
        self.assertEqual(utc_res["rx_recovered_missing_pkts"], 1)
        self.assertEqual(utc_res["reconciled_missing_pkts"], 1)
        self.assertEqual(utc_res["rx_unrecovered_missing_pkts"], 1)
        self.assertEqual(utc_res["unrecovered_missing_pkts"], 1)
        self.assertEqual(utc_res["confirmed_sent_unrecovered_missing_pkts"], 0)
        self.assertEqual(utc_res["unknown_send_unrecovered_missing_pkts"], 1)
        self.assertFalse(utc_res["live_ledger_overflow_detected"])

    def test_summary_missing_window_overflow_flag_sets_overflow_detected(self) -> None:
        recon = correlate.reconcile_missing_holes(
            [],
            rx_summary={"missing_window_overflow": 2, "closing_ledger_overflow": 0},
        )
        self.assertTrue(recon["live_ledger_overflow_detected"])

    def test_residual_a_sender_pause_and_borderline_gap_never_become_verified_path_hold(self) -> None:
        # 50 ms TX pause between seq 9 and seq 10 (with send_late_us=20 because sender reset schedule),
        # plus borderline 4.5 ms TX -> 5.1 ms kernel RX gap between seq 14 and seq 15 (added 600 <= 2500).
        offsets = {
            **{s: 47_500_000 for s in range(10, 15)},  # seq 9 -> 10 delta = 50_000 us
            **{s: 49_500_000 for s in range(15, 20)},  # seq 14 -> 15 delta = 4_500 us
        }
        tx_records = _make_tx_records(
            self.sid,
            list(range(20)),
            base_ns=self.base_ns,
            actual_offset_ns_by_seq=offsets,
        )
        t10 = self.base_ns + 10 * self.interval_ns + 47_500_000
        t15 = self.base_ns + 15 * self.interval_ns + 49_500_000
        t18 = self.base_ns + 18 * self.interval_ns + 49_500_000
        rx_records = [
            {
                # 50 ms sender pause mirrored identically in kernel RX gap -> SenderGap!
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 10,
                "prev_seq": 9,
                "prev_wire_session_id": self.sid,
                "rx_packet_kind": "in_order",
                "clock_continuity": True,
                "unix_ns": t10,
                "userspace_rx_unix_ns": t10,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 50_000.0,
                "rx_queue_delay_us": 35.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
            {
                # Borderline: tx_delta=4500, kernel_rx_gap_us=5100 -> added 600 <= 2500 -> UnverifiedRxGap!
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 15,
                "prev_seq": 14,
                "prev_wire_session_id": self.sid,
                "rx_packet_kind": "in_order",
                "clock_continuity": True,
                "unix_ns": t15,
                "userspace_rx_unix_ns": t15,
                "rx_gap_us": 5_100.0,
                "kernel_rx_gap_us": 5_100.0,
                "tx_gap_us": 4_500.0,
                "rx_queue_delay_us": 35.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
            {
                # Legacy UTC guard: missing tx_gap_us + attribution="wire_burst" MUST NOT verify in UTC mode;
                # in seq mode, seq 17..18 clean TX log (2500 us) + kernel_rx_gap_us=None -> UnverifiedRxGap.
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 18,
                "unix_ns": t18,
                "userspace_rx_unix_ns": t18,
                "rx_gap_us": 50_000.0,
                "rx_queue_delay_us": 30.0,
                "rx_socket_drops": 0,
                "attribution": "wire_burst",
            },
        ]
        stalls = [
            {"start_ns": t10, "end_ns": t10 + 1_000_000, "peak_ms": 50.0},
            {"start_ns": t15, "end_ns": t15 + 1_000_000, "peak_ms": 5.1},
            {"start_ns": t18, "end_ns": t18 + 1_000_000, "peak_ms": 50.0},
        ]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_counts"]["SenderGap"], 1)
        self.assertEqual(seq_res["attribution_counts"]["UnverifiedRxGap"], 2)
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)
        ev10 = seq_res["events"][0]
        self.assertEqual(ev10["attribution"], "SenderGap")
        self.assertEqual(ev10["tx_delta_us"], 50_000)
        self.assertTrue(ev10["tx_delta_known"])
        self.assertEqual(ev10["added_rx_gap_us"], 0)
        self.assertFalse(ev10["verified_kernel_gap"])

        ev15 = seq_res["events"][1]
        self.assertEqual(ev15["attribution"], "UnverifiedRxGap")
        self.assertEqual(ev15["tx_delta_us"], 4_500)
        self.assertTrue(ev15["tx_delta_known"])
        self.assertEqual(ev15["added_rx_gap_us"], 600)
        self.assertFalse(ev15["verified_kernel_gap"])

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 2.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["host_tx_attributed"], 1)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["unverified_rx_gap"], 2)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 0)
        self.assertEqual(utc_res["stall_classifications"]["host_tx_gap"], 1)
        self.assertEqual(utc_res["stall_classifications"]["unverified_rx_gap_association"], 2)
        self.assertEqual(utc_res["stall_classifications"]["kernel_verified_hold_or_burst_association"], 0)
        self.assertEqual(utc_res["stalls"][0]["classification"], "host_tx_gap")
        self.assertEqual(utc_res["stalls"][1]["classification"], "unverified_rx_gap_association")
        self.assertEqual(utc_res["stalls"][2]["classification"], "unverified_rx_gap_association")

        # Also check UTC mode rejects kernel_rx_gap_us=50000 when tx_gap_us is missing.
        missing_tx_gap_rx = [
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 10,
                "unix_ns": t10,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "rx_queue_delay_us": 30.0,
                "rx_socket_drops": 0,
                "attribution": "wire_burst",
            }
        ]
        utc_no_txg = correlate.analyze(
            [], {"interval_us": 2500.0}, missing_tx_gap_rx, None, [stalls[0]], None, 2.0
        )
        self.assertEqual(utc_no_txg["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 0)
        self.assertEqual(utc_no_txg["rx_long_gap_breakdown"]["unverified_rx_gap"], 1)
        self.assertEqual(utc_no_txg["stalls"][0]["classification"], "unverified_rx_gap_association")

        # Sequence mode conservative checks:
        # (a) missing prev seq (seq 9 absent from TX log) cannot claim VerifiedPathHold.
        tx_missing_prev = _make_tx_records(self.sid, [0, 10], base_ns=self.base_ns)
        rx_missing_prev = [
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 10,
                "unix_ns": t10,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            }
        ]
        no_prev_res = correlate.analyze_seq_matched(
            tx_missing_prev, {"interval_us": 2500.0}, rx_missing_prev, None
        )
        self.assertEqual(no_prev_res["attribution_counts"]["UnverifiedRxGap"], 1)
        self.assertEqual(no_prev_res["attribution_counts"]["VerifiedPathHold"], 0)
        self.assertFalse(no_prev_res["events"][0]["tx_delta_known"])

        # (b) TX log says 2500 us while wire stamp tx_gap_us says 50000 us -> conservative max -> SenderGap.
        tx_clean = _make_tx_records(self.sid, list(range(12)), base_ns=self.base_ns)
        rx_disagree = [
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 10,
                "unix_ns": t10,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 50_000.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            }
        ]
        disagree_res = correlate.analyze_seq_matched(
            tx_clean, {"interval_us": 2500.0}, rx_disagree, None
        )
        self.assertEqual(disagree_res["attribution_counts"]["SenderGap"], 1)
        self.assertEqual(disagree_res["attribution_counts"]["VerifiedPathHold"], 0)

        # (c) On-time packet after a 2-packet recovered hole (kernel_rx_gap=7500, tx_gap=7500) -> RecoveredReorder.
        tx_recov = _make_tx_records(self.sid, list(range(55)), base_ns=self.base_ns)
        t52 = self.base_ns + 52 * self.interval_ns
        rx_recov = [
            {
                "event": "missing_seq",
                "wire_session_id": self.sid,
                "seq": 52,
                "from_seq": 50,
                "to_seq": 51,
                "missing_count": 2,
                "unix_ns": t52,
                "rx_socket_drops": 0,
            },
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 52,
                "unix_ns": t52,
                "rx_gap_us": 7_500.0,
                "kernel_rx_gap_us": 7_500.0,
                "tx_gap_us": 7_500.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            },
            {
                "event": "late_recovery",
                "wire_session_id": self.sid,
                "seq": 50,
                "unix_ns": t52 + 1_000_000,
                "recovered_missing": True,
                "rx_socket_drops": 0,
            },
            {
                "event": "late_recovery",
                "wire_session_id": self.sid,
                "seq": 51,
                "unix_ns": t52 + 1_100_000,
                "recovered_missing": True,
                "rx_socket_drops": 0,
            },
        ]
        recov_res = correlate.analyze_seq_matched(
            tx_recov, {"interval_us": 2500.0}, rx_recov, None
        )
        self.assertEqual(recov_res["attribution_counts"]["RecoveredReorder"], 2)
        self.assertEqual(recov_res["attribution_counts"]["VerifiedPathHold"], 0)
        self.assertEqual(recov_res["attribution_counts"]["SenderGap"], 0)

    def test_residual_b_userspace_or_partial_kernel_burst_never_becomes_verified_path_hold(self) -> None:
        tx_records = _make_tx_records(self.sid, list(range(40)), base_ns=self.base_ns)
        t1 = self.base_ns + 5 * self.interval_ns
        t2 = self.base_ns + 15 * self.interval_ns
        t3 = self.base_ns + 25 * self.interval_ns
        t4 = self.base_ns + 35 * self.interval_ns
        rx_records = [
            {
                # 1. Userspace-only 4-packet burst (no kernel span at all), even with attribution="wire_burst".
                "event": "rx_burst",
                "wire_session_id": self.sid,
                "seq": 5,
                "from_seq": 5,
                "to_seq": 8,
                "burst_count": 4,
                "tx_span_us": 7_500.0,
                "burst_span_us": 200.0,
                "unix_ns": t1,
                "rx_queue_delay_us": 30.0,
                "rx_socket_drops": 0,
                "attribution": "wire_burst",
            },
            {
                # 2. Only ONE short kernel_rx_gap_us=100 (no kernel_burst_span_us / last_kernel_rx_unix_ns).
                "event": "rx_burst",
                "wire_session_id": self.sid,
                "seq": 15,
                "from_seq": 15,
                "to_seq": 18,
                "burst_count": 4,
                "tx_span_us": 7_500.0,
                "burst_span_us": 200.0,
                "kernel_rx_gap_us": 100.0,
                "unix_ns": t2,
                "rx_queue_delay_us": 30.0,
                "rx_socket_drops": 0,
                "attribution": "wire_burst",
            },
            {
                # 3. Incomplete kernel timestamp coverage: kernel_ts_count=2 < burst_count=4.
                "event": "rx_burst",
                "wire_session_id": self.sid,
                "seq": 25,
                "from_seq": 25,
                "to_seq": 28,
                "burst_count": 4,
                "tx_span_us": 7_500.0,
                "burst_span_us": 200.0,
                "kernel_burst_span_us": 200.0,
                "kernel_ts_count": 2,
                "unix_ns": t3,
                "rx_queue_delay_us": 30.0,
                "rx_socket_drops": 0,
                "attribution": "wire_burst",
            },
            {
                # 4. Incomplete kernel coverage via first/last timestamps (kernel_ts_count=3 < 4).
                "event": "rx_burst",
                "wire_session_id": self.sid,
                "seq": 35,
                "from_seq": 35,
                "to_seq": 38,
                "burst_count": 4,
                "tx_span_us": 7_500.0,
                "burst_span_us": 200.0,
                "first_kernel_rx_unix_ns": t4,
                "last_kernel_rx_unix_ns": t4 + 200_000,
                "kernel_ts_count": 3,
                "unix_ns": t4 + 250_000,
                "rx_queue_delay_us": 30.0,
                "rx_socket_drops": 0,
                "attribution": "wire_burst",
            },
        ]
        stalls = [
            {"start_ns": t1, "end_ns": t1 + 500_000, "peak_ms": 40.0},
            {"start_ns": t2, "end_ns": t2 + 500_000, "peak_ms": 40.0},
            {"start_ns": t3, "end_ns": t3 + 500_000, "peak_ms": 40.0},
            {"start_ns": t4, "end_ns": t4 + 500_000, "peak_ms": 40.0},
        ]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_counts"]["AppObservedBurst"], 4)
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)
        for ev in seq_res["events"]:
            self.assertEqual(ev["attribution"], "AppObservedBurst")
            self.assertIsNone(ev["kernel_burst_span_us"])
            self.assertFalse(ev["verified_kernel_burst"])
            self.assertTrue(ev["app_burst_observed"])
            self.assertFalse(ev["compressed_burst"])

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 2.0)
        self.assertEqual(utc_res["rx_burst_breakdown"]["app_observed_burst"], 4)
        self.assertEqual(utc_res["rx_burst_breakdown"]["kernel_verified_burst"], 0)
        self.assertEqual(utc_res["stall_classifications"]["app_observed_burst_association"], 4)
        self.assertEqual(utc_res["stall_classifications"]["kernel_verified_hold_or_burst_association"], 0)

        # Partial TX coverage across burst range [10..=13] (missing seq 12 in TX log) -> UnmatchedTx!
        tx_partial = _make_tx_records(self.sid, [10, 11, 13], base_ns=self.base_ns)
        rx_partial_burst = [
            {
                "event": "rx_burst",
                "wire_session_id": self.sid,
                "seq": 10,
                "from_seq": 10,
                "to_seq": 13,
                "burst_count": 4,
                "tx_span_us": 7_500.0,
                "burst_span_us": 200.0,
                "kernel_burst_span_us": 200.0,
                "kernel_ts_count": 4,
                "unix_ns": t1,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            }
        ]
        partial_res = correlate.analyze_seq_matched(
            tx_partial, {"interval_us": 2500.0}, rx_partial_burst, None
        )
        self.assertEqual(partial_res["attribution_counts"]["UnmatchedTx"], 1)
        self.assertEqual(partial_res["attribution_counts"]["VerifiedPathHold"], 0)
        self.assertEqual(partial_res["events"][0]["tx_coverage"], "partial")

    def test_residual_c_partial_tx_coverage_and_utc_receiver_only_holes(self) -> None:
        # 1. Sequence mode: hole [1, 2] with TX records ONLY for seq 0, 1, 3 (no seq 2).
        tx_records = _make_tx_records(self.sid, [0, 1, 3], base_ns=self.base_ns)
        t3 = self.base_ns + 3 * self.interval_ns
        rx_records = [
            {
                "event": "missing_seq",
                "wire_session_id": self.sid,
                "seq": 3,
                "from_seq": 1,
                "to_seq": 2,
                "missing_count": 2,
                "unix_ns": t3,
                "rx_gap_us": 7_500.0,
                "tx_gap_us": 7_500.0,
                "rx_queue_delay_us": 25.0,
                "rx_socket_drops": 0,
                "attribution": "wire_loss",
            },
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 3,
                "unix_ns": t3,
                "rx_gap_us": 7_500.0,
                "kernel_rx_gap_us": 7_500.0,
                "tx_gap_us": 7_500.0,
                "rx_queue_delay_us": 25.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
        ]
        stalls = [{"start_ns": t3, "end_ns": t3 + 1_000_000, "peak_ms": 40.0}]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_scope"], "end_to_end_tx_rx_observation")
        self.assertIn("mechanism_note", seq_res)
        self.assertEqual(seq_res["unrecovered_missing_pkts"], 2)
        self.assertEqual(seq_res["confirmed_sent_unrecovered_missing_pkts"], 1)
        self.assertEqual(seq_res["unknown_send_unrecovered_missing_pkts"], 1)
        self.assertEqual(seq_res["attribution_counts"]["UnmatchedTx"], 2)
        self.assertEqual(seq_res["attribution_counts"]["ConfirmedSendLoss"], 0)
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)

        miss_ev = seq_res["events"][0]
        self.assertEqual(miss_ev["attribution"], "UnmatchedTx")
        self.assertEqual(miss_ev["tx_coverage"], "partial")
        self.assertEqual(miss_ev["confirmed_sent_missing_seq"], 1)
        self.assertEqual(miss_ev["unknown_send_missing_seq"], 1)

        gap_ev = seq_res["events"][1]
        self.assertEqual(gap_ev["attribution"], "UnmatchedTx")
        self.assertEqual(gap_ev["confirmed_sent_missing_seq"], 1)
        self.assertEqual(gap_ev["unknown_send_missing_seq"], 1)

        # 2. Legacy UTC mode: receiver-only hole with no TX log.
        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 20.0)
        self.assertEqual(utc_res["mode"], "utc_association")
        self.assertEqual(
            utc_res["attribution_scope"],
            "utc_window_association_without_per_packet_tx_log",
        )
        self.assertIn("mechanism_note", utc_res)
        self.assertEqual(utc_res["unrecovered_missing_pkts"], 2)
        self.assertEqual(utc_res["confirmed_sent_unrecovered_missing_pkts"], 0)
        self.assertEqual(utc_res["unknown_send_unrecovered_missing_pkts"], 2)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["rx_hole_associated"], 1)
        self.assertEqual(utc_res["stall_classifications"]["unverified_rx_hole_association"], 1)
        self.assertEqual(utc_res["stalls"][0]["classification"], "unverified_rx_hole_association")

    def test_positive_controls_verified_path_hold_and_confirmed_send_loss(self) -> None:
        tx_records = _make_tx_records(self.sid, list(range(60)), base_ns=self.base_ns)
        t_burst4 = self.base_ns + 5 * self.interval_ns
        t_burst3 = self.base_ns + 15 * self.interval_ns
        t_hold = self.base_ns + 35 * self.interval_ns
        t_loss = self.base_ns + 52 * self.interval_ns
        rx_records = [
            {
                # 1. Full-range kernel-verified 4-packet burst -> VerifiedPathHold
                "event": "rx_burst",
                "wire_session_id": self.sid,
                "seq": 5,
                "from_seq": 5,
                "to_seq": 8,
                "burst_count": 4,
                "tx_span_us": 7_500.0,
                "burst_span_us": 200.0,
                "kernel_burst_span_us": 200.0,
                "kernel_ts_count": 4,
                "unix_ns": t_burst4,
                "rx_queue_delay_us": 40.0,
                "rx_socket_drops": 0,
                "attribution": "wire_burst",
            },
            {
                # 2. 3-packet kernel-verified burst via first/last kernel ns -> VerifiedPathHold
                "event": "rx_burst",
                "wire_session_id": self.sid,
                "seq": 15,
                "from_seq": 15,
                "to_seq": 17,
                "burst_count": 3,
                "tx_span_us": 5_000.0,
                "burst_span_us": 200.0,
                "first_kernel_rx_unix_ns": t_burst3,
                "last_kernel_rx_unix_ns": t_burst3 + 200_000,
                "kernel_ts_count": 3,
                "unix_ns": t_burst3 + 240_000,
                "rx_queue_delay_us": 40.0,
                "rx_socket_drops": 0,
                "attribution": "wire_burst",
            },
            {
                # 3. Kernel-verified gap (tx_delta=2500, kernel_rx_gap=50000, added=47500) -> VerifiedPathHold
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 35,
                "prev_seq": 34,
                "prev_wire_session_id": self.sid,
                "rx_packet_kind": "in_order",
                "clock_continuity": True,
                "unix_ns": t_hold,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 40.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
            {
                # 4. Fully covered unrecovered missing hole [50, 51] -> ConfirmedSendLoss
                "event": "missing_seq",
                "wire_session_id": self.sid,
                "seq": 52,
                "from_seq": 50,
                "to_seq": 51,
                "missing_count": 2,
                "unix_ns": t_loss,
                "rx_queue_delay_us": 30.0,
                "rx_socket_drops": 0,
                "attribution": "wire_loss",
            },
        ]
        stalls = [
            {"start_ns": t_burst4, "end_ns": t_burst4 + 1_000_000, "peak_ms": 40.0},
            {"start_ns": t_burst3, "end_ns": t_burst3 + 1_000_000, "peak_ms": 40.0},
            {"start_ns": t_hold, "end_ns": t_hold + 1_000_000, "peak_ms": 50.0},
            {"start_ns": t_loss, "end_ns": t_loss + 1_000_000, "peak_ms": 45.0},
        ]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 3)
        self.assertEqual(seq_res["attribution_counts"]["ConfirmedSendLoss"], 1)
        self.assertEqual(seq_res["unrecovered_missing_pkts"], 2)
        self.assertEqual(seq_res["confirmed_sent_unrecovered_missing_pkts"], 2)
        self.assertEqual(seq_res["unknown_send_unrecovered_missing_pkts"], 0)
        self.assertEqual(seq_res["events"][0]["kernel_burst_span_us"], 200.0)
        self.assertTrue(seq_res["events"][0]["verified_kernel_burst"])
        self.assertEqual(seq_res["events"][1]["kernel_burst_span_us"], 200.0)
        self.assertTrue(seq_res["events"][1]["verified_kernel_burst"])
        self.assertEqual(seq_res["events"][2]["added_rx_gap_us"], 47_500)
        self.assertTrue(seq_res["events"][2]["verified_kernel_gap"])
        self.assertEqual(seq_res["events"][3]["tx_coverage"], "complete")
        self.assertEqual(seq_res["events"][3]["confirmed_sent_missing_seq"], 2)
        self.assertEqual(seq_res["events"][3]["unknown_send_missing_seq"], 0)

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 5.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 1)
        self.assertEqual(utc_res["rx_burst_breakdown"]["kernel_verified_burst"], 2)
        self.assertEqual(utc_res["stall_classifications"]["kernel_verified_hold_or_burst_association"], 3)
        self.assertEqual(utc_res["stall_classifications"]["unverified_rx_hole_association"], 1)
        self.assertEqual(utc_res["confirmed_sent_unrecovered_missing_pkts"], 0)
        self.assertEqual(utc_res["unknown_send_unrecovered_missing_pkts"], 2)

        md = correlate.format_seq_matched_markdown(seq_res)
        txt = correlate.format_seq_matched_text(seq_res)
        for cls in correlate.ATTRIBUTION_CLASSES:
            self.assertIn(cls, md)
            self.assertIn(cls, txt)
        self.assertIn("confirmed_sent=2", md)
        self.assertIn("unknown_send=0", md)
        self.assertIn(seq_res["mechanism_note"], md)
        self.assertIn(seq_res["mechanism_note"], txt)
        for forbidden in ("WireBurstH3", "WireLossH4", "H3:", "H4:"):
            self.assertNotIn(forbidden, md)
            self.assertNotIn(forbidden, txt)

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
            self.assertEqual(seq_json["attribution_counts"]["VerifiedPathHold"], 0)
            self.assertEqual(seq_json["attribution_scope"], "end_to_end_tx_rx_observation")

            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc2 = correlate.main(
                    ["--event-log", str(rx_path), "--stalls", str(stalls_path), "--json"]
                )
            self.assertEqual(rc2, 0)
            utc_json = json.loads(buf2.getvalue())
            self.assertEqual(utc_json["mode"], "utc_association")
            self.assertEqual(utc_json["rx_long_gap_breakdown"]["clock_step"], 1)
            self.assertEqual(utc_json["stall_classifications"]["clock_step_artifact"], 1)

            # Also smoke-test non-JSON human output for both modes.
            buf_text = io.StringIO()
            with redirect_stdout(buf_text):
                self.assertEqual(
                    correlate.main(["--event-log", str(rx_path), "--stalls", str(stalls_path)]), 0
                )
            self.assertIn("utc_association", buf_text.getvalue())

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

        # Sequence-matched mode on the huge hole with 3 TX records runs instantaneously.
        tx_records = _make_tx_records(self.sid, [42, 100, 101], base_ns=self.base_ns)
        seq_res = correlate.analyze_seq_matched(
            tx_records, {"interval_us": 2500.0}, rx_records, rx_summary
        )
        self.assertEqual(seq_res["confirmed_sent_unrecovered_missing_pkts"], 2)
        self.assertEqual(seq_res["unknown_send_unrecovered_missing_pkts"], 9_999_999_996)
        self.assertEqual(
            seq_res["confirmed_sent_unrecovered_missing_pkts"]
            + seq_res["unknown_send_unrecovered_missing_pkts"],
            seq_res["unrecovered_missing_pkts"],
        )
        self.assertEqual(seq_res["attribution_counts"]["UnmatchedTx"], 1)

    def test_pass4_delayed_duplicate_never_becomes_verified_path_hold(self) -> None:
        # Exact localhost repro: seq 0 and seq 1 sent 2.5 ms apart, then duplicate seq 1 arrives 50.139 ms later.
        tx_records = _make_tx_records(self.sid, [0, 1], base_ns=self.base_ns)
        t_dup = self.base_ns + 2_500_000 + 50_139_000
        stalls = [{"start_ns": t_dup - 1_000_000, "end_ns": t_dup + 1_000_000, "peak_ms": 50.1}]

        # Case 1: New clean sink log (emits late_recovery with rx_packet_kind="duplicate", NO spurious rx_long_gap).
        rx_new_sink = [
            {
                "event": "late_recovery",
                "wire_session_id": self.sid,
                "wire_interval_us": 2_500,
                "seq": 1,
                "prev_seq": 1,
                "prev_wire_session_id": self.sid,
                "rx_packet_kind": "duplicate",
                "clock_continuity": True,
                "recovered_missing": False,
                "unix_ns": t_dup,
                "userspace_rx_unix_ns": t_dup,
                "rx_gap_us": 50_139.0,
                "kernel_rx_gap_us": 50_139.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            }
        ]

        # Case 2: Legacy sink log (emits BOTH late_recovery(recovered_missing=false) AND spurious rx_long_gap on seq 1).
        rx_legacy_sink = [
            {
                "event": "late_recovery",
                "wire_session_id": self.sid,
                "wire_interval_us": 2_500,
                "seq": 1,
                "recovered_missing": False,
                "unix_ns": t_dup,
                "userspace_rx_unix_ns": t_dup,
                "rx_gap_us": 50_139.0,
                "kernel_rx_gap_us": 50_139.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "wire_interval_us": 2_500,
                "seq": 1,
                "unix_ns": t_dup,
                "userspace_rx_unix_ns": t_dup,
                "rx_gap_us": 50_139.0,
                "kernel_rx_gap_us": 50_139.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
        ]

        for name, rx_recs, expect_gap_bd in (
            ("new_sink_late_recovery_only", rx_new_sink, 0),
            ("legacy_sink_late_plus_rx_long_gap", rx_legacy_sink, 1),
        ):
            with self.subTest(case=name):
                seq_res = correlate.analyze_seq_matched(
                    tx_records, {"interval_us": 2500.0}, rx_recs, None
                )
                self.assertEqual(seq_res["attribution_counts"]["DuplicateOrReorder"], 1)
                self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)
                self.assertEqual(seq_res["duplicate_rx_packets"], 1)
                ev = seq_res["events"][0]
                self.assertEqual(ev["attribution"], "DuplicateOrReorder")
                self.assertTrue(ev["duplicate_or_reorder"])
                self.assertFalse(ev["rx_adjacency_valid"])
                self.assertEqual(ev["added_rx_gap_us"], 0)
                self.assertFalse(ev["verified_kernel_gap"])

                utc_res = correlate.analyze(
                    [], {"interval_us": 2500.0}, rx_recs, None, stalls, None, 20.0
                )
                self.assertEqual(utc_res["duplicate_rx_packets"], 1)
                self.assertEqual(utc_res["rx_long_gap_breakdown"]["duplicate_or_reorder"], expect_gap_bd)
                self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 0)
                self.assertEqual(utc_res["stall_classifications"]["duplicate_or_reorder_association"], 1)
                self.assertEqual(
                    utc_res["stall_classifications"]["kernel_verified_hold_or_burst_association"], 0
                )
                self.assertEqual(utc_res["stalls"][0]["classification"], "duplicate_or_reorder_association")

        # Also verify backward prev_seq > seq and repeated (sid, seq) on rx_long_gap both -> DuplicateOrReorder.
        tx_more = _make_tx_records(self.sid, list(range(10)), base_ns=self.base_ns)
        t5 = self.base_ns + 5 * self.interval_ns
        rx_extra_dups = [
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 4,
                "prev_seq": 6,  # backward out-of-order!
                "prev_wire_session_id": self.sid,
                "clock_continuity": True,
                "unix_ns": t5,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            },
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 5,
                "prev_seq": 4,
                "prev_wire_session_id": self.sid,
                "rx_packet_kind": "in_order",
                "clock_continuity": True,
                "unix_ns": t5 + 50_000_000,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            },
            {
                # Second rx_long_gap on already-seen seq 5 -> repeated (sid, seq) -> DuplicateOrReorder!
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 5,
                "prev_seq": 4,
                "prev_wire_session_id": self.sid,
                "rx_packet_kind": "in_order",
                "clock_continuity": True,
                "unix_ns": t5 + 100_000_000,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            },
        ]
        extra_res = correlate.analyze_seq_matched(
            tx_more, {"interval_us": 2500.0}, rx_extra_dups, None
        )
        self.assertEqual(extra_res["attribution_counts"]["DuplicateOrReorder"], 2)
        self.assertEqual(extra_res["attribution_counts"]["VerifiedPathHold"], 1)
        self.assertEqual(extra_res["events"][0]["attribution"], "DuplicateOrReorder")
        self.assertEqual(extra_res["events"][1]["attribution"], "VerifiedPathHold")
        self.assertEqual(extra_res["events"][2]["attribution"], "DuplicateOrReorder")
        self.assertEqual(extra_res["events"][2]["added_rx_gap_us"], 0)
        self.assertEqual(extra_res["duplicate_rx_packets"], 1)

    def test_pass4_unknown_adjacency_never_verified_but_still_catches_sender_gap(self) -> None:
        offsets = {s: 47_500_000 for s in range(8, 12)}  # seq 7 -> 8 has 50 ms sender gap
        tx_records = _make_tx_records(
            self.sid, list(range(12)), base_ns=self.base_ns, actual_offset_ns_by_seq=offsets
        )
        t3 = self.base_ns + 3 * self.interval_ns
        t8 = self.base_ns + 8 * self.interval_ns + 47_500_000
        rx_records = [
            {
                # Clean TX, 50 ms kernel RX gap, NO prev_seq -> UnverifiedRxGap (NEVER VerifiedPathHold!)
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 3,
                "unix_ns": t3,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            },
            {
                # 50 ms sender gap WITHOUT prev_seq -> still caught as SenderGap!
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "seq": 8,
                "unix_ns": t8,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 50_000.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            },
        ]
        stalls = [{"start_ns": t3, "end_ns": t3 + 500_000, "peak_ms": 50.0}]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_counts"]["UnverifiedRxGap"], 1)
        self.assertEqual(seq_res["attribution_counts"]["SenderGap"], 1)
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)
        self.assertFalse(seq_res["events"][0]["rx_adjacency_valid"])
        self.assertIsNone(seq_res["events"][0]["prev_seq"])
        self.assertEqual(seq_res["events"][0]["added_rx_gap_us"], 0)
        self.assertEqual(seq_res["events"][1]["attribution"], "SenderGap")

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 2.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["unverified_rx_gap"], 1)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["host_tx_attributed"], 1)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 0)
        self.assertEqual(utc_res["stalls"][0]["classification"], "unverified_rx_gap_association")

    def test_pass4_cross_session_and_broken_clock_continuity_blocked(self) -> None:
        tx_records = _make_tx_records(101, list(range(10)), base_ns=self.base_ns) + _make_tx_records(
            202, list(range(10)), base_ns=self.base_ns + 50_000_000
        )
        t_cross = self.base_ns + 52_500_000
        t_cc = self.base_ns + 10_000_000
        t_pcs = self.base_ns + 15_000_000
        rx_records = [
            {
                # Cross-session gap (prev_wire_session_id=101 != wire_session_id=202) -> UnverifiedRxGap
                "event": "rx_long_gap",
                "wire_session_id": 202,
                "seq": 5,
                "prev_seq": 4,
                "prev_wire_session_id": 101,
                "rx_packet_kind": "in_order",
                "clock_continuity": True,
                "unix_ns": t_cross,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            },
            {
                # clock_continuity=False -> ClockStep
                "event": "rx_long_gap",
                "wire_session_id": 101,
                "seq": 4,
                "prev_seq": 3,
                "prev_wire_session_id": 101,
                "rx_packet_kind": "in_order",
                "clock_continuity": False,
                "unix_ns": t_cc,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            },
            {
                # prev_clock_step=True -> ClockStep
                "event": "rx_long_gap",
                "wire_session_id": 101,
                "seq": 6,
                "prev_seq": 5,
                "prev_wire_session_id": 101,
                "rx_packet_kind": "in_order",
                "prev_clock_step": True,
                "unix_ns": t_pcs,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 20.0,
                "rx_socket_drops": 0,
            },
        ]
        stalls = [
            {"start_ns": t_cross, "end_ns": t_cross + 500_000, "peak_ms": 50.0},
            {"start_ns": t_cc, "end_ns": t_cc + 500_000, "peak_ms": 50.0},
            {"start_ns": t_pcs, "end_ns": t_pcs + 500_000, "peak_ms": 50.0},
        ]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_counts"]["UnverifiedRxGap"], 1)
        self.assertEqual(seq_res["attribution_counts"]["ClockStep"], 2)
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 0)
        self.assertEqual(seq_res["events"][0]["attribution"], "UnverifiedRxGap")
        self.assertFalse(seq_res["events"][0]["rx_adjacency_valid"])
        self.assertEqual(seq_res["events"][0]["added_rx_gap_us"], 0)
        self.assertEqual(seq_res["events"][1]["attribution"], "ClockStep")
        self.assertTrue(seq_res["events"][1]["rx_clock_step"])
        self.assertEqual(seq_res["events"][2]["attribution"], "ClockStep")
        self.assertTrue(seq_res["events"][2]["rx_clock_step"])

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 1.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["unverified_rx_gap"], 1)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["clock_step"], 2)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 0)
        self.assertEqual(utc_res["stalls"][0]["classification"], "unverified_rx_gap_association")
        self.assertEqual(utc_res["stalls"][1]["classification"], "clock_step_artifact")
        self.assertEqual(utc_res["stalls"][2]["classification"], "clock_step_artifact")

    def test_pass4_genuine_delayed_first_arrival_verified_path_hold(self) -> None:
        tx_records = _make_tx_records(self.sid, [0, 1, 2], base_ns=self.base_ns)
        t2 = self.base_ns + 2 * self.interval_ns + 47_500_000
        rx_records = [
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "wire_interval_us": 2_500,
                "seq": 2,
                "prev_seq": 1,
                "prev_wire_session_id": self.sid,
                "rx_packet_kind": "in_order",
                "clock_continuity": True,
                "unix_ns": t2,
                "userspace_rx_unix_ns": t2,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 25.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            }
        ]
        stalls = [{"start_ns": t2, "end_ns": t2 + 500_000, "peak_ms": 50.0}]

        seq_res = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_records, None)
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 1)
        self.assertEqual(seq_res["attribution_counts"]["DuplicateOrReorder"], 0)
        self.assertEqual(seq_res["duplicate_rx_packets"], 0)
        ev = seq_res["events"][0]
        self.assertEqual(ev["attribution"], "VerifiedPathHold")
        self.assertEqual(ev["prev_seq"], 1)
        self.assertTrue(ev["rx_adjacency_valid"])
        self.assertFalse(ev["duplicate_or_reorder"])
        self.assertEqual(ev["session_interval_us"], 2_500)
        self.assertEqual(ev["added_rx_gap_us"], 47_500)
        self.assertTrue(ev["verified_kernel_gap"])

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, stalls, None, 5.0)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 1)
        self.assertEqual(
            utc_res["stall_classifications"]["kernel_verified_hold_or_burst_association"], 1
        )

    def test_pass4_mixed_cadence_per_session_scoring_and_explicit_override_guard(self) -> None:
        # Session 101 at 2500 us + Session 202 at 10000 us in a single capture.
        tx_101 = _make_tx_records(101, list(range(10)), base_ns=self.base_ns, interval_ns=2_500_000)
        tx_202 = _make_tx_records(
            202, list(range(10)), base_ns=self.base_ns + 100_000_000, interval_ns=10_000_000
        )
        tx_records = tx_101 + tx_202

        t_101 = self.base_ns + 5 * 2_500_000 + 47_500_000
        t_202 = self.base_ns + 100_000_000 + 5 * 10_000_000
        rx_records = [
            {
                # Genuine 50 ms hold in 2500 us session -> VerifiedPathHold
                "event": "rx_long_gap",
                "wire_session_id": 101,
                "wire_interval_us": 2_500,
                "seq": 5,
                "prev_seq": 4,
                "prev_wire_session_id": 101,
                "rx_packet_kind": "in_order",
                "clock_continuity": True,
                "unix_ns": t_101,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 25.0,
                "rx_socket_drops": 0,
            },
            {
                # Ordinary 10 ms packet spacing in 10000 us session -> Clean (NOT SenderGap!)
                "event": "rx_long_gap",
                "wire_session_id": 202,
                "wire_interval_us": 10_000,
                "seq": 5,
                "prev_seq": 4,
                "prev_wire_session_id": 202,
                "rx_packet_kind": "in_order",
                "clock_continuity": True,
                "unix_ns": t_202,
                "rx_gap_us": 10_000.0,
                "kernel_rx_gap_us": 10_000.0,
                "tx_gap_us": 10_000.0,
                "rx_queue_delay_us": 25.0,
                "rx_socket_drops": 0,
            },
        ]

        # 1. Default per-session scoring (interval_us=None):
        seq_res = correlate.analyze_seq_matched(
            tx_records, {"interval_us": 2500.0}, rx_records, None, interval_us=None
        )
        self.assertTrue(seq_res["mixed_cadence_detected"])
        self.assertEqual(seq_res["session_thresholds_us"]["101"]["expected_interval_us"], 2_500)
        self.assertEqual(seq_res["session_thresholds_us"]["101"]["rx_gap_threshold_us"], 5_000)
        self.assertEqual(seq_res["session_thresholds_us"]["202"]["expected_interval_us"], 10_000)
        self.assertEqual(seq_res["session_thresholds_us"]["202"]["rx_gap_threshold_us"], 20_000)
        self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 1)
        self.assertEqual(seq_res["attribution_counts"]["Clean"], 1)
        self.assertEqual(seq_res["attribution_counts"]["SenderGap"], 0)
        self.assertEqual(seq_res["events"][0]["attribution"], "VerifiedPathHold")
        self.assertEqual(seq_res["events"][0]["session_interval_us"], 2_500)
        self.assertEqual(seq_res["events"][1]["attribution"], "Clean")
        self.assertEqual(seq_res["events"][1]["session_interval_us"], 10_000)

        utc_res = correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, [], None, 5.0)
        self.assertTrue(utc_res["mixed_cadence_detected"])
        self.assertEqual(utc_res["session_thresholds_us"]["101"]["expected_interval_us"], 2_500)
        self.assertEqual(utc_res["session_thresholds_us"]["202"]["expected_interval_us"], 10_000)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 1)
        self.assertEqual(utc_res["rx_long_gap_breakdown"]["host_tx_attributed"], 0)

        # 2. Explicit conflicting --interval-us 2500 raises ValueError in both modes and exits non-zero in CLI.
        with self.assertRaises(ValueError) as ctx:
            correlate.analyze_seq_matched(
                tx_records, {"interval_us": 2500.0}, rx_records, None, interval_us=2500.0
            )
        self.assertIn("202", str(ctx.exception))
        self.assertIn("10000", str(ctx.exception))

        with self.assertRaises(ValueError):
            correlate.analyze([], {"interval_us": 2500.0}, rx_records, None, [], 2500.0, 5.0)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            tx_path = tmp_dir / "mixed-tx.jsonl"
            rx_path = tmp_dir / "mixed-rx.jsonl"
            tx_path.write_text("\n".join(json.dumps(r) for r in tx_records) + "\n", encoding="utf-8")
            rx_path.write_text("\n".join(json.dumps(r) for r in rx_records) + "\n", encoding="utf-8")

            err_buf = io.StringIO()
            with redirect_stdout(io.StringIO()):
                orig_stderr = sys.stderr
                sys.stderr = err_buf
                try:
                    with self.assertRaises(SystemExit) as sysex:
                        correlate.main(
                            [
                                "--tx-log",
                                str(tx_path),
                                "--rx-log",
                                str(rx_path),
                                "--interval-us",
                                "2500",
                                "--json",
                            ]
                        )
                finally:
                    sys.stderr = orig_stderr
            self.assertNotEqual(sysex.exception.code, 0)
            self.assertIn("wire_interval_us=10000", err_buf.getvalue())

        # 3. Fail-closed checks: conflicting wire_interval_us within one session & wire vs TX step conflict.
        bad_intra_rx = [
            {"event": "rx_packet", "wire_session_id": 101, "wire_interval_us": 2_500, "seq": 1},
            {"event": "rx_packet", "wire_session_id": 101, "wire_interval_us": 10_000, "seq": 2},
        ]
        with self.assertRaises(ValueError):
            correlate.analyze_seq_matched(tx_101, None, bad_intra_rx, None)

        bad_tx_vs_wire_rx = [
            {"event": "rx_packet", "wire_session_id": 101, "wire_interval_us": 10_000, "seq": 1},
        ]
        with self.assertRaises(ValueError):
            correlate.analyze_seq_matched(tx_101, None, bad_tx_vs_wire_rx, None)

    def test_combined_delayed_first_arrival_plus_later_duplicate_preserves_hold_and_counts_duplicate(
        self,
    ) -> None:
        # Exact combined regression: seq 0, seq 1 ~2.5 ms apart, delayed first arrival of seq 2
        # (~50 ms hold, in_order, prev_seq=1), THEN duplicate seq 2 (~50 ms later, duplicate, prev_seq=2).
        tx_records = _make_tx_records(self.sid, [0, 1, 2], base_ns=self.base_ns)
        t_hold = self.base_ns + 52_500_000
        t_dup = t_hold + 50_000_000
        stalls = [{"start_ns": t_hold - 5_000_000, "end_ns": t_hold + 5_000_000, "peak_ms": 50.2}]

        # 1. Clean sink log with rx_receipt_id & rx_packet_kind (first arrival + later duplicate).
        rx_new_combined = [
            {
                "event": "rx_long_gap",
                "rx_receipt_id": 3,
                "wire_session_id": self.sid,
                "wire_interval_us": 2_500,
                "seq": 2,
                "prev_seq": 1,
                "prev_wire_session_id": self.sid,
                "rx_packet_kind": "in_order",
                "clock_continuity": True,
                "t_ns": 52_500_000,
                "unix_ns": t_hold,
                "userspace_rx_unix_ns": t_hold,
                "rx_gap_us": 50_234.0,
                "kernel_rx_gap_us": 50_234.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 25.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
            {
                "event": "late_recovery",
                "rx_receipt_id": 4,
                "wire_session_id": self.sid,
                "wire_interval_us": 2_500,
                "seq": 2,
                "prev_seq": 2,
                "prev_wire_session_id": self.sid,
                "rx_packet_kind": "duplicate",
                "clock_continuity": True,
                "recovered_missing": False,
                "t_ns": 102_500_000,
                "unix_ns": t_dup,
                "userspace_rx_unix_ns": t_dup,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "rx_queue_delay_us": 25.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
        ]

        # 2. Legacy combined log (no rx_receipt_id/rx_packet_kind): first seq 2 emitted rx_long_gap
        # at t_hold (prev_seq=1), duplicate seq 2 emitted BOTH late_recovery and rx_long_gap at t_dup.
        rx_legacy_combined = [
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "wire_interval_us": 2_500,
                "seq": 2,
                "prev_seq": 1,
                "prev_wire_session_id": self.sid,
                "clock_continuity": True,
                "t_ns": 52_500_000,
                "unix_ns": t_hold,
                "userspace_rx_unix_ns": t_hold,
                "rx_gap_us": 50_234.0,
                "kernel_rx_gap_us": 50_234.0,
                "tx_gap_us": 2_500.0,
                "rx_queue_delay_us": 25.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
            {
                "event": "late_recovery",
                "wire_session_id": self.sid,
                "wire_interval_us": 2_500,
                "seq": 2,
                "recovered_missing": False,
                "t_ns": 102_500_000,
                "unix_ns": t_dup,
                "userspace_rx_unix_ns": t_dup,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "rx_queue_delay_us": 25.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
            {
                "event": "rx_long_gap",
                "wire_session_id": self.sid,
                "wire_interval_us": 2_500,
                "seq": 2,
                "t_ns": 102_500_000,
                "unix_ns": t_dup,
                "userspace_rx_unix_ns": t_dup,
                "rx_gap_us": 50_000.0,
                "kernel_rx_gap_us": 50_000.0,
                "rx_queue_delay_us": 25.0,
                "rx_socket_drops": 0,
                "attribution": "on_time",
            },
        ]

        for name, rx_recs, expect_dup_gap_bd in (
            ("new_sink_combined", rx_new_combined, 0),
            ("legacy_sink_combined", rx_legacy_combined, 1),
        ):
            with self.subTest(case=name):
                seq_res = correlate.analyze_seq_matched(
                    tx_records, {"interval_us": 2500.0}, rx_recs, None
                )
                self.assertEqual(seq_res["attribution_counts"]["VerifiedPathHold"], 1)
                self.assertEqual(seq_res["attribution_counts"]["DuplicateOrReorder"], 1)
                self.assertEqual(seq_res["duplicate_rx_packets"], 1)
                hold_ev = next(e for e in seq_res["events"] if e["attribution"] == "VerifiedPathHold")
                dup_ev = next(e for e in seq_res["events"] if e["attribution"] == "DuplicateOrReorder")
                self.assertEqual(hold_ev["seq"], 2)
                self.assertEqual(hold_ev["prev_seq"], 1)
                self.assertTrue(hold_ev["rx_adjacency_valid"])
                self.assertFalse(hold_ev["duplicate_or_reorder"])
                self.assertEqual(hold_ev["added_rx_gap_us"], 47_734)
                self.assertEqual(dup_ev["seq"], 2)
                self.assertTrue(dup_ev["duplicate_or_reorder"])
                self.assertFalse(dup_ev["rx_adjacency_valid"])
                self.assertEqual(dup_ev["added_rx_gap_us"], 0)

                # Even with pad_ms=250 spanning BOTH t_hold and t_dup, the separate duplicate must
                # NOT erase the verified first-arrival hold association!
                utc_res = correlate.analyze(
                    [], {"interval_us": 2500.0}, rx_recs, None, stalls, None, 250.0
                )
                self.assertEqual(utc_res["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"], 1)
                self.assertEqual(utc_res["rx_long_gap_breakdown"]["duplicate_or_reorder"], expect_dup_gap_bd)
                self.assertEqual(utc_res["duplicate_rx_packets"], 1)
                self.assertEqual(
                    utc_res["stall_classifications"]["kernel_verified_hold_or_burst_association"], 1
                )
                self.assertEqual(
                    utc_res["stall_classifications"]["duplicate_or_reorder_association"], 0
                )
                self.assertGreaterEqual(utc_res["stalls"][0]["duplicate_or_reorder_events"], 1)

        # 3. Multiple subsequent duplicates after a delayed first arrival still yield 1 hold + 2 duplicates.
        rx_two_dups = list(rx_new_combined) + [
            {
                **rx_new_combined[1],
                "rx_receipt_id": 5,
                "t_ns": 152_500_000,
                "unix_ns": t_dup + 50_000_000,
                "userspace_rx_unix_ns": t_dup + 50_000_000,
            }
        ]
        seq_two = correlate.analyze_seq_matched(tx_records, {"interval_us": 2500.0}, rx_two_dups, None)
        self.assertEqual(seq_two["attribution_counts"]["VerifiedPathHold"], 1)
        self.assertEqual(seq_two["attribution_counts"]["DuplicateOrReorder"], 2)
        self.assertEqual(seq_two["duplicate_rx_packets"], 2)

        # 4. Direct unit check of pure is_companion_duplicate_receipt mirror.
        self.assertFalse(correlate.is_companion_duplicate_receipt(True, True, True, True, True))
        self.assertFalse(correlate.is_companion_duplicate_receipt(True, False, True, False, True))
        self.assertTrue(correlate.is_companion_duplicate_receipt(True, False, True, True, False))
        self.assertTrue(correlate.is_companion_duplicate_receipt(True, False, False, False, True))
        self.assertFalse(correlate.is_companion_duplicate_receipt(True, False, False, False, False))


if __name__ == "__main__":
    unittest.main()
