#!/usr/bin/env python3
"""Correlate sprinkler TX logs, sink RX logs, and optional stall windows.

Supports two modes:
  1. Sequence-matched mode (--tx-log <path> --rx-log <path>):
     Joins per-packet TX send records with RX event/burst/packet records by
     (session_id, seq), attributing every event into one of ten deterministic
     classes matching `crates/sprinkler-core/src/correlate.rs`:
       - RxSocketDrop     : receiver kernel UDP socket drop (SO_RXQ_OVFL > 0)
       - ClockStep        : receiver wall-clock step or kernel/userspace inversion
       - LateTx           : matched sender pause/slip (send_late_us > tx_late_threshold_us)
       - VmReadDelay      : receiver kernel->userspace queue delay (> vm_queue_threshold_us)
       - UnmatchedTx      : anomalous RX gap or missing seq without a matching TX record
       - WireLossH4       : clean matched TX & RX host, unrecovered missing seq after drain
       - RecoveredReorder : apparent missing hole fully recovered after drain
       - WireBurstH3      : clean matched TX & RX host, 0 unrecovered loss, verified burst/kernel hold
       - UnverifiedRxGap  : application-only RX gap without verified burst or kernel-gap confirmation
       - Clean            : all measurements within thresholds

  2. Legacy UTC correlation mode (--gap-log/--tx-gaps, --event-log/--rx-events, --stalls):
     Separates host TX pauses, RX host/clock artifacts, unrecovered path loss,
     recovered reorders, verified zero-loss holds, and unverified RX gaps by UTC timestamp.

Zero external dependencies (Python 3.9+ stdlib only).
"""

from __future__ import annotations

import argparse
import bisect
import csv
import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ATTRIBUTION_CLASSES = (
    "Clean",
    "LateTx",
    "VmReadDelay",
    "ClockStep",
    "RxSocketDrop",
    "UnmatchedTx",
    "RecoveredReorder",
    "UnverifiedRxGap",
    "WireBurstH3",
    "WireLossH4",
)


def parse_utc_ns(ts: str) -> int:
    s = ts.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    # Python datetime handles up to microseconds; preserve nanoseconds manually.
    if "." in s:
        head, rest = s.split(".", 1)
        tz_pos = max(rest.find("+"), rest.find("-"))
        frac = rest[:tz_pos] if tz_pos != -1 else rest
        tz = rest[tz_pos:] if tz_pos != -1 else "+00:00"
        ns_frac = int((frac + "000000000")[:9])
        dt = datetime.fromisoformat(f"{head}{tz}").astimezone(timezone.utc)
        return int(dt.timestamp()) * 1_000_000_000 + ns_frac
    dt = datetime.fromisoformat(s).astimezone(timezone.utc)
    return int(dt.timestamp()) * 1_000_000_000


def load_jsonl(path: Path) -> tuple[list[dict[str, Any]], dict[str, Any] | None]:
    records: list[dict[str, Any]] = []
    summary: dict[str, Any] | None = None
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            if "summary" in obj and len(obj) == 1:
                summary = obj["summary"]
            else:
                records.append(obj)
    return records, summary


def load_stalls(path: Path) -> list[dict[str, Any]]:
    stalls: list[dict[str, Any]] = []
    if path.suffix.lower() == ".jsonl":
        recs, _ = load_jsonl(path)
        for r in recs:
            start_ns = r.get("start_unix_ns") or parse_utc_ns(r["start_utc"])
            end_ns = r.get("end_unix_ns") or (
                parse_utc_ns(r["end_utc"])
                if "end_utc" in r
                else start_ns + int(float(r.get("duration_ms", r.get("peak_ms", 0.0))) * 1_000_000)
            )
            stalls.append(
                {
                    "start_ns": int(start_ns),
                    "end_ns": int(end_ns),
                    "peak_ms": float(r.get("peak_ms", 0.0)),
                    "raw": r,
                }
            )
    else:
        with path.open("r", encoding="utf-8", newline="") as fh:
            for row in csv.DictReader(fh):
                utc_key = next(
                    (k for k in ("start_utc", "utc", "timestamp_utc") if k in row and row[k]),
                    None,
                )
                if not utc_key:
                    continue
                start_ns = parse_utc_ns(row[utc_key])
                dur_ms = float(row.get("duration_ms") or row.get("peak_ms") or 0.0)
                stalls.append(
                    {
                        "start_ns": start_ns,
                        "end_ns": start_ns + int(dur_ms * 1_000_000),
                        "peak_ms": float(row.get("peak_ms") or dur_ms),
                        "raw": row,
                    }
                )
    return stalls


# ---------------------------------------------------------------------------
# Pure attribution logic mirroring crates/sprinkler-core/src/correlate.rs
# ---------------------------------------------------------------------------


def compute_send_late_us(actual_ns: int, scheduled_ns: int) -> int:
    return max(0, actual_ns - scheduled_ns) // 1_000


def compute_gap_excess_us(rx_delta_us: int, expected_interval_us: int) -> int:
    return max(0, rx_delta_us - expected_interval_us)


def compute_burst_compression_us(tx_span_us: int, rx_span_us: int) -> int:
    return max(0, tx_span_us - rx_span_us)


def is_compressed_burst(tx_span_us: int, rx_span_us: int, packet_count: int) -> bool:
    if packet_count < 3:
        return False
    if tx_span_us <= rx_span_us:
        return False
    return rx_span_us * 4 <= tx_span_us


def classify_event(
    send_late_us: int,
    rx_delta_us: int,
    rx_queue_delay_us: int,
    missing_seq: int,
    recovered_seq: int,
    rx_socket_drops: int,
    rx_clock_step: bool,
    tx_matched: bool,
    verified_wire_timing: bool,
    tx_late_threshold_us: int,
    rx_gap_threshold_us: int,
    vm_queue_threshold_us: int,
) -> str:
    if rx_socket_drops > 0:
        return "RxSocketDrop"
    if rx_clock_step:
        return "ClockStep"
    if tx_matched and send_late_us > tx_late_threshold_us:
        return "LateTx"
    if rx_queue_delay_us > vm_queue_threshold_us:
        return "VmReadDelay"
    if not tx_matched and (missing_seq > 0 or rx_delta_us > rx_gap_threshold_us):
        return "UnmatchedTx"
    if missing_seq > 0:
        return "WireLossH4"
    if recovered_seq > 0 and not verified_wire_timing:
        return "RecoveredReorder"
    if rx_delta_us > rx_gap_threshold_us:
        if verified_wire_timing:
            return "WireBurstH3"
        return "UnverifiedRxGap"
    if recovered_seq > 0:
        return "RecoveredReorder"
    return "Clean"


def is_wire_attributed(cls: str) -> bool:
    return cls in ("WireBurstH3", "WireLossH4")


def is_host_attributed(cls: str) -> bool:
    return cls in ("LateTx", "VmReadDelay", "ClockStep", "RxSocketDrop")


def is_indeterminate(cls: str) -> bool:
    return cls in ("UnmatchedTx", "RecoveredReorder", "UnverifiedRxGap")


# ---------------------------------------------------------------------------
# Shared RX metadata extraction & exact offline (sid, seq) hole reconciliation
# ---------------------------------------------------------------------------


def _extract_rx_session_id(rec: dict[str, Any], default_sid: int | None = None) -> int | None:
    raw_sid = rec.get("wire_session_id")
    if raw_sid is None:
        raw_sid = rec.get("session_id")
    if raw_sid is not None:
        return int(raw_sid)
    return default_sid


def _extract_kernel_rx_unix_ns(rec: dict[str, Any]) -> int | None:
    for key in ("kernel_rx_unix_ns", "kernel_unix_ns", "so_timestamp_ns"):
        val = rec.get(key)
        if val is not None:
            return int(val)
    return None


def _extract_userspace_rx_unix_ns(rec: dict[str, Any]) -> int | None:
    val = rec.get("userspace_rx_unix_ns")
    if val is None:
        val = rec.get("unix_ns")
    if val is not None:
        return int(val)
    return None


def _extract_event_unix_ns(rec: dict[str, Any]) -> int | None:
    val = rec.get("unix_ns")
    if val is None:
        val = rec.get("userspace_rx_unix_ns")
    if val is not None:
        return int(val)
    return None


def _extract_rx_queue_delay_us(rec: dict[str, Any]) -> int:
    if rec.get("rx_queue_delay_us") is not None:
        return max(0, int(round(float(rec["rx_queue_delay_us"]))))
    kernel_ns = _extract_kernel_rx_unix_ns(rec)
    user_ns = _extract_userspace_rx_unix_ns(rec)
    if kernel_ns is not None and user_ns is not None:
        return max(0, user_ns - kernel_ns) // 1_000
    return 0


def _extract_rx_socket_drops(rec: dict[str, Any]) -> int:
    for key in ("rx_socket_drops", "so_rxq_ovfl", "socket_drops"):
        val = rec.get(key)
        if val is not None:
            return max(0, int(val))
    return 0


def _extract_rx_clock_step(rec: dict[str, Any]) -> bool:
    if rec.get("attribution") == "clock_step":
        return True
    if rec.get("clock_step") is True:
        return True
    raw_qd = rec.get("rx_queue_delay_us")
    if raw_qd is not None and float(raw_qd) < 0.0:
        return True
    kernel_ns = _extract_kernel_rx_unix_ns(rec)
    user_ns = _extract_userspace_rx_unix_ns(rec)
    if kernel_ns is not None and user_ns is not None and user_ns < kernel_ns:
        return True
    return False


def _is_rx_socket_drop_event(rec: dict[str, Any]) -> bool:
    return _extract_rx_socket_drops(rec) > 0 or rec.get("attribution") == "rx_socket_drop"


def _is_rx_host_event(rec: dict[str, Any], vm_queue_threshold_us: float) -> bool:
    if _is_rx_socket_drop_event(rec):
        return True
    if rec.get("attribution") == "vm_read_delay":
        return True
    return _extract_rx_queue_delay_us(rec) > vm_queue_threshold_us


def _tx_send_late_us(tx_rec: dict[str, Any]) -> int:
    if tx_rec.get("send_late_us") is not None:
        return max(0, int(round(float(tx_rec["send_late_us"]))))
    actual = tx_rec.get("actual_unix_ns")
    sched = tx_rec.get("scheduled_unix_ns")
    if actual is not None and sched is not None:
        return compute_send_late_us(int(actual), int(sched))
    return 0


def _resolve_interval_us(
    interval_us: float | None,
    tx_summary: dict[str, Any] | None,
    rx_summary: dict[str, Any] | None,
) -> float:
    if interval_us is not None:
        return float(interval_us)
    if tx_summary is not None and tx_summary.get("interval_us") is not None:
        return float(tx_summary["interval_us"])
    if rx_summary is not None and rx_summary.get("wire_interval_us") is not None:
        return float(rx_summary["wire_interval_us"])
    return 2500.0


def _merge_intervals(raw: list[tuple[int, int]]) -> list[tuple[int, int]]:
    if not raw:
        return []
    ordered = sorted(raw)
    merged: list[tuple[int, int]] = [ordered[0]]
    for lo, hi in ordered[1:]:
        prev_lo, prev_hi = merged[-1]
        if lo <= prev_hi + 1:
            if hi > prev_hi:
                merged[-1] = (prev_lo, hi)
        else:
            merged.append((lo, hi))
    return merged


def _in_intervals(intervals: list[tuple[int, int]], starts: list[int], seq: int) -> bool:
    if not intervals:
        return False
    idx = bisect.bisect_right(starts, seq) - 1
    return idx >= 0 and seq <= intervals[idx][1]


def _count_in_sorted(sorted_seqs: list[int], lo: int, hi: int) -> int:
    if not sorted_seqs or hi < lo:
        return 0
    return bisect.bisect_right(sorted_seqs, hi) - bisect.bisect_left(sorted_seqs, lo)


def reconcile_missing_holes(
    rx_records: list[dict[str, Any]],
    rx_summary: dict[str, Any] | None = None,
    default_sid: int | None = None,
) -> dict[str, Any]:
    """Reconcile exact (sid, seq) receipts against observed missing_seq holes.

    Runs independently of the live sink's bounded ledger `recovered_missing` boolean,
    deduplicating receipts by `(sid, seq)` and only crediting sequences that match an
    observed missing hole in that exact session. Uses merged `[lo, hi]` intervals so
    arbitrarily large sequence jumps reconcile in O(events log events) time and memory.
    """
    raw_holes_by_sid: dict[int | None, list[tuple[int, int]]] = {}
    received_by_sid: dict[int | None, set[int]] = {}
    live_recovered_true: set[tuple[int | None, int]] = set()
    live_recovered_false: set[tuple[int | None, int]] = set()
    session_resets = 0
    stale_session_packets = 0
    late_recoveries = 0

    for rec in rx_records:
        ev = rec.get("event")
        if ev == "session_reset":
            session_resets += 1
        elif ev == "missing_seq":
            sid = _extract_rx_session_id(rec, default_sid)
            raw_lo = rec.get("from_seq")
            if raw_lo is None:
                raw_lo = rec.get("seq", 0)
            raw_hi = rec.get("to_seq")
            if raw_hi is None:
                raw_hi = raw_lo
            lo = int(raw_lo)
            hi = int(raw_hi)
            if hi >= lo:
                raw_holes_by_sid.setdefault(sid, []).append((lo, hi))
        elif ev in ("late_recovery", "stale_session_packet"):
            if ev == "late_recovery":
                late_recoveries += 1
            else:
                stale_session_packets += 1
            if rec.get("seq") is not None:
                sid = _extract_rx_session_id(rec, default_sid)
                seq = int(rec["seq"])
                received_by_sid.setdefault(sid, set()).add(seq)
                rm = rec.get("recovered_missing")
                if rm is True:
                    live_recovered_true.add((sid, seq))
                elif rm is False:
                    live_recovered_false.add((sid, seq))
        elif ev in ("rx_packet", None) and rec.get("seq") is not None:
            sid = _extract_rx_session_id(rec, default_sid)
            received_by_sid.setdefault(sid, set()).add(int(rec["seq"]))

    observed_intervals_by_sid: dict[int | None, list[tuple[int, int]]] = {}
    observed_starts_by_sid: dict[int | None, list[int]] = {}
    reconciled_by_sid: dict[int | None, set[int]] = {}
    reconciled_sorted_by_sid: dict[int | None, list[int]] = {}
    observed_missing_pkts = 0
    reconciled_missing_pkts = 0
    unrecovered_missing_pkts = 0
    implicit_overflow = False

    for sid, raw_ranges in raw_holes_by_sid.items():
        merged = _merge_intervals(raw_ranges)
        starts = [lo for lo, _ in merged]
        observed_intervals_by_sid[sid] = merged
        observed_starts_by_sid[sid] = starts
        sid_observed = sum(hi - lo + 1 for lo, hi in merged)
        observed_missing_pkts += sid_observed

        recvd = received_by_sid.get(sid, set())
        reconciled = {seq for seq in recvd if _in_intervals(merged, starts, seq)}
        reconciled_by_sid[sid] = reconciled
        reconciled_sorted_by_sid[sid] = sorted(reconciled)
        reconciled_missing_pkts += len(reconciled)
        unrecovered_missing_pkts += sid_observed - len(reconciled)
        for seq in reconciled:
            key = (sid, seq)
            if key in live_recovered_false and key not in live_recovered_true:
                implicit_overflow = True

    summary_overflow = False
    if rx_summary is not None:
        summary_overflow = (
            bool(rx_summary.get("loss_accounting_provisional"))
            or int(rx_summary.get("closing_ledger_overflow", 0) or 0) > 0
            or int(rx_summary.get("missing_window_overflow", 0) or 0) > 0
        )

    return {
        "observed_intervals_by_sid": observed_intervals_by_sid,
        "observed_starts_by_sid": observed_starts_by_sid,
        "received_by_sid": received_by_sid,
        "reconciled_by_sid": reconciled_by_sid,
        "reconciled_sorted_by_sid": reconciled_sorted_by_sid,
        "observed_missing_pkts": observed_missing_pkts,
        "reconciled_missing_pkts": reconciled_missing_pkts,
        "unrecovered_missing_pkts": unrecovered_missing_pkts,
        "live_ledger_overflow_detected": bool(summary_overflow or implicit_overflow),
        "session_resets": session_resets,
        "stale_session_packets": stale_session_packets,
        "late_recoveries": late_recoveries,
    }


def _preceding_hole_counts(
    recon: dict[str, Any],
    sid: int | None,
    seq: int,
    lookback: int = 16,
) -> tuple[int, int]:
    intervals = recon["observed_intervals_by_sid"].get(sid)
    if not intervals:
        return 0, 0
    starts = recon["observed_starts_by_sid"][sid]
    reconciled = recon["reconciled_by_sid"].get(sid, set())
    capped = min(max(lookback, 0), 4096)
    lo = max(0, seq - capped)
    unrec = 0
    recov = 0
    for s in range(lo, seq):
        if _in_intervals(intervals, starts, s):
            if s in reconciled:
                recov += 1
            else:
                unrec += 1
    return unrec, recov


# ---------------------------------------------------------------------------
# Sequence-matched TX/RX correlator (--tx-log + --rx-log)
# ---------------------------------------------------------------------------


def analyze_seq_matched(
    tx_records: list[dict[str, Any]],
    tx_summary: dict[str, Any] | None,
    rx_records: list[dict[str, Any]],
    rx_summary: dict[str, Any] | None,
    interval_us: float | None = None,
    tx_late_threshold_us: float | None = None,
    rx_gap_threshold_us: float | None = None,
    vm_queue_threshold_us: float | None = None,
) -> dict[str, Any]:
    interval_us = _resolve_interval_us(interval_us, tx_summary, rx_summary)

    expected_interval_us = int(round(interval_us))
    tx_late_th = int(round(tx_late_threshold_us if tx_late_threshold_us is not None else interval_us))
    rx_gap_th = int(round(rx_gap_threshold_us if rx_gap_threshold_us is not None else interval_us * 2.0))
    vm_queue_th = int(round(vm_queue_threshold_us if vm_queue_threshold_us is not None else interval_us))

    tx_by_session_seq: dict[tuple[int, int], dict[str, Any]] = {}
    tx_by_seq: dict[int, list[dict[str, Any]]] = {}
    sessions_seen: set[int] = set()

    for rec in tx_records:
        if "seq" not in rec or rec["seq"] is None:
            continue
        seq = int(rec["seq"])
        sess = int(rec.get("session_id", 0))
        sessions_seen.add(sess)
        tx_by_session_seq[(sess, seq)] = rec
        tx_by_seq.setdefault(seq, []).append(rec)

    sole_session: int | None = next(iter(sessions_seen)) if len(sessions_seen) == 1 else None

    def match_tx(rx_rec: dict[str, Any], seq: int) -> tuple[dict[str, Any] | None, int | None]:
        rx_sess = rx_rec.get("wire_session_id")
        if rx_sess is None:
            rx_sess = rx_rec.get("session_id")
        if rx_sess is not None:
            sid = int(rx_sess)
            return tx_by_session_seq.get((sid, seq)), sid
        if sole_session is not None:
            return tx_by_session_seq.get((sole_session, seq)), sole_session
        candidates = tx_by_seq.get(seq)
        if not candidates:
            return None, None
        rx_unix = _extract_event_unix_ns(rx_rec)
        if rx_unix is not None:
            best = min(
                candidates,
                key=lambda c: abs(int(c.get("actual_unix_ns", 0)) - rx_unix),
            )
            return best, int(best.get("session_id", 0))
        first = candidates[0]
        return first, int(first.get("session_id", 0))

    recon = reconcile_missing_holes(rx_records, rx_summary=rx_summary, default_sid=sole_session)
    reconciled_sorted_by_sid = recon["reconciled_sorted_by_sid"]

    counts = {cls: 0 for cls in ATTRIBUTION_CLASSES}
    events_out: list[dict[str, Any]] = []
    matched_by_seq = 0
    unmatched_rx = 0

    for rec in rx_records:
        ev = rec.get("event")
        if ev in ("session_reset", "stale_session_packet", "late_recovery"):
            continue

        rx_sid = _extract_rx_session_id(rec, sole_session)
        rx_queue_delay_us = _extract_rx_queue_delay_us(rec)
        rx_socket_drops = _extract_rx_socket_drops(rec)
        rx_clock_step = _extract_rx_clock_step(rec)
        burst_compression_us = 0
        compressed_burst = False
        verified_wire_timing = False
        recovered_seq = 0

        if ev == "missing_seq":
            raw_lo = rec.get("from_seq")
            if raw_lo is None:
                raw_lo = rec.get("seq", 0)
            raw_hi = rec.get("to_seq")
            if raw_hi is None:
                raw_hi = raw_lo
            lo = int(raw_lo)
            hi = int(raw_hi)
            seq = lo
            tx_rec, sid = match_tx(rec, lo)
            # Check if any TX record in [lo..=hi] had late TX send.
            send_late_us = _tx_send_late_us(tx_rec) if tx_rec is not None else 0
            if tx_rec is not None and sid is not None and hi > lo:
                for s in range(lo + 1, min(hi + 1, lo + 513)):
                    other = tx_by_session_seq.get((sid, s))
                    if other is not None:
                        send_late_us = max(send_late_us, _tx_send_late_us(other))
            recov_sorted = reconciled_sorted_by_sid.get(rx_sid, [])
            total_in_range = max(0, hi - lo + 1)
            recovered_seq = _count_in_sorted(recov_sorted, lo, hi)
            missing_seq = max(0, total_in_range - recovered_seq)
            raw_rx_delta = rec.get("rx_delta_us")
            if raw_rx_delta is None:
                raw_rx_delta = rec.get("rx_gap_us")
            rx_delta_us = int(round(float(raw_rx_delta or 0)))
            verified_wire_timing = False
        elif ev == "rx_burst":
            raw_seq = rec.get("seq")
            if raw_seq is None:
                raw_seq = rec.get("from_seq")
            if raw_seq is None:
                continue
            seq = int(raw_seq)
            tx_rec, sid = match_tx(rec, seq)
            send_late_us = _tx_send_late_us(tx_rec) if tx_rec is not None else 0
            tx_span_us = int(round(float(rec.get("tx_span_us") or 0)))
            raw_rx_span = rec.get("burst_span_us")
            if raw_rx_span is None:
                raw_rx_span = rec.get("rx_span_us")
            rx_span_us = int(round(float(raw_rx_span or 0)))
            burst_count = int(rec.get("burst_count") or 0)
            burst_compression_us = compute_burst_compression_us(tx_span_us, rx_span_us)
            compressed_burst = is_compressed_burst(tx_span_us, rx_span_us, burst_count)
            raw_kernel_gap = rec.get("kernel_rx_gap_us")
            kernel_compressed = (
                not rx_clock_step
                and raw_kernel_gap is not None
                and 0.0 <= float(raw_kernel_gap) < (expected_interval_us / 4.0)
                and burst_count >= 3
            )
            verified_wire_timing = (not rx_clock_step) and (compressed_burst or kernel_compressed)

            explicit_rx_delta = rec.get("rx_delta_us")
            if explicit_rx_delta is None:
                explicit_rx_delta = rec.get("rx_gap_us")
            if explicit_rx_delta is not None:
                rx_delta_us = int(round(float(explicit_rx_delta)))
            elif verified_wire_timing:
                rx_delta_us = max(tx_span_us, rx_gap_th + 1)
            else:
                rx_delta_us = tx_span_us

            if rec.get("missing_seq") is not None:
                missing_seq = max(0, int(rec["missing_seq"]))
                recovered_seq = max(0, int(rec.get("recovered_seq") or 0))
            else:
                lookback = max(burst_count, 16)
                missing_seq, recovered_seq = _preceding_hole_counts(
                    recon, rx_sid, seq, lookback=lookback
                )
        else:
            # rx_long_gap or per-packet RX record
            if "seq" not in rec or rec["seq"] is None:
                continue
            seq = int(rec["seq"])
            tx_rec, sid = match_tx(rec, seq)
            send_late_us = _tx_send_late_us(tx_rec) if tx_rec is not None else 0
            raw_rx_delta = rec.get("rx_delta_us")
            if raw_rx_delta is None:
                raw_rx_delta = rec.get("rx_gap_us")
            rx_delta_us = int(round(float(raw_rx_delta or 0)))
            raw_kernel_gap = rec.get("kernel_rx_gap_us")
            verified_wire_timing = (
                not rx_clock_step
                and raw_kernel_gap is not None
                and float(raw_kernel_gap) > rx_gap_th
            )
            if rec.get("missing_seq") is not None:
                missing_seq = max(0, int(rec["missing_seq"]))
                recovered_seq = max(0, int(rec.get("recovered_seq") or 0))
            else:
                missing_seq, recovered_seq = _preceding_hole_counts(recon, rx_sid, seq)

        tx_matched = tx_rec is not None
        if tx_matched:
            matched_by_seq += 1
        else:
            unmatched_rx += 1

        attribution = classify_event(
            send_late_us=send_late_us,
            rx_delta_us=rx_delta_us,
            rx_queue_delay_us=rx_queue_delay_us,
            missing_seq=missing_seq,
            recovered_seq=recovered_seq,
            rx_socket_drops=rx_socket_drops,
            rx_clock_step=rx_clock_step,
            tx_matched=tx_matched,
            verified_wire_timing=verified_wire_timing,
            tx_late_threshold_us=tx_late_th,
            rx_gap_threshold_us=rx_gap_th,
            vm_queue_threshold_us=vm_queue_th,
        )
        counts[attribution] += 1

        events_out.append(
            {
                "session_id": sid,
                "seq": seq,
                "event": ev or "rx_packet",
                "attribution": attribution,
                "tx_matched": tx_matched,
                "send_late_us": send_late_us,
                "rx_delta_us": rx_delta_us,
                "gap_excess_us": compute_gap_excess_us(rx_delta_us, expected_interval_us),
                "rx_queue_delay_us": rx_queue_delay_us,
                "missing_seq": missing_seq,
                "recovered_seq": recovered_seq,
                "rx_socket_drops": rx_socket_drops,
                "rx_clock_step": rx_clock_step,
                "verified_wire_timing": verified_wire_timing,
                "burst_compression_us": burst_compression_us,
                "compressed_burst": compressed_burst,
                "utc": rec.get("utc"),
            }
        )

    return {
        "mode": "sequence_matched",
        "thresholds_us": {
            "expected_interval_us": expected_interval_us,
            "tx_late_threshold_us": tx_late_th,
            "rx_gap_threshold_us": rx_gap_th,
            "vm_queue_threshold_us": vm_queue_th,
        },
        "tx_records_loaded": len(tx_by_session_seq),
        "sessions_seen": sorted(sessions_seen),
        "rx_events_analyzed": len(events_out),
        "matched_by_seq": matched_by_seq,
        "unmatched_rx_events": unmatched_rx,
        "session_resets": recon["session_resets"],
        "stale_session_packets": recon["stale_session_packets"],
        "late_recoveries": recon["late_recoveries"],
        "reconciled_missing_pkts": recon["reconciled_missing_pkts"],
        "unrecovered_missing_pkts": recon["unrecovered_missing_pkts"],
        "live_ledger_overflow_detected": recon["live_ledger_overflow_detected"],
        "attribution_counts": counts,
        "events": events_out,
        "tx_summary": tx_summary,
        "rx_summary": rx_summary,
    }


def format_seq_matched_markdown(res: dict[str, Any]) -> str:
    th = res["thresholds_us"]
    c = res["attribution_counts"]
    lines = [
        "# Sprinkler Sequence-Matched TX/RX Attribution Summary",
        "",
        f"- **TX records loaded:** {res['tx_records_loaded']} (sessions: {len(res['sessions_seen'])})",
        f"- **RX events analyzed:** {res['rx_events_analyzed']} "
        f"(matched by seq: {res['matched_by_seq']}, unmatched: {res['unmatched_rx_events']})",
        f"- **Missing-sequence reconciliation:** reconciled={res['reconciled_missing_pkts']}, "
        f"unrecovered={res['unrecovered_missing_pkts']}, "
        f"live_ledger_overflow_detected={res['live_ledger_overflow_detected']}",
        f"- **Thresholds (us):** interval={th['expected_interval_us']}, "
        f"tx_late>{th['tx_late_threshold_us']}, rx_gap>{th['rx_gap_threshold_us']}, "
        f"vm_queue>{th['vm_queue_threshold_us']}",
        "",
        "| Attribution Class | Count | Category |",
        "| --- | ---: | --- |",
        f"| `RxSocketDrop` | {c['RxSocketDrop']} | Host (RX socket drop) |",
        f"| `ClockStep` | {c['ClockStep']} | Host (RX clock step / timestamp inversion) |",
        f"| `LateTx` | {c['LateTx']} | Host (TX pause/slip) |",
        f"| `VmReadDelay` | {c['VmReadDelay']} | Host (RX kernel-to-userspace queue delay) |",
        f"| `UnmatchedTx` | {c['UnmatchedTx']} | Indeterminate (missing TX match) |",
        f"| `RecoveredReorder` | {c['RecoveredReorder']} | Indeterminate (hole fully recovered after drain) |",
        f"| `UnverifiedRxGap` | {c['UnverifiedRxGap']} | Indeterminate (application-only RX gap) |",
        f"| `WireLossH4` | {c['WireLossH4']} | Path (unrecovered missing seq after drain) |",
        f"| `WireBurstH3` | {c['WireBurstH3']} | Path (verified zero-loss burst/kernel hold) |",
        f"| `Clean` | {c['Clean']} | Clean |",
    ]
    return "\n".join(lines)


def format_seq_matched_text(res: dict[str, Any]) -> str:
    th = res["thresholds_us"]
    c = res["attribution_counts"]
    lines = [
        f"mode:                     sequence_matched (interval={th['expected_interval_us']} us)",
        f"tx_records_loaded:        {res['tx_records_loaded']} (sessions={len(res['sessions_seen'])})",
        f"rx_events_analyzed:       {res['rx_events_analyzed']} (matched={res['matched_by_seq']}, unmatched={res['unmatched_rx_events']})",
        f"missing_reconciliation:   reconciled={res['reconciled_missing_pkts']}, unrecovered={res['unrecovered_missing_pkts']}, live_ledger_overflow={res['live_ledger_overflow_detected']}",
        f"attribution_counts:       "
        f"WireBurstH3={c['WireBurstH3']}, WireLossH4={c['WireLossH4']}, "
        f"LateTx={c['LateTx']}, VmReadDelay={c['VmReadDelay']}, "
        f"ClockStep={c['ClockStep']}, RxSocketDrop={c['RxSocketDrop']}, "
        f"UnmatchedTx={c['UnmatchedTx']}, RecoveredReorder={c['RecoveredReorder']}, "
        f"UnverifiedRxGap={c['UnverifiedRxGap']}, Clean={c['Clean']}",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Legacy UTC correlator (--gap-log / --event-log / --stalls)
# ---------------------------------------------------------------------------


def _is_verified_rx_burst(
    rec: dict[str, Any],
    expected_interval_us: float,
    vm_queue_threshold_us: float,
) -> bool:
    if _extract_rx_clock_step(rec) or _is_rx_host_event(rec, vm_queue_threshold_us):
        return False
    tx_span_us = int(round(float(rec.get("tx_span_us") or 0)))
    raw_rx_span = rec.get("burst_span_us")
    if raw_rx_span is None:
        raw_rx_span = rec.get("rx_span_us")
    rx_span_us = int(round(float(raw_rx_span or 0)))
    burst_count = int(rec.get("burst_count") or 0)
    if is_compressed_burst(tx_span_us, rx_span_us, burst_count):
        return True
    if rec.get("attribution") == "wire_burst":
        return True
    raw_kernel_gap = rec.get("kernel_rx_gap_us")
    if (
        raw_kernel_gap is not None
        and 0.0 <= float(raw_kernel_gap) < (expected_interval_us / 4.0)
        and burst_count >= 3
    ):
        return True
    return False


def _is_verified_rx_long_gap(
    g: dict[str, Any],
    tx_clean_ceiling_us: float,
    verified_bursts: list[dict[str, Any]],
    pad_ns: int,
    vm_queue_threshold_us: float,
) -> bool:
    if _extract_rx_clock_step(g) or _is_rx_host_event(g, vm_queue_threshold_us):
        return False
    tx_g = g.get("tx_gap_us")
    if tx_g is not None and float(tx_g) > tx_clean_ceiling_us:
        return False
    raw_kernel_gap = g.get("kernel_rx_gap_us")
    if raw_kernel_gap is not None and float(raw_kernel_gap) > tx_clean_ceiling_us:
        return True
    if g.get("attribution") == "wire_burst":
        return True
    g_ns = _extract_event_unix_ns(g)
    if g_ns is not None:
        for b in verified_bursts:
            b_ns = _extract_event_unix_ns(b)
            if b_ns is not None and abs(b_ns - g_ns) <= pad_ns:
                return True
    return False


def analyze(
    tx_gaps: list[dict[str, Any]],
    tx_summary: dict[str, Any] | None,
    rx_events: list[dict[str, Any]],
    rx_summary: dict[str, Any] | None,
    stalls: list[dict[str, Any]],
    interval_us: float | None,
    pad_ms: float,
) -> dict[str, Any]:
    interval_us = _resolve_interval_us(interval_us, tx_summary, rx_summary)
    tx_clean_ceiling_us = interval_us * 2.0
    vm_queue_threshold_us = interval_us

    missing_events = [e for e in rx_events if e.get("event") == "missing_seq"]
    late_events = [e for e in rx_events if e.get("event") == "late_recovery"]
    rx_gaps = [e for e in rx_events if e.get("event") == "rx_long_gap"]
    rx_bursts = [e for e in rx_events if e.get("event") == "rx_burst"]

    recon = reconcile_missing_holes(rx_events, rx_summary=rx_summary, default_sid=None)
    reconciled_sorted_by_sid = recon["reconciled_sorted_by_sid"]
    unrecovered_missing_pkts = recon["unrecovered_missing_pkts"]
    reconciled_missing_pkts = recon["reconciled_missing_pkts"]

    unrecovered_missing_events: list[dict[str, Any]] = []
    recovered_missing_events: list[dict[str, Any]] = []
    for e in missing_events:
        sid = _extract_rx_session_id(e, None)
        raw_lo = e.get("from_seq")
        if raw_lo is None:
            raw_lo = e.get("seq", 0)
        raw_hi = e.get("to_seq")
        if raw_hi is None:
            raw_hi = raw_lo
        lo, hi = int(raw_lo), int(raw_hi)
        total_in_range = max(0, hi - lo + 1)
        recov_count = _count_in_sorted(reconciled_sorted_by_sid.get(sid, []), lo, hi)
        if total_in_range > recov_count:
            unrecovered_missing_events.append(e)
        elif recov_count > 0:
            recovered_missing_events.append(e)

    verified_bursts = [
        b for b in rx_bursts if _is_verified_rx_burst(b, interval_us, vm_queue_threshold_us)
    ]

    # Classify every rx_long_gap, eliminating host/clock artifacts before path claims.
    clock_step_rx_gaps = 0
    rx_host_attributed_rx_gaps = 0
    host_attributed_rx_gaps = 0
    loss_associated_rx_gaps = 0
    recovered_reorder_rx_gaps = 0
    zero_loss_network_holds = 0
    unverified_rx_gaps = 0
    pad_ns = int(pad_ms * 1_000_000)

    for g in rx_gaps:
        if _is_rx_socket_drop_event(g):
            rx_host_attributed_rx_gaps += 1
            continue
        if _extract_rx_clock_step(g):
            clock_step_rx_gaps += 1
            continue
        if _is_rx_host_event(g, vm_queue_threshold_us):
            rx_host_attributed_rx_gaps += 1
            continue

        g_ns = _extract_event_unix_ns(g)
        tx_g = g.get("tx_gap_us")
        nearby_unrecovered_loss = g_ns is not None and any(
            (m_ns := _extract_event_unix_ns(m)) is not None and abs(m_ns - g_ns) <= pad_ns
            for m in unrecovered_missing_events
        )
        nearby_recovered_reorder = g_ns is not None and any(
            (m_ns := _extract_event_unix_ns(m)) is not None and abs(m_ns - g_ns) <= pad_ns
            for m in recovered_missing_events
        )
        if (
            tx_g is not None
            and float(tx_g) > tx_clean_ceiling_us
            and not nearby_unrecovered_loss
            and not nearby_recovered_reorder
        ):
            host_attributed_rx_gaps += 1
        elif nearby_unrecovered_loss:
            loss_associated_rx_gaps += 1
        elif nearby_recovered_reorder:
            recovered_reorder_rx_gaps += 1
        elif _is_verified_rx_long_gap(
            g, tx_clean_ceiling_us, verified_bursts, pad_ns, vm_queue_threshold_us
        ):
            zero_loss_network_holds += 1
        else:
            unverified_rx_gaps += 1

    rx_diagnostic_events = [
        r for r in rx_events if r.get("event") in ("missing_seq", "rx_long_gap", "rx_burst")
    ]
    stall_report = []
    counts = {
        "host_tx_gap": 0,
        "rx_host_artifact": 0,
        "clock_step_artifact": 0,
        "path_drop_with_loss": 0,
        "recovered_reorder": 0,
        "zero_loss_hold_or_burst": 0,
        "unverified_rx_gap": 0,
        "unexplained_clean": 0,
    }
    for st in stalls:
        lo = st["start_ns"] - pad_ns
        hi = st["end_ns"] + pad_ns
        hit_tx = [
            g for g in tx_gaps if (ts := _extract_event_unix_ns(g)) is not None and lo <= ts <= hi
        ]
        hit_rx_diag = [
            r
            for r in rx_diagnostic_events
            if (ts := _extract_event_unix_ns(r)) is not None and lo <= ts <= hi
        ]
        hit_unrecovered_miss = [
            m
            for m in unrecovered_missing_events
            if (ts := _extract_event_unix_ns(m)) is not None and lo <= ts <= hi
        ]
        hit_recovered_miss = [
            m
            for m in recovered_missing_events
            if (ts := _extract_event_unix_ns(m)) is not None and lo <= ts <= hi
        ]
        hit_rx_gap = [
            r for r in rx_gaps if (ts := _extract_event_unix_ns(r)) is not None and lo <= ts <= hi
        ]
        hit_burst = [
            b for b in rx_bursts if (ts := _extract_event_unix_ns(b)) is not None and lo <= ts <= hi
        ]

        hit_rx_socket_drop = [r for r in hit_rx_diag if _is_rx_socket_drop_event(r)]
        hit_clock_step = [r for r in hit_rx_diag if _extract_rx_clock_step(r)]
        hit_rx_host = [r for r in hit_rx_diag if _is_rx_host_event(r, vm_queue_threshold_us)]
        hit_verified_burst = [
            b for b in hit_burst if _is_verified_rx_burst(b, interval_us, vm_queue_threshold_us)
        ]
        hit_verified_rx_gap = [
            g
            for g in hit_rx_gap
            if _is_verified_rx_long_gap(
                g, tx_clean_ceiling_us, verified_bursts, pad_ns, vm_queue_threshold_us
            )
        ]
        hit_unverified_rx_gap = [
            g
            for g in hit_rx_gap
            if not _extract_rx_clock_step(g)
            and not _is_rx_host_event(g, vm_queue_threshold_us)
            and g not in hit_verified_rx_gap
        ]
        hit_unverified_burst = [
            b
            for b in hit_burst
            if not _extract_rx_clock_step(b)
            and not _is_rx_host_event(b, vm_queue_threshold_us)
            and b not in hit_verified_burst
        ]

        if hit_rx_socket_drop:
            label = "rx_host_artifact"
        elif hit_clock_step:
            label = "clock_step_artifact"
        elif hit_tx:
            label = "host_tx_gap"
        elif hit_rx_host:
            label = "rx_host_artifact"
        elif hit_unrecovered_miss:
            label = "path_drop_with_loss"
        elif hit_recovered_miss and not hit_verified_burst:
            label = "recovered_reorder"
        elif hit_verified_burst or hit_verified_rx_gap:
            label = "zero_loss_hold_or_burst"
        elif hit_unverified_rx_gap or hit_unverified_burst:
            label = "unverified_rx_gap"
        else:
            label = "unexplained_clean"
        counts[label] += 1
        stall_report.append(
            {
                "start_ns": st["start_ns"],
                "peak_ms": st["peak_ms"],
                "classification": label,
                "tx_gaps": len(hit_tx),
                "missing_events": len(hit_unrecovered_miss),
                "unrecovered_missing_events": len(hit_unrecovered_miss),
                "recovered_missing_events": len(hit_recovered_miss),
                "clock_step_events": len(hit_clock_step),
                "rx_host_events": len(hit_rx_host),
                "rx_long_gaps": len(hit_rx_gap),
                "rx_bursts": len(hit_burst),
            }
        )

    return {
        "interval_us": interval_us,
        "pad_ms": pad_ms,
        "tx_gap_count": len(tx_gaps),
        "rx_missing_events": len(missing_events),
        "rx_unrecovered_missing_events": len(unrecovered_missing_events),
        "rx_recovered_missing_events": len(recovered_missing_events),
        "rx_unrecovered_missing_pkts": unrecovered_missing_pkts,
        "rx_recovered_missing_pkts": reconciled_missing_pkts,
        "unrecovered_missing_pkts": unrecovered_missing_pkts,
        "reconciled_missing_pkts": reconciled_missing_pkts,
        "live_ledger_overflow_detected": recon["live_ledger_overflow_detected"],
        "rx_late_recoveries": len(late_events),
        "rx_stale_session_packets": recon["stale_session_packets"],
        "rx_long_gap_count": len(rx_gaps),
        "rx_long_gap_breakdown": {
            "clock_step": clock_step_rx_gaps,
            "rx_host_attributed": rx_host_attributed_rx_gaps,
            "host_attributed": host_attributed_rx_gaps,
            "loss_associated": loss_associated_rx_gaps,
            "recovered_reorder": recovered_reorder_rx_gaps,
            "zero_loss_network_hold": zero_loss_network_holds,
            "unverified_rx_gap": unverified_rx_gaps,
        },
        "rx_burst_count": len(rx_bursts),
        "max_burst_packets": max((int(b.get("burst_count", 0)) for b in rx_bursts), default=0),
        "stalls_analyzed": len(stalls),
        "stall_classifications": counts,
        "stalls": stall_report,
        "tx_summary": tx_summary,
        "rx_summary": rx_summary,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Correlate sprinkler TX logs, sink RX logs, and stall windows."
    )
    # Sequence-matched mode flags
    ap.add_argument("--tx-log", type=Path, help="Path to sprinkler run --tx-log per-packet JSONL")
    ap.add_argument(
        "--rx-log",
        type=Path,
        help="Path to sprinkler sink --event-log (or per-packet RX) JSONL for sequence-matched attribution",
    )
    ap.add_argument(
        "--tx-late-threshold-us",
        type=float,
        default=None,
        help="TX send_late_us threshold for LateTx attribution (default: interval_us)",
    )
    ap.add_argument(
        "--rx-gap-threshold-us",
        type=float,
        default=None,
        help="RX delta threshold for WireBurstH3 / UnverifiedRxGap attribution (default: 2 * interval_us)",
    )
    ap.add_argument(
        "--vm-queue-threshold-us",
        type=float,
        default=None,
        help="RX kernel-to-userspace queue delay threshold for VmReadDelay attribution (default: interval_us)",
    )
    ap.add_argument("--markdown", action="store_true", help="Emit Markdown summary (sequence-matched mode)")

    # Legacy UTC correlation mode flags
    ap.add_argument("--gap-log", "--tx-gaps", dest="gap_log", type=Path, help="Path to sprinkler run --gap-log JSONL")
    ap.add_argument(
        "--event-log",
        "--rx-events",
        dest="event_log",
        type=Path,
        help="Path to sprinkler sink --event-log JSONL (UTC mode)",
    )
    ap.add_argument("--stalls", type=Path, help="Optional stall CSV/JSONL with start_utc and peak_ms/duration_ms")
    ap.add_argument("--interval-us", type=float, default=None, help="Expected TX interval in us (auto from summary)")
    ap.add_argument("--pad-ms", type=float, default=250.0, help="UTC alignment window +/- pad in ms (default: 250)")
    ap.add_argument("--json", action="store_true", help="Emit JSON output")
    args = ap.parse_args(argv)

    if args.tx_log or args.rx_log:
        if not args.tx_log or not args.rx_log:
            ap.error("sequence-matched mode requires both --tx-log and --rx-log")
        tx_records, tx_summary = load_jsonl(args.tx_log)
        rx_records, rx_summary = load_jsonl(args.rx_log)
        res = analyze_seq_matched(
            tx_records=tx_records,
            tx_summary=tx_summary,
            rx_records=rx_records,
            rx_summary=rx_summary,
            interval_us=args.interval_us,
            tx_late_threshold_us=args.tx_late_threshold_us,
            rx_gap_threshold_us=args.rx_gap_threshold_us,
            vm_queue_threshold_us=args.vm_queue_threshold_us,
        )
        if args.json:
            print(json.dumps(res, indent=2))
        elif args.markdown:
            print(format_seq_matched_markdown(res))
        else:
            print(format_seq_matched_text(res))
        return 0

    if not args.gap_log and not args.event_log:
        ap.error("provide --tx-log and --rx-log, or at least one of --gap-log / --event-log")

    tx_gaps, tx_summary = load_jsonl(args.gap_log) if args.gap_log else ([], None)
    rx_events, rx_summary = load_jsonl(args.event_log) if args.event_log else ([], None)
    stalls = load_stalls(args.stalls) if args.stalls else []

    res = analyze(tx_gaps, tx_summary, rx_events, rx_summary, stalls, args.interval_us, args.pad_ms)

    if args.json:
        print(json.dumps(res, indent=2))
    else:
        bd = res["rx_long_gap_breakdown"]
        print(f"interval_us:              {res['interval_us']:.1f} us (pad +/- {res['pad_ms']:.0f} ms)")
        print(f"tx_gaps:                  {res['tx_gap_count']}")
        print(
            f"rx_missing_events:        {res['rx_missing_events']} "
            f"(unrecovered pkts={res['rx_unrecovered_missing_pkts']}, "
            f"reconciled pkts={res['reconciled_missing_pkts']}, "
            f"late_recoveries={res['rx_late_recoveries']}, "
            f"live_ledger_overflow={res['live_ledger_overflow_detected']})"
        )
        print(
            f"rx_long_gaps:             {res['rx_long_gap_count']} "
            f"(zero_loss_hold={bd['zero_loss_network_hold']}, "
            f"unverified={bd['unverified_rx_gap']}, "
            f"loss_assoc={bd['loss_associated']}, "
            f"recovered_reorder={bd['recovered_reorder']}, "
            f"host_tx={bd['host_attributed']}, "
            f"rx_host={bd['rx_host_attributed']}, "
            f"clock_step={bd['clock_step']})"
        )
        print(f"rx_bursts:                {res['rx_burst_count']} (max_burst_pkts={res['max_burst_packets']})")
        if res["stalls_analyzed"]:
            c = res["stall_classifications"]
            print(
                f"stalls ({res['stalls_analyzed']}):            "
                f"zero_loss_hold={c['zero_loss_hold_or_burst']}, "
                f"unverified_rx_gap={c['unverified_rx_gap']}, "
                f"path_drop={c['path_drop_with_loss']}, "
                f"recovered_reorder={c['recovered_reorder']}, "
                f"host_tx_gap={c['host_tx_gap']}, "
                f"rx_host={c['rx_host_artifact']}, "
                f"clock_step={c['clock_step_artifact']}, "
                f"clean={c['unexplained_clean']}"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
