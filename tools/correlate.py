#!/usr/bin/env python3
"""Correlate sprinkler TX logs, sink RX logs, and optional stall windows.

Supports two modes:
  1. Sequence-matched mode (--tx-log <path> --rx-log <path>):
     Joins per-packet TX send records with RX event/burst/packet records by
     (session_id, seq), attributing every event into one of thirteen deterministic,
     strictly observational classes matching `crates/sprinkler-core/src/correlate.rs`:
       - RxSocketDrop      : receiver kernel UDP socket drop (SO_RXQ_OVFL > 0)
       - ClockStep         : receiver wall-clock step, broken clock continuity, or timestamp inversion
       - LateTx            : matched non-duplicate sender deadline slip (send_late_us > tx_late_threshold_us)
       - SenderGap         : matched non-duplicate sender inter-packet gap (> expected_interval_us + tx_late_threshold_us)
       - VmReadDelay       : receiver kernel->userspace queue delay (> vm_queue_threshold_us)
       - DuplicateOrReorder: unrecovered duplicate or non-monotonic out-of-order receipt
       - UnmatchedTx       : missing/incomplete TX send coverage for an anomalous RX event or hole
       - ConfirmedSendLoss : clean matched TX & RX host, confirmed-sent unrecovered missing seq after drain
       - VerifiedPathHold  : clean matched TX & RX host, valid forward same-session RX adjacency, 0 unrecovered loss, full-range kernel burst or confirmed kernel-added RX gap
       - RecoveredReorder  : apparent missing hole fully recovered after drain
       - AppObservedBurst  : userspace-only compressed burst without full-range kernel span verification
       - UnverifiedRxGap   : RX gap without valid forward adjacency or confirmed kernel-added delay
       - Clean             : all measurements within thresholds

  2. Legacy UTC association mode (--gap-log/--tx-gaps, --event-log/--rx-events, --stalls):
     Computes UTC-window associations without per-packet TX send coverage, explicitly
     separating host TX gaps, RX host/clock artifacts, unverified RX holes, recovered
     reorders, kernel-verified holds/bursts, app-observed bursts, and unverified RX gaps.

Zero external dependencies (Python 3.9+ stdlib only).
"""

from __future__ import annotations

import argparse
import bisect
import csv
import json
import statistics
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ATTRIBUTION_CLASSES = (
    "Clean",
    "RxSocketDrop",
    "ClockStep",
    "LateTx",
    "SenderGap",
    "VmReadDelay",
    "DuplicateOrReorder",
    "UnmatchedTx",
    "RecoveredReorder",
    "AppObservedBurst",
    "UnverifiedRxGap",
    "ConfirmedSendLoss",
    "VerifiedPathHold",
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
    if rx_span_us < 0 or tx_span_us <= rx_span_us:
        return False
    return rx_span_us * 4 <= tx_span_us


def compute_added_rx_gap_us(rx_delta_us: int, tx_delta_us: int) -> int:
    return max(0, rx_delta_us - tx_delta_us)


def added_gap_threshold_us(expected_interval_us: int, rx_gap_threshold_us: int) -> int:
    return max(0, rx_gap_threshold_us - expected_interval_us)


def is_sender_gap(
    tx_delta_us: int,
    expected_interval_us: int,
    tx_late_threshold_us: int,
) -> bool:
    return tx_delta_us > expected_interval_us + tx_late_threshold_us


def has_confirmed_added_rx_gap(
    rx_delta_us: int,
    tx_delta_us: int,
    expected_interval_us: int,
    rx_gap_threshold_us: int,
) -> bool:
    return rx_delta_us > tx_delta_us and compute_added_rx_gap_us(
        rx_delta_us, tx_delta_us
    ) > added_gap_threshold_us(expected_interval_us, rx_gap_threshold_us)


def is_valid_rx_adjacency(
    same_session: bool,
    prev_seq: int,
    cur_seq: int,
    clock_continuous: bool,
    duplicate_or_reorder: bool,
) -> bool:
    return (
        same_session
        and prev_seq < cur_seq
        and clock_continuous
        and (not duplicate_or_reorder)
    )


def is_companion_duplicate_receipt(
    same_session_and_seq: bool,
    gap_is_explicit_first_arrival: bool,
    has_both_receipt_ids: bool,
    receipt_ids_equal: bool,
    has_matching_timestamp: bool,
) -> bool:
    if not same_session_and_seq or gap_is_explicit_first_arrival:
        return False
    if has_both_receipt_ids:
        return receipt_ids_equal
    return has_matching_timestamp


def has_verified_path_hold(
    tx_delta_known: bool,
    verified_kernel_burst: bool,
    verified_kernel_gap: bool,
    rx_delta_us: int,
    tx_delta_us: int,
    expected_interval_us: int,
    rx_gap_threshold_us: int,
    rx_adjacency_valid: bool = True,
    duplicate_or_reorder: bool = False,
) -> bool:
    if not tx_delta_known or not rx_adjacency_valid or duplicate_or_reorder:
        return False
    if verified_kernel_burst:
        return True
    return (
        verified_kernel_gap
        and rx_delta_us > rx_gap_threshold_us
        and has_confirmed_added_rx_gap(
            rx_delta_us,
            tx_delta_us,
            expected_interval_us,
            rx_gap_threshold_us,
        )
    )


def classify_event(
    send_late_us: int,
    tx_delta_us: int,
    tx_delta_known: bool,
    rx_delta_us: int,
    rx_queue_delay_us: int,
    missing_seq: int,
    unconfirmed_missing_seq: int,
    recovered_seq: int,
    rx_socket_drops: int,
    rx_clock_step: bool,
    tx_matched: bool,
    verified_kernel_burst: bool,
    verified_kernel_gap: bool,
    app_burst_observed: bool,
    expected_interval_us: int,
    tx_late_threshold_us: int,
    rx_gap_threshold_us: int,
    vm_queue_threshold_us: int,
    rx_adjacency_valid: bool = True,
    duplicate_or_reorder: bool = False,
) -> str:
    if rx_socket_drops > 0:
        return "RxSocketDrop"
    if rx_clock_step:
        return "ClockStep"
    if tx_matched and (not duplicate_or_reorder) and send_late_us > tx_late_threshold_us:
        return "LateTx"
    if (
        tx_matched
        and (not duplicate_or_reorder)
        and tx_delta_known
        and is_sender_gap(tx_delta_us, expected_interval_us, tx_late_threshold_us)
    ):
        return "SenderGap"
    if rx_queue_delay_us > vm_queue_threshold_us:
        return "VmReadDelay"
    if duplicate_or_reorder:
        return "DuplicateOrReorder"
    if unconfirmed_missing_seq > 0 or (
        not tx_matched
        and (
            missing_seq > 0
            or rx_delta_us > rx_gap_threshold_us
            or app_burst_observed
            or verified_kernel_burst
            or verified_kernel_gap
        )
    ):
        return "UnmatchedTx"
    if missing_seq > 0:
        return "ConfirmedSendLoss"
    if has_verified_path_hold(
        tx_delta_known=tx_delta_known,
        verified_kernel_burst=verified_kernel_burst,
        verified_kernel_gap=verified_kernel_gap,
        rx_delta_us=rx_delta_us,
        tx_delta_us=tx_delta_us,
        expected_interval_us=expected_interval_us,
        rx_gap_threshold_us=rx_gap_threshold_us,
        rx_adjacency_valid=rx_adjacency_valid,
        duplicate_or_reorder=duplicate_or_reorder,
    ):
        return "VerifiedPathHold"
    if recovered_seq > 0:
        return "RecoveredReorder"
    if app_burst_observed:
        return "AppObservedBurst"
    if rx_delta_us > rx_gap_threshold_us:
        return "UnverifiedRxGap"
    return "Clean"


def is_wire_attributed(cls: str) -> bool:
    return cls in ("VerifiedPathHold", "ConfirmedSendLoss")


def is_host_attributed(cls: str) -> bool:
    return cls in ("RxSocketDrop", "ClockStep", "LateTx", "SenderGap", "VmReadDelay")


def is_indeterminate(cls: str) -> bool:
    return cls in (
        "DuplicateOrReorder",
        "UnmatchedTx",
        "RecoveredReorder",
        "AppObservedBurst",
        "UnverifiedRxGap",
    )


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
    if rec.get("prev_clock_step") is True:
        return True
    if rec.get("clock_continuity") is False:
        return True
    raw_qd = rec.get("rx_queue_delay_us")
    if raw_qd is not None and float(raw_qd) < 0.0:
        return True
    kernel_ns = _extract_kernel_rx_unix_ns(rec)
    user_ns = _extract_userspace_rx_unix_ns(rec)
    if kernel_ns is not None and user_ns is not None and user_ns < kernel_ns:
        return True
    first_k = rec.get("first_kernel_rx_unix_ns")
    if first_k is None:
        first_k = kernel_ns
    last_k = rec.get("last_kernel_rx_unix_ns")
    if first_k is not None and last_k is not None and int(last_k) < int(first_k):
        return True
    return False


def _extract_kernel_burst_span_us(rec: dict[str, Any], burst_count: int) -> float | None:
    if _extract_rx_clock_step(rec):
        return None
    if burst_count <= 0:
        return None
    raw_kts_count = rec.get("kernel_ts_count")
    if raw_kts_count is not None and int(raw_kts_count) < burst_count:
        return None
    for key in ("kernel_burst_span_us", "kernel_rx_span_us"):
        raw = rec.get(key)
        if raw is not None:
            val = float(raw)
            return val if val >= 0.0 else None
    first_k = rec.get("first_kernel_rx_unix_ns")
    if first_k is None:
        first_k = _extract_kernel_rx_unix_ns(rec)
    last_k = rec.get("last_kernel_rx_unix_ns")
    if first_k is not None and last_k is not None:
        first_i = int(first_k)
        last_i = int(last_k)
        if last_i >= first_i:
            return (last_i - first_i) / 1000.0
    return None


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


def _tx_log_delta_us(
    tx_prev: dict[str, Any] | None,
    tx_cur: dict[str, Any] | None,
) -> int | None:
    if tx_prev is None or tx_cur is None:
        return None
    prev_ns = tx_prev.get("actual_unix_ns")
    cur_ns = tx_cur.get("actual_unix_ns")
    if prev_ns is None or cur_ns is None:
        return None
    prev_i = int(prev_ns)
    cur_i = int(cur_ns)
    if cur_i < prev_i:
        return None
    return (cur_i - prev_i) // 1_000


def _tx_seqs_in_range(tx_seqs: list[int], lo: int, hi: int) -> list[int]:
    if not tx_seqs or hi < lo:
        return []
    left = bisect.bisect_left(tx_seqs, lo)
    right = bisect.bisect_right(tx_seqs, hi)
    return tx_seqs[left:right]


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


def _intervals_conflict(a: float, b: float, rel_tol: float, abs_tol_us: float) -> bool:
    diff = abs(a - b)
    ref = max(abs(a), abs(b), 1.0)
    return diff > abs_tol_us and (diff / ref) > rel_tol


def _format_interval_for_error(val: float) -> str:
    if abs(val - round(val)) < 1e-6:
        return str(int(round(val)))
    return f"{val:.3f}".rstrip("0").rstrip(".")


def _build_thresholds(
    sess_interval_us: float,
    tx_late_threshold_us: float | None = None,
    rx_gap_threshold_us: float | None = None,
    vm_queue_threshold_us: float | None = None,
) -> dict[str, int]:
    exp = int(round(sess_interval_us))
    return {
        "expected_interval_us": exp,
        "tx_late_threshold_us": int(
            round(tx_late_threshold_us if tx_late_threshold_us is not None else sess_interval_us)
        ),
        "rx_gap_threshold_us": int(
            round(rx_gap_threshold_us if rx_gap_threshold_us is not None else sess_interval_us * 2.0)
        ),
        "vm_queue_threshold_us": int(
            round(vm_queue_threshold_us if vm_queue_threshold_us is not None else sess_interval_us)
        ),
    }


def _resolve_session_cadences(
    tx_records: list[dict[str, Any]],
    tx_summary: dict[str, Any] | None,
    rx_records: list[dict[str, Any]],
    rx_summary: dict[str, Any] | None,
    cli_interval_us: float | None,
) -> tuple[dict[int | None, float], float, bool]:
    """Resolve and validate per-session pacing intervals across TX and RX logs.

    Fails closed (`ValueError`) on:
      - conflicting `wire_interval_us` values (> 1% and > 50 us) within a single session,
      - conflict (> 10% and > 250 us) between a session's validated `wire_interval_us` and
        its median consecutive TX scheduled step, or
      - an explicit `cli_interval_us` conflicting (> 1% and > 50 us) with any session's
        validated `wire_interval_us`.
    """
    tx_sessions: set[int] = set()
    tx_sched_by_sid: dict[int | None, dict[int, int]] = {}
    tx_explicit_intervals_by_sid: dict[int | None, list[float]] = {}

    for rec in tx_records:
        raw_sid = rec.get("session_id")
        has_sched = rec.get("scheduled_unix_ns") is not None and rec.get("seq") is not None
        has_int = rec.get("interval_us") is not None
        if raw_sid is None and not has_sched and not has_int:
            continue
        sid = int(raw_sid) if raw_sid is not None else 0
        tx_sessions.add(sid)
        if has_sched:
            tx_sched_by_sid.setdefault(sid, {})[int(rec["seq"])] = int(rec["scheduled_unix_ns"])
        if has_int:
            iv = float(rec["interval_us"])
            if iv > 0.0:
                tx_explicit_intervals_by_sid.setdefault(sid, []).append(iv)

    sole_tx_session: int | None = next(iter(tx_sessions)) if len(tx_sessions) == 1 else None

    wire_intervals_by_sid: dict[int | None, list[float]] = {}
    all_sids: set[int | None] = set(tx_sessions)
    for rec in rx_records:
        sid = _extract_rx_session_id(rec, sole_tx_session)
        all_sids.add(sid)
        raw_wi = rec.get("wire_interval_us")
        if raw_wi is not None:
            wi = float(raw_wi)
            if wi > 0.0:
                wire_intervals_by_sid.setdefault(sid, []).append(wi)

    global_fallback = _resolve_interval_us(None, tx_summary, rx_summary)
    session_intervals: dict[int | None, float] = {}

    tx_sum_sid = (
        int(tx_summary["session_id"])
        if tx_summary is not None and tx_summary.get("session_id") is not None
        else None
    )
    tx_sum_int = (
        float(tx_summary["interval_us"])
        if tx_summary is not None and tx_summary.get("interval_us") is not None
        else None
    )
    rx_sum_sid = (
        int(rx_summary["wire_session_id"])
        if rx_summary is not None and rx_summary.get("wire_session_id") is not None
        else None
    )
    rx_sum_int = (
        float(rx_summary["wire_interval_us"])
        if rx_summary is not None and rx_summary.get("wire_interval_us") is not None
        else None
    )

    ordered_sids = sorted(all_sids, key=lambda s: (s is None, s if s is not None else 0))
    for sid in ordered_sids:
        wire_vals = wire_intervals_by_sid.get(sid, [])
        validated_wire: float | None = None
        if wire_vals:
            min_w = min(wire_vals)
            max_w = max(wire_vals)
            if _intervals_conflict(min_w, max_w, 0.01, 50.0):
                raise ValueError(
                    f"conflicting wire_interval_us within session {sid}: "
                    f"{_format_interval_for_error(min_w)} us vs {_format_interval_for_error(max_w)} us"
                )
            validated_wire = float(statistics.median(wire_vals))

        tx_median_step: float | None = None
        sched_map = tx_sched_by_sid.get(sid)
        if sched_map:
            steps = [
                (sched_map[s] - sched_map[s - 1]) / 1000.0
                for s in sched_map
                if (s - 1) in sched_map and sched_map[s] > sched_map[s - 1]
            ]
            if steps:
                tx_median_step = float(statistics.median(steps))

        if validated_wire is not None and tx_median_step is not None:
            if _intervals_conflict(validated_wire, tx_median_step, 0.10, 250.0):
                raise ValueError(
                    f"conflicting cadence within session {sid}: "
                    f"wire_interval_us={_format_interval_for_error(validated_wire)} us vs "
                    f"TX scheduled median step={_format_interval_for_error(tx_median_step)} us"
                )

        if cli_interval_us is not None and validated_wire is not None:
            cli_val = float(cli_interval_us)
            if _intervals_conflict(validated_wire, cli_val, 0.01, 50.0):
                raise ValueError(
                    f"mixed/conflicting cadence: session {sid} carries "
                    f"wire_interval_us={_format_interval_for_error(validated_wire)} which conflicts with "
                    f"--interval-us {_format_interval_for_error(cli_val)}; omit --interval-us for "
                    f"per-session cadence scoring or split captures by session"
                )

        if cli_interval_us is not None:
            sess_int = float(cli_interval_us)
        elif validated_wire is not None:
            sess_int = validated_wire
        elif tx_median_step is not None:
            sess_int = tx_median_step
        elif tx_explicit_intervals_by_sid.get(sid):
            sess_int = float(statistics.median(tx_explicit_intervals_by_sid[sid]))
        elif tx_sum_int is not None and (tx_sum_sid is None or tx_sum_sid == sid):
            sess_int = tx_sum_int
        elif rx_sum_int is not None and (rx_sum_sid is None or rx_sum_sid == sid):
            sess_int = rx_sum_int
        else:
            sess_int = global_fallback

        session_intervals[sid] = sess_int

    distinct_intervals = {int(round(v)) for v in session_intervals.values()}
    mixed_cadence_detected = len(distinct_intervals) > 1
    if cli_interval_us is not None:
        default_interval_us = float(cli_interval_us)
    elif len(distinct_intervals) == 1:
        default_interval_us = next(iter(session_intervals.values()))
    else:
        default_interval_us = global_fallback

    return session_intervals, default_interval_us, mixed_cadence_detected


def _is_unrecovered_duplicate_late_recovery(
    rec: dict[str, Any],
    rx_sid: int | None,
    reconciled_by_sid: dict[int | None, set[int]],
    seen_reconciled: set[tuple[int | None, int]] | None = None,
) -> bool:
    if rec.get("event") != "late_recovery":
        return False
    raw_seq = rec.get("seq")
    if raw_seq is None:
        return rec.get("rx_packet_kind") == "duplicate"
    seq = int(raw_seq)
    if seq in reconciled_by_sid.get(rx_sid, set()):
        if seen_reconciled is not None:
            key = (rx_sid, seq)
            if key not in seen_reconciled:
                seen_reconciled.add(key)
                return False
            return rec.get("rx_packet_kind") == "duplicate" or rec.get("recovered_missing") is False
        return rec.get("rx_packet_kind") == "duplicate"
    return rec.get("rx_packet_kind") == "duplicate" or rec.get("recovered_missing") is not True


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

    duplicate_late_indices: set[int] = set()
    seen_reconciled_late: set[tuple[int | None, int]] = set()
    for idx, rec in enumerate(rx_records):
        if rec.get("event") != "late_recovery":
            continue
        sid = _extract_rx_session_id(rec, default_sid)
        if _is_unrecovered_duplicate_late_recovery(
            rec, sid, reconciled_by_sid, seen_reconciled_late
        ):
            duplicate_late_indices.add(idx)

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
        "duplicate_late_indices": duplicate_late_indices,
        "duplicate_late_count": len(duplicate_late_indices),
    }


def _is_explicit_first_arrival_gap(rec: dict[str, Any], default_sid: int | None) -> bool:
    """Return True when an rx_long_gap explicitly marks a forward first-arrival receipt."""
    pkt_kind = rec.get("rx_packet_kind")
    if pkt_kind not in ("in_order", "gap_skipped"):
        return False
    raw_seq = rec.get("seq")
    raw_prev_seq = rec.get("prev_seq")
    if raw_seq is None or raw_prev_seq is None:
        return False
    if int(raw_prev_seq) >= int(raw_seq):
        return False
    raw_prev_sid = rec.get("prev_wire_session_id")
    if raw_prev_sid is None:
        raw_prev_sid = rec.get("prev_session_id")
    rx_sid = _extract_rx_session_id(rec, default_sid)
    return (raw_prev_sid is None) or (rx_sid is None) or (int(raw_prev_sid) == rx_sid)


def _records_share_receipt_timestamp(a: dict[str, Any], b: dict[str, Any]) -> bool:
    """Return True when two events share exact per-receipt sink timestamps."""
    a_t = a.get("t_ns")
    b_t = b.get("t_ns")
    if a_t is not None and b_t is not None:
        return int(a_t) == int(b_t)
    a_u = _extract_event_unix_ns(a)
    b_u = _extract_event_unix_ns(b)
    if a_u is not None and b_u is not None:
        return a_u == b_u
    a_k = _extract_kernel_rx_unix_ns(a)
    b_k = _extract_kernel_rx_unix_ns(b)
    if a_k is not None and b_k is not None:
        return a_k == b_k
    return False


def _match_companion_duplicate_gaps(
    rx_records: list[dict[str, Any]],
    duplicate_late_indices: set[int],
    default_sid: int | None,
) -> tuple[set[int], set[int]]:
    """Pair legacy companion `rx_long_gap` rows 1-to-1 with duplicate `late_recovery` receipts.

    Returns `(matched_dup_gap_indices, suppressed_dup_late_indices)`.
    Never pairs an explicit first-arrival `rx_long_gap` (`in_order`/`gap_skipped` with
    forward `prev_seq < seq`), and pairs legacy rows strictly by per-receipt identity
    (`rx_receipt_id` when present on both, otherwise exact receipt timestamp match).
    """
    matched_dup_gap_indices: set[int] = set()
    suppressed_dup_late_indices: set[int] = set()
    if not duplicate_late_indices:
        return matched_dup_gap_indices, suppressed_dup_late_indices

    gap_indices_by_key: dict[tuple[int | None, int], list[int]] = {}
    for idx, rec in enumerate(rx_records):
        if rec.get("event") == "rx_long_gap" and rec.get("seq") is not None:
            key = (_extract_rx_session_id(rec, default_sid), int(rec["seq"]))
            gap_indices_by_key.setdefault(key, []).append(idx)

    for late_idx in sorted(duplicate_late_indices):
        late_rec = rx_records[late_idx]
        if late_rec.get("seq") is None:
            continue
        late_key = (_extract_rx_session_id(late_rec, default_sid), int(late_rec["seq"]))
        late_rid = late_rec.get("rx_receipt_id")
        for gap_idx in gap_indices_by_key.get(late_key, []):
            if gap_idx in matched_dup_gap_indices:
                continue
            gap_rec = rx_records[gap_idx]
            gap_rid = gap_rec.get("rx_receipt_id")
            has_both_rids = late_rid is not None and gap_rid is not None
            rids_eq = has_both_rids and (int(late_rid) == int(gap_rid))
            same_ts = _records_share_receipt_timestamp(late_rec, gap_rec)
            if is_companion_duplicate_receipt(
                same_session_and_seq=True,
                gap_is_explicit_first_arrival=_is_explicit_first_arrival_gap(gap_rec, default_sid),
                has_both_receipt_ids=has_both_rids,
                receipt_ids_equal=rids_eq,
                has_matching_timestamp=same_ts,
            ):
                matched_dup_gap_indices.add(gap_idx)
                suppressed_dup_late_indices.add(late_idx)
                break

    return matched_dup_gap_indices, suppressed_dup_late_indices


def _preceding_hole_counts(
    recon: dict[str, Any],
    rx_sid: int | None,
    end_exclusive: int,
    tx_by_session_seq: dict[tuple[int, int], dict[str, Any]],
    tx_sid: int | None,
    lookback: int = 16,
    start_inclusive: int | None = None,
) -> tuple[int, int, int, int | None]:
    intervals = recon["observed_intervals_by_sid"].get(rx_sid)
    if not intervals:
        return 0, 0, 0, None
    starts = recon["observed_starts_by_sid"][rx_sid]
    reconciled = recon["reconciled_by_sid"].get(rx_sid, set())
    capped = min(max(lookback, 0), 4096)
    if start_inclusive is None:
        lo = max(0, end_exclusive - capped)
    else:
        lo = max(0, start_inclusive)
        if end_exclusive - lo > 4096:
            lo = max(0, end_exclusive - capped)
    confirmed_unrec = 0
    unconfirmed_unrec = 0
    recov = 0
    earliest_hole: int | None = None
    for s in range(lo, end_exclusive):
        if _in_intervals(intervals, starts, s):
            if earliest_hole is None:
                earliest_hole = s
            if s in reconciled:
                recov += 1
            elif tx_sid is not None and (tx_sid, s) in tx_by_session_seq:
                confirmed_unrec += 1
            else:
                unconfirmed_unrec += 1
    return confirmed_unrec, unconfirmed_unrec, recov, earliest_hole


def _inspect_consecutive_tx_pairs(
    tx_by_session_seq: dict[tuple[int, int], dict[str, Any]],
    sid: int | None,
    seqs_to_check: list[int],
    expected_interval_us: int,
    tx_late_th: int,
) -> tuple[int, bool, int]:
    """Check consecutive matched TX pairs `(s-1, s)` for `s` in `seqs_to_check`.

    Returns `(tx_delta_us, tx_delta_known, max_send_late_us)`. Sets `tx_delta_known = True`
    when either a genuine sender gap is detected on any present consecutive pair, or every
    `s` in `seqs_to_check` has a monotonic `(s-1, s)` pair in the TX log.
    """
    if sid is None or not seqs_to_check:
        return 0, False, 0
    max_delta = 0
    max_late = 0
    all_present_monotonic = True
    any_pair = False
    caught_sender_gap = False
    for s in seqs_to_check:
        cur = tx_by_session_seq.get((sid, s))
        if cur is not None:
            max_late = max(max_late, _tx_send_late_us(cur))
        if s <= 0:
            all_present_monotonic = False
            continue
        prev = tx_by_session_seq.get((sid, s - 1))
        delta = _tx_log_delta_us(prev, cur)
        if delta is None:
            all_present_monotonic = False
        else:
            any_pair = True
            if delta > max_delta:
                max_delta = delta
            if is_sender_gap(delta, expected_interval_us, tx_late_th):
                caught_sender_gap = True
    known = caught_sender_gap or (any_pair and all_present_monotonic)
    return max_delta, known, max_late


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
    session_intervals, default_interval_us, mixed_cadence_detected = _resolve_session_cadences(
        tx_records=tx_records,
        tx_summary=tx_summary,
        rx_records=rx_records,
        rx_summary=rx_summary,
        cli_interval_us=interval_us,
    )
    default_th = _build_thresholds(
        default_interval_us,
        tx_late_threshold_us=tx_late_threshold_us,
        rx_gap_threshold_us=rx_gap_threshold_us,
        vm_queue_threshold_us=vm_queue_threshold_us,
    )
    session_thresholds_by_sid: dict[int | None, dict[str, int]] = {
        s: _build_thresholds(
            iv,
            tx_late_threshold_us=tx_late_threshold_us,
            rx_gap_threshold_us=rx_gap_threshold_us,
            vm_queue_threshold_us=vm_queue_threshold_us,
        )
        for s, iv in session_intervals.items()
    }
    session_thresholds_us: dict[str, dict[str, int]] = {
        (str(s) if s is not None else "default"): th
        for s, th in session_thresholds_by_sid.items()
    }

    def _th_for(sid_key: int | None, fallback_sid: int | None) -> dict[str, int]:
        if sid_key in session_thresholds_by_sid:
            return session_thresholds_by_sid[sid_key]
        if fallback_sid in session_thresholds_by_sid:
            return session_thresholds_by_sid[fallback_sid]
        return default_th

    tx_by_session_seq: dict[tuple[int, int], dict[str, Any]] = {}
    tx_by_seq: dict[int, list[dict[str, Any]]] = {}
    tx_seqs_set_by_sid: dict[int, set[int]] = {}
    sessions_seen: set[int] = set()

    for rec in tx_records:
        if "seq" not in rec or rec["seq"] is None:
            continue
        seq = int(rec["seq"])
        sess = int(rec.get("session_id", 0))
        sessions_seen.add(sess)
        tx_by_session_seq[(sess, seq)] = rec
        tx_by_seq.setdefault(seq, []).append(rec)
        tx_seqs_set_by_sid.setdefault(sess, set()).add(seq)

    tx_seqs_by_sid: dict[int, list[int]] = {
        sid: sorted(seqs) for sid, seqs in tx_seqs_set_by_sid.items()
    }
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
    duplicate_late_indices: set[int] = recon["duplicate_late_indices"]

    # Bind legacy companion rx_long_gap rows 1-to-1 to their exact duplicate late_recovery
    # receipt so a later duplicate never retroactively erases an earlier first-arrival hold.
    matched_dup_gap_indices, suppressed_dup_late_indices = _match_companion_duplicate_gaps(
        rx_records, duplicate_late_indices, sole_session
    )
    seen_rx_seqs_by_sid: dict[int | None, set[int]] = {}
    extra_duplicate_rx_packets = 0

    confirmed_sent_unrecovered_missing_pkts = 0
    unknown_send_unrecovered_missing_pkts = 0
    for hole_sid, intervals in recon["observed_intervals_by_sid"].items():
        reconciled_set = recon["reconciled_by_sid"].get(hole_sid, set())
        reconciled_sorted = reconciled_sorted_by_sid.get(hole_sid, [])
        tx_sid_for_hole = hole_sid if hole_sid is not None else sole_session
        tx_seqs = tx_seqs_by_sid.get(tx_sid_for_hole, []) if tx_sid_for_hole is not None else []
        for lo, hi in intervals:
            interval_total = hi - lo + 1
            interval_recov = _count_in_sorted(reconciled_sorted, lo, hi)
            interval_unrec = max(0, interval_total - interval_recov)
            if interval_unrec == 0:
                continue
            if tx_seqs:
                left = bisect.bisect_left(tx_seqs, lo)
                right = bisect.bisect_right(tx_seqs, hi)
                interval_confirmed = 0
                for idx in range(left, right):
                    if tx_seqs[idx] not in reconciled_set:
                        interval_confirmed += 1
            else:
                interval_confirmed = 0
            interval_confirmed = min(interval_confirmed, interval_unrec)
            confirmed_sent_unrecovered_missing_pkts += interval_confirmed
            unknown_send_unrecovered_missing_pkts += interval_unrec - interval_confirmed

    counts = {cls: 0 for cls in ATTRIBUTION_CLASSES}
    events_out: list[dict[str, Any]] = []
    matched_by_seq = 0
    unmatched_rx = 0

    for rec_idx, rec in enumerate(rx_records):
        ev = rec.get("event")
        if ev in ("session_reset", "stale_session_packet"):
            continue

        rx_sid = _extract_rx_session_id(rec, sole_session)
        if ev == "late_recovery":
            if rec_idx not in duplicate_late_indices or rec_idx in suppressed_dup_late_indices:
                continue
            if rec.get("seq") is None:
                continue

        rx_queue_delay_us = _extract_rx_queue_delay_us(rec)
        rx_socket_drops = _extract_rx_socket_drops(rec)
        rx_clock_step = _extract_rx_clock_step(rec)
        burst_compression_us = 0
        kernel_burst_span_us: float | None = None
        verified_kernel_burst = False
        verified_kernel_gap = False
        app_burst_observed = False
        recovered_seq = 0
        confirmed_sent_missing_seq = 0
        unconfirmed_missing_seq = 0
        missing_seq_total = 0
        tx_delta_us = 0
        tx_delta_known = False
        added_rx_gap_us = 0
        tx_coverage = "none"
        rx_adjacency_valid = False
        duplicate_or_reorder = False
        raw_prev_seq_meta = rec.get("prev_seq")
        prev_seq_out: int | None = int(raw_prev_seq_meta) if raw_prev_seq_meta is not None else None

        if ev == "late_recovery":
            # Unrecovered duplicate late_recovery without a companion rx_long_gap.
            seq = int(rec["seq"])
            tx_rec, sid = match_tx(rec, seq)
            if sid is None:
                sid = rx_sid
            ev_th = _th_for(sid, rx_sid)
            tx_matched = tx_rec is not None
            send_late_us = _tx_send_late_us(tx_rec) if tx_rec is not None else 0
            raw_rx_delta = rec.get("rx_delta_us")
            if raw_rx_delta is None:
                raw_rx_delta = rec.get("rx_gap_us")
            rx_delta_us = int(round(float(raw_rx_delta or 0)))
            duplicate_or_reorder = True
            rx_adjacency_valid = False
            tx_delta_us = 0
            tx_delta_known = False
            added_rx_gap_us = 0
            tx_coverage = "partial" if tx_matched else "none"
        elif ev == "missing_seq":
            raw_lo = rec.get("from_seq")
            if raw_lo is None:
                raw_lo = rec.get("seq", 0)
            raw_hi = rec.get("to_seq")
            if raw_hi is None:
                raw_hi = raw_lo
            lo = int(raw_lo)
            hi = int(raw_hi)
            seq = lo
            tx_rec_at_lo, sid = match_tx(rec, lo)
            if sid is None:
                sid = rx_sid
            if sid is None and rec.get("seq") is not None:
                _, sid = match_tx(rec, int(rec["seq"]))
            ev_th = _th_for(sid, rx_sid)
            s_exp = ev_th["expected_interval_us"]
            s_tx_late = ev_th["tx_late_threshold_us"]

            tx_seqs_for_sid = tx_seqs_by_sid.get(sid, []) if sid is not None else []
            matched_seqs = _tx_seqs_in_range(tx_seqs_for_sid, lo, hi)
            reconciled_set = recon["reconciled_by_sid"].get(rx_sid, set())
            recov_sorted = reconciled_sorted_by_sid.get(rx_sid, [])
            total_in_range = max(0, hi - lo + 1)
            recovered_seq = _count_in_sorted(recov_sorted, lo, hi)
            unrecovered_total = max(0, total_in_range - recovered_seq)
            confirmed_sent_missing_seq = min(
                unrecovered_total,
                sum(1 for s in matched_seqs if s not in reconciled_set),
            )
            unconfirmed_missing_seq = max(0, unrecovered_total - confirmed_sent_missing_seq)
            missing_seq_total = unrecovered_total

            send_late_us = _tx_send_late_us(tx_rec_at_lo) if tx_rec_at_lo is not None else 0
            if sid is not None:
                for s in matched_seqs:
                    other = tx_by_session_seq.get((sid, s))
                    if other is not None:
                        send_late_us = max(send_late_us, _tx_send_late_us(other))
                if rec.get("seq") is not None:
                    trigger_tx = tx_by_session_seq.get((sid, int(rec["seq"])))
                    if trigger_tx is not None:
                        send_late_us = max(send_late_us, _tx_send_late_us(trigger_tx))

            # Check consecutive matched TX pairs inside the hole (if bounded) for sender gaps.
            if sid is not None and matched_seqs and len(matched_seqs) <= 512:
                pair_delta, pair_known, pair_late = _inspect_consecutive_tx_pairs(
                    tx_by_session_seq, sid, matched_seqs, s_exp, s_tx_late
                )
                send_late_us = max(send_late_us, pair_late)
                if pair_known and is_sender_gap(pair_delta, s_exp, s_tx_late):
                    tx_delta_us = pair_delta
                    tx_delta_known = True

            tx_matched = (
                confirmed_sent_missing_seq > 0
                or (recovered_seq > 0 and len(matched_seqs) > 0)
                or (tx_rec_at_lo is not None)
            )
            if total_in_range > 0 and len(matched_seqs) == total_in_range:
                tx_coverage = "complete"
            elif len(matched_seqs) > 0:
                tx_coverage = "partial"
            else:
                tx_coverage = "none"

            raw_rx_delta = rec.get("rx_delta_us")
            if raw_rx_delta is None:
                raw_rx_delta = rec.get("rx_gap_us")
            rx_delta_us = int(round(float(raw_rx_delta or 0)))
            added_rx_gap_us = 0
        elif ev == "rx_burst":
            raw_from = rec.get("from_seq")
            raw_to = rec.get("to_seq")
            raw_seq = rec.get("seq")
            if raw_seq is None:
                raw_seq = raw_from
            if raw_seq is None:
                continue
            seq = int(raw_seq)
            has_range = (
                raw_from is not None and raw_to is not None and int(raw_to) >= int(raw_from)
            )
            lo = int(raw_from) if has_range else seq
            hi = int(raw_to) if has_range else seq
            range_len = hi - lo + 1

            tx_rec_anchor, sid = match_tx(rec, lo)
            if sid is None and seq != lo:
                tx_rec_anchor, sid = match_tx(rec, seq)
            if sid is None:
                sid = rx_sid
            ev_th = _th_for(sid, rx_sid)
            s_exp = ev_th["expected_interval_us"]
            s_tx_late = ev_th["tx_late_threshold_us"]

            pkt_kind = rec.get("rx_packet_kind")
            duplicate_or_reorder = pkt_kind in ("duplicate", "late_recovery")
            rx_adjacency_valid = (
                is_valid_rx_adjacency(True, lo, hi, not rx_clock_step, duplicate_or_reorder)
                if has_range
                else False
            )

            tx_seqs_for_sid = tx_seqs_by_sid.get(sid, []) if sid is not None else []
            matched_seqs = _tx_seqs_in_range(tx_seqs_for_sid, lo, hi)
            full_range_tx_matched = (
                has_range
                and range_len >= 3
                and sid is not None
                and len(matched_seqs) == range_len
            )
            if has_range and range_len > 0:
                if len(matched_seqs) == range_len:
                    tx_coverage = "complete"
                elif len(matched_seqs) > 0:
                    tx_coverage = "partial"
                else:
                    tx_coverage = "none"
            else:
                tx_coverage = "complete" if (tx_rec_anchor is not None) else "none"

            send_late_us = _tx_send_late_us(tx_rec_anchor) if tx_rec_anchor is not None else 0
            if sid is not None:
                for s in matched_seqs:
                    other = tx_by_session_seq.get((sid, s))
                    if other is not None:
                        send_late_us = max(send_late_us, _tx_send_late_us(other))

            tx_log_span_us: int | None = None
            partial_sender_gap = False
            if full_range_tx_matched and sid is not None and range_len <= 4096:
                pair_seqs = list(range(lo + 1, hi + 1))
                pair_delta, pair_known, pair_late = _inspect_consecutive_tx_pairs(
                    tx_by_session_seq, sid, pair_seqs, s_exp, s_tx_late
                )
                send_late_us = max(send_late_us, pair_late)
                tx_lo_rec = tx_by_session_seq.get((sid, lo))
                tx_hi_rec = tx_by_session_seq.get((sid, hi))
                tx_log_span_us = _tx_log_delta_us(tx_lo_rec, tx_hi_rec)
                if pair_known and tx_log_span_us is not None:
                    tx_delta_us = pair_delta
                    tx_delta_known = True
                elif pair_known and is_sender_gap(pair_delta, s_exp, s_tx_late):
                    tx_delta_us = pair_delta
                    tx_delta_known = True
            elif sid is not None and len(matched_seqs) >= 2 and len(matched_seqs) <= 4096:
                pair_delta, pair_known, pair_late = _inspect_consecutive_tx_pairs(
                    tx_by_session_seq, sid, matched_seqs[1:], s_exp, s_tx_late
                )
                send_late_us = max(send_late_us, pair_late)
                if pair_known and is_sender_gap(pair_delta, s_exp, s_tx_late):
                    tx_delta_us = pair_delta
                    tx_delta_known = True
                    partial_sender_gap = True

            if has_range:
                tx_matched = full_range_tx_matched or (
                    len(matched_seqs) > 0
                    and (send_late_us > s_tx_late or partial_sender_gap)
                )
            else:
                tx_matched = tx_rec_anchor is not None

            stamped_tx_span_us = int(round(float(rec.get("tx_span_us") or 0)))
            if tx_log_span_us is not None:
                effective_tx_span_us = (
                    min(tx_log_span_us, stamped_tx_span_us)
                    if stamped_tx_span_us > 0
                    else tx_log_span_us
                )
            else:
                effective_tx_span_us = stamped_tx_span_us

            raw_rx_span = rec.get("burst_span_us")
            if raw_rx_span is None:
                raw_rx_span = rec.get("rx_span_us")
            app_rx_span_us = int(round(float(raw_rx_span))) if raw_rx_span is not None else -1
            burst_count = int(rec.get("burst_count") or 0)

            kernel_burst_span_us = _extract_kernel_burst_span_us(rec, burst_count)
            verified_kernel_burst = (
                (not rx_clock_step)
                and (not duplicate_or_reorder)
                and rx_adjacency_valid
                and full_range_tx_matched
                and tx_delta_known
                and (kernel_burst_span_us is not None)
                and is_compressed_burst(
                    effective_tx_span_us,
                    int(round(kernel_burst_span_us)),
                    burst_count,
                )
            )
            app_burst_observed = (
                (not rx_clock_step)
                and (not duplicate_or_reorder)
                and (app_rx_span_us >= 0)
                and is_compressed_burst(
                    stamped_tx_span_us if stamped_tx_span_us > 0 else effective_tx_span_us,
                    app_rx_span_us,
                    burst_count,
                )
                and (not verified_kernel_burst)
            )
            if verified_kernel_burst and kernel_burst_span_us is not None:
                burst_compression_us = compute_burst_compression_us(
                    effective_tx_span_us, int(round(kernel_burst_span_us))
                )
            elif app_rx_span_us >= 0:
                burst_compression_us = compute_burst_compression_us(
                    stamped_tx_span_us if stamped_tx_span_us > 0 else effective_tx_span_us,
                    app_rx_span_us,
                )

            explicit_rx_delta = rec.get("rx_delta_us")
            if explicit_rx_delta is None:
                explicit_rx_delta = rec.get("rx_gap_us")
            rx_delta_us = int(round(float(explicit_rx_delta))) if explicit_rx_delta is not None else 0
            added_rx_gap_us = (
                compute_added_rx_gap_us(rx_delta_us, tx_delta_us)
                if tx_delta_known and rx_adjacency_valid and not duplicate_or_reorder and rx_delta_us > 0
                else 0
            )

            if rec.get("missing_seq") is not None:
                confirmed_sent_missing_seq = max(0, int(rec["missing_seq"]))
                unconfirmed_missing_seq = max(0, int(rec.get("unconfirmed_missing_seq") or 0))
                recovered_seq = max(0, int(rec.get("recovered_seq") or 0))
                missing_seq_total = confirmed_sent_missing_seq + unconfirmed_missing_seq
            else:
                lookback = max(burst_count, 16)
                hole_end = (hi + 1) if (has_range and range_len <= 4096) else seq
                hole_start = max(0, lo - lookback) if has_range else None
                (
                    confirmed_sent_missing_seq,
                    unconfirmed_missing_seq,
                    recovered_seq,
                    _,
                ) = _preceding_hole_counts(
                    recon,
                    rx_sid,
                    hole_end,
                    tx_by_session_seq,
                    sid if sid is not None else rx_sid,
                    lookback=lookback,
                    start_inclusive=hole_start,
                )
                missing_seq_total = confirmed_sent_missing_seq + unconfirmed_missing_seq
        else:
            # rx_long_gap or per-packet RX record
            if "seq" not in rec or rec["seq"] is None:
                continue
            seq = int(rec["seq"])
            tx_rec, sid = match_tx(rec, seq)
            if sid is None:
                sid = rx_sid
            ev_th = _th_for(sid, rx_sid)
            s_exp = ev_th["expected_interval_us"]
            s_tx_late = ev_th["tx_late_threshold_us"]
            s_rx_gap = ev_th["rx_gap_threshold_us"]

            tx_matched = tx_rec is not None
            send_late_us = _tx_send_late_us(tx_rec) if tx_rec is not None else 0

            raw_rx_delta = rec.get("rx_delta_us")
            if raw_rx_delta is None:
                raw_rx_delta = rec.get("rx_gap_us")
            rx_delta_us = int(round(float(raw_rx_delta or 0)))

            earliest_hole: int | None = None
            if rec.get("missing_seq") is not None:
                confirmed_sent_missing_seq = max(0, int(rec["missing_seq"]))
                unconfirmed_missing_seq = max(0, int(rec.get("unconfirmed_missing_seq") or 0))
                recovered_seq = max(0, int(rec.get("recovered_seq") or 0))
                missing_seq_total = confirmed_sent_missing_seq + unconfirmed_missing_seq
            else:
                (
                    confirmed_sent_missing_seq,
                    unconfirmed_missing_seq,
                    recovered_seq,
                    earliest_hole,
                ) = _preceding_hole_counts(
                    recon,
                    rx_sid,
                    seq,
                    tx_by_session_seq,
                    sid,
                )
                missing_seq_total = confirmed_sent_missing_seq + unconfirmed_missing_seq

            raw_tx_gap = rec.get("tx_gap_us")
            stamped_tx_gap_us = (
                max(0, int(round(float(raw_tx_gap)))) if raw_tx_gap is not None else None
            )

            raw_prev_seq = rec.get("prev_seq")
            raw_prev_sid = rec.get("prev_wire_session_id")
            if raw_prev_sid is None:
                raw_prev_sid = rec.get("prev_session_id")
            pkt_kind = rec.get("rx_packet_kind")
            seen_for_sid = seen_rx_seqs_by_sid.setdefault(rx_sid, set())
            is_repeat_seen = seq in seen_for_sid
            seen_for_sid.add(seq)

            has_preceding_holes = (missing_seq_total > 0) or (recovered_seq > 0)
            gap_tx_baseline_us = 0
            is_companion_dup_gap = rec_idx in matched_dup_gap_indices

            if (
                pkt_kind in ("duplicate", "late_recovery")
                or is_companion_dup_gap
                or is_repeat_seen
            ):
                duplicate_or_reorder = True
                rx_adjacency_valid = False
                tx_delta_us = 0
                tx_delta_known = False
                gap_tx_baseline_us = 0
                if not is_companion_dup_gap and (
                    pkt_kind == "duplicate" or is_repeat_seen
                ):
                    extra_duplicate_rx_packets += 1
            elif raw_prev_seq is not None:
                prev_seq = int(raw_prev_seq)
                same_session = (
                    (raw_prev_sid is None)
                    or (rx_sid is None)
                    or (int(raw_prev_sid) == rx_sid)
                )
                if same_session and prev_seq >= seq:
                    duplicate_or_reorder = True
                    rx_adjacency_valid = False
                    tx_delta_us = 0
                    tx_delta_known = False
                    gap_tx_baseline_us = 0
                    if prev_seq == seq and not is_companion_dup_gap:
                        extra_duplicate_rx_packets += 1
                elif not same_session:
                    # Cross-session gap: never promote to VerifiedPathHold.
                    duplicate_or_reorder = False
                    rx_adjacency_valid = False
                    tx_delta_us = 0
                    tx_delta_known = False
                    gap_tx_baseline_us = 0
                else:
                    # Explicit forward same-session adjacency: match exact TX endpoints (sid, prev_seq) -> (sid, seq).
                    prev_tx = tx_by_session_seq.get((sid, prev_seq)) if sid is not None else None
                    tx_endpoint_delta = _tx_log_delta_us(prev_tx, tx_rec)
                    if prev_seq + 1 == seq and not has_preceding_holes:
                        if tx_endpoint_delta is not None:
                            tx_delta_us = (
                                max(tx_endpoint_delta, stamped_tx_gap_us)
                                if stamped_tx_gap_us is not None
                                else tx_endpoint_delta
                            )
                            tx_delta_known = True
                            rx_adjacency_valid = is_valid_rx_adjacency(
                                True, prev_seq, seq, not rx_clock_step, False
                            )
                            gap_tx_baseline_us = tx_delta_us
                        else:
                            tx_delta_us = 0
                            tx_delta_known = False
                            rx_adjacency_valid = False
                            gap_tx_baseline_us = 0
                    else:
                        span_start = prev_seq + 1
                        if earliest_hole is not None and earliest_hole < span_start:
                            span_start = max(1, earliest_hole)
                        if seq >= span_start and (seq - span_start) <= 512:
                            seqs_to_check = list(range(span_start, seq + 1))
                        else:
                            seqs_to_check = [seq] if seq > 0 else []
                        tx_delta_us, pair_delta_known, window_late = _inspect_consecutive_tx_pairs(
                            tx_by_session_seq, sid, seqs_to_check, s_exp, s_tx_late
                        )
                        send_late_us = max(send_late_us, window_late)
                        tx_delta_known = pair_delta_known and (
                            tx_endpoint_delta is not None
                            or is_sender_gap(tx_delta_us, s_exp, s_tx_late)
                        )
                        rx_adjacency_valid = (
                            tx_endpoint_delta is not None
                            and is_valid_rx_adjacency(
                                True, prev_seq, seq, not rx_clock_step, False
                            )
                        )
                        gap_tx_baseline_us = max(
                            tx_endpoint_delta or 0,
                            tx_delta_us,
                            stamped_tx_gap_us or 0,
                            (seq - prev_seq) * s_exp,
                        )
            else:
                # Unknown adjacency (prev_seq absent): NEVER promote to VerifiedPathHold,
                # while still checking (sid, seq - 1) -> (sid, seq) and wire tx_gap_us for SenderGap.
                rx_adjacency_valid = False
                if not has_preceding_holes:
                    if sid is not None and tx_rec is not None and seq > 0:
                        prev_tx = tx_by_session_seq.get((sid, seq - 1))
                        tx_log_delta = _tx_log_delta_us(prev_tx, tx_rec)
                    else:
                        tx_log_delta = None

                    if tx_log_delta is not None:
                        tx_delta_us = (
                            max(tx_log_delta, stamped_tx_gap_us)
                            if stamped_tx_gap_us is not None
                            else tx_log_delta
                        )
                        tx_delta_known = True
                    elif stamped_tx_gap_us is not None and is_sender_gap(
                        stamped_tx_gap_us, s_exp, s_tx_late
                    ):
                        tx_delta_us = stamped_tx_gap_us
                        tx_delta_known = True
                    else:
                        tx_delta_us = 0
                        tx_delta_known = False
                    gap_tx_baseline_us = tx_delta_us
                else:
                    start_s = (
                        max(1, earliest_hole)
                        if earliest_hole is not None
                        else max(1, seq - missing_seq_total - recovered_seq)
                    )
                    if seq >= start_s and (seq - start_s) <= 512:
                        seqs_to_check = list(range(start_s, seq + 1))
                    else:
                        seqs_to_check = [seq] if seq > 0 else []
                    tx_delta_us, tx_delta_known, window_late = _inspect_consecutive_tx_pairs(
                        tx_by_session_seq, sid, seqs_to_check, s_exp, s_tx_late
                    )
                    send_late_us = max(send_late_us, window_late)

                    gap_tx_baseline_us = max(
                        tx_delta_us,
                        stamped_tx_gap_us or 0,
                        (1 + missing_seq_total + recovered_seq) * s_exp,
                    )
                    if sid is not None and earliest_hole is not None and earliest_hole > 0:
                        span_delta = _tx_log_delta_us(
                            tx_by_session_seq.get((sid, earliest_hole - 1)), tx_rec
                        )
                        if span_delta is not None:
                            gap_tx_baseline_us = max(gap_tx_baseline_us, span_delta)

            added_rx_gap_us = (
                compute_added_rx_gap_us(rx_delta_us, gap_tx_baseline_us)
                if tx_delta_known and rx_adjacency_valid and not duplicate_or_reorder
                else 0
            )

            raw_kernel_gap = rec.get("kernel_rx_gap_us")
            if (
                rx_adjacency_valid
                and not rx_clock_step
                and not duplicate_or_reorder
                and raw_kernel_gap is not None
                and tx_delta_known
            ):
                kernel_gap_us = int(round(float(raw_kernel_gap)))
                verified_kernel_gap = kernel_gap_us > s_rx_gap and has_confirmed_added_rx_gap(
                    kernel_gap_us,
                    gap_tx_baseline_us,
                    s_exp,
                    s_rx_gap,
                )
            else:
                verified_kernel_gap = False

            if unconfirmed_missing_seq > 0:
                tx_coverage = (
                    "partial" if (tx_matched or confirmed_sent_missing_seq > 0) else "none"
                )
            elif tx_matched:
                tx_coverage = "complete" if tx_delta_known else "partial"
            else:
                tx_coverage = "none"

        if tx_matched:
            matched_by_seq += 1
        else:
            unmatched_rx += 1

        session_expected_interval_us = ev_th["expected_interval_us"]
        attribution = classify_event(
            send_late_us=send_late_us,
            tx_delta_us=tx_delta_us,
            tx_delta_known=tx_delta_known,
            rx_delta_us=rx_delta_us,
            rx_queue_delay_us=rx_queue_delay_us,
            missing_seq=confirmed_sent_missing_seq,
            unconfirmed_missing_seq=unconfirmed_missing_seq,
            recovered_seq=recovered_seq,
            rx_socket_drops=rx_socket_drops,
            rx_clock_step=rx_clock_step,
            tx_matched=tx_matched,
            verified_kernel_burst=verified_kernel_burst,
            verified_kernel_gap=verified_kernel_gap,
            app_burst_observed=app_burst_observed,
            expected_interval_us=session_expected_interval_us,
            tx_late_threshold_us=ev_th["tx_late_threshold_us"],
            rx_gap_threshold_us=ev_th["rx_gap_threshold_us"],
            vm_queue_threshold_us=ev_th["vm_queue_threshold_us"],
            rx_adjacency_valid=rx_adjacency_valid,
            duplicate_or_reorder=duplicate_or_reorder,
        )
        counts[attribution] += 1

        events_out.append(
            {
                "session_id": sid,
                "seq": seq,
                "prev_seq": prev_seq_out,
                "event": ev or "rx_packet",
                "attribution": attribution,
                "tx_matched": tx_matched,
                "tx_coverage": tx_coverage,
                "send_late_us": send_late_us,
                "tx_delta_us": tx_delta_us,
                "tx_delta_known": tx_delta_known,
                "rx_delta_us": rx_delta_us,
                "added_rx_gap_us": added_rx_gap_us,
                "gap_excess_us": compute_gap_excess_us(rx_delta_us, session_expected_interval_us),
                "rx_queue_delay_us": rx_queue_delay_us,
                "missing_seq": missing_seq_total,
                "confirmed_sent_missing_seq": confirmed_sent_missing_seq,
                "unknown_send_missing_seq": unconfirmed_missing_seq,
                "recovered_seq": recovered_seq,
                "rx_socket_drops": rx_socket_drops,
                "rx_clock_step": rx_clock_step,
                "rx_adjacency_valid": rx_adjacency_valid,
                "duplicate_or_reorder": duplicate_or_reorder,
                "session_interval_us": session_expected_interval_us,
                "kernel_burst_span_us": kernel_burst_span_us,
                "verified_kernel_burst": verified_kernel_burst,
                "verified_kernel_gap": verified_kernel_gap,
                "app_burst_observed": app_burst_observed,
                "verified_wire_timing": verified_kernel_burst or verified_kernel_gap,
                "burst_compression_us": burst_compression_us,
                "compressed_burst": verified_kernel_burst,
                "utc": rec.get("utc"),
            }
        )

    return {
        "mode": "sequence_matched",
        "attribution_scope": "end_to_end_tx_rx_observation",
        "mechanism_note": (
            "End-to-end TX/RX timing and sequence evidence only; "
            "cannot identify link-layer or DOCSIS mechanisms on its own."
        ),
        "thresholds_us": default_th,
        "mixed_cadence_detected": mixed_cadence_detected,
        "session_thresholds_us": session_thresholds_us,
        "tx_records_loaded": len(tx_by_session_seq),
        "sessions_seen": sorted(sessions_seen),
        "rx_events_analyzed": len(events_out),
        "matched_by_seq": matched_by_seq,
        "unmatched_rx_events": unmatched_rx,
        "session_resets": recon["session_resets"],
        "stale_session_packets": recon["stale_session_packets"],
        "late_recoveries": recon["late_recoveries"],
        "duplicate_rx_packets": recon["duplicate_late_count"] + extra_duplicate_rx_packets,
        "reconciled_missing_pkts": recon["reconciled_missing_pkts"],
        "unrecovered_missing_pkts": recon["unrecovered_missing_pkts"],
        "confirmed_sent_unrecovered_missing_pkts": confirmed_sent_unrecovered_missing_pkts,
        "unknown_send_unrecovered_missing_pkts": unknown_send_unrecovered_missing_pkts,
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
        f"- **Scope:** `{res['attribution_scope']}` — {res['mechanism_note']}",
        f"- **TX records loaded:** {res['tx_records_loaded']} (sessions: {len(res['sessions_seen'])})",
        f"- **RX events analyzed:** {res['rx_events_analyzed']} "
        f"(matched by seq: {res['matched_by_seq']}, unmatched: {res['unmatched_rx_events']})",
        f"- **Missing-sequence reconciliation:** reconciled={res['reconciled_missing_pkts']}, "
        f"unrecovered={res['unrecovered_missing_pkts']} "
        f"(confirmed_sent={res['confirmed_sent_unrecovered_missing_pkts']}, "
        f"unknown_send={res['unknown_send_unrecovered_missing_pkts']}), "
        f"duplicate_rx_packets={res['duplicate_rx_packets']}, "
        f"live_ledger_overflow_detected={res['live_ledger_overflow_detected']}",
        f"- **Thresholds (us):** interval={th['expected_interval_us']}, "
        f"tx_late>{th['tx_late_threshold_us']}, rx_gap>{th['rx_gap_threshold_us']}, "
        f"vm_queue>{th['vm_queue_threshold_us']} "
        f"(mixed_cadence_detected={res['mixed_cadence_detected']})",
        "",
        "| Attribution Class | Count | Category |",
        "| --- | ---: | --- |",
        f"| `RxSocketDrop` | {c['RxSocketDrop']} | Host (RX socket drop) |",
        f"| `ClockStep` | {c['ClockStep']} | Host (RX clock step / broken clock continuity / timestamp inversion) |",
        f"| `LateTx` | {c['LateTx']} | Host (TX send deadline slip) |",
        f"| `SenderGap` | {c['SenderGap']} | Host (TX inter-packet send gap) |",
        f"| `VmReadDelay` | {c['VmReadDelay']} | Host (RX kernel-to-userspace queue delay) |",
        f"| `DuplicateOrReorder` | {c['DuplicateOrReorder']} | Indeterminate (duplicate or non-monotonic out-of-order receipt) |",
        f"| `UnmatchedTx` | {c['UnmatchedTx']} | Indeterminate (missing or partial TX send coverage) |",
        f"| `RecoveredReorder` | {c['RecoveredReorder']} | Indeterminate (hole fully recovered after drain) |",
        f"| `AppObservedBurst` | {c['AppObservedBurst']} | Indeterminate (userspace-only burst without full kernel span) |",
        f"| `UnverifiedRxGap` | {c['UnverifiedRxGap']} | Indeterminate (RX gap without valid adjacency or confirmed kernel-added delay) |",
        f"| `ConfirmedSendLoss` | {c['ConfirmedSendLoss']} | Path (confirmed-sent unrecovered missing seq after drain) |",
        f"| `VerifiedPathHold` | {c['VerifiedPathHold']} | Path (kernel-verified zero-loss burst or added-delay hold) |",
        f"| `Clean` | {c['Clean']} | Clean |",
    ]
    return "\n".join(lines)


def format_seq_matched_text(res: dict[str, Any]) -> str:
    th = res["thresholds_us"]
    c = res["attribution_counts"]
    lines = [
        f"mode:                     sequence_matched (interval={th['expected_interval_us']} us, "
        f"mixed_cadence={res['mixed_cadence_detected']}, scope={res['attribution_scope']})",
        f"mechanism_note:           {res['mechanism_note']}",
        f"tx_records_loaded:        {res['tx_records_loaded']} (sessions={len(res['sessions_seen'])})",
        f"rx_events_analyzed:       {res['rx_events_analyzed']} (matched={res['matched_by_seq']}, unmatched={res['unmatched_rx_events']})",
        f"missing_reconciliation:   reconciled={res['reconciled_missing_pkts']}, "
        f"unrecovered={res['unrecovered_missing_pkts']} "
        f"(confirmed_sent={res['confirmed_sent_unrecovered_missing_pkts']}, "
        f"unknown_send={res['unknown_send_unrecovered_missing_pkts']}), "
        f"duplicate_rx_packets={res['duplicate_rx_packets']}, "
        f"live_ledger_overflow={res['live_ledger_overflow_detected']}",
        f"attribution_counts:       "
        f"VerifiedPathHold={c['VerifiedPathHold']}, ConfirmedSendLoss={c['ConfirmedSendLoss']}, "
        f"LateTx={c['LateTx']}, SenderGap={c['SenderGap']}, "
        f"VmReadDelay={c['VmReadDelay']}, ClockStep={c['ClockStep']}, "
        f"RxSocketDrop={c['RxSocketDrop']}, DuplicateOrReorder={c['DuplicateOrReorder']}, "
        f"UnmatchedTx={c['UnmatchedTx']}, RecoveredReorder={c['RecoveredReorder']}, "
        f"AppObservedBurst={c['AppObservedBurst']}, UnverifiedRxGap={c['UnverifiedRxGap']}, "
        f"Clean={c['Clean']}",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Legacy UTC association correlator (--gap-log / --event-log / --stalls)
# ---------------------------------------------------------------------------


def _is_kernel_verified_rx_burst(
    rec: dict[str, Any],
    vm_queue_threshold_us: float,
) -> bool:
    if _extract_rx_clock_step(rec) or _is_rx_host_event(rec, vm_queue_threshold_us):
        return False
    burst_count = int(rec.get("burst_count") or 0)
    if burst_count < 3:
        return False
    tx_span_us = int(round(float(rec.get("tx_span_us") or 0)))
    if tx_span_us <= 0:
        return False
    kernel_span_us = _extract_kernel_burst_span_us(rec, burst_count)
    if kernel_span_us is None:
        return False
    return is_compressed_burst(tx_span_us, int(round(kernel_span_us)), burst_count)


def _is_app_observed_rx_burst(
    rec: dict[str, Any],
    vm_queue_threshold_us: float,
) -> bool:
    if _extract_rx_clock_step(rec) or _is_rx_host_event(rec, vm_queue_threshold_us):
        return False
    if _is_kernel_verified_rx_burst(rec, vm_queue_threshold_us):
        return False
    burst_count = int(rec.get("burst_count") or 0)
    tx_span_us = int(round(float(rec.get("tx_span_us") or 0)))
    raw_rx_span = rec.get("burst_span_us")
    if raw_rx_span is None:
        raw_rx_span = rec.get("rx_span_us")
    if raw_rx_span is None:
        return False
    app_rx_span_us = int(round(float(raw_rx_span)))
    return is_compressed_burst(tx_span_us, app_rx_span_us, burst_count)


def _is_duplicate_or_reorder_rx_gap(
    g: dict[str, Any],
    matched_dup_gap_obj_ids: set[int],
    seen_rx_gap_seqs_by_sid: dict[int | None, set[int]] | None = None,
) -> tuple[bool, bool]:
    """Return `(is_dup_or_reorder, is_exact_duplicate)` for an `rx_long_gap` record."""
    pkt_kind = g.get("rx_packet_kind")
    rx_sid = _extract_rx_session_id(g, None)
    raw_seq = g.get("seq")
    if pkt_kind == "duplicate":
        return True, True
    if pkt_kind == "late_recovery":
        return True, False
    if id(g) in matched_dup_gap_obj_ids:
        return True, True
    if raw_seq is not None:
        seq = int(raw_seq)
        if seen_rx_gap_seqs_by_sid is not None and seq in seen_rx_gap_seqs_by_sid.get(rx_sid, set()):
            return True, True
        raw_prev_seq = g.get("prev_seq")
        if raw_prev_seq is not None:
            raw_prev_sid = g.get("prev_wire_session_id")
            if raw_prev_sid is None:
                raw_prev_sid = g.get("prev_session_id")
            same_session = (
                (raw_prev_sid is None)
                or (rx_sid is None)
                or (int(raw_prev_sid) == rx_sid)
            )
            if same_session:
                prev_seq = int(raw_prev_seq)
                if prev_seq == seq:
                    return True, True
                if prev_seq > seq:
                    return True, False
    return False, False


def _has_same_session_prev_or_unset(g: dict[str, Any]) -> bool:
    raw_prev_sid = g.get("prev_wire_session_id")
    if raw_prev_sid is None:
        raw_prev_sid = g.get("prev_session_id")
    rx_sid = _extract_rx_session_id(g, None)
    return (raw_prev_sid is None) or (rx_sid is None) or (int(raw_prev_sid) == rx_sid)


def _has_valid_utc_rx_gap_adjacency(
    g: dict[str, Any],
    matched_dup_gap_obj_ids: set[int],
    is_dup_or_reorder: bool = False,
) -> bool:
    if is_dup_or_reorder or _extract_rx_clock_step(g) or id(g) in matched_dup_gap_obj_ids:
        return False
    pkt_kind = g.get("rx_packet_kind")
    if pkt_kind in ("duplicate", "late_recovery"):
        return False
    raw_seq = g.get("seq")
    raw_prev_seq = g.get("prev_seq")
    if raw_seq is None or raw_prev_seq is None:
        return False
    seq = int(raw_seq)
    prev_seq = int(raw_prev_seq)
    same_session = _has_same_session_prev_or_unset(g)
    return is_valid_rx_adjacency(
        same_session=same_session,
        prev_seq=prev_seq,
        cur_seq=seq,
        clock_continuous=True,
        duplicate_or_reorder=False,
    )


def _is_verified_rx_long_gap(
    g: dict[str, Any],
    interval_us: float,
    tx_clean_ceiling_us: float,
    kernel_verified_bursts: list[dict[str, Any]],
    pad_ns: int,
    vm_queue_threshold_us: float,
    matched_dup_gap_obj_ids: set[int] | None = None,
    is_dup_or_reorder: bool = False,
) -> bool:
    if _extract_rx_clock_step(g) or _is_rx_host_event(g, vm_queue_threshold_us):
        return False
    if not _has_valid_utc_rx_gap_adjacency(
        g,
        matched_dup_gap_obj_ids if matched_dup_gap_obj_ids is not None else set(),
        is_dup_or_reorder=is_dup_or_reorder,
    ):
        return False
    tx_g = g.get("tx_gap_us")
    if tx_g is None:
        return False
    tx_g_f = float(tx_g)
    if tx_g_f < 0.0 or tx_g_f > tx_clean_ceiling_us:
        return False
    raw_kernel_gap = g.get("kernel_rx_gap_us")
    if raw_kernel_gap is not None:
        kg_f = float(raw_kernel_gap)
        if kg_f > tx_clean_ceiling_us and (kg_f - tx_g_f) > (tx_clean_ceiling_us - interval_us):
            return True
    g_ns = _extract_event_unix_ns(g)
    if g_ns is not None:
        for b in kernel_verified_bursts:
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
    session_intervals, default_interval_us, mixed_cadence_detected = _resolve_session_cadences(
        tx_records=tx_gaps,
        tx_summary=tx_summary,
        rx_records=rx_events,
        rx_summary=rx_summary,
        cli_interval_us=interval_us,
    )
    session_thresholds_by_sid: dict[int | None, dict[str, int]] = {
        s: _build_thresholds(iv) for s, iv in session_intervals.items()
    }
    session_thresholds_us: dict[str, dict[str, int]] = {
        (str(s) if s is not None else "default"): th
        for s, th in session_thresholds_by_sid.items()
    }

    def _ev_interval_us(rec: dict[str, Any]) -> float:
        sid = _extract_rx_session_id(rec, None)
        return session_intervals.get(sid, default_interval_us)

    missing_events = [e for e in rx_events if e.get("event") == "missing_seq"]
    late_events = [e for e in rx_events if e.get("event") == "late_recovery"]
    rx_gaps = [e for e in rx_events if e.get("event") == "rx_long_gap"]
    rx_bursts = [e for e in rx_events if e.get("event") == "rx_burst"]

    recon = reconcile_missing_holes(rx_events, rx_summary=rx_summary, default_sid=None)
    reconciled_sorted_by_sid = recon["reconciled_sorted_by_sid"]
    unrecovered_missing_pkts = recon["unrecovered_missing_pkts"]
    reconciled_missing_pkts = recon["reconciled_missing_pkts"]
    duplicate_late_indices: set[int] = recon["duplicate_late_indices"]
    matched_dup_gap_indices, _ = _match_companion_duplicate_gaps(
        rx_events, duplicate_late_indices, None
    )
    matched_dup_gap_obj_ids = {id(rx_events[i]) for i in matched_dup_gap_indices}
    duplicate_late_events = [rx_events[i] for i in sorted(duplicate_late_indices)]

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

    # Classify every rx_burst into kernel-verified vs app-observed vs host/unverified.
    clock_step_rx_bursts = 0
    rx_host_attributed_rx_bursts = 0
    kernel_verified_rx_bursts = 0
    app_observed_rx_bursts = 0
    unverified_rx_bursts = 0
    kernel_verified_bursts: list[dict[str, Any]] = []
    for b in rx_bursts:
        b_vm_th = _ev_interval_us(b)
        if _is_rx_socket_drop_event(b):
            rx_host_attributed_rx_bursts += 1
        elif _extract_rx_clock_step(b):
            clock_step_rx_bursts += 1
        elif _is_rx_host_event(b, b_vm_th):
            rx_host_attributed_rx_bursts += 1
        elif _is_kernel_verified_rx_burst(b, b_vm_th):
            kernel_verified_rx_bursts += 1
            kernel_verified_bursts.append(b)
        elif _is_app_observed_rx_burst(b, b_vm_th):
            app_observed_rx_bursts += 1
        else:
            unverified_rx_bursts += 1

    # Classify every rx_long_gap, eliminating host/clock/duplicate artifacts before association claims.
    clock_step_rx_gaps = 0
    rx_host_attributed_rx_gaps = 0
    duplicate_or_reorder_rx_gaps = 0
    host_tx_attributed_rx_gaps = 0
    rx_hole_associated_rx_gaps = 0
    recovered_reorder_associated_rx_gaps = 0
    kernel_verified_zero_loss_gaps = 0
    unverified_rx_gaps = 0
    pad_ns = int(pad_ms * 1_000_000)

    seen_rx_gap_seqs_by_sid: dict[int | None, set[int]] = {}
    dup_rx_gap_ids: set[int] = set()
    extra_duplicate_rx_packets = 0

    for g in rx_gaps:
        is_dup, is_exact_dup = _is_duplicate_or_reorder_rx_gap(
            g, matched_dup_gap_obj_ids, seen_rx_gap_seqs_by_sid
        )
        g_sid = _extract_rx_session_id(g, None)
        g_seq = int(g["seq"]) if g.get("seq") is not None else None
        if g_seq is not None:
            seen_rx_gap_seqs_by_sid.setdefault(g_sid, set()).add(g_seq)
        if is_dup:
            dup_rx_gap_ids.add(id(g))
            if is_exact_dup and id(g) not in matched_dup_gap_obj_ids:
                extra_duplicate_rx_packets += 1

        g_int = _ev_interval_us(g)
        g_tx_ceiling = g_int * 2.0
        g_vm_th = g_int

        if _is_rx_socket_drop_event(g):
            rx_host_attributed_rx_gaps += 1
            continue
        if _extract_rx_clock_step(g):
            clock_step_rx_gaps += 1
            continue
        if _is_rx_host_event(g, g_vm_th):
            rx_host_attributed_rx_gaps += 1
            continue
        if is_dup:
            duplicate_or_reorder_rx_gaps += 1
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
            and _has_same_session_prev_or_unset(g)
            and float(tx_g) > g_tx_ceiling
            and not nearby_unrecovered_loss
            and not nearby_recovered_reorder
        ):
            host_tx_attributed_rx_gaps += 1
        elif nearby_unrecovered_loss:
            rx_hole_associated_rx_gaps += 1
        elif nearby_recovered_reorder:
            recovered_reorder_associated_rx_gaps += 1
        elif _is_verified_rx_long_gap(
            g,
            g_int,
            g_tx_ceiling,
            kernel_verified_bursts,
            pad_ns,
            g_vm_th,
            matched_dup_gap_obj_ids=matched_dup_gap_obj_ids,
            is_dup_or_reorder=False,
        ):
            kernel_verified_zero_loss_gaps += 1
        else:
            unverified_rx_gaps += 1

    def _is_sender_gap_rx_event(g: dict[str, Any]) -> bool:
        if id(g) in dup_rx_gap_ids or not _has_same_session_prev_or_unset(g):
            return False
        g_int = _ev_interval_us(g)
        if _extract_rx_clock_step(g) or _is_rx_host_event(g, g_int):
            return False
        tx_g = g.get("tx_gap_us")
        if tx_g is None or float(tx_g) <= g_int * 2.0:
            return False
        g_ns = _extract_event_unix_ns(g)
        nearby_unrec = g_ns is not None and any(
            (m_ns := _extract_event_unix_ns(m)) is not None and abs(m_ns - g_ns) <= pad_ns
            for m in unrecovered_missing_events
        )
        nearby_recov = g_ns is not None and any(
            (m_ns := _extract_event_unix_ns(m)) is not None and abs(m_ns - g_ns) <= pad_ns
            for m in recovered_missing_events
        )
        return not nearby_unrec and not nearby_recov

    rx_diagnostic_events = [
        r for r in rx_events if r.get("event") in ("missing_seq", "rx_long_gap", "rx_burst")
    ] + duplicate_late_events
    stall_report = []
    counts = {
        "rx_host_artifact": 0,
        "clock_step_artifact": 0,
        "host_tx_gap": 0,
        "duplicate_or_reorder_association": 0,
        "unverified_rx_hole_association": 0,
        "recovered_reorder_association": 0,
        "kernel_verified_hold_or_burst_association": 0,
        "app_observed_burst_association": 0,
        "unverified_rx_gap_association": 0,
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
        hit_dup_late = [
            d
            for d in duplicate_late_events
            if (ts := _extract_event_unix_ns(d)) is not None and lo <= ts <= hi
        ]
        hit_dup_rx_gap = [g for g in hit_rx_gap if id(g) in dup_rx_gap_ids]

        hit_rx_socket_drop = [r for r in hit_rx_diag if _is_rx_socket_drop_event(r)]
        hit_clock_step = [r for r in hit_rx_diag if _extract_rx_clock_step(r)]
        hit_rx_host = [r for r in hit_rx_diag if _is_rx_host_event(r, _ev_interval_us(r))]
        hit_sender_rx_gap = [g for g in hit_rx_gap if _is_sender_gap_rx_event(g)]
        hit_kernel_verified_burst = [
            b for b in hit_burst if _is_kernel_verified_rx_burst(b, _ev_interval_us(b))
        ]
        hit_app_observed_burst = [
            b for b in hit_burst if _is_app_observed_rx_burst(b, _ev_interval_us(b))
        ]
        hit_verified_rx_gap = [
            g
            for g in hit_rx_gap
            if _is_verified_rx_long_gap(
                g,
                _ev_interval_us(g),
                _ev_interval_us(g) * 2.0,
                kernel_verified_bursts,
                pad_ns,
                _ev_interval_us(g),
                matched_dup_gap_obj_ids=matched_dup_gap_obj_ids,
                is_dup_or_reorder=(id(g) in dup_rx_gap_ids),
            )
        ]
        hit_unverified_rx_gap = [
            g
            for g in hit_rx_gap
            if id(g) not in dup_rx_gap_ids
            and not _extract_rx_clock_step(g)
            and not _is_rx_host_event(g, _ev_interval_us(g))
            and g not in hit_sender_rx_gap
            and g not in hit_verified_rx_gap
        ]
        hit_unverified_burst = [
            b
            for b in hit_burst
            if not _extract_rx_clock_step(b)
            and not _is_rx_host_event(b, _ev_interval_us(b))
            and b not in hit_kernel_verified_burst
            and b not in hit_app_observed_burst
        ]

        if hit_rx_socket_drop:
            label = "rx_host_artifact"
        elif hit_clock_step:
            label = "clock_step_artifact"
        elif hit_tx or hit_sender_rx_gap:
            label = "host_tx_gap"
        elif hit_rx_host:
            label = "rx_host_artifact"
        elif hit_unrecovered_miss:
            label = "unverified_rx_hole_association"
        elif hit_kernel_verified_burst or hit_verified_rx_gap:
            label = "kernel_verified_hold_or_burst_association"
        elif hit_recovered_miss:
            label = "recovered_reorder_association"
        elif hit_dup_rx_gap or hit_dup_late:
            label = "duplicate_or_reorder_association"
        elif hit_app_observed_burst:
            label = "app_observed_burst_association"
        elif hit_unverified_rx_gap or hit_unverified_burst:
            label = "unverified_rx_gap_association"
        else:
            label = "unexplained_clean"
        counts[label] += 1
        stall_report.append(
            {
                "start_ns": st["start_ns"],
                "peak_ms": st["peak_ms"],
                "classification": label,
                "tx_gaps": len(hit_tx),
                "sender_rx_gaps": len(hit_sender_rx_gap),
                "duplicate_or_reorder_events": len(hit_dup_rx_gap) + len(hit_dup_late),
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
        "mode": "utc_association",
        "attribution_scope": "utc_window_association_without_per_packet_tx_log",
        "mechanism_note": (
            "UTC-window association without per-packet TX send coverage; "
            "cannot establish per-sequence send proof or link-layer/DOCSIS mechanism."
        ),
        "interval_us": default_interval_us,
        "mixed_cadence_detected": mixed_cadence_detected,
        "session_thresholds_us": session_thresholds_us,
        "pad_ms": pad_ms,
        "tx_gap_count": len(tx_gaps),
        "rx_missing_events": len(missing_events),
        "rx_unrecovered_missing_events": len(unrecovered_missing_events),
        "rx_recovered_missing_events": len(recovered_missing_events),
        "rx_unrecovered_missing_pkts": unrecovered_missing_pkts,
        "rx_recovered_missing_pkts": reconciled_missing_pkts,
        "unrecovered_missing_pkts": unrecovered_missing_pkts,
        "reconciled_missing_pkts": reconciled_missing_pkts,
        "confirmed_sent_unrecovered_missing_pkts": 0,
        "unknown_send_unrecovered_missing_pkts": unrecovered_missing_pkts,
        "live_ledger_overflow_detected": recon["live_ledger_overflow_detected"],
        "rx_late_recoveries": len(late_events),
        "rx_stale_session_packets": recon["stale_session_packets"],
        "duplicate_rx_packets": recon["duplicate_late_count"] + extra_duplicate_rx_packets,
        "rx_long_gap_count": len(rx_gaps),
        "rx_long_gap_breakdown": {
            "clock_step": clock_step_rx_gaps,
            "rx_host_attributed": rx_host_attributed_rx_gaps,
            "duplicate_or_reorder": duplicate_or_reorder_rx_gaps,
            "host_tx_attributed": host_tx_attributed_rx_gaps,
            "rx_hole_associated": rx_hole_associated_rx_gaps,
            "recovered_reorder_associated": recovered_reorder_associated_rx_gaps,
            "kernel_verified_zero_loss_gap": kernel_verified_zero_loss_gaps,
            "unverified_rx_gap": unverified_rx_gaps,
        },
        "rx_burst_count": len(rx_bursts),
        "rx_burst_breakdown": {
            "clock_step": clock_step_rx_bursts,
            "rx_host_attributed": rx_host_attributed_rx_bursts,
            "kernel_verified_burst": kernel_verified_rx_bursts,
            "app_observed_burst": app_observed_rx_bursts,
            "unverified_burst": unverified_rx_bursts,
        },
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
        help="TX send_late_us threshold for LateTx / SenderGap attribution (default: interval_us)",
    )
    ap.add_argument(
        "--rx-gap-threshold-us",
        type=float,
        default=None,
        help="RX delta threshold for VerifiedPathHold / UnverifiedRxGap attribution (default: 2 * interval_us)",
    )
    ap.add_argument(
        "--vm-queue-threshold-us",
        type=float,
        default=None,
        help="RX kernel-to-userspace queue delay threshold for VmReadDelay attribution (default: interval_us)",
    )
    ap.add_argument("--markdown", action="store_true", help="Emit Markdown summary (sequence-matched mode)")

    # Legacy UTC association mode flags
    ap.add_argument("--gap-log", "--tx-gaps", dest="gap_log", type=Path, help="Path to sprinkler run --gap-log JSONL")
    ap.add_argument(
        "--event-log",
        "--rx-events",
        dest="event_log",
        type=Path,
        help="Path to sprinkler sink --event-log JSONL (UTC association mode)",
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
        try:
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
        except ValueError as exc:
            ap.error(str(exc))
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

    try:
        res = analyze(tx_gaps, tx_summary, rx_events, rx_summary, stalls, args.interval_us, args.pad_ms)
    except ValueError as exc:
        ap.error(str(exc))

    if args.json:
        print(json.dumps(res, indent=2))
    else:
        bd = res["rx_long_gap_breakdown"]
        bbd = res["rx_burst_breakdown"]
        print(f"mode:                     {res['mode']} (scope={res['attribution_scope']})")
        print(f"mechanism_note:           {res['mechanism_note']}")
        print(
            f"interval_us:              {res['interval_us']:.1f} us "
            f"(mixed_cadence={res['mixed_cadence_detected']}, pad +/- {res['pad_ms']:.0f} ms)"
        )
        print(f"tx_gaps:                  {res['tx_gap_count']}")
        print(
            f"rx_missing_events:        {res['rx_missing_events']} "
            f"(unrecovered pkts={res['rx_unrecovered_missing_pkts']}, "
            f"confirmed_sent={res['confirmed_sent_unrecovered_missing_pkts']}, "
            f"unknown_send={res['unknown_send_unrecovered_missing_pkts']}, "
            f"reconciled pkts={res['reconciled_missing_pkts']}, "
            f"late_recoveries={res['rx_late_recoveries']}, "
            f"duplicate_rx_packets={res['duplicate_rx_packets']}, "
            f"live_ledger_overflow={res['live_ledger_overflow_detected']})"
        )
        print(
            f"rx_long_gaps:             {res['rx_long_gap_count']} "
            f"(kernel_verified_gap={bd['kernel_verified_zero_loss_gap']}, "
            f"unverified={bd['unverified_rx_gap']}, "
            f"duplicate_or_reorder={bd['duplicate_or_reorder']}, "
            f"rx_hole_assoc={bd['rx_hole_associated']}, "
            f"recovered_reorder_assoc={bd['recovered_reorder_associated']}, "
            f"host_tx={bd['host_tx_attributed']}, "
            f"rx_host={bd['rx_host_attributed']}, "
            f"clock_step={bd['clock_step']})"
        )
        print(
            f"rx_bursts:                {res['rx_burst_count']} "
            f"(kernel_verified={bbd['kernel_verified_burst']}, "
            f"app_observed={bbd['app_observed_burst']}, "
            f"unverified={bbd['unverified_burst']}, "
            f"rx_host={bbd['rx_host_attributed']}, "
            f"clock_step={bbd['clock_step']}, "
            f"max_burst_pkts={res['max_burst_packets']})"
        )
        if res["stalls_analyzed"]:
            c = res["stall_classifications"]
            print(
                f"stalls ({res['stalls_analyzed']}):            "
                f"kernel_verified_hold_or_burst={c['kernel_verified_hold_or_burst_association']}, "
                f"app_observed_burst={c['app_observed_burst_association']}, "
                f"duplicate_or_reorder={c['duplicate_or_reorder_association']}, "
                f"unverified_rx_gap={c['unverified_rx_gap_association']}, "
                f"unverified_rx_hole={c['unverified_rx_hole_association']}, "
                f"recovered_reorder={c['recovered_reorder_association']}, "
                f"host_tx_gap={c['host_tx_gap']}, "
                f"rx_host={c['rx_host_artifact']}, "
                f"clock_step={c['clock_step_artifact']}, "
                f"clean={c['unexplained_clean']}"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
