#!/usr/bin/env python3
"""Correlate sprinkler TX logs, sink RX logs, and optional stall windows.

Supports two modes:
  1. Sequence-matched mode (--tx-log <path> --rx-log <path>):
     Joins per-packet TX send records with RX event/burst/packet records by
     (session_id, seq), attributing every event into one of six deterministic
     classes matching `crates/sprinkler-core/src/correlate.rs`:
       - RxSocketDrop : receiver kernel UDP socket drop (SO_RXQ_OVFL > 0)
       - LateTx       : sender host pause/slip (send_late_us > tx_late_threshold_us)
       - VmReadDelay  : receiver VM kernel->userspace stall (rx_queue_delay_us > vm_queue_threshold_us)
       - WireLossH4   : clean TX & VM, unrecovered missing seq preceding/at event
       - WireBurstH3  : clean TX & VM, 0% filler loss, anomalous RX hold / compressed burst
       - Clean        : all measurements within thresholds

  2. Legacy UTC correlation mode (--gap-log/--tx-gaps, --event-log/--rx-events, --stalls):
     Separates host TX pauses, path/RF drops, and zero-loss holds by UTC timestamp.

Zero external dependencies (Python 3.9+ stdlib only).
"""

from __future__ import annotations

import argparse
import csv
import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ATTRIBUTION_CLASSES = (
    "Clean",
    "LateTx",
    "VmReadDelay",
    "RxSocketDrop",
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
    rx_socket_drops: int,
    tx_late_threshold_us: int,
    rx_gap_threshold_us: int,
    vm_queue_threshold_us: int,
) -> str:
    if rx_socket_drops > 0:
        return "RxSocketDrop"
    if send_late_us > tx_late_threshold_us:
        return "LateTx"
    if rx_queue_delay_us > vm_queue_threshold_us:
        return "VmReadDelay"
    if missing_seq > 0:
        return "WireLossH4"
    if rx_delta_us > rx_gap_threshold_us:
        return "WireBurstH3"
    return "Clean"


# ---------------------------------------------------------------------------
# Sequence-matched TX/RX correlator (--tx-log + --rx-log)
# ---------------------------------------------------------------------------


def _extract_rx_queue_delay_us(rec: dict[str, Any]) -> int:
    if rec.get("rx_queue_delay_us") is not None:
        return max(0, int(round(float(rec["rx_queue_delay_us"]))))
    kernel_ns = (
        rec.get("kernel_rx_unix_ns")
        if rec.get("kernel_rx_unix_ns") is not None
        else rec.get("kernel_unix_ns")
        if rec.get("kernel_unix_ns") is not None
        else rec.get("so_timestamp_ns")
    )
    user_ns = rec.get("unix_ns")
    if kernel_ns is not None and user_ns is not None:
        return max(0, int(user_ns) - int(kernel_ns)) // 1_000
    return 0


def _extract_rx_socket_drops(rec: dict[str, Any]) -> int:
    for key in ("rx_socket_drops", "so_rxq_ovfl", "socket_drops"):
        val = rec.get(key)
        if val is not None:
            return max(0, int(val))
    return 0


def _tx_send_late_us(tx_rec: dict[str, Any]) -> int:
    if tx_rec.get("send_late_us") is not None:
        return max(0, int(round(float(tx_rec["send_late_us"]))))
    actual = tx_rec.get("actual_unix_ns")
    sched = tx_rec.get("scheduled_unix_ns")
    if actual is not None and sched is not None:
        return compute_send_late_us(int(actual), int(sched))
    return 0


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
    if interval_us is None and tx_summary is not None:
        interval_us = float(tx_summary.get("interval_us", 2500.0))
    if interval_us is None:
        interval_us = 2500.0

    expected_interval_us = int(round(interval_us))
    tx_late_th = int(round(tx_late_threshold_us if tx_late_threshold_us is not None else interval_us))
    rx_gap_th = int(round(rx_gap_threshold_us if rx_gap_threshold_us is not None else interval_us * 2.0))
    vm_queue_th = int(round(vm_queue_threshold_us if vm_queue_threshold_us is not None else interval_us))

    tx_by_session_seq: dict[tuple[int, int], dict[str, Any]] = {}
    tx_by_seq: dict[int, list[dict[str, Any]]] = {}
    sessions_seen: set[int] = set()

    for rec in tx_records:
        if "seq" not in rec:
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
        rx_unix = rx_rec.get("unix_ns")
        if rx_unix is not None:
            rx_unix_i = int(rx_unix)
            best = min(
                candidates,
                key=lambda c: abs(int(c.get("actual_unix_ns", 0)) - rx_unix_i),
            )
            return best, int(best.get("session_id", 0))
        first = candidates[0]
        return first, int(first.get("session_id", 0))

    # First pass: track recovered late arrivals and unrecovered missing sequences per session.
    recovered_by_session: dict[int | None, set[int]] = {}
    session_resets = 0
    stale_session_packets = 0
    late_recoveries = 0
    for rec in rx_records:
        ev = rec.get("event")
        if ev == "session_reset":
            session_resets += 1
        elif ev == "stale_session_packet":
            stale_session_packets += 1
            if rec.get("recovered_missing") and "seq" in rec:
                raw_sid = rec.get("wire_session_id")
                if raw_sid is None:
                    raw_sid = rec.get("session_id")
                sid = int(raw_sid) if raw_sid is not None else sole_session
                recovered_by_session.setdefault(sid, set()).add(int(rec["seq"]))
        elif ev == "late_recovery":
            late_recoveries += 1
            if rec.get("recovered_missing") and "seq" in rec:
                raw_sid = rec.get("wire_session_id")
                if raw_sid is None:
                    raw_sid = rec.get("session_id")
                sid = int(raw_sid) if raw_sid is not None else sole_session
                recovered_by_session.setdefault(sid, set()).add(int(rec["seq"]))

    unrecovered_missing_by_session: dict[int | None, set[int]] = {}
    for rec in rx_records:
        if rec.get("event") != "missing_seq":
            continue
        raw_sid = rec.get("wire_session_id")
        if raw_sid is None:
            raw_sid = rec.get("session_id")
        sid = int(raw_sid) if raw_sid is not None else sole_session
        lo = int(rec.get("from_seq", rec.get("seq", 0)))
        hi = int(rec.get("to_seq", lo))
        recov = recovered_by_session.get(sid, set())
        missing_set = unrecovered_missing_by_session.setdefault(sid, set())
        for s in range(lo, hi + 1):
            if s not in recov:
                missing_set.add(s)

    def preceding_missing_count(sid: int | None, seq: int, lookback: int = 16) -> int:
        mset = unrecovered_missing_by_session.get(sid)
        if not mset:
            return 0
        lo = max(0, seq - lookback)
        return sum(1 for s in range(lo, seq) if s in mset)

    counts = {cls: 0 for cls in ATTRIBUTION_CLASSES}
    events_out: list[dict[str, Any]] = []
    matched_by_seq = 0
    unmatched_rx = 0

    for rec in rx_records:
        ev = rec.get("event")
        if ev in ("session_reset", "stale_session_packet", "late_recovery"):
            continue

        rx_queue_delay_us = _extract_rx_queue_delay_us(rec)
        rx_socket_drops = _extract_rx_socket_drops(rec)
        burst_compression_us = 0
        compressed_burst = False

        if ev == "missing_seq":
            lo = int(rec.get("from_seq", rec.get("seq", 0)))
            hi = int(rec.get("to_seq", lo))
            seq = lo
            tx_rec, sid = match_tx(rec, lo)
            # Check if any TX record in [lo..=hi] had late TX send.
            send_late_us = _tx_send_late_us(tx_rec) if tx_rec is not None else 0
            if tx_rec is not None and hi > lo:
                for s in range(lo + 1, min(hi + 1, lo + 65)):
                    other = tx_by_session_seq.get((int(sid or 0), s))
                    if other is not None:
                        send_late_us = max(send_late_us, _tx_send_late_us(other))
            recov = recovered_by_session.get(sid, set())
            missing_seq = sum(1 for s in range(lo, hi + 1) if s not in recov)
            rx_delta_us = int(round(float(rec.get("rx_delta_us", rec.get("rx_gap_us", 0)) or 0)))
        elif ev == "rx_burst":
            if "seq" not in rec:
                continue
            seq = int(rec["seq"])
            tx_rec, sid = match_tx(rec, seq)
            send_late_us = _tx_send_late_us(tx_rec) if tx_rec is not None else 0
            tx_span_us = int(round(float(rec.get("tx_span_us", 0) or 0)))
            rx_span_us = int(round(float(rec.get("burst_span_us", rec.get("rx_span_us", 0)) or 0)))
            burst_count = int(rec.get("burst_count", 0) or 0)
            burst_compression_us = compute_burst_compression_us(tx_span_us, rx_span_us)
            compressed_burst = is_compressed_burst(tx_span_us, rx_span_us, burst_count)

            explicit_rx_delta = rec.get("rx_delta_us", rec.get("rx_gap_us"))
            if explicit_rx_delta is not None:
                rx_delta_us = int(round(float(explicit_rx_delta)))
            elif compressed_burst:
                rx_delta_us = max(tx_span_us, rx_gap_th + 1)
            else:
                rx_delta_us = tx_span_us

            if rec.get("missing_seq") is not None:
                missing_seq = max(0, int(rec["missing_seq"]))
            else:
                missing_seq = preceding_missing_count(sid, seq, lookback=max(burst_count, 16))
        else:
            # rx_long_gap or per-packet RX record
            if "seq" not in rec:
                continue
            seq = int(rec["seq"])
            tx_rec, sid = match_tx(rec, seq)
            send_late_us = _tx_send_late_us(tx_rec) if tx_rec is not None else 0
            rx_delta_us = int(round(float(rec.get("rx_delta_us", rec.get("rx_gap_us", 0)) or 0)))
            if rec.get("missing_seq") is not None:
                missing_seq = max(0, int(rec["missing_seq"]))
            else:
                missing_seq = preceding_missing_count(sid, seq)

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
            rx_socket_drops=rx_socket_drops,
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
                "rx_socket_drops": rx_socket_drops,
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
        "session_resets": session_resets,
        "stale_session_packets": stale_session_packets,
        "late_recoveries": late_recoveries,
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
        f"- **Thresholds (us):** interval={th['expected_interval_us']}, "
        f"tx_late>{th['tx_late_threshold_us']}, rx_gap>{th['rx_gap_threshold_us']}, "
        f"vm_queue>{th['vm_queue_threshold_us']}",
        "",
        "| Attribution Class | Count | Category |",
        "| --- | ---: | --- |",
        f"| `RxSocketDrop` | {c['RxSocketDrop']} | Host (RX socket drop) |",
        f"| `LateTx` | {c['LateTx']} | Host (TX pause/slip) |",
        f"| `VmReadDelay` | {c['VmReadDelay']} | Host (VM read delay) |",
        f"| `WireLossH4` | {c['WireLossH4']} | Wire (H4: missing seq / loss) |",
        f"| `WireBurstH3` | {c['WireBurstH3']} | Wire (H3: zero-loss hold / burst) |",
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
        f"attribution_counts:       "
        f"WireBurstH3={c['WireBurstH3']}, WireLossH4={c['WireLossH4']}, "
        f"LateTx={c['LateTx']}, VmReadDelay={c['VmReadDelay']}, "
        f"RxSocketDrop={c['RxSocketDrop']}, Clean={c['Clean']}",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Legacy UTC correlator (--gap-log / --event-log / --stalls)
# ---------------------------------------------------------------------------


def analyze(
    tx_gaps: list[dict[str, Any]],
    tx_summary: dict[str, Any] | None,
    rx_events: list[dict[str, Any]],
    rx_summary: dict[str, Any] | None,
    stalls: list[dict[str, Any]],
    interval_us: float | None,
    pad_ms: float,
) -> dict[str, Any]:
    if interval_us is None and tx_summary is not None:
        interval_us = float(tx_summary.get("interval_us", 2500.0))
    if interval_us is None:
        interval_us = 2500.0
    tx_clean_ceiling_us = interval_us * 2.0

    missing_events = [e for e in rx_events if e.get("event") == "missing_seq"]
    late_events = [e for e in rx_events if e.get("event") == "late_recovery"]
    rx_gaps = [e for e in rx_events if e.get("event") == "rx_long_gap"]
    rx_bursts = [e for e in rx_events if e.get("event") == "rx_burst"]

    recovered_keys: set[tuple[int | None, int]] = set()
    for e in rx_events:
        if (
            e.get("event") in ("late_recovery", "stale_session_packet")
            and e.get("recovered_missing")
            and "seq" in e
        ):
            raw_sid = e.get("wire_session_id")
            if raw_sid is None:
                raw_sid = e.get("session_id")
            sid = int(raw_sid) if raw_sid is not None else None
            recovered_keys.add((sid, int(e["seq"])))
    unrecovered_missing_pkts = 0
    for e in missing_events:
        raw_sid = e.get("wire_session_id")
        if raw_sid is None:
            raw_sid = e.get("session_id")
        sid = int(raw_sid) if raw_sid is not None else None
        lo, hi = int(e["from_seq"]), int(e["to_seq"])
        unrecovered_missing_pkts += sum(
            1 for s in range(lo, hi + 1) if (sid, s) not in recovered_keys
        )

    # Classify every rx_long_gap using its own stamped tx_gap_us + nearby bursts/loss.
    host_attributed_rx_gaps = 0
    zero_loss_network_holds = 0
    loss_associated_rx_gaps = 0
    pad_ns = int(pad_ms * 1_000_000)

    for g in rx_gaps:
        g_ns = int(g["unix_ns"])
        tx_g = g.get("tx_gap_us")
        nearby_loss = any(abs(int(m["unix_ns"]) - g_ns) <= pad_ns for m in missing_events)
        if tx_g is not None and float(tx_g) > tx_clean_ceiling_us and not nearby_loss:
            host_attributed_rx_gaps += 1
        elif nearby_loss:
            loss_associated_rx_gaps += 1
        else:
            zero_loss_network_holds += 1

    stall_report = []
    counts = {
        "host_tx_gap": 0,
        "path_drop_with_loss": 0,
        "zero_loss_hold_or_burst": 0,
        "unexplained_clean": 0,
    }
    for st in stalls:
        lo = st["start_ns"] - pad_ns
        hi = st["end_ns"] + pad_ns
        hit_tx = [g for g in tx_gaps if lo <= int(g["unix_ns"]) <= hi]
        hit_miss = [m for m in missing_events if lo <= int(m["unix_ns"]) <= hi]
        hit_rx_gap = [r for r in rx_gaps if lo <= int(r["unix_ns"]) <= hi]
        hit_burst = [b for b in rx_bursts if lo <= int(b["unix_ns"]) <= hi]

        if hit_tx:
            label = "host_tx_gap"
        elif hit_miss:
            label = "path_drop_with_loss"
        elif hit_rx_gap or hit_burst:
            label = "zero_loss_hold_or_burst"
        else:
            label = "unexplained_clean"
        counts[label] += 1
        stall_report.append(
            {
                "start_ns": st["start_ns"],
                "peak_ms": st["peak_ms"],
                "classification": label,
                "tx_gaps": len(hit_tx),
                "missing_events": len(hit_miss),
                "rx_long_gaps": len(hit_rx_gap),
                "rx_bursts": len(hit_burst),
            }
        )

    return {
        "interval_us": interval_us,
        "pad_ms": pad_ms,
        "tx_gap_count": len(tx_gaps),
        "rx_missing_events": len(missing_events),
        "rx_unrecovered_missing_pkts": unrecovered_missing_pkts,
        "rx_late_recoveries": len(late_events),
        "rx_long_gap_count": len(rx_gaps),
        "rx_long_gap_breakdown": {
            "host_attributed": host_attributed_rx_gaps,
            "loss_associated": loss_associated_rx_gaps,
            "zero_loss_network_hold": zero_loss_network_holds,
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
        help="RX delta threshold for WireBurstH3 attribution (default: 2 * interval_us)",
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
            f"(unrecovered pkts={res['rx_unrecovered_missing_pkts']}, late_recoveries={res['rx_late_recoveries']})"
        )
        print(
            f"rx_long_gaps:             {res['rx_long_gap_count']} "
            f"(zero_loss_hold={bd['zero_loss_network_hold']}, loss_assoc={bd['loss_associated']}, host_tx={bd['host_attributed']})"
        )
        print(f"rx_bursts:                {res['rx_burst_count']} (max_burst_pkts={res['max_burst_packets']})")
        if res["stalls_analyzed"]:
            c = res["stall_classifications"]
            print(
                f"stalls ({res['stalls_analyzed']}):            "
                f"zero_loss_hold={c['zero_loss_hold_or_burst']}, "
                f"path_drop={c['path_drop_with_loss']}, "
                f"host_tx_gap={c['host_tx_gap']}, "
                f"clean={c['unexplained_clean']}"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
