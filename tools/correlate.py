#!/usr/bin/env python3
"""Correlate sprinkler TX gap logs, sink event logs, and optional stall windows.

Separates three mechanisms by exact UTC timestamp:
  1. Host TX pauses       (tx_gap_log entries or rx_long_gap with elevated tx_gap_us)
  2. Path / RF drops      (missing_seq events not recovered by late_recovery)
  3. Zero-loss holds      (rx_long_gap with clean tx_gap_us + paired rx_burst release)

Zero external dependencies (Python 3.9+ stdlib only).
"""

from __future__ import annotations

import argparse
import csv
import json
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any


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

    recovered_seqs = {
        int(e["seq"]) for e in late_events if e.get("recovered_missing") and "seq" in e
    }
    unrecovered_missing_pkts = 0
    for e in missing_events:
        lo, hi = int(e["from_seq"]), int(e["to_seq"])
        unrecovered_missing_pkts += sum(1 for s in range(lo, hi + 1) if s not in recovered_seqs)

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
    counts = {"host_tx_gap": 0, "path_drop_with_loss": 0, "zero_loss_hold_or_burst": 0, "unexplained_clean": 0}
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
    ap = argparse.ArgumentParser(description="Correlate sprinkler TX gap log, sink event log, and stall windows.")
    ap.add_argument("--gap-log", type=Path, help="Path to sprinkler run --gap-log JSONL")
    ap.add_argument("--event-log", type=Path, help="Path to sprinkler sink --event-log JSONL")
    ap.add_argument("--stalls", type=Path, help="Optional stall CSV/JSONL with start_utc and peak_ms/duration_ms")
    ap.add_argument("--interval-us", type=float, default=None, help="Expected TX interval in us (auto from gap-log summary)")
    ap.add_argument("--pad-ms", type=float, default=250.0, help="UTC alignment window +/- pad in ms (default: 250)")
    ap.add_argument("--json", action="store_true", help="Emit JSON output")
    args = ap.parse_args(argv)

    if not args.gap_log and not args.event_log:
        ap.error("provide at least one of --gap-log or --event-log")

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
