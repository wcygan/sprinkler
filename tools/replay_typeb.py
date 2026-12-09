#!/usr/bin/env python3
"""Offline Type B capture replay & sawtooth waveform forensics.

Supports three input schemas (auto-detected):
  1. Localization waveform CSV (`reflector,sent_ns,ms_from_onset,excess_ms,rx_rel_ms`)
  2. Upload pause catalog CSV (`provider,slot,...,start_utc,peak_ms,duration_ms,...`)
  3. `sprinkler watch-ladder` JSONL bookmarks (`utc,unix_ns,hold_class,peak_ms,...`)

Computes per-event peak, held-probe count, linear slope (ms/ms via OLS), R^2,
drain-window width (ms), inferred packet loss count, and bimodal classification
(`TypeA` / `Void` / `TypeB`), outputting a clean JSON or Markdown summary report.

Zero external dependencies (Python 3.9+ stdlib only).
"""

from __future__ import annotations

import argparse
import csv
import json
import statistics
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

DEFAULT_HOLD_THRESHOLD_MS = 15.0
DEFAULT_VOID_LOW_MS = 250.0
DEFAULT_TYPE_B_MS = 800.0
DEFAULT_EPISODE_GAP_MS = 100.0


def classify_peak_ms(
    peak_ms: float,
    void_low_ms: float = DEFAULT_VOID_LOW_MS,
    type_b_ms: float = DEFAULT_TYPE_B_MS,
) -> str:
    """Bimodal hold classifier matching `sprinkler_core::bimodal::classify_hold_us`."""
    if peak_ms >= type_b_ms:
        return "TypeB"
    if peak_ms >= void_low_ms:
        return "Void"
    return "TypeA"


def format_utc_from_ns(unix_ns: int) -> str:
    sec, rem_ns = divmod(int(unix_ns), 1_000_000_000)
    dt = datetime.fromtimestamp(sec, tz=timezone.utc)
    return f"{dt.strftime('%Y-%m-%dT%H:%M:%S')}.{rem_ns:09d}Z"


def ols_regression(xs: list[float], ys: list[float]) -> tuple[float | None, float | None, float | None]:
    """Computes ordinary least squares (slope, intercept, r_squared) without numpy."""
    n = len(xs)
    if n < 2 or len(ys) != n:
        return None, None, None
    mean_x = sum(xs) / n
    mean_y = sum(ys) / n
    sxx = sum((x - mean_x) ** 2 for x in xs)
    if sxx <= 0.0:
        return None, mean_y, None
    sxy = sum((x - mean_x) * (y - mean_y) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = mean_y - slope * mean_x
    ss_tot = sum((y - mean_y) ** 2 for y in ys)
    ss_res = sum((y - (slope * x + intercept)) ** 2 for x, y in zip(xs, ys))
    if ss_tot <= 0.0:
        r2 = 1.0 if ss_res == 0.0 else 0.0
    else:
        r2 = max(0.0, min(1.0, 1.0 - (ss_res / ss_tot)))
    return slope, intercept, r2


def _estimate_cadence_ns(rows: list[dict[str, Any]]) -> dict[str, float]:
    by_refl: dict[str, list[int]] = {}
    for r in rows:
        by_refl.setdefault(r["reflector"], []).append(r["sent_ns"])
    cadences: dict[str, float] = {}
    for refl, ts in by_refl.items():
        ts_sorted = sorted(ts)
        deltas = [ts_sorted[i + 1] - ts_sorted[i] for i in range(len(ts_sorted) - 1)]
        pos = [d for d in deltas if d > 0]
        if pos:
            cadences[refl] = float(statistics.median(pos))
    return cadences


def _count_missing_probes(
    ep: list[dict[str, Any]],
    cadences_ns: dict[str, float],
) -> int:
    by_refl: dict[str, list[int]] = {}
    for r in ep:
        by_refl.setdefault(r["reflector"], []).append(r["sent_ns"])
    lost = 0
    for refl, ts in by_refl.items():
        cadence = cadences_ns.get(refl)
        if not cadence or cadence <= 0.0 or len(ts) < 2:
            continue
        ts_sorted = sorted(ts)
        for i in range(len(ts_sorted) - 1):
            gap = ts_sorted[i + 1] - ts_sorted[i]
            if gap > 1.5 * cadence:
                lost += max(0, int(round(gap / cadence)) - 1)
    return lost


def replay_waveform_csv(
    path: Path,
    hold_threshold_ms: float = DEFAULT_HOLD_THRESHOLD_MS,
    void_low_ms: float = DEFAULT_VOID_LOW_MS,
    type_b_ms: float = DEFAULT_TYPE_B_MS,
    episode_gap_ms: float = DEFAULT_EPISODE_GAP_MS,
) -> dict[str, Any]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8", newline="") as fh:
        reader = csv.DictReader(fh)
        for raw in reader:
            if not raw.get("sent_ns") or not raw.get("excess_ms"):
                continue
            rows.append(
                {
                    "reflector": (raw.get("reflector") or "default").strip(),
                    "sent_ns": int(raw["sent_ns"]),
                    "ms_from_onset": float(raw["ms_from_onset"]) if raw.get("ms_from_onset") else None,
                    "excess_ms": float(raw["excess_ms"]),
                    "rx_rel_ms": float(raw["rx_rel_ms"]) if raw.get("rx_rel_ms") else None,
                }
            )
    rows.sort(key=lambda r: r["sent_ns"])
    cadences_ns = _estimate_cadence_ns(rows)
    gap_limit_ns = int(episode_gap_ms * 1_000_000)

    episodes: list[list[dict[str, Any]]] = []
    current: list[dict[str, Any]] = []
    for r in rows:
        if r["excess_ms"] >= hold_threshold_ms:
            if current and (r["sent_ns"] - current[-1]["sent_ns"]) > gap_limit_ns:
                episodes.append(current)
                current = [r]
            else:
                current.append(r)
        else:
            if current:
                episodes.append(current)
                current = []
    if current:
        episodes.append(current)

    events: list[dict[str, Any]] = []
    counts = {"TypeA": 0, "Void": 0, "TypeB": 0}

    for idx, ep in enumerate(episodes, start=1):
        start_ns = ep[0]["sent_ns"]
        end_ns = ep[-1]["sent_ns"]
        xs = [(r["sent_ns"] - start_ns) / 1e6 for r in ep]
        ys = [r["excess_ms"] for r in ep]
        peak_ms = max(ys)
        duration_ms = (end_ns - start_ns) / 1e6
        slope, intercept, r2 = ols_regression(xs, ys)
        lost_count = _count_missing_probes(ep, cadences_ns)

        # Drain window width: per-reflector rx_rel_ms spread if available, else implied release spread.
        per_refl_drain: dict[str, float] = {}
        rx_vals = [r["rx_rel_ms"] for r in ep if r["rx_rel_ms"] is not None]
        if rx_vals:
            by_refl_rx: dict[str, list[float]] = {}
            for r in ep:
                if r["rx_rel_ms"] is not None:
                    by_refl_rx.setdefault(r["reflector"], []).append(r["rx_rel_ms"])
            for refl, vals in sorted(by_refl_rx.items()):
                per_refl_drain[refl] = round(max(vals) - min(vals), 4)
            drain_window_ms = max(per_refl_drain.values()) if per_refl_drain else 0.0
            overall_rx_span_ms = round(max(rx_vals) - min(rx_vals), 4)
        else:
            releases = [x + y for x, y in zip(xs, ys)]
            drain_window_ms = round(max(releases) - min(releases), 4) if releases else 0.0
            overall_rx_span_ms = drain_window_ms

        implied_releases = [x + y for x, y in zip(xs, ys)]
        implied_release_window_ms = (
            round(max(implied_releases) - min(implied_releases), 4) if implied_releases else 0.0
        )

        hold_class = classify_peak_ms(peak_ms, void_low_ms=void_low_ms, type_b_ms=type_b_ms)
        counts[hold_class] += 1

        is_sawtooth = (
            len(ep) >= 3
            and lost_count == 0
            and slope is not None
            and -1.05 <= slope <= -0.95
            and r2 is not None
            and r2 >= 0.99
            and drain_window_ms <= 25.0
        )

        events.append(
            {
                "event_index": idx,
                "start_utc": format_utc_from_ns(start_ns),
                "start_unix_ns": start_ns,
                "peak_ms": round(peak_ms, 3),
                "duration_ms": round(duration_ms, 3),
                "held_probe_count": len(ep),
                "slope_ms_per_ms": round(slope, 6) if slope is not None else None,
                "intercept_ms": round(intercept, 3) if intercept is not None else None,
                "r_squared": round(r2, 6) if r2 is not None else None,
                "drain_window_ms": round(drain_window_ms, 4),
                "overall_rx_span_ms": overall_rx_span_ms,
                "implied_release_window_ms": implied_release_window_ms,
                "per_reflector_drain_window_ms": per_refl_drain,
                "packet_loss_count": lost_count,
                "hold_class": hold_class,
                "is_zero_loss_sawtooth": is_sawtooth,
                "reflectors": sorted({r["reflector"] for r in ep}),
            }
        )

    return {
        "schema": "waveform_csv",
        "source": str(path),
        "total_probes": len(rows),
        "hold_threshold_ms": hold_threshold_ms,
        "void_low_ms": void_low_ms,
        "type_b_ms": type_b_ms,
        "event_count": len(events),
        "class_counts": counts,
        "events": events,
    }


def replay_pauses_catalog_csv(
    path: Path,
    void_low_ms: float = DEFAULT_VOID_LOW_MS,
    type_b_ms: float = DEFAULT_TYPE_B_MS,
) -> dict[str, Any]:
    events: list[dict[str, Any]] = []
    counts = {"TypeA": 0, "Void": 0, "TypeB": 0}
    with path.open("r", encoding="utf-8", newline="") as fh:
        for idx, row in enumerate(csv.DictReader(fh), start=1):
            if not row.get("peak_ms"):
                continue
            peak_ms = float(row["peak_ms"])
            duration_ms = float(row["duration_ms"]) if row.get("duration_ms") else None
            hold_class = classify_peak_ms(peak_ms, void_low_ms=void_low_ms, type_b_ms=type_b_ms)
            counts[hold_class] += 1
            events.append(
                {
                    "event_index": idx,
                    "provider": row.get("provider", ""),
                    "slot": row.get("slot", ""),
                    "cadence_ms": float(row["cadence_ms"]) if row.get("cadence_ms") else None,
                    "start_utc": row.get("start_utc", ""),
                    "start_cst": row.get("start_cst", ""),
                    "peak_ms": round(peak_ms, 3),
                    "duration_ms": round(duration_ms, 3) if duration_ms is not None else None,
                    "n_reflectors": int(row["n_reflectors"]) if row.get("n_reflectors") else None,
                    "gw_state": row.get("gw_state", ""),
                    "hop2_state": row.get("hop2_state", ""),
                    "gateway_max_ms": float(row["gateway_max_ms"]) if row.get("gateway_max_ms") else None,
                    "first_hop_max_ms": float(row["first_hop_max_ms"]) if row.get("first_hop_max_ms") else None,
                    "held_probe_count": None,
                    "slope_ms_per_ms": None,
                    "r_squared": None,
                    "drain_window_ms": None,
                    "packet_loss_count": None,
                    "hold_class": hold_class,
                }
            )

    return {
        "schema": "pauses_catalog_csv",
        "source": str(path),
        "void_low_ms": void_low_ms,
        "type_b_ms": type_b_ms,
        "event_count": len(events),
        "class_counts": counts,
        "events": events,
    }


def replay_bookmarks_jsonl(
    path: Path,
    void_low_ms: float = DEFAULT_VOID_LOW_MS,
    type_b_ms: float = DEFAULT_TYPE_B_MS,
) -> dict[str, Any]:
    events: list[dict[str, Any]] = []
    counts = {"TypeA": 0, "Void": 0, "TypeB": 0}
    settled_count = 0
    provisional_count = 0
    heartbeat_count = 0
    max_conn_gen = 0
    coverage_start_utc: str | None = None
    coverage_end_utc: str | None = None

    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            if obj.get("kind") == "heartbeat":
                heartbeat_count += 1
                obs_utc = obj.get("observed_utc")
                if isinstance(obs_utc, str) and obs_utc:
                    if coverage_start_utc is None:
                        coverage_start_utc = obs_utc
                    coverage_end_utc = obs_utc
                conn_gen = int(obj.get("conn_gen", 0) or 0)
                if conn_gen > max_conn_gen:
                    max_conn_gen = conn_gen
                continue
            peak_ms = float(obj["peak_ms"])
            duration_ms = float(obj.get("duration_ms", 0.0))
            settled = bool(obj.get("settled", False))
            if settled:
                settled_count += 1
            else:
                provisional_count += 1
            hold_class = classify_peak_ms(peak_ms, void_low_ms=void_low_ms, type_b_ms=type_b_ms)
            counts[hold_class] += 1
            conn_gen_val = obj.get("conn_gen")
            if isinstance(conn_gen_val, int) and conn_gen_val > max_conn_gen:
                max_conn_gen = conn_gen_val
            events.append(
                {
                    "event_index": len(events) + 1,
                    "start_utc": obj.get("utc", ""),
                    "unix_ns": obj.get("unix_ns"),
                    "observed_utc": obj.get("observed_utc"),
                    "observed_unix_ns": obj.get("observed_unix_ns"),
                    "observation_lag_ms": obj.get("observation_lag_ms"),
                    "conn_gen": conn_gen_val,
                    "peak_ms": round(peak_ms, 3),
                    "duration_ms": round(duration_ms, 3),
                    "settled": settled,
                    "direction": obj.get("direction", "u"),
                    "servers": obj.get("servers", ""),
                    "raw_line": obj.get("raw_line", ""),
                    "held_probe_count": None,
                    "slope_ms_per_ms": None,
                    "r_squared": None,
                    "drain_window_ms": None,
                    "packet_loss_count": None,
                    "hold_class": hold_class,
                }
            )

    return {
        "schema": "watch_ladder_jsonl",
        "source": str(path),
        "void_low_ms": void_low_ms,
        "type_b_ms": type_b_ms,
        "event_count": len(events),
        "settled_count": settled_count,
        "provisional_count": provisional_count,
        "heartbeat_count": heartbeat_count,
        "max_conn_gen": max_conn_gen,
        "coverage_start_utc": coverage_start_utc,
        "coverage_end_utc": coverage_end_utc,
        "class_counts": counts,
        "events": events,
    }


def detect_and_replay(
    path: Path,
    hold_threshold_ms: float = DEFAULT_HOLD_THRESHOLD_MS,
    void_low_ms: float = DEFAULT_VOID_LOW_MS,
    type_b_ms: float = DEFAULT_TYPE_B_MS,
    episode_gap_ms: float = DEFAULT_EPISODE_GAP_MS,
) -> dict[str, Any]:
    if path.suffix.lower() == ".jsonl":
        return replay_bookmarks_jsonl(path, void_low_ms=void_low_ms, type_b_ms=type_b_ms)

    with path.open("r", encoding="utf-8", newline="") as fh:
        first_line = fh.readline().strip()

    if first_line.startswith("{"):
        return replay_bookmarks_jsonl(path, void_low_ms=void_low_ms, type_b_ms=type_b_ms)

    headers = {h.strip().lower() for h in first_line.split(",")}
    if "excess_ms" in headers and "sent_ns" in headers:
        return replay_waveform_csv(
            path,
            hold_threshold_ms=hold_threshold_ms,
            void_low_ms=void_low_ms,
            type_b_ms=type_b_ms,
            episode_gap_ms=episode_gap_ms,
        )
    if "peak_ms" in headers:
        return replay_pauses_catalog_csv(path, void_low_ms=void_low_ms, type_b_ms=type_b_ms)
    raise ValueError(f"Unrecognized capture schema in {path}: header={first_line!r}")


def format_markdown(report: dict[str, Any]) -> str:
    schema = report["schema"]
    counts = report["class_counts"]
    lines = [
        f"# Type B Replay Forensics Report (`{schema}`)",
        "",
        f"- **Source:** `{report['source']}`",
        f"- **Events:** `{report['event_count']}` "
        f"(TypeA={counts['TypeA']}, Void={counts['Void']}, TypeB={counts['TypeB']})",
    ]
    if schema == "waveform_csv":
        lines.append(
            f"- **Probes analyzed:** `{report['total_probes']}` "
            f"(hold threshold `{report['hold_threshold_ms']:.1f} ms`)"
        )
        lines.append("")
        lines.append(
            "| # | Start UTC | Class | Peak (ms) | Held Probes | Slope (ms/ms) | R² | Drain Window (ms) | Loss | Sawtooth |"
        )
        lines.append("|---:|---|---|---:|---:|---:|---:|---:|---:|---|")
        for ev in report["events"]:
            slope_s = f"{ev['slope_ms_per_ms']:.4f}" if ev["slope_ms_per_ms"] is not None else "—"
            r2_s = f"{ev['r_squared']:.6f}" if ev["r_squared"] is not None else "—"
            saw_s = "yes" if ev["is_zero_loss_sawtooth"] else "no"
            lines.append(
                f"| {ev['event_index']} | `{ev['start_utc']}` | {ev['hold_class']} | "
                f"{ev['peak_ms']:.3f} | {ev['held_probe_count']} | {slope_s} | {r2_s} | "
                f"{ev['drain_window_ms']:.3f} | {ev['packet_loss_count']} | {saw_s} |"
            )
    elif schema == "pauses_catalog_csv":
        lines.append("")
        lines.append(
            "| # | Slot | Start UTC | Class | Peak (ms) | Duration (ms) | GW State | Hop2 State | GW Max (ms) | Hop2 Max (ms) |"
        )
        lines.append("|---:|---|---|---|---:|---:|---|---|---:|---:|")
        for ev in report["events"]:
            dur_s = f"{ev['duration_ms']:.1f}" if ev["duration_ms"] is not None else "—"
            gw_s = f"{ev['gateway_max_ms']:.2f}" if ev["gateway_max_ms"] is not None else "—"
            h2_s = f"{ev['first_hop_max_ms']:.1f}" if ev["first_hop_max_ms"] is not None else "—"
            lines.append(
                f"| {ev['event_index']} | `{ev['slot']}` | `{ev['start_utc']}` | "
                f"{ev['hold_class']} | {ev['peak_ms']:.1f} | {dur_s} | "
                f"{ev['gw_state']} | {ev['hop2_state']} | {gw_s} | {h2_s} |"
            )
    else:
        lines.append(
            f"- **Pass breakdown:** settled=`{report['settled_count']}`, "
            f"provisional=`{report['provisional_count']}`"
        )
        if report.get("heartbeat_count", 0) > 0:
            lines.append(
                f"- **Coverage heartbeats:** `{report['heartbeat_count']}` "
                f"(max `conn_gen={report['max_conn_gen']}`, "
                f"window `{report['coverage_start_utc']}` → `{report['coverage_end_utc']}`)"
            )
        lines.append("")
        lines.append("| # | UTC | Class | Peak (ms) | Duration (ms) | Settled | Servers |")
        lines.append("|---:|---|---|---:|---:|---|---|")
        for ev in report["events"]:
            lines.append(
                f"| {ev['event_index']} | `{ev['start_utc']}` | {ev['hold_class']} | "
                f"{ev['peak_ms']:.3f} | {ev['duration_ms']:.1f} | "
                f"{'yes' if ev['settled'] else 'no'} | `{ev['servers']}` |"
            )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Replay Ladder localization CSVs, pause catalogs, or watch-ladder JSONL bookmarks."
    )
    ap.add_argument("input", type=Path, help="Path to CSV or JSONL capture/bookmark file")
    ap.add_argument(
        "--format",
        choices=("markdown", "json"),
        default="markdown",
        help="Output format (default: markdown)",
    )
    ap.add_argument(
        "--json",
        action="store_true",
        help="Shorthand for --format json",
    )
    ap.add_argument(
        "--hold-threshold-ms",
        type=float,
        default=DEFAULT_HOLD_THRESHOLD_MS,
        help="Minimum excess_ms for held-probe segmentation in waveform CSVs (default: 15.0)",
    )
    ap.add_argument(
        "--void-low-ms",
        type=float,
        default=DEFAULT_VOID_LOW_MS,
        help="Lower boundary of bimodal void in ms (default: 250.0)",
    )
    ap.add_argument(
        "--type-b-ms",
        type=float,
        default=DEFAULT_TYPE_B_MS,
        help="Type B silent-freeze threshold in ms (default: 800.0)",
    )
    args = ap.parse_args(argv)

    report = detect_and_replay(
        args.input,
        hold_threshold_ms=args.hold_threshold_ms,
        void_low_ms=args.void_low_ms,
        type_b_ms=args.type_b_ms,
    )
    if args.json or args.format == "json":
        print(json.dumps(report, indent=2))
    else:
        print(format_markdown(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
