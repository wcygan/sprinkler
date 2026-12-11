"""Counterbalanced spacing experiment with an independent UTC latency trace."""
import argparse
import hashlib
import ipaddress
import json
import math
from pathlib import Path
import random
import socket
import statistics
import subprocess
import time

from correlate import analyze, load_jsonl

# Fixed before collection. Rates are nominal pps, intervals rounded to microseconds.
ARMS = [0, 200, 400, 600]
REFERENCE = 600
MIN_WINDOWS = 4
MARGINS = {"p99_ms": 2, "severe_per_min": .5}
SEVERE_MS = 50
SECOND = 10**9


def order(index):
    # Williams square. Each rate occupies each slot and precedes each peer once.
    return [ARMS[(i + index) % 4] for i in (0, 1, 3, 2)]


def collect(args):
    host, port = args.owned_target.rsplit(":", 1)
    ipaddress.ip_address(host.strip("[]"))
    if args.seconds < 1 or args.index < 0:
        raise ValueError("invalid block length or index")
    root = args.directory
    root.mkdir(parents=True)
    config = root / "profile.toml"
    config.write_bytes(args.config.read_bytes())
    common = ["--config", str(config), "--target", args.owned_target, "--json",
              "--duration", f"{args.seconds}s", "--spin-lead", "500us",
              "--payload-bytes", "41", "--payload-mode", "stamped", "--dscp", "cs1"]
    options = {}
    for rate in ARMS[1:]:
        opts = common + ["--interval", f"{round(1e6/rate)}us",
                         "--gap-log", str(root / f"{rate}.jsonl")]
        cfg = json.loads(subprocess.check_output([args.bin, "check", *opts]))
        if cfg["tx_log_path"]:
            raise ValueError("use a study config without a shared TX log")
        options[rate] = opts
    meta = dict(index=args.index, seconds=args.seconds, sender=socket.gethostname(),
                target=args.owned_target, config=hashlib.sha256(config.read_bytes()).hexdigest())
    with (root / "blocks.jsonl").open("x") as out:
        for rate in order(args.index):
            start = time.time_ns()
            if rate:
                report = json.loads(subprocess.check_output([args.bin, "run", *options[rate]]))
                start, end = report["started_at_unix_ns"], report["ended_at_unix_ns"]
            else:
                time.sleep(args.seconds)
                end = time.time_ns()
            print(json.dumps(dict(meta, rate=rate, start=start, end=end)), file=out, flush=True)
            time.sleep(2)


def block(root, b, samples, events):
    rate, start, end = b["rate"], b["start"], b["end"]
    seconds = (end-start) / SECOND
    if seconds < 60 or abs(seconds-b["seconds"]) > .2:
        raise ValueError("short or interrupted block")
    trace = [(r["unix_ns"], r["latency_ms"]) for r in samples if start <= r["unix_ns"] < end]
    stamps = [start, *(t for t, _ in trace), end]
    if (len(trace) < 9 * seconds or any(not 0 < y-x <= SECOND/2 for x, y in zip(stamps, stamps[1:]))
            or any(not math.isfinite(v) or v < 0 for _, v in trace)):
        raise ValueError("incomplete latency coverage")
    gaps, cost, rx_gaps = 0, 0, 0
    if rate:
        records, tx = load_jsonl(root / f"{rate}.jsonl")
        if (not tx or not tx["strict_passed"] or tx["write_errors"] or tx["long_gap_pct"] > 1
                or tx["started_at_unix_ns"] != start or tx["ended_at_unix_ns"] != end
                or tx["interval_us"] != round(1e6/rate) or abs(tx["actual_pps"]/rate-1) > .01
                or tx["target"] != b["target"] or tx["payload_bytes"] != 41
                or tx["spin_lead_us"] != 500 or tx["dscp_hex"] != "0x20"
                or len(records) != tx["long_gaps"]):
            raise ValueError("invalid pacing or incomplete gap log")
        rx = [r for r in events if start <= r.get("unix_ns", 0) < end]
        joined = analyze(records, tx, rx, None, [], tx["interval_us"], 5)
        gaps, cost = joined["tx_gap_count"], tx["actual_wire_kbps"]
        rx_gaps = joined["rx_long_gap_count"]
    values = [v for _, v in trace]
    severe = sum(v >= SEVERE_MS and (i == 0 or values[i-1] < SEVERE_MS)
                 for i, v in enumerate(values))
    return dict(p99_ms=sorted(values)[math.ceil(.99*len(values))-1],
                severe_per_min=severe*60/seconds, long_gaps=gaps, wire_kbps=cost,
                rx_gaps=rx_gaps if events else None)


def paired(diffs):
    rng = random.Random(42)
    boots = sorted(statistics.mean(rng.choices(diffs, k=len(diffs))) for _ in range(2000))
    total = sum(map(abs, diffs))
    return dict(mean=statistics.mean(diffs), ci95=[boots[49], boots[1949]],
                dominated=max(map(abs, diffs)) > total/2, differences=diffs)


def summarize(rows):
    if not rows:
        return dict(result="inconclusive", windows=0)
    arms = {}
    for rate in ARMS:
        metrics = {m: statistics.mean(r[rate][m] for r in rows)
                   for m in rows[0][rate] if all(r[rate][m] is not None for r in rows)}
        delta = {m: paired([r[rate][m]-r[REFERENCE][m] for r in rows]) for m in MARGINS}
        arms[rate] = dict(means=metrics, paired_vs_reference=delta)
    enough = len(rows) >= MIN_WINDOWS
    # Require a demonstrable reference benefit over idle without material harm.
    idle = arms[0]["paired_vs_reference"]
    benefit = (any(d["ci95"][0] > 0 for d in idle.values())
               and all(d["ci95"][0] >= -MARGINS[m] and not d["dominated"] for m, d in idle.items()))
    qualified = []
    for rate in ARMS[1:]:
        delta = arms[rate]["paired_vs_reference"]
        if enough and benefit and all(d["ci95"][1] <= MARGINS[m] and not d["dominated"]
                                      for m, d in delta.items()):
            qualified.append(rate)
    return dict(result="qualified" if qualified else "inconclusive",
                lowest_pps=min(qualified, default=None), windows=len(rows),
                reference_benefit=benefit, margins=MARGINS, arms=arms)


def score(dirs):
    exclusions, rows, ranges = {}, {}, []
    setup = None
    for root in dirs:
        try:
            blocks, _ = load_jsonl(root / "blocks.jsonl")
            samples, _ = load_jsonl(root / "latency.jsonl")
            events, _ = load_jsonl(root / "rx.jsonl") if (root / "rx.jsonl").exists() else ([], None)
            if not blocks:
                raise ValueError("empty window")
            index = blocks[0]["index"]
            if index in rows or [b["rate"] for b in blocks] != order(index):
                raise ValueError("duplicate or incomplete window")
            keys = ("config", "target", "sender", "seconds")
            identity = tuple(blocks[0][k] for k in keys)
            if (setup and identity != setup) or any(tuple(b[k] for k in keys) != identity
                                                     or b["index"] != index for b in blocks):
                raise ValueError("changed setup")
            start, end = blocks[0]["start"], blocks[-1]["end"]
            if (any(a["end"] > b["start"] for a, b in zip(blocks, blocks[1:]))
                    or any(start < hi and end > lo for lo, hi in ranges)):
                raise ValueError("overlapping observations")
            rows[index] = {b["rate"]: block(root, b, samples, events) for b in blocks}
            ranges.append((start, end))
            setup = identity
        except (ValueError, OSError, TypeError, KeyError) as err:
            exclusions[str(root)] = str(err)
    # Only complete sets of four rotations retain position balance.
    used = [i for i in sorted(rows) if all(j in rows for j in range(i//4*4, i//4*4+4))]
    for i in rows.keys()-set(used):
        exclusions[str(i)] = "incomplete rotation"
    return dict(summarize([rows[i] for i in used]), used=used, excluded=exclusions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    run = sub.add_parser("collect")
    run.add_argument("directory", type=Path)
    run.add_argument("--config", type=Path, required=True)
    run.add_argument("--owned-target", required=True, help="owned numeric IP:port")
    run.add_argument("--index", type=int, required=True)
    run.add_argument("--seconds", type=int, default=300)
    run.add_argument("--bin", default="target/release/sprinkler")
    sub.add_parser("score").add_argument("directories", nargs="+", type=Path)
    args = parser.parse_args()
    if args.mode == "collect":
        collect(args)
    else:
        print(json.dumps(score(args.directories), indent=2))
