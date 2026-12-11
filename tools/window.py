"""Read-only Sprinkler benchmark witness. Emit one versioned JSON document."""
import argparse
import concurrent.futures
import json
import math
import subprocess
import time


def status(target):
    if target.startswith("local:"):
        cmd = ["sprinkler", "ctl", "--state", target[6:], "status"]
    else:
        cmd = ["ssh", "-T", "-oBatchMode=yes", "-oStrictHostKeyChecking=yes",
               "-oConnectTimeout=3", "--", target, "status"]
    try:
        data = json.loads(subprocess.check_output(cmd, timeout=4, stderr=subprocess.DEVNULL))
        if isinstance(data, dict) and data.get("version") == 1:
            return data
    except (OSError, ValueError, subprocess.SubprocessError):
        pass
    return None


def number(v, key, default):
    value = v.get(key)
    if type(value) in (int, float) and math.isfinite(value) and value >= 0:
        return value
    return default


def check(hosts, sender, profile, duration, period, read=status):
    history, errors, baseline = [], set(), {}
    started_ns = time.time_ns()
    start = time.monotonic()
    last_sent, last_progress = None, 0
    previous = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(hosts)) as pool:
        while True:
            begin = time.monotonic() - start
            snapshots = dict(zip(hosts, pool.map(read, hosts.values())))
            end = time.monotonic() - start
            history.append(dict(start_s=begin, end_s=end, hosts=snapshots))
            if end - previous > 2 * period:
                errors.add("missing coverage")
            previous = begin
            active = 0
            for name, v in snapshots.items():
                def fail(reason):
                    errors.add(f"{name}: {reason}")

                if not v or not v.get("revision"):
                    fail("missing status")
                    continue
                if not hosts[name].startswith("local:") and v.get("access") != "monitor":
                    fail("requires monitor key")
                key = v["revision"], v.get("session")
                if baseline.setdefault(name, key) != key:
                    fail("transition or changed session")
                if number(v, "sample_age_ms", math.inf) > 1000:
                    fail("stale sample")
                if v.get("session") or v.get("requested") == "running":
                    active += 1
                if name == sender:
                    if (v.get("observed") != "running" or v.get("requested") != "running"
                            or not v.get("session") or number(v, "pps", 0) <= 0
                            or number(v, "progress_age_ms", math.inf) > 2000):
                        fail("unhealthy sender")
                    sent = number(v, "packets_sent", -1)
                    if sent <= 0 or (last_sent is not None and sent < last_sent):
                        fail("invalid send counter")
                    if sent == last_sent and end - last_progress > 2:
                        fail("no send progress")
                    if sent != last_sent:
                        last_sent, last_progress = sent, end
                    if v.get("profile") != profile:
                        fail("wrong profile")
                elif (v.get("observed") not in ("paused", "stopped")
                      or v.get("observed") != v.get("requested") or v.get("session")):
                    fail("expected idle")
            if active > 1:
                errors.add("duplicate senders")
            if begin >= duration:
                break
            time.sleep(max(0, min(begin + period, duration) - end))
    if abs((time.time_ns()-started_ns)/1e9 - history[-1]["end_s"]) > period:
        errors.add("clock discontinuity or sleep")
    return dict(version=1, started_unix_ns=started_ns, valid=not errors, reasons=sorted(errors), sender=sender,
                profile=profile, duration_s=duration, history=history)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--host", action="append", required=True, metavar="NAME=SSH_ALIAS|local:DIR")
    p.add_argument("--sender", required=True, help="host name or idle")
    p.add_argument("--profile")
    p.add_argument("--duration", type=float, required=True)
    p.add_argument("--period", type=float, default=1)
    a = p.parse_args()
    hosts = dict(h.split("=", 1) for h in a.host)
    if (len(hosts) != len(a.host) or "idle" in hosts or not all(hosts.values())
            or not all(math.isfinite(t) and t > 0 for t in (a.duration, a.period))
            or (a.sender != "idle" and (a.sender not in hosts or not a.profile))
            or (a.sender == "idle" and a.profile)):
        p.error("check hosts, duration and sender/profile")
    result = check(hosts, a.sender, a.profile, a.duration, a.period)
    print(json.dumps(result))
    raise SystemExit(int(not result["valid"]))
