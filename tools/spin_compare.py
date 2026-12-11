"""Loopback-only smoke comparison. Run after cargo build --release."""
import json
import subprocess
import sys


def run(policy, loaded):
    proc = subprocess.run(["target/release/sprinkler", "selftest", "--duration", "3s",
                           "--interval", "1667us", "--payload-bytes", "41", "--dscp", "cs1",
                           "--spin-lead", policy, "--json"], capture_output=True, timeout=10)
    result = json.loads(proc.stdout)
    s, r = result["sender"], result["receiver"]
    print(json.dumps(dict(loaded=loaded, policy=policy, passed=result["passed"],
                          cpu_pct=s["tx_cpu_pct"], spin_us=s["spin_lead_us"],
                          fallback=s["adaptive_fallback"], slips=s["slipped_slots"],
                          tx_p999=s["tx_gap_p999_us"], tx_max=s["max_gap_us"],
                          rx_p999=r["rx_gap_p999_us"], rx_max=r["rx_gap_max_us"],
                          missing=r["missing"], loss=s["packets_sent"]-r["received"],
                          sleep_late=s["max_sleep_late_us"], send=s["max_send_us"])), flush=True)


if __name__ == "__main__":
    policies = ["500us", "auto", "adaptive"]
    for policy in policies:
        run(policy, False)
    load = subprocess.Popen([sys.executable, "-c", "while True: pass"])
    try:
        for policy in reversed(policies):
            run(policy, True)
    finally:
        load.terminate()
        load.wait()
