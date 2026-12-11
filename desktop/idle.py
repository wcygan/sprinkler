"""Measure the hidden macOS controller using Darwin rusage_info_v2."""
import ctypes as c
import subprocess
import time

lib = c.CDLL(None)
scale = (c.c_uint32 * 2)()
assert lib.mach_timebase_info(scale) == 0


def sample(pid):
    fields = (c.c_uint64 * 20)()
    assert lib.proc_pid_rusage(pid, 2, c.byref(fields)) == 0
    return fields[2:6]


with subprocess.Popen(["target/debug/sprinkler-desktop", "local:.", "--hidden"]) as proc:
    try:
        time.sleep(2)
        before = sample(proc.pid)
        start = time.monotonic()
        time.sleep(10)
        after = sample(proc.pid)
        elapsed = time.monotonic() - start
        user, system, idle, interrupts = [a-b for a, b in zip(after, before)]
        print(f"{elapsed:.2f}s CPU {(user+system)*scale[0]/scale[1]/1e7/elapsed:.4f}% "
              f"package idle wakeups {idle}, interrupt wakeups {interrupts}")
    finally:
        proc.terminate()
