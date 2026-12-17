"""One supervised session. No recurring timers. Default is read-only preflight."""
import argparse
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import time


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--binary', type=Path, required=True)
    p.add_argument('--controller', type=Path, default=Path.home()/'.local/bin/sprinkler')
    p.add_argument('--state', type=Path, default=Path.home()/'.local/state/sprinkler')
    p.add_argument('--target', required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--night', type=int, required=True)
    p.add_argument('--mode', choices=['check','pilot','night'], default='check')
    p.add_argument('--start-unix', type=int)
    args = p.parse_args()
    os.umask(0o077)
    base = [args.binary.resolve(), 'spacing', '--night', str(args.night), '--target', args.target]
    subprocess.run(base, check=True, timeout=10)
    require(not args.output.exists() and shutil.disk_usage(args.output.parent).free > 2*1024**3,
            'need a new filename and 2 GiB free')

    def ctl(*words):
        cmd = [args.controller, 'ctl', '--state', args.state, *words]
        return json.loads(subprocess.check_output(cmd,timeout=6))

    original = ctl('status')
    require(original['observed']=='running' and original['requested']=='running'
            and original['profile']=='gaming' and original['effective']['duration_secs'] is None,
            'expected healthy continuous gaming sender')
    if args.mode=='check':
        print('Service running. No change requested.')
        return

    require(args.start_unix and 12 <= args.start_unix-time.time() <= 240,
            'require a start 12 to 240 seconds ahead')
    require(args.start_unix % 600 == 0, 'require ten-minute boundary')
    if args.mode=='night':
        require(args.start_unix % 86400 == 0, 'December night must start 00:00 UTC')
    stopped = False

    def cancel(*_):
        nonlocal stopped
        stopped = True

    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig,cancel)
    while time.time() < args.start_unix - 12:
        if stopped:
            raise RuntimeError('cancelled before pause')
        time.sleep(.2)
    require(not stopped, 'cancelled')
    paused = ctl('pause', original['revision'])
    child = None
    try:
        require(paused['observed']=='paused' and paused['session'] is None, 'pause incomplete')
        require(not stopped, 'cancelled')
        child = subprocess.Popen(base + ['--mode',args.mode,'--output',args.output,
                                          '--start-unix',str(args.start_unix)])
        print('spacing child',child.pid,flush=True)
        deadline = time.monotonic() + (args.start_unix-time.time()) + (600 if args.mode=='pilot' else 7200) + 10
        while child.poll() is None:
            require(not stopped and time.monotonic()<deadline, 'cancelled or timed out')
            current = ctl('status')
            require(current['revision']==paused['revision'] and current['observed']=='paused',
                    'service changed during experiment')
            time.sleep(2)
        require(child.returncode==0, 'experimental sender failed')
    finally:
        if child is not None and child.poll() is None:
            child.terminate()
            try:
                child.wait(timeout=3)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait()
        # Never resume over a newer operator decision.
        current = ctl('status')
        require(current['revision']==paused['revision'] and current['observed']=='paused',
                'service changed, inspect manually')
        restored = ctl('resume', paused['revision'])
        for _ in range(20):
            time.sleep(.5)
            status = ctl('status')
            require(status['revision']==restored['revision'], 'service changed during recovery')
            if status['observed']=='running' and status['packets_sent']>0 and status['pps']>0:
                print('Gaming sender restored and advancing.',flush=True)
                break
        else:
            raise RuntimeError('verify service recovery manually')


if __name__ == '__main__':
    main()
