"""Build with cargo build before running these loopback integration tests."""
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import tempfile
import time
import unittest
import sys

BIN = str(Path(__file__).resolve().parents[1] / "target/debug/sprinkler")


class Service(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.sink = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(self.sink.close)
        self.sink.bind(("127.0.0.1", 0))
        self.sink.settimeout(2)
        self.args = [BIN, "serve", "--state", tmp.name]
        for name, duration in [("gaming", "none"), ("short", "500ms")]:
            path = self.root / (name + ".toml")
            path.write_text(f'''[target]
address="127.0.0.1:{self.sink.getsockname()[1]}"
[pacing]
interval="5ms"
duration="{duration}"
allow_infinite=true
''')
            self.args.append(str(path))
        self.launch()

    def launch(self):
        self.proc = subprocess.Popen(self.args)
        self.addCleanup(self.proc.wait, 3)
        self.addCleanup(self.proc.kill)
        for _ in range(50):
            if self.run_ctl("status").returncode == 0:
                return
            time.sleep(.05)
        self.fail("service never ready")

    def run_ctl(self, *words, role=None):
        args = [BIN, "gateway" if role else "ctl", "--state", str(self.root)]
        if not role:
            args.extend(words)
        if role == "control":
            args.append("--control")
        return subprocess.run(args, env=dict(os.environ, SSH_ORIGINAL_COMMAND=" ".join(words)),
                              capture_output=True, timeout=6)

    def ctl(self, *words, **kw):
        result = self.run_ctl(*words, **kw)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn(b"127.0.0.1", result.stdout)
        return json.loads(result.stdout)

    def test_lifetime(self):
        self.assertNotEqual(subprocess.run(self.args, capture_output=True, timeout=2).returncode, 0)
        started = self.ctl("start")
        self.assertEqual(self.ctl("start")["session"], started["session"])
        self.sink.recv(2048)
        self.proc.send_signal(signal.SIGSTOP)
        try:
            time.sleep(.4)
        finally:
            self.proc.send_signal(signal.SIGCONT)
        time.sleep(.4)
        self.assertGreater(self.ctl("status")["slipped_slots"], 0)
        self.sink.close()  # UDP success is not evidence of delivery.
        self.ctl("pause")
        self.ctl("pause")
        self.proc.kill()
        self.proc.wait()
        self.assertNotEqual(self.run_ctl("status", role="monitor").returncode, 0)
        self.launch()
        self.assertEqual(self.ctl("status", role="monitor")["observed"], "paused")
        self.ctl("profile", "short")
        self.assertEqual(self.ctl("resume")["session"], self.ctl("resume")["session"])
        time.sleep(.9)
        self.assertEqual(self.ctl("status")["observed"], "stopped")
        self.assertEqual(self.ctl("stop"), self.ctl("stop"))

    def test_window(self):
        script = Path(__file__).with_name("window.py")
        cmd = [sys.executable, str(script), "--host", f"box=local:{self.root}",
               "--duration", ".2", "--period", ".2", "--sender", "box", "--profile", "gaming"]
        env = dict(os.environ, PATH=str(Path(BIN).parent)+os.pathsep+os.environ["PATH"])
        idle = subprocess.run(cmd, capture_output=True, env=env, timeout=5)
        self.assertNotEqual(idle.returncode, 0)
        self.assertFalse(json.loads(idle.stdout)["valid"])
        self.assertEqual(self.ctl("status")["observed"], "stopped")
        session = self.ctl("start")["session"]
        time.sleep(.6)
        live = subprocess.run(cmd, capture_output=True, env=env, timeout=5)
        self.assertEqual(live.returncode, 0, live.stdout)
        self.assertEqual(self.ctl("status")["session"], session)

    def test_finite_restart(self):
        self.ctl("profile", "short")
        self.ctl("start")
        time.sleep(.1)
        pause = self.ctl("pause")
        self.assertLess(pause["effective"]["duration_secs"], .5)
        self.ctl("resume")
        self.proc.kill()
        self.proc.wait()
        self.launch()
        self.assertEqual(self.ctl("status")["observed"], "stopped")

    def test_gateway(self):
        rev = self.ctl("start")["revision"]
        for role, cmd in [("monitor", "pause " + rev), ("control", "stop"),
                          ("control", "resume"), ("control", "profile ../other " + rev),
                          ("control", "status ; true")]:
            self.assertNotEqual(self.run_ctl(cmd, role=role).returncode, 0)
        paused = self.ctl("pause", rev, role="control")
        self.assertEqual(paused["observed"], "paused")
        self.assertEqual(json.loads(self.run_ctl("resume", rev, role="control").stdout)["error"], "conflict")
        self.assertEqual(self.ctl("pause", paused["revision"], role="control")["revision"], paused["revision"])
        self.assertEqual(self.ctl("profile", "short", paused["revision"], role="control")["observed"], "paused")


if __name__ == "__main__":
    unittest.main()
