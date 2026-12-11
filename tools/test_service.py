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
        if role in ("control", "editor"):
            args.append("--" + role)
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

    def test_locked_standards(self):
        status = self.ctl("status", role="editor")
        self.assertEqual(status["profile"], "gaming")
        for name, interval in [
            ("standard-peak", 1667000),
            ("standard-balanced", 2500000),
            ("standard-light", 5000000),
        ]:
            v = self.ctl("profile", name, status["revision"], role="editor")
            self.assertEqual(v["observed"], "stopped")
            cfg = v["settings"][name]
            self.assertTrue(cfg["standard"])
            self.assertEqual(cfg["interval_ns"], interval)
            self.assertEqual(cfg["payload_mode"], "stamped")
            self.assertEqual((cfg["spin"], cfg["dscp"], cfg["payload_bytes"]), ("500000", 8, 41))
            for cmd in [
                ("save", name, "gaming", "4000000", "44", "zero", "1", "auto"),
                ("save", "copy", name, str(interval), "41", "stamped", "8", "500000"),
                ("save", "copy", "gaming", str(interval), "41", "stamped", "8", "500000"),
                ("save", "gaming", "gaming", str(interval), "41", "stamped", "8", "500000"),
                ("reset", name),
                ("remove", name),
            ]:
                for role in (None, "editor"):
                    result = self.run_ctl(*cmd, v["revision"], role=role)
                    self.assertNotEqual(result.returncode, 0, cmd)
            status = self.ctl("status")
            self.assertEqual(status["revision"], v["revision"])
            self.assertNotIn("copy", status["profiles"])
        self.proc.terminate()
        self.proc.wait()
        self.launch()
        self.assertEqual(self.ctl("status")["profile"], "standard-light")

    def test_locked_existing_and_safety_filtered(self):
        self.proc.terminate()
        self.proc.wait()
        config = self.root / "gaming.toml"
        # Match the light preset. The 400 and 600 pps presets exceed this cap.
        with config.open("a") as stream:
            stream.write('spin_lead="500us"\n[safety]\nmax_wire_kbps=120\n')
        self.launch()
        s = self.ctl("status")
        self.assertEqual(s["profiles"], ["gaming", "short"])
        self.assertEqual(s["settings"]["gaming"]["standard"], "Light")
        self.assertNotEqual(
            self.run_ctl(
                "save",
                "gaming",
                "gaming",
                "10000000",
                "41",
                "zero",
                "8",
                "auto",
                s["revision"],
                role="editor",
            ).returncode,
            0,
        )
        self.assertEqual(self.ctl("status")["revision"], s["revision"])

    def test_editor(self):
        live = self.ctl("start")
        rev = live["revision"]
        save = ["save", "custom", "gaming", "10000000", "54", "zero", "1", "adaptive", rev]
        for role in ("monitor", "control"):
            for cmd in (save, ["reset", "gaming", rev], ["remove", "custom", rev]):
                self.assertNotEqual(self.run_ctl(*cmd, role=role).returncode, 0)
        for idx, bad in [
            (1, "../bad"),
            (2, "elsewhere"),
            (3, "100000"),
            (3, "200000"),
            (4, "0"),
            (4, "1201"),
            (5, "other"),
            (6, "64"),
            (7, "10000001"),
            (7, "-1"),
            (8, "stale"),
        ]:
            cmd = save.copy()
            cmd[idx] = bad
            self.assertNotEqual(self.run_ctl(*cmd, role="editor").returncode, 0, cmd)
        self.assertNotEqual(self.run_ctl(*save[:-1], role="editor").returncode, 0)
        # Exceed the template wire cap and the stamped header minimum.
        for interval, size in [("500000", "1000"), ("10000000", "19")]:
            self.assertNotEqual(
                self.run_ctl(*save[:3], interval, size, "stamped", *save[6:], role="editor").returncode,
                0,
            )
        self.assertEqual(self.ctl("status")["revision"], rev)

        saved = self.ctl(*save, role="editor")
        self.assertEqual(saved["session"], live["session"])
        self.assertNotEqual(saved["revision"], rev)
        self.assertNotIn(str(self.root), json.dumps(saved))
        self.assertEqual(saved["settings"]["custom"]["base"], "gaming")
        switched = self.ctl("profile", "custom", saved["revision"], role="editor")
        self.assertEqual(switched["effective"]["pps"], 100)
        self.assertTrue(switched["effective"]["adaptive"])
        self.assertEqual(switched["effective"]["dscp_label"], "le")
        self.assertNotEqual(switched["session"], live["session"])
        self.assertNotEqual(
            self.run_ctl("remove", "custom", switched["revision"], role="editor").returncode, 0
        )
        self.assertNotEqual(
            self.run_ctl(
                "save", "custom", "short", *save[3:8], switched["revision"], role="editor"
            ).returncode,
            0,
        )
        changed = self.ctl(
            "save",
            "custom",
            "gaming",
            "4000000",
            "32",
            "stamped",
            "0",
            "500000",
            switched["revision"],
            role="editor",
        )
        self.assertNotEqual(changed["session"], switched["session"])
        self.assertEqual(changed["effective"]["pps"], 250)
        self.assertEqual(changed["effective"]["spin_lead_us"], 500)
        self.ctl("pause")
        self.proc.terminate()
        self.proc.wait()
        self.launch()
        restored = self.ctl("status")
        self.assertEqual(restored["observed"], "paused")
        self.assertEqual(restored["effective"]["pps"], 250)
        self.assertEqual(self.ctl("profile", "gaming")["observed"], "paused")
        rev = self.ctl("status")["revision"]
        removed = self.ctl("remove", "custom", rev, role="editor")
        self.assertNotIn("custom", removed["profiles"])
        changed = self.ctl("save", "gaming", *save[2:8], removed["revision"], role="editor")
        self.assertEqual(changed["effective"]["pps"], 100)
        self.assertEqual(changed["observed"], "paused")
        reset = self.ctl("reset", "gaming", changed["revision"], role="editor")
        self.assertEqual(reset["effective"]["pps"], 200)
        self.assertEqual(reset["observed"], "paused")
        self.assertFalse(reset["settings"]["gaming"]["edited"])

    def test_edits_keep_finite_budget(self):
        self.ctl("profile", "short")
        start = self.ctl("start")
        time.sleep(0.08)
        edit = self.ctl(
            "save",
            "short",
            "short",
            "4000000",
            "50",
            "stamped",
            "8",
            "auto",
            start["revision"],
            role="editor",
        )
        self.assertLess(edit["effective"]["duration_secs"], 0.5)
        self.ctl(
            "save",
            "extra",
            "gaming",
            "5000000",
            "50",
            "stamped",
            "8",
            "auto",
            edit["revision"],
            role="editor",
        )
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
