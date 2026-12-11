"""Offline onboarding tests. Run with python3 -m unittest discover -s desktop."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import install


class Setup(unittest.TestCase):
    def test_lan_and_tailnet(self):
        for host in ("192.0.2.10", "sender.example.ts.net"):
            resolved = subprocess.CompletedProcess([], 0, f"user test\nport 22\nhostname {host}\n")
            with patch.object(install, "run", return_value=resolved):
                self.assertEqual(install.resolve("test@" + host)["hostname"], host)

    def test_reject_option_and_command(self):
        for target in ("-F", "operator@host run", "host\nHost *"):
            with self.assertRaises(ValueError):
                install.resolve(target)
        with self.assertRaises(ValueError):
            install.authorize("ssh-ed25519 bad'key sprinkler-controller", "control")

    @unittest.skipIf(os.name == "nt", "Sender script requires a POSIX shell")
    def test_authorize_is_restricted_and_repeatable(self):
        with tempfile.TemporaryDirectory() as directory:
            home = Path(directory)
            binary = home / ".local/bin/sprinkler"
            binary.parent.mkdir(parents=True)
            binary.write_text('#!/bin/sh\ntest "$1" = ctl && test "$4" = status\n')
            binary.chmod(0o700)
            for role in ("monitor", "control", "editor"):
                script = install.authorize(f"ssh-ed25519 ABC{role} sprinkler-controller", role)
                for _ in range(2):
                    subprocess.run(["sh", "-s"], input=script, text=True, check=True,
                                   env=dict(os.environ, HOME=directory))
            keys = (home / ".ssh/authorized_keys").read_text().strip().splitlines()
            keys = [k for k in keys if k]
            self.assertEqual(len(keys), 3)
            self.assertTrue(all(k.startswith('restrict,command="') for k in keys))
            self.assertNotIn("--control", keys[0])
            self.assertIn('--editor"', keys[2])
            self.assertIn('--control"', keys[1])

    def test_failed_verification_preserves_connection(self):
        with tempfile.TemporaryDirectory() as directory:
            ssh = Path(directory)
            config = ssh / "sprinkler-controller.conf"
            config.write_text("previous")
            def fake_run(*cmd, **kwargs):
                if cmd[0] == "ssh-keygen":
                    cmd[-1].with_suffix(".pub").write_text("ssh-ed25519 AAA sprinkler-controller")

            with patch.multiple(install, SSH=ssh, CONFIG=config, run=fake_run), \
                 patch.object(install, "resolve", return_value={"hostname": "new.example.invalid"}), \
                 patch.object(install, "check", side_effect=ValueError("wrong role")), \
                 patch("builtins.input", return_value="y"), self.assertRaisesRegex(ValueError, "wrong role"):
                install.pair("sender", "control")
            self.assertEqual(config.read_text(), "previous")
