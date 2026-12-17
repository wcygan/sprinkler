"""Isolated loopback tests. Requires cargo build --release."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

ROOT=Path(__file__).resolve().parents[1]
BIN=ROOT/'target/release/sprinkler'


class Spacing(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path=Path(tmp.name)
        self.target='127.0.0.1:54879'
        self.tx=self.path/'tx.csv'

    def test_guards(self):
        cfg=self.path/'safety.toml'
        cfg.write_text('[safety]\nmax_wire_kbps=500.0\n')
        cmd=[BIN,'spacing','--night','1','--output',self.tx]
        subprocess.run(cmd,check=True)
        for flags in [['--mode','night'],['--mode','pilot','--start-unix','1'],
                      ['--config',cfg],['--mode','rehearse','--target','192.0.2.1:54321']]:
            self.assertNotEqual(subprocess.run(cmd+flags,capture_output=True).returncode,0)
        self.assertFalse(self.tx.exists())
        self.tx.write_text('keep')
        self.assertNotEqual(subprocess.run(cmd+['--mode','rehearse'],capture_output=True).returncode,0)
        self.assertEqual(self.tx.read_text(),'keep')

    def test_service_restore_after_sender_failure(self):
        cfg=self.path/'gaming.toml'
        cfg.write_text(f'[target]\naddress="{self.target}"\n[pacing]\ninterval="2.5ms"\nduration="none"\nallow_infinite=true\n')
        proc=subprocess.Popen([BIN,'serve','--state',self.path,cfg])
        self.addCleanup(proc.wait,5)
        self.addCleanup(proc.terminate)
        def ctl(word):
            return json.loads(subprocess.check_output([BIN,'ctl','--state',self.path,word]))
        for _ in range(50):
            if (self.path/'endpoint').exists():
                break
            time.sleep(.05)
        initial=ctl('start')
        time.sleep(1)
        cmd=[sys.executable,ROOT/'tools/spacing_session.py','--controller',BIN,
             '--state',self.path,'--binary',BIN,'--target',self.target,'--output',self.tx,'--night','1']
        subprocess.run(cmd,check=True)
        self.assertEqual(ctl('status')['revision'],initial['revision'])
        # Inject the clock and a failed child without arming a real pilot.
        from unittest.mock import patch
        import spacing_session
        with patch.object(sys,'argv',[str(cmd[1]),*map(str,cmd[2:]),'--mode','pilot','--start-unix','600']), \
             patch.object(spacing_session.time,'time',return_value=588):
            with self.assertRaisesRegex(RuntimeError,'experimental sender failed'):
                spacing_session.main()
        final=ctl('status')
        self.assertEqual(final['observed'],'running')
        self.assertNotEqual(final['revision'],initial['revision'])
        self.assertFalse(self.tx.exists())


if __name__ == '__main__':
    unittest.main()
