import json
from pathlib import Path
import tempfile
import unittest

from rate_study import ARMS, SECOND, order, score, summarize, paired


class RateStudy(unittest.TestCase):
    def test_balance(self):
        rows = [order(i) for i in range(4)]
        for column in zip(*rows):
            self.assertEqual(sorted(column), ARMS)
        self.assertEqual(len({pair for row in rows for pair in zip(row, row[1:])}), 12)

    def test_evidence(self):
        row = {r: dict(p99_ms=10, severe_per_min=0) for r in ARMS}
        self.assertEqual(summarize([row]*4)["result"], "inconclusive")
        row[0]["p99_ms"] = 20
        self.assertEqual(summarize([row]*3)["result"], "inconclusive")
        self.assertEqual(summarize([row]*4)["lowest_pps"], 200)
        self.assertTrue(paired([0, 0, 0, 12])["dominated"])

    def test_complete_rotation(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        roots = []
        for i in range(4):
            root = Path(tmp.name) / str(i)
            roots.append(root)
            root.mkdir()
            with (root/"blocks.jsonl").open("w") as out, (root/"latency.jsonl").open("w") as trace:
                for j, rate in enumerate(order(i)):
                    start = (i*1000+j*62)*SECOND
                    end = start+60*SECOND
                    print(json.dumps(dict(index=i, sender="fixture", config="test", seconds=60,
                                          target="127.0.0.1:54321", rate=rate, start=start, end=end)), file=out)
                    for k in range(600):
                        print(json.dumps(dict(unix_ns=start+50_000_000+k*100_000_000,
                                              latency_ms={0:30, 200:20, 400:11, 600:10}[rate])), file=trace)
                    if rate:
                        tx = dict(started_at_unix_ns=start, ended_at_unix_ns=end, write_errors=0,
                                  long_gap_pct=0, long_gaps=0, interval_us=round(1e6/rate),
                                  actual_pps=rate, actual_wire_kbps=.552*rate, dscp_hex="0x20",
                                  strict_passed=True, target="127.0.0.1:54321", payload_bytes=41,
                                  spin_lead_us=500)
                        (root/f"{rate}.jsonl").write_text(json.dumps(dict(summary=tx)))
        result = score(roots)
        self.assertEqual(result.get("lowest_pps"), 400, result)
        (roots[0]/"latency.jsonl").write_text("")
        result = score(roots)
        self.assertEqual(result["result"], "inconclusive")
        self.assertIn("incomplete latency", str(result["excluded"]))
