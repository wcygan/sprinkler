import unittest
from window import check


class Window(unittest.TestCase):
    def test_windows(self):
        idle = dict(revision="1", session=None, observed="paused", requested="paused",
                    sample_age_ms=0, access="monitor")
        live = dict(idle, session="a", observed="running", requested="running",
                    profile="gaming", packets_sent=100, pps=600, progress_age_ms=1)
        for local, first, last, reason in [
            (idle, live, live, None),
            (idle, live, dict(live, revision="3"), "transition"),
            (live, live, live, "duplicate"),
            (idle, live, None, "missing status"),
            (idle, live, dict(live, sample_age_ms=8000), "stale"),
            (idle, idle, idle, "unhealthy"),
            (idle, live, dict(live, profile="other"), "wrong profile"),
            (idle, live, dict(live, access="control"), "monitor key"),
            (idle, live, dict(live, progress_age_ms=None), "unhealthy"),
        ]:
            values = iter([first, last])
            result = check({"pc": "local:.", "box": "remote"}, "box", "gaming", .02, .2,
                           lambda h: local if h == "local:." else next(values))
            self.assertEqual(result["valid"], not reason, result)
            if reason:
                self.assertIn(reason, str(result["reasons"]))
        self.assertTrue(check({"pc": "local:."}, "idle", None, .01, .2, lambda _: idle)["valid"])
