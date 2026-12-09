#!/usr/bin/env python3
"""Synthetic unit tests for tools/replay_typeb.py (Python 3 stdlib unittest)."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import replay_typeb  # noqa: E402


class TestReplayTypeB(unittest.TestCase):
    def test_classify_peak_ms_bands(self) -> None:
        self.assertEqual(replay_typeb.classify_peak_ms(55.0), "TypeA")
        self.assertEqual(replay_typeb.classify_peak_ms(249.999), "TypeA")
        self.assertEqual(replay_typeb.classify_peak_ms(250.0), "Void")
        self.assertEqual(replay_typeb.classify_peak_ms(799.999), "Void")
        self.assertEqual(replay_typeb.classify_peak_ms(800.0), "TypeB")
        self.assertEqual(replay_typeb.classify_peak_ms(834.511), "TypeB")

    def test_synthetic_zero_loss_sawtooth_waveform(self) -> None:
        base_ns = 1_795_215_707_000_000_000
        lines = ["reflector,sent_ns,ms_from_onset,excess_ms,rx_rel_ms"]
        # Pre-event baseline probes
        for i in range(-3, 0):
            t_ms = i * 20.0
            lines.append(f"va,{base_ns + int(t_ms * 1e6)},{t_ms},0.1,{90000.0 + t_ms}")
        # Held sawtooth probes: 20 ms cadence, peak 840 ms decaying at -1.000 ms/ms
        for i in range(42):
            t_ms = i * 20.0
            excess_ms = 840.0 - t_ms
            rx_ms = 90840.0 + i * 0.05  # 2.05 ms total drain window
            lines.append(f"va,{base_ns + int(t_ms * 1e6)},{t_ms},{excess_ms:.3f},{rx_ms:.3f}")
        # Post-event recovery
        lines.append(f"va,{base_ns + 860_000_000},860.0,0.4,90860.4")

        with tempfile.TemporaryDirectory() as tmp:
            csv_path = Path(tmp) / "synthetic_wave.csv"
            csv_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
            report = replay_typeb.detect_and_replay(csv_path)

        self.assertEqual(report["schema"], "waveform_csv")
        self.assertEqual(report["event_count"], 1)
        self.assertEqual(report["class_counts"], {"TypeA": 0, "Void": 0, "TypeB": 1})
        ev = report["events"][0]
        self.assertEqual(ev["hold_class"], "TypeB")
        self.assertEqual(ev["held_probe_count"], 42)
        self.assertAlmostEqual(ev["peak_ms"], 840.0, places=3)
        self.assertAlmostEqual(ev["slope_ms_per_ms"], -1.0, places=4)
        self.assertAlmostEqual(ev["r_squared"], 1.0, places=5)
        self.assertAlmostEqual(ev["drain_window_ms"], 2.05, places=2)
        self.assertEqual(ev["packet_loss_count"], 0)
        self.assertTrue(ev["is_zero_loss_sawtooth"])

    def test_synthetic_waveform_detects_packet_loss(self) -> None:
        base_ns = 1_795_215_707_000_000_000
        lines = ["reflector,sent_ns,ms_from_onset,excess_ms,rx_rel_ms"]
        # Skip i=5 (1 missing 20ms probe)
        for i in range(15):
            if i == 5:
                continue
            t_ms = i * 20.0
            excess_ms = 320.0 - t_ms
            lines.append(f"chi,{base_ns + int(t_ms * 1e6)},{t_ms},{excess_ms:.3f},{50320.0 + i * 0.1:.3f}")

        with tempfile.TemporaryDirectory() as tmp:
            csv_path = Path(tmp) / "lossy_wave.csv"
            csv_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
            report = replay_typeb.detect_and_replay(csv_path)

        ev = report["events"][0]
        self.assertEqual(ev["hold_class"], "Void")
        self.assertEqual(ev["packet_loss_count"], 1)
        self.assertFalse(ev["is_zero_loss_sawtooth"])

    def test_synthetic_pauses_catalog_csv(self) -> None:
        csv_text = "\n".join(
            [
                "provider,slot,cadence_ms,pair_eligible,start_utc,start_cst,peak_ms,duration_ms,n_reflectors,gw_state,hop2_state,gateway_max_ms,first_hop_max_ms",
                "astound,live-1,20.0,true,2026-11-19 01:01:50.879657,2026-11-18 19:01:50.879657,841.2,820.0,3,normal,slow,0.97,813.5",
                "astound,live-2,46.875,true,2026-11-19 18:14:29.610126,2026-11-19 12:14:29.610126,250.4,234.0,3,slow,slow,256.61,265.5",
                "astound,live-3,20.0,true,2026-11-20 01:00:00.000000,2026-11-19 19:00:00.000000,72.5,60.0,3,normal,slow,1.0,70.0",
            ]
        )
        with tempfile.TemporaryDirectory() as tmp:
            csv_path = Path(tmp) / "pauses.csv"
            csv_path.write_text(csv_text + "\n", encoding="utf-8")
            report = replay_typeb.detect_and_replay(csv_path)

        self.assertEqual(report["schema"], "pauses_catalog_csv")
        self.assertEqual(report["event_count"], 3)
        self.assertEqual(report["class_counts"], {"TypeA": 1, "Void": 1, "TypeB": 1})
        md = replay_typeb.format_markdown(report)
        self.assertIn("TypeB", md)
        self.assertIn("live-1", md)

    def test_synthetic_watch_ladder_jsonl(self) -> None:
        records = [
            {
                "utc": "2026-11-20T23:01:47.250000000Z",
                "unix_ns": 1_795_215_707_250_000_000,
                "hold_class": "TypeB",
                "peak_ms": 834.511,
                "duration_ms": 834.0,
                "settled": True,
                "direction": "u",
                "servers": "chi,iowa,va",
                "raw_line": "h u 1795215707250 834 834511 chi,iowa,va f",
            },
            {
                "utc": "2026-11-20T23:02:10.000000000Z",
                "unix_ns": 1_795_215_730_000_000_000,
                "hold_class": "BimodalVoid",
                "peak_ms": 310.0,
                "duration_ms": 280.0,
                "settled": False,
                "direction": "u",
                "servers": "chi,va",
                "raw_line": "h u 1795215730000 280 310000 chi,va p",
            },
        ]
        with tempfile.TemporaryDirectory() as tmp:
            jsonl_path = Path(tmp) / "bookmarks.jsonl"
            jsonl_path.write_text(
                "\n".join(json.dumps(r) for r in records) + "\n", encoding="utf-8"
            )
            report = replay_typeb.detect_and_replay(jsonl_path)

        self.assertEqual(report["schema"], "watch_ladder_jsonl")
        self.assertEqual(report["event_count"], 2)
        self.assertEqual(report["settled_count"], 1)
        self.assertEqual(report["provisional_count"], 1)
        self.assertEqual(report["heartbeat_count"], 0)
        self.assertEqual(report["class_counts"], {"TypeA": 0, "Void": 1, "TypeB": 1})

    def test_watch_ladder_jsonl_with_heartbeats_and_observation_lag(self) -> None:
        records = [
            {
                "kind": "heartbeat",
                "reason": "connect",
                "observed_utc": "2026-11-20T23:00:00.000000000Z",
                "observed_unix_ns": 1_795_215_600_000_000_000,
                "conn_gen": 1,
                "lines_read": 0,
                "holds_seen": 0,
                "bookmarks_written": 0,
                "uptime_secs": 0.01,
            },
            {
                "kind": "bookmark",
                "utc": "2026-11-20T23:01:47.250000000Z",
                "unix_ns": 1_795_215_707_250_000_000,
                "observed_utc": "2026-11-20T23:01:54.500000000Z",
                "observed_unix_ns": 1_795_215_714_500_000_000,
                "observation_lag_ms": 7250.0,
                "conn_gen": 1,
                "hold_class": "TypeB",
                "peak_ms": 834.511,
                "duration_ms": 834.0,
                "settled": True,
                "direction": "u",
                "servers": "chi,iowa,va",
                "raw_line": "h u 1795215707250 834 834511 chi,iowa,va f",
            },
            {
                "kind": "heartbeat",
                "reason": "shutdown",
                "observed_utc": "2026-11-20T23:05:00.000000000Z",
                "observed_unix_ns": 1_795_215_900_000_000_000,
                "conn_gen": 2,
                "lines_read": 150,
                "holds_seen": 4,
                "bookmarks_written": 1,
                "last_event_utc": "2026-11-20T23:04:59.000000000Z",
                "uptime_secs": 300.0,
            },
        ]
        with tempfile.TemporaryDirectory() as tmp:
            jsonl_path = Path(tmp) / "bookmarks_with_hb.jsonl"
            jsonl_path.write_text(
                "\n".join(json.dumps(r) for r in records) + "\n", encoding="utf-8"
            )
            report = replay_typeb.detect_and_replay(jsonl_path)

        self.assertEqual(report["event_count"], 1)
        self.assertEqual(report["heartbeat_count"], 2)
        self.assertEqual(report["max_conn_gen"], 2)
        self.assertEqual(report["coverage_start_utc"], "2026-11-20T23:00:00.000000000Z")
        self.assertEqual(report["coverage_end_utc"], "2026-11-20T23:05:00.000000000Z")
        self.assertEqual(report["events"][0]["observation_lag_ms"], 7250.0)
        self.assertEqual(report["events"][0]["conn_gen"], 1)
        md = replay_typeb.format_markdown(report)
        self.assertIn("Coverage heartbeats", md)


if __name__ == "__main__":
    unittest.main()
