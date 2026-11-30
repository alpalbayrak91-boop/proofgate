#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Zero-dependency unittest + pytest suite for BHAWhittle429Soundness.lean and tools/bha_whittle_router.py."""

from __future__ import annotations

import pathlib
import re
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.bha_whittle_router import (  # noqa: E402
    MultiWindowBHALane,
    bha_whittle_ucb_index,
    build_otf_iff_concept_note_packet,
    cap80,
    lock80_admit,
    min2,
    multi_window_headroom,
    run_self_test,
)


class TestBHAWhittleRouter(unittest.TestCase):
    def test_end_to_end_self_test_and_benchmark(self) -> None:
        res = run_self_test()
        self.assertIs(res["ok"], True)
        self.assertEqual(res["chr36"], 0)
        self.assertEqual(res["pbt_monotone_trials"], 2000)
        self.assertEqual(res["benchmark_360s"]["http429_reduction_pct"], 92.18)
        self.assertEqual(res["benchmark_360s"]["bha_ucb_mean_utility"], 315.7)
        self.assertEqual(res["otf_iff_concept_note"]["requested_total_usd"], 90000)

    def test_strict_nonneg_int_type_guards(self) -> None:
        for bad in (True, False, -1, 1.5, "10", None):
            with self.assertRaises(ValueError):
                multi_window_headroom(bad, 100, 100)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                bha_whittle_ucb_index(1000, 450, bad, 8000, 8000, 8000, 20, 10, 0)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cap80(bad)  # type: ignore[arg-type]

    def test_min2_and_multi_window_headroom_parity(self) -> None:
        self.assertEqual(min2(8000, 5000), 5000)
        self.assertEqual(min2(3000, 9000), 3000)
        self.assertEqual(multi_window_headroom(8000, 5000, 9000), 5000)
        self.assertEqual(multi_window_headroom(2000, 7000, 6000), 2000)
        self.assertEqual(multi_window_headroom(9000, 7000, 1500), 1500)

    def test_cooldown_overage_and_above_10000_hazard_parity(self) -> None:
        self.assertEqual(bha_whittle_ucb_index(1000, 450, 1000, 8000, 5000, 9000, 5, 10, 0), 0)
        self.assertEqual(bha_whittle_ucb_index(1000, 450, 1000, 8000, 5000, 9000, 15, 10, 1), 0)
        self.assertEqual(bha_whittle_ucb_index(1000, 450, 10000, 8000, 5000, 9000, 15, 10, 0), 0)
        self.assertEqual(bha_whittle_ucb_index(1000, 450, 15000, 8000, 5000, 9000, 15, 10, 0), 0)

    def test_lock80_admit_and_cap80_parity(self) -> None:
        self.assertEqual(cap80(100000), 80000)
        self.assertTrue(lock80_admit(100000, 75000, 5000))
        self.assertFalse(lock80_admit(100000, 75000, 5001))

    def test_multi_window_bha_lane_observe_and_cooldown(self) -> None:
        lane = MultiWindowBHALane("test-lane", "TestProv", 60, 1000, 60000, 1500, 200, 0, 0.1)
        h_before = lane.ucb_hazard_bps()
        self.assertGreater(lane.index_at(10), 0)
        lane.observe(is_429=True, now_s=10, tokens_used=1500, retry_after_s=20)
        self.assertEqual(lane.cooldown_until_s, 30)
        self.assertEqual(lane.index_at(25), 0)
        self.assertGreater(lane.ucb_hazard_bps(), h_before)
        self.assertGreater(lane.index_at(30), 0)

    def test_otf_iff_concept_note_packet_and_commit_links(self) -> None:
        otf = build_otf_iff_concept_note_packet(commit_sha="abcdef1234567890")
        self.assertEqual(len(otf["milestones"]), 4)
        self.assertEqual(otf["requested_total_usd"], 90000)
        self.assertIn("abcdef1234567890/formal/BHAWhittle429Soundness.lean", otf["lean_soundness_url"])
        self.assertIn("abcdef1234567890/tools/bha_whittle_router.py", otf["router_source_url"])
        with self.assertRaises(ValueError):
            build_otf_iff_concept_note_packet(commit_sha="bad sha")

    def test_formal_bha_whittle_lean_hygiene_and_eight_theorems(self) -> None:
        lean_path = REPO_ROOT / "formal" / "BHAWhittle429Soundness.lean"
        self.assertTrue(lean_path.is_file())
        raw = lean_path.read_bytes()
        self.assertEqual(raw.count(36), 0)
        lean_text = raw.decode("utf-8")
        self.assertIn("set_option autoImplicit false", lean_text)
        self.assertIn("set_option warningAsError true", lean_text)
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_text)
        expected = [
            "bha_cooldown_zero",
            "bha_overage_zero",
            "bha_ucb_hazard_antitone",
            "multi_window_headroom_monotone",
            "bha_multi_window_monotone",
            "bha_utility_monotone",
            "bha_penalty_antitone",
            "bha_bottleneck_window_bound",
        ]
        self.assertEqual(theorems, expected)
        for thm in expected:
            self.assertIn(f"#print axioms {thm}", lean_text)


if __name__ == "__main__":
    unittest.main()
