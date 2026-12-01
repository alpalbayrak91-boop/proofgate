#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Zero-dependency unittest + pytest suite for BHAWhittle429Soundness.lean and tools/bha_whittle_router.py (v1.2.0)."""

from __future__ import annotations

import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.bha_whittle_router import (  # noqa: E402
    ETagConditionalCache,
    MultiWindowBHALane,
    bha_whittle_ucb_index,
    cap80,
    lock80_admit,
    min2,
    multi_window_headroom,
    parse_rfc9110_retry_after,
    run_bha_benchmark,
    run_self_test,
    select_lane_with_lock80,
)

EXPECTED_THEOREMS = [
    "bha_cooldown_zero",
    "bha_overage_zero",
    "bha_ucb_hazard_antitone",
    "multi_window_headroom_monotone",
    "bha_multi_window_monotone",
    "bha_utility_monotone",
    "bha_penalty_antitone",
    "bha_bottleneck_window_bound",
    "bha_rpd_window_bound",
    "bha_tpm_window_bound",
    "bha_saturated_hazard_zero",
    "cap80_le_pool",
    "cap80_monotone",
    "lock80_zero_overage_soundness",
]


def _find_elan_tool(tool_name: str) -> str | None:
    found = shutil.which(tool_name)
    if found:
        return found
    candidate = pathlib.Path.home() / ".elan" / "bin" / tool_name
    if candidate.is_file() and os.access(candidate, os.X_OK):
        return str(candidate)
    return None


class TestBHAWhittleRouter(unittest.TestCase):
    def test_end_to_end_self_test_and_benchmark(self) -> None:
        res = run_self_test()
        self.assertIs(res["ok"], True)
        self.assertEqual(res["chr36"], 0)
        self.assertEqual(res["lean_theorems_verified"], 14)
        self.assertEqual(res["pbt_monotone_trials"], 2000)
        self.assertEqual(res["etag_304_saved_tokens"], 1500)
        self.assertEqual(res["benchmark_360s"]["http429_reduction_pct"], 92.18)
        self.assertEqual(res["benchmark_360s"]["bha_ucb_mean_utility"], 315.7)
        self.assertEqual(res["benchmark_360s"]["overage_usd"], "0.0000 USD")

    def test_strict_nonneg_int_type_guards(self) -> None:
        for bad in (True, False, -1, 1.5, "10", None):
            with self.assertRaises(ValueError):
                multi_window_headroom(bad, 100, 100)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                bha_whittle_ucb_index(1000, 450, bad, 8000, 8000, 8000, 20, 10, 0)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cap80(bad)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_bha_benchmark(seeds=0, steps=10)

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

    def test_tri_window_rpd_and_tpm_upper_bounds(self) -> None:
        idx = bha_whittle_ucb_index(1100, 400, 2500, 9000, 3200, 4100, 30, 10, 0)
        net_u = 1100 * (10000 - 2500) - 400 * 2500
        self.assertLessEqual(idx, net_u * 9000)
        self.assertLessEqual(idx, net_u * 3200)
        self.assertLessEqual(idx, net_u * 4100)
        self.assertEqual(idx, net_u * 3200)

    def test_lock80_admit_cap80_and_lane_selector(self) -> None:
        self.assertEqual(cap80(100000), 80000)
        self.assertLessEqual(cap80(99999), 99999)
        self.assertLessEqual(cap80(50000), cap80(50001))
        self.assertTrue(lock80_admit(100000, 75000, 5000))
        self.assertFalse(lock80_admit(100000, 75000, 5001))
        lanes = [
            MultiWindowBHALane("low", "ProvA", 60, 1000, 60000, 900, 300, 0, 0.1),
            MultiWindowBHALane("high", "ProvB", 60, 1000, 60000, 1400, 200, 0, 0.05),
        ]
        chosen_ok = select_lane_with_lock80(lanes, 10, pool_micro_usd=100000, spent_micro_usd=75000, req_micro_usd=5000)
        self.assertIsNotNone(chosen_ok)
        assert chosen_ok is not None
        self.assertEqual(chosen_ok.lane_id, "high")
        chosen_blocked = select_lane_with_lock80(
            lanes, 10, pool_micro_usd=100000, spent_micro_usd=75000, req_micro_usd=5001
        )
        self.assertIsNone(chosen_blocked)

    def test_rfc9110_retry_after_delay_and_http_date_fail_closed(self) -> None:
        self.assertEqual(parse_rfc9110_retry_after(None, 1_700_000_000, default_s=15), 15)
        self.assertEqual(parse_rfc9110_retry_after("  ", 1_700_000_000, default_s=12), 12)
        self.assertEqual(parse_rfc9110_retry_after("0", 1_700_000_000), 1)
        self.assertEqual(parse_rfc9110_retry_after("99999", 1_700_000_000, max_clamp_s=600), 600)
        self.assertEqual(parse_rfc9110_retry_after("Wed, 21 Oct 2015 07:28:25 GMT", 1_445_412_480), 25)
        for bad_hdr in ("-5", "not-a-valid-date", 123):
            with self.assertRaises(ValueError):
                parse_rfc9110_retry_after(bad_hdr, 1_700_000_000)  # type: ignore[arg-type]

    def test_rfc9110_etag_conditional_304_zero_tpm_and_strong_validator(self) -> None:
        cache = ETagConditionalCache(allow_weak=False)
        self.assertEqual(cache.conditional_headers("spec/item1"), {})
        tok_weak, hit_weak = cache.record_response("spec/weak", 200, 'W/"weak-1"', 900, 10, b"w")
        self.assertEqual((tok_weak, hit_weak), (900, False))
        self.assertEqual(cache.conditional_headers("spec/weak"), {})

        tok_miss, hit_miss = cache.record_response("spec/item1", 200, '"strong-v1"', 1800, 20, b"body")
        self.assertEqual((tok_miss, hit_miss), (1800, False))
        self.assertEqual(cache.conditional_headers("spec/item1"), {"If-None-Match": '"strong-v1"'})

        tok_hit, hit_304 = cache.record_response("spec/item1", 304, '"strong-v1"', 1800, 25)
        self.assertEqual((tok_hit, hit_304), (0, True))
        self.assertEqual(cache.hits_304, 1)
        self.assertEqual(cache.saved_tpm_tokens, 1800)

        with self.assertRaises(ValueError):
            cache.record_response("spec/item1", 304, '"tampered-v2"', 1800, 30)

    def test_multi_window_bha_lane_observe_and_rfc9110_header_cooldown(self) -> None:
        lane = MultiWindowBHALane("test-lane", "TestProv", 60, 1000, 60000, 1500, 200, 0, 0.1)
        h_before = lane.ucb_hazard_bps()
        self.assertGreater(lane.index_at(10), 0)
        lane.observe(is_429=True, now_s=10, tokens_used=1500, retry_after_header="25")
        self.assertEqual(lane.cooldown_until_s, 35)
        self.assertEqual(lane.index_at(30), 0)
        self.assertGreater(lane.ucb_hazard_bps(), h_before)
        self.assertGreater(lane.index_at(35), 0)

    def test_formal_bha_whittle_lean_hygiene_and_fourteen_theorems(self) -> None:
        lean_path = REPO_ROOT / "formal" / "BHAWhittle429Soundness.lean"
        self.assertTrue(lean_path.is_file())
        raw = lean_path.read_bytes()
        self.assertEqual(raw.count(36), 0)
        lean_text = raw.decode("utf-8")
        self.assertIn("set_option autoImplicit false", lean_text)
        self.assertIn("set_option warningAsError true", lean_text)
        body_after_doc = lean_text.split("-/", 1)[-1]
        self.assertNotIn("sorry", body_after_doc)
        self.assertNotIn("decide", body_after_doc)
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_text)
        self.assertEqual(theorems, EXPECTED_THEOREMS)
        for thm in EXPECTED_THEOREMS:
            self.assertIn(f"#print axioms {thm}", lean_text)

    def test_lean_kernel_trust0_and_leanchecker_replay(self) -> None:
        lean_bin = _find_elan_tool("lean")
        checker_bin = _find_elan_tool("leanchecker")
        require_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1"
        if not lean_bin or not checker_bin:
            if require_lean:
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean/leanchecker not found")
            self.skipTest("lean/leanchecker not installed in this environment")
        lean_path = REPO_ROOT / "formal" / "BHAWhittle429Soundness.lean"
        with tempfile.TemporaryDirectory() as tmpdir:
            olean_out = pathlib.Path(tmpdir) / "BHAWhittle429Soundness.olean"
            proc_lean = subprocess.run(
                [
                    lean_bin,
                    "--trust=0",
                    "-DwarningAsError=true",
                    "-DautoImplicit=false",
                    "-DrelaxedAutoImplicit=false",
                    "-Dlinter.unusedVariables=true",
                    "-o",
                    str(olean_out),
                    str(lean_path),
                ],
                capture_output=True,
                text=True,
                timeout=90,
            )
            self.assertEqual(proc_lean.returncode, 0, msg=proc_lean.stderr or proc_lean.stdout)
            self.assertEqual(proc_lean.stderr.strip(), "")
            self.assertNotIn("sorryAx", proc_lean.stdout)
            self.assertNotIn("Classical.choice", proc_lean.stdout)
            self.assertNotIn("Quot.sound", proc_lean.stdout)
            for thm in EXPECTED_THEOREMS:
                self.assertIn(f"BHAWhittle429Soundness.{thm}", proc_lean.stdout)

            env = dict(os.environ)
            env["LEAN_PATH"] = tmpdir
            proc_chk = subprocess.run(
                [checker_bin, "BHAWhittle429Soundness"],
                capture_output=True,
                text=True,
                env=env,
                timeout=60,
            )
            self.assertEqual(proc_chk.returncode, 0, msg=proc_chk.stderr or proc_chk.stdout)


    def test_cross_module_parity_and_live_sarif_cli_wrapper(self) -> None:
        import contextlib
        import io
        import json
        from tools import bha_whittle_router as router
        from proofgate import bha_whittle_sarif_gate as sarif_gate

        # Exact integer parity between tools/bha_whittle_router.py and proofgate/bha_whittle_sarif_gate.py
        self.assertEqual(router.min2(7, 3), sarif_gate.min2(7, 3))
        self.assertEqual(
            router.multi_window_headroom(9000, 8500, 7200),
            sarif_gate.multi_window_headroom(9000, 8500, 7200),
        )
        self.assertEqual(router.cap80(1_000_000), sarif_gate.cap80(1_000_000))
        self.assertEqual(
            router.lock80_admit(1_000_000, 500_000, 300_000),
            sarif_gate.lock80_admit(1_000_000, 500_000, 300_000),
        )
        self.assertEqual(
            router.bha_whittle_ucb_index(1080, 450, 1200, 9000, 9500, 8500, 100, 50, 0),
            sarif_gate.bha_whittle_ucb_index(1080, 450, 1200, 9000, 9500, 8500, 100, 50, 0),
        )

        # Live router snapshot -> OASIS SARIF v2.1.0 audit
        audit_res, sarif_doc = router.run_router_snapshot_audit()
        self.assertEqual(audit_res["verdict"], "ACCEPT")
        self.assertEqual(audit_res["selected_lane_id"], "cerebras-qwen")
        self.assertEqual(audit_res["etag_304_saved_tokens"], 1200)
        self.assertEqual(sarif_doc["version"], "2.1.0")
        self.assertEqual(sarif_doc["runs"][0]["properties"]["verdict"], "ACCEPT")

        # Lightweight CLI wrapper: --router-snapshot --sarif-out, --adversarial-demo --format sarif, --audit-bundle
        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "router_snapshot.sarif"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = router.main(["--router-snapshot", "--sarif-out", str(sarif_p)])
            self.assertEqual(rc, 0)
            out_txt = buf.getvalue()
            self.assertNotIn(chr(36), out_txt)
            self.assertEqual(json.loads(out_txt)["verdict"], "ACCEPT")
            raw_sarif = sarif_p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw_sarif)
            self.assertEqual(json.loads(raw_sarif)["version"], "2.1.0")

            buf_adv = io.StringIO()
            with contextlib.redirect_stdout(buf_adv):
                rc_adv = router.main(["--adversarial-demo", "--format", "sarif"])
            self.assertEqual(rc_adv, 1)
            adv_sarif = json.loads(buf_adv.getvalue())
            rule_ids = {r["ruleId"] for r in adv_sarif["runs"][0]["results"]}
            self.assertEqual(rule_ids, {"PG-BHAW-001", "PG-BHAW-002", "PG-BHAW-003", "PG-BHAW-004"})

            bundle_p = pathlib.Path(td) / "live_bundle.json"
            ln = router.MultiWindowBHALane("lane-a", "cerebras", 60, 14400, 1_000_000, 1080, 450, 0, 0.05)
            bundle_p.write_text(json.dumps(router.export_audit_bundle([ln], now_s=1_700_000_100)), encoding="utf-8")
            buf_b = io.StringIO()
            with contextlib.redirect_stdout(buf_b):
                rc_b = router.main(["--audit-bundle", str(bundle_p), "--format", "json"])
            self.assertEqual(rc_b, 0)
            self.assertEqual(json.loads(buf_b.getvalue())["verdict"], "ACCEPT")


if __name__ == "__main__":
    unittest.main()
