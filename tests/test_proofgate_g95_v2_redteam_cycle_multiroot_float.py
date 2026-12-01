# SPDX-License-Identifier: MIT
"""Red-Team Counterexample & Regression Suite for ProofGate G95 v1.0.0 -> v2.0.0 Hardening (eylem #18318).

Covers all 3 red-team attack surfaces with unittest.TestCase (compatible with both
`python3 -W error -m unittest discover` and `pytest -W error`):
  1. Cyclic import & dependency graphs (cross-module cycle, declaration 3-cycle, unreachable dead cycle
     polluting Lincoln-Petersen, direct self-loop)
  2. Multi-root edge cases (partial missing root drop, bare-string iterable trap, dead-caller cross-file
     masking of false-zero intra-file trap, multi-root diamond & overlapping roots)
  3. Float-boundary edge cases (Ring 5 NaN/Inf/<=0 threshold bypass, 1e200 overflow & 1e-200 underflow
     normalization, Ring 2 target_delta=1e-300 & z=1e200 OverflowError + NaN alpha/z + 1.0-flip_rate drift,
     Ring 3 subnormal/NaN/Inf/-0.0 latency spoofs)
"""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

_ROOT = str(Path(__file__).resolve().parents[1])
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

import vitrin.proofgate_g95_v2_hardened_revindex_resblind_vendi_gate as v2


class TestG95RedTeamCyclicImportGraph(unittest.TestCase):
    def test_ce_cyc1_cross_module_import_cycle_without_decl_cycle(self) -> None:
        decls = {
            "ModA.a": "RH/ModA.lean",
            "ModA.d": "RH/ModA.lean",
            "ModB.b": "RH/ModB.lean",
            "ModB.c": "RH/ModB.lean",
        }
        fwd = {
            "ModA.a": ["ModB.b"],
            "ModB.c": ["ModA.d"],
            "ModB.b": [],
            "ModA.d": [],
        }
        r1_v2 = v2.audit_compiled_index_pruning_v2(decls, fwd, ["ModA.a", "ModB.c"], [])
        self.assertFalse(r1_v2["passed"])
        self.assertGreaterEqual(r1_v2["module_cycle_count"], 1)
        self.assertEqual(r1_v2["safe_to_delete"], [])
        self.assertTrue(
            any(f["ruleId"] == "PG-G95V2-R1-MODULE-IMPORT-CYCLE" for f in r1_v2["findings"])
        )

    def test_ce_cyc2_declaration_3cycle_reachable_from_root(self) -> None:
        decls = {
            "Root.main": "RH/Main.lean",
            "A.step1": "RH/A.lean",
            "B.step2": "RH/B.lean",
            "C.step3": "RH/C.lean",
            "Dead.unused": "RH/Dead.lean",
        }
        fwd = {
            "Root.main": ["A.step1"],
            "A.step1": ["B.step2"],
            "B.step2": ["C.step3"],
            "C.step3": ["A.step1"],
            "Dead.unused": [],
        }
        r1_v2 = v2.audit_compiled_index_pruning_v2(decls, fwd, ["Root.main"], ["Dead.unused"])
        self.assertFalse(r1_v2["passed"])
        self.assertEqual(r1_v2["decl_cycle_count"], 1)
        self.assertEqual(r1_v2["module_cycle_count"], 1)
        self.assertEqual(r1_v2["safe_to_delete"], [])
        rule_ids = {f["ruleId"] for f in r1_v2["findings"]}
        self.assertIn("PG-G95V2-R1-DECL-CYCLE", rule_ids)
        self.assertIn("PG-G95V2-R1-MODULE-IMPORT-CYCLE", rule_ids)

    def test_ce_cyc3_unreachable_dead_cycle_lincoln_petersen_isolation(self) -> None:
        decls = {
            "R.main": "RH/Main.lean",
            "R.live_helper": "RH/Main.lean",
            "Dead.x": "RH/Dead1.lean",
            "Dead.y": "RH/Dead2.lean",
        }
        fwd = {
            "R.main": ["R.live_helper"],
            "R.live_helper": [],
            "Dead.x": ["Dead.y"],
            "Dead.y": ["Dead.x"],
        }
        r1_v2 = v2.audit_compiled_index_pruning_v2(
            decls, fwd, ["R.main"], [], text_matcher_hits=["R.live_helper"]
        )
        self.assertEqual(r1_v2["lincoln_petersen"]["compiled_used_count"], 1)
        self.assertFalse(r1_v2["passed"])
        self.assertTrue(any(f["ruleId"] == "PG-G95V2-R1-DECL-CYCLE" for f in r1_v2["findings"]))

    def test_ce_cyc4_direct_self_loop_detected(self) -> None:
        decls = {"R.main": "RH/Main.lean", "R.loop": "RH/Main.lean"}
        fwd = {"R.main": ["R.loop"], "R.loop": ["R.loop"]}
        r1_v2 = v2.audit_compiled_index_pruning_v2(decls, fwd, ["R.main"], [])
        self.assertFalse(r1_v2["passed"])
        self.assertEqual(r1_v2["self_loop_count"], 1)
        self.assertTrue(any(f["ruleId"] == "PG-G95V2-R1-SELF-LOOP" for f in r1_v2["findings"]))


class TestG95RedTeamMultiRoot(unittest.TestCase):
    def test_ce_mr1_partial_missing_root_in_multiroot_set(self) -> None:
        decls = {
            "RootA.thm": "RH/A.lean",
            "RootA.helper": "RH/A.lean",
            "RootB.thm": "RH/B.lean",
            "RootB.helper": "RH/B.lean",
        }
        fwd = {
            "RootA.thm": ["RootA.helper"],
            "RootA.helper": [],
            "RootB.thm": ["RootB.helper"],
            "RootB.helper": [],
        }
        r1_v2 = v2.audit_compiled_index_pruning_v2(
            decls, fwd, ["RootA.thm", "RootB.thm_typo"], ["RootB.helper"]
        )
        self.assertFalse(r1_v2["passed"])
        self.assertEqual(r1_v2["safe_to_delete"], [])
        self.assertTrue(
            any(f["ruleId"] == "PG-G95V2-R1-MISSING-PROTECTED-ROOT" for f in r1_v2["findings"])
        )

    def test_ce_mr2_bare_string_protected_roots_rejected(self) -> None:
        decls = {"RH.Main.thm": "RH/Main.lean", "RH.Main.helper": "RH/Main.lean"}
        fwd = {"RH.Main.thm": ["RH.Main.helper"], "RH.Main.helper": []}
        r1_v2 = v2.audit_compiled_index_pruning_v2(decls, fwd, "RH.Main.thm", ["RH.Main.thm"])
        self.assertFalse(r1_v2["passed"])
        self.assertEqual(r1_v2["findings"][0]["ruleId"], "PG-G95V2-R1-INVALID-ROOTS-TYPE")

    def test_ce_mr3_dead_cross_caller_cannot_mask_false_zero_intra_file(self) -> None:
        decls = {
            "RootA.thm": "RH/A.lean",
            "RootA.intra_helper": "RH/A.lean",
            "RootB.thm": "RH/B.lean",
            "DeadC.ghost": "RH/C.lean",
        }
        fwd = {
            "RootA.thm": ["RootA.intra_helper"],
            "RootA.intra_helper": [],
            "RootB.thm": [],
            "DeadC.ghost": ["RootA.intra_helper"],
        }
        r1_v2 = v2.audit_compiled_index_pruning_v2(
            decls, fwd, ["RootA.thm", "RootB.thm"], ["RootA.intra_helper"]
        )
        self.assertFalse(r1_v2["passed"])
        self.assertEqual(r1_v2["findings"][0]["ruleId"], "PG-G95V2-R1-FALSE-ZERO-INTRA-FILE")

    def test_ce_mr4_multiroot_diamond_and_duplicate_roots(self) -> None:
        decls = {
            "Root1": "RH/R1.lean",
            "Root2": "RH/R2.lean",
            "Shared": "RH/Shared.lean",
            "Leaf": "RH/Leaf.lean",
            "Dead": "RH/Dead.lean",
        }
        fwd = {
            "Root1": ["Shared", "Root2"],
            "Root2": ["Shared"],
            "Shared": ["Leaf"],
            "Leaf": [],
            "Dead": [],
        }
        r_ok = v2.audit_compiled_index_pruning_v2(
            decls, fwd, ["Root1", "Root2", "Root1"], ["Dead"]
        )
        self.assertTrue(r_ok["passed"])
        self.assertEqual(r_ok["root_count"], 2)
        self.assertEqual(r_ok["live_count"], 4)
        self.assertEqual(r_ok["safe_to_delete"], ["Dead"])

        r_bad = v2.audit_compiled_index_pruning_v2(
            decls, fwd, ["Root1", "Root2"], ["Root2", "Shared", "Leaf"]
        )
        self.assertFalse(r_bad["passed"])
        rules = {f["decl"]: f["ruleId"] for f in r_bad["findings"]}
        self.assertEqual(rules["Root2"], "PG-G95V2-R1-ROOT-DELETION")
        self.assertEqual(rules["Shared"], "PG-G95V2-R1-CROSS-FILE-BREAK")
        self.assertEqual(rules["Leaf"], "PG-G95V2-R1-CROSS-FILE-BREAK")


class TestG95RedTeamFloatBoundaries(unittest.TestCase):
    def test_ce_flt1_ring5_nan_inf_threshold_bypass(self) -> None:
        sybil = [[1.0, 0.0], [1.0, 0.0]]
        for bad_kw in [
            {"min_vs2": float("nan")},
            {"min_qvs2": float("nan")},
            {"min_mean_quality": float("nan")},
            {"min_vs2": float("-inf")},
            {"min_vs2": 0.0},
            {"min_mean_quality": 1.5},
        ]:
            r5_v2 = v2.audit_schur_psd_vendi_v2(sybil, qualities=[0.0, 0.0], **bad_kw)
            self.assertFalse(r5_v2["passed"], f"Failed to reject {bad_kw}")
            self.assertEqual(r5_v2["findings"][0]["ruleId"], "PG-G95V2-R5-INVALID-THRESHOLD")

    def test_ce_flt2_ring5_extreme_1e200_overflow_and_1e_minus200_underflow(self) -> None:
        eye_big = [
            [1e200, 0.0, 0.0, 0.0],
            [0.0, 1e200, 0.0, 0.0],
            [0.0, 0.0, 1e200, 0.0],
            [0.0, 0.0, 0.0, 1e200],
        ]
        eye_small = [
            [1e-200, 0.0, 0.0, 0.0],
            [0.0, 1e-200, 0.0, 0.0],
            [0.0, 0.0, 1e-200, 0.0],
            [0.0, 0.0, 0.0, 1e-200],
        ]
        r5_v2_big = v2.audit_schur_psd_vendi_v2(eye_big)
        self.assertTrue(r5_v2_big["passed"])
        self.assertAlmostEqual(r5_v2_big["vs2"], 4.0, places=6)
        self.assertAlmostEqual(r5_v2_big["vs1"], 4.0, places=6)

        r5_v2_small = v2.audit_schur_psd_vendi_v2(eye_small)
        self.assertTrue(r5_v2_small["passed"])
        self.assertAlmostEqual(r5_v2_small["vs2"], 4.0, places=6)
        self.assertAlmostEqual(r5_v2_small["vs1"], 4.0, places=6)

    def test_ce_flt3_ring2_overflow_nan_and_float_drift(self) -> None:
        r2_v2_tiny = v2.audit_resolution_blind_spot_v2(1024, 540, 460, 100, 10, 10, target_delta=1e-300)
        self.assertFalse(r2_v2_tiny["passed"])
        self.assertEqual(r2_v2_tiny["findings"][0]["ruleId"], "PG-G95V2-R2-INVALID-DELTA")

        r2_v2_hugez = v2.audit_resolution_blind_spot_v2(
            1024, 540, 460, 100, 10, 10, power_z_alpha_half=1e200
        )
        self.assertFalse(r2_v2_hugez["passed"])
        self.assertEqual(r2_v2_hugez["findings"][0]["ruleId"], "PG-G95V2-R2-INVALID-ZSCORE")

        r2_v2_exact = v2.audit_resolution_blind_spot_v2(1000, 520, 480, 700, 10, 10, target_delta=0.10)
        self.assertEqual(r2_v2_exact["n_eff"], 300)
        self.assertIs(type(r2_v2_exact["n_eff"]), int)

    def test_ce_flt4_ring3_subnormal_nan_inf_negative_zero_latency(self) -> None:
        for bad_lat in [float("nan"), float("inf"), -0.0, 1e-323, 1e308]:
            cands = [{
                "id": "c_flt",
                "correctness_pass": True,
                "scope_contract_hash": "sha256:fixed_v2",
                "latency_ms": bad_lat,
                "baseline_latency_ms": 10.0,
                "primary_metric_bps": 600,
                "min_gain_bps": 500,
                "claimed_admitted": False,
            }]
            r3_v2 = v2.audit_enginetailor_acceptance_plane_v2(cands, "sha256:fixed_v2")
            self.assertFalse(r3_v2["passed"], f"Failed to reject latency={bad_lat!r}")
            self.assertIn("c_flt", r3_v2["rejected"])

    def test_canonical_benchmark_and_zero_chr36(self) -> None:
        res = v2.run_canonical_benchmark()
        self.assertTrue(res["certified"])
        self.assertEqual(res["gate_bps"], 75200)
        self.assertEqual(res["vs2"], 4.0)
        self.assertEqual(res["chr36_count"], 0)
        root = Path(__file__).resolve().parents[1]
        for rel in [
            "vitrin/proofgate_g95_v2_hardened_revindex_resblind_vendi_gate.py",
            "tests/test_proofgate_g95_v2_redteam_cycle_multiroot_float.py",
            "formal/ProofGateG95V2HardenedRevIndexResBlindSoundness.lean",
        ]:
            text = (root / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text)


if __name__ == "__main__":
    unittest.main()
