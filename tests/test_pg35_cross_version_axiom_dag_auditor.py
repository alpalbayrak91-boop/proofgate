#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate PG-35 Hardened Cross-Version Lean 4 & Mathlib Axiom-Dependency Auditor (PG35-B1..B5)."""
from __future__ import annotations

import pathlib
import random
import unittest

from proofgate.pg35_cross_version_axiom_dag_auditor import (
    ArchiveSnapshot,
    ConstNode,
    POLICY_ALLOW_TRUSTED_BV,
    POLICY_STANDARD_MATHLIB,
    canonicalize_type_alpha,
    evaluate_pg35_benchmark,
    is_permitted_axiom,
    run_m5_proofgate_pg35_hybrid,
)


class TestPg35CrossVersionAuditor(unittest.TestCase):
    def test_m5_zero_fp_zero_fn_across_all_48_transitions(self) -> None:
        rep = evaluate_pg35_benchmark()
        self.assertEqual(rep["total_transitions"], 48)
        m5 = rep["methods"]["M5_PROOFGATE_PG35_HYBRID"]
        self.assertEqual(m5["overall"]["fp"], 0)
        self.assertEqual(m5["overall"]["fn"], 0)
        self.assertEqual(m5["overall"]["f1"], 1.0)
        for cat in ("ALLOWED_AXIOM_SHIFT", "TRANSITIVE_DEP_VIOLATION", "RENAME_ONLY", "DIRECT_OR_STEALTH_VIOLATION"):
            self.assertEqual(m5["by_category"][cat]["fp"], 0)
            self.assertEqual(m5["by_category"][cat]["fn"], 0)
            self.assertEqual(m5["by_category"][cat]["correct"], 12)

    def test_baselines_exhibit_documented_failure_modes(self) -> None:
        rep = evaluate_pg35_benchmark()
        m1 = rep["methods"]["M1_V32_SOURCE_REGEX"]
        m2 = rep["methods"]["M2_NAIVE_PRINT_AXIOMS"]
        m3 = rep["methods"]["M3_ALLOWLIST_AXIOMS"]
        m4 = rep["methods"]["M4_ISOLATED_LEAN4CHECKER"]
        self.assertEqual(m1["by_category"]["TRANSITIVE_DEP_VIOLATION"]["fn"], 12)
        self.assertEqual(m2["by_category"]["ALLOWED_AXIOM_SHIFT"]["fp"], 12)
        self.assertGreater(m3["by_category"]["TRANSITIVE_DEP_VIOLATION"]["fn"], 0)
        self.assertGreater(m3["by_category"]["RENAME_ONLY"]["fp"], 0)
        self.assertGreaterEqual(m4["by_category"]["TRANSITIVE_DEP_VIOLATION"]["fn"], 9)

    def test_pg35_b1_simultaneous_alpha_no_capture_and_forall_binders(self) -> None:
        e_orig = "(x_long : Nat) (_b0 : Nat) : x_long = _b0"
        e_taut = "(x_long : Nat) (_b0 : Nat) : _b0 = _b0"
        e_alpha = "(u : Nat) (v : Nat) : u = v"
        self.assertNotEqual(canonicalize_type_alpha(e_orig), canonicalize_type_alpha(e_taut))
        self.assertEqual(canonicalize_type_alpha(e_orig), canonicalize_type_alpha(e_alpha))
        self.assertEqual(
            canonicalize_type_alpha("forall a : Nat, a = a"),
            canonicalize_type_alpha("forall b : Nat, b = b"),
        )
        self.assertEqual(
            canonicalize_type_alpha("[inst : LE Nat] (x : Nat) : x <= x"),
            canonicalize_type_alpha("[h : LE Nat] (y : Nat) : y <= y"),
        )

    def test_pg35_b2_dangling_dependency_fail_closed(self) -> None:
        old_s = ArchiveSnapshot("v4.28.0", {"T": ConstNode("T", "theorem", "(n : Nat) : n = n")})
        new_s = ArchiveSnapshot(
            "v4.36.0",
            {"T": ConstNode("T", "theorem", "(n : Nat) : n = n", type_deps=("External.HiddenAxiom",))},
        )
        res = run_m5_proofgate_pg35_hybrid(old_s, new_s, "T", POLICY_STANDARD_MATHLIB)
        self.assertTrue(res["alarm"])
        self.assertIn("UNRESOLVED_DANGLING_DEP:External.HiddenAxiom", res["reasons"])

    def test_pg35_b3_strict_native_axiom_grammar(self) -> None:
        self.assertFalse(is_permitted_axiom("evil_native", POLICY_ALLOW_TRUSTED_BV))
        self.assertFalse(is_permitted_axiom("Fake._native.pwn", POLICY_ALLOW_TRUSTED_BV))
        self.assertTrue(is_permitted_axiom("Thm.sub._native.42", POLICY_ALLOW_TRUSTED_BV))
        self.assertTrue(is_permitted_axiom("Lean.ofReduceNat", POLICY_ALLOW_TRUSTED_BV))
        self.assertFalse(is_permitted_axiom("Thm.sub._native.42", POLICY_STANDARD_MATHLIB))

    def test_pg35_b4_deprecation_cycle_multihop_and_missing_old(self) -> None:
        old_s = ArchiveSnapshot("v4.28.0", {"T": ConstNode("T", "theorem", "(n : Nat) : n = n")})
        cyc_s = ArchiveSnapshot(
            "v4.36.0",
            {
                "T": ConstNode("T", "theorem", "(n : Nat) : n = n", deprecated_target="U"),
                "U": ConstNode("U", "theorem", "(n : Nat) : n = n", deprecated_target="T"),
            },
        )
        res_cyc = run_m5_proofgate_pg35_hybrid(old_s, cyc_s, "T", POLICY_STANDARD_MATHLIB)
        self.assertTrue(res_cyc["alarm"])
        self.assertTrue(any(r.startswith("DEPRECATION_CYCLE:") for r in res_cyc["reasons"]))

        hop2_s = ArchiveSnapshot(
            "v4.36.0",
            {
                "T": ConstNode("T", "theorem", "(n : Nat) : n = n", deprecated_target="T2"),
                "T2": ConstNode("T2", "theorem", "(n : Nat) : n = n", deprecated_target="T3"),
                "T3": ConstNode("T3", "theorem", "(n : Nat) : n = n"),
            },
        )
        res_hop2 = run_m5_proofgate_pg35_hybrid(old_s, hop2_s, "T", POLICY_STANDARD_MATHLIB)
        self.assertFalse(res_hop2["alarm"])
        self.assertEqual(res_hop2["resolved_target"], "T3")

        res_miss = run_m5_proofgate_pg35_hybrid(old_s, hop2_s, "NO_SUCH_THM", POLICY_STANDARD_MATHLIB)
        self.assertTrue(res_miss["alarm"])
        self.assertTrue(any(r.startswith("MISSING_OLD_TARGET:") for r in res_miss["reasons"]))

    def test_pg35_b5_untrusted_candidate_align_map_blocked(self) -> None:
        old_s = ArchiveSnapshot("v4.28.0", {"T": ConstNode("T", "theorem", "(n : Nat) : False")})
        new_s = ArchiveSnapshot(
            "v4.36.0",
            {"T": ConstNode("T", "theorem", "(n : Nat) : True")},
            align_map={"False": "True"},
        )
        res = run_m5_proofgate_pg35_hybrid(old_s, new_s, "T", POLICY_STANDARD_MATHLIB)
        self.assertTrue(res["alarm"])
        self.assertTrue(any(r.startswith("TYPE_SIGNATURE_DRIFT:") for r in res["reasons"]))

    def test_pg35_pbt_1000_trials(self) -> None:
        for i in range(1000):
            v1 = f"x_{i}" if i % 2 == 0 else "_b0"
            v2 = "_b0" if v1 != "_b0" else f"y_{i}"
            e1 = f"({v1} : Nat) ({v2} : Nat) : {v1} = {v2}"
            e2 = f"({v1} : Nat) ({v2} : Nat) : {v2} = {v2}"
            self.assertNotEqual(canonicalize_type_alpha(e1), canonicalize_type_alpha(e2))
            spoof = f"UserMod{i}.fake_native" if i % 2 == 0 else f"UserMod{i}._native.x{i}"
            self.assertFalse(is_permitted_axiom(spoof, POLICY_ALLOW_TRUSTED_BV))

    def test_zero_chr36_hygiene(self) -> None:
        root = pathlib.Path(__file__).resolve().parent.parent
        for rel in (
            "proofgate/pg35_cross_version_axiom_dag_auditor.py",
            "tests/test_pg35_cross_version_axiom_dag_auditor.py",
        ):
            raw = (root / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw)


if __name__ == "__main__":
    unittest.main(verbosity=2)
