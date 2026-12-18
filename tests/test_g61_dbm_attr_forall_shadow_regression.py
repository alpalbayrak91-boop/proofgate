# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate G6.1 attribute-prefix, forall-DBM, and intra-premise shadowing bypasses."""
from __future__ import annotations

import ast
import pathlib
import unittest

from proofgate.g61_dbm_hardening import audit_g61_dbm_source


class TestG61DbmAttrForallShadowRegression(unittest.TestCase):
    def test_r1_attribute_no_whitespace_before_theorem_detected(self) -> None:
        src = "@[simp]theorem vac_attr (n : Nat) (h : n < 0) : False := by omega\n"
        rep = audit_g61_dbm_source(src)
        self.assertEqual(rep["decl_count"], 1)
        self.assertEqual(rep["verdict"], "REJECT")
        rule_ids = [f["rule_id"] for f in rep["findings"]]
        self.assertIn("ExactIntFractionDBMVacuityGuardV2", rule_ids)

    def test_r1b_chained_attributes_no_whitespace_detected(self) -> None:
        src = "@[simp]@[inline]theorem vac_chain (n : Nat) (h : n < 0) : False := by omega\n"
        rep = audit_g61_dbm_source(src)
        self.assertEqual(rep["decl_count"], 1)
        self.assertEqual(rep["verdict"], "REJECT")

    def test_r2a_forall_binder_nat_lt_zero_vacuity_rejected(self) -> None:
        src = "theorem vac_forall_nat : ∀ (n : Nat) (h : n < 0), False := by omega\n"
        rep = audit_g61_dbm_source(src)
        self.assertEqual(rep["verdict"], "REJECT")
        rule_ids = [f["rule_id"] for f in rep["findings"]]
        self.assertIn("ExactIntFractionDBMVacuityGuardV2", rule_ids)

    def test_r2b_forall_binder_int_gap_vacuity_rejected(self) -> None:
        src = "theorem vac_forall_int : ∀ (k n : Int) (h1 : k < n) (h2 : n < k + 1), False := by omega\n"
        rep = audit_g61_dbm_source(src)
        self.assertEqual(rep["verdict"], "REJECT")
        rule_ids = [f["rule_id"] for f in rep["findings"]]
        self.assertIn("ExactIntFractionDBMVacuityGuardV2", rule_ids)

    def test_r2c_forall_binder_nat_diseq_vacuity_rejected(self) -> None:
        src = "theorem vac_forall_diseq : ∀ (n : Nat) (h1 : n < 1) (h2 : n ≠ 0), False := by omega\n"
        rep = audit_g61_dbm_source(src)
        self.assertEqual(rep["verdict"], "REJECT")
        rule_ids = [f["rule_id"] for f in rep["findings"]]
        self.assertIn("ExactIntFractionDBMVacuityGuardV2", rule_ids)

    def test_r3_intra_premise_shadowing_evicts_outer_guard(self) -> None:
        src = "theorem shadow_div (n : Nat) (h : n ≠ 0) (n : Nat) : 1 / n = 1 / n := rfl\n"
        rep = audit_g61_dbm_source(src)
        self.assertEqual(rep["verdict"], "REJECT")
        self.assertGreaterEqual(len(rep["findings"]), 1)

    def test_r3b_forall_intra_binder_shadowing_evicts_outer_guard(self) -> None:
        src = "theorem shadow_forall : ∀ (n : Nat) (h : n ≠ 0) (n : Nat), 1 / n = 1 / n := by intro _ _ _; rfl\n"
        rep = audit_g61_dbm_source(src)
        self.assertEqual(rep["verdict"], "REJECT")
        self.assertGreaterEqual(len(rep["findings"]), 1)

    def test_controls_legitimate_theorems_remain_accepted(self) -> None:
        controls = [
            "theorem ok_clean (n : Nat) (h : 0 < n) : 0 < n + 1 := by omega\n",
            "theorem ok_guarded_div (n : Nat) (h : n ≠ 0) : 1 / n = 1 / n := rfl\n",
            "theorem ok_forall_clean : ∀ (n : Nat) (h : 0 < n), 1 / n = 1 / n := by intro _ _; rfl\n",
            "@[simp]theorem ok_attr_clean (n : Nat) (h : 0 < n) : 0 < n + 1 := by omega\n",
        ]
        for src in controls:
            rep = audit_g61_dbm_source(src)
            self.assertEqual(rep["verdict"], "ACCEPT", msg=f"False positive on: {src!r} -> {rep['findings']}")
            self.assertEqual(rep["decl_count"], 1)

    def test_static_kural3_spdx_and_zero_raw_assert(self) -> None:
        txt = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"))
        self.assertEqual(txt.count(chr(36)), 0)
        raw_asserts = sum(1 for n in ast.walk(ast.parse(txt)) if isinstance(n, ast.Assert))
        self.assertEqual(raw_asserts, 0)


if __name__ == "__main__":
    unittest.main()
