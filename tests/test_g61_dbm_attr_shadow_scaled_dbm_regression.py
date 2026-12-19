# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate G6.1 attribute-shadowing and scaled-DBM bypasses."""
from __future__ import annotations

import ast
import pathlib
import unittest

from proofgate.g61_dbm_hardening import audit_g61_dbm_source


class TestG61AttrShadowAndScaledDbmRegression(unittest.TestCase):
    def test_a1_scoped_prefix_before_attribute_detected_and_rejected(self) -> None:
        src = "scoped @[simp] theorem bad_scoped (n m : Nat) : n - m + 1 = n := rfl\n"
        res = audit_g61_dbm_source(src)
        self.assertEqual(res["decl_count"], 1)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("REJECT_G61_NatInfixSubGuardV2", res["violations"])

    def test_a2_multiline_exists_shadows_section_log_guard(self) -> None:
        src = (
            "section S\n"
            "variable (x : Real) (hx : 0 < x)\n"
            "theorem bad_ex : ∃ (x : Real)\n"
            "  (y : Real), Real.log x = y := by sorry\n"
            "end S\n"
        )
        res = audit_g61_dbm_source(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("REJECT_G61_RealLogStrictPosGuardV6", res["violations"])

    def test_a3_fun_default_arg_binder_shadows_section_log_guard(self) -> None:
        src = (
            "section S\n"
            "variable (x : Real) (hx : 0 < x)\n"
            "theorem bad_fun : (fun (a : Nat := 0) (x : Real) => Real.log x) = id := by sorry\n"
            "end S\n"
        )
        res = audit_g61_dbm_source(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("REJECT_G61_RealLogStrictPosGuardV6", res["violations"])

    def test_a4_let_rec_shadows_section_log_guard(self) -> None:
        src = (
            "section S\n"
            "variable (x : Real) (hx : 0 < x)\n"
            "def bad_letrec : Real := let rec x := Real.log x; x\n"
            "end S\n"
        )
        res = audit_g61_dbm_source(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("REJECT_G61_RealLogStrictPosGuardV6", res["violations"])

    def test_b1_dbm_repeated_nat_var_strict_negative_rejected(self) -> None:
        src = "theorem bad_double_nat (n : Nat) (h : n + n < 0) : False := by omega\n"
        res = audit_g61_dbm_source(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("REJECT_G61_ExactIntFractionDBMVacuityGuardV2", res["violations"])

    def test_b2_dbm_scalar_mul_int_parity_unsat_rejected(self) -> None:
        src = "theorem bad_mul_int (x : Int) (h1 : 2 * x <= 1) (h2 : 1 <= 2 * x) : False := by omega\n"
        res = audit_g61_dbm_source(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("REJECT_G61_ExactIntFractionDBMVacuityGuardV2", res["violations"])

    def test_b3_dbm_repeated_int_sum_parity_unsat_rejected(self) -> None:
        src = "theorem bad_parity_int (x : Int) (h1 : x + x <= 1) (h2 : 1 <= x + x) : False := by omega\n"
        res = audit_g61_dbm_source(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("REJECT_G61_ExactIntFractionDBMVacuityGuardV2", res["violations"])

    def test_b4_dbm_scaled_difference_cycle_rejected(self) -> None:
        src = "theorem bad_scaled_diff (x y : Int) (h1 : 2 * x <= 2 * y) (h2 : y < x) : False := by omega\n"
        res = audit_g61_dbm_source(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("REJECT_G61_ExactIntFractionDBMVacuityGuardV2", res["violations"])

    def test_positive_sound_controls_accept(self) -> None:
        sound_cases = (
            "scoped @[simp] theorem ok_scoped (n m : Nat) (h : m <= n) : n - m + 1 = n - m + 1 := rfl\n",
            "theorem ok_scaled_sat (x : Int) (h1 : 2 * x <= 2) (h2 : 1 <= 2 * x) : x + 0 = x := by simp\n",
            "theorem ok_real_half (x : Real) (h1 : 2 * x <= 1) (h2 : 1 <= 2 * x) : x + 0 = x := by simp\n",
        )
        for src in sound_cases:
            with self.subTest(src=src.strip()):
                res = audit_g61_dbm_source(src)
                self.assertEqual(res["decl_count"], 1)
                self.assertEqual(res["verdict"], "ACCEPT")
                self.assertEqual(res["violations"], [])

    def test_static_kural3_spdx_and_zero_raw_assert(self) -> None:
        txt = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"))
        self.assertEqual(txt.count(chr(36)), 0)
        raw_asserts = sum(1 for n in ast.walk(ast.parse(txt)) if isinstance(n, ast.Assert))
        self.assertEqual(raw_asserts, 0)


if __name__ == "__main__":
    unittest.main()
