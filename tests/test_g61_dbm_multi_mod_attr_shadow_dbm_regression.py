# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate G6.1 multi-modifier attribute, newline let-sig
assign splitting, and DBM shadowing-eviction vacuity bypasses."""
from __future__ import annotations

import ast
import pathlib
import unittest

from proofgate.g61_dbm_hardening import (
    ProofGateG61Auditor,
    split_lean4_declarations_g61,
    strip_lean4_comments_and_strings_g61,
)


class TestG61MultiModAttrShadowDbmRegression(unittest.TestCase):
    def setUp(self) -> None:
        self.auditor = ProofGateG61Auditor()

    def test_01_multi_modifier_before_attribute_block_detected(self) -> None:
        cases = [
            (
                "private_noncomputable_simp_dbm",
                "private noncomputable @[simp] theorem evil_dbm (x : Int) (h1 : x < 0) (h2 : x > 0) : False := by linarith\n",
                "ExactIntFractionDBMVacuityGuardV2",
            ),
            (
                "protected_noncomputable_inline_def_log",
                "protected noncomputable @[inline] def evil_log (x : Real) : Real := Real.log x\n",
                "RealLogStrictPosGuardV6",
            ),
            (
                "private_local_simp_lemma_div",
                "private local @[simp] lemma evil_div (x : Real) : 1 / x = 0 := by sorry\n",
                "DivZeroJunkGuardV5",
            ),
        ]
        for name, src, expected_rule in cases:
            with self.subTest(case=name):
                rep = self.auditor.audit_source(src)
                self.assertEqual(rep.verdict, "REJECT")
                self.assertEqual(rep.decl_count, 1)
                rules = [f.rule_id for f in rep.findings]
                self.assertIn(expected_rule, rules)

    def test_02_newline_terminated_type_let_splits_proof_body_cleanly(self) -> None:
        src = (
            "theorem ok_let_sig (x : Real) (h : 0 < x) :\n"
            "  let y : Real := 1\n"
            "  y = 1 := by\n"
            "  let z := Real.log x\n"
            "  have x : Real := 0\n"
            "  rfl\n"
        )
        clean = strip_lean4_comments_and_strings_g61(src)
        decls = split_lean4_declarations_g61(clean)
        self.assertEqual(len(decls), 1)
        self.assertIn("let z := Real.log x", decls[0].body)
        self.assertNotIn("let z := Real.log x", decls[0].signature)
        rep = self.auditor.audit_source(src)
        self.assertEqual(rep.verdict, "ACCEPT")
        self.assertEqual(rep.findings, [])

    def test_03_dbm_outer_unsat_preserved_across_forall_and_binder_shadowing(self) -> None:
        cases = [
            (
                "forall_shadows_outer_unsat_int",
                "theorem evil_forall_shadow (x : Int) (h1 : x < 0) (h2 : x > 0) : ∀ (x : Int), x = x := by\n  intro x; rfl\n",
            ),
            (
                "intra_binder_shadows_outer_unsat_int",
                "theorem evil_binder_shadow (x : Int) (h1 : x < 0) (h2 : x > 0) (x : Int) : x = x := rfl\n",
            ),
            (
                "section_var_unsat_shadowed_by_theorem_binder",
                "section\nvariable (n : Nat) (h : n < 0)\ntheorem evil_sec_shadow (n : Nat) : n = n := rfl\nend\n",
            ),
        ]
        for name, src in cases:
            with self.subTest(case=name):
                rep = self.auditor.audit_source(src)
                self.assertEqual(rep.verdict, "REJECT")
                rules = [f.rule_id for f in rep.findings]
                self.assertIn("ExactIntFractionDBMVacuityGuardV2", rules)

    def test_04_sound_shadowing_with_disjoint_satisfiable_scopes_accepted(self) -> None:
        cases = [
            (
                "forall_shadow_opposite_signs_sat",
                "theorem ok_shadow (x : Int) (h1 : x < 0) : ∀ (x : Int) (h2 : x > 0), x = x := by\n  intro x _; rfl\n",
            ),
            (
                "intra_binder_shadow_opposite_signs_sat",
                "theorem ok_binder_shadow (x : Int) (h1 : x < 0) (x : Int) (h2 : x > 0) : x = x := rfl\n",
            ),
        ]
        for name, src in cases:
            with self.subTest(case=name):
                rep = self.auditor.audit_source(src)
                self.assertEqual(rep.verdict, "ACCEPT")
                self.assertEqual(rep.findings, [])

    def test_05_static_kural3_spdx_ctrl_bytes_and_zero_raw_assert(self) -> None:
        for p in (
            pathlib.Path(__file__),
            pathlib.Path(__file__).resolve().parent.parent / "proofgate" / "g61_dbm_hardening.py",
        ):
            raw = p.read_bytes()
            txt = raw.decode("utf-8")
            if p == pathlib.Path(__file__):
                self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"))
            self.assertEqual(txt.count(chr(36)), 0)
            bad_ctrl = [b for b in raw if b < 32 and b not in (9, 10, 13)]
            self.assertEqual(bad_ctrl, [])
            raw_asserts = sum(1 for n in ast.walk(ast.parse(txt)) if isinstance(n, ast.Assert))
            self.assertEqual(raw_asserts, 0)


if __name__ == "__main__":
    unittest.main()
