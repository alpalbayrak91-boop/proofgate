# SPDX-License-Identifier: MIT
from __future__ import annotations

import ast
import pathlib
import unittest

from proofgate.spec_bridge_audit_gate import (
    SPEC_BRIDGE_VIOLATION_CODE,
    audit_spec_bridge,
)


R9_RESIDUAL_BYPASSES = (
    (
        "R9a1_B3_postfix_and_intro_left_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := (And.intro (Nat.add_zero n) no_sidon_10_5).left
""",
    ),
    (
        "R9a2_B3_prefix_and_left_and_intro_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := And.left (And.intro (Nat.add_zero n) no_sidon_10_5)
""",
    ),
    (
        "R9a3_B3_postfix_prod_mk_fst_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := (Prod.mk (Nat.add_zero n) no_sidon_10_5).fst
""",
    ),
    (
        "R9b1_B3_paren_let_wildcard_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := (let _ := no_sidon_10_5; Nat.add_zero n)
""",
    ),
    (
        "R9b2_B3_paren_have_named_unused_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := (have h := no_sidon_10_5; Nat.add_zero n)
""",
    ),
    (
        "R9c1_B3_multiparam_wildcard_lambda_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := (fun _ _ => Nat.add_zero n) no_sidon_10_5 rfl
""",
    ),
    (
        "R9c2_B3_multiparam_named_unused_lambda_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := (fun a b => Nat.add_zero n) no_sidon_10_5 0
""",
    ),
    (
        "R9d_B5_simp_attr_bool_eq_no_body_name",
        """
@[simp]
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by simp
""",
    ),
    (
        "R9e1_B5_simp_all_bool_eq",
        """
@[simp]
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by simp_all
""",
    ),
    (
        "R9e2_B5_aesop_bool_eq",
        """
@[simp]
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by aesop
""",
    ),
    (
        "R9e3_B5_grind_bool_eq",
        """
@[simp]
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by grind
""",
    ),
    (
        "R9e4_B5_decide_cbv_bool_eq",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide_cbv
""",
    ),
    (
        "R9f_B3_inline_nested_by_have_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := by
  exact (by have _ := no_sidon_10_5; exact Nat.add_zero n)
""",
    ),
)


class TestSpecBridgeR9B3B5ResidualBypasses(unittest.TestCase):
    def test_r9_residual_b3_b5_bypasses_rejected(self) -> None:
        for case_id, lean_src in R9_RESIDUAL_BYPASSES:
            with self.subTest(case=case_id):
                res = audit_spec_bridge(lean_src)
                self.assertEqual(res["verdict"], "REJECT", f"{case_id} bypassed gate: {res}")
                self.assertEqual(res["exit_code"], 2)
                self.assertIn(SPEC_BRIDGE_VIOLATION_CODE, res["violations"])

    def test_r9_sound_bridges_still_accepted(self) -> None:
        sound_cases = (
            """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem aux_sound (h : hasSidonAux 10 5 = false) (n : Nat) : n + 0 = n := Nat.add_zero n
theorem real_thm (n : Nat) : n + 0 = n := And.left (And.intro (aux_sound no_sidon_10_5 n) True.intro)
""",
            """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem aux_sound (h : hasSidonAux 10 5 = false) (n : Nat) : n + 0 = n := Nat.add_zero n
theorem real_thm (n : Nat) : n + 0 = n := (fun h _ => aux_sound h n) no_sidon_10_5 rfl
""",
            """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem aux_sound (h : hasSidonAux 10 5 = false) (n : Nat) : n + 0 = n := Nat.add_zero n
theorem real_thm (n : Nat) : n + 0 = n := (let h := no_sidon_10_5; aux_sound h n)
""",
            """
@[simp]
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by simp
theorem aux_sound (h : hasSidonAux 10 5 = false) (n : Nat) : n + 0 = n := Nat.add_zero n
theorem real_thm (n : Nat) : n + 0 = n := aux_sound no_sidon_10_5 n
""",
        )
        for idx, src in enumerate(sound_cases):
            with self.subTest(sound_case=idx):
                res = audit_spec_bridge(src)
                self.assertEqual(res["verdict"], "ACCEPT", f"sound case {idx} falsely rejected: {res}")
                self.assertEqual(res["exit_code"], 0)

    def test_static_kural3_and_zero_raw_assert(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in ("proofgate/spec_bridge_audit_gate.py", "tests/test_spec_bridge_r9_b3b5_residual_bypasses.py"):
            raw = (root / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, f"KURAL-3 chr(36) found in {rel}")
            tree = ast.parse(raw.decode("utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"raw assert found in {rel}")


if __name__ == "__main__":
    unittest.main()
