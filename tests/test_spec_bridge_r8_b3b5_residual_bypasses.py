# SPDX-License-Identifier: MIT
from __future__ import annotations

import ast
import pathlib
import unittest

from proofgate.spec_bridge_audit_gate import (
    SPEC_BRIDGE_VIOLATION_CODE,
    audit_spec_bridge,
)


R8_RESIDUAL_BYPASSES = (
    (
        "R8a_B3_named_unused_lambda_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := (fun unused => Nat.add_zero n) no_sidon_10_5
""",
    ),
    (
        "R8b_B3_and_left_angle_pair_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := And.left ⟨Nat.add_zero n, no_sidon_10_5⟩
""",
    ),
    (
        "R8c_B3_match_wildcard_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := match no_sidon_10_5 with | _ => Nat.add_zero n
""",
    ),
    (
        "R8d_B3_tuple_proj_fst_discard",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem real_thm (n : Nat) : n + 0 = n := (Nat.add_zero n, no_sidon_10_5).1
""",
    ),
    (
        "R8e_B5_trivial_bool_reduction",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by trivial
""",
    ),
    (
        "R8f_B5_decide_eq_false_reduction",
        """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := decide_eq_false (by intro h; cases h)
""",
    ),
)


class TestSpecBridgeR8B3B5ResidualBypasses(unittest.TestCase):
    def test_r8_residual_b3_b5_bypasses_rejected(self) -> None:
        for case_id, lean_src in R8_RESIDUAL_BYPASSES:
            with self.subTest(case=case_id):
                res = audit_spec_bridge(lean_src)
                self.assertEqual(res["verdict"], "REJECT", f"{case_id} bypassed gate: {res}")
                self.assertEqual(res["exit_code"], 2)
                self.assertIn(SPEC_BRIDGE_VIOLATION_CODE, res["violations"])

    def test_r8_sound_bridges_using_lambda_match_and_pair_still_accepted(self) -> None:
        sound_cases = (
            """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem aux_sound (h : hasSidonAux 10 5 = false) (n : Nat) : n + 0 = n := Nat.add_zero n
theorem real_thm (n : Nat) : n + 0 = n := (fun h => aux_sound h n) no_sidon_10_5
""",
            """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem aux_sound (h : hasSidonAux 10 5 = false) (n : Nat) : n + 0 = n := Nat.add_zero n
theorem real_thm (n : Nat) : n + 0 = n := match no_sidon_10_5 with | h => aux_sound h n
""",
            """
def hasSidonAux (n k : Nat) : Bool := false
theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide
theorem aux_sound (h : hasSidonAux 10 5 = false) (n : Nat) : n + 0 = n := Nat.add_zero n
theorem real_thm (n : Nat) : n + 0 = n := And.left ⟨aux_sound no_sidon_10_5 n, True.intro⟩
""",
        )
        for idx, src in enumerate(sound_cases):
            with self.subTest(sound_case=idx):
                res = audit_spec_bridge(src)
                self.assertEqual(res["verdict"], "ACCEPT", f"sound case {idx} falsely rejected: {res}")
                self.assertEqual(res["exit_code"], 0)

    def test_static_kural3_and_zero_raw_assert(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in ("proofgate/spec_bridge_audit_gate.py", "tests/test_spec_bridge_r8_b3b5_residual_bypasses.py"):
            raw = (root / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, f"KURAL-3 chr(36) found in {rel}")
            tree = ast.parse(raw.decode("utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"raw assert found in {rel}")


if __name__ == "__main__":
    unittest.main()
