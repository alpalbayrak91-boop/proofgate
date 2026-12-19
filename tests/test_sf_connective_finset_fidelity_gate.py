#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""
Unit and regression test suite for STRAT-B87073E732 (2026-12-19):
  1. Verifies physical Lean 4 modules (Mathlib + Pure-Init Zero-Choice), zero sorry,
     zero custom axiom, zero native_decide, MIT SPDX headers, and KURAL-3 (0 chr(36)).
  2. Reproduces the two empirical blind spots in baseline statement-fidelity guards
     (sf-053 Finset.range (n+1) off-by-one leak & sf-019 contradictory conjunction leak)
     and verifies 100% closure (18/18, TP=9, TN=9, FP=0, FN=0) in
     proofgate/sf_connective_finset_fidelity_gate.py.
  3. Runs independent 20,001-integer and 5,001-natural algebraic/numerical verification
     under both standard unittest and `python3 -O` (zero ast.Assert).
"""

from __future__ import annotations

import ast
import re
import sys
import unittest
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from proofgate.sf_connective_finset_fidelity_gate import (
    _standalone_evaluate_base_proof_guard,
    audit_nl_to_lean_statement_fidelity,
    evaluate_baseline_unhardened_guard,
    evaluate_hardened_statement_guard,
    run_sf_connective_finset_benchmark,
    strip_lean_comments_and_strings,
)

_LEAN_DIR = (
    ROOT_DIR / "lean"
    if (ROOT_DIR / "lean" / "Sf019Sf074MathlibFaithful.lean").is_file()
    else ROOT_DIR / "konu4_lean_fidelity_strat_b87073e732_20261219"
)
MATHLIB_LEAN = _LEAN_DIR / "Sf019Sf074MathlibFaithful.lean"
PUREINIT_LEAN = _LEAN_DIR / "Sf019Sf074PureInitZeroChoice.lean"
GATE_PY = ROOT_DIR / "proofgate" / "sf_connective_finset_fidelity_gate.py"
THIS_TEST_PY = Path(__file__).resolve()


class TestStratB87073E732Fidelity(unittest.TestCase):
    def test_01_hygiene_zero_chr36_zero_assert_spdx_and_zero_sorry(self) -> None:
        for py_path in (GATE_PY, THIS_TEST_PY):
            raw = py_path.read_text(encoding="utf-8")
            self.assertEqual(raw.count(chr(36)), 0, f"KURAL-3 violation in {py_path}")
            self.assertIn("SPDX-License-Identifier: MIT", "\n".join(raw.splitlines()[:10]))
            tree = ast.parse(raw, filename=str(py_path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {py_path}")

        for lean_path in (MATHLIB_LEAN, PUREINIT_LEAN):
            self.assertTrue(lean_path.is_file(), f"Missing Lean file: {lean_path}")
            raw_lean = lean_path.read_text(encoding="utf-8")
            self.assertEqual(raw_lean.count(chr(36)), 0, f"KURAL-3 violation in {lean_path}")
            self.assertIn("SPDX-License-Identifier: MIT", "\n".join(raw_lean.splitlines()[:10]))
            cleaned = strip_lean_comments_and_strings(raw_lean)
            self.assertIsNone(re.search(r"\b(?:sorry|admit|native_decide)\b", cleaned))
            self.assertIsNone(re.search(r"(?:^|\n)\s*(?:private\s+|protected\s+)?axiom\s+", cleaned))

    def test_02_baseline_blindspots_reproduced_and_closed(self) -> None:
        sf074_spec = (
            "theorem claim (n : ℕ) : ↑(∑ k ∈ Finset.range n, (2 * k + 3)) = "
            "↑(n + 1) ^ 2 - (1 : ℤ) := by rfl"
        )
        sf053_offbyone = (
            "theorem claim (n : ℕ) : ↑(∑ k ∈ Finset.range (n + 1), (2 * k + 3)) = "
            "↑(n + 1) ^ 2 - (1 : ℤ) := by rfl"
        )
        sf019_contradiction = (
            "theorem claim (a : ℤ) : a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1 := by rfl"
        )

        for base_fn in (evaluate_baseline_unhardened_guard, _standalone_evaluate_base_proof_guard):
            leak_053 = base_fn(sf074_spec, sf053_offbyone, [])
            self.assertTrue(bool(leak_053["passed"]), "Expected baseline Finset off-by-one blind spot")
            leak_019 = base_fn(sf019_contradiction, sf019_contradiction, [])
            self.assertTrue(bool(leak_019["passed"]), "Expected baseline self-contradiction blind spot")

        closed_053 = evaluate_hardened_statement_guard(sf074_spec, sf053_offbyone, [])
        self.assertFalse(bool(closed_053["passed"]))
        self.assertTrue(
            any("FINSET_TERM_COUNT_OFF_BY_ONE" in r for r in closed_053["reasons"]),
            str(closed_053["reasons"]),
        )

        closed_019 = evaluate_hardened_statement_guard(sf019_contradiction, sf019_contradiction, [])
        self.assertFalse(bool(closed_019["passed"]))
        self.assertTrue(
            any("CONTRADICTORY_CONCLUSION_CONJUNCTION" in r for r in closed_019["reasons"]),
            str(closed_019["reasons"]),
        )

    def test_03_18_case_connective_and_finset_benchmark_perfect_f1(self) -> None:
        bench = run_sf_connective_finset_benchmark()
        s = bench["summary"]
        self.assertEqual(s["total"], 18)
        self.assertEqual(s["TP_faithful_accepted"], 9)
        self.assertEqual(s["TN_unfaithful_rejected"], 9)
        self.assertEqual(s["FP_unfaithful_leaked"], 0)
        self.assertEqual(s["FN_faithful_false_reject"], 0)
        self.assertEqual(s["f1"], 1.0)

    def test_04_nl_to_lean_patch_synthesis_for_sf019_and_sf053(self) -> None:
        nl_019 = (
            "Show that the square of any integer must either be a multiple of 3 "
            "or have a remainder of 1 when divided by 3."
        )
        decl_019 = "theorem claim (a : ℤ) : a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1 := by sorry"
        r019 = audit_nl_to_lean_statement_fidelity(nl_019, decl_019, example_id="sf-019")
        self.assertEqual(r019["verdict"], "UNFAITHFUL")
        self.assertIsNotNone(r019["suggested_patch"])
        r019_fixed = audit_nl_to_lean_statement_fidelity(
            nl_019, str(r019["suggested_patch"]), example_id="sf-019-patched"
        )
        self.assertEqual(r019_fixed["verdict"], "FAITHFUL")

        nl_074 = "Show that the sum of the first n terms of the sequence 3, 5, 7, 9, ... is (n + 1)^2 - 1."
        decl_053 = (
            "theorem claim (n : ℕ) : ↑(∑ k ∈ Finset.range (n + 1), (2 * k + 3)) = "
            "↑(n + 1) ^ 2 - (1 : ℤ) := by sorry"
        )
        r053 = audit_nl_to_lean_statement_fidelity(nl_074, decl_053, example_id="sf-053")
        self.assertEqual(r053["verdict"], "UNFAITHFUL")
        self.assertIsNotNone(r053["suggested_patch"])
        r053_fixed = audit_nl_to_lean_statement_fidelity(
            nl_074, str(r053["suggested_patch"]), example_id="sf-074"
        )
        self.assertEqual(r053_fixed["verdict"], "FAITHFUL")

    def test_05_independent_numerical_and_algebraic_verification(self) -> None:
        self.assertEqual((5 * 5) % 3, 1)
        rem_counts = {0: 0, 1: 0, 2: 0}
        for a in range(-10000, 10001):
            r = (a * a) % 3
            rem_counts[r] += 1
            self.assertFalse(r == 0 and r == 1)
            self.assertTrue(r == 0 or r == 1)
        self.assertEqual(rem_counts[0], 6667)
        self.assertEqual(rem_counts[1], 13334)
        self.assertEqual(rem_counts[2], 0)

        running_range_n = 0
        running_icc_1_n = 0
        running_unshifted = 0
        for n in range(0, 5001):
            rhs = (n + 1) * (n + 1) - 1
            self.assertEqual(running_range_n, rhs)
            self.assertEqual(running_icc_1_n, rhs)
            sf053_val = running_range_n + (2 * n + 3)
            self.assertEqual(sf053_val, (n + 2) * (n + 2) - 1)
            self.assertNotEqual(sf053_val, rhs)
            if n >= 1:
                self.assertEqual(running_unshifted, n * n)
                self.assertNotEqual(running_unshifted, rhs)
            running_range_n += 2 * n + 3
            running_icc_1_n += 2 * (n + 1) + 1
            running_unshifted += 2 * n + 1


if __name__ == "__main__":
    unittest.main(verbosity=2)
