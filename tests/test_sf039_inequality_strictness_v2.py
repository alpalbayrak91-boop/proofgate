#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""
Regression and algebraic soundness test suite for FLEX-202612211253-C456CD (sf-039):
  1. Verifies MIT SPDX headers, zero chr(36) (KURAL-3), and zero ast.Assert.
  2. Verifies backward compatibility with the 18-case STRAT-B87073E732 benchmark
     (TP=9, TN=9, FP=0, FN=0, F1=1.0).
  3. Verifies full 38-case v2 benchmark closing sf-039 NL-to-Lean inequality
     strictness (`<=` formalized as `<`) and unswapped direction reversals while
     preserving 0% false rejections across commuted operands, expanded polynomials,
     hypothesis domain inequalities, discrete Nat/Int +1 shifts, and refutations.
  4. Verifies automatic `suggested_patch` repair (`UNFAITHFUL -> FAITHFUL`) and
     independent exhaustive algebraic identity `(a^2 + c^2 + 4*(1+c)) - 2*a*(2+c) == (a-c-2)^2`.
"""

from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from proofgate.sf_connective_finset_fidelity_gate import (
    audit_nl_to_lean_statement_fidelity,
    run_sf_connective_finset_benchmark,
    run_sf_strictness_and_full_v2_benchmark,
)

GATE_PY = ROOT_DIR / "proofgate" / "sf_connective_finset_fidelity_gate.py"
THIS_TEST_PY = Path(__file__).resolve()


class TestSf039InequalityStrictnessV2(unittest.TestCase):
    def test_01_hygiene_spdx_zero_chr36_and_zero_assert(self) -> None:
        for py_path in (GATE_PY, THIS_TEST_PY):
            raw = py_path.read_text(encoding="utf-8")
            self.assertEqual(raw.count(chr(36)), 0, f"KURAL-3 violation in {py_path}")
            self.assertIn("SPDX-License-Identifier: MIT", "\n".join(raw.splitlines()[:10]))
            tree = ast.parse(raw, filename=str(py_path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {py_path}")

    def test_02_backward_compat_18_case_v1_benchmark(self) -> None:
        res1 = run_sf_connective_finset_benchmark()
        s1 = res1["summary"]
        self.assertEqual(s1["total"], 18)
        self.assertEqual(s1["TP_faithful_accepted"], 9)
        self.assertEqual(s1["TN_unfaithful_rejected"], 9)
        self.assertEqual(s1["FP_unfaithful_leaked"], 0)
        self.assertEqual(s1["FN_faithful_false_reject"], 0)
        self.assertEqual(s1["f1"], 1.0)

    def test_03_expanded_38_case_v2_strictness_benchmark(self) -> None:
        res2 = run_sf_strictness_and_full_v2_benchmark()
        s2 = res2["summary"]
        self.assertEqual(s2["total"], 38)
        self.assertEqual(s2["TP_faithful_accepted"], 19)
        self.assertEqual(s2["TN_unfaithful_rejected"], 19)
        self.assertEqual(s2["FP_unfaithful_leaked"], 0)
        self.assertEqual(s2["FN_faithful_false_reject"], 0)
        self.assertEqual(s2["f1"], 1.0)

    def test_04_sf039_patch_synthesis_roundtrip(self) -> None:
        nl = "For real numbers a and c, prove that 2*a*(2 + c) <= a^2 + c^2 + 4*(1 + c)."
        buggy_lt = "theorem sf_039 (a c : ℝ) : 2 * a * (2 + c) < a ^ 2 + c ^ 2 + 4 * (1 + c) := by sorry"
        r_lt = audit_nl_to_lean_statement_fidelity(nl, buggy_lt, example_id="sf-039")
        self.assertEqual(r_lt["verdict"], "UNFAITHFUL")
        self.assertTrue(
            any("NL_INEQUALITY_STRICTNESS_MISMATCH" in x for x in r_lt["reasons"]),
            str(r_lt["reasons"]),
        )
        self.assertIsNotNone(r_lt["suggested_patch"])
        r_repaired = audit_nl_to_lean_statement_fidelity(
            nl, str(r_lt["suggested_patch"]), example_id="sf-039-repaired"
        )
        self.assertEqual(r_repaired["verdict"], "FAITHFUL")

        buggy_rev = "theorem sf_039_rev (a c : ℝ) : 2 * a * (2 + c) ≥ a ^ 2 + c ^ 2 + 4 * (1 + c) := by sorry"
        r_rev = audit_nl_to_lean_statement_fidelity(nl, buggy_rev, example_id="sf-039-rev")
        self.assertEqual(r_rev["verdict"], "UNFAITHFUL")
        self.assertTrue(
            any("NL_INEQUALITY_DIRECTION_REVERSED" in x for x in r_rev["reasons"]),
            str(r_rev["reasons"]),
        )
        self.assertIsNotNone(r_rev["suggested_patch"])
        r_rev_fixed = audit_nl_to_lean_statement_fidelity(
            nl, str(r_rev["suggested_patch"]), example_id="sf-039-rev-fixed"
        )
        self.assertEqual(r_rev_fixed["verdict"], "FAITHFUL")

    def test_05_independent_sf039_equality_locus_grid_audit(self) -> None:
        eq_locus_hits = 0
        for a in range(-100, 101):
            for c in range(-100, 101):
                lhs = 2 * a * (2 + c)
                rhs = a * a + c * c + 4 * (1 + c)
                diff = rhs - lhs
                sq = (a - c - 2) * (a - c - 2)
                self.assertEqual(diff, sq)
                self.assertGreaterEqual(rhs, lhs)
                if a == c + 2:
                    eq_locus_hits += 1
                    self.assertFalse(lhs < rhs)
                    self.assertEqual(lhs, rhs)
                else:
                    self.assertTrue(lhs < rhs)
        self.assertEqual(eq_locus_hits, 199)


    def test_06_leading_qualifier_and_comma_clause_regression(self) -> None:
        # (a) Leading 'for all x > 0,' after 'Show that': strict NL weakened to >= must be UNFAITHFUL
        nl_strict = "Show that for all x > 0, x + 1/x > 1."
        lean_weak = "theorem t3 (x : ℝ) (hx : x > 0) : x + 1 / x ≥ 1 := by sorry"
        r_weak = audit_nl_to_lean_statement_fidelity(nl_strict, lean_weak, example_id="sf039-lead-weak")
        self.assertEqual(r_weak["verdict"], "UNFAITHFUL")
        self.assertTrue(
            any("NL_INEQUALITY_STRICTNESS_MISMATCH" in x for x in r_weak["reasons"]),
            str(r_weak["reasons"]),
        )
        self.assertIsNotNone(r_weak["suggested_patch"])

        # (b) Same leading 'for all x > 0,' with faithful strict goal > must be FAITHFUL
        lean_strict = "theorem t3_ok (x : ℝ) (hx : x > 0) : x + 1 / x > 1 := by sorry"
        r_ok = audit_nl_to_lean_statement_fidelity(nl_strict, lean_strict, example_id="sf039-lead-ok")
        self.assertEqual(r_ok["verdict"], "FAITHFUL")

        # (c) Weak NL strengthened to > with leading 'for all x > 0,' must be UNFAITHFUL
        nl_weak = "Show that for all x > 0, x + 1/x >= 1."
        r_str = audit_nl_to_lean_statement_fidelity(nl_weak, lean_strict, example_id="sf039-lead-str")
        self.assertEqual(r_str["verdict"], "UNFAITHFUL")

        # (d) Trailing 'for all' forms must have zero regression
        nl_trail1 = "Show that x^2 >= 0 for all real x."
        nl_trail2 = "Show that x^2 >= 0, for all x > 0."
        lean_sq_ok = "theorem t_sq_ok (x : ℝ) (hx : x > 0) : x ^ 2 ≥ 0 := by sorry"
        lean_sq_bad = "theorem t_sq_bad (x : ℝ) (hx : x > 0) : x ^ 2 > 0 := by sorry"
        self.assertEqual(
            audit_nl_to_lean_statement_fidelity(nl_trail1, lean_sq_ok, example_id="sf039-trail1-ok")["verdict"],
            "FAITHFUL",
        )
        self.assertEqual(
            audit_nl_to_lean_statement_fidelity(nl_trail1, lean_sq_bad, example_id="sf039-trail1-bad")["verdict"],
            "UNFAITHFUL",
        )
        self.assertEqual(
            audit_nl_to_lean_statement_fidelity(nl_trail2, lean_sq_ok, example_id="sf039-trail2-ok")["verdict"],
            "FAITHFUL",
        )
        self.assertEqual(
            audit_nl_to_lean_statement_fidelity(nl_trail2, lean_sq_bad, example_id="sf039-trail2-bad")["verdict"],
            "UNFAITHFUL",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
