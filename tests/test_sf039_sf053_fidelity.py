#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""
Standalone verification and unit test suite for STRAT-FB9A5D75CC (2026-12-21):
Lean 4 statement-fidelity referee decisions for sf-039 and sf-053.
Zero external dependencies; safe under `python3 -O`.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import re
import unittest

ROOT_DIR = Path(__file__).resolve().parent.parent
LEAN_PATH = ROOT_DIR / "lean" / "Sf039Sf053MathlibFaithful.lean"
THIS_PATH = Path(__file__).resolve()


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/(?!-)", "", src, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


class TestStratFB9A5D75CCFidelity(unittest.TestCase):
    def test_01_sf039_exact_identity_and_equality_line_refutation(self) -> None:
        witnesses = [
            (Fraction(2), Fraction(0), Fraction(8)),
            (Fraction(0), Fraction(-2), Fraction(0)),
            (Fraction(3), Fraction(1), Fraction(18)),
            (Fraction(-1), Fraction(-3), Fraction(2)),
            (Fraction(5, 2), Fraction(1, 2), Fraction(25, 2)),
            (Fraction(100), Fraction(98), Fraction(20000)),
        ]
        for a, c, expected in witnesses:
            lhs = 2 * a * (2 + c)
            rhs = a * a + c * c + 4 * (1 + c)
            self.assertEqual(lhs, expected)
            self.assertEqual(rhs, expected)
            self.assertEqual(rhs - lhs, (a - c - 2) ** 2)
            self.assertTrue(lhs <= rhs)
            self.assertFalse(lhs < rhs)

        grid_total = 0
        eq_hits = 0
        for ai in range(-20, 21):
            for ci in range(-20, 21):
                a = Fraction(ai, 2)
                c = Fraction(ci, 2)
                lhs = 2 * a * (2 + c)
                rhs = a * a + c * c + 4 * (1 + c)
                diff = rhs - lhs
                self.assertEqual(diff, (a - c - 2) ** 2)
                self.assertGreaterEqual(diff, 0)
                self.assertTrue(lhs <= rhs)
                if a == c + 2:
                    eq_hits += 1
                    self.assertEqual(lhs, rhs)
                    self.assertFalse(lhs < rhs)
                else:
                    self.assertTrue(lhs < rhs)
                grid_total += 1
        self.assertEqual(grid_total, 1681)
        self.assertEqual(eq_hits, 37)

    def test_02_sf053_term_count_and_offbyone_refutation(self) -> None:
        concrete = [
            (0, 0, 3, 0, 3),
            (1, 3, 8, 3, 5),
            (2, 8, 15, 8, 7),
            (3, 15, 24, 15, 9),
            (5, 35, 48, 35, 13),
        ]
        for n, exp_range_n, exp_range_n1, exp_rhs, exp_excess in concrete:
            terms_n = [2 * k + 3 for k in range(n)]
            terms_n1 = [2 * k + 3 for k in range(n + 1)]
            terms_icc = [2 * i + 1 for i in range(1, n + 1)]
            rhs = (n + 1) ** 2 - 1
            self.assertEqual(len(terms_n), n)
            self.assertEqual(len(terms_n1), n + 1)
            self.assertEqual(terms_n, terms_icc)
            self.assertEqual(sum(terms_n), exp_range_n)
            self.assertEqual(sum(terms_n1), exp_range_n1)
            self.assertEqual(rhs, exp_rhs)
            self.assertEqual(sum(terms_n1) - rhs, exp_excess)
            self.assertNotEqual(sum(terms_n1), rhs)

        running_n = 0
        for n in range(0, 5001):
            rhs = (n + 1) ** 2 - 1
            self.assertEqual(running_n, rhs)
            buggy = running_n + (2 * n + 3)
            self.assertEqual(buggy, (n + 2) ** 2 - 1)
            self.assertEqual(buggy - rhs, 2 * n + 3)
            self.assertNotEqual(buggy, rhs)
            running_n += 2 * n + 3

    def test_03_lean_and_python_hygiene(self) -> None:
        self.assertTrue(LEAN_PATH.is_file(), f"Missing Lean file: {LEAN_PATH}")
        lean_raw = LEAN_PATH.read_text(encoding="utf-8")
        self.assertEqual(lean_raw.count(chr(36)), 0)
        self.assertIn("SPDX-License-Identifier: MIT", "\n".join(lean_raw.splitlines()[:5]))
        cleaned = _strip_lean_comments(lean_raw)
        self.assertIsNone(re.search(r"\b(?:sorry|admit|native_decide)\b", cleaned))
        self.assertIsNone(re.search(r"(?:^|\n)\s*(?:private\s+|protected\s+)?axiom\s+", cleaned))

        py_raw = THIS_PATH.read_text(encoding="utf-8")
        self.assertEqual(py_raw.count(chr(36)), 0)
        tree = ast.parse(py_raw, filename=str(THIS_PATH))
        self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
