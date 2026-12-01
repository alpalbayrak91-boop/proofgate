# SPDX-License-Identifier: MIT
"""Unit tests for proofgate.epistemic_ebh_gate (2-point convex mixture + 3-valued epistemic e-BH)."""

from __future__ import annotations

import hashlib
import pathlib
import sys
import unittest
from fractions import Fraction

_PG_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(_PG_ROOT) not in sys.path:
    sys.path.insert(0, str(_PG_ROOT))

from proofgate.epistemic_ebh_gate import (
    CandidatePortfolioInput,
    EpistemicClaim,
    convex_mixture_evalue,
    evaluate_portfolio_epistemic_ebh,
)


class TestProofGateEpistemicEbhGate(unittest.TestCase):
    def test_01_convex_mixture_exact_null_expectation(self) -> None:
        p0 = Fraction(1, 2)
        prob = Fraction(1, 2**6)
        exp_sum = sum(
            prob * convex_mixture_evalue([bool((m >> i) & 1) for i in range(6)], p0=p0)
            for m in range(64)
        )
        self.assertEqual(exp_sum, Fraction(1, 1))

    def test_02_epistemic_ebh_admits_kabul_and_blocks_conflict_and_incomplete(self) -> None:
        h1 = hashlib.sha256(b"a").hexdigest()
        h2 = hashlib.sha256(b"b").hexdigest()
        strong_passes = tuple([True] * 18)
        c_ok = CandidatePortfolioInput(
            "cand_ok",
            (
                EpistemicClaim("c", "cand_ok", "SUPPORT", True, h1),
                EpistemicClaim("n", "cand_ok", "SUPPORT", True, h2),
            ),
            strong_passes,
        )
        c_conf = CandidatePortfolioInput(
            "cand_conflict",
            (
                EpistemicClaim("c", "cand_conflict", "SUPPORT", True, h1),
                EpistemicClaim("n", "cand_conflict", "REFUTE", True, h2),
            ),
            strong_passes,
        )
        c_inc = CandidatePortfolioInput(
            "cand_incomplete",
            (
                EpistemicClaim("c", "cand_incomplete", "SUPPORT", True, h1),
                EpistemicClaim("n", "cand_incomplete", "SUPPORT", False, ""),
            ),
            strong_passes,
        )
        res = evaluate_portfolio_epistemic_ebh([c_ok, c_conf, c_inc])
        self.assertEqual(res["admitted"], ["cand_ok"])
        self.assertEqual(res["statuses"]["cand_conflict"], "CELISKILI")
        self.assertEqual(res["statuses"]["cand_incomplete"], "BELIRSIZ")
        raw = (_PG_ROOT / "proofgate" / "epistemic_ebh_gate.py").read_bytes()
        self.assertEqual(raw.count(36), 0)


if __name__ == "__main__":
    unittest.main()
