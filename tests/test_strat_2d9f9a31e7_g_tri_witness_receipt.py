# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate STRAT-2D9F9A31E7 G_tri(L) witness and Lean receipt bundle."""

from fractions import Fraction
import json
from pathlib import Path
import unittest


REPO_ROOT = Path(__file__).resolve().parents[1]


class TestProofGateStrat2D9F9A31E7Receipt(unittest.TestCase):
    def test_receipt_schema_and_rational_orderings(self):
        receipt_path = REPO_ROOT / "veri/strat_2d9f9a31e7_g_tri_n8_fifo3_fifoK_lean_receipt.json"
        data = json.loads(receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(data["package"], "STRAT-2D9F9A31E7")
        self.assertEqual(len(data["lean_compilation_receipts"]), 3)
        # Check strict ordering of G_tri(5) FIFO_4 wrapping drop
        g5 = data["verified_rational_witnesses"]["g_tri_5_n8_fifo4_wrapping_drop"]
        h0 = Fraction(g5["H0"])
        h1 = Fraction(g5["H1"])
        h2 = Fraction(g5["H2"])
        h3 = Fraction(g5["H3"])
        h4 = Fraction(g5["H4"])
        self.assertLess(h4, h1)
        self.assertLess(h1, h2)
        self.assertEqual(h2, h3)
        self.assertLess(h3, h0)
        # Check strict triple reversal on 2-connected n=8 witness G?qadk
        w3 = data["verified_rational_witnesses"]["n8_fifo3_top_H3_gt_H1_biconnected_triple_reversal"]
        self.assertLess(Fraction(w3["H1"]), Fraction(w3["H2"]))
        self.assertLess(Fraction(w3["H2"]), Fraction(w3["H3"]))
        self.assertEqual(Fraction(w3["H3"]) - Fraction(w3["H2"]), Fraction(w3["H3_minus_H2"]))
        self.assertEqual(Fraction(w3["H3"]) - Fraction(w3["H1"]), Fraction(w3["H3_minus_H1"]))


if __name__ == "__main__":
    unittest.main()
