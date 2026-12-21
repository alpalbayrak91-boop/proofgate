#!/usr/bin/env python3
"""Independent verification suite for STRAT-CCB1818888 (pnv-003, sf-023, sf-061, sf-015, sf-076)."""

import math
import unittest
from fractions import Fraction


class TestStratCCB1818888Fidelity(unittest.TestCase):
    def test_pnv003_non_compact_counterexample(self) -> None:
        """Without [CompactSpace X], disjoint closed A={(x,0)} and B={(x,1/x): x>0} in R^2 have inf dist = 0."""
        for eps in [Fraction(1, 1), Fraction(1, 10), Fraction(1, 1000), Fraction(1, 10**6)]:
            x = max(Fraction(1, 1), Fraction(2, 1) / eps)
            a_pt = (x, Fraction(0, 1))
            b_pt = (x, Fraction(1, 1) / x)
            self.assertEqual(a_pt[1], 0)
            self.assertGreater(b_pt[0], 0)
            self.assertEqual(b_pt[0] * b_pt[1], 1)
            dist = abs(a_pt[1] - b_pt[1])
            self.assertLess(dist, eps)

    def test_sf023_amgm_including_n_zero(self) -> None:
        """n : Nat and Finset.range n include n=0 vacuously (empty prod=1, empty sum=0>=0) and match AM-GM for all n>=1."""
        self.assertEqual(math.prod([]), 1)
        self.assertGreaterEqual(sum([]), 0)
        witnesses = [
            [Fraction(1, 1)],
            [Fraction(2, 1), Fraction(1, 2)],
            [Fraction(3, 5), Fraction(5, 3)],
            [Fraction(1, 4), Fraction(2, 1), Fraction(2, 1)],
            [Fraction(1, 10), Fraction(1, 2), Fraction(4, 1), Fraction(5, 1)],
            [Fraction(2, 3), Fraction(3, 4), Fraction(4, 5), Fraction(5, 6), Fraction(3, 1)],
        ]
        for w in witnesses:
            prod = Fraction(1, 1)
            for v in w:
                self.assertGreaterEqual(v, 0)
                prod *= v
            self.assertEqual(prod, 1)
            self.assertGreaterEqual(sum(w), len(w))

    def test_sf061_complex_factorization(self) -> None:
        """(x + 7i)(x + (-7)i) == (x + 7i)(x - 7i) == x^2 + 49 over C."""
        samples = [
            0j,
            1 + 0j,
            -7 + 0j,
            7j,
            -7j,
            3 + 4j,
            -2.5 + 11.25j,
            complex(13, -19),
        ]
        for x in samples:
            lhs = x**2 + 49
            rhs_cand = (x + 7 * 1j) * (x + (-7) * 1j)
            rhs_nl = (x + 7 * 1j) * (x - 7 * 1j)
            self.assertEqual(lhs, rhs_cand)
            self.assertEqual(rhs_cand, rhs_nl)

    def test_sf015_rhs_swap_and_faithful_inequality(self) -> None:
        """Candidate swaps RHS from b/a+c/b+a/c to a/b+b/c+c/a; concrete mismatch at (1,2,4)."""
        a, b, c = Fraction(1), Fraction(2), Fraction(4)
        lhs = (a / b) ** 2 + (b / c) ** 2 + (c / a) ** 2
        rhs_nl = b / a + c / b + a / c
        rhs_cand = a / b + b / c + c / a
        self.assertEqual(lhs, Fraction(33, 2))
        self.assertEqual(rhs_nl, Fraction(17, 4))
        self.assertEqual(rhs_cand, Fraction(5, 1))
        self.assertNotEqual(rhs_nl, rhs_cand)

        mismatch_count = 0
        total = 0
        for ai in range(1, 11):
            for bi in range(1, 11):
                for ci in range(1, 11):
                    fa, fb, fc = Fraction(ai), Fraction(bi), Fraction(ci)
                    lhs_v = (fa / fb) ** 2 + (fb / fc) ** 2 + (fc / fa) ** 2
                    r_nl = fb / fa + fc / fb + fa / fc
                    r_cand = fa / fb + fb / fc + fc / fa
                    self.assertGreaterEqual(lhs_v, r_nl)
                    if r_nl != r_cand:
                        mismatch_count += 1
                    total += 1
        self.assertEqual(total, 1000)
        self.assertEqual(mismatch_count, 720)

    def test_sf076_real_cast_exact_equivalence(self) -> None:
        """Under (a*b+1) | (a^2+b^2), real division equals exact Nat.div and is a perfect square."""
        pairs = []
        for a in range(1, 501):
            for b in range(a, 501):
                num = a * a + b * b
                den = a * b + 1
                if num % den == 0:
                    q_nat = num // den
                    q_real = Fraction(num, den)
                    self.assertEqual(q_real, Fraction(q_nat, 1))
                    root = math.isqrt(q_nat)
                    self.assertEqual(root * root, q_nat)
                    pairs.append((a, b, q_nat, root))
        self.assertEqual(len(pairs), 11)


if __name__ == "__main__":
    unittest.main()
