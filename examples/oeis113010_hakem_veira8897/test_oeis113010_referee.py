#!/usr/bin/env python3
"""Independent unittest suite for BLG-OM-24E99B5B (OEIS A113010 referee audit)."""
import math
import unittest


def nat_digits_10(n: int) -> list[int]:
    if n == 0:
        return []
    out = []
    while n > 0:
        out.append(n % 10)
        n //= 10
    return out


def a_lean(n: int) -> int:
    digs = nat_digits_10(n)
    return len(digs) ** sum(digs)


def a_math(n: int) -> int:
    digs = nat_digits_10(n)
    return (1 if n == 0 else len(digs)) ** sum(digs)


def scan_candidates(max_d: int):
    cands = []
    for n in range(1, 10):
        cands.append((1, n, 1, 1 - n))
    p10_lo, p10_hi = 10, 100
    for d in range(2, max_d + 1):
        lg = math.log10(d)
        s_est = max(1, int(math.ceil((d - 1) / lg)))
        while s_est > 1 and pow(d, s_est - 1) >= p10_lo:
            s_est -= 1
        val = pow(d, s_est)
        s = s_est
        while val < p10_hi:
            if val >= p10_lo:
                s_str = str(val)
                assert len(s_str) == d
                dsum = sum(ord(ch) - 48 for ch in s_str)
                cands.append((d, s, dsum, dsum - s))
            val *= d
            s += 1
        p10_lo, p10_hi = p10_hi, p10_hi * 10
    return cands


class TestOeisA113010Referee(unittest.TestCase):
    def test_zero_convention_equivalence(self):
        for n in range(0, 200):
            self.assertEqual(a_lean(n), a_math(n))
        self.assertEqual(a_lean(0), 1)
        self.assertEqual(a_lean(1), 1)
        self.assertEqual(a_lean(32), 32)

    def test_first_24_oeis_terms(self):
        expected = [
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            2, 4, 8, 16, 32, 64, 128, 256, 512, 1024,
            4, 8, 16, 32,
        ]
        self.assertEqual([a_lean(n) for n in range(len(expected))], expected)

    def test_band_counts_and_table2_discrepancy(self):
        cands = scan_candidates(1000)
        b_1 = [c for c in cands if c[0] == 1]
        b_2 = [c for c in cands if c[0] == 2]
        b_3_100 = [c for c in cands if 3 <= c[0] <= 100]
        b_101_1000 = [c for c in cands if 101 <= c[0] <= 1000]
        self.assertEqual(len(b_1), 9)
        self.assertEqual(len(b_2), 3)
        self.assertEqual(len(b_3_100), 63)
        self.assertEqual(len(b_101_1000), 343)

        fixed = [c for c in cands if c[3] == 0]
        self.assertEqual(fixed, [(1, 1, 1, 0), (2, 5, 5, 0)])
        nonpos_d_ge_2 = [c for c in cands if c[0] >= 2 and c[3] <= 0]
        self.assertEqual(
            nonpos_d_ge_2,
            [(2, 5, 5, 0), (10, 9, 1, -8), (1000, 333, 1, -332)],
        )

        mean_3_100_all = sum(c[2] / c[1] for c in b_3_100) / len(b_3_100)
        mean_3_100_pos = sum(c[2] / c[1] for c in b_3_100 if c[3] > 0) / sum(1 for c in b_3_100 if c[3] > 0)
        self.assertAlmostEqual(mean_3_100_all, 6.3957, places=4)
        self.assertAlmostEqual(mean_3_100_pos, 6.4971, places=4)

        mean_101_1000_all = sum(c[2] / c[1] for c in b_101_1000) / len(b_101_1000)
        mean_101_1000_pos = sum(c[2] / c[1] for c in b_101_1000 if c[3] > 0) / sum(1 for c in b_101_1000 if c[3] > 0)
        self.assertAlmostEqual(mean_101_1000_all, 11.3799, places=4)
        self.assertAlmostEqual(mean_101_1000_pos, 11.4131, places=4)


if __name__ == "__main__":
    unittest.main()
