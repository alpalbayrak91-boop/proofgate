"""STRAT-EDA9DDDA1D: Unified Lean 4 Statement Faithfulness Verifier (stdlib-only, -O safe)."""
import math
import unittest


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(math.isqrt(n)) + 1):
        if n % d == 0:
            return False
    return True


class TestStratEda9ddda1dUnifiedAudit(unittest.TestCase):
    def test_sf062_dyadic_pole_collapse_and_numerical_telescoping(self) -> None:
        # Witness x = pi / 2 (num=1, den=2): not in S_0 (no int k with 1 = 2k), but in S_1 (k=1).
        for k in range(-50, 51):
            self.assertNotEqual(1 * (2 ** 0), k * 2)
        self.assertEqual(1 * (2 ** 1), 1 * 2)

        # Regular point x = pi / 7 satisfies telescoping sum for n = 1..6
        x = math.pi / 7.0
        for n in range(1, 7):
            lhs = sum(1.0 / math.sin((2 ** i) * x) for i in range(1, n + 1))
            rhs = 1.0 / math.tan(x) - 1.0 / math.tan((2 ** n) * x)
            self.assertLess(abs(lhs - rhs), 1e-12)

    def test_sf075_positive_solutions_and_dropped_positivity_counterexamples(self) -> None:
        pos_sols = []
        for a in range(4, 40):
            for b in range(3, a):
                for c in range(2, b):
                    for d in range(1, c):
                        lhs = a * c + b * d
                        rhs = (b + d + a - c) * (b + d - a + c)
                        if lhs == rhs:
                            self.assertEqual(a * a - a * c + c * c, b * b + b * d + d * d)
                            target = a * b + c * d
                            self.assertGreaterEqual(target, 14)
                            self.assertFalse(is_prime(target))
                            pos_sols.append((a, b, c, d, target))
        self.assertEqual(len(pos_sols), 114)
        self.assertIn((11, 9, 5, 1, 104), pos_sols)
        # Witness that Nat left-associative subtraction (b + d - a) + c truncates for (11,9,5,1)
        self.assertLess(9 + 1, 11)

        # Dropping positivity h0 on Z yields prime counterexamples
        a, b, c, d = 3, 2, 1, -3
        self.assertTrue(d < c < b < a)
        self.assertEqual(a * c + b * d, (b + d + a - c) * (b + d - a + c))
        self.assertTrue(is_prime(a * b + c * d))

        a2, b2, c2, d2 = 2, 1, -1, -3
        self.assertTrue(d2 < c2 < b2 < a2)
        self.assertEqual(a2 * c2 + b2 * d2, (b2 + d2 + a2 - c2) * (b2 + d2 - a2 + c2))
        self.assertTrue(is_prime(a2 * b2 + c2 * d2))

    def test_sf063_constant_mutation_counterexamples_and_universal_fix(self) -> None:
        ce_count = 0
        total_sols = 0
        for x in range(-20, 21):
            for y in range(x, 21):
                for z in range(y, 21):
                    q = (x - y) ** 2 + (y - z) ** 2 + (z - x) ** 2
                    if q == x * y * z:
                        total_sols += 1
                        s3 = x ** 3 + y ** 3 + z ** 3
                        d6 = x + y + z + 6
                        d3 = x + y + z + 3
                        self.assertEqual(s3 % d6, 0)
                        if d3 == 0 or s3 % d3 != 0:
                            ce_count += 1
        self.assertEqual(total_sols, 10)
        self.assertEqual(ce_count, 6)
        # Minimal positive witness (1, 1, 2)
        self.assertEqual((1 - 1) ** 2 + (1 - 2) ** 2 + (2 - 1) ** 2, 1 * 1 * 2)
        self.assertEqual((1 ** 3 + 1 ** 3 + 2 ** 3) % (1 + 1 + 2 + 6), 0)
        self.assertEqual((1 ** 3 + 1 ** 3 + 2 ** 3) % (1 + 1 + 2 + 3), 3)

    def test_sf074_faithful_sum_and_sf053_offbyone_refutation(self) -> None:
        for n in range(0, 200):
            s_range = sum(2 * k + 3 for k in range(n))
            s_icc1 = sum(2 * i + 1 for i in range(1, n + 1))
            rhs = (n + 1) ** 2 - 1
            self.assertEqual(s_range, rhs)
            self.assertEqual(s_icc1, rhs)
            # sf-053 off-by-one twin: Finset.range (n + 1)
            s_sf053 = sum(2 * k + 3 for k in range(n + 1))
            self.assertEqual(s_sf053 - rhs, 2 * n + 3)
            self.assertNotEqual(s_sf053, rhs)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestStratEda9ddda1dUnifiedAudit)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
