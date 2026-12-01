#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent verifier for three formalization bugs in yangky11/miniF2F-lean4 (MiniF2F/Valid).

Target commit: 5746b7d6c47855ce1294bed87329618ff7f1bc31
Files:
  1. MiniF2F/Valid/amc12a_2020_p13.lean
  2. MiniF2F/Valid/aime_1988_p3.lean
  3. MiniF2F/Valid/imo_1967_p3.lean
"""
import json
import math


def lean_logb(base: float, val: float) -> float:
    if val == 0.0:
        return 0.0
    return math.log(abs(val)) / math.log(base)


def c_seq(s: int) -> int:
    return s * (s + 1)


def run_all() -> dict:
    # Bug 1a: amc12a_2020_p13 Nat floor division exponents -> all 0 -> 1 = 1
    a, b, c, n = 2, 2, 2, 2
    lhs_1a = (n * (n * n ** (1 // c)) ** (1 // b)) ** (1 // a)
    rhs_1a = (n ** 25) ** (1 // 36)
    assert n != 1 and a > 1 and b > 1 and c > 1
    assert lhs_1a == 1 and rhs_1a == 1 and b != 3

    # Bug 1b: amc12a_2020_p13 residual n = 0 bug under real exponents without 0 < n
    n0 = 0.0
    lhs_1b = (n0 * (n0 * n0 ** (1.0 / c)) ** (1.0 / b)) ** (1.0 / a)
    rhs_1b = (n0 ** 25.0) ** (1.0 / 36.0)
    assert n0 >= 0.0 and n0 != 1.0 and lhs_1b == 0.0 and rhs_1b == 0.0 and b != 3

    # Bug 2: aime_1988_p3 at x = 1 (0 < 1, logb 2 0 = 0 = logb 8 0, concl 0^2 != 27)
    x = 1.0
    lhs_2 = lean_logb(2.0, lean_logb(8.0, x))
    rhs_2 = lean_logb(8.0, lean_logb(2.0, x))
    concl_2 = lean_logb(2.0, x) ** 2
    assert x > 0.0 and lhs_2 == rhs_2 == 0.0 and concl_2 == 0.0 and concl_2 != 27.0

    # Bug 3a: imo_1967_p3 operator precedence (prod c(m+i)) - c(k) at (k, m, n) = (1, 3, 2)
    k, m, n_val = 1, 3, 2
    assert k > 0 and m > 0 and n_val > 0
    assert (k + m + 1) == 5 and (n_val + 1) < (k + m + 1)
    lhs_3a = math.prod(c_seq(i) for i in range(1, n_val + 1))
    rhs_3a_parsed = math.prod(c_seq(m + i) for i in range(1, n_val + 1)) - c_seq(k)
    rhs_3a_intended = math.prod(c_seq(m + i) - c_seq(k) for i in range(1, n_val + 1))
    assert lhs_3a == 12 and rhs_3a_parsed == 598 and rhs_3a_parsed % lhs_3a == 10
    assert rhs_3a_intended == 504 and rhs_3a_intended % lhs_3a == 0

    # Bug 3b: imo_1967_p3 secondary Nat subtraction truncation at (k, m, n) = (5, 1, 2)
    k2, m2, n2 = 5, 1, 2
    assert (k2 + m2 + 1) == 7 and (n2 + 1) < (k2 + m2 + 1)
    rhs_3b_nat = math.prod(max(0, c_seq(m2 + i) - c_seq(k2)) for i in range(1, n2 + 1))
    rhs_3b_int = math.prod(c_seq(m2 + i) - c_seq(k2) for i in range(1, n2 + 1))
    assert rhs_3b_nat == 0 and rhs_3b_int == 432 and rhs_3b_int % 12 == 0

    return {
        "status": "ALL_5_CHECKS_PASSED",
        "upstream_repo": "https://github.com/yangky11/miniF2F-lean4",
        "upstream_commit": "5746b7d6c47855ce1294bed87329618ff7f1bc31",
        "bugs": {
            "amc12a_2020_p13": {
                "counterexample_nat_div": {"a": a, "b": b, "c": c, "n": n, "lhs": lhs_1a, "rhs": rhs_1a},
                "counterexample_rpow_n0": {"a": a, "b": b, "c": c, "n": n0, "lhs": lhs_1b, "rhs": rhs_1b},
            },
            "aime_1988_p3": {
                "counterexample": {"x": x, "lhs": lhs_2, "rhs": rhs_2, "concl": concl_2, "expected": 27},
            },
            "imo_1967_p3": {
                "counterexample_precedence": {
                    "k": k, "m": m, "n": n_val, "lhs": lhs_3a,
                    "rhs_parsed": rhs_3a_parsed, "rem_mod_lhs": rhs_3a_parsed % lhs_3a,
                    "rhs_intended": rhs_3a_intended,
                },
                "nat_sub_degeneracy": {
                    "k": k2, "m": m2, "n": n2,
                    "rhs_nat_truncated": rhs_3b_nat, "rhs_int_exact": rhs_3b_int,
                },
            },
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_all(), indent=2))
