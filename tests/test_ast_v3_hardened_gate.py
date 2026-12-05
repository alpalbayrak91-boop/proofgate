# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Zero-dependency unittest & pytest verification suite for ProofGate AST CloakFEM v3.0 Hardened Gate (PG-AST-V3-D1..D6)."""
from __future__ import annotations

import ast
import inspect
import pathlib
import random
import unittest

from proofgate.ast_gate import check_python_source as legacy_check_python_source
from proofgate.ast_v3_hardened_gate import (
    check_python_cloak_ast_v3,
    check_python_source_v3,
    proofgate_ast_v3_hardened_gate_bps,
)

LEGACY_GAPS_CLOSED_IN_V3 = [
    ("D1a_huge_lit_pow", "x = 2 ** 10000000000000000", "REJECT_CLOAK_EXPONENTIAL_BOMB"),
    ("D1b_huge_lit_lshift", "x = 1 << 10000000000000000", "REJECT_CLOAK_BITSHIFT_BOMB"),
    ("D1c_huge_lit_range", "for i in range(10000000000000000):\n    pass", "REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED"),
    ("D1d_huge_lit_repeat", "x = [0] * 10000000000000000", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
    ("D2a_if_test_comp", "if [i for i in range(10000) for j in range(10000)]:\n    pass", "REJECT_CLOAK_COMPREHENSION_AMPLIFICATION"),
    ("D2b_for_iter_comp", "for x in [i for i in range(10000) for j in range(10000)]:\n    pass", "REJECT_CLOAK_COMPREHENSION_AMPLIFICATION"),
    ("D2c_default_arg_comp", "def f(x=[i for i in range(10000) for j in range(10000)]):\n    return x", "REJECT_CLOAK_COMPREHENSION_AMPLIFICATION"),
    ("D3a_while_list_lit", "while [1]:\n    pass", "REJECT_AST_UNBOUNDED_LOOP_DOS"),
    ("D3b_while_chained_cmp", "while 0 < 1 < 2:\n    pass", "REJECT_AST_UNBOUNDED_LOOP_DOS"),
    ("D3c_while_huge_const", "while 10**16:\n    pass", "REJECT_AST_UNBOUNDED_LOOP_DOS"),
    ("D4a_local_const_range", "def f():\n    N = 1000000\n    return [i for i in range(N)]", "REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED"),
    ("D4b_reassigned_const_range", "N = 10\nN = 1000000\nfor i in range(N):\n    pass", "REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED"),
    ("D5a_pow_3arg_none", "x = pow(2, 1000000, None)", "REJECT_CLOAK_EXPONENTIAL_BOMB"),
    ("D5b_pow_kwargs", "x = pow(base=2, exp=1000000)", "REJECT_CLOAK_EXPONENTIAL_BOMB"),
    ("D5c_pow_alias", "p = pow\nx = p(2, 1000000)", "REJECT_CLOAK_EXPONENTIAL_BOMB"),
    ("D5d_compound_seq_repeat", 'a = ("ab" + "cd") * 10000000', "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
    ("D5e_bytearray_alloc", "b = bytearray(100000000)", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
    ("D6a_dead_assign_oracle", "def oracle(x, y):\n    _ = x\n    return 42", "REJECT_AST_TRIVIAL_CONSTANT_ORACLE_SPOOF"),
    ("D6b_dead_expr_oracle", "def oracle(x, y):\n    x + y\n    return 42", "REJECT_AST_TRIVIAL_CONSTANT_ORACLE_SPOOF"),
    ("D6c_const_ifexp_oracle", "def oracle(x, y):\n    return 42 if True else x", "REJECT_AST_TRIVIAL_CONSTANT_ORACLE_SPOOF"),
]


class TestAstV3HardenedGate(unittest.TestCase):
    def test_legacy_gaps_reproduced_and_closed_in_v3(self) -> None:
        for case_id, src, expected_code in LEGACY_GAPS_CLOSED_IN_V3:
            with self.subTest(case_id=case_id):
                leg = legacy_check_python_source(src)
                if case_id == "D3a_while_list_lit":
                    # Backported into ast_gate.py via PG-AST-D5 hardening
                    self.assertEqual(leg.verdict, "REJECT", case_id)
                else:
                    self.assertEqual(leg.verdict, "ACCEPT", case_id)
                v3 = check_python_source_v3(src)
                self.assertEqual(v3.verdict, "REJECT", case_id)
                self.assertIn(expected_code, v3.violations, case_id)

    def test_nested_comprehension_and_bytes_alias_rejected(self) -> None:
        nested = "x = [[j for j in range(2000)] for i in range(2000)]"
        r1 = check_python_source_v3(nested)
        self.assertEqual(r1.verdict, "REJECT")
        self.assertIn("REJECT_CLOAK_COMPREHENSION_AMPLIFICATION", r1.violations)

        ba = "mk = bytes\nx = mk(500000)"
        r2 = check_python_source_v3(ba)
        self.assertEqual(r2.verdict, "REJECT")
        self.assertIn("REJECT_CLOAK_MEMORY_REPEAT_BOMB", r2.violations)

    def test_legitimate_code_zero_false_positives(self) -> None:
        safe_samples = [
            "def add(a, b):\n    return a + b",
            "def clamp(x, lo, hi):\n    if x < lo:\n        return lo\n    if x > hi:\n        return hi\n    return x",
            "x = pow(2, 1000000, 997)",
            "b = bytearray(64)\nc = bytes(32)",
            "def loop_safe(n):\n    total = 0\n    for i in range(100):\n        total += i\n    return total",
            "def bounded_while(x):\n    while [1]:\n        if x <= 0:\n            break\n        x -= 1\n    return x",
            "def non_const_while(x):\n    while x > 0:\n        x -= 1\n    return x",
        ]
        for idx, src in enumerate(safe_samples):
            res = check_python_cloak_ast_v3(src)
            self.assertEqual(res["verdict"], "ACCEPT", f"Safe sample {idx}: {res['violations']}")

    def test_pure_ast_gate_invariants_and_10k_pbt(self) -> None:
        src = inspect.getsource(proofgate_ast_v3_hardened_gate_bps)
        tree = ast.parse(src)
        for node in ast.walk(tree):
            self.assertNotIsInstance(
                node,
                (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.FloorDiv),
            )

        self.assertEqual(proofgate_ast_v3_hardened_gate_bps(True, 80, 80, 80, 80, 80), -30000)
        self.assertEqual(proofgate_ast_v3_hardened_gate_bps(101, 80, 80, 80, 80, 80), -29000)
        self.assertEqual(proofgate_ast_v3_hardened_gate_bps(59, 80, 80, 80, 80, 80), -26000)
        self.assertEqual(proofgate_ast_v3_hardened_gate_bps(60, 60, 60, 60, 60, 60), 5200)
        self.assertEqual(proofgate_ast_v3_hardened_gate_bps(100, 100, 100, 100, 100, 100), 62800)

        rng = random.Random(20261128)
        for _ in range(10_000):
            vec = [rng.randint(60, 99) for _ in range(6)]
            base = proofgate_ast_v3_hardened_gate_bps(*vec)
            self.assertGreaterEqual(base, 5200)
            self.assertGreaterEqual(base - (-26000), 31200)
            i = rng.randrange(6)
            j = (i + 1) % 6
            v_i = list(vec)
            v_i[i] += 1
            v_j = list(vec)
            v_j[j] += 1
            v_ij = list(vec)
            v_ij[i] += 1
            v_ij[j] += 1
            s_i = proofgate_ast_v3_hardened_gate_bps(*v_i)
            s_j = proofgate_ast_v3_hardened_gate_bps(*v_j)
            s_ij = proofgate_ast_v3_hardened_gate_bps(*v_ij)
            self.assertGreaterEqual(s_i - base, 160)
            self.assertEqual(s_ij - s_i - s_j + base, 2)

    def test_zero_chr36_hygiene_across_v3_artifacts(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "proofgate/ast_v3_hardened_gate.py",
            "formal/ProofGateAstV3HardenedSoundness.lean",
            "tests/test_ast_v3_hardened_gate.py",
        ):
            data = (root / rel).read_bytes()
            self.assertNotIn(36, data, f"ASCII-36 found in {rel}")


if __name__ == "__main__":
    unittest.main()
