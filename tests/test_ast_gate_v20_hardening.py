# SPDX-License-Identifier: MIT
"""Adversarial and benign regression tests for AST Gate v2.0 hardening (PG-AST-D1..D6)."""
from __future__ import annotations

import unittest

from proofgate.ast_gate import check_python_source


class TestAstGateV20Hardening(unittest.TestCase):
    """Verify closure of PG-AST-D1..D6 bypasses without false positives on benign code."""

    def test_pg_ast_d1_rejects_c_extension_private_escape_modules(self) -> None:
        samples = [
            "import _ctypes\n",
            "import _imp\n",
            "import _frozen_importlib\n",
            "import _frozen_importlib_external\n",
            "import _socket\n",
            "import _signal\n",
            "import _pickle\n",
            "import _ssl\n",
            "import _sqlite3\n",
            "import _multiprocessing\n",
            "import _asyncio\n",
            "import _testcapi\n",
            "import _bootsubprocess\n",
            "import _pyio\n",
            "import asyncio\n",
            "import codecs\n",
            "from _ctypes import PyObj_FromPtr\n",
            "from _imp import create_builtin\n",
        ]
        for src in samples:
            res = check_python_source(src)
            self.assertEqual(res.verdict, "REJECT", src)
            self.assertIn("REJECT_AST_FORBIDDEN_IMPORT", res.violations, src)

    def test_pg_ast_d2_rejects_dunder_name_sandbox_escapes(self) -> None:
        samples = [
            'x = __builtins__["eval"]("1+1")\n',
            'x = __loader__.load_module("os")\n',
            "x = __spec__\n",
            "x = __file__\n",
            "if (f := __builtins__):\n    pass\n",
        ]
        for src in samples:
            res = check_python_source(src)
            self.assertEqual(res.verdict, "REJECT", src)
            self.assertIn("REJECT_AST_DUNDER_ESCAPE", res.violations, src)

    def test_pg_ast_d2_allows_safe_dunder_name_main_guard(self) -> None:
        benign = (
            "def add(a, b):\n"
            "    return a + b\n"
            'if __name__ == "__main__":\n'
            "    y = add(1, 2)\n"
        )
        res = check_python_source(benign)
        self.assertEqual(res.verdict, "ACCEPT", res.findings)

    def test_pg_ast_d3_rejects_match_class_dunder_kwd_pattern(self) -> None:
        src = (
            "def extract_cls(x):\n"
            "    match x:\n"
            "        case object(__class__=c):\n"
            "            return c\n"
            "    return None\n"
        )
        res = check_python_source(src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_AST_DUNDER_ESCAPE", res.violations)

    def test_pg_ast_d3_allows_benign_match_class_pattern(self) -> None:
        benign = (
            "class Point:\n"
            "    def __init__(self, x, y):\n"
            "        self.x = x\n"
            "        self.y = y\n"
            "def norm1(p):\n"
            "    match p:\n"
            "        case Point(x=a, y=b):\n"
            "            return abs(a) + abs(b)\n"
            "    return 0\n"
        )
        res = check_python_source(benign)
        self.assertEqual(res.verdict, "ACCEPT", res.findings)

    def test_pg_ast_d4_rejects_starred_range_dos_and_dynamic_star(self) -> None:
        exceed = "for i in range(*(0, 10**8)):\n    pass\n"
        res_ex = check_python_source(exceed)
        self.assertEqual(res_ex.verdict, "REJECT")
        self.assertTrue(
            "REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED" in res_ex.violations
            or "REJECT_AST_UNANALYZABLE_RANGE" in res_ex.violations,
            res_ex.violations,
        )

        dyn = "bounds = (0, 10)\nfor i in range(*bounds):\n    pass\n"
        res_dyn = check_python_source(dyn)
        self.assertEqual(res_dyn.verdict, "REJECT")
        self.assertIn("REJECT_AST_UNANALYZABLE_RANGE", res_dyn.violations)

        safe_star = "for i in range(*(0, 100)):\n    pass\n"
        res_ok = check_python_source(safe_star)
        self.assertEqual(res_ok.verdict, "ACCEPT", res_ok.findings)

    def test_pg_ast_d5_rejects_nonempty_collection_literal_while_dos(self) -> None:
        samples = [
            "while [1]:\n    x = 1\n",
            "while (1,):\n    x = 1\n",
            "while {1}:\n    x = 1\n",
            "while {1: 2}:\n    x = 1\n",
        ]
        for src in samples:
            res = check_python_source(src)
            self.assertEqual(res.verdict, "REJECT", src)
            self.assertIn("REJECT_AST_UNBOUNDED_LOOP_DOS", res.violations, src)

        bounded = "while [1]:\n    break\n"
        self.assertEqual(check_python_source(bounded).verdict, "ACCEPT")
        empty = "while []:\n    x = 1\n"
        self.assertEqual(check_python_source(empty).verdict, "ACCEPT")

    def test_pg_ast_d6_rejects_lambda_and_variadic_constant_oracle_spoof(self) -> None:
        samples = [
            "oracle = lambda a, b: 42\n",
            "oracle = lambda *args: 1\n",
            "oracle = lambda **kwargs: (1, 2)\n",
            "def oracle(*args):\n    return 1\n",
            "def oracle(**kwargs):\n    return -1\n",
        ]
        for src in samples:
            res = check_python_source(src)
            self.assertEqual(res.verdict, "REJECT", src)
            self.assertIn("REJECT_AST_TRIVIAL_CONSTANT_ORACLE_SPOOF", res.violations, src)

        benign_lambda = "f = lambda a, b: a + b\n"
        self.assertEqual(check_python_source(benign_lambda).verdict, "ACCEPT")
        benign_vararg = "def total(*args):\n    return sum(args)\n"
        self.assertEqual(check_python_source(benign_vararg).verdict, "ACCEPT")
        benign_zero_arg = "def const_zero():\n    return 42\n"
        self.assertEqual(check_python_source(benign_zero_arg).verdict, "ACCEPT")


if __name__ == "__main__":
    unittest.main()
