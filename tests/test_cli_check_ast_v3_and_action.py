# SPDX-License-Identifier: MIT
"""Comprehensive Tests for CloakFEM AST v3.1 (D7..D10), CLI --ast-v3, GitHub Action, and CreativeDC/IaI Vendi."""
from __future__ import annotations

import ast
import contextlib
import inspect
import io
import json
import os
import pathlib
import random
import tempfile
import unittest
from unittest import mock

from proofgate.action_runner import run_from_env
from proofgate.ast_v3_hardened_gate import (
    CLOAKFEM_AST_V3_VERSION,
    audit_ast_operator_vendi_portfolio_v31,
    build_ast_v31_creativedc_iai_showcase_pool,
    check_python_source_v3,
    proofgate_cli_ast_v31_action_gate_bps,
)
from proofgate.cli import main as cli_main

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestCloakFemAstV31CliActionAndVendi(unittest.TestCase):
    def test_version_is_3_1_0(self) -> None:
        self.assertEqual(CLOAKFEM_AST_V3_VERSION, "3.2.0")

    def test_d7_d10_all_eight_live_v30_bypasses_now_rejected(self) -> None:
        exploits = [
            ("D7a", "(p := pow)(2, 1000000)\n", "REJECT_CLOAK_EXPONENTIAL_BOMB"),
            ("D7b", "x = [0] * (k := 10000000)\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D7c", "if (N := 10000000):\n    y = [i for i in range(N)]\n", "REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED"),
            ("D8a", "s = 'x'.zfill(10000000)\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D8b", "lj = b'a'.ljust\ns = lj(10000000)\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D9a", "N, M = 1000000, 1\nfor i in range(N):\n    pass\n", "REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED"),
            ("D9b", "[p, q] = [pow, range]\nx = p(2, 1000000)\n", "REJECT_CLOAK_EXPONENTIAL_BOMB"),
            ("D10", "b = (1).to_bytes(10000000, 'little')\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
        ]
        for tag, src, expected_code in exploits:
            res = check_python_source_v3(src)
            self.assertEqual(res.verdict, "REJECT", f"{tag} failed to reject")
            self.assertIn(expected_code, res.violations, f"{tag} missing {expected_code}: {res.violations}")

    def test_d8_d9_d10_keyword_swap_and_zero_false_positives(self) -> None:
        # Simultaneous swap N, M = M, N must use snapshot semantics!
        swap_safe = (
            "N, M = 1000000, 10\n"
            "N, M = M, N\n"
            "for i in range(N):\n"
            "    pass\n"
        )
        self.assertEqual(check_python_source_v3(swap_safe).verdict, "ACCEPT")

        swap_unsafe = (
            "N, M = 10, 1000000\n"
            "N, M = M, N\n"
            "for i in range(N):\n"
            "    pass\n"
        )
        self.assertEqual(check_python_source_v3(swap_unsafe).verdict, "REJECT")

        # Keyword width/length bombs on rjust/center/to_bytes
        self.assertEqual(check_python_source_v3("'x'.rjust(width=500000)").verdict, "REJECT")
        self.assertEqual(check_python_source_v3("'x'.center(width=500000)").verdict, "REJECT")
        self.assertEqual(check_python_source_v3("tb = (7).to_bytes\ntb(length=500000, byteorder='big')").verdict, "REJECT")

        # Benign bounded idioms must pass with 0 false positives
        benign = (
            "def encode_header(seq_no, label):\n"
            "    tag = label.zfill(16).ljust(32)\n"
            "    hdr = (seq_no & 65535).to_bytes(8, 'big')\n"
            "    a, b = 12, 24\n"
            "    if (limit := a + b) < 100:\n"
            "        acc = [i for i in range(limit)]\n"
            "    else:\n"
            "        acc = []\n"
            "    return tag, hdr, len(acc)\n"
        )
        res_ok = check_python_source_v3(benign)
        self.assertEqual(res_ok.verdict, "ACCEPT")
        self.assertEqual(res_ok.violations, [])

    def test_cli_check_ast_v3_and_alias_across_json_sarif_junit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            bad_py = td_path / "bad_walrus.py"
            bad_py.write_text("x = (p := pow)(2, 1000000)\n", encoding="utf-8")
            ok_py = td_path / "ok_op.py"
            ok_py.write_text("def f(x, y):\n    return (x + y).to_bytes(4, 'big')\n", encoding="utf-8")
            sarif_file = td_path / "out.sarif"

            # Legacy check-ast without --ast-v3 misses D7a, whereas --ast-v3 catches it!
            buf_v1 = io.StringIO()
            with contextlib.redirect_stdout(buf_v1):
                rc_v1 = cli_main(["check-ast", str(bad_py)])
            self.assertEqual(rc_v1, 0)

            buf_v3 = io.StringIO()
            with contextlib.redirect_stdout(buf_v3):
                rc_v3 = cli_main(["check-ast", "--ast-v3", str(bad_py), "--sarif-out", str(sarif_file)])
            self.assertEqual(rc_v3, 1)
            j_v3 = json.loads(buf_v3.getvalue())
            self.assertEqual(j_v3["verdict"], "REJECT")
            self.assertIn("REJECT_CLOAK_EXPONENTIAL_BOMB", j_v3["violations"])
            self.assertNotIn(chr(36), buf_v3.getvalue())

            # Written SARIF file must exist, parse as JSON, have PG-AST-012, and have 0 chr(36)
            sarif_raw = sarif_file.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_raw)
            sarif_obj = json.loads(sarif_raw)
            self.assertEqual(sarif_obj["runs"][0]["results"][0]["ruleId"], "PG-AST-012")

            # Direct check-ast-v3 subcommand in sarif and junit formats
            buf_sarif = io.StringIO()
            with contextlib.redirect_stdout(buf_sarif):
                rc_sarif = cli_main(["check-ast-v3", str(bad_py), "--format", "sarif"])
            self.assertEqual(rc_sarif, 1)
            self.assertNotIn(chr(36), buf_sarif.getvalue())
            self.assertEqual(json.loads(buf_sarif.getvalue())["version"], "2.1.0")

            buf_junit = io.StringIO()
            with contextlib.redirect_stdout(buf_junit):
                rc_ok = cli_main(["check-ast-v3", str(ok_py), "--format", "junit"])
            self.assertEqual(rc_ok, 0)
            self.assertIn("ProofGate.ASTGateV3", buf_junit.getvalue())

            # Adversarial demo flag returns exit 1
            buf_adv = io.StringIO()
            with contextlib.redirect_stdout(buf_adv):
                rc_adv = cli_main(["check-ast", "--ast-v3", "--adversarial-demo"])
            self.assertEqual(rc_adv, 1)
            adv_obj = json.loads(buf_adv.getvalue())
            self.assertIn("REJECT_CLOAK_MEMORY_REPEAT_BOMB", adv_obj["violations"])

    def test_cli_vendi_pool_audit_accept_and_reject(self) -> None:
        pool = build_ast_v31_creativedc_iai_showcase_pool()
        rep = audit_ast_operator_vendi_portfolio_v31(pool, min_qvs2=3.0)
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertEqual(rep["safe_count"], 8)
        self.assertGreaterEqual(rep["qvs2"], 3.0)
        self.assertGreater(rep["vs2"], rep["raw_envelope_vs2"])
        self.assertGreater(rep["envelope_pruning_gain_vs2"], 1.0)
        self.assertEqual(rep["flagged_clones"], [])

        # Clone injection must trigger REJECT_AST_VENDI_DYADIC_CLONE
        cloned_pool = list(pool) + [{"id": "op_clone", "source": pool[0]["source"]}]
        rep_clone = audit_ast_operator_vendi_portfolio_v31(cloned_pool, min_qvs2=3.0)
        self.assertEqual(rep_clone["verdict"], "REJECT")
        self.assertIn("REJECT_AST_VENDI_DYADIC_CLONE", rep_clone["violations"])

        # Unsafe member injection must trigger REJECT_AST_VENDI_UNSAFE_MEMBER
        unsafe_pool = list(pool[:4]) + [{"id": "op_bomb", "source": "def f(x, y):\n    return 'a'.zfill(9999999)\n"}]
        rep_unsafe = audit_ast_operator_vendi_portfolio_v31(unsafe_pool, min_qvs2=2.5)
        self.assertEqual(rep_unsafe["verdict"], "REJECT")
        self.assertIn("REJECT_AST_VENDI_UNSAFE_MEMBER", rep_unsafe["violations"])

        with tempfile.TemporaryDirectory() as td:
            pool_json = pathlib.Path(td) / "pool.json"
            pool_json.write_text(json.dumps({"candidates": pool}), encoding="utf-8")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(["check-ast-v3", "--vendi-pool", str(pool_json), "--min-vs2", "3.0"])
            self.assertEqual(rc, 0)
            cli_rep = json.loads(buf.getvalue())
            self.assertEqual(cli_rep["verdict"], "ACCEPT")

    def test_github_action_ast_v3_env_and_security_guards(self) -> None:
        action_yml = (REPO_ROOT / "action.yml").read_text(encoding="utf-8")
        self.assertNotIn(chr(36), action_yml)
        self.assertIn("ast_v3:", action_yml)
        self.assertIn("check-ast-v3", action_yml)
        self.assertIn("sarif_out:", action_yml)

        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            bad_py = td_path / "exploit.py"
            bad_py.write_text("b = (1).to_bytes(10000000, 'little')\n", encoding="utf-8")
            ok_py = td_path / "clean.py"
            ok_py.write_text("def add(a, b):\n    return a + b\n", encoding="utf-8")
            sarif_out = td_path / "ci.sarif"

            # 1. check-ast with INPUT_AST_V3=true rejects D10 and writes zero-chr36 SARIF
            with mock.patch.dict(
                os.environ,
                {
                    "INPUT_MODE": "check-ast",
                    "INPUT_AST_V3": "true",
                    "INPUT_TARGET": str(bad_py),
                    "INPUT_SARIF_OUT": str(sarif_out),
                    "INPUT_FORMAT": "json",
                },
                clear=True,
            ):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = run_from_env()
                self.assertEqual(rc, 1)
                self.assertTrue(sarif_out.is_file())
                self.assertNotIn(chr(36), sarif_out.read_text(encoding="utf-8"))

            # 2. check-ast-v3 mode on clean file passes with exit code 0
            with mock.patch.dict(
                os.environ,
                {"INPUT_MODE": "check-ast-v3", "INPUT_TARGET": str(ok_py)},
                clear=True,
            ):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    self.assertEqual(run_from_env(), 0)

            # 3. Controlled --self-test allowed ONLY when check-ast-v3 or INPUT_AST_V3=true
            with mock.patch.dict(
                os.environ,
                {"INPUT_MODE": "check-ast-v3", "INPUT_TARGET": "--self-test"},
                clear=True,
            ):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    self.assertEqual(run_from_env(), 0)

            with mock.patch.dict(
                os.environ,
                {"INPUT_MODE": "check-lean", "INPUT_TARGET": "--self-test"},
                clear=True,
            ):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    self.assertEqual(run_from_env(), 1)
                self.assertIn("REJECT_ACTION_OPTION_INJECTION", buf.getvalue())

            # 4. Option injection on INPUT_SARIF_OUT and invalid boolean on INPUT_AST_V3 fail closed
            with mock.patch.dict(
                os.environ,
                {"INPUT_MODE": "check-ast-v3", "INPUT_TARGET": str(ok_py), "INPUT_SARIF_OUT": "--bad"},
                clear=True,
            ):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    self.assertEqual(run_from_env(), 1)
                self.assertIn("REJECT_ACTION_OPTION_INJECTION", buf.getvalue())

            with mock.patch.dict(
                os.environ,
                {"INPUT_MODE": "check-ast", "INPUT_TARGET": str(ok_py), "INPUT_AST_V3": "maybe"},
                clear=True,
            ):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    self.assertEqual(run_from_env(), 1)
                self.assertIn("REJECT_INVALID_BOOLEAN_FLAG", buf.getvalue())

    def test_pure_ast_6ring_gate_hygiene_and_10000_pbt_trials(self) -> None:
        src = inspect.getsource(proofgate_cli_ast_v31_action_gate_bps)
        tree = ast.parse(src)
        forbidden = (
            ast.Call,
            ast.Attribute,
            ast.Subscript,
            ast.For,
            ast.AsyncFor,
            ast.While,
            ast.Import,
            ast.ImportFrom,
            ast.Lambda,
            ast.ListComp,
            ast.SetComp,
            ast.DictComp,
            ast.GeneratorExp,
        )
        bad_nodes = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)]
        self.assertEqual(bad_nodes, [])

        # Exact Lean 4.36.0 parity anchors
        self.assertEqual(proofgate_cli_ast_v31_action_gate_bps(True, 100, 100, 100, 100, 100), -32000)
        self.assertEqual(proofgate_cli_ast_v31_action_gate_bps("100", 100, 100, 100, 100, 100), -32000)
        self.assertEqual(proofgate_cli_ast_v31_action_gate_bps(-1, 100, 100, 100, 100, 100), -30000)
        self.assertEqual(proofgate_cli_ast_v31_action_gate_bps(101, 100, 100, 100, 100, 100), -30000)
        self.assertEqual(proofgate_cli_ast_v31_action_gate_bps(59, 100, 100, 100, 100, 100), -27000)
        self.assertEqual(proofgate_cli_ast_v31_action_gate_bps(60, 60, 60, 60, 60, 60), 5600)
        self.assertEqual(proofgate_cli_ast_v31_action_gate_bps(80, 80, 80, 80, 80, 80), 31040)
        self.assertEqual(proofgate_cli_ast_v31_action_gate_bps(100, 100, 100, 100, 100, 100), 66080)
        self.assertEqual(proofgate_cli_ast_v31_action_gate_bps(100, 100, 100, 100, 95, 100), 64420)

        rng = random.Random(20261129)
        for _ in range(10_000):
            coords = [rng.randint(60, 99) for _ in range(6)]
            base = proofgate_cli_ast_v31_action_gate_bps(*coords)
            self.assertGreaterEqual(base, 5600)
            self.assertLessEqual(base, 66080)
            i = rng.randrange(6)
            j = (i + 1) % 6
            c_i = list(coords)
            c_i[i] += 1
            c_j = list(coords)
            c_j[j] += 1
            c_ij = list(coords)
            c_ij[i] += 1
            c_ij[j] += 1
            step_i = proofgate_cli_ast_v31_action_gate_bps(*c_i) - base
            self.assertGreaterEqual(step_i, 172)
            cross = (
                proofgate_cli_ast_v31_action_gate_bps(*c_ij)
                - proofgate_cli_ast_v31_action_gate_bps(*c_i)
                - proofgate_cli_ast_v31_action_gate_bps(*c_j)
                + base
            )
            self.assertEqual(cross, 2)


    def test_v32_d11_format_and_expandtabs_memory_bombs_rejected(self) -> None:
        payloads = [
            ('D11a_fstring', 'x = f"{\'a\':>10000000}"'),
            ('D11a_fstring_dyn', 'w = 10000000\nx = f"{\'a\':>{w}}"'),
            ('D11b_str_format', 'x = "{:>10000000}".format("a")'),
            ('D11b_builtin_format', 'x = format("a", ">10000000")'),
            ('D11c_pct_static', 'x = "%10000000s" % "a"'),
            ('D11c_pct_star', 'x = "%*s" % (10000000, "a")'),
            ('D11d_expandtabs', 'x = "\\t".expandtabs(10000000)'),
            ('D11d_expandtabs_alias', 'et = "\\t".expandtabs\nx = et(10000000)'),
        ]
        for name, src in payloads:
            res = check_python_source_v3(src)
            self.assertEqual(res.verdict, "REJECT", msg=f"{name} escaped v3.2.0")
            self.assertIn("REJECT_CLOAK_MEMORY_REPEAT_BOMB", res.violations, msg=name)

        for safe_src in [
            'x = f"{\'a\':>16}"',
            'x = "{:>16}".format("a")',
            'x = "%16s" % "a"',
            'x = "\\t".expandtabs(8)',
        ]:
            res = check_python_source_v3(safe_src)
            self.assertEqual(res.verdict, "ACCEPT", msg=f"False positive on {safe_src}")

    def test_v32_d12_unbounded_iterators_and_combinatorial_dos_rejected(self) -> None:
        for src in [
            'for _ in iter(int, 1):\n    pass',
            'import itertools\nfor _ in itertools.count():\n    pass',
            'import itertools\nfor _ in itertools.cycle([1]):\n    pass',
            'import itertools\nfor _ in itertools.repeat(1):\n    pass',
            'xs = [x for x in iter(int, 1)]',
        ]:
            res = check_python_source_v3(src)
            self.assertEqual(res.verdict, "REJECT", msg=f"Escaped D12 loop: {src}")
            self.assertIn("REJECT_AST_UNBOUNDED_LOOP_DOS", res.violations)

        for src in [
            'import math\nx = math.factorial(1000000)',
            'from math import comb\nx = comb(1000000, 500000)',
            'from math import perm\nx = perm(1000000, 10)',
        ]:
            res = check_python_source_v3(src)
            self.assertEqual(res.verdict, "REJECT", msg=f"Escaped D12 comb: {src}")
            self.assertIn("REJECT_CLOAK_EXPONENTIAL_BOMB", res.violations)

        for safe_src in [
            'for _ in iter(int, 1):\n    break',
            'import math\nx = math.factorial(12)',
            'import itertools\nfor _ in itertools.repeat(1, 5):\n    pass',
        ]:
            res = check_python_source_v3(safe_src)
            self.assertEqual(res.verdict, "ACCEPT", msg=f"False positive on {safe_src}")

    def test_v32_d13_indirect_builtin_aliasing_rejected(self) -> None:
        for name, src in [
            ('D13a_fn_default', 'def f(p=pow):\n    return p(2, 10000000)'),
            ('D13b_lambda_default', 'x = (lambda p=pow: p(2, 10000000))()'),
            ('D13c_list_subscript', 'x = [pow][0](2, 10000000)'),
            ('D13d_dict_subscript', 'd = {"p": pow}\nx = d["p"](2, 10000000)'),
            ('D13e_star_unpack', 'p, *_ = [pow, 1]\nx = p(2, 10000000)'),
            ('D13f_comp_alias', 'x = [f(2, 10000000) for f in (pow,)]'),
        ]:
            res = check_python_source_v3(src)
            self.assertEqual(res.verdict, "REJECT", msg=f"{name} escaped v3.2.0")
            self.assertIn("REJECT_CLOAK_EXPONENTIAL_BOMB", res.violations, msg=name)

        res_safe = check_python_source_v3('def f(p=pow):\n    return p(2, 10)')
        self.assertEqual(res_safe.verdict, "ACCEPT")

    def test_v32_d14_action_check_ast_v3_no_silent_downgrade_and_sarif_traversal(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            cand = pathlib.Path(td) / "d11_bomb.py"
            cand.write_text('x = f"{\'a\':>10000000}"\n', encoding="utf-8")
            env = {
                "INPUT_MODE": "check-ast-v3",
                "INPUT_TARGET": str(cand),
                "INPUT_AST_V3": "false",
                "INPUT_FORMAT": "json",
            }
            buf = io.StringIO()
            with mock.patch.dict(os.environ, env, clear=False), contextlib.redirect_stdout(buf):
                rc = run_from_env()
            self.assertEqual(rc, 1, msg="check-ast-v3 silently downgraded to legacy v2.1 when INPUT_AST_V3=false!")
            out = json.loads(buf.getvalue())
            self.assertEqual(out["verdict"], "REJECT")
            self.assertEqual(out["version"], "3.2.0")
            self.assertIn("REJECT_CLOAK_MEMORY_REPEAT_BOMB", out["violations"])

            env_trav = {
                "INPUT_MODE": "check-ast-v3",
                "INPUT_TARGET": str(cand),
                "INPUT_SARIF_OUT": "../../escape.sarif",
                "INPUT_FORMAT": "json",
            }
            buf2 = io.StringIO()
            with mock.patch.dict(os.environ, env_trav, clear=False), contextlib.redirect_stdout(buf2):
                rc2 = run_from_env()
            self.assertEqual(rc2, 1)
            out2 = json.loads(buf2.getvalue())
            self.assertEqual(out2["primary_code"], "REJECT_ACTION_PATH_TRAVERSAL")

if __name__ == "__main__":
    unittest.main()
