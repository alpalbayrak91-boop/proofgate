"""Unit and regression tests for ProofGate AST Fast-Forward Surface Monotonicity Gate (EYLEM-623-11301350)."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

try:
    from proofgate.ast_ff_surface_monotonicity_gate import (
        GATE_ID,
        audit_surface_monotonicity,
        audit_test_module_ast,
        compute_handler_vendi_vs2_bps,
        extract_action_surface,
        extract_cli_surface,
        run_self_test,
        scan_control_byte_regex_corruption,
    )
except ImportError:
    from tools.ast_ff_surface_monotonicity_gate import (
        GATE_ID,
        audit_surface_monotonicity,
        audit_test_module_ast,
        compute_handler_vendi_vs2_bps,
        extract_action_surface,
        extract_cli_surface,
        run_self_test,
        scan_control_byte_regex_corruption,
    )

import ast


class TestAstFfSurfaceMonotonicityGate(unittest.TestCase):
    def test_01_self_test_all_rings_pass(self) -> None:
        res = run_self_test()
        self.assertEqual(res["status"], "PASS")
        self.assertGreater(res["accept_vs2_bps"], 10000)

    def test_02_r1_subcommand_and_option_drop_rejected(self) -> None:
        base_cli = (
            "import argparse\n"
            "def _cmd_a(ns): return 1\n"
            "def _cmd_b(ns): return [k for k in range(4)]\n"
            "def build():\n"
            "    ap = argparse.ArgumentParser()\n"
            "    sub = ap.add_subparsers()\n"
            "    p1 = sub.add_parser('check-ast-v3', aliases=['ast-v3'])\n"
            "    p1.add_argument('--sarif-out')\n"
            "    p2 = sub.add_parser('check-pg34-v3')\n"
            "    p2.add_argument('--audit-workflows')\n"
            "    p2.add_argument('--olean-cache-dir')\n"
        )
        head_cli = (
            "import argparse\n"
            "def _cmd_a(ns): return 1\n"
            "def _cmd_b(ns): return [k for k in range(4)]\n"
            "def build():\n"
            "    ap = argparse.ArgumentParser()\n"
            "    sub = ap.add_subparsers()\n"
            "    p1 = sub.add_parser('check-ast-v3')\n"
            "    p1.add_argument('--sarif-out')\n"
            "    p2 = sub.add_parser('check-pg34-v3')\n"
        )
        act = "ALLOWED_ACTION_MODES = frozenset({'check-ast-v3'})\ndef _parse_strict_bool(x): return x == 'true'\n"
        rep = audit_surface_monotonicity(base_cli, head_cli, act, act)
        self.assertEqual(rep["verdict"], "REJECT")
        codes = {v["code"] for v in rep["violations"]}
        self.assertIn("PG-FFSM-R1-SUBCMD-DROP", codes)
        self.assertIn("PG-FFSM-R1-OPTION-DROP", codes)

    def test_03_r2_action_symbol_mode_and_input_drop_rejected(self) -> None:
        cli = (
            "import argparse\n"
            "def _cmd_a(ns): return 1\n"
            "def _cmd_b(ns): return {k: k for k in range(2)}\n"
            "def build():\n"
            "    sub = argparse.ArgumentParser().add_subparsers()\n"
            "    sub.add_parser('check-ast-v3')\n"
        )
        base_act = (
            "ALLOWED_ACTION_MODES = frozenset({'check-ast-v3', 'check-lean'})\n"
            "def _parse_strict_bool(v: str) -> bool: return v == 'true'\n"
            "def run_from_env() -> int: return 0\n"
        )
        head_act = (
            "ALLOWED_ACTION_MODES = frozenset({'check-lean'})\n"
            "def run_from_env() -> int: return 0\n"
        )
        base_yml = "inputs:\n  mode:\n    required: false\n  ast-v3:\n    required: false\n"
        head_yml = "inputs:\n  mode:\n    required: false\n"
        rep = audit_surface_monotonicity(cli, cli, base_act, head_act, base_yml, head_yml)
        self.assertEqual(rep["verdict"], "REJECT")
        codes = {v["code"] for v in rep["violations"]}
        self.assertIn("PG-FFSM-R2-ACTION-SYMBOL-DROP", codes)
        self.assertIn("PG-FFSM-R2-ACTION-MODE-DROP", codes)
        self.assertIn("PG-FFSM-R2-ACTION-INPUT-DROP", codes)

    def test_04_r3_missing_vitrin_and_unittest_blindness_caught(self) -> None:
        bad_mod = "import pytest\nfrom vitrin import proofgate_g90_missing\ndef test_alpha():\n    assert True\n"
        info = audit_test_module_ast(bad_mod, "tests/test_bad.py")
        self.assertFalse(info["unittest_discover_safe"])
        self.assertTrue(info["unconditional_pytest_import"])
        self.assertIn("vitrin.proofgate_g90_missing", info["internal_imports"])

    def test_05_r4_vendi_diversity_separates_clone_from_distinct_handlers(self) -> None:
        clone_src = "def _cmd_one(x):\n    return x + 1\ndef _cmd_two(y):\n    return y + 1\n"
        diverse_src = (
            "def _cmd_one(x):\n    return x + 1\n"
            "def _cmd_two(items):\n"
            "    acc = {k: k * 2 for k in items if k > 0}\n"
            "    for _, val in acc.items():\n"
            "        if val > 10:\n"
            "            return val\n"
            "    return 0\n"
        )
        clone_nodes = ast.parse(clone_src).body
        diverse_nodes = ast.parse(diverse_src).body
        vs2_clone = compute_handler_vendi_vs2_bps(clone_nodes)
        vs2_diverse = compute_handler_vendi_vs2_bps(diverse_nodes)
        self.assertEqual(vs2_clone, 10000)
        self.assertGreater(vs2_diverse, vs2_clone)

    def test_06_r5_backspace_regex_corruption_detected(self) -> None:
        corrupted = "import re\nSORRY_RE = re.compile('" + chr(8) + "sorryAx" + chr(8) + "')\n"
        clean = "import re\nSORRY_RE = re.compile(r'\\bsorryAx\\b')\n"
        self.assertEqual(len(scan_control_byte_regex_corruption(corrupted, "bad.py")), 1)
        self.assertEqual(len(scan_control_byte_regex_corruption(clean, "ok.py")), 0)

    def test_07_kural3_zero_chr36_across_artifacts(self) -> None:
        self.assertEqual(GATE_ID, "PG-AST-FFSM-v1.0.0")
        this_file = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), this_file)
        for candidate in (
            ROOT / "proofgate" / "ast_ff_surface_monotonicity_gate.py",
            ROOT / "tools" / "ast_ff_surface_monotonicity_gate.py",
            ROOT / "formal" / "ProofGateAstFfSurfaceMonotonicitySoundness.lean",
        ):
            if candidate.is_file():
                self.assertNotIn(chr(36), candidate.read_text(encoding="utf-8"))

    def test_08_live_repository_cli_and_action_self_monotonicity(self) -> None:
        cli_path = ROOT / "proofgate" / "cli.py"
        act_path = ROOT / "proofgate" / "action_runner.py"
        yml_path = ROOT / "action.yml"
        if not (cli_path.is_file() and act_path.is_file()):
            return
        cli_src = cli_path.read_text(encoding="utf-8")
        act_src = act_path.read_text(encoding="utf-8")
        yml_src = yml_path.read_text(encoding="utf-8") if yml_path.is_file() else ""
        cli_surf = extract_cli_surface(cli_src)
        act_surf = extract_action_surface(act_src, yml_src)
        self.assertIn("check-ast-v3", cli_surf["subcommands"])
        self.assertIn("check-pg34-v3", cli_surf["subcommands"])
        self.assertIn("ALLOWED_ACTION_MODES", act_surf["exported_symbols"])
        self.assertIn("_parse_strict_bool", act_surf["exported_symbols"])
        rep = audit_surface_monotonicity(cli_src, cli_src, act_src, act_src, yml_src, yml_src)
        self.assertEqual(rep["verdict"], "ACCEPT")


if __name__ == "__main__":
    unittest.main()
