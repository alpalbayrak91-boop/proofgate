#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit and formal soundness tests for EYLEM-623-MAIN-PYTEST-HEAL-20261130 (D1..D4 closures)."""
from __future__ import annotations

import os
import pathlib
import tempfile
import unittest

from proofgate import check_lean_source, discover_lean_toolchain, replay_lean_kernel
from proofgate.pg34_v3_hardened_cache_replay_pin import audit_workflow_yaml_cli_and_olean_cache_v3
from proofgate.v271_ci_sarif_action_hook import (
    audit_unittest_discover_parity,
    run_v271_ci_regression_and_sarif_gate,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestPytestUnittestParityHeal(unittest.TestCase):  
    def test_01_d1_detects_orphaned_top_level_tests_even_when_class_cases_exceed_bare_defs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            tests_dir = root / "tests"
            tests_dir.mkdir()
            (tests_dir / "test_orphan_shadow.py").write_text(
                "import unittest\n\n"
                "class TestSeven(unittest.TestCase):\n"
                "    def test_a1(self): self.assertEqual(1, 1)\n"
                "    def test_a2(self): self.assertEqual(2, 2)\n"
                "    def test_a3(self): self.assertEqual(3, 3)\n"
                "    def test_a4(self): self.assertEqual(4, 4)\n"
                "    def test_a5(self): self.assertEqual(5, 5)\n"
                "    def test_a6(self): self.assertEqual(6, 6)\n"
                "    def test_a7(self): self.assertEqual(7, 7)\n\n"
                "def test_orphan_one():\n    assert True\n\n"
                "def test_orphan_two():\n    assert True\n",
                encoding="utf-8",
            )
            rep = audit_unittest_discover_parity(root)
            self.assertFalse(rep["passed"])
            self.assertEqual(len(rep["blind_modules"]), 1)
            bm = rep["blind_modules"][0]
            self.assertEqual(bm["unittest_cases"], 7)
            self.assertEqual(bm["top_level_def_tests"], 2)
            self.assertEqual(bm["orphan_top_level_tests"], ["test_orphan_one", "test_orphan_two"])

    def test_02_d2a_detects_nested_unguarded_pytest_import_and_allows_try_except_guarded(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            tests_dir = root / "tests"
            tests_dir.mkdir()
            (tests_dir / "test_nested_unguarded.py").write_text(
                "import unittest\n\n"
                "class TestBad(unittest.TestCase):\n"
                "    def test_one(self):\n"
                "        import pytest\n"
                "        self.assertIsNotNone(pytest)\n",
                encoding="utf-8",
            )
            rep_bad = audit_unittest_discover_parity(root)
            self.assertFalse(rep_bad["passed"])
            self.assertTrue(rep_bad["blind_modules"][0]["unconditional_pytest_import"])

        with tempfile.TemporaryDirectory() as td2:
            root2 = pathlib.Path(td2)
            tests_dir2 = root2 / "tests"
            tests_dir2.mkdir()
            (tests_dir2 / "test_guarded_ok.py").write_text(
                "import unittest\n"
                "try:\n"
                "    import pytest\n"
                "except ImportError:\n"
                "    pytest = None\n\n"
                "class TestGood(unittest.TestCase):\n"
                "    def test_one(self):\n"
                "        self.assertEqual(1, 1)\n",
                encoding="utf-8",
            )
            rep_good = audit_unittest_discover_parity(root2)
            self.assertTrue(rep_good["passed"], rep_good)

    def test_03_d2b_detects_unguarded_pytest_mark_decorator(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            tests_dir = root / "tests"
            tests_dir.mkdir()
            (tests_dir / "test_decorator_bad.py").write_text(
                "import unittest\n"
                "try:\n"
                "    import pytest\n"
                "except ImportError:\n"
                "    pytest = None\n\n"
                "class TestDecorated(unittest.TestCase):\n"
                "    @pytest.mark.parametrize('x', [1, 2])\n"
                "    def test_param(self, x=1):\n"
                "        self.assertGreater(x, 0)\n",
                encoding="utf-8",
            )
            rep = audit_unittest_discover_parity(root)
            self.assertFalse(rep["passed"])
            self.assertEqual(rep["blind_modules"][0]["unguarded_pytest_decorators"], ["test_param"])

    def test_04_d2c_detects_unbridged_fixture_arity_and_accepts_helper_bridge(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            tests_dir = root / "tests"
            tests_dir.mkdir()
            (tests_dir / "test_unbridged_fixture.py").write_text(
                "import unittest\n\n"
                "def test_needs_tmp(capsys, tmp_path):\n"
                "    assert tmp_path is not None\n\n"
                "class TestBrokenBridge(unittest.TestCase):\n"
                "    def test_call_zero_args(self):\n"
                "        test_needs_tmp()\n",
                encoding="utf-8",
            )
            rep_bad = audit_unittest_discover_parity(root)
            self.assertFalse(rep_bad["passed"])
            self.assertEqual(rep_bad["blind_modules"][0]["unbridged_fixture_tests"], ["test_needs_tmp"])

        with tempfile.TemporaryDirectory() as td2:
            root2 = pathlib.Path(td2)
            tests_dir2 = root2 / "tests"
            tests_dir2.mkdir()
            (tests_dir2 / "test_bridged_fixture.py").write_text(
                "import pathlib, tempfile, unittest\n\n"
                "def test_needs_tmp(tmp_path):\n"
                "    assert tmp_path.is_dir()\n\n"
                "class TestValidBridge(unittest.TestCase):\n"
                "    def _run_tmp(self, fn):\n"
                "        with tempfile.TemporaryDirectory() as td:\n"
                "            fn(pathlib.Path(td))\n"
                "    def test_bridged(self):\n"
                "        self._run_tmp(test_needs_tmp)\n",
                encoding="utf-8",
            )
            rep_ok = audit_unittest_discover_parity(root2)
            self.assertTrue(rep_ok["passed"], rep_ok)

    def test_05_d2d_supports_transitive_testcase_inheritance_and_blocks_dead_helper_laundering(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            tests_dir = root / "tests"
            tests_dir.mkdir()
            (tests_dir / "test_sub_inheritance.py").write_text(
                "import unittest\n\n"
                "class BaseCase(unittest.TestCase):\n"
                "    pass\n\n"
                "class SubCase(BaseCase):\n"
                "    def test_inherited(self):\n"
                "        self.assertTrue(True)\n",
                encoding="utf-8",
            )
            self.assertTrue(audit_unittest_discover_parity(root)["passed"])

        with tempfile.TemporaryDirectory() as td2:
            root2 = pathlib.Path(td2)
            tests_dir2 = root2 / "tests"
            tests_dir2.mkdir()
            (tests_dir2 / "test_dead_helper.py").write_text(
                "import unittest\n\n"
                "def test_laundered():\n"
                "    assert True\n\n"
                "class TestLaunder(unittest.TestCase):\n"
                "    def _never_called(self):\n"
                "        test_laundered()\n"
                "    def test_real(self):\n"
                "        self.assertTrue(True)\n",
                encoding="utf-8",
            )
            rep_launder = audit_unittest_discover_parity(root2)
            self.assertFalse(rep_launder["passed"])
            self.assertEqual(rep_launder["blind_modules"][0]["orphan_top_level_tests"], ["test_laundered"])

    def test_06_d1_spec_diff_reward_hack_gate_has_nine_unittest_methods_and_zero_orphans(self) -> None:
        loader = unittest.defaultTestLoader
        suite = loader.discover(str(REPO_ROOT / "tests"), pattern="test_spec_diff_reward_hack_gate.py")
        cases = []

        def _collect(s: unittest.TestSuite) -> None:
            for item in s:
                if isinstance(item, unittest.TestSuite):
                    _collect(item)
                else:
                    cases.append(item.id())

        _collect(suite)
        self.assertEqual(len(cases), 9)
        self.assertTrue(any("test_standalone_attribute_line_belongs_to_next_declaration" in c for c in cases))
        self.assertTrue(any("test_multiline_attribute_and_inline_attribute" in c for c in cases))

    def test_07_d3_ci_workflow_enforces_pytest_and_passes_pg34_v3_workflow_audit(self) -> None:
        pyproj = (REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8")
        self.assertIn('dev = ["pytest>=7.0"]', pyproj)
        ci_yml = (REPO_ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        pg_yml = (REPO_ROOT / ".github" / "workflows" / "proofgate.yml").read_text(encoding="utf-8")
        self.assertIn("python -W error::DeprecationWarning -m pytest -q", ci_yml)
        self.assertEqual(ci_yml.encode("utf-8").count(36), 0)
        wf_audit = audit_workflow_yaml_cli_and_olean_cache_v3(
            {
                ".github/workflows/ci.yml": ci_yml,
                ".github/workflows/proofgate.yml": pg_yml,
            }
        )
        self.assertEqual(wf_audit["verdict"], "ACCEPT", wf_audit)

    def test_08_d4_ast_v32_test_fails_closed_under_require_lean_tests_source_check(self) -> None:
        src = (REPO_ROOT / "tests" / "test_ast_v32_d11_d16_gap_closed_ebh.py").read_text(encoding="utf-8")
        self.assertIn("PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean binary was not found", src)
        self.assertNotIn("== '1' and discover_lean_toolchain() is not None:", src)

    def test_09_repo_wide_parity_v2_and_sarif_loader_gate_accept(self) -> None:
        parity = audit_unittest_discover_parity(REPO_ROOT)
        self.assertTrue(parity["passed"], parity["blind_modules"])
        self.assertGreaterEqual(parity["total_unittest_cases"], 600)
        sarif_rep = run_v271_ci_regression_and_sarif_gate(check_loader_parity=True, repo_root=REPO_ROOT)
        self.assertEqual(sarif_rep["verdict"], "ACCEPT", sarif_rep["findings"])

    def test_10_lean_soundness_hygiene_and_kernel_replay(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGatePytestUnittestParitySoundness.lean"
        txt = lean_path.read_text(encoding="utf-8")
        self.assertEqual(txt.encode("utf-8").count(36), 0)
        sg = check_lean_source(
            txt,
            require_print_axioms=True,
            require_auto_implicit_false=True,
            check_vacuity=True,
            strict=True,
        )
        self.assertEqual(sg.verdict, "ACCEPT", sg.violations)
        req_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1"
        if discover_lean_toolchain() is None:
            if req_lean:
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean binary was not found")
        else:
            rk = replay_lean_kernel(lean_path, fresh=False, require_toolchain=True)
            self.assertEqual(rk.verdict, "ACCEPT", rk.stderr_excerpt)
            rk_out = rk.stdout_full or rk.stdout_excerpt
            self.assertNotIn("Classical.choice", rk_out)
            self.assertNotIn("sorryAx", rk_out)

    def test_11_globals_subscript_bridge_accepted_and_missing_arg_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            tests_dir = root / "tests"
            tests_dir.mkdir()
            (tests_dir / "test_globals_ok.py").write_text(
                "import pathlib, tempfile, unittest\n\n"
                "def test_same_name(tmp_path):\n    assert tmp_path.is_dir()\n\n"
                "class TestGlobalsBridge(unittest.TestCase):\n"
                "    def test_same_name(self):\n"
                "        with tempfile.TemporaryDirectory() as d:\n"
                "            globals()['test_same_name'](pathlib.Path(d))\n",
                encoding="utf-8",
            )
            self.assertTrue(audit_unittest_discover_parity(root)["passed"])

        with tempfile.TemporaryDirectory() as td2:
            root2 = pathlib.Path(td2)
            tests_dir2 = root2 / "tests"
            tests_dir2.mkdir()
            (tests_dir2 / "test_globals_bad_arity.py").write_text(
                "import unittest\n\n"
                "def test_same_name(tmp_path):\n    assert tmp_path is not None\n\n"
                "class TestGlobalsBad(unittest.TestCase):\n"
                "    def test_same_name(self):\n"
                "        globals()['test_same_name']()\n",
                encoding="utf-8",
            )
            rep2 = audit_unittest_discover_parity(root2)
            self.assertFalse(rep2["passed"])
            self.assertEqual(rep2["blind_modules"][0]["unbridged_fixture_tests"], ["test_same_name"])


if __name__ == "__main__":
    unittest.main()
