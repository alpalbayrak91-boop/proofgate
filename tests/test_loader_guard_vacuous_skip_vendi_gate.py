"""Unittest and pytest verification suite for ProofGate Loader-Guard & Anti-Vacuous-Skip Gate.

SPDX-License-Identifier: MIT
"""
from __future__ import annotations

import ast
import inspect
import json
import math
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

_ROOT = Path(__file__).resolve().parent.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

from proofgate.loader_guard_vacuous_skip_vendi_gate import (
    LGV_BOOL_PENALTY,
    LGV_FLOOR_PENALTY,
    LGV_NONINT_PENALTY,
    LGV_SCORE_LOCK80,
    LGV_SCORE_MAX,
    LGV_SCORE_MIN,
    OPERATOR_ID,
    audit_test_loader_guard_soundness,
    compute_testcase_vendi_vs2,
    loader_guard_vacuous_skip_5ring_gate_bps,
    main as lgv_cli_main,
    run_self_test,
)


class TestLoaderGuardVacuousSkipVendiGate(unittest.TestCase):
    def test_01_pure_ast_5ring_co_names_empty_and_500_pbt(self) -> None:
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps.__code__.co_names, ())
        tree = ast.parse(inspect.getsource(loader_guard_vacuous_skip_5ring_gate_bps))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, (ast.Call, ast.Attribute, ast.Try))

        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(60, 60, 60, 60, 60), LGV_SCORE_MIN)
        self.assertEqual(LGV_SCORE_MIN, 7000)
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(80, 80, 80, 80, 80), LGV_SCORE_LOCK80)
        self.assertEqual(LGV_SCORE_LOCK80, 33000)
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(100, 100, 100, 100, 100), LGV_SCORE_MAX)
        self.assertEqual(LGV_SCORE_MAX, 67000)
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(True, 80, 80, 80, 80), LGV_BOOL_PENALTY)
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(False, 80, 80, 80, 80), LGV_BOOL_PENALTY)
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(80.5, 80, 80, 80, 80), LGV_NONINT_PENALTY)
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(None, 80, 80, 80, 80), LGV_NONINT_PENALTY)
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps([80], 80, 80, 80, 80), LGV_NONINT_PENALTY)
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(math.nan, 80, 80, 80, 80), LGV_NONINT_PENALTY)
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(101, 80, 80, 80, 80), LGV_NONINT_PENALTY)
        self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(59, 100, 100, 100, 100), LGV_FLOOR_PENALTY)

        rng = random.Random(2026113031788)
        for _ in range(500):
            s = [rng.randint(60, 99) for _ in range(5)]
            base = loader_guard_vacuous_skip_5ring_gate_bps(*s)
            self.assertGreaterEqual(base, LGV_SCORE_MIN)
            self.assertLessEqual(base, LGV_SCORE_MAX)
            self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(s[1], s[2], s[3], s[4], s[0]), base)
            self.assertEqual(loader_guard_vacuous_skip_5ring_gate_bps(s[4], s[3], s[2], s[1], s[0]), base)
            self.assertGreaterEqual(
                loader_guard_vacuous_skip_5ring_gate_bps(s[0] + 1, s[1], s[2], s[3], s[4]) - base,
                220,
            )
            h_adj = (
                loader_guard_vacuous_skip_5ring_gate_bps(s[0] + 1, s[1] + 1, s[2], s[3], s[4])
                - loader_guard_vacuous_skip_5ring_gate_bps(s[0] + 1, s[1], s[2], s[3], s[4])
                - loader_guard_vacuous_skip_5ring_gate_bps(s[0], s[1] + 1, s[2], s[3], s[4])
                + base
            )
            self.assertEqual(h_adj, 2)
            h_nonadj = (
                loader_guard_vacuous_skip_5ring_gate_bps(s[0] + 1, s[1], s[2] + 1, s[3], s[4])
                - loader_guard_vacuous_skip_5ring_gate_bps(s[0] + 1, s[1], s[2], s[3], s[4])
                - loader_guard_vacuous_skip_5ring_gate_bps(s[0], s[1], s[2] + 1, s[3], s[4])
                + base
            )
            self.assertEqual(h_nonadj, 0)

    def test_02_detects_pg_lgv_001_unconditional_optional_gate_import(self) -> None:
        src = (
            "import unittest\n"
            "from proofgate.g93_ghostapi_crosscheck_ax_thmhash_gate import run_g93_full_audit\n"
            "class TestBad(unittest.TestCase):\n"
            "    def test_a(self):\n"
            "        self.assertIsNotNone(run_g93_full_audit)\n"
        )
        rep = audit_test_loader_guard_soundness(src, "tests/test_bad_001.py")
        self.assertEqual(rep["verdict"], "REJECT")
        self.assertIn("PG-LGV-001", rep["violations"])

    def test_03_detects_pg_lgv_002_vacuous_early_return_fake_pass(self) -> None:
        src = (
            "import unittest\n"
            "try:\n"
            "    from proofgate.g93_ghostapi_crosscheck_ax_thmhash_gate import run_g93_full_audit\n"
            "    _HAS_G90_G93_DEPS = True\n"
            "except ModuleNotFoundError:\n"
            "    _HAS_G90_G93_DEPS = False\n"
            "@unittest.skipUnless(_HAS_G90_G93_DEPS, 'missing')\n"
            "class TestFakePass(unittest.TestCase):\n"
            "    def test_silent_return(self):\n"
            "        if not _HAS_G90_G93_DEPS:\n"
            "            return\n"
            "        self.assertIsNotNone(run_g93_full_audit)\n"
        )
        rep = audit_test_loader_guard_soundness(src, "tests/test_bad_002.py")
        self.assertEqual(rep["verdict"], "REJECT")
        self.assertIn("PG-LGV-002", rep["violations"])

    def test_04_detects_pg_lgv_003_dual_collection_bare_def_shadow(self) -> None:
        src = (
            "import unittest\n"
            "def test_top_shadow():\n"
            "    assert 1 + 1 == 2\n"
            "class TestDup(unittest.TestCase):\n"
            "    def test_top_shadow(self):\n"
            "        self.assertEqual(1 + 1, 2)\n"
        )
        rep = audit_test_loader_guard_soundness(src, "tests/test_bad_003.py")
        self.assertEqual(rep["verdict"], "REJECT")
        self.assertIn("PG-LGV-003", rep["violations"])
        self.assertEqual(rep["pytest_collected_estimate"], 2)
        self.assertEqual(rep["unittest_cases"], 1)

    def test_05_detects_pg_lgv_004_missing_skip_decorator_on_guarded_testcase(self) -> None:
        src = (
            "import unittest\n"
            "try:\n"
            "    from proofgate.g90_g93_unified_asgi_registry import unified_pr_quorum_gate\n"
            "    _ERR = None\n"
            "except ModuleNotFoundError as exc:\n"
            "    _ERR = str(exc)\n"
            "class TestNoSkip(unittest.TestCase):\n"
            "    def test_crash_when_missing(self):\n"
            "        self.assertEqual(unified_pr_quorum_gate(60, 60, 60, 60), 7000)\n"
        )
        rep = audit_test_loader_guard_soundness(src, "tests/test_bad_004.py")
        self.assertEqual(rep["verdict"], "REJECT")
        self.assertIn("PG-LGV-004", rep["violations"])

    def test_06_alpha_renamed_clone_tests_collapse_to_vendi_vs2_one_and_reject(self) -> None:
        clone_src = (
            "import unittest\n"
            "class TestClones(unittest.TestCase):\n"
            "    def test_c1(self):\n        self.assertEqual(1 + 2, 3)\n"
            "    def test_c2(self):\n        self.assertEqual(4 + 5, 9)\n"
            "    def test_c3(self):\n        self.assertEqual(7 + 8, 15)\n"
            "    def test_c4(self):\n        self.assertEqual(10 + 11, 21)\n"
        )
        v = compute_testcase_vendi_vs2(clone_src)
        self.assertEqual(v["test_count"], 4)
        self.assertAlmostEqual(v["vs_2"], 1.0, places=6)
        rep = audit_test_loader_guard_soundness(clone_src, "tests/test_clones.py")
        self.assertEqual(rep["verdict"], "REJECT")
        self.assertEqual(rep["gate_5ring_bps"], LGV_FLOOR_PENALTY)

    def test_07_all_three_eylem_31788_healed_modules_accept_with_1to1_parity(self) -> None:
        expected_cases = {
            "tests/test_g93_ghostapi_crosscheck_ax_thmhash.py": 9,
            "tests/test_proofgate_g90_g93_cloudrun_sarif_bridge.py": 9,
            "tests/test_proofgate_g90_g93_unified_registry.py": 8,
        }
        for rel, exp_n in expected_cases.items():
            src = (_ROOT / rel).read_text(encoding="utf-8")
            rep = audit_test_loader_guard_soundness(src, rel)
            self.assertEqual(rep["verdict"], "ACCEPT", rep)
            self.assertEqual(rep["bare_top_level_defs"], 0)
            self.assertEqual(rep["unittest_cases"], exp_n)
            self.assertEqual(rep["pytest_collected_estimate"], exp_n)
            self.assertGreaterEqual(rep["gate_5ring_bps"], LGV_SCORE_MIN)

    def test_08_oasis_sarif_v210_root_schema_and_uri_sanitization(self) -> None:
        src = (
            "import unittest\n"
            "from vitrin.proofgate_g90_veratn_refactor_coi_vendi_gate import audit_veratn_trust_boundary\n"
            "class TestV(unittest.TestCase):\n"
            "    def test_x(self):\n        self.assertIsNotNone(audit_veratn_trust_boundary)\n"
        )
        rep = audit_test_loader_guard_soundness(src, "file:///etc/../tests/" + chr(36) + "bad.py")
        sarif = rep["sarif_v210"]
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertTrue(set(sarif.keys()).issubset({"version", "runs", "properties"}))
        self.assertNotIn(chr(36), json.dumps(sarif))
        loc_uri = sarif["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        self.assertEqual(loc_uri, "etc/tests/USD_bad.py")

    def test_09_cli_self_test_and_sarif_file_output(self) -> None:
        st = run_self_test(_ROOT)
        self.assertEqual(st["status"], "PASS")
        self.assertEqual(st["operator_id"], OPERATOR_ID)
        with tempfile.TemporaryDirectory() as td:
            sarif_p = Path(td) / "out.sarif.json"
            rc = lgv_cli_main(
                [
                    "--target",
                    str(_ROOT / "tests" / "test_g93_ghostapi_crosscheck_ax_thmhash.py"),
                    "--sarif-out",
                    str(sarif_p),
                ]
            )
            self.assertEqual(rc, 0)
            self.assertTrue(sarif_p.is_file())
            sarif_obj = json.loads(sarif_p.read_text(encoding="utf-8"))
            self.assertEqual(sarif_obj["runs"][0]["results"], [])

    def test_10_kural3_zero_chr36_across_all_eylem_31788_artifacts(self) -> None:
        for rel in (
            "proofgate/loader_guard_vacuous_skip_vendi_gate.py",
            "tests/test_loader_guard_vacuous_skip_vendi_gate.py",
            "tests/test_g93_ghostapi_crosscheck_ax_thmhash.py",
            "tests/test_proofgate_g90_g93_cloudrun_sarif_bridge.py",
            "tests/test_proofgate_g90_g93_unified_registry.py",
            "formal/ProofGateLoaderGuardVacuousSkipSoundness.lean",
        ):
            p = _ROOT / rel
            self.assertTrue(p.is_file(), f"Missing artifact: {rel}")
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"), f"chr(36) found in {rel}")


    def test_11_referee_d1_return_none_and_d2_intra_except_return_rejected(self) -> None:
        d1_src = chr(10).join([
            "import unittest",
            "try:",
            "    from proofgate.g93_ghostapi_crosscheck_ax_thmhash_gate import run_g93_full_audit",
            "    _HAS_DEPS = True",
            "except ModuleNotFoundError:",
            "    _HAS_DEPS = False",
            "@unittest.skipUnless(_HAS_DEPS, 'missing')",
            "class TestExplicitNone(unittest.TestCase):",
            "    def test_ret_none(self):",
            "        if not _HAS_DEPS:",
            "            return None",
            "        self.assertIsNotNone(run_g93_full_audit)",
            "",
        ])
        rep_d1 = audit_test_loader_guard_soundness(d1_src, "tests/test_d1_ret_none.py")
        self.assertEqual(rep_d1["verdict"], "REJECT")
        self.assertIn("PG-LGV-002", rep_d1["violations"])

        d2_src = chr(10).join([
            "import unittest",
            "class TestIntraTryExcept(unittest.TestCase):",
            "    def test_silent_except_return(self):",
            "        try:",
            "            from proofgate.g93_ghostapi_crosscheck_ax_thmhash_gate import run_g93_full_audit",
            "        except ModuleNotFoundError:",
            "            return",
            "        self.assertIsNotNone(run_g93_full_audit)",
            "",
        ])
        rep_d2 = audit_test_loader_guard_soundness(d2_src, "tests/test_d2_intra_try.py")
        self.assertEqual(rep_d2["verdict"], "REJECT")
        self.assertIn("PG-LGV-002", rep_d2["violations"])

    def test_12_proofgate_cli_check_loader_vacuous_skip_and_action_runner(self) -> None:
        import contextlib, io, os
        from unittest import mock
        from proofgate.action_runner import run_from_env
        from proofgate.cli import main as omni_cli_main

        buf_st = io.StringIO()
        with contextlib.redirect_stdout(buf_st):
            rc_st = omni_cli_main(["check-loader-vacuous-skip", "--self-test", "--format", "json"])
        self.assertEqual(rc_st, 0)
        self.assertEqual(json.loads(buf_st.getvalue())["verdict"], "ACCEPT")

        buf_adv = io.StringIO()
        with contextlib.redirect_stdout(buf_adv):
            rc_adv = omni_cli_main(["check-loader-vacuous-skip", "--adversarial-demo", "--format", "json"])
        self.assertEqual(rc_adv, 1)
        adv_json = json.loads(buf_adv.getvalue())
        self.assertEqual(adv_json["verdict"], "REJECT")
        self.assertTrue({"PG-LGV-001", "PG-LGV-002", "PG-LGV-003", "PG-LGV-004"}.issubset(set(adv_json["violations"])))

        with tempfile.TemporaryDirectory() as td:
            sarif_file = Path(td) / "lgv_action.sarif.json"
            act_buf = io.StringIO()
            old_cwd = Path.cwd()
            os.chdir(_ROOT)
            try:
                with mock.patch.dict(os.environ, {"INPUT_MODE": "check-loader-vacuous-skip", "INPUT_TARGET": "tests/test_g93_ghostapi_crosscheck_ax_thmhash.py", "INPUT_FORMAT": "json", "INPUT_SARIF_OUT": str(sarif_file)}, clear=False):
                    with contextlib.redirect_stdout(act_buf):
                        rc_act = run_from_env()
            finally:
                os.chdir(old_cwd)
            self.assertEqual(rc_act, 0)
            self.assertEqual(json.loads(act_buf.getvalue())["verdict"], "ACCEPT")
            sarif_doc = json.loads(sarif_file.read_text(encoding="utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertNotIn(chr(36), json.dumps(sarif_doc))

        buf_junit = io.StringIO()
        with contextlib.redirect_stdout(buf_junit):
            rc_j = omni_cli_main(["check-loader-vacuous-skip", str(_ROOT / "tests" / "test_proofgate_g90_g93_unified_registry.py"), "--format", "junit"])
        self.assertEqual(rc_j, 0)
        self.assertIn("<testsuite", buf_junit.getvalue())

    def test_13_ci_yml_lean_kernel_replay_wires_lgv_soundness_and_passes_pg34_v3(self) -> None:
        from proofgate.pg34_v3_hardened_cache_replay_pin import audit_workflow_yaml_cli_and_olean_cache_v3
        ci_yml = (_ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        pg_yml = (_ROOT / ".github" / "workflows" / "proofgate.yml").read_text(encoding="utf-8")
        self.assertIn("formal/ProofGateLoaderGuardVacuousSkipSoundness.lean", ci_yml)
        self.assertIn("leanchecker ProofGateLoaderGuardVacuousSkipSoundness", ci_yml)
        self.assertIn("check-loader-vacuous-skip --self-test", ci_yml)
        self.assertNotIn(chr(36), ci_yml)
        wf_res = audit_workflow_yaml_cli_and_olean_cache_v3({".github/workflows/ci.yml": ci_yml, ".github/workflows/proofgate.yml": pg_yml})
        self.assertEqual(wf_res["verdict"], "ACCEPT", wf_res)

    def test_14_lean_436_kernel_replay_21_zero_axiom_declarations(self) -> None:
        import os
        from proofgate.lean_gate import check_lean_source
        from proofgate.leanchecker_bridge import discover_lean_toolchain, replay_lean_kernel
        lean_path = _ROOT / "formal" / "ProofGateLoaderGuardVacuousSkipSoundness.lean"
        lean_txt = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_txt)
        self.assertNotIn("decide", lean_txt.split("-/", 1)[-1])
        sg = check_lean_source(lean_txt, require_print_axioms=True, require_auto_implicit_false=True, check_vacuity=True, strict=True)
        self.assertEqual(sg.verdict, "ACCEPT", sg.violations)
        req_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1"
        if discover_lean_toolchain() is None:
            if req_lean:
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean binary was not found")
        else:
            rk = replay_lean_kernel(lean_path, fresh=False, require_toolchain=True)
            self.assertEqual(rk.verdict, "ACCEPT", rk.stderr_excerpt)
            tc = discover_lean_toolchain()
            assert tc is not None
            r_full = subprocess.run([str(getattr(tc, "lean_bin", None) or getattr(tc, "lean")), "--trust=0", "-DwarningAsError=true", str(lean_path)], capture_output=True, text=True, check=True)
            ax_lns = [ln for ln in r_full.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(ax_lns), 21)
            self.assertTrue(all("does not depend on any axioms" in ln for ln in ax_lns))
            rk_out = rk.stdout_full or rk.stdout_excerpt
            for forbidden in ("Classical.choice", "propext", "Quot.sound", "sorryAx"):
                self.assertNotIn(forbidden, rk_out)


if __name__ == "__main__":
    unittest.main()
