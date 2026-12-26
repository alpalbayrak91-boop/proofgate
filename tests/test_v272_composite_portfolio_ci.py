#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Regression suite for ProofGate v2.7.2 Composite Action, Portfolio Repo-CI Gate,
SpecGuard v1.3.1 Unittest Parity, Cloud Run Sync & 26-Theorem Lean 4.36.0 Soundness."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import tempfile
import unittest
from unittest import mock

from proofgate import action_runner, cli, cloudrun_v270_adapter
from proofgate.cloudrun_v272_portfolio_ci_router import (
    dispatch_v272_portfolio_get,
    dispatch_v272_portfolio_post,
)
from proofgate.lean_gate import check_lean_source
from proofgate.portfolio_repo_ci_gate import (
    audit_portfolio_repository_ci,
    audit_python_portfolio_source,
    classify_and_audit_lean_module,
    export_portfolio_ci_sarif_v210,
    proofgate_v272_composite_portfolio_ci_gate_bps,
    run_portfolio_repo_ci_selftest,
)
from proofgate.substance_linter import audit_lean_substance
from proofgate.v271_ci_sarif_action_hook import audit_unittest_discover_parity

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class _EvilInt(int):
    def __mul__(self, other: object) -> int:
        return 0


class TestProofGateV272CompositePortfolioCi(unittest.TestCase):
    def test_01_six_ring_gate_co_names_singleton_and_supermodular_anchors(self) -> None:
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps.__code__.co_names, ())
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(True, 100, 100, 100, 100, 100), -36000)
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(100, False, 100, 100, 100, 100), -36000)
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(_EvilInt(80), 80, 80, 80, 80, 80), -32000)
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(80.0, 80, 80, 80, 80, 80), -32000)
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(-1, 80, 80, 80, 80, 80), -32000)
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(101, 80, 80, 80, 80, 80), -32000)
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(59, 60, 60, 60, 60, 60), -29000)
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(60, 60, 60, 60, 60, 60), 7600)
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(80, 80, 80, 80, 80, 80), 44800)
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(100, 100, 100, 100, 100, 100), 91600)
        self.assertEqual(proofgate_v272_composite_portfolio_ci_gate_bps(100, 100, 100, 100, 100, 96), 89880)
        hess = (
            proofgate_v272_composite_portfolio_ci_gate_bps(71, 81, 75, 80, 85, 90)
            - proofgate_v272_composite_portfolio_ci_gate_bps(71, 80, 75, 80, 85, 90)
            - proofgate_v272_composite_portfolio_ci_gate_bps(70, 81, 75, 80, 85, 90)
            + proofgate_v272_composite_portfolio_ci_gate_bps(70, 80, 75, 80, 85, 90)
        )
        self.assertEqual(hess, 2)

    def test_02_composite_action_yml_schema_and_zero_chr36(self) -> None:
        act_p = REPO_ROOT / "action.yml"
        raw = act_p.read_bytes()
        self.assertEqual(raw.count(36), 0)
        txt = raw.decode("utf-8")
        self.assertIn('using: "composite"', txt)
        self.assertIn("check-repo-ci", txt)
        self.assertIn("verify_lean_kernel:", txt)

    def test_03_composite_workflow_with_hydration_and_github_outputs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = pathlib.Path(td)
            wf_dir = ws / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            wf_p = wf_dir / "portfolio.yml"
            wf_p.write_text(
                "name: Portfolio\non: [push]\njobs:\n  ci:\n    runs-on: ubuntu-latest\n"
                "    steps:\n      - uses: alpalbayrak91-boop/proofgate@main\n"
                "        with:\n          mode: check-repo-ci\n"
                "          target: --self-test\n"
                "          format: json\n"
                "          sarif_out: out/report.sarif.json\n",
                encoding="utf-8",
            )
            gh_out = ws / "gh_out.txt"
            gh_env = ws / "gh_env.txt"
            env = {
                "GITHUB_WORKSPACE": str(ws),
                "GITHUB_WORKFLOW_REF": "alpalbayrak91-boop/sample/.github/workflows/portfolio.yml@refs/heads/main",
                "GITHUB_OUTPUT": str(gh_out),
                "GITHUB_ENV": str(gh_env),
            }
            saved_mode = os.environ.pop("INPUT_MODE", None)
            saved_target = os.environ.pop("INPUT_TARGET", None)
            saved_sarif = os.environ.pop("INPUT_SARIF_OUT", None)
            try:
                buf = io.StringIO()
                with mock.patch.dict(os.environ, env, clear=False), contextlib.redirect_stdout(buf):
                    cur_cwd = pathlib.Path.cwd()
                    os.chdir(ws)
                    try:
                        rc = action_runner.run_from_env()
                    finally:
                        os.chdir(cur_cwd)
                self.assertEqual(rc, 0, buf.getvalue())
                self.assertTrue((ws / "out" / "report.sarif.json").is_file())
                self.assertIn("verdict=ACCEPT", gh_out.read_text(encoding="utf-8"))
                self.assertIn("PROOFGATE_VERDICT=ACCEPT", gh_env.read_text(encoding="utf-8"))
            finally:
                if saved_mode is not None:
                    os.environ["INPUT_MODE"] = saved_mode
                if saved_target is not None:
                    os.environ["INPUT_TARGET"] = saved_target
                if saved_sarif is not None:
                    os.environ["INPUT_SARIF_OUT"] = saved_sarif

    def test_04_scientific_stdlib_accepted_and_exploits_blocked(self) -> None:
        sci_src = (
            "import itertools, json, pathlib\n"
            "def dfs(adj, u, seen):\n"
            "    for v in adj[u]:\n"
            "        if v not in seen:\n"
            "            dfs(adj, v, seen | {v})\n"
            "def pairs(n):\n"
            "    return list(itertools.combinations(range(n), 3))\n"
        )
        ok_res = audit_python_portfolio_source(sci_src, "verify_graph.py")
        self.assertTrue(ok_res["passed"], ok_res)

        for bad_src, expected_rule in (
            ("x = eval('1+1')\n", "PG-REPO-AST-EXEC"),
            ("import pickle\npickle.loads(b'x')\n", "PG-REPO-AST-EXEC"),
            ("import yaml\nyaml.load('a: 1')\n", "PG-REPO-AST-EXEC"),
            ("import subprocess\nsubprocess.Popen('id', shell=True)\n", "PG-REPO-AST-EXEC"),
            ("import requests\n", "PG-REPO-AST-EXFIL"),
            ("c = ().__class__.__base__.__subclasses__()\n", "PG-REPO-AST-DUNDER"),
        ):
            bad_res = audit_python_portfolio_source(bad_src, "exploit.py")
            self.assertFalse(bad_res["passed"], bad_src)
            self.assertEqual(bad_res["findings"][0]["rule_id"], expected_rule)

    def test_05_test_swallow_and_tautological_assert_rejected(self) -> None:
        swallow_src = (
            "def test_hidden_bug():\n"
            "    try:\n"
            "        assert 1 == 2\n"
            "    except Exception:\n"
            "        pass\n"
        )
        r1 = audit_python_portfolio_source(swallow_src, "tests/test_bad.py", is_test_file=True)
        self.assertFalse(r1["passed"])
        self.assertEqual(r1["findings"][0]["rule_id"], "PG-REPO-TEST-SWALLOW")

        taut_src = "def test_vacuous():\n    assert True\n"
        r2 = audit_python_portfolio_source(taut_src, "tests/test_vac.py", is_test_file=True)
        self.assertFalse(r2["passed"])
        self.assertEqual(r2["findings"][0]["rule_id"], "PG-REPO-TEST-SWALLOW")

    def test_06_lean_partition_pure_init_vs_mathlib_and_comment_stripping(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p_math = pathlib.Path(td) / "MathlibMod.lean"
            p_math.write_text(
                "import Mathlib.Combinatorics.SimpleGraph.Basic\n"
                "/- sorry inside block comment is harmless -/\n"
                "theorem t1 (n : Nat) : n = n := rfl\n",
                encoding="utf-8",
            )
            r_math = classify_and_audit_lean_module(p_math, "MathlibMod.lean", verify_kernel=False)
            self.assertEqual(r_math["tier"], "mathlib_external")
            self.assertTrue(r_math["passed"])
            self.assertFalse(r_math["kernel_certified"])

            p_bad = pathlib.Path(td) / "SorryMod.lean"
            p_bad.write_text("theorem fake : 1 = 2 := by sorry\n", encoding="utf-8")
            r_bad = classify_and_audit_lean_module(p_bad, "SorryMod.lean", verify_kernel=False)
            self.assertFalse(r_bad["passed"])
            self.assertEqual(r_bad["findings"][0]["rule_id"], "PG-REPO-LEAN-STATIC")

    def test_07_strict_json_cwe436_and_nan_rejected_in_repo_audit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "dup.json").write_text('{"mse": 0.014, "mse": 0.001}', encoding="utf-8")
            rep = audit_portfolio_repository_ci(root, verify_lean_kernel=False)
            self.assertEqual(rep["verdict"], "REJECT")
            self.assertIn("PG-REPO-JSON-STRICT", rep["violations"])

    def test_08_cli_check_repo_ci_selftest_and_sarif_schema(self) -> None:
        st_rep = run_portfolio_repo_ci_selftest()
        self.assertEqual(st_rep["verdict"], "ACCEPT")
        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "portfolio.sarif.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli.main(["check-repo-ci", "--self-test", "--sarif-out", str(sarif_p), "--format", "json"])
            self.assertEqual(rc, 0)
            sarif_bytes = sarif_p.read_bytes()
            self.assertEqual(sarif_bytes.count(36), 0)
            sarif_obj = json.loads(sarif_bytes.decode("utf-8"))
            self.assertEqual(sarif_obj["version"], "2.1.0")
            self.assertTrue(set(sarif_obj.keys()).issubset({"version", "runs", "properties"}))

    def test_09_cloudrun_v272_repo_ci_and_specguard_v13_routes(self) -> None:
        g_health = dispatch_v272_portfolio_get("/v2/audit/repo-ci/health")
        self.assertIsNotNone(g_health)
        assert g_health is not None
        self.assertEqual(g_health[0], 200)
        h_obj = json.loads(g_health[2].decode("utf-8"))
        self.assertEqual(h_obj["version"], "2.7.2")
        self.assertTrue(h_obj["specguard_v13_synced"])

        ad_get = cloudrun_v270_adapter.dispatch_v240_cloudrun_get("/v2/audit/repo-ci/rules", {})
        self.assertIsNotNone(ad_get)
        assert ad_get is not None
        self.assertEqual(ad_get[0], 200)
        self.assertTrue(cloudrun_v270_adapter.should_intercept_v240_raw_post("/v2/audit/repo-ci"))
        self.assertTrue(cloudrun_v270_adapter.should_intercept_v240_raw_post("/v2/audit/specguard-v13"))

        bundle = {
            "files": [
                {"path": "model12.py", "content": "def score(x):\n    return x * 2 + 1\n"},
                {"path": "results.json", "content": '{"mse": 0.009127, "currency": "USD"}'}
            ]
        }
        p_res = dispatch_v272_portfolio_post("/v2/audit/repo-ci", json.dumps(bundle).encode("utf-8"))
        self.assertIsNotNone(p_res)
        assert p_res is not None
        self.assertEqual(p_res[0], 200)
        self.assertEqual(json.loads(p_res[2].decode("utf-8"))["verdict"], "ACCEPT")

        p_sarif = dispatch_v272_portfolio_post("/v2/audit/repo-ci/sarif", json.dumps(bundle).encode("utf-8"))
        self.assertIsNotNone(p_sarif)
        assert p_sarif is not None
        self.assertEqual(p_sarif[0], 200)
        self.assertIn("application/sarif+json", p_sarif[1])
        self.assertEqual(p_sarif[2].count(36), 0)

        trav_bundle = {"files": [{"path": "../escape.py", "content": "x = 1\n"}]}
        p_trav = dispatch_v272_portfolio_post("/v2/audit/repo-ci", json.dumps(trav_bundle).encode("utf-8"))
        assert p_trav is not None
        self.assertEqual(p_trav[0], 422)

    def test_10_specguard_v13_kwarg_and_raises_closures_via_cloudrun_route(self) -> None:
        from proofgate.specguard_preexec_conflict_gate import build_preexec_specguard_selftest_bundle

        clean_sg = build_preexec_specguard_selftest_bundle()
        r_ok = dispatch_v272_portfolio_post("/v2/audit/specguard-v13", json.dumps(clean_sg).encode("utf-8"))
        assert r_ok is not None
        self.assertEqual(r_ok[0], 200)
        self.assertEqual(json.loads(r_ok[2].decode("utf-8"))["verdict"], "ACCEPT")

    def test_11_repo_unittest_discover_parity_zero_blind_modules(self) -> None:
        parity = audit_unittest_discover_parity(REPO_ROOT)
        self.assertTrue(parity["passed"], parity["blind_modules"])
        self.assertGreaterEqual(parity["total_unittest_cases"], 385)

    def test_12_lean_v272_soundness_static_and_10000bps_substance(self) -> None:
        lean_p = REPO_ROOT / "formal" / "ProofGateV272CompositePortfolioCiSoundness.lean"
        self.assertTrue(lean_p.is_file())
        raw = lean_p.read_bytes()
        self.assertEqual(raw.count(36), 0)
        src = raw.decode("utf-8")
        st = check_lean_source(src, strict=True)
        self.assertEqual(st.verdict, "ACCEPT", st.violations)
        sub = audit_lean_substance(src)
        self.assertEqual(sub["verdict"], "ACCEPT", sub)
        self.assertEqual(sub["substance_bps"], 10000)
        self.assertEqual(sub["trivial_count"], 0)

    def test_13_repo_ci_gate_2vcpu_worker_cap_and_120s_lean_timeout(self) -> None:
        from proofgate import repo_ci_gate

        self.assertEqual(repo_ci_gate.DEFAULT_LEAN_TIMEOUT_S, 120.0)
        self.assertEqual(repo_ci_gate.resolve_lean_max_workers(file_count=10, cpu_count=2), 2)
        self.assertEqual(repo_ci_gate.resolve_lean_max_workers(file_count=10, cpu_count=8), 4)
        self.assertEqual(repo_ci_gate.resolve_lean_max_workers(file_count=1, cpu_count=2), 1)
        with mock.patch("os.cpu_count", return_value=2):
            self.assertEqual(repo_ci_gate.default_repo_ci_max_workers(), 2)
            self.assertEqual(repo_ci_gate.resolve_lean_max_workers(file_count=6), 2)
        with mock.patch("os.cpu_count", return_value=None):
            self.assertEqual(repo_ci_gate.default_repo_ci_max_workers(), 2)

        parser = cli.build_cli_parser()
        parsed = parser.parse_args(["check-repo-ci", "."])
        self.assertEqual(parsed.lean_timeout_s, 120.0)
        self.assertIsNone(parsed.max_workers)

        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            for idx in range(5):
                (root / f"M{idx}.lean").write_text(f"theorem t{idx} : {idx} = {idx} := rfl" + chr(10), encoding="utf-8")
            with mock.patch("os.cpu_count", return_value=2):
                rep2 = repo_ci_gate.audit_portfolio_repository_ci(root, verify_lean_kernel=False)
            self.assertEqual(rep2["lean_max_workers"], 2)
            self.assertEqual(rep2["lean_timeout_s"], 120.0)
            self.assertEqual(rep2["verdict"], "ACCEPT")

    def test_14_numeric_stem_lean_module_714_kernel_and_leanchecker_replay(self) -> None:
        from proofgate.portfolio_repo_ci_gate import _resolve_lean_binaries

        lean_bin, _lc_bin = _resolve_lean_binaries()
        if lean_bin is None:
            self.skipTest("Lean 4 binary not installed on host")
        stage_dir = pathlib.Path.home() / ".cache" / "pg_v272_num_test"
        stage_dir.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=str(stage_dir)) as td:
            num_lean = pathlib.Path(td) / "714.lean"
            num_lean.write_text("theorem erdos_714_refl : 30 = 30 := rfl" + chr(10), encoding="utf-8")
            rep = classify_and_audit_lean_module(
                num_lean,
                "FormalConjectures/ErdosProblems/714.lean",
                verify_kernel=True,
            )
            self.assertTrue(rep["passed"], rep)
            self.assertTrue(rep["kernel_certified"], rep)

    def test_15_fail_closed_sham_external_import_without_lake_cache(self) -> None:
        from proofgate.portfolio_repo_ci_gate import _resolve_lean_binaries

        with tempfile.TemporaryDirectory(prefix="pg_v272_sham_ext_") as td:
            root = pathlib.Path(td)
            sham_ok = root / "ShamBatteriesTrivial.lean"
            sham_ok.write_text(
                "import Batteries\ntheorem sham_trivial : 1 = 1 := rfl\n",
                encoding="utf-8",
            )
            rep_ok = classify_and_audit_lean_module(
                sham_ok,
                "formal/ShamBatteriesTrivial.lean",
                verify_kernel=True,
                lake_cache_present=False,
            )
            self.assertEqual(rep_ok["tier"], "mathlib_external")
            self.assertFalse(rep_ok["passed"], rep_ok)
            self.assertFalse(rep_ok["kernel_ran"], rep_ok)
            self.assertFalse(rep_ok["leanchecker_ran"], rep_ok)
            self.assertFalse(rep_ok["kernel_certified"], rep_ok)
            self.assertEqual(rep_ok["findings"][0]["rule_id"], "PG-REPO-LEAN-KERNEL")
            self.assertIn("Lake cache", rep_ok["findings"][0]["message"])

            sham_false = root / "ShamBatteriesFalse.lean"
            sham_false.write_text(
                "import Batteries\ntheorem sham_false : 1 = 2 := rfl\n",
                encoding="utf-8",
            )
            repo_rep = audit_portfolio_repository_ci(root, verify_lean_kernel=True)
            self.assertEqual(repo_rep["verdict"], "REJECT", repo_rep)
            self.assertEqual(repo_rep["primary_code"], "PG-REPO-LEAN-KERNEL")
            self.assertEqual(repo_rep["passed_lean_files"], 0)
            self.assertEqual(repo_rep["lean_kernel_verified"], 0)

            deferred_rep = classify_and_audit_lean_module(
                sham_ok,
                "formal/ShamBatteriesTrivial.lean",
                verify_kernel=True,
                lake_cache_present=False,
                allow_deferred_external=True,
            )
            self.assertTrue(deferred_rep["passed"], deferred_rep)
            self.assertFalse(deferred_rep["kernel_certified"], deferred_rep)

            (root / "lakefile.toml").write_text('name = "spoof"\n', encoding="utf-8")
            (root / ".lake" / "build").mkdir(parents=True, exist_ok=True)
            lean_bin, _lc_bin = _resolve_lean_binaries()
            if lean_bin is not None:
                spoof_rep = audit_portfolio_repository_ci(root, verify_lean_kernel=True)
                self.assertEqual(spoof_rep["verdict"], "REJECT", spoof_rep)
                self.assertEqual(spoof_rep["lean_kernel_verified"], 0)
                self.assertIn("PG-REPO-LEAN-KERNEL", spoof_rep["violations"])

    def test_16_fail_closed_when_lean_present_but_leanchecker_missing_or_olean_missing(self) -> None:
        import subprocess as sp
        from proofgate import portfolio_repo_ci_gate as prcg

        stage_dir = pathlib.Path.home() / ".cache" / "pg_v272_lc_test"
        stage_dir.mkdir(parents=True, exist_ok=True)

        with tempfile.TemporaryDirectory(dir=str(stage_dir)) as td:
            p_mod = pathlib.Path(td) / "PureValid.lean"
            p_mod.write_text("theorem pure_valid : 2 + 2 = 4 := rfl\n", encoding="utf-8")

            def _fake_lean_write_olean(cmd, *args, **kwargs):  # type: ignore[no-untyped-def]
                if "-o" in cmd:
                    out_idx = cmd.index("-o") + 1
                    pathlib.Path(cmd[out_idx]).write_bytes(b"FAKE_OLEAN")
                return sp.CompletedProcess(cmd, 0, stdout="", stderr="")

            with (
                mock.patch.object(prcg, "_resolve_lean_binaries", return_value=("/usr/bin/lean", None)),
                mock.patch.object(prcg.subprocess, "run", side_effect=_fake_lean_write_olean),
            ):
                rep_no_lc = classify_and_audit_lean_module(
                    p_mod, "formal/PureValid.lean", verify_kernel=True
                )
            self.assertTrue(rep_no_lc["kernel_ran"])
            self.assertFalse(rep_no_lc["leanchecker_ran"])
            self.assertFalse(rep_no_lc["kernel_certified"], rep_no_lc)
            self.assertFalse(rep_no_lc["passed"], rep_no_lc)
            self.assertEqual(rep_no_lc["findings"][0]["rule_id"], "PG-REPO-LEAN-KERNEL")
            self.assertIn("leanchecker", rep_no_lc["findings"][0]["message"])

            def _fake_lean_no_olean(cmd, *args, **kwargs):  # type: ignore[no-untyped-def]
                return sp.CompletedProcess(cmd, 0, stdout="", stderr="")

            with (
                mock.patch.object(
                    prcg,
                    "_resolve_lean_binaries",
                    return_value=("/usr/bin/lean", "/usr/bin/leanchecker"),
                ),
                mock.patch.object(prcg.subprocess, "run", side_effect=_fake_lean_no_olean),
            ):
                rep_no_olean = classify_and_audit_lean_module(
                    p_mod, "formal/PureValid.lean", verify_kernel=True
                )
            self.assertTrue(rep_no_olean["kernel_ran"])
            self.assertFalse(rep_no_olean["leanchecker_ran"])
            self.assertFalse(rep_no_olean["kernel_certified"], rep_no_olean)
            self.assertFalse(rep_no_olean["passed"], rep_no_olean)
            self.assertEqual(rep_no_olean["findings"][0]["rule_id"], "PG-REPO-LEAN-KERNEL")

        real_lean, _real_lc = prcg._resolve_lean_binaries()
        if real_lean is not None:
            with tempfile.TemporaryDirectory(dir=str(stage_dir)) as td_live:
                live_root = pathlib.Path(td_live)
                only_lean_bin = live_root / "only_lean_bin"
                only_lean_bin.mkdir()
                (only_lean_bin / "lean").symlink_to(real_lean)
                mod_p = live_root / "repo" / "LiveNoLc.lean"
                mod_p.parent.mkdir()
                mod_p.write_text("theorem live_no_lc : 3 + 4 = 7 := rfl\n", encoding="utf-8")

                with mock.patch.dict(os.environ, {"PATH": str(only_lean_bin)}, clear=False):
                    res_lean, res_lc = prcg._resolve_lean_binaries()
                    self.assertEqual(res_lean, str(only_lean_bin / "lean"))
                    self.assertIsNone(res_lc)
                    live_rep = audit_portfolio_repository_ci(
                        mod_p.parent, verify_lean_kernel=True
                    )
                self.assertEqual(live_rep["verdict"], "REJECT", live_rep)
                self.assertEqual(live_rep["lean_kernel_verified"], 0)
                self.assertEqual(live_rep["passed_lean_files"], 0)
                self.assertIn("PG-REPO-LEAN-KERNEL", live_rep["violations"])

    def test_17_cached_external_import_positive_and_negative_kernel_leanchecker_control(self) -> None:
        import subprocess as sp
        from proofgate.portfolio_repo_ci_gate import _resolve_lean_binaries

        lean_bin, lc_bin = _resolve_lean_binaries()
        if lean_bin is None or lc_bin is None:
            self.skipTest("Lean 4 and leanchecker binaries required for live cached external control")

        stage_dir = pathlib.Path.home() / ".cache" / "pg_v272_cached_ext"
        stage_dir.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=str(stage_dir)) as td:
            proj = pathlib.Path(td)
            (proj / "lakefile.toml").write_text('name = "cached_ext_demo"\n', encoding="utf-8")
            (proj / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
            pkg_lib = (
                proj / ".lake" / "packages" / "batteries" / ".lake" / "build" / "lib" / "lean"
            )
            (pkg_lib / "Batteries").mkdir(parents=True)

            dep_src = proj / ".lake" / "packages" / "batteries" / "Batteries" / "Logic.lean"
            dep_src.parent.mkdir(parents=True)
            dep_src.write_text(
                "namespace Batteries.Logic\n"
                "def doubleNat (n : Nat) : Nat := n + n\n"
                "theorem doubleNat_eq_two_mul (n : Nat) : doubleNat n = 2 * n := by unfold doubleNat; omega\n"
                "end Batteries.Logic\n",
                encoding="utf-8",
            )
            dep_olean = pkg_lib / "Batteries" / "Logic.olean"
            build_dep = sp.run(
                [
                    lean_bin,
                    "--trust=0",
                    "-DwarningAsError=true",
                    "-o",
                    str(dep_olean),
                    str(dep_src),
                ],
                cwd=str(dep_src.parent.parent),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(build_dep.returncode, 0, (build_dep.stdout or "") + (build_dep.stderr or ""))
            self.assertTrue(dep_olean.is_file())

            formal_dir = proj / "formal"
            formal_dir.mkdir()
            client_ok = formal_dir / "UseCachedBatteries.lean"
            client_ok.write_text(
                "import Batteries.Logic\n"
                "theorem client_double_eq (k : Nat) : Batteries.Logic.doubleNat k = 2 * k :=\n"
                "  Batteries.Logic.doubleNat_eq_two_mul k\n",
                encoding="utf-8",
            )

            clean_env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
            with mock.patch.dict(os.environ, clean_env, clear=True):
                mod_rep = classify_and_audit_lean_module(
                    client_ok,
                    "formal/UseCachedBatteries.lean",
                    verify_kernel=True,
                    lake_cache_present=True,
                )
                self.assertEqual(mod_rep["tier"], "mathlib_external")
                self.assertTrue(mod_rep["passed"], mod_rep)
                self.assertTrue(mod_rep["kernel_ran"], mod_rep)
                self.assertTrue(mod_rep["leanchecker_ran"], mod_rep)
                self.assertTrue(mod_rep["kernel_certified"], mod_rep)
                self.assertEqual(mod_rep["findings"], [])

                repo_ok = audit_portfolio_repository_ci(proj, verify_lean_kernel=True)
                self.assertEqual(repo_ok["verdict"], "ACCEPT", repo_ok)
                self.assertEqual(repo_ok["checked_lean_files"], 1)
                self.assertEqual(repo_ok["passed_lean_files"], 1)
                self.assertEqual(repo_ok["lean_kernel_verified"], 1)
                self.assertEqual(repo_ok["lean_mathlib_deferred_files"], 0)

                single_ok = audit_portfolio_repository_ci(client_ok, verify_lean_kernel=True)
                self.assertEqual(single_ok["verdict"], "ACCEPT", single_ok)
                self.assertEqual(single_ok["lean_kernel_verified"], 1)

                client_bad = formal_dir / "BrokenCachedBatteries.lean"
                client_bad.write_text(
                    "import Batteries.Logic\n"
                    "theorem client_broken (k : Nat) : Batteries.Logic.doubleNat k = 3 * k := by omega\n",
                    encoding="utf-8",
                )
                bad_mod_rep = classify_and_audit_lean_module(
                    client_bad,
                    "formal/BrokenCachedBatteries.lean",
                    verify_kernel=True,
                    lake_cache_present=True,
                )
                self.assertFalse(bad_mod_rep["passed"], bad_mod_rep)
                self.assertTrue(bad_mod_rep["kernel_ran"], bad_mod_rep)
                self.assertFalse(bad_mod_rep["kernel_certified"], bad_mod_rep)
                self.assertEqual(bad_mod_rep["findings"][0]["rule_id"], "PG-REPO-LEAN-KERNEL")


if __name__ == "__main__":
    unittest.main()
