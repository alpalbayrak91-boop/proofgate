#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pytest & Unittest Suite for ProofGate G5.3 (`FLEX-202612020916-06600E` & `FLEX-202611301904-2B8AD7`).

Verifies:
1. CLI wiring (`check-unified1056-sarif`, `unified1056-sarif`, `junk-value-linter`,
   `check-g53-meta-minif2f`, `g53-meta-minif2f`, and `check-meta-v2 --minif2f-benchmark`).
2. GitHub Action runner wiring (`proofgate/action_runner.py`: `ALLOWED_ACTION_MODES`,
   `SARIF_OUT_MODES`, `--self-test` dispatch, and fail-closed option-injection / path-traversal checks).
3. 3-tier miniF2F empirical benchmark (`327` items = `80` faithfulness pairs + `244` test-split
   problems + `3` `MiniF2F/Valid` formalization bugs `amc12a_2020_p13`, `aime_1988_p3`, `imo_1967_p3`).
4. FastAPI & Cloud Run mounting of `/v1/audit/meta-v2/health`, `/v1/audit/meta-v2/rules`,
   `POST /v1/audit/meta-v2`, `POST /v1/audit/meta-v2/sarif`, `POST /v1/audit/meta-v2/benchmark`,
   and `POST /v1/audit/meta-v2/minif2f-benchmark` (17 canonical G5.2+G5.3 routes + 1 extra route).
5. Zero-authority Pure-AST 6-slot gate `proofgate_g53_cli_action_metav2_minif2f_gate_bps`
   (`__code__.co_names == ()`, canonical witness `(1, 1, 1056, 17, 327, 1) -> 69800` bps,
   5,000 deterministic property-based test trials, and KURAL-3 `chr(36) == 0`).
"""
from __future__ import annotations

import ast
import contextlib
import inspect
import io
import json
import os
import pathlib
import random
import sys
import tempfile
import unittest
from unittest import mock

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
_VENDI_SRC = _REPO_ROOT / "alplab-vendi-ast-synth" / "src"
for _p in (_REPO_ROOT, _VENDI_SRC):
    if _p.exists() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from proofgate import action_runner, cli
from vitrin.proofgate_g52_live_tvg_and_unified1056_router import (
    build_proofgate_live_g52_fastapi_app,
    dispatch_g52_cloudrun_get,
    dispatch_g52_cloudrun_post,
)
from vitrin.proofgate_g53_cli_action_metav2_minif2f_bridge import (
    G53_CLI_SUBCOMMANDS,
    G53_FORMAL_PROOF,
    G53_META_V2_CANONICAL_GET_ROUTES,
    G53_META_V2_CANONICAL_POST_ROUTES,
    G53_META_V2_EXTRA_POST_ROUTES,
    G53_TOPIC_ID,
    G53_VERSION,
    G53_WORK_ITEMS,
    MINIF2F_VALID_3_BUGS_CORPUS,
    audit_unified1056_and_metav2_submission,
    build_g53_metav2_fastapi_router,
    dispatch_g53_metav2_http,
    mount_g53_metav2_on_fastapi,
    probe_g53_meta_v2_asgi_routes,
    proofgate_g53_cli_action_metav2_minif2f_gate_bps,
    run_g53_adversarial_demo,
    run_g53_minif2f_benchmark,
    run_g53_self_test,
    verify_g53_cli_and_action_wiring,
)


class TestProofGateG53CliActionMetaV2Minif2f(unittest.TestCase):
    def test_01_cli_and_action_runner_wiring_verification(self) -> None:
        wiring = verify_g53_cli_and_action_wiring()
        self.assertEqual(wiring["cli_subcmds_ok"], 1)
        self.assertEqual(wiring["action_modes_ok"], 1)
        self.assertEqual(tuple(wiring["registered_cli_subcommands"]), G53_CLI_SUBCOMMANDS)
        self.assertEqual(tuple(wiring["registered_action_modes"]), G53_CLI_SUBCOMMANDS)
        for mode in G53_CLI_SUBCOMMANDS:
            self.assertIn(mode, action_runner.ALLOWED_ACTION_MODES)
            self.assertIn(mode, action_runner.SARIF_OUT_MODES)

    def test_02_cli_subcommands_selftest_adversarial_minif2f_and_sarif(self) -> None:
        for subcmd in ("check-unified1056-sarif", "junk-value-linter", "check-g53-meta-minif2f"):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli.main([subcmd, "--self-test"])
            self.assertEqual(rc, 0)
            out_txt = buf.getvalue()
            self.assertEqual(out_txt.encode("utf-8").count(36), 0)
            doc = json.loads(out_txt)
            self.assertEqual(doc["verdict"], "ACCEPT")
            self.assertEqual(doc["gate_bps"], 69800)

        # Adversarial demo via CLI returns exit code 1 and REJECT
        buf_adv = io.StringIO()
        with contextlib.redirect_stdout(buf_adv):
            rc_adv = cli.main(["check-unified1056-sarif", "--adversarial-demo"])
        self.assertEqual(rc_adv, 1)
        doc_adv = json.loads(buf_adv.getvalue())
        self.assertEqual(doc_adv["verdict"], "REJECT")
        self.assertGreaterEqual(doc_adv["unified1056_undischarged_count"], 1)

        # miniF2F benchmark via check-unified1056-sarif and check-meta-v2
        for cmd_args in (
            ["check-unified1056-sarif", "--minif2f-benchmark"],
            ["check-meta-v2", "--minif2f-benchmark"],
        ):
            buf_mf = io.StringIO()
            with contextlib.redirect_stdout(buf_mf):
                rc_mf = cli.main(cmd_args)
            self.assertEqual(rc_mf, 0)
            doc_mf = json.loads(buf_mf.getvalue())
            self.assertEqual(doc_mf["verdict"], "ACCEPT")
            self.assertEqual(doc_mf["total_minif2f_items_evaluated"], 327)
            self.assertEqual(doc_mf["gate_bps"], 69800)

        # ASGI router probe via CLI
        buf_pr = io.StringIO()
        with contextlib.redirect_stdout(buf_pr):
            rc_pr = cli.main(["check-unified1056-sarif", "--asgi-router-probe"])
        self.assertEqual(rc_pr, 0)
        doc_pr = json.loads(buf_pr.getvalue())
        self.assertTrue(doc_pr["ok"])
        self.assertEqual(doc_pr["canonical_route_count"], 5)

    def test_03_action_runner_env_dispatch_and_sarif_out(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            sarif_path = pathlib.Path(tmpdir) / "g53_action_out.sarif.json"
            env_Clean = {
                "INPUT_MODE": "check-unified1056-sarif",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "sarif",
                "INPUT_SARIF_OUT": str(sarif_path),
            }
            buf = io.StringIO()
            with mock.patch.dict(os.environ, env_Clean, clear=True), contextlib.redirect_stdout(buf):
                rc = action_runner.run_from_env()
            self.assertEqual(rc, 0)
            self.assertTrue(sarif_path.is_file())
            sarif_txt = sarif_path.read_text(encoding="utf-8")
            self.assertEqual(sarif_txt.encode("utf-8").count(36), 0)
            sarif_doc = json.loads(sarif_txt)
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertEqual(len(sarif_doc["runs"]), 2)

            # Option injection on INPUT_SARIF_OUT is rejected fail-closed
            env_inj = {
                "INPUT_MODE": "check-unified1056-sarif",
                "INPUT_TARGET": "--self-test",
                "INPUT_SARIF_OUT": "--malicious-flag",
            }
            buf_inj = io.StringIO()
            with mock.patch.dict(os.environ, env_inj, clear=True), contextlib.redirect_stdout(buf_inj):
                rc_inj = action_runner.run_from_env()
            self.assertEqual(rc_inj, 1)
            self.assertIn("REJECT_ACTION_OPTION_INJECTION", buf_inj.getvalue())

    def test_04_three_tier_minif2f_benchmark_327_items(self) -> None:
        rep = run_g53_minif2f_benchmark()
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertEqual(rep["total_minif2f_items_evaluated"], 327)
        self.assertEqual(rep["unified1056_total_rules"], 1056)
        self.assertEqual(rep["gate_bps"], 69800)

        t1 = rep["tier1_minif2f_80_faithfulness"]
        self.assertEqual(t1["total_items"], 80)
        self.assertEqual(t1["faithful_count"], 40)
        self.assertEqual(t1["unfaithful_count"], 40)
        self.assertEqual(t1["sorry_skeleton_caught"], 80)
        self.assertEqual(t1["judge_metrics"]["triple_unanimous_fc_accuracy"], 1.0)
        self.assertEqual(t1["judge_metrics"]["triple_unanimous_fc_fpr"], 0.0)

        t2 = rep["tier2_minif2f_244_test_split"]
        self.assertEqual(t2["total_items"], 244)
        self.assertEqual(t2["sorry_skeleton_caught"], 244)
        self.assertGreater(t2["mean_latency_us"], 0.0)

        t3 = rep["tier3_minif2f_valid_3_formalization_bugs"]
        self.assertEqual(t3["total_bugs"], 3)
        self.assertEqual(t3["caught_count"], 3)
        self.assertEqual(t3["recall"], 1.0)
        bug_ids = [c["problem_id"] for c in t3["cases"]]
        self.assertEqual(bug_ids, ["amc12a_2020_p13", "aime_1988_p3", "imo_1967_p3"])

    def test_05_fastapi_and_cloudrun_metav2_routes(self) -> None:
        probe = probe_g53_meta_v2_asgi_routes()
        self.assertTrue(probe["ok"])
        self.assertEqual(probe["canonical_route_count"], 5)
        self.assertTrue(probe["zero_chr36_verified"])

        # Verify Cloud Run stdlib dispatchers in G5.2 router delegate /v1/audit/meta-v2*
        for get_path in G53_META_V2_CANONICAL_GET_ROUTES:
            got = dispatch_g52_cloudrun_get(get_path)
            self.assertIsNotNone(got)
            st, doc = got  # type: ignore[misc]
            self.assertEqual(st, 200)
            self.assertEqual(json.dumps(doc).encode("utf-8").count(36), 0)

        st_mf, doc_mf = dispatch_g52_cloudrun_post("/v1/audit/meta-v2/minif2f-benchmark", {})  # type: ignore[misc]
        self.assertEqual(st_mf, 200)
        self.assertEqual(doc_mf["total_minif2f_items_evaluated"], 327)

        # Verify FastAPI router mounting on build_proofgate_live_g52_fastapi_app()
        app = build_proofgate_live_g52_fastapi_app()
        mount_g53_metav2_on_fastapi(app)
        mounted = {getattr(r, "path", "") for r in app.routes}
        for p in G53_META_V2_CANONICAL_GET_ROUTES + G53_META_V2_CANONICAL_POST_ROUTES + G53_META_V2_EXTRA_POST_ROUTES:
            self.assertIn(p, mounted, f"Missing route {p} on FastAPI app")

    def test_06_deploy_proofgate_live_app_mounts_g53_metav2(self) -> None:
        live_dir = pathlib.Path.home() / "dunyalab" / "deploy" / "proofgate_live"
        if not (live_dir / "app.py").is_file():
            self.skipTest("deploy/proofgate_live/app.py not present in this checkout")
        if str(live_dir) not in sys.path:
            sys.path.insert(0, str(live_dir))
        import importlib
        import app as live_app  # type: ignore
        importlib.reload(live_app)

        fa = live_app.create_fastapi_app()
        paths = {getattr(r, "path", "") for r in fa.routes}
        for req_path in G53_META_V2_CANONICAL_GET_ROUTES + G53_META_V2_CANONICAL_POST_ROUTES + G53_META_V2_EXTRA_POST_ROUTES:
            self.assertIn(req_path, paths, f"Missing G5.3 route {req_path} in deploy/proofgate_live/app.py:create_fastapi_app()")

    def test_07_pure_ast_gate_69800_bps_and_5000_pbt_trials(self) -> None:
        fn = proofgate_g53_cli_action_metav2_minif2f_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        src = inspect.getsource(fn)
        self.assertEqual(src.encode("utf-8").count(36), 0)
        tree = ast.parse(src)
        forbidden = (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While)
        bad = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)]
        self.assertEqual(bad, [])

        # Canonical witness -> 69800 bps
        self.assertEqual(fn(1, 1, 1056, 17, 327, 1), 69800)
        # Monotonicity in minif2f_total_evaluated >= 327
        self.assertEqual(fn(1, 1, 1056, 17, 328, 1), 69830)
        # Fail-closed boundaries
        self.assertEqual(fn(0, 1, 1056, 17, 327, 1), 0)
        self.assertEqual(fn(1, 0, 1056, 17, 327, 1), 0)
        self.assertEqual(fn(1, 1, 1055, 17, 327, 1), 0)
        self.assertEqual(fn(1, 1, 1056, 16, 327, 1), 0)
        self.assertEqual(fn(1, 1, 1056, 17, 326, 1), 0)
        self.assertEqual(fn(1, 1, 1056, 17, 327, 0), 0)
        self.assertEqual(fn(True, 1, 1056, 17, 327, 1), 0)  # type: ignore[arg-type]
        self.assertEqual(fn(1, 1, 1056, 17, 327, False), 0)  # type: ignore[arg-type]
        self.assertEqual(fn("1", 1, 1056, 17, 327, 1), 0)  # type: ignore[arg-type]

        rng = random.Random(20261202)
        for _ in range(5000):
            c = rng.choice([0, 1, 2])
            a = rng.choice([0, 1, 2])
            u = rng.choice([0, 1055, 1056, 1057])
            r = rng.choice([12, 16, 17, 18])
            m = rng.randint(0, 500)
            k = rng.choice([0, 1, 2])
            val = fn(c, a, u, r, m, k)
            if c == 1 and a == 1 and u == 1056 and r == 17 and m >= 327 and k == 1:
                self.assertEqual(val, 69800 + (m - 327) * 30)
            else:
                self.assertEqual(val, 0)

    def test_08_lean4_proof_file_kural3_and_theorem_inventory(self) -> None:
        lean_path = _REPO_ROOT / G53_FORMAL_PROOF
        self.assertTrue(lean_path.is_file(), f"Missing {lean_path}")
        lean_txt = lean_path.read_text(encoding="utf-8")
        self.assertEqual(lean_txt.encode("utf-8").count(36), 0)
        self.assertNotIn("sorry", lean_txt)
        for idx in range(1, 19):
            self.assertIn(f"theorem thm{idx:02d}_", lean_txt)
            self.assertIn(f"#print axioms thm{idx:02d}_", lean_txt)


if __name__ == "__main__":
    unittest.main()
