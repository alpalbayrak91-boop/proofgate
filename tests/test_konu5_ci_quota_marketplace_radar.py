"""Tests for KONU-5 ProofGate v2.1.0 CI Quota, Ceiling-Rounding, Bayesian Forecast & Marketplace Gate."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import tempfile
import unittest
from unittest import mock

from proofgate.action_runner import ALLOWED_ACTION_MODES, run_from_env
from proofgate.ci_quota_marketplace_radar import (
    MARKETPLACE_MAX_DESCRIPTION_LEN,
    audit_action_yml_marketplace,
    ceil_billed_minutes,
    compute_job_cost_micro_usd,
    evaluate_ecosystem_funding_gates,
    evaluate_workflow_batching_savings,
    forecast_monthly_ci_quota_bayesian,
    run_konu5_ci_quota_self_test,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


class TestKonu5CiQuotaMarketplaceRadar(unittest.TestCase):
    def test_ceil_billed_minutes_subadditivity_and_boundaries(self) -> None:
        self.assertEqual(ceil_billed_minutes(0), 0)
        self.assertEqual(ceil_billed_minutes(1), 1)
        self.assertEqual(ceil_billed_minutes(60), 1)
        self.assertEqual(ceil_billed_minutes(61), 2)
        for a in (0, 1, 4, 12, 30, 59, 60, 61, 95, 120):
            for b in (0, 1, 4, 12, 29, 30, 59, 60, 61, 119):
                self.assertLessEqual(
                    ceil_billed_minutes(a + b),
                    ceil_billed_minutes(a) + ceil_billed_minutes(b),
                )

    def test_public_vs_private_and_larger_runner_billing(self) -> None:
        pub_std = compute_job_cost_micro_usd("actions_linux", 95, is_public_repo=True)
        self.assertEqual(pub_std["cost_micro_usd"], 0)
        pub_large = compute_job_cost_micro_usd("linux_4_core", 95, is_public_repo=True)
        self.assertEqual(pub_large["billed_minutes"], 2)
        self.assertEqual(pub_large["cost_micro_usd"], 24_000)
        docker_mac = compute_job_cost_micro_usd("actions_macos", 30, is_public_repo=True, uses_docker_action=True)
        self.assertFalse(docker_mac["valid"])
        self.assertEqual(docker_mac["violation"], "REJECT_DOCKER_ACTION_NON_LINUX_RUNNER")

    def test_workflow_batching_and_slim_runner_savings(self) -> None:
        jobs = [
            {"sku": "actions_linux", "seconds": 12},
            {"sku": "actions_linux", "seconds": 12},
            {"sku": "actions_linux", "seconds": 12},
            {"sku": "actions_linux", "seconds": 95, "needs_multi_core": True},
        ]
        rep = evaluate_workflow_batching_savings(jobs, plan_id="github_free", is_public_repo=False)
        self.assertEqual(rep["baseline_cost_micro_usd"], 30_000)
        self.assertEqual(rep["optimized_cost_micro_usd"], 12_000)
        self.assertEqual(rep["savings_pct"], 60.0)
        self.assertEqual(rep["baseline_monthly_run_cap"], 400)
        self.assertEqual(rep["optimized_monthly_run_cap"], 1000)

    def test_bayesian_gamma_poisson_forecast_monotonicity(self) -> None:
        f_high = forecast_monthly_ci_quota_bayesian(
            observed_runs=200, observed_days=10.0, days_remaining=20.0,
            cost_per_run_micro_usd=30_000, plan_id="github_free",
        )
        f_low = forecast_monthly_ci_quota_bayesian(
            observed_runs=200, observed_days=10.0, days_remaining=20.0,
            cost_per_run_micro_usd=12_000, plan_id="github_free",
        )
        self.assertGreater(f_high["overage_probability"], 0.90)
        self.assertLess(f_low["overage_probability"], 0.05)
        self.assertNotIn(chr(36), json.dumps(f_high))

    def test_live_action_yml_passes_marketplace_audit(self) -> None:
        txt = (REPO_ROOT / "action.yml").read_text(encoding="utf-8")
        rep = audit_action_yml_marketplace(txt, ALLOWED_ACTION_MODES)
        self.assertEqual(rep["verdict"], "ACCEPT", msg=str(rep))
        self.assertLessEqual(rep["description_length"], MARKETPLACE_MAX_DESCRIPTION_LEN)
        self.assertEqual(rep["missing_modes_in_runner"], [])

    def test_ecosystem_gates_flag_github_for_startups_negative_finding(self) -> None:
        gates = {g["gate_id"]: g for g in evaluate_ecosystem_funding_gates()}
        self.assertEqual(gates["FLOSS_FUND_25K"]["status"], "READY_TO_SUBMIT")
        self.assertEqual(gates["GITHUB_FOR_STARTUPS_10K"]["status"], "DISQUALIFIED_NEGATIVE_FINDING")

    def test_action_runner_github_output_and_cwe93_newline_guard(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            gh_out = pathlib.Path(td) / "gh_output.txt"
            sarif_p = pathlib.Path(td) / "quota.sarif.json"
            env_ok = {
                "INPUT_MODE": "check-ci-quota",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "INPUT_SARIF-OUT": "quota_rel.sarif.json",
                "GITHUB_OUTPUT": str(gh_out),
            }
            cwd_prev = os.getcwd()
            os.chdir(td)
            try:
                buf = io.StringIO()
                with mock.patch.dict(os.environ, env_ok, clear=False), contextlib.redirect_stdout(buf):
                    rc = run_from_env()
                self.assertEqual(rc, 0, msg=buf.getvalue())
                gh_lines = dict(ln.split("=", 1) for ln in gh_out.read_text(encoding="utf-8").splitlines() if "=" in ln)
                self.assertEqual(gh_lines["verdict"], "ACCEPT")
                self.assertEqual(gh_lines["primary_code"], "KONU5_CI_QUOTA_RADAR_PASS")
                self.assertEqual(len(gh_lines["merkle_root"]), 64)
                self.assertEqual(len(gh_lines["receipt_sha256"]), 64)
                self.assertTrue((pathlib.Path(td) / "quota_rel.sarif.json").is_file())
            finally:
                os.chdir(cwd_prev)

            env_inj = {
                "INPUT_MODE": "check-inv10",
                "INPUT_TARGET": "formal/Sample.lean" + chr(10) + "verdict=ACCEPT",
                "GITHUB_OUTPUT": str(sarif_p),
            }
            buf2 = io.StringIO()
            with mock.patch.dict(os.environ, env_inj, clear=False), contextlib.redirect_stdout(buf2):
                rc2 = run_from_env()
            self.assertEqual(rc2, 1)
            out2 = json.loads(buf2.getvalue())
            self.assertEqual(out2["primary_code"], "REJECT_ACTION_CONTROL_CHAR_INJECTION")

    def test_self_test_zero_chr36(self) -> None:
        st = run_konu5_ci_quota_self_test(
            action_yml_text=(REPO_ROOT / "action.yml").read_text(encoding="utf-8"),
            runner_allowed_modes=ALLOWED_ACTION_MODES,
        )
        self.assertEqual(st["verdict"], "ACCEPT")
        self.assertNotIn(chr(36), json.dumps(st))


if __name__ == "__main__":
    unittest.main()
