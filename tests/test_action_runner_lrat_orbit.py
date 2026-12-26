# SPDX-License-Identifier: MIT
"""End-to-end and fail-closed tests for check-lrat and check-orbit GitHub Action modes."""
from __future__ import annotations

import hashlib
import io
import json
import os
import pathlib
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest import mock

from proofgate import action_runner

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LRAT_EXAMPLES = REPO_ROOT / "examples" / "builtin_lrat_quickstart"
E643_EXAMPLES = REPO_ROOT / "examples" / "orbit_exhaustion_e643"


def _run_action_env(env_overrides: dict[str, str]) -> tuple[int, str]:
    base_env = {k: v for k, v in os.environ.items() if not k.startswith("INPUT_") and k not in ("GITHUB_OUTPUT", "GITHUB_ENV", "GITHUB_WORKSPACE", "GITHUB_WORKFLOW_REF")}
    base_env.update(env_overrides)
    buf = io.StringIO()
    with mock.patch.dict(os.environ, base_env, clear=True):
        with redirect_stdout(buf):
            rc = action_runner.run_from_env()
    return rc, buf.getvalue()


class TestActionRunnerLratAndOrbit(unittest.TestCase):
    def test_01_registry_and_action_yml_parity_zero_chr36(self) -> None:
        for m in ("check-lrat", "lrat", "check-orbit", "orbit"):
            self.assertIn(m, action_runner.ALLOWED_ACTION_MODES)
        for m in ("check-lrat", "lrat"):
            self.assertIn(m, action_runner.SARIF_OUT_MODES)
        self.assertNotIn("check-orbit", action_runner.SARIF_OUT_MODES)
        action_yml = (REPO_ROOT / "action.yml").read_text(encoding="utf-8")
        self.assertNotIn(chr(36), action_yml)
        for expected_input in (
            "check-lrat",
            "check-orbit",
            "check-olean-policy",
            "proof_path:",
            "cnf_path:",
            "adapter_path:",
            "orbit_mode:",
            "replay_from_adapter:",
            "require_pure_rup:",
            "expected_add_steps:",
            "cnf_sha256:",
            "proof_sha256:",
            "max_bytes:",
            "upstream_pin:",
            "upstream_artifact:",
        ):
            self.assertIn(expected_input, action_yml)

    def test_02_check_lrat_selftest_json_and_fail_closed_sarif_combo(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            gh_out = td_p / "gh_out.txt"
            gh_env = td_p / "gh_env.txt"
            rc, out = _run_action_env({
                "INPUT_MODE": "check-lrat",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "GITHUB_OUTPUT": str(gh_out),
                "GITHUB_ENV": str(gh_env),
            })
            self.assertEqual(rc, 0, out)
            self.assertIn("verdict=ACCEPT", gh_out.read_text(encoding="utf-8"))
            self.assertIn("PROOFGATE_VERDICT=ACCEPT", gh_env.read_text(encoding="utf-8"))

            # Upstream CLI invariant: --self-test cannot be combined with --sarif-out
            rc_bad, out_bad = _run_action_env({
                "INPUT_MODE": "check-lrat",
                "INPUT_TARGET": "--self-test",
                "INPUT_SARIF_OUT": str(td_p / "forbidden.sarif"),
            })
            self.assertEqual(rc_bad, 2, out_bad)

    def test_03_check_lrat_real_c4_with_pins_policy_and_sarif(self) -> None:
        cnf = LRAT_EXAMPLES / "c4_missing_orbit.cnf"
        proof = LRAT_EXAMPLES / "c4_missing_orbit.lrat"
        cnf_sha = hashlib.sha256(cnf.read_bytes()).hexdigest()
        proof_sha = hashlib.sha256(proof.read_bytes()).hexdigest()
        with tempfile.TemporaryDirectory() as td:
            sarif_file = pathlib.Path(td) / "c4.sarif"
            gh_out = pathlib.Path(td) / "gh_out.txt"
            rc, out = _run_action_env({
                "INPUT_MODE": "lrat",
                "INPUT_TARGET": str(cnf),
                "INPUT_PROOF_PATH": str(proof),
                "INPUT_REQUIRE_PURE_RUP": "true",
                "INPUT_EXPECTED_ADD_STEPS": "9",
                "INPUT_CNF_SHA256": cnf_sha,
                "INPUT_PROOF_SHA256": proof_sha,
                "INPUT_MAX_BYTES": "1048576",
                "INPUT_FORMAT": "json",
                "INPUT_SARIF_OUT": str(sarif_file),
                "GITHUB_OUTPUT": str(gh_out),
            })
            self.assertEqual(rc, 0, out)
            payload = json.loads(out)
            self.assertTrue(payload.get("verified"), out)
            self.assertEqual(payload.get("verdict"), "VERIFIED")
            self.assertTrue(sarif_file.is_file())
            sarif_text = sarif_file.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_text)
            self.assertEqual(json.loads(sarif_text).get("version"), "2.1.0")
            out_txt = gh_out.read_text(encoding="utf-8")
            self.assertIn("verdict=ACCEPT", out_txt)
            self.assertIn(f"sarif_path={sarif_file}", out_txt)

    def test_04_check_lrat_fail_closed_rejections(self) -> None:
        cnf = LRAT_EXAMPLES / "c4_missing_orbit.cnf"
        proof = LRAT_EXAMPLES / "c4_missing_orbit.lrat"
        cases = [
            ({"INPUT_MODE": "check-lrat", "INPUT_TARGET": str(cnf)}, "REJECT_MISSING_PROOF_PATH"),
            ({"INPUT_MODE": "check-lrat", "INPUT_TARGET": "--self-test", "INPUT_FORMAT": "junit"}, "REJECT_UNSUPPORTED_ACTION_FORMAT"),
            ({"INPUT_MODE": "check-lrat", "INPUT_TARGET": str(cnf), "INPUT_PROOF_PATH": "--evil"}, "REJECT_ACTION_OPTION_INJECTION"),
            ({"INPUT_MODE": "check-lrat", "INPUT_TARGET": str(cnf), "INPUT_PROOF_PATH": "../secret.lrat"}, "REJECT_ACTION_PATH_TRAVERSAL"),
            ({"INPUT_MODE": "check-lrat", "INPUT_TARGET": str(cnf), "INPUT_PROOF_PATH": str(proof), "INPUT_CNF_SHA256": "NOTHEX"}, "REJECT_INVALID_SHA256_PIN"),
            ({"INPUT_MODE": "check-lrat", "INPUT_TARGET": str(cnf), "INPUT_PROOF_PATH": str(proof), "INPUT_PROOF_SHA256": "A" * 64}, "REJECT_INVALID_SHA256_PIN"),
            ({"INPUT_MODE": "check-lrat", "INPUT_TARGET": str(cnf), "INPUT_PROOF_PATH": str(proof), "INPUT_EXPECTED_ADD_STEPS": "0"}, "REJECT_INVALID_INT_FLAG"),
            ({"INPUT_MODE": "check-lrat", "INPUT_TARGET": str(cnf), "INPUT_PROOF_PATH": str(proof), "INPUT_MAX_BYTES": "-5"}, "REJECT_INVALID_INT_FLAG"),
            ({"INPUT_MODE": "check-lrat", "INPUT_TARGET": str(cnf), "INPUT_PROOF_PATH": str(proof), "INPUT_REQUIRE_PURE_RUP": "maybe"}, "REJECT_INVALID_BOOLEAN_FLAG"),
        ]
        for env, expected_code in cases:
            rc, out = _run_action_env(env)
            self.assertEqual(rc, 1, f"Expected RC=1 for {expected_code}, got {rc}: {out}")
            payload = json.loads(out)
            self.assertEqual(payload.get("primary_code"), expected_code)

        # Wrong SHA-256 pin must fail verification
        rc_pin, out_pin = _run_action_env({
            "INPUT_MODE": "check-lrat",
            "INPUT_TARGET": str(cnf),
            "INPUT_PROOF_PATH": str(proof),
            "INPUT_CNF_SHA256": "0" * 64,
        })
        self.assertNotEqual(rc_pin, 0, out_pin)

    def test_05_check_orbit_selftest_schema_and_full_verify(self) -> None:
        # 1. Built-in self-test
        rc_st, out_st = _run_action_env({"INPUT_MODE": "check-orbit", "INPUT_TARGET": "--self-test"})
        self.assertEqual(rc_st, 0, out_st)

        # 2. Default auto-mode (no adapter_path) -> validate-schema
        rc_vs, out_vs = _run_action_env({
            "INPUT_MODE": "orbit",
            "INPUT_TARGET": str(E643_EXAMPLES / "e643_c0_a00_ref05_receipt.json"),
        })
        self.assertEqual(rc_vs, 0, out_vs)

        # 3. Full verify with builtin LRAT + upstream_artifact + Pure-RUP + exact add-steps
        rc_c4, out_c4 = _run_action_env({
            "INPUT_MODE": "check-orbit",
            "INPUT_ORBIT_MODE": "verify",
            "INPUT_TARGET": str(LRAT_EXAMPLES / "c4_orbit_builtin_lrat_receipt.json"),
            "INPUT_ADAPTER_PATH": str(LRAT_EXAMPLES / "c4_orbit_adapter.py"),
            "INPUT_CNF_PATH": str(LRAT_EXAMPLES / "c4_missing_orbit.cnf"),
            "INPUT_PROOF_PATH": str(LRAT_EXAMPLES / "c4_missing_orbit.lrat"),
            "INPUT_REQUIRE_PURE_RUP": "true",
            "INPUT_EXPECTED_ADD_STEPS": "9",
            "INPUT_UPSTREAM_ARTIFACT": str(LRAT_EXAMPLES / "c4_upstream_anchor.json"),
        })
        self.assertEqual(rc_c4, 0, out_c4)
        self.assertIn("UPSTREAM_AND_POLICY_VERIFIED", out_c4)

        # 4. Full verify with bounded replay-from-adapter on e643
        rc_rep, out_rep = _run_action_env({
            "INPUT_MODE": "check-orbit",
            "INPUT_TARGET": str(E643_EXAMPLES / "e643_c0_a00_ref05_receipt.json"),
            "INPUT_ADAPTER_PATH": str(E643_EXAMPLES / "e643_c0_a00_adapter.py"),
            "INPUT_REPLAY_FROM_ADAPTER": "true",
        })
        self.assertEqual(rc_rep, 0, out_rep)

    def test_06_check_orbit_fail_closed_rejections(self) -> None:
        rec = str(E643_EXAMPLES / "e643_c0_a00_ref05_receipt.json")
        adp = str(E643_EXAMPLES / "e643_c0_a00_adapter.py")
        cases = [
            ({"INPUT_MODE": "check-orbit", "INPUT_TARGET": ""}, "REJECT_MISSING_TARGET"),
            ({"INPUT_MODE": "check-orbit", "INPUT_TARGET": rec, "INPUT_ORBIT_MODE": "bogus"}, "REJECT_INVALID_ORBIT_MODE"),
            ({"INPUT_MODE": "check-orbit", "INPUT_TARGET": rec, "INPUT_ORBIT_MODE": "verify"}, "REJECT_MISSING_ADAPTER_PATH"),
            ({"INPUT_MODE": "check-orbit", "INPUT_TARGET": rec, "INPUT_ADAPTER_PATH": "-bad"}, "REJECT_ACTION_OPTION_INJECTION"),
            ({"INPUT_MODE": "check-orbit", "INPUT_TARGET": rec, "INPUT_ADAPTER_PATH": "../escape.py"}, "REJECT_ACTION_PATH_TRAVERSAL"),
            ({"INPUT_MODE": "check-orbit", "INPUT_TARGET": rec, "INPUT_ADAPTER_PATH": adp, "INPUT_UPSTREAM_PIN": "short"}, "REJECT_INVALID_SHA256_PIN"),
            ({"INPUT_MODE": "check-orbit", "INPUT_TARGET": rec, "INPUT_ADAPTER_PATH": adp, "INPUT_REPLAY_FROM_ADAPTER": "nope"}, "REJECT_INVALID_BOOLEAN_FLAG"),
        ]
        for env, expected_code in cases:
            rc, out = _run_action_env(env)
            self.assertEqual(rc, 1, f"Expected RC=1 for {expected_code}, got {rc}: {out}")
            payload = json.loads(out)
            self.assertEqual(payload.get("primary_code"), expected_code)

    def test_07_composite_workflow_yaml_hydration_check_lrat(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = pathlib.Path(td)
            wf_dir = ws / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            wf = wf_dir / "verify-lrat.yml"
            wf.write_text(
                "name: Verify LRAT\n"
                "jobs:\n"
                "  verify:\n"
                "    steps:\n"
                "      - uses: alpalbayrak91-boop/proofgate@v2.14.4\n"
                "        with:\n"
                "          mode: check-lrat\n"
                f"          target: {LRAT_EXAMPLES / 'c4_missing_orbit.cnf'}\n"
                f"          proof_path: {LRAT_EXAMPLES / 'c4_missing_orbit.lrat'}\n"
                "          require_pure_rup: \"true\"\n"
                "          expected_add_steps: \"9\"\n",
                encoding="utf-8",
            )
            rc, out = _run_action_env({
                "GITHUB_WORKSPACE": str(ws),
                "GITHUB_WORKFLOW_REF": "alpalbayrak91-boop/proofgate/.github/workflows/verify-lrat.yml@refs/heads/main",
            })
            self.assertEqual(rc, 0, out)
            self.assertEqual(json.loads(out).get("verdict"), "VERIFIED")


    def test_08_composite_workflow_uses_dot_slash_and_github_job_scoping(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = pathlib.Path(td)
            wf_dir = ws / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            wf = wf_dir / "multi_job.yml"
            wf_lines = [
                "name: Multi Job E2E",
                "jobs:",
                "  job-lrat:",
                "    steps:",
                "      - name: LRAT",
                "        uses: ./",
                "        with:",
                "          mode: check-lrat",
                f"          target: {LRAT_EXAMPLES / 'c4_missing_orbit.cnf'}",
                f"          proof_path: {LRAT_EXAMPLES / 'c4_missing_orbit.lrat'}",
                '          require_pure_rup: "true"',
                '          expected_add_steps: "9"',
                "  job-orbit:",
                "    steps:",
                "      - name: Orbit",
                "        uses: ./",
                "        with:",
                "          mode: check-orbit",
                "          orbit_mode: verify",
                f"          target: {LRAT_EXAMPLES / 'c4_orbit_builtin_lrat_receipt.json'}",
                f"          adapter_path: {LRAT_EXAMPLES / 'c4_orbit_adapter.py'}",
                f"          cnf_path: {LRAT_EXAMPLES / 'c4_missing_orbit.cnf'}",
                f"          proof_path: {LRAT_EXAMPLES / 'c4_missing_orbit.lrat'}",
                '          require_pure_rup: "true"',
                '          expected_add_steps: "9"',
                f"          upstream_artifact: {LRAT_EXAMPLES / 'c4_upstream_anchor.json'}",
            ]
            wf.write_text(chr(10).join(wf_lines) + chr(10), encoding="utf-8")
            rc_orbit, out_orbit = _run_action_env({
                "GITHUB_WORKSPACE": str(ws),
                "GITHUB_WORKFLOW_REF": "alpalbayrak91-boop/proofgate/.github/workflows/multi_job.yml@refs/heads/main",
                "GITHUB_JOB": "job-orbit",
            })
            self.assertEqual(rc_orbit, 0, out_orbit)
            self.assertIn("UPSTREAM_AND_POLICY_VERIFIED", out_orbit)


if __name__ == "__main__":
    unittest.main()
