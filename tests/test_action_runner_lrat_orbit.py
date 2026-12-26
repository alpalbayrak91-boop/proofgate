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
    base_env = {k: v for k, v in os.environ.items() if not k.startswith("INPUT_") and k not in ("GITHUB_OUTPUT", "GITHUB_ENV", "GITHUB_WORKSPACE", "GITHUB_WORKFLOW_REF", "GITHUB_ACTION_PATH", "PROOFGATE_COMPOSITE_STEP_INDEX")}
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
                "      - uses: alpalbayrak91-boop/proofgate@v2.14.5\n"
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


    def test_09_same_job_sequential_steps_hydrate_distinct_with_blocks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = pathlib.Path(td)
            wf_dir = ws / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            wf = wf_dir / "same_job.yml"
            sarif_out = ws / "seq.sarif"
            gh_env = ws / "gh_env.txt"
            wf_lines = [
                "name: Same Job Sequential",
                "jobs:",
                "  verify-all:",
                "    steps:",
                "      - name: Step 1 LRAT",
                "        uses: ./",
                "        with:",
                "          mode: check-lrat",
                f"          target: {LRAT_EXAMPLES / 'c4_missing_orbit.cnf'}",
                f"          proof_path: {LRAT_EXAMPLES / 'c4_missing_orbit.lrat'}",
                '          require_pure_rup: "true"',
                '          expected_add_steps: "9"',
                f"          sarif_out: {sarif_out}",
                "      - name: Step 2 Orbit",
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
                "      - name: Step 3 Negative LRAT",
                "        uses: ./",
                "        with:",
                "          mode: check-lrat",
                f"          target: {LRAT_EXAMPLES / 'c4_missing_orbit.cnf'}",
                f"          proof_path: {LRAT_EXAMPLES / 'c4_missing_orbit.lrat'}",
                '          cnf_sha256: "0000000000000000000000000000000000000000000000000000000000000000"',
            ]
            wf.write_text(chr(10).join(wf_lines) + chr(10), encoding="utf-8")
            common = {
                "GITHUB_WORKSPACE": str(ws),
                "GITHUB_WORKFLOW_REF": "alpalbayrak91-boop/proofgate/.github/workflows/same_job.yml@refs/heads/main",
                "GITHUB_JOB": "verify-all",
                "GITHUB_ENV": str(gh_env),
            }
            def _parse_gh_env() -> dict[str, str]:
                res: dict[str, str] = {}
                if gh_env.is_file():
                    for ln in gh_env.read_text(encoding="utf-8").splitlines():
                        if "=" in ln:
                            k, v = ln.split("=", 1)
                            res[k] = v
                return res

            # Step 1: check-lrat -> ACCEPT + SARIF + index=1
            rc1, out1 = _run_action_env(dict(common))
            self.assertEqual(rc1, 0, out1)
            self.assertTrue(sarif_out.is_file())
            env1 = _parse_gh_env()
            self.assertEqual(env1.get("PROOFGATE_COMPOSITE_STEP_INDEX"), "1")

            # Step 2: check-orbit -> ACCEPT + UPSTREAM_AND_POLICY_VERIFIED + index=2
            rc2, out2 = _run_action_env({**common, **env1})
            self.assertEqual(rc2, 0, out2)
            self.assertIn("UPSTREAM_AND_POLICY_VERIFIED", out2)
            env2 = _parse_gh_env()
            self.assertEqual(env2.get("PROOFGATE_COMPOSITE_STEP_INDEX"), "2")

            # Step 3: negative check-lrat -> non-zero RC + REJECT + index=3
            rc3, out3 = _run_action_env({**common, **env2})
            self.assertNotEqual(rc3, 0, out3)
            env3 = _parse_gh_env()
            self.assertEqual(env3.get("PROOFGATE_VERDICT"), "REJECT")
            self.assertEqual(env3.get("PROOFGATE_COMPOSITE_STEP_INDEX"), "3")

            # Step 4 (out of range) -> fail-closed RC=1
            rc4, out4 = _run_action_env({**common, **env3})
            self.assertEqual(rc4, 1, out4)
            self.assertEqual(json.loads(out4).get("primary_code"), "REJECT_COMPOSITE_STEP_INDEX_OUT_OF_RANGE")



    def test_10_conditional_if_in_multistep_job_fails_closed_and_explicit_env_passes(self) -> None:
        cnf = LRAT_EXAMPLES / "c4_missing_orbit.cnf"
        lrat = LRAT_EXAMPLES / "c4_missing_orbit.lrat"
        receipt = LRAT_EXAMPLES / "c4_orbit_builtin_lrat_receipt.json"
        adapter = LRAT_EXAMPLES / "c4_orbit_adapter.py"
        with tempfile.TemporaryDirectory() as td:
            wf_dir = pathlib.Path(td) / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            wf_file = wf_dir / "cond_multi.yml"
            wf_file.write_text(
                "name: cond-multi\n"
                "jobs:\n"
                "  multi-cond:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - name: Step 1 (conditionally skipped)\n"
                "        if: false\n"
                "        uses: ./\n"
                "        with:\n"
                "          mode: check-lrat\n"
                f"          target: {cnf}\n"
                f"          proof_path: {lrat}\n"
                "      - name: Step 2 (runs after skipped step)\n"
                "        uses: ./\n"
                "        with:\n"
                "          mode: check-orbit\n"
                "          orbit_mode: verify\n"
                f"          target: {receipt}\n"
                f"          adapter_path: {adapter}\n",
                encoding="utf-8",
            )
            gh_env_path = pathlib.Path(td) / "gh_env.txt"
            base_env = {
                "GITHUB_WORKSPACE": td,
                "GITHUB_WORKFLOW_REF": "alpalbayrak91-boop/proofgate/.github/workflows/cond_multi.yml@refs/heads/main",
                "GITHUB_JOB": "multi-cond",
                "GITHUB_ENV": str(gh_env_path),
            }
            rc_ambig, raw_ambig = _run_action_env(base_env)
            out_ambig = json.loads(raw_ambig)
            self.assertNotEqual(rc_ambig, 0)
            self.assertEqual(out_ambig["verdict"], "REJECT")
            self.assertEqual(out_ambig["primary_code"], "REJECT_CONDITIONAL_MULTISTEP_AMBIGUITY")

            explicit_env = dict(base_env)
            explicit_env.update({
                "INPUT_MODE": "check-lrat",
                "INPUT_TARGET": str(cnf),
                "INPUT_PROOF_PATH": str(lrat),
                "INPUT_REQUIRE_PURE_RUP": "true",
                "INPUT_EXPECTED_ADD_STEPS": "9",
            })
            rc_ok, raw_ok = _run_action_env(explicit_env)
            out_ok = json.loads(raw_ok)
            self.assertEqual(rc_ok, 0, f"Expected ACCEPT with explicit env, got {out_ok}")
            self.assertEqual(out_ok["verdict"], "VERIFIED")



    def test_11_mixed_explicit_env_then_hydrated_with_advances_ordinal(self) -> None:
        cnf = LRAT_EXAMPLES / "c4_missing_orbit.cnf"
        lrat = LRAT_EXAMPLES / "c4_missing_orbit.lrat"
        with tempfile.TemporaryDirectory() as td:
            wf_dir = pathlib.Path(td) / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            wf_file = wf_dir / "mixed_env_with.yml"
            wf_file.write_text(
                "name: mixed-env-with\n"
                "jobs:\n"
                "  mixed-job:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - name: Step 1 (explicit env + valid with block)\n"
                "        uses: ./\n"
                "        with:\n"
                "          mode: check-lrat\n"
                f"          target: {cnf}\n"
                f"          proof_path: {lrat}\n"
                "      - name: Step 2 (hydrated with block with mismatched pin, must REJECT)\n"
                "        uses: ./\n"
                "        with:\n"
                "          mode: check-lrat\n"
                f"          target: {cnf}\n"
                f"          proof_path: {lrat}\n"
                "          cnf_sha256: \"0000000000000000000000000000000000000000000000000000000000000000\"\n",
                encoding="utf-8",
            )
            gh_env_path = pathlib.Path(td) / "gh_env.txt"
            step1_env = {
                "GITHUB_WORKSPACE": td,
                "GITHUB_WORKFLOW_REF": "alpalbayrak91-boop/proofgate/.github/workflows/mixed_env_with.yml@refs/heads/main",
                "GITHUB_JOB": "mixed-job",
                "GITHUB_ENV": str(gh_env_path),
                "GITHUB_ACTION_PATH": td,
                "INPUT_MODE": "check-lrat",
                "INPUT_TARGET": str(cnf),
                "INPUT_PROOF_PATH": str(lrat),
                "INPUT_REQUIRE_PURE_RUP": "true",
                "INPUT_EXPECTED_ADD_STEPS": "9",
            }
            rc1, raw1 = _run_action_env(step1_env)
            self.assertEqual(rc1, 0, raw1)
            self.assertEqual(json.loads(raw1)["verdict"], "VERIFIED")
            env_lines = [ln for ln in gh_env_path.read_text(encoding="utf-8").splitlines() if ln.startswith("PROOFGATE_COMPOSITE_STEP_INDEX=")]
            self.assertEqual(env_lines[-1], "PROOFGATE_COMPOSITE_STEP_INDEX=1")

            step2_env = {
                "GITHUB_WORKSPACE": td,
                "GITHUB_WORKFLOW_REF": "alpalbayrak91-boop/proofgate/.github/workflows/mixed_env_with.yml@refs/heads/main",
                "GITHUB_JOB": "mixed-job",
                "GITHUB_ENV": str(gh_env_path),
                "PROOFGATE_COMPOSITE_STEP_INDEX": "1",
            }
            rc2, raw2 = _run_action_env(step2_env)
            self.assertNotEqual(rc2, 0, f"Step 2 must REJECT mismatched pin, not replay Step 1: {raw2}")


if __name__ == "__main__":
    unittest.main()
