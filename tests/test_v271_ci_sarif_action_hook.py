#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Hermetic unittest/pytest suite for ProofGate-Live v2.7.1 CI, SARIF v2.1.0 & Action Hook.

Package: SAAT-fsporkulubu9-202611300520
Work Item: IS-K4-PGLIVE-V271-CI-SARIF-ACTION-HOOK-20261130
Policy: Zero ASCII-36 bytes (USD only), zero warnings under `python -W error`.
"""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import random
import tempfile
import unittest
from unittest import mock

from proofgate import action_runner
from proofgate import cli
from proofgate.v271_ci_sarif_action_hook import (
    audit_unittest_discover_parity,
    export_v271_oasis_sarif_v210,
    proofgate_ci_v271_sarif_action_6ring_gate_bps,
    run_v271_ci_regression_and_sarif_gate,
    sanitize_sarif_uri_v271,
)


class EvilIntV271(int):
    """Hostile int subclass attempting to bypass strict integer identity checks."""


class TestProofGateV271CiSarifActionHook(unittest.TestCase):
    def test_01_pure_ast_6ring_gate_co_names_and_sentinels(self) -> None:
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps.__code__.co_names, ())
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps(True, 100, 100, 100, 100, 100), -36000)
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps(100, False, 100, 100, 100, 100), -36000)
        self.assertEqual(
            proofgate_ci_v271_sarif_action_6ring_gate_bps(EvilIntV271(100), 100, 100, 100, 100, 100),
            -32000,
        )
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps(90.0, 90, 90, 90, 90, 90), -32000)
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps(-1, 90, 90, 90, 90, 90), -32000)
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps(90, 90, 90, 90, 90, 101), -32000)

    def test_02_pure_ast_6ring_gate_lean_anchors_and_500_pbt_supermodularity(self) -> None:
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps(59, 100, 100, 100, 100, 100), -29000)
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps(60, 60, 60, 60, 60, 60), 7200)
        self.assertEqual(
            proofgate_ci_v271_sarif_action_6ring_gate_bps(60, 60, 60, 60, 60, 60)
            - proofgate_ci_v271_sarif_action_6ring_gate_bps(59, 60, 60, 60, 60, 60),
            36200,
        )
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps(80, 80, 80, 80, 80, 80), 43200)
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps(100, 100, 100, 100, 100, 100), 88800)
        self.assertEqual(proofgate_ci_v271_sarif_action_6ring_gate_bps(100, 100, 100, 98, 99, 100), 87544)

        rng = random.Random(202611300520)
        for _ in range(500):
            vec = [rng.randint(60, 99) for _ in range(6)]
            base = proofgate_ci_v271_sarif_action_6ring_gate_bps(*vec)
            self.assertGreaterEqual(base, 7200)
            for idx in range(6):
                nxt = (idx + 1) % 6
                v_i = list(vec)
                v_i[idx] += 1
                v_j = list(vec)
                v_j[nxt] += 1
                v_ij = list(vec)
                v_ij[idx] += 1
                v_ij[nxt] += 1
                g_i = proofgate_ci_v271_sarif_action_6ring_gate_bps(*v_i)
                g_j = proofgate_ci_v271_sarif_action_6ring_gate_bps(*v_j)
                g_ij = proofgate_ci_v271_sarif_action_6ring_gate_bps(*v_ij)
                self.assertGreaterEqual(g_i - base, 260)
                self.assertEqual(g_ij - g_i - g_j + base, 2)

    def test_03_strict_oasis_sarif_root_schema_and_kural3(self) -> None:
        rep = run_v271_ci_regression_and_sarif_gate()
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertGreaterEqual(rep["total_routes_verified"], 38)
        self.assertGreaterEqual(rep["bartleby_vs1"], 11.0)
        self.assertGreaterEqual(rep["bartleby_qvs2"], 10.0)
        self.assertEqual(rep["padded_clone_vs2"], 1.0)
        self.assertTrue(rep["briar_hermetic_sarif_ok"])
        self.assertTrue(rep["specguard_v12_health_ok"])
        self.assertEqual(rep["gate_6ring_bps"], 87544)

        sarif_doc = rep["sarif_v210"]
        # OASIS SARIF v2.1.0 root sarifLog permits ONLY version, runs, properties, inlineExternalProperties
        allowed_root_keys = {"version", "runs", "properties"}
        self.assertTrue(set(sarif_doc.keys()).issubset(allowed_root_keys))
        self.assertEqual(sarif_doc["version"], "2.1.0")
        self.assertEqual(len(sarif_doc["runs"]), 1)
        raw_sarif = json.dumps(sarif_doc, ensure_ascii=False)
        self.assertEqual(raw_sarif.encode("utf-8").count(36), 0)

    def test_04_sarif_uri_confinement_blocks_traversal_and_schemes(self) -> None:
        self.assertEqual(sanitize_sarif_uri_v271("file:///etc/passwd"), "etc/passwd")
        self.assertEqual(sanitize_sarif_uri_v271("../../../secret/token.py"), "secret/token.py")
        self.assertEqual(sanitize_sarif_uri_v271("C:\\Users\\dev\\mod.py"), "Users/dev/mod.py")
        doc = export_v271_oasis_sarif_v210(
            {"verdict": "REJECT", "findings": [{"rule_id": "PG-V270-FLOW-ALLOC", "uri": "../../evil.py", "message": "bad"}]},
            artifact_uri="file:///root/evil.py",
        )
        loc_uri = doc["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        self.assertEqual(loc_uri, "evil.py")

    def test_05_adversarial_demo_catches_all_six_attack_classes(self) -> None:
        adv = run_v271_ci_regression_and_sarif_gate(adversarial_demo=True)
        self.assertEqual(adv["verdict"], "REJECT")
        self.assertEqual(adv["adversarial_caught"], 6)
        self.assertEqual(adv["gate_6ring_bps"], -29000)
        self.assertEqual(len(adv["sarif_v210"]["runs"][0]["results"]), 6)

    def test_06_single_file_python_and_lean_candidate_auditing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = pathlib.Path(td)
            bad_py = tmp / "bomb.py"
            bad_py.write_text("n = 1 << 25\nx = [0] * n\nn = 1\n", encoding="utf-8")
            res_bad_py = run_v271_ci_regression_and_sarif_gate(bad_py)
            self.assertEqual(res_bad_py["verdict"], "REJECT")

            good_py = tmp / "clean.py"
            good_py.write_text("n = 1 << 25\nn = 8\nx = [0] * n\n", encoding="utf-8")
            res_good_py = run_v271_ci_regression_and_sarif_gate(good_py)
            self.assertEqual(res_good_py["verdict"], "ACCEPT")

            bad_lean = tmp / "bad.lean"
            bad_lean.write_text("set_option autoImplicit false\ntheorem t : True := by decide +native\n", encoding="utf-8")
            res_bad_ln = run_v271_ci_regression_and_sarif_gate(bad_lean)
            self.assertEqual(res_bad_ln["verdict"], "REJECT")

    def test_07_cli_check_v270_bartleby_modes_json_sarif_junit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "v271.sarif.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli.main(["check-v270-bartleby", "--self-test", "--sarif-out", str(sarif_p), "--format", "json"])
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertTrue(sarif_p.is_file())
            sarif_txt = sarif_p.read_text(encoding="utf-8")
            self.assertEqual(sarif_txt.encode("utf-8").count(36), 0)
            sarif_obj = json.loads(sarif_txt)
            self.assertEqual(sarif_obj["version"], "2.1.0")
            self.assertNotIn("sarif_schema_uri", sarif_obj)

            buf_j = io.StringIO()
            with contextlib.redirect_stdout(buf_j):
                rc_j = cli.main(["check-v270-bartleby", "--self-test", "--format", "junit"])
            self.assertEqual(rc_j, 0)
            self.assertIn("<testsuite", buf_j.getvalue())

            buf_adv = io.StringIO()
            with contextlib.redirect_stdout(buf_adv):
                rc_adv = cli.main(["check-v270-bartleby", "--adversarial-demo", "--format", "sarif"])
            self.assertEqual(rc_adv, 1)
            self.assertEqual(json.loads(buf_adv.getvalue())["version"], "2.1.0")

    def test_08_action_runner_supports_v270_bartleby_tvg_and_heat_vendi(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            for mode_name in ("check-v270-bartleby", "tvg-audit", "heat-vendi-audit"):
                sarif_file = pathlib.Path(td) / f"{mode_name}.sarif.json"
                env = {
                    "INPUT_MODE": mode_name,
                    "INPUT_TARGET": "--self-test",
                    "INPUT_FORMAT": "json",
                    "INPUT_SARIF_OUT": str(sarif_file),
                }
                buf = io.StringIO()
                with mock.patch.dict(os.environ, env, clear=False), contextlib.redirect_stdout(buf):
                    rc = action_runner.run_from_env()
                self.assertEqual(rc, 0, mode_name)
                out_txt = buf.getvalue()
                self.assertEqual(out_txt.encode("utf-8").count(36), 0)
                self.assertTrue(sarif_file.is_file(), mode_name)
                self.assertEqual(sarif_file.read_bytes().count(36), 0, mode_name)

    def test_09_action_runner_rejects_option_injection_on_new_modes(self) -> None:
        env = {
            "INPUT_MODE": "check-v270-bartleby",
            "INPUT_TARGET": "--adversarial-demo",
            "INPUT_FORMAT": "json",
        }
        buf = io.StringIO()
        with mock.patch.dict(os.environ, env, clear=False), contextlib.redirect_stdout(buf):
            rc = action_runner.run_from_env()
        self.assertEqual(rc, 1)
        self.assertEqual(json.loads(buf.getvalue())["primary_code"], "REJECT_ACTION_OPTION_INJECTION")

    def test_10_unittest_discover_parity_detects_synthetic_bare_def_blindspot(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_root = pathlib.Path(td)
            fake_tests = fake_root / "tests"
            fake_tests.mkdir()
            (fake_tests / "test_blind_sample.py").write_text(
                "def test_invisible_one():\n    assert 1 == 1\n\ndef test_invisible_two():\n    assert 2 == 2\n",
                encoding="utf-8",
            )
            parity = audit_unittest_discover_parity(fake_root)
            self.assertFalse(parity["passed"])
            self.assertEqual(len(parity["blind_modules"]), 1)
            self.assertEqual(parity["blind_modules"][0]["unittest_cases"], 0)
            self.assertEqual(parity["blind_modules"][0]["top_level_def_tests"], 2)

    def test_11_repo_unittest_discover_parity_passes_across_all_repo_tests(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        parity = audit_unittest_discover_parity(repo_root)
        self.assertTrue(parity["passed"], f"Blind test modules detected: {parity['blind_modules']}")
        self.assertGreaterEqual(parity["total_unittest_cases"], 360)

    def test_12_duplicate_json_key_rejected_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            dup_p = pathlib.Path(td) / "dup_bundle.json"
            dup_p.write_text('{"preset": "a", "preset": "b"}', encoding="utf-8")
            res = run_v271_ci_regression_and_sarif_gate(dup_p)
            self.assertEqual(res["verdict"], "REJECT")
            self.assertEqual(res["primary_code"], "PG-CI-STRICT-JSON")


if __name__ == "__main__":
    unittest.main()
