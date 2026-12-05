# SPDX-License-Identifier: MIT
"""Unit tests for `proofgate check-g90-v2` CLI subcommand, SARIF v2.1.0 flag, and Action runner."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import tempfile
import unittest
from unittest import mock
import xml.etree.ElementTree as ET

from proofgate.action_runner import ALLOWED_ACTION_MODES, SARIF_OUT_MODES, run_from_env
from proofgate.cli import build_cli_parser, main as cli_main
try:
    from proofgate.g90_v2_hardened_cli_sarif_gate import (
        G90_V2_SARIF_RULES,
        SCORE_LOCK80,
        SCORE_MIN,
        audit_g90_v2_bundle,
        build_g90_v2_adversarial_demo_bundle,
        build_g90_v2_selftest_bundle,
        export_g90_v2_sarif_v210,
    )
    _HAS_G90_V2 = True
except ImportError:
    _HAS_G90_V2 = False


def _run_cli(argv: list[str]) -> tuple[int, str]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cli_main(argv)
    return rc, buf.getvalue()


@unittest.skipUnless(_HAS_G90_V2, "proofgate.g90_v2_hardened_cli_sarif_gate unavailable")
class TestCliCheckG90V2(unittest.TestCase):
    def test_01_parser_registers_subcommand_alias_and_sarif_flags(self) -> None:
        parser = build_cli_parser()
        args_main = parser.parse_args(["check-g90-v2", "--self-test", "--sarif-out", "out.sarif", "--format", "sarif"])
        self.assertEqual(args_main.cmd, "check-g90-v2")
        self.assertTrue(args_main.self_test)
        self.assertEqual(args_main.sarif_out, pathlib.Path("out.sarif"))
        self.assertEqual(args_main.format, "sarif")

        args_alias = parser.parse_args(["g90-v2", "--sarif", "alias.sarif", "--adversarial-demo"])
        self.assertEqual(args_alias.cmd, "g90-v2")
        self.assertTrue(args_alias.adversarial_demo)
        self.assertEqual(args_alias.sarif_out, pathlib.Path("alias.sarif"))

        self.assertIn("check-g90-v2", ALLOWED_ACTION_MODES)
        self.assertIn("g90-v2", ALLOWED_ACTION_MODES)
        self.assertIn("check-g90-v2", SARIF_OUT_MODES)
        self.assertIn("g90-v2", SARIF_OUT_MODES)

    def test_02_selftest_json_and_sarif_out_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            sarif_path = pathlib.Path(tmp) / "g90_v2_clean.sarif.json"
            rc, stdout = _run_cli(["check-g90-v2", "--self-test", "--sarif-out", str(sarif_path), "--format", "json"])
            self.assertEqual(rc, 0)
            self.assertNotIn(chr(36), stdout)
            data = json.loads(stdout)
            self.assertEqual(data["verdict"], "ACCEPT")
            self.assertTrue(data["certified"])
            self.assertGreaterEqual(data["gate_score_bps"], SCORE_LOCK80)
            self.assertEqual(len(data["receipt_sha256"]), 64)
            self.assertEqual(data["violations"], [])

            raw_sarif = sarif_path.read_bytes()
            self.assertEqual(raw_sarif.count(36), 0)
            sarif_doc = json.loads(raw_sarif.decode("utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertTrue(set(sarif_doc.keys()).issubset({"version", "runs", "properties"}))
            run0 = sarif_doc["runs"][0]
            self.assertEqual(run0["tool"]["driver"]["name"], "ProofGate-G90-v2")
            self.assertEqual(len(run0["tool"]["driver"]["rules"]), len(G90_V2_SARIF_RULES))
            self.assertEqual(run0["results"], [])
            self.assertTrue(run0["invocations"][0]["executionSuccessful"])
            self.assertEqual(run0["invocations"][0]["exitCode"], 0)
            self.assertEqual(run0["properties"]["receipt_sha256"], data["receipt_sha256"])

    def test_03_format_sarif_stdout_and_sarif_alias_flag(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            sarif_path = pathlib.Path(tmp) / "g90_v2_alias.sarif"
            rc, stdout = _run_cli(["g90-v2", "--self-test", "--sarif", str(sarif_path), "--format", "sarif"])
            self.assertEqual(rc, 0)
            self.assertNotIn(chr(36), stdout)
            sarif_stdout = json.loads(stdout)
            sarif_file = json.loads(sarif_path.read_text(encoding="utf-8"))
            self.assertEqual(sarif_stdout, sarif_file)
            self.assertEqual(sarif_stdout["version"], "2.1.0")
            self.assertEqual(sarif_stdout["runs"][0]["results"], [])

    def test_04_adversarial_demo_blocks_d1_to_d6_and_emits_sarif_v210(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            sarif_path = pathlib.Path(tmp) / "g90_v2_adv.sarif.json"
            rc, stdout = _run_cli(["check-g90-v2", "--adversarial-demo", "--sarif-out", str(sarif_path), "--format", "sarif"])
            self.assertEqual(rc, 1)
            self.assertNotIn(chr(36), stdout)
            sarif_doc = json.loads(stdout)
            self.assertEqual(sarif_doc["version"], "2.1.0")
            run0 = sarif_doc["runs"][0]
            self.assertFalse(run0["invocations"][0]["executionSuccessful"])
            self.assertEqual(run0["invocations"][0]["exitCode"], 1)
            rule_ids = {r["ruleId"] for r in run0["results"]}
            self.assertIn("PG-G90-V2-VERATN", rule_ids)
            self.assertIn("PG-G90-V2-REFACTOR", rule_ids)
            self.assertIn("PG-G90-V2-COI", rule_ids)
            self.assertIn("PG-G90-V2-VENDI", rule_ids)
            self.assertIn("PG-G90-V2-SARIF-URI", rule_ids)
            self.assertIn("PG-G90-V2-CERT-BLOCKED", rule_ids)
            for res in run0["results"]:
                uri = res["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
                self.assertEqual(uri, "invalid_uri_blocked")

    def test_05_benchmark_mode_certifies_opentitan_and_entropy(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            sarif_path = pathlib.Path(tmp) / "g90_v2_bench.sarif.json"
            rc, stdout = _run_cli(["check-g90-v2", "--benchmark", "--sarif-out", str(sarif_path)])
            self.assertEqual(rc, 0)
            data = json.loads(stdout)
            self.assertEqual(data["verdict"], "ACCEPT")
            self.assertTrue(data["opentitan_aes"]["certified"])
            self.assertTrue(data["entropy_source"]["certified"])
            self.assertGreaterEqual(data["gate_score_bps"], SCORE_MIN)
            sarif_doc = json.loads(sarif_path.read_text(encoding="utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertEqual(sarif_doc["runs"][0]["results"], [])

    def test_06_json_bundle_file_accept_and_reject(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            clean_path = pathlib.Path(tmp) / "clean_bundle.json"
            clean_path.write_text(json.dumps(build_g90_v2_selftest_bundle()), encoding="utf-8")
            rc_ok, out_ok = _run_cli(["check-g90-v2", str(clean_path)])
            self.assertEqual(rc_ok, 0)
            self.assertEqual(json.loads(out_ok)["verdict"], "ACCEPT")

            bad_bundle = build_g90_v2_adversarial_demo_bundle()
            bad_path = pathlib.Path(tmp) / "bad_bundle.json"
            bad_path.write_text(json.dumps(bad_bundle), encoding="utf-8")
            rc_bad, out_bad = _run_cli(["check-g90-v2", str(bad_path), "--format", "junit"])
            self.assertEqual(rc_bad, 1)
            root_xml = ET.fromstring(out_bad)
            self.assertEqual(root_xml.tag, "testsuites")

    def test_07_fail_closed_on_invalid_json_duplicate_key_chr36_and_conflicts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dup_path = pathlib.Path(tmp) / "dup.json"
            dup_path.write_text('{"a": 1, "a": 2}', encoding='utf-8')
            sarif_dup = pathlib.Path(tmp) / "dup.sarif"
            rc_dup, out_dup = _run_cli(["check-g90-v2", str(dup_path), "--sarif-out", str(sarif_dup)])
            self.assertEqual(rc_dup, 1)
            self.assertEqual(json.loads(out_dup)["primary_code"], "PG-G90-V2-INPUT-INVALID")
            self.assertEqual(json.loads(sarif_dup.read_text(encoding="utf-8"))["version"], "2.1.0")

            chr36_path = pathlib.Path(tmp) / "chr36.json"
            chr36_path.write_text('{"note": "cost ' + chr(36) + '10"}', encoding='utf-8')
            rc_c36, out_c36 = _run_cli(["check-g90-v2", str(chr36_path)])
            self.assertEqual(rc_c36, 1)
            self.assertNotIn(chr(36), out_c36)
            self.assertEqual(json.loads(out_c36)["primary_code"], "PG-G90-V2-INPUT-INVALID")

            rc_conf, out_conf = _run_cli(["check-g90-v2", "--self-test", "--adversarial-demo"])
            self.assertEqual(rc_conf, 1)
            self.assertEqual(json.loads(out_conf)["primary_code"], "REJECT_CONFLICTING_FLAGS")

            missing_path = pathlib.Path(tmp) / "nonexistent_g90.json"
            rc_miss, out_miss = _run_cli(["check-g90-v2", str(missing_path)])
            self.assertEqual(rc_miss, 1)
            self.assertEqual(json.loads(out_miss)["primary_code"], "PG-G90-V2-INPUT-INVALID")

    def test_08_action_runner_supports_check_g90_v2_selftest_and_sarif_out(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            sarif_path = pathlib.Path(tmp) / "action_g90_v2.sarif.json"
            env = {
                "INPUT_MODE": "check-g90-v2",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "INPUT_SARIF_OUT": str(sarif_path),
            }
            buf = io.StringIO()
            with mock.patch.dict(os.environ, env, clear=False):
                with contextlib.redirect_stdout(buf):
                    rc = run_from_env()
            self.assertEqual(rc, 0)
            self.assertTrue(sarif_path.is_file())
            raw_sarif = sarif_path.read_bytes()
            self.assertEqual(raw_sarif.count(36), 0)
            self.assertEqual(json.loads(raw_sarif.decode("utf-8"))["version"], "2.1.0")

    def test_09_direct_adapter_export_sanitizes_unsafe_uri(self) -> None:
        rep = audit_g90_v2_bundle(build_g90_v2_adversarial_demo_bundle())
        self.assertEqual(rep["verdict"], "REJECT")
        sarif = export_g90_v2_sarif_v210(rep, artifact_uri="../../etc/passwd")
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(sarif["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "invalid_uri_blocked")
        self.assertNotIn(chr(36), json.dumps(sarif))


    def test_10_fail_closed_on_non_string_uri_falsy_tie_break_and_dir_sarif_out(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = pathlib.Path(tmp)
            for idx, bad_uri in enumerate((None, True, 123, ["a.py"])):  # type: ignore[list-item]
                b = build_g90_v2_selftest_bundle()
                b["sarif_artifact_uri"] = bad_uri
                p = tmp_dir / f"bad_uri_{idx}.json"
                p.write_text(json.dumps(b), encoding="utf-8")
                rc, out = _run_cli(["check-g90-v2", str(p)])
                self.assertEqual(rc, 1)
                self.assertEqual(json.loads(out)["primary_code"], "PG-G90-V2-INPUT-INVALID")

            for idx, bad_tie in enumerate((False, 0, "", {}, None)):
                b = build_g90_v2_selftest_bundle()
                b["tie_break_latencies"] = bad_tie
                p = tmp_dir / f"bad_tie_{idx}.json"
                p.write_text(json.dumps(b), encoding="utf-8")
                rc, out = _run_cli(["check-g90-v2", str(p)])
                self.assertEqual(rc, 1)
                self.assertEqual(json.loads(out)["primary_code"], "PG-G90-V2-INPUT-INVALID")

            rc_dir, out_dir = _run_cli(["check-g90-v2", "--self-test", "--sarif-out", str(tmp_dir)])
            self.assertEqual(rc_dir, 1)
            self.assertEqual(json.loads(out_dir)["primary_code"], "PG-G90-V2-INPUT-INVALID")


if __name__ == "__main__":
    unittest.main()
