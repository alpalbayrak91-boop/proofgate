# SPDX-License-Identifier: MIT
"""Regression tests for G77 v2.0.0 CLI flag-to-engine wiring and fail-closed guards."""

from __future__ import annotations

import ast
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from proofgate.g77_engine_v2 import build_g77_selftest_bundle

REPO_ROOT = Path(__file__).resolve().parents[1]


def _run_cli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-m", "proofgate.cli", *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )


class TestG77V2CliFlagEngineWiring(unittest.TestCase):
    def test_check_g77_flag_v2_routes_to_real_g77_engine_v2(self) -> None:
        proc = _run_cli("check-g77", "--v2", "--self-test", "--format", "json")
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["verdict"], "ACCEPT")
        self.assertEqual(data["gate_bps"], 65400)
        self.assertEqual(data["engine"], "proofgate_g77_v2_hardened")

    def test_check_g77_flag_v2_enforces_thresholds_and_rejects_nan_neg_strict(self) -> None:
        for flag_args in (
            ("--dyadic-threshold", "nan"),
            ("--vs2-threshold", "-5.0"),
            ("--dyadic-threshold", "0.999", "--vs2-threshold", "3.99"),
        ):
            proc = _run_cli("check-g77", "--v2", "--self-test", *flag_args)
            self.assertNotEqual(proc.returncode, 0, msg=str(flag_args))
            data = json.loads(proc.stdout)
            self.assertEqual(data["verdict"], "REJECT")
            self.assertIn("PG77-VENDI-POLICY-DOWNGRADE", data.get("violations", []))

    def test_check_g77_flag_v2_processes_valid_json_and_rejects_corrupt_evidence(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            valid_path = Path(td) / "valid_bundle.json"
            valid_path.write_text(json.dumps(build_g77_selftest_bundle()), encoding="utf-8")
            p_ok = _run_cli("check-g77", "--v2", str(valid_path))
            self.assertEqual(p_ok.returncode, 0, msg=p_ok.stderr)
            d_ok = json.loads(p_ok.stdout)
            self.assertEqual(d_ok["verdict"], "ACCEPT")
            self.assertEqual(d_ok["engine"], "proofgate_g77_v2_hardened")

            dup_path = Path(td) / "dup_key.json"
            dup_path.write_text('{"a": 1, "a": 2}', encoding="utf-8")
            p_dup = _run_cli("check-g77", "--v2", str(dup_path))
            self.assertNotEqual(p_dup.returncode, 0)
            self.assertEqual(json.loads(p_dup.stdout)["verdict"], "REJECT")

            empty_path = Path(td) / "empty.json"
            empty_path.write_text("{}", encoding="utf-8")
            p_empty = _run_cli("check-g77", "--v2", str(empty_path))
            self.assertNotEqual(p_empty.returncode, 0)
            self.assertEqual(json.loads(p_empty.stdout)["verdict"], "REJECT")

    def test_conflicting_v2_and_v077_flags_and_nonpositive_pbt_trials_fail_closed(self) -> None:
        p_conf = _run_cli("check-g77", "--v2", "--engine", "v077", "--self-test")
        self.assertNotEqual(p_conf.returncode, 0)
        self.assertEqual(json.loads(p_conf.stdout)["verdict"], "REJECT")

        for bad_trials in ("0", "-10"):
            p_pbt = _run_cli("check-g77-v2", "--comparative-audit", "--pbt-trials", bad_trials)
            self.assertNotEqual(p_pbt.returncode, 0)
            self.assertEqual(json.loads(p_pbt.stdout)["verdict"], "REJECT")

    def test_static_hygiene_zero_ast_assert_and_zero_chr36(self) -> None:
        for rel in (
            "proofgate/cli.py",
            "proofgate/g77_engine_v2.py",
            "tests/test_g77_v2_cli_flag_engine_wiring.py",
        ):
            src = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, msg=rel)
            tree = ast.parse(src)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], msg=rel)


if __name__ == "__main__":
    unittest.main()
