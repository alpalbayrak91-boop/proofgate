# SPDX-License-Identifier: MIT
"""Regression tests for G77 v2.0.0 CLI routing, --health wiring, showcase flags,
and check-g77-v2 --engine v077 fail-closed conflict rejection.
"""

from __future__ import annotations

import ast
import json
import subprocess
import sys
import unittest
from pathlib import Path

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


class TestG77V2CliRoutingHealthAndConflictRegression(unittest.TestCase):
    def test_check_g77_v2_health_flag_wires_to_engine_health(self) -> None:
        for cmd in (
            ("check-g77-v2", "--health"),
            ("check-g77", "--health"),
            ("g77", "--health"),
        ):
            with self.subTest(cmd=cmd):
                proc = _run_cli(*cmd)
                self.assertEqual(proc.returncode, 0, msg=proc.stderr)
                data = json.loads(proc.stdout)
                self.assertEqual(data["status"], "ok")
                self.assertEqual(data["engine"], "proofgate_g77_v2_hardened")
                self.assertEqual(data["version"], "2.0.0")

    def test_check_g77_v2_engine_v077_conflict_fails_closed(self) -> None:
        for cmd in (
            ("check-g77-v2", "--engine", "v077", "--self-test"),
            ("check-g77", "--health", "--engine", "v077"),
        ):
            with self.subTest(cmd=cmd):
                proc = _run_cli(*cmd)
                self.assertNotEqual(proc.returncode, 0, msg=proc.stdout)
                data = json.loads(proc.stdout)
                self.assertEqual(data["verdict"], "REJECT")
                self.assertEqual(data["primary_code"], "REJECT_G77_CONFLICTING_ENGINE_FLAGS")

    def test_check_g77_v2_and_engine_v2_do_not_drop_showcase_flags(self) -> None:
        for cmd in (
            ("check-g77-v2", "--creativedc-qvs-showcase"),
            ("check-g77", "--engine", "v2", "--creativedc-qvs-showcase"),
        ):
            with self.subTest(cmd=cmd):
                proc = _run_cli(*cmd)
                self.assertEqual(proc.returncode, 0, msg=proc.stderr)
                data = json.loads(proc.stdout)
                self.assertEqual(data["verdict"], "ACCEPT")
                self.assertNotEqual(data.get("primary_code"), "PG77_V2_HARDENED_PASS")
                self.assertIn("operators", data)

        for cmd in (
            ("check-g77-v2", "--showcase-benchmark"),
            ("check-g77", "--engine", "v2", "--showcase-benchmark"),
        ):
            with self.subTest(cmd=cmd):
                proc = _run_cli(*cmd)
                self.assertEqual(proc.returncode, 0, msg=proc.stderr)
                data = json.loads(proc.stdout)
                self.assertEqual(data["verdict"], "ACCEPT")
                self.assertNotEqual(data.get("primary_code"), "PG77_V2_HARDENED_PASS")
                self.assertEqual(data.get("primary_code"), "PG77_BENCHMARK_PASS")

    def test_hygiene_spdx_zero_chr36_zero_ast_assert(self) -> None:
        src = (REPO_ROOT / "tests/test_g77_v2_cli_routing_health_and_conflict_regression.py").read_text(
            encoding="utf-8"
        )
        self.assertTrue(src.startswith("# SPDX-License-Identifier: MIT"))
        self.assertNotIn(chr(36), src)
        tree = ast.parse(src)
        self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])


if __name__ == "__main__":
    unittest.main()
