# SPDX-License-Identifier: MIT
"""Verify Lean 4.37 deprecation notice and official tool redirection."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
README_PATH = REPO_ROOT / "README.md"
BENCHMARK_DOC = REPO_ROOT / "docs" / "LEAN_437_BENCHMARK.md"


class TestLean437DeprecationNotice(unittest.TestCase):
    def test_readme_redirects_lean_437_users_to_official_lake_tools(self) -> None:
        readme = README_PATH.read_text(encoding="utf-8")
        self.assertIn("lake check --paranoid", readme)
        self.assertIn("lake comparator", readme)
        self.assertIn("docs/LEAN_437_BENCHMARK.md", readme)

    def test_benchmark_doc_exists_and_lists_all_8_cases(self) -> None:
        self.assertTrue(BENCHMARK_DOC.is_file())
        text = BENCHMARK_DOC.read_text(encoding="utf-8")
        for case_name in (
            "acik17305",
            "aksiyom",
            "karakter",
            "native",
            "nitelik",
            "saglam",
            "sahte_dokum",
            "sorry",
        ):
            self.assertIn(f"`{case_name}`", text)

    def test_cli_help_marks_lean_gates_deprecated_for_lean_437(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "proofgate.cli", "--help"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        normalized = " ".join(proc.stdout.split())
        self.assertIn("DEPRECATED for Lean 4.37+", normalized)
        self.assertIn("lake check --paranoid", normalized)
        self.assertIn("lake comparator", normalized)


if __name__ == "__main__":
    unittest.main()
