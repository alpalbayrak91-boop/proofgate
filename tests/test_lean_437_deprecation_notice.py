# SPDX-License-Identifier: MIT
"""Regression tests for Lean 4.37+ boundary & deprecation notices."""
from pathlib import Path
import unittest

from proofgate.cli import build_cli_parser


REPO_ROOT = Path(__file__).resolve().parent.parent


class TestLean437DeprecationNotice(unittest.TestCase):
    def test_readme_documents_lean_437_boundary_and_t06_t09(self) -> None:
        readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("lake check --paranoid", readme)
        self.assertIn("lake comparator --paranoid", readme)
        self.assertIn("docs/LEAN_437_BENCHMARK.md", readme)
        self.assertIn("@[implemented_by]", readme)
        self.assertIn("@[extern]", readme)
        self.assertIn("transitive `import`", readme)
        self.assertIn("uMTF54muYL", readme)
        self.assertIn("edisonly1/proofgate", readme)
        self.assertIn("proofgate-runtime", readme)

    def test_benchmark_doc_records_8_sinama_and_t06_t09(self) -> None:
        doc = (REPO_ROOT / "docs" / "LEAN_437_BENCHMARK.md").read_text(encoding="utf-8")
        for token in (
            "acik17305",
            "karakter",
            "saglam",
            "T01_clean",
            "T06_implemented_by",
            "T07_extern",
            "T08_set_option",
            "T09_vacuous",
            "lake comparator --paranoid",
        ):
            self.assertIn(token, doc, f"Missing {token} in benchmark doc")

    def test_cli_help_marks_kernel_diff_deprecated_and_check_lean_companion(self) -> None:
        parser = build_cli_parser()
        sub_actions = [a for a in parser._actions if getattr(a, "choices", None)]
        help_map = {}
        for action in sub_actions:
            for choice_action in getattr(action, "_choices_actions", []):
                help_map[choice_action.dest] = choice_action.help or ""
        self.assertIn("DEPRECATED", help_map["check-kernel"])
        self.assertIn("lake check --paranoid", help_map["check-kernel"])
        self.assertIn("DEPRECATED", help_map["diff-lean"])
        self.assertIn("lake comparator --paranoid", help_map["diff-lean"])
        self.assertIn("source-policy pre-screen", help_map["check-lean"])
        self.assertIn("--scan-imports", help_map["check-lean"])
        self.assertIn("lake check --paranoid", help_map["check-lean"])


if __name__ == "__main__":
    unittest.main()
