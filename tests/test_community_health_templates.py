# SPDX-License-Identifier: MIT
import ast
import pathlib
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
REQUIRED = [
    "README.md",
    "LICENSE",
    "CODE_OF_CONDUCT.md",
    "CONTRIBUTING.md",
    ".github/ISSUE_TEMPLATE.md",
    ".github/ISSUE_TEMPLATE/bug_report.md",
    ".github/ISSUE_TEMPLATE/feature_request.md",
    ".github/PULL_REQUEST_TEMPLATE.md",
]

class TestProofGateCommunityHealth(unittest.TestCase):
    def test_01_required_files_exist(self):
        missing = [r for r in REQUIRED if not (REPO_ROOT / r).is_file() or (REPO_ROOT / r).stat().st_size < 40]
        self.assertEqual(missing, [], f"Missing community health files: {missing}")

    def test_02_new_templates_zero_0x24(self):
        offenders = [r for r in REQUIRED[4:] if (REPO_ROOT / r).is_file() and 0x24 in (REPO_ROOT / r).read_bytes()]
        self.assertEqual(offenders, [], f"Forbidden 0x24 byte in: {offenders}")

    def test_03_zero_bare_assert_in_verifier(self):
        tree = ast.parse(pathlib.Path(__file__).read_text(encoding="utf-8"))
        asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(asserts, [])

if __name__ == "__main__":
    unittest.main(verbosity=2)
