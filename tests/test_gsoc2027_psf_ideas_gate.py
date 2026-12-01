# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate GSoC 2027 PSF Sub-Org Project Ideas validator."""
from __future__ import annotations

import pathlib
import tempfile
import unittest

from proofgate.gsoc2027_psf_ideas_gate import (
    GATE_ID,
    audit_gsoc2027_ideas_bundle,
    main,
    parse_project_ideas_markdown,
)


class TestGsoc2027PsfIdeasGate(unittest.TestCase):
    def setUp(self) -> None:
        self.repo_root = pathlib.Path(__file__).resolve().parent.parent

    def test_repository_gsoc2027_bundle_passes_all_psf_invariants(self) -> None:
        report = audit_gsoc2027_ideas_bundle(self.repo_root)
        self.assertEqual(report.gate_id, GATE_ID)
        self.assertTrue(report.admitted, msg=f"Unexpected findings: {report.findings}")
        self.assertEqual(report.verdict_code, "PSF_SUBORG_IDEAS_READY")
        self.assertGreaterEqual(report.beginner_count, 2)
        self.assertGreaterEqual(report.intermediate_175h_count, 2)
        self.assertGreaterEqual(report.hard_350h_count, 1)
        self.assertTrue(report.ordered_easiest_to_hardest)
        self.assertGreaterEqual(report.unconfirmed_external_comentor_count, 2)
        self.assertEqual(report.missing_sections, ())
        self.assertEqual(report.missing_links, ())
        self.assertEqual(len(report.receipt_sha256), 64)

    def test_cli_self_test_exit_zero(self) -> None:
        rc = main(["--repo-root", str(self.repo_root), "--self-test"])
        self.assertEqual(rc, 0)

    def test_zero_chr36_across_gsoc_artifacts(self) -> None:
        targets = (
            self.repo_root / "docs" / "GSOC_2027_PROJECT_IDEAS.md",
            self.repo_root / "docs" / "gsoc-2027-ideas.html",
            self.repo_root / "proofgate" / "gsoc2027_psf_ideas_gate.py",
            pathlib.Path(__file__).resolve(),
        )
        for path in targets:
            self.assertTrue(path.is_file(), msg=f"Missing artifact: {path}")
            self.assertEqual(path.read_bytes().count(36), 0, msg=f"ASCII-36 found in {path.name}")

    def test_rejects_inverted_difficulty_order_and_missing_fields(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "docs").mkdir()
            bad_md = (
                "## About ProofGate\nText.\n"
                "## Contacting ProofGate\nZero cold email.\n"
                "## Getting Started\nText.\n"
                "## Writing Your GSoC Application\nUse ProofGate: title.\n"
                "## Project Ideas\n"
                "### 1. Hard First\n"
                "- **Project description:** desc\n"
                "- **Skills:** py\n"
                "- **Difficulty level:** Hard\n"
                "- **Related Readings/Links:** [self](gsoc-2027-ideas.html)\n"
                "- **Potential mentors:** mentor\n"
                "- **Project Length:** Large (350 hours)\n"
                "### 2. Easy Second\n"
                "- **Project description:** desc\n"
                "- **Difficulty level:** Easy\n"
                "- **Project Length:** Medium (175 hours)\n"
                "## Proposing Your Own Project Idea\nText.\n"
            )
            (root / "docs" / "GSOC_2027_PROJECT_IDEAS.md").write_text(bad_md, encoding="utf-8")
            (root / "docs" / "gsoc-2027-ideas.html").write_text(
                "<html><body>ProofGate: demo</body></html>", encoding="utf-8"
            )
            rep = audit_gsoc2027_ideas_bundle(root)
            self.assertFalse(rep.admitted)
            self.assertFalse(rep.ordered_easiest_to_hardest)
            joined = "|".join(rep.findings)
            self.assertIn("IDEAS_NOT_ORDERED_EASIEST_TO_HARDEST", joined)
            self.assertIn("IDEA_2_MISSING_FIELDS", joined)
            self.assertIn("INSUFFICIENT_EXTERNAL_COMENTOR_CANDIDATES", joined)

    def test_parse_project_ideas_count_and_fields(self) -> None:
        md_text = (self.repo_root / "docs" / "GSOC_2027_PROJECT_IDEAS.md").read_text(encoding="utf-8")
        ideas = parse_project_ideas_markdown(md_text)
        self.assertEqual(len(ideas), 6)
        self.assertEqual([i.difficulty_bucket for i in ideas], [
            "EASY", "EASY", "INTERMEDIATE", "INTERMEDIATE", "HARD", "HARD"
        ])
        self.assertEqual([i.hours for i in ideas], [175, 175, 175, 175, 350, 350])


if __name__ == "__main__":
    unittest.main()
