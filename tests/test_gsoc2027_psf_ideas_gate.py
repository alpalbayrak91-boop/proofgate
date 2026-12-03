# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate GSoC 2027 PSF Sub-Org Ideas & FLOSS/fund validator (v2.0.0)."""
from __future__ import annotations

import json
import pathlib
import tempfile
import unittest

from proofgate.gsoc2027_psf_ideas_gate import (
    GATE_ID,
    audit_floss_fund_manifest,
    audit_gsoc2027_ideas_bundle,
    main,
    parse_project_ideas_html,
    parse_project_ideas_markdown,
    strip_markdown_fenced_blocks,
)


def _build_valid_fixture(root: pathlib.Path, *, extra_md: str = "", html_override: str = "") -> None:
    (root / "docs").mkdir(parents=True, exist_ok=True)
    (root / "docs" / "local_ref.md").write_text("# Local Ref\n", encoding="utf-8")
    md = (
        "## About ProofGate\nZero-dependency verification (0.00 USD).\n"
        "## Contacting ProofGate\nConfirmed 1 / 3 mentor. Zero cold email.\n"
        "## Getting Started\nRead [ref](local_ref.md \"Local Reference\").\n"
        "## Writing Your GSoC Application\nUse ProofGate: title prefix.\n"
        "## Project Ideas\n"
        "### 1. Small AST Starter\n"
        "- **Project description:** desc\n- **Skills:** py\n- **Difficulty level:** Easy\n"
        "- **Related Readings/Links:** [ref](local_ref.md)\n- **Potential mentors:** Alp Albayrak\n"
        "- **Project Length:** Small (90 hours)\n"
        "### 2. Medium SARIF Explorer\n"
        "- **Project description:** desc\n- **Skills:** py\n- **Difficulty level:** Beginner\n"
        "- **Related Readings/Links:** [ref](local_ref.md)\n- **Potential mentors:** Alp Albayrak\n"
        "- **Project Length:** Medium (175 hours)\n"
        "### 3. Merkle Checkpoint CLI\n"
        "- **Project description:** desc\n- **Skills:** py\n- **Difficulty level:** Intermediate\n"
        "- **Related Readings/Links:** [ref](local_ref.md)\n- **Potential mentors:** Alp Albayrak\n"
        "- **Project Length:** Medium (175 hours)\n"
        "### 4. Lake Import Graph Scanner\n"
        "- **Project description:** desc\n- **Skills:** py\n- **Difficulty level:** Intermediate\n"
        "- **Related Readings/Links:** [ref](local_ref.md)\n- **Potential mentors:** Alp Albayrak\n"
        "- **Project Length:** Large (350 hours)\n"
        "### 5. Stateful MCP DIFC Proxy\n"
        "- **Project description:** desc\n- **Skills:** py\n- **Difficulty level:** Hard\n"
        "- **Related Readings/Links:** [ref](local_ref.md)\n- **Potential mentors:** Alp Albayrak\n"
        "- **Project Length:** Large (350 hours)\n"
        "## Proposing Your Own Project Idea\nOpen public GitHub issue.\n"
        "## Co-Mentor Role Matrix\n"
        "| Track | Status |\n| :--- | :--- |\n"
        "| Role Track A | OPEN_ROLE_OPT_IN_REQUIRED |\n"
        "| Role Track B | OPEN_ROLE_OPT_IN_REQUIRED |\n"
        + extra_md
    )
    html = html_override or (
        "<!doctype html><html lang=\"en\"><head>"
        "<meta http-equiv=\"Content-Security-Policy\" content=\"default-src 'none'; style-src 'unsafe-inline'\">"
        "<title>ProofGate Ideas</title></head><body><p>ProofGate: prefix</p><a href=\"local_ref.md\">ref</a>"
        "<div class=\"idea\"><h3>1. Small AST Starter</h3><p>Difficulty: Easy Project Length: Small (90 hours)</p>"
        "<p>Project description: d Skills: s Related Readings/Links: r Potential mentors: Alp Albayrak</p></div>"
        "<div class=\"idea\"><h3>2. Medium SARIF Explorer</h3><p>Difficulty: Beginner Project Length: Medium (175 hours)</p>"
        "<p>Project description: d Skills: s Related Readings/Links: r Potential mentors: Alp Albayrak</p></div>"
        "<div class=\"idea\"><h3>3. Merkle Checkpoint CLI</h3><p>Difficulty: Intermediate Project Length: Medium (175 hours)</p>"
        "<p>Project description: d Skills: s Related Readings/Links: r Potential mentors: Alp Albayrak</p></div>"
        "<div class=\"idea\"><h3>4. Lake Import Graph Scanner</h3><p>Difficulty: Intermediate Project Length: Large (350 hours)</p>"
        "<p>Project description: d Skills: s Related Readings/Links: r Potential mentors: Alp Albayrak</p></div>"
        "<div class=\"idea\"><h3>5. Stateful MCP DIFC Proxy</h3><p>Difficulty: Hard Project Length: Large (350 hours)</p>"
        "<p>Project description: d Skills: s Related Readings/Links: r Potential mentors: Alp Albayrak</p></div>"
        "</body></html>"
    )
    (root / "docs" / "GSOC_2027_PROJECT_IDEAS.md").write_text(md, encoding="utf-8")
    (root / "docs" / "gsoc-2027-ideas.html").write_text(html, encoding="utf-8")


class TestGsoc2027PsfIdeasGate(unittest.TestCase):
    def setUp(self) -> None:
        self.repo_root = pathlib.Path(__file__).resolve().parent.parent

    def test_repository_gsoc2027_and_floss_bundle_passes_all_invariants(self) -> None:
        report = audit_gsoc2027_ideas_bundle(self.repo_root, check_floss_manifest=True)
        self.assertEqual(report.gate_id, GATE_ID)
        self.assertTrue(report.admitted, msg=f"Unexpected findings: {report.findings}")
        self.assertEqual(report.verdict_code, "PSF_SUBORG_IDEAS_READY")
        self.assertGreaterEqual(report.beginner_count, 2)
        self.assertGreaterEqual(report.intermediate_175h_count, 2)
        self.assertGreaterEqual(report.hard_350h_count, 1)
        self.assertTrue(report.ordered_easiest_to_hardest)
        self.assertEqual(report.unconfirmed_external_comentor_count, 0)
        self.assertGreaterEqual(report.open_comentor_role_track_count, 3)
        self.assertTrue(report.html_mirror_parity)
        self.assertTrue(report.floss_manifest_admitted)
        self.assertEqual(report.missing_sections, ())
        self.assertEqual(report.missing_links, ())
        self.assertEqual(len(report.receipt_sha256), 64)

    def test_cli_self_test_exit_zero(self) -> None:
        rc = main(["--repo-root", str(self.repo_root), "--self-test"])
        self.assertEqual(rc, 0)

    def test_zero_chr36_across_gsoc_floss_and_lean_artifacts(self) -> None:
        targets = (
            self.repo_root / "docs" / "GSOC_2027_PROJECT_IDEAS.md",
            self.repo_root / "docs" / "gsoc-2027-ideas.html",
            self.repo_root / "funding.json",
            self.repo_root / ".well-known" / "funding-manifest-urls",
            self.repo_root / "formal" / "ProofGateGsocPsfAndFlossFundSoundness.lean",
            self.repo_root / "proofgate" / "gsoc2027_psf_ideas_gate.py",
            pathlib.Path(__file__).resolve(),
        )
        for path in targets:
            self.assertTrue(path.is_file(), msg=f"Missing artifact: {path}")
            self.assertEqual(path.read_bytes().count(36), 0, msg=f"ASCII-36 found in {path.name}")

    def test_rejects_unconsented_public_comentor_personal_handle(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            _build_valid_fixture(
                root,
                extra_md="| Jane Doe (https://github.com/janedoe) | UNCONFIRMED_CANDIDATE |\n",
            )
            rep = audit_gsoc2027_ideas_bundle(root)
            self.assertFalse(rep.admitted)
            self.assertEqual(rep.unconfirmed_external_comentor_count, 1)
            self.assertIn("UNCONSENTED_PUBLIC_COMENTOR_LISTING:1", "|".join(rep.findings))

    def test_rejects_mehmet_alp_author_attribution_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            _build_valid_fixture(root, extra_md="\nPrimary Mentor: Mehmet Alp Albayrak\n")
            rep = audit_gsoc2027_ideas_bundle(root)
            self.assertFalse(rep.admitted)
            self.assertIn("AUTHOR_ATTRIBUTION_DRIFT_MEHMET_PREFIX", rep.findings)

    def test_rejects_markdown_and_html_path_traversal_links(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            outer = pathlib.Path(tmp)
            (outer / "secret.txt").write_text("outside", encoding="utf-8")
            repo = outer / "repo"
            _build_valid_fixture(repo, extra_md="\nEscape [leak](../../secret.txt)\n")
            html_p = repo / "docs" / "gsoc-2027-ideas.html"
            html_p.write_text(
                html_p.read_text(encoding="utf-8").replace("local_ref.md", "../../secret.txt"),
                encoding="utf-8",
            )
            rep = audit_gsoc2027_ideas_bundle(repo)
            self.assertFalse(rep.admitted)
            joined = "|".join(rep.findings)
            self.assertIn("PATH_TRAVERSAL_MD_LINK:../../secret.txt", joined)
            self.assertIn("PATH_TRAVERSAL_HTML_LINK:../../secret.txt", joined)

    def test_rejects_stub_html_mirror_drift_and_missing_csp(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            _build_valid_fixture(root, html_override="<html><body>ProofGate: stub only</body></html>")
            rep = audit_gsoc2027_ideas_bundle(root)
            self.assertFalse(rep.admitted)
            self.assertFalse(rep.html_mirror_parity)
            joined = "|".join(rep.findings)
            self.assertIn("HTML_MISSING_STRICT_CSP", joined)
            self.assertIn("HTML_MIRROR_PARITY_DRIFT", joined)

    def test_strips_fenced_code_blocks_preventing_heading_spoof(self) -> None:
        spoofed = "```markdown\n## Project Ideas\n### 1. Fake Idea\n```\nReal text."
        defenced = strip_markdown_fenced_blocks(spoofed)
        self.assertNotIn("## Project Ideas", defenced)
        self.assertEqual(parse_project_ideas_markdown(spoofed), [])

    def test_admits_90h_beginner_and_350h_intermediate_while_rejecting_90h_hard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            _build_valid_fixture(root)
            rep_ok = audit_gsoc2027_ideas_bundle(root)
            self.assertTrue(rep_ok.admitted, msg=f"Expected valid 90h/350h fixture: {rep_ok.findings}")
            md_p = root / "docs" / "GSOC_2027_PROJECT_IDEAS.md"
            md_p.write_text(
                md_p.read_text(encoding="utf-8").replace(
                    "### 5. Stateful MCP DIFC Proxy\n- **Project description:** desc\n- **Skills:** py\n- **Difficulty level:** Hard\n- **Related Readings/Links:** [ref](local_ref.md)\n- **Potential mentors:** Alp Albayrak\n- **Project Length:** Large (350 hours)",
                    "### 5. Stateful MCP DIFC Proxy\n- **Project description:** desc\n- **Skills:** py\n- **Difficulty level:** Hard\n- **Related Readings/Links:** [ref](local_ref.md)\n- **Potential mentors:** Alp Albayrak\n- **Project Length:** Small (90 hours)",
                ),
                encoding="utf-8",
            )
            rep_bad = audit_gsoc2027_ideas_bundle(root)
            self.assertFalse(rep_bad.admitted)
            self.assertIn("IDEA_5_INVALID_TIER_HOURS:HARD:90", "|".join(rep_bad.findings))

    def test_rejects_inverted_difficulty_order_and_missing_fields(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "docs").mkdir()
            bad_md = (
                "## About ProofGate\nText.\n"
                "## Contacting ProofGate\n1 / 3 mentor. Zero cold email.\n"
                "## Getting Started\nText.\n"
                "## Writing Your GSoC Application\nUse ProofGate: title.\n"
                "## Project Ideas\n"
                "### 1. Hard First\n"
                "- **Project description:** desc\n- **Skills:** py\n"
                "- **Difficulty level:** Hard\n"
                "- **Related Readings/Links:** [self](gsoc-2027-ideas.html)\n"
                "- **Potential mentors:** Alp Albayrak\n"
                "- **Project Length:** Large (350 hours)\n"
                "### 2. Easy Second\n"
                "- **Project description:** desc\n- **Difficulty level:** Easy\n"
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
            self.assertIn("INSUFFICIENT_OPEN_COMENTOR_ROLE_TRACKS", joined)

    def test_parse_project_ideas_markdown_and_html_parity_on_repo(self) -> None:
        md_text = (self.repo_root / "docs" / "GSOC_2027_PROJECT_IDEAS.md").read_text(encoding="utf-8")
        html_text = (self.repo_root / "docs" / "gsoc-2027-ideas.html").read_text(encoding="utf-8")
        md_ideas = parse_project_ideas_markdown(md_text)
        html_ideas, csp_ok, _ = parse_project_ideas_html(html_text)
        self.assertTrue(csp_ok)
        self.assertEqual(len(md_ideas), 6)
        self.assertEqual(len(html_ideas), 6)
        self.assertEqual(
            [i.difficulty_bucket for i in md_ideas],
            ["EASY", "EASY", "INTERMEDIATE", "INTERMEDIATE", "HARD", "HARD"],
        )
        self.assertEqual([i.hours for i in md_ideas], [175, 175, 175, 175, 350, 350])
        self.assertEqual([i.hours for i in html_ideas], [175, 175, 175, 175, 350, 350])

    def test_repository_floss_fund_manifest_passes(self) -> None:
        floss = audit_floss_fund_manifest(self.repo_root)
        self.assertTrue(floss.admitted, msg=f"Unexpected FLOSS findings: {floss.findings}")
        self.assertEqual(floss.verdict_code, "FLOSS_MANIFEST_READY")
        self.assertEqual(floss.entity_name, "Alp Albayrak")
        self.assertEqual(floss.project_guid, "proofgate")
        self.assertEqual(floss.floss_annual_usd, 25000)
        self.assertTrue(floss.well_known_url.endswith("/funding.json"))

    def test_floss_fund_manifest_rejects_out_of_bounds_and_non_usd(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / ".well-known").mkdir()
            (root / ".well-known" / "funding-manifest-urls").write_text(
                "https://raw.githubusercontent.com/alpalbayrak91-boop/proofgate/main/funding.json\n",
                encoding="utf-8",
            )
            bad_manifest = {
                "version": "v1.1.0",
                "entity": {"type": "individual", "name": "Alp Albayrak"},
                "projects": [{"guid": "proofgate", "licenses": ["spdx:MIT"]}],
                "funding": {
                    "channels": [{"guid": "bank-1", "type": "bank"}],
                    "plans": [
                        {
                            "guid": "floss-fund-tier",
                            "amount": 150000,
                            "currency": "EUR",
                            "channels": ["missing-chan"],
                        }
                    ],
                },
            }
            (root / "funding.json").write_text(json.dumps(bad_manifest), encoding="utf-8")
            rep = audit_floss_fund_manifest(root)
            self.assertFalse(rep.admitted)
            joined = "|".join(rep.findings)
            self.assertIn("NON_USD_PLAN_CURRENCY:EUR", joined)
            self.assertIn("DANGLING_PLAN_CHANNEL:floss-fund-tier", joined)
            self.assertIn("FLOSS_FUND_TRANCHE_OUT_OF_BOUNDS:150000", joined)

    def test_formal_soundness_lean_module_hygiene(self) -> None:
        lean_path = self.repo_root / "formal" / "ProofGateGsocPsfAndFlossFundSoundness.lean"
        src = lean_path.read_text(encoding="utf-8")
        self.assertIn("SPDX-License-Identifier: MIT", src.splitlines()[0])
        self.assertIn("What IS NOT proved", src)
        self.assertNotIn("sorryAx", src)
        self.assertNotIn("native_decide", src)
        self.assertEqual(src.count("#print axioms "), 10)


if __name__ == "__main__":
    unittest.main()
