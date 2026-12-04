# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Community health, funding manifest, and governance parity checks for ProofGate."""

from __future__ import annotations

from pathlib import Path
import re
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
CANONICAL_ORCID = "0009-0008-9737-4477"


class TestGovernanceCommunityHealthParity(unittest.TestCase):
    """Verify OSS governance, security, contribution, funding, and citation parity."""

    def test_required_community_health_files_exist_and_zero_chr36(self) -> None:
        required = (
            "GOVERNANCE.md",
            "CONTRIBUTING.md",
            "CODE_OF_CONDUCT.md",
            "SECURITY.md",
            "LICENSE",
            "CITATION.cff",
            "funding.json",
            ".github/FUNDING.yml",
        )
        for rel in required:
            path = REPO_ROOT / rel
            self.assertTrue(path.is_file(), f"Missing community health file: {rel}")
            raw = path.read_bytes()
            self.assertGreater(len(raw), 50, f"Unexpectedly small file: {rel}")
            if rel in ("GOVERNANCE.md", "CONTRIBUTING.md", "CITATION.cff", "funding.json", ".github/FUNDING.yml"):
                self.assertEqual(raw.count(36), 0, f"ASCII-36 byte found in {rel}")

    def test_governance_sections_and_no_broken_local_file_refs(self) -> None:
        gov_text = (REPO_ROOT / "GOVERNANCE.md").read_text(encoding="utf-8")
        for heading in (
            "## 1. Project Leadership and Maintainer Roles",
            "## 2. Decision-Making Process and Fail-Closed Invariants",
            "## 3. Security Governance and Vulnerability Response SLAs",
            "## 4. Release Versioning and Provenance",
            "## 5. Succession and Continuity",
            "## 6. Contributions, Sponsorship, and Code of Conduct",
        ):
            self.assertIn(heading, gov_text)
        self.assertIn(CANONICAL_ORCID, gov_text)
        self.assertNotIn("SPONSORS.md", gov_text)

        for ref in re.findall(r"`((?:\.github/)?[A-Za-z0-9_.-]+\.(?:md|cff|json|yml))`", gov_text):
            self.assertTrue((REPO_ROOT / ref).is_file(), f"Broken local file reference in GOVERNANCE.md: {ref}")

        contrib_text = (REPO_ROOT / "CONTRIBUTING.md").read_text(encoding="utf-8")
        self.assertIn("[GOVERNANCE.md](GOVERNANCE.md)", contrib_text)

        cff_text = (REPO_ROOT / "CITATION.cff").read_text(encoding="utf-8")
        self.assertIn(CANONICAL_ORCID, cff_text)


if __name__ == "__main__":
    unittest.main()
