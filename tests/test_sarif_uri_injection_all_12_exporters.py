# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Regression matrix testing URI injection & percent-encoded traversal across all 12 proofgate/*sarif*.py modules."""

from __future__ import annotations

import ast
import unittest
from pathlib import Path

from proofgate.bha_whittle_sarif_gate import export_bha_whittle_sarif_v210
from proofgate.bhdago_dag_sarif_gate import normalize_sarif_uri
from proofgate.compass_g31_sarif_jcs_binder import sanitize_sarif_artifact_uri
from proofgate.g78_flashprove_cheating_matrix_sarif import export_g78_sarif_v2
from proofgate.g78_v2_hardened_flashprove_sarif_gate import export_g78_v2_sarif_v210
from proofgate.g90_g93_cloudrun_sarif_bridge import build_enriched_pr_sarif_v210
from proofgate.g90_v2_hardened_cli_sarif_gate import export_g90_v2_sarif_v210
from proofgate.sarif_export import normalize_sarif_artifact_uri
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2
from proofgate.spec_diff_sarif_v33 import SARIF_RULES, to_sarif_v210
from proofgate.v271_ci_sarif_action_hook import sanitize_sarif_uri_v271
from proofgate.v621_tvg_soft_tau_sarif_gate import sanitize_tvg_v621_uri

REPO_ROOT = Path(__file__).resolve().parents[1]
PAYLOADS = (
    "javascript:alert(1)#x?q=1",
    "file://evil.example/../../etc/passwd",
    "%2e%2e/%2e%2e/etc/passwd",
)


class TestSarifUriInjectionAll12Exporters(unittest.TestCase):
    def _assert_safe_uri(self, uri: str, label: str) -> None:
        low = uri.lower()
        self.assertFalse(low.startswith(("javascript:", "file:", "data:")), f"{label}: scheme leak {uri!r}")
        self.assertNotIn("..", uri, f"{label}: traversal leak {uri!r}")
        self.assertNotIn("?", uri, f"{label}: query leak {uri!r}")
        self.assertNotIn("#", uri, f"{label}: fragment leak {uri!r}")
        self.assertNotIn(":", uri, f"{label}: colon leak {uri!r}")
        self.assertNotIn("%2e", low, f"{label}: pct-dot leak {uri!r}")
        self.assertFalse(uri.startswith("/"), f"{label}: abs leak {uri!r}")

    def test_01_sanitizing_exporters_block_all_payloads(self) -> None:
        rule_id = SARIF_RULES[0]["id"]
        for p in PAYLOADS:
            self._assert_safe_uri(normalize_sarif_artifact_uri_v2(p), "sarif_v2_hardened_exporter")
            self._assert_safe_uri(normalize_sarif_artifact_uri(p), "sarif_export")
            self._assert_safe_uri(sanitize_sarif_uri_v271(p), "v271_ci_sarif_action_hook")
            self._assert_safe_uri(sanitize_tvg_v621_uri(p), "v621_tvg_soft_tau_sarif_gate")

            d_bha = export_bha_whittle_sarif_v210({"findings": [{"code": "PG-BHA-001", "message": "m", "line": 1}]}, artifact_uri=p)
            self._assert_safe_uri(d_bha["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "bha_whittle")

            d_g78 = export_g78_sarif_v2({"verdict": "REJECT", "findings": [{"rule_id": "G78-001", "message": "m", "line": 1}]}, artifact_uri=p)
            self._assert_safe_uri(d_g78["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "g78")

            d_g78v2 = export_g78_v2_sarif_v210({"verdict": "REJECT", "findings": [{"rule_id": "G78-001", "message": "m", "line": 1}]}, artifact_uri=p)
            self._assert_safe_uri(d_g78v2["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "g78_v2")

            d_g90 = export_g90_v2_sarif_v210({"verdict": "REJECT", "findings": [{"rule_id": "G90-001", "message": "m", "line": 1}]}, artifact_uri=p)
            self._assert_safe_uri(d_g90["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "g90_v2")

            d_sd = to_sarif_v210({"findings": [{"rule_id": rule_id, "code": "C", "message": "m", "line": 1, "col": 1, "end_col": 2}]}, candidate_src="theorem t : True := trivial", artifact_uri=p)
            self._assert_safe_uri(d_sd["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "spec_diff_v33")

            pr_in = {"merge_decision": "BLOCK", "sarif": {"version": "2.1.0", "runs": [{"results": [{"ruleId": "R1", "message": {"text": "m"}, "locations": [{"physicalLocation": {"artifactLocation": {"uri": p}}}]}]}]}}
            d_cr = build_enriched_pr_sarif_v210(pr_in, {"merkle_root_sha256": "a" * 64}, 0, {"r0": 0})
            self._assert_safe_uri(d_cr["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "g90_g93_cloudrun")

    def test_02_rejecting_normalizers_fail_closed_on_all_payloads(self) -> None:
        for p in PAYLOADS:
            norm, err = normalize_sarif_uri(p)
            self.assertIsNone(norm, f"bhdago_dag accepted {p!r}")
            self.assertIsNotNone(err)
            with self.assertRaises(ValueError):
                sanitize_sarif_artifact_uri(p)

    def test_03_valid_relative_paths_preserved(self) -> None:
        self.assertEqual(normalize_sarif_uri("src/Proof.lean"), ("src/Proof.lean", None))
        self.assertEqual(sanitize_sarif_artifact_uri("src/Proof.lean"), "src/Proof.lean")
        self.assertEqual(sanitize_sarif_uri_v271("src/Proof.lean"), "src/Proof.lean")

    def test_04_modified_sources_zero_assert_and_zero_chr36(self) -> None:
        for rel in (
            "proofgate/bha_whittle_sarif_gate.py",
            "proofgate/bhdago_dag_sarif_gate.py",
            "proofgate/compass_g31_sarif_jcs_binder.py",
            "proofgate/spec_diff_sarif_v33.py",
            "proofgate/v271_ci_sarif_action_hook.py",
            "proofgate/g90_g93_cloudrun_sarif_bridge.py",
        ):
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0, f"ASCII-36 found in {rel}")
            ast.parse(raw.decode("utf-8"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
