# SPDX-License-Identifier: MIT
"""Adversarial regression tests for ProofGate Core v1.7 Trilogy-2 Hardening (PG-EXP-D1..D3, PG-EVAL-D1..D3, PG-MRK-D1..D3)."""
from __future__ import annotations

import math
import unittest
import xml.etree.ElementTree as ET

from proofgate.agent_eval import (
    PageCusumDetector,
    evaluate_agent_run,
    export_junit_xml,
    lexicographic_6tier_score,
)
from proofgate.muhur_rfc6962 import (
    EMPTY_TREE_ROOT_HEX,
    MerkleTree,
    canonical_json_dumps,
    hash_leaf,
    verify_consistency_proof,
    verify_inclusion_proof,
)
from proofgate.sarif_export import (
    SarifFinding,
    compute_partial_fingerprints,
    export_sarif,
    normalize_sarif_artifact_uri,
    span_to_utf16_region,
    utf16_offset_for_line_col,
)


class TestCoreV17Trilogy2Hardening(unittest.TestCase):
    def test_pg_exp_d1_dotfile_preservation_and_traversal_isolation(self) -> None:
        self.assertEqual(normalize_sarif_artifact_uri("./pkg/mod.py"), "pkg/mod.py")
        self.assertEqual(normalize_sarif_artifact_uri(".github/workflows/ci.yml"), ".github/workflows/ci.yml")
        fp_dot = compute_partial_fingerprints("PG-LEAN-001", ".github/workflows/ci.yml", 1, 1, "sorry")
        fp_plain = compute_partial_fingerprints("PG-LEAN-001", "github/workflows/ci.yml", 1, 1, "sorry")
        self.assertNotEqual(fp_dot, fp_plain)

        fp_trav = compute_partial_fingerprints("PG-LEAN-001", "../../etc/passwd", 1, 1, "sorry")
        fp_etc = compute_partial_fingerprints("PG-LEAN-001", "etc/passwd", 1, 1, "sorry")
        self.assertNotEqual(fp_trav, fp_etc)
        self.assertEqual(normalize_sarif_artifact_uri("file:///tmp/a.lean?q=1#h"), "tmp/a.lean")

    def test_pg_exp_d2_d3_unicode_line_parity_monotone_region_and_level_enum(self) -> None:
        src = "a\u2028b\nc"
        reg = span_to_utf16_region(src, 4, 5)
        self.assertEqual(reg["startLine"], 2)
        off, col = utf16_offset_for_line_col(src, 2, 1)
        self.assertEqual(col, 1)
        self.assertEqual(off, reg["char_utf16"])

        sarif = export_sarif([
            SarifFinding(
                rule_id="PG-LEAN-001",
                violation_code="REJECT_LEAN_SORRY",
                message="m",
                artifact_uri="a.lean",
                start_line=5,
                start_column=10,
                end_line=3,
                end_column=2,
                level="INVALID_LEVEL",
            )
        ])
        r0 = sarif["runs"][0]["results"][0]
        region = r0["locations"][0]["physicalLocation"]["region"]
        self.assertEqual(r0["level"], "error")
        self.assertEqual(region["endLine"], 5)
        self.assertEqual(region["endColumn"], 10)

    def test_pg_eval_d1_anti_cancellation_and_strict_bool_parsing(self) -> None:
        res_neg = evaluate_agent_run({"run_id": "neg", "p0_fake_commit": 1, "p0_defects": -1, "quality_bps": 9000})
        self.assertFalse(res_neg["passed"])
        self.assertEqual(res_neg["score_4gate_bps"], -26_000)
        self.assertEqual(res_neg["score_6tier"], 0)

        res_str = evaluate_agent_run({
            "run_id": "strfalse",
            "git_sha_present": "false",
            "lean_zero_sorry": "false",
            "referee_approved": "false",
            "quality_bps": 9000,
        })
        self.assertFalse(res_str["passed"])
        self.assertEqual(res_str["score_4gate_bps"], -26_000)
        self.assertEqual(lexicographic_6tier_score(
            workspace_ok=True, capability_ok=True, provenance_ok=True,
            liveness_ok=True, budget_ok=True, p1_total=-1, quality_bps=9000,
        ), 0)

    def test_pg_eval_d2_d3_cusum_finite_guard_and_junit_xml10_sanitization(self) -> None:
        for bad_kwargs in (
            {"target": math.nan},
            {"slack": math.inf},
            {"threshold": math.nan},
            {"threshold": math.inf},
            {"target": True},
        ):
            with self.assertRaises(ValueError):
                PageCusumDetector(**bad_kwargs)  # type: ignore[arg-type]
        det = PageCusumDetector()
        with self.assertRaises(ValueError):
            det.update(True)  # type: ignore[arg-type]

        xml_str = export_junit_xml({"verdict": "REJECT", "primary_code": "BAD\x00CODE", "violations": ["V\x0b1"]})
        self.assertNotIn("\x00", xml_str)
        ET.fromstring(xml_str)

    def test_pg_mrk_d1_d2_d3_strict_types_iterative_inclusion_and_jcs_subclass(self) -> None:
        leaf = b"hello"
        root1 = hash_leaf(leaf).hex()
        self.assertFalse(verify_inclusion_proof(leaf, False, True, [], root1))  # type: ignore[arg-type]
        self.assertFalse(verify_inclusion_proof(leaf, 0.0, 1.0, [], root1))  # type: ignore[arg-type]
        self.assertFalse(verify_inclusion_proof(leaf, 0, 1, "", root1))  # type: ignore[arg-type]
        self.assertFalse(verify_inclusion_proof("hello", 0, 1, [], root1))  # type: ignore[arg-type]
        self.assertFalse(verify_inclusion_proof(leaf, 0, 1 << 2000, ["00" * 32] * 1500, root1))
        self.assertFalse(verify_consistency_proof(0, 1, [], EMPTY_TREE_ROOT_HEX, EMPTY_TREE_ROOT_HEX))

        class BadInt(int):
            def __str__(self) -> str:
                return '1,"injected":true'

        with self.assertRaises(TypeError):
            canonical_json_dumps({"x": BadInt(1)})

        tree = MerkleTree([f"leaf-{i}".encode() for i in range(17)])
        for i in range(17):
            inc = tree.inclusion_proof(i)
            self.assertTrue(verify_inclusion_proof(f"leaf-{i}".encode(), inc["leaf_index"], inc["tree_size"], inc["audit_path"], inc["root"]))


if __name__ == "__main__":
    unittest.main()
