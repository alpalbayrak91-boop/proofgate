# SPDX-License-Identifier: MIT
"""Verification suite for ProofGate Pre-Proof SARIF v2.1.0 bridge."""

from __future__ import annotations

import json
import unittest

from proofgate import precheck_receipt as pr
from proofgate import sarif_export as se


class TestSarifPrecheckBridge(unittest.TestCase):
    def test_rule_catalog_and_zero_collision_with_signed_receipt_rules(self) -> None:
        self.assertEqual(se.rule_id_for_violation("PRECHECK_NO_COUNTEREXAMPLE"), "PG-PRE-000")
        self.assertEqual(se.rule_id_for_violation("PRECHECK_COUNTEREXAMPLE_FOUND"), "PG-PRE-001")
        self.assertEqual(se.rule_id_for_violation("PRECHECK_UNVERIFIABLE_LOCAL_DATA"), "PG-PRE-002")

        signed_and_kernel_rules = {
            se.rule_id_for_violation("REJECT_SIGNATURE_MISSING"),
            se.rule_id_for_violation("REJECT_SIGNATURE_MALFORMED"),
            se.rule_id_for_violation("REJECT_SIGNATURE_INVALID"),
            se.rule_id_for_violation("REJECT_PUBKEY_INVALID"),
            se.rule_id_for_violation("REJECT_OPENSSL_UNAVAILABLE"),
            se.rule_id_for_violation("REJECT_RECEIPT_MALFORMED"),
            se.rule_id_for_violation("REJECT_RECEIPT_UNBOUND"),
            se.rule_id_for_violation("REJECT_RECEIPT_KERNEL_FAILED"),
            se.rule_id_for_violation("REJECT_KERNEL_INVALID_ARGS"),
        }
        pre_rules = {"PG-PRE-000", "PG-PRE-001", "PG-PRE-002"}
        self.assertEqual(pre_rules & signed_and_kernel_rules, set())

        all_rule_ids = [meta[0] for meta in se._RULE_CATALOG.values()]
        for rid in ("PG-PRE-000", "PG-PRE-001", "PG-PRE-002"):
            self.assertEqual(all_rule_ids.count(rid), 1, f"Unexpected collision for {rid}")
        self.assertEqual(len(set(all_rule_ids)), 129)

    def test_demo_receipts_bridge_to_github_sarif_and_kural3(self) -> None:
        receipts = [
            pr.run_erdos11_small_odd_check(),
            pr.run_erdos787_a13_sym_check(),
            pr.run_oeis_local_snapshot_check("A403678", {"A000045": "fibonacci"}),
        ]
        findings_adv = se.findings_from_precheck_receipts(receipts, strict_unverifiable=False)
        self.assertEqual([f.rule_id for f in findings_adv], ["PG-PRE-000", "PG-PRE-001", "PG-PRE-002"])
        self.assertEqual([f.level for f in findings_adv], ["note", "error", "warning"])

        findings_strict = se.findings_from_precheck_receipts(receipts, strict_unverifiable=True)
        self.assertEqual([f.level for f in findings_strict], ["note", "error", "error"])

        sarif_gh = se.export_sarif(findings_adv, kural3_zero_chr36=False)
        run0 = sarif_gh["runs"][0]
        self.assertEqual(run0["tool"]["driver"]["name"], "ProofGate")
        self.assertEqual(run0["columnKind"], "utf16CodeUnits")
        self.assertEqual(len(run0["tool"]["driver"]["rules"]), 129)
        self.assertEqual(len(run0["results"]), 3)
        for res in run0["results"]:
            self.assertIn("locations", res)
            self.assertEqual(
                res["locations"][0]["physicalLocation"]["artifactLocation"]["uriBaseId"],
                "%SRCROOT%",
            )
            self.assertIn("partialFingerprints", res)
            self.assertIn("proofgate/pg33/v1", res["partialFingerprints"])

        sarif_k3 = se.export_sarif(findings_strict, kural3_zero_chr36=True)
        raw_k3 = json.dumps(sarif_k3, sort_keys=True)
        self.assertEqual(raw_k3.count(chr(36)), 0)
        self.assertNotIn("sarif_schema_uri", sarif_k3)
        self.assertNotIn(chr(36) + "schema", sarif_k3)
        self.assertEqual(sarif_k3.get("version"), "2.1.0")

    def test_epistemic_invariant_enforced_fail_closed(self) -> None:
        bad_receipt = {
            "status": "NO_COUNTEREXAMPLE",
            "claim_id": "forged_qed",
            "qed_accept_allowed": True,
        }
        with self.assertRaises(ValueError):
            se.findings_from_precheck_receipts([bad_receipt])

        bad_status = {
            "status": "PROVED_QED",
            "claim_id": "invalid_status",
            "qed_accept_allowed": False,
        }
        with self.assertRaises(ValueError):
            se.findings_from_precheck_receipts([bad_status])


if __name__ == "__main__":
    unittest.main(verbosity=2)
