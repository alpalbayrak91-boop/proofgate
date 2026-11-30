"""Tests for ProofGate v2.1 Unified Action, INV-10 transitive axiom gate, SARIF 2.1.0, SLSA/Merkle, and deterministic packaging."""
from __future__ import annotations

import hashlib
import json
import pathlib
import unittest

from proofgate.inv10_transitive_axiom_gate import (
    audit_lean_inv10_source,
    audit_transitive_axiom_graph,
    run_inv10_self_test,
)
from proofgate.muhur_rfc6962 import MerkleTree, canonical_json_bytes
from proofgate.sarif_export import export_sarif, findings_from_gate_result
from proofgate.slsa_provenance import (
    build_in_toto_slsa_statement,
    dsse_sign_hmac_sha256,
    verify_slsa_provenance,
)
from scripts.build_action_dist import build_deterministic_zip_bytes

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


class TestProofGateV21ActionAndInv10(unittest.TestCase):
    def test_inv10_clean_transitive_dag_accepts(self) -> None:
        res = audit_transitive_axiom_graph(
            dep_graph={"main": ["h1"], "h1": ["h2"], "h2": []},
            direct_axioms={"main": ["propext"], "h1": ["Quot.sound"], "h2": ["Classical.choice"]},
            roots=["main"],
        )
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertTrue(res.standard_axioms_only)
        self.assertEqual(res.transitive_nonstandard_axioms, [])
        self.assertEqual(len(res.merkle_root), 64)
        self.assertEqual(len(res.receipt_sha256), 64)

    def test_inv10_hidden_transitive_sorry_rejects(self) -> None:
        res = audit_transitive_axiom_graph(
            dep_graph={"main": ["mid"], "mid": ["leaf"], "leaf": []},
            direct_axioms={"main": ["propext"], "mid": [], "leaf": ["sorryAx"]},
            roots=["main"],
        )
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(res.primary_code, "REJECT_INV10_TRANSITIVE_AXIOM")
        self.assertIn("sorryAx", res.transitive_nonstandard_axioms)

    def test_inv10_lean_formal_file_passes_static_gate(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateInv10TransitiveAxiomV21Soundness.lean"
        src = lean_path.read_text(encoding="utf-8")
        res = audit_lean_inv10_source(src, target=str(lean_path.name))
        self.assertEqual(res.verdict, "ACCEPT", msg=str(res.violations))
        self.assertGreaterEqual(res.theorem_count, 10)
        self.assertEqual(res.theorem_count, res.print_axioms_count)

    def test_inv10_self_test_and_sarif_export(self) -> None:
        st = run_inv10_self_test()
        self.assertEqual(st["verdict"], "ACCEPT")
        findings = findings_from_gate_result(
            {"verdict": "REJECT", "violations": ["REJECT_INV10_TRANSITIVE_AXIOM"]},
            artifact_uri="formal/Sample.lean",
        )
        sarif = export_sarif(findings, kural3_zero_chr36=True)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertNotIn(chr(36), json.dumps(sarif))

    def test_slsa_and_merkle_v21_roundtrip(self) -> None:
        tree = MerkleTree([b"proofgate-v2.1.0-leaf-1", b"proofgate-v2.1.0-leaf-2"])
        stmt = build_in_toto_slsa_statement(
            subjects=[{"name": "dist/proofgate-v2.1.0-action.zip", "digest": {"sha256": tree.root_hex}}],
            external_parameters={"merkle_root": tree.root_hex, "version": "2.1.0"},
        )
        key = b"proofgate-v21-test-hmac-key"
        env = dsse_sign_hmac_sha256(canonical_json_bytes(stmt), key=key)
        ver = verify_slsa_provenance(env, key=key)
        self.assertEqual(ver.verdict, "ACCEPT")

    def test_action_yml_alignment_and_zero_chr36(self) -> None:
        action_txt = (REPO_ROOT / "action.yml").read_text(encoding="utf-8")
        self.assertNotIn(chr(36), action_txt)
        self.assertEqual(action_txt.count("check-pg34-ci-v2"), 1)
        self.assertIn("check-inv10", action_txt)
        self.assertIn("merkle-root", action_txt)
        self.assertIn("slsa-attest", action_txt)
        self.assertIn("fresh:", action_txt)
        self.assertIn("D1..D16", action_txt)
        self.assertIn("outputs:", action_txt)

    def test_workflow_and_checklist_exist_and_zero_chr36(self) -> None:
        wf = REPO_ROOT / ".github" / "workflows" / "proofgate-ci.yml"
        cl = REPO_ROOT / "docs" / "MARKETPLACE_RELEASE_CHECKLIST.md"
        self.assertTrue(wf.is_file())
        self.assertTrue(cl.is_file())
        self.assertNotIn(chr(36), wf.read_text(encoding="utf-8"))
        self.assertNotIn(chr(36), cl.read_text(encoding="utf-8"))

    def test_deterministic_action_zip_bit_identical(self) -> None:
        b1, m1 = build_deterministic_zip_bytes(REPO_ROOT)
        b2, m2 = build_deterministic_zip_bytes(REPO_ROOT)
        self.assertEqual(b1, b2)
        self.assertEqual(m1, m2)
        self.assertEqual(hashlib.sha256(b1).hexdigest(), hashlib.sha256(b2).hexdigest())
        self.assertIn("action.yml", m1)
        self.assertIn(".github/workflows/proofgate-ci.yml", m1)
        self.assertIn("proofgate/inv10_transitive_axiom_gate.py", m1)
        self.assertIn("formal/ProofGateInv10TransitiveAxiomV21Soundness.lean", m1)
        self.assertIn("docs/MARKETPLACE_RELEASE_CHECKLIST.md", m1)


if __name__ == "__main__":
    unittest.main()
