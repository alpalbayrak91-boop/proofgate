# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate Cellular Sheaf H^1 Spec-Drift DAG Gate & Lean 4.36.0 Bridge."""
from __future__ import annotations

import json
import math
from pathlib import Path
import unittest

from proofgate.lean_deadend_scanner import scan_lean_text
from proofgate.sheaf_spec_drift_dag_gate import (
    ProofGateSheafEdge,
    ProofGateSheafNode,
    audit_lean_inv10_source,
    audit_sheaf_spec_drift_dag,
    export_sheaf_dag_sarif_v210,
    main,
    run_sheaf_dag_selftest,
    sanitize_sheaf_sarif_uri,
    sheaf_dag_gate_score_bps,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


class TestSheafSpecDriftDagGate(unittest.TestCase):
    def test_01_selftest_and_cli_exit_zero(self) -> None:
        res = run_sheaf_dag_selftest()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(main(["--self-test"]), 0)

    def test_02_minimal_n3_m3_transitive_dag_paradox(self) -> None:
        nodes = [ProofGateSheafNode(f"a{i}", i, 1, ("propext",)) for i in range(3)]
        edges = [
            ProofGateSheafEdge.shift_1d("e01", "a0", "a1", 1.0),
            ProofGateSheafEdge.shift_1d("e12", "a1", "a2", 1.0),
            ProofGateSheafEdge.shift_1d("e02", "a0", "a2", 1.0),
        ]
        rep = audit_sheaf_spec_drift_dag(nodes, edges)
        self.assertEqual(rep["inv10_verdict"], "ACCEPT")
        self.assertTrue(rep["all_edges_pairwise_consistent"])
        self.assertTrue(rep["has_local_to_global_paradox"])
        self.assertEqual(rep["verdict"], "REJECT")
        self.assertEqual(rep["primary_code"], "PG-SHEAF-004")
        self.assertEqual(rep["gate_score_bps"], -22000)
        self.assertAlmostEqual(rep["global_h1_obstruction_energy"], 1.0 / 3.0, places=8)
        self.assertTrue(rep["cut_restores_global_consistency"])

    def test_03_pure_d4_holonomy_vs_mixed_h1_on_triangle_free_diamond(self) -> None:
        sigma = ((0.0, 1.0), (1.0, 0.0))
        tau = ((1.0, 0.0), (0.0, -1.0))
        eye2 = ((1.0, 0.0), (0.0, 1.0))
        nodes = [ProofGateSheafNode(f"d{i}", i, 2, ("propext",)) for i in range(4)]

        pure_edges = [
            ProofGateSheafEdge.transport_2d("e01", "d0", "d1", sigma),
            ProofGateSheafEdge.transport_2d("e13", "d1", "d3", tau),
            ProofGateSheafEdge.transport_2d("e02", "d0", "d2", tau),
            ProofGateSheafEdge.transport_2d("e23", "d2", "d3", sigma),
        ]
        rep_pure = audit_sheaf_spec_drift_dag(nodes, pure_edges)
        self.assertTrue(rep_pure["all_3node_subgraphs_consistent"])
        self.assertEqual(rep_pure["dim_h0"], 0)
        self.assertEqual(rep_pure["dim_h1"], 0)
        self.assertAlmostEqual(rep_pure["max_holonomy_defect"], math.sqrt(8.0), places=8)
        self.assertEqual(rep_pure["primary_code"], "PG-SHEAF-005")
        self.assertEqual(rep_pure["gate_score_bps"], -21000)

        mixed_edges = [
            ProofGateSheafEdge.transport_2d("e01", "d0", "d1", sigma),
            ProofGateSheafEdge.transport_2d("e13", "d1", "d3", sigma),
            ProofGateSheafEdge.transport_2d("e02", "d0", "d2", tau, offset=(1.0, 0.0)),
            ProofGateSheafEdge.transport_2d("e23", "d2", "d3", eye2),
        ]
        rep_mix = audit_sheaf_spec_drift_dag(nodes, mixed_edges)
        self.assertTrue(rep_mix["all_3node_subgraphs_consistent"])
        self.assertEqual(rep_mix["dim_h0"], 1)
        self.assertEqual(rep_mix["dim_h1"], 1)
        self.assertEqual(rep_mix["violations"], ["PG-SHEAF-004", "PG-SHEAF-005"])

    def test_04_n5_shared_bridge_localization_and_single_cut(self) -> None:
        nodes = [ProofGateSheafNode(f"p{i}", i, 1, ("propext",)) for i in range(5)]
        edges = [
            ProofGateSheafEdge.shift_1d("e01", "p0", "p1", 0.0),
            ProofGateSheafEdge.shift_1d("e02", "p0", "p2", 0.0),
            ProofGateSheafEdge.shift_1d("e13", "p1", "p3", 1.0),
            ProofGateSheafEdge.shift_1d("e23", "p2", "p3", 0.0),
            ProofGateSheafEdge.shift_1d("e14", "p1", "p4", 0.0),
            ProofGateSheafEdge.shift_1d("e34", "p3", "p4", 0.0),
        ]
        rep = audit_sheaf_spec_drift_dag(nodes, edges)
        self.assertEqual(rep["recommended_cut_edges"], ["e13"])
        self.assertTrue(rep["cut_restores_global_consistency"])
        self.assertAlmostEqual(rep["edge_harmonic_stress"]["e13"], 5.0 / 11.0, places=8)

    def test_05_inv10_and_spec_diff_and_type_guards(self) -> None:
        self.assertEqual(sheaf_dag_gate_score_bps(True, True, False, False, 3), -29000)
        nodes = [
            ProofGateSheafNode(
                "n0",
                0,
                1,
                ("propext",),
                lean_baseline_spec="theorem target_thm (n : Nat) : n = n := rfl",
                lean_candidate_submission="theorem target_thm (n : Nat) : True := trivial",
            ),
            ProofGateSheafNode("n1", 1, 1, ("sorryAx",)),
        ]
        edges = [ProofGateSheafEdge.shift_1d("e01", "n0", "n1", 0.0)]
        rep = audit_sheaf_spec_drift_dag(nodes, edges)
        self.assertEqual(rep["verdict"], "REJECT")
        self.assertIn("PG-SHEAF-002", rep["violations"])
        self.assertIn("PG-SHEAF-003", rep["violations"])

        sarif = export_sheaf_dag_sarif_v210(rep)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertGreaterEqual(len(sarif["runs"][0]["results"]), 2)
        self.assertEqual(json.dumps(sarif).count(chr(36)), 0)
        self.assertEqual(sanitize_sheaf_sarif_uri("javascript:alert(1)"), "formal/ProofGateSheafSpecDriftDagSoundness.lean")

    def test_06_formal_lean_static_and_zero_chr36_hygiene(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateSheafSpecDriftDagSoundness.lean"
        src = lean_path.read_text(encoding="utf-8")
        self.assertEqual(scan_lean_text(src, "formal/ProofGateSheafSpecDriftDagSoundness.lean"), [])
        inv10 = audit_lean_inv10_source(src, "formal/ProofGateSheafSpecDriftDagSoundness.lean")
        self.assertEqual(inv10.verdict, "ACCEPT")
        self.assertEqual(inv10.theorem_count, 20)
        self.assertEqual(inv10.print_axioms_count, 20)
        self.assertNotIn("decide", src)

        for rel in (
            "proofgate/sheaf_spec_drift_dag_gate.py",
            "tests/test_sheaf_spec_drift_dag_gate.py",
            "formal/ProofGateSheafSpecDriftDagSoundness.lean",
        ):
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, msg=f"Forbidden chr(36) in {rel}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
