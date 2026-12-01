# SPDX-License-Identifier: MIT
"""Unit & hygiene tests for proofgate.switchconn_alpess_corridor_gate (zero-dependency PR suite)."""

from __future__ import annotations

import io
import json
import pathlib
import re
import unittest
from contextlib import redirect_stdout
from decimal import Decimal

from proofgate.switchconn_alpess_corridor_gate import (
    SwitchEdge,
    SwitchGraph,
    TarifeParametreleri,
    bolunmus_sefer_arbitraj_denetle,
    build_alpess_marmara_corridor_network,
    build_k4_canonical_switchgraph,
    compute_vendi_vs2,
    enumerate_rainbow_spanning_trees,
    evaluate_corridor_failover_plan,
    export_sarif_v210_switchconn,
    graphic_rank,
    main,
    partition_rank,
    run_showcase_report,
    solve_switchconn_matroid_intersection,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestSwitchConnAlpessCorridorGate(unittest.TestCase):
    def test_k4_canonical_seven_rainbow_spanning_trees_and_strong_duality(self) -> None:
        k4 = build_k4_canonical_switchgraph()
        mi = solve_switchconn_matroid_intersection(k4)
        self.assertTrue(mi.connected)
        self.assertEqual(mi.required_edges, 3)
        self.assertEqual(mi.max_common_indep_size, 3)
        self.assertTrue(mi.strong_duality_verified)
        self.assertEqual(mi.r1_graphic_A + mi.r2_partition_E_minus_A, 3)

        trees = enumerate_rainbow_spanning_trees(k4)
        self.assertEqual(len(trees), 7)
        vs2 = compute_vendi_vs2(trees)
        self.assertAlmostEqual(round(vs2, 6), 4.009820, places=6)

    def test_k4_switch_fault_produces_matroid_rank_obstruction_certificate(self) -> None:
        k4 = build_k4_canonical_switchgraph().without_switches(("P2",))
        mi = solve_switchconn_matroid_intersection(k4)
        self.assertFalse(mi.connected)
        self.assertEqual(mi.status, "DISCONNECTED_RANK_OBSTRUCTED")
        self.assertEqual(mi.max_common_indep_size, 2)
        self.assertTrue(mi.strong_duality_verified)
        self.assertEqual(mi.r1_graphic_A + mi.r2_partition_E_minus_A, 2)

    def test_nontrivial_graphic_plus_partition_mixed_cut_obstruction(self) -> None:
        g = SwitchGraph(
            vertices=("A", "B", "C", "D", "E"),
            edges=(
                SwitchEdge("e0", "A", "B", "P0", Decimal("20.00")),
                SwitchEdge("e1", "B", "C", "P1", Decimal("20.00")),
                SwitchEdge("e2", "C", "A", "P2", Decimal("20.00")),
                SwitchEdge("e3", "A", "B", "P2", Decimal("25.00")),
                SwitchEdge("e4", "C", "D", "P3", Decimal("30.00")),
                SwitchEdge("e5", "D", "E", "P3", Decimal("30.00")),
            ),
        )
        self.assertEqual(graphic_rank(g.vertices, g.edges), 4)
        self.assertEqual(partition_rank(g.edges), 4)
        mi = solve_switchconn_matroid_intersection(g)
        self.assertFalse(mi.connected)
        self.assertEqual(mi.max_common_indep_size, 3)
        self.assertTrue(mi.strong_duality_verified)
        self.assertEqual(mi.r1_graphic_A + mi.r2_partition_E_minus_A, 3)
        self.assertGreater(mi.r1_graphic_A, 0)
        self.assertGreater(mi.r2_partition_E_minus_A, 0)

    def test_alpess_marmara_baseline_exact_parity(self) -> None:
        net = build_alpess_marmara_corridor_network()
        res = evaluate_corridor_failover_plan(net, portfolio_size=8)
        self.assertTrue(res["matroid_intersection"]["connected"])
        self.assertTrue(res["matroid_intersection"]["strong_duality_verified"])
        self.assertEqual(res["rainbow_spanning_tree_count"], 48)
        self.assertAlmostEqual(res["vendi_vs2_score"], 5.407602, places=6)
        best = res["best_backup_tree"]
        self.assertIsNotNone(best)
        self.assertEqual(best["currency"], "USD")
        self.assertEqual(best["total_distance_km"], "626.50")
        self.assertEqual(best["total_cost_usd"], "644.98")
        self.assertEqual(best["total_prevented_cliff_usd"], "180.00")

    def test_alpess_marmara_dual_edge_failover_and_50_25_pg17_parity(self) -> None:
        net = build_alpess_marmara_corridor_network()
        fault = evaluate_corridor_failover_plan(
            net, failed_edge_ids=("C-GEB-DIL", "C-ESK-ANK"), portfolio_size=8
        )
        self.assertTrue(fault["matroid_intersection"]["connected"])
        self.assertEqual(fault["rainbow_spanning_tree_count"], 16)
        self.assertAlmostEqual(fault["vendi_vs2_score"], 3.935616, places=6)
        best = fault["best_backup_tree"]
        self.assertEqual(best["total_distance_km"], "772.25")
        self.assertEqual(best["total_cost_usd"], "761.52")
        legs_by_id = {leg["edge_id"]: leg for leg in best["legs"]}
        self.assertEqual(legs_by_id["C-GEB-IZM"]["leg_total_usd"], "42.76")

    def test_alpess_marmara_switch_outage_obstruction_and_sarif_v210(self) -> None:
        net = build_alpess_marmara_corridor_network()
        outage = evaluate_corridor_failover_plan(net, failed_switch_ids=("SW5_ANKARA_TRUNK",))
        self.assertFalse(outage["matroid_intersection"]["connected"])
        self.assertEqual(outage["matroid_intersection"]["max_common_indep_size"], 4)
        self.assertTrue(outage["matroid_intersection"]["strong_duality_verified"])
        self.assertIsNone(outage["best_backup_tree"])

        sarif = export_sarif_v210_switchconn(outage)
        self.assertEqual(sarif["version"], "2.1.0")
        rule_ids = [r["ruleId"] for r in sarif["runs"][0]["results"]]
        self.assertIn("SWC001_RANK_OBSTRUCTION", rule_ids)
        self.assertIn("SWC002_SPLIT_LEG_ARBITRAGE_GAP", rule_ids)
        self.assertEqual(sarif["runs"][0]["properties"]["receipt_sha256"], outage["seal_sha256"])

    def test_split_leg_arbitrage_remediation_b_ge_r_times_d(self) -> None:
        default_arb = bolunmus_sefer_arbitraj_denetle(TarifeParametreleri())
        self.assertFalse(default_arb.bolunmus_sefer_guvenli)
        self.assertEqual(default_arb.arbitraj_acigi_usd, Decimal("10.00"))
        safe_arb = bolunmus_sefer_arbitraj_denetle(TarifeParametreleri(taban_fiyat_usd=Decimal("60.00")))
        self.assertTrue(safe_arb.bolunmus_sefer_guvenli)
        self.assertEqual(safe_arb.arbitraj_acigi_usd, Decimal("0.00"))

    def test_cli_json_and_sarif_modes(self) -> None:
        buf_json = io.StringIO()
        with redirect_stdout(buf_json):
            rc = main(["--mode", "marmara", "--failed-edges", "C-GEB-DIL,C-ESK-ANK", "--format", "json"])
        self.assertEqual(rc, 0)
        parsed_json = json.loads(buf_json.getvalue())
        self.assertTrue(parsed_json["matroid_intersection"]["connected"])

        buf_sarif = io.StringIO()
        with redirect_stdout(buf_sarif):
            rc2 = main(["--mode", "marmara", "--failed-switches", "SW5_ANKARA_TRUNK", "--format", "sarif"])
        self.assertEqual(rc2, 0)
        parsed_sarif = json.loads(buf_sarif.getvalue())
        self.assertEqual(parsed_sarif["version"], "2.1.0")

    def test_kural3_zero_chr36_and_lean_hygiene(self) -> None:
        report = run_showcase_report()
        self.assertNotIn(chr(36), json.dumps(report, sort_keys=True))
        for rel in (
            "proofgate/switchconn_alpess_corridor_gate.py",
            "formal/SwitchConnGateMatroidRankSoundness.lean",
            "tests/test_switchconn_alpess_corridor_gate.py",
            "docs/PR_SWITCHCONN_ALPESS_CORRIDOR_GATE.md",
        ):
            p = REPO_ROOT / rel
            self.assertEqual(p.read_bytes().count(36), 0, f"chr(36) found in {rel}")

        lean_text = (REPO_ROOT / "formal" / "SwitchConnGateMatroidRankSoundness.lean").read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_text.lower())
        self.assertIn("set_option autoImplicit false", lean_text)
        self.assertIn("set_option warningAsError true", lean_text)
        pub_theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_text)
        self.assertEqual(len(pub_theorems), 19)
        for thm in pub_theorems:
            self.assertIn(f"#print axioms {thm}", lean_text)


if __name__ == "__main__":
    unittest.main()
