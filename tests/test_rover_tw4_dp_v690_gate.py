# SPDX-License-Identifier: MIT
"""Unittest suite for ProofGate Extraction-Gym ROVER TW4 DP v6.9.0 Gate & CLI."""
from __future__ import annotations

import contextlib
import io
import itertools
import json
import pathlib
import random
from typing import Any, Dict, List
import unittest

from proofgate.cli import main as cli_main
from proofgate.rover_tw4_dp_v690_gate import (
    EGraph,
    MICRO_SCALE,
    _try_exact_coupled_hub_cover_bnb_py,
    certify_cone_split_global_lb,
    compute_v690_8op_vendi_portfolio,
    evaluate_dag_iterative,
    exgym_rover_tw4_v690_gate_bps,
    export_rover_tw4_sarif_v210,
    extract_faster_greedy_dag,
    extract_tw4_dp_coupled_dag,
    reachable_cone_from_roots,
    run_rover_tw4_self_test,
    run_v690_honest_benchmark_summary,
    sun_zhang_circuit_simplify,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestExtractionGymRoverTw4DpV690(unittest.TestCase):
    """Comprehensive unittest.TestCase verification suite for Kol-3 v6.9.0."""

    def test_01_zero_chr36_and_pure_ast_gate(self) -> None:
        self_bytes = pathlib.Path(__file__).read_bytes()
        self.assertEqual(self_bytes.count(36), 0)
        self.assertEqual(exgym_rover_tw4_v690_gate_bps.__code__.co_names, ())
        self.assertEqual(exgym_rover_tw4_v690_gate_bps(True, 90, 90, 90, 90, 90), -34400)
        self.assertEqual(exgym_rover_tw4_v690_gate_bps(-1, 90, 90, 90, 90, 90), -32400)
        self.assertEqual(exgym_rover_tw4_v690_gate_bps(59, 100, 100, 100, 100, 100), -28400)
        self.assertEqual(exgym_rover_tw4_v690_gate_bps(80, 80, 80, 80, 80, 80), 34800)
        self.assertEqual(exgym_rover_tw4_v690_gate_bps(100, 100, 100, 100, 100, 100), 73200)

    def test_02_k4_coupled_diamond_beats_greedy_and_1_2_3_opt(self) -> None:
        raw = json.dumps(
            {
                "nodes": {
                    "H.0": {"op": "hub4", "children": [], "eclass": "H", "cost": 33.0},
                    "C1.0": {"op": "c1_solo", "children": [], "eclass": "C1", "cost": 10.0},
                    "C1.1": {"op": "c1_sh", "children": ["H.0"], "eclass": "C1", "cost": 1.0},
                    "C2.0": {"op": "c2_solo", "children": [], "eclass": "C2", "cost": 10.0},
                    "C2.1": {"op": "c2_sh", "children": ["H.0"], "eclass": "C2", "cost": 1.0},
                    "C3.0": {"op": "c3_solo", "children": [], "eclass": "C3", "cost": 10.0},
                    "C3.1": {"op": "c3_sh", "children": ["H.0"], "eclass": "C3", "cost": 1.0},
                    "C4.0": {"op": "c4_solo", "children": [], "eclass": "C4", "cost": 10.0},
                    "C4.1": {"op": "c4_sh", "children": ["H.0"], "eclass": "C4", "cost": 1.0},
                    "C5.0": {"op": "c5_solo", "children": [], "eclass": "C5", "cost": 5.0},
                    "C5.1": {"op": "c5_cyc", "children": ["H.0", "R.0"], "eclass": "C5", "cost": 0.0},
                    "R.0": {
                        "op": "root",
                        "children": ["C1.0", "C2.0", "C3.0", "C4.0", "C5.0"],
                        "eclass": "R",
                        "cost": 1.0,
                    },
                },
                "root_eclasses": ["R"],
            }
        )
        eg = EGraph.from_json_str(raw, "k4_diamond")
        _, fg_d, _, _ = evaluate_dag_iterative(eg, extract_faster_greedy_dag(eg))
        sel, diag = extract_tw4_dp_coupled_dag(eg, compute_simp_tw=True)
        ok, tw4_d, _, _ = evaluate_dag_iterative(eg, sel)
        self.assertTrue(ok)
        self.assertEqual(fg_d, 46 * MICRO_SCALE)
        self.assertEqual(tw4_d, 43 * MICRO_SCALE)
        self.assertTrue(diag["exact_bag_dp_used"])

    def test_03_tw4_k5_clique_separator_nice_bag_dp_exact_acyclic(self) -> None:
        raw = json.dumps(
            {
                "nodes": {
                    "H1.0": {"op": "h1_leaf", "children": [], "eclass": "H1", "cost": 6.0},
                    "H1.1": {"op": "h1_cyc", "children": ["H2.0", "H3.0", "H4.0", "R.0"], "eclass": "H1", "cost": 0.0},
                    "H2.0": {"op": "h2_dep", "children": ["H1.0"], "eclass": "H2", "cost": 5.0},
                    "H2.1": {"op": "h2_cyc", "children": ["H3.0", "H4.0", "R.0"], "eclass": "H2", "cost": 0.0},
                    "H3.0": {"op": "h3_dep", "children": ["H1.0", "H2.0"], "eclass": "H3", "cost": 4.0},
                    "H3.1": {"op": "h3_cyc", "children": ["H4.0", "R.0"], "eclass": "H3", "cost": 0.0},
                    "H4.0": {"op": "h4_dep", "children": ["H1.0", "H2.0", "H3.0"], "eclass": "H4", "cost": 3.0},
                    "H4.1": {"op": "h4_cyc", "children": ["H1.0", "R.0"], "eclass": "H4", "cost": 0.0},
                    "R.0": {"op": "r_exp", "children": [], "eclass": "R", "cost": 25.0},
                    "R.1": {"op": "r_k4", "children": ["H1.0", "H2.0", "H3.0", "H4.0"], "eclass": "R", "cost": 1.0},
                },
                "root_eclasses": ["R"],
            }
        )
        eg = EGraph.from_json_str(raw, "tw4_k5")
        sel, diag = extract_tw4_dp_coupled_dag(eg, compute_simp_tw=True)
        ok, dag_c, _, _ = evaluate_dag_iterative(eg, sel)
        self.assertTrue(ok)
        self.assertEqual(diag["raw_treewidth"], 4)
        self.assertEqual(diag["raw_max_bag"], 5)
        self.assertTrue(diag["exact_bag_dp_used"])
        self.assertEqual(dag_c, 19 * MICRO_SCALE)

    def test_04_stage4a_bitmask_bnb_synthetic_k4_unique_cover(self) -> None:
        nodes: Dict[str, Any] = {
            "G0.0": {"op": "g0", "children": [], "eclass": "G0", "cost": 1.0},
        }
        for i in range(4):
            nodes[f"H{i}.0"] = {"op": f"h{i}", "children": [], "eclass": f"H{i}", "cost": 1.0}
        root_chs: List[str] = []
        for p in range(35):
            nodes[f"P{p}.0"] = {"op": "pad", "children": [], "eclass": f"P{p}", "cost": 0.0}
            root_chs.append(f"P{p}.0")
        g0_cov = {0, 1, 3, 4, 6, 9}
        for e in range(12):
            ec = f"E{e}"
            owner_h = e // 3
            nodes[f"{ec}.0"] = {"op": "via_h", "children": [f"H{owner_h}.0"], "eclass": ec, "cost": 0.0}
            if e in g0_cov:
                nodes[f"{ec}.1"] = {"op": "via_g0", "children": ["G0.0"], "eclass": ec, "cost": 0.0}
            root_chs.append(f"{ec}.0")
        nodes["R.0"] = {"op": "root", "children": root_chs, "eclass": "R", "cost": 0.0}
        eg = EGraph.from_json_str(json.dumps({"nodes": nodes, "root_eclasses": ["R"]}), "bnb_k4")
        inc = {f"P{p}": f"P{p}.0" for p in range(35)}
        inc["G0"] = "G0.0"
        for i in range(4):
            inc[f"H{i}"] = f"H{i}.0"
        for e in range(12):
            inc[f"E{e}"] = f"E{e}.1" if e in g0_cov else f"E{e}.0"
        inc["R"] = "R.0"
        ok_inc, c_inc, _, _ = evaluate_dag_iterative(eg, inc)
        self.assertTrue(ok_inc)
        self.assertEqual(c_inc, 5 * MICRO_SCALE)
        cone = sorted(reachable_cone_from_roots(eg))
        cands = {c: list(eg.eclasses[c]) for c in cone}
        bnb_out = _try_exact_coupled_hub_cover_bnb_py(eg, cone, cands, inc, c_inc)
        self.assertIsNotNone(bnb_out)
        ok_opt, c_opt, _, _ = evaluate_dag_iterative(eg, bnb_out)
        self.assertTrue(ok_opt)
        self.assertEqual(c_opt, 4 * MICRO_SCALE)

    def test_05_stage4c_high_tw_k4_window_tuple_dp(self) -> None:
        nodes: Dict[str, Any] = {
            "H.0": {"op": "hub4", "children": [], "eclass": "H", "cost": 33.0},
            "C5.0": {"op": "c5_solo", "children": [], "eclass": "C5", "cost": 5.0},
            "C5.1": {"op": "c5_cyc", "children": ["H.0", "R.0"], "eclass": "C5", "cost": 0.0},
        }
        r_chs = ["C1.0", "C2.0", "C3.0", "C4.0", "C5.0"]
        for i in range(1, 5):
            nodes[f"C{i}.0"] = {"op": "solo", "children": [], "eclass": f"C{i}", "cost": 10.0}
            nodes[f"C{i}.1"] = {"op": "sh", "children": ["H.0"], "eclass": f"C{i}", "cost": 1.0}
        for d in range(42):
            nodes[f"D{d}.0"] = {"op": "pad", "children": [], "eclass": f"D{d}", "cost": 0.0}
            r_chs.append(f"D{d}.0")
        nodes["R.0"] = {"op": "root", "children": r_chs, "eclass": "R", "cost": 1.0}
        eg = EGraph.from_json_str(json.dumps({"nodes": nodes, "root_eclasses": ["R"]}), "win_k4")
        sel, diag = extract_tw4_dp_coupled_dag(eg)
        ok, dag_c, _, _ = evaluate_dag_iterative(eg, sel)
        self.assertTrue(ok)
        self.assertFalse(diag["exact_bag_dp_used"])
        self.assertGreaterEqual(diag["k_tuple_improvements"], 1)
        self.assertEqual(dag_c, 43 * MICRO_SCALE)

    def test_06_random_cyclic_bounded_tw_exact_parity_vs_bruteforce(self) -> None:
        rng = random.Random(20261130)
        for trial in range(60):
            n_cls = rng.randint(4, 6)
            nodes: Dict[str, Any] = {}
            for c in range(n_cls):
                ec = f"C{c}"
                if c == 0:
                    nodes[f"{ec}.0"] = {
                        "op": "leaf",
                        "children": [],
                        "eclass": ec,
                        "cost": float(rng.randint(1, 15)),
                    }
                else:
                    prev = f"C{rng.randint(0, c - 1)}.0"
                    nodes[f"{ec}.0"] = {
                        "op": "acyc",
                        "children": [prev],
                        "eclass": ec,
                        "cost": float(rng.randint(1, 15)),
                    }
                for j in range(1, rng.randint(2, 3)):
                    chs = [
                        f"C{rng.randint(0, n_cls - 1)}.0"
                        for _ in range(rng.randint(0, 2))
                    ]
                    nodes[f"{ec}.{j}"] = {
                        "op": f"alt{j}",
                        "children": chs,
                        "eclass": ec,
                        "cost": float(rng.randint(0, 12)),
                    }
            root_ec = f"C{n_cls - 1}"
            eg = EGraph.from_json_str(
                json.dumps({"nodes": nodes, "root_eclasses": [root_ec]}),
                f"rand_{trial}",
            )
            sel, diag = extract_tw4_dp_coupled_dag(eg)
            ok_dp, dp_cost, _, _ = evaluate_dag_iterative(eg, sel)
            self.assertTrue(ok_dp)

            cls_keys = sorted(eg.eclasses.keys())
            bf_best = 10**18
            for prod in itertools.product(*(eg.eclasses[k] for k in cls_keys)):
                cand_map = {cls_keys[i]: prod[i].node_id for i in range(len(cls_keys))}
                ok_bf, c_bf, _, _ = evaluate_dag_iterative(eg, cand_map)
                if ok_bf and c_bf < bf_best:
                    bf_best = c_bf
            self.assertEqual(dp_cost, bf_best, f"Mismatch on trial {trial}: {diag}")

    def test_07_vendi_8op_diversity_meets_konu4_floor(self) -> None:
        v = compute_v690_8op_vendi_portfolio()
        self.assertTrue(v["meets_konu4_vendi_3_0"])
        self.assertGreaterEqual(v["vs1"], 3.0)
        self.assertGreaterEqual(v["vs2"], 3.0)

    def test_08_real_rover_and_chess_honest_benchmarks_when_available(self) -> None:
        summary = run_v690_honest_benchmark_summary()
        self.assertEqual(summary["kural3_chr36_bytes"], 0)
        if summary["real_dataset_count"] > 0:
            by_ds = {r["dataset"]: r for r in summary["real_datasets"]}
            self.assertEqual(by_ds["rover/box_filter_5iteration_egraph.json"]["tw4_dp_coupled_dag"], 1819)
            self.assertEqual(by_ds["rover/fir_8_tap_5iteration_egraph.json"]["tw4_dp_coupled_dag"], 5936)
            self.assertEqual(by_ds["rover/fir_8_tap_6iteration_egraph.json"]["tw4_dp_coupled_dag"], 5936)
            self.assertEqual(by_ds["set_covering/chess.json"]["tw4_dp_coupled_dag"], 6)
            self.assertTrue(by_ds["set_covering/chess.json"]["strictly_beats_bu_and_fgd"])

    def test_09_cone_split_global_lb_soundness(self) -> None:
        raw = json.dumps(
            {
                "nodes": {
                    "S.0": {"op": "shift", "children": [], "eclass": "S", "cost": 10.0},
                    "A.0": {"op": "a_solo", "children": [], "eclass": "A", "cost": 20.0},
                    "A.1": {"op": "a_sh", "children": ["S.0"], "eclass": "A", "cost": 12.0},
                    "B.0": {"op": "b_solo", "children": [], "eclass": "B", "cost": 20.0},
                    "B.1": {"op": "b_sh", "children": ["S.0"], "eclass": "B", "cost": 12.0},
                    "R.0": {"op": "sum", "children": ["A.0", "B.0"], "eclass": "R", "cost": 1.0},
                },
                "root_eclasses": ["R"],
            }
        )
        eg = EGraph.from_json_str(raw, "cone_lb")
        cert = certify_cone_split_global_lb(eg)
        self.assertTrue(cert["tractable"])
        self.assertEqual(cert["potentially_shared_pos_classes"], ["S"])
        self.assertEqual(cert["global_lb_micro"], 35 * MICRO_SCALE)

    def test_10_sun_zhang_circuit_simplification_reduces_star_tw(self) -> None:
        nodes: Dict[str, Any] = {
            "Z.0": {"op": "unsigned", "children": [], "eclass": "Z", "cost": 0.0},
            "C0.0": {"op": "leaf", "children": ["Z.0"], "eclass": "C0", "cost": 2.0},
            "C1.0": {"op": "n1a", "children": ["Z.0", "C0.0"], "eclass": "C1", "cost": 3.0},
            "C1.1": {"op": "n1b", "children": ["Z.0", "C2.0"], "eclass": "C1", "cost": 4.0},
            "C2.0": {"op": "n2a", "children": ["Z.0", "C0.0"], "eclass": "C2", "cost": 3.0},
            "C2.1": {"op": "n2b", "children": ["Z.0", "C3.0"], "eclass": "C2", "cost": 4.0},
            "C3.0": {"op": "root", "children": ["Z.0", "C1.0", "C2.0"], "eclass": "C3", "cost": 1.0},
        }
        eg = EGraph.from_json_str(json.dumps({"nodes": nodes, "root_eclasses": ["C3"]}), "star_tw")
        info = sun_zhang_circuit_simplify(eg)
        self.assertLess(info["simp_tw"], info["raw_tw"])

    def test_11_repo_artifacts_and_cli_check_rover_tw4_sarif_zero_chr36(self) -> None:
        for rel in (
            "proofgate/rover_tw4_dp_v690_gate.py",
            "formal/ExtractionGymRoverTw4DpSoundness.lean",
            "vitrin/extraction_gym_pr_kit/tw4_dp_coupled_dag.rs",
            "vitrin/extraction_gym_pr_kit/rover_tw4_dp_v690_rust_receipt.json",
        ):
            p = REPO_ROOT / rel
            self.assertTrue(p.is_file(), f"Missing ROVER TW4 artifact: {rel}")
            self.assertEqual(p.read_bytes().count(36), 0, f"Forbidden chr(36) in {rel}")

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["check-rover-tw4", "--self-test", "--format", "json"])
        self.assertEqual(rc, 0)
        rep = json.loads(buf.getvalue())
        self.assertEqual(rep["verdict"], "ACCEPT")
        sarif_doc = export_rover_tw4_sarif_v210(rep)
        self.assertTrue(set(sarif_doc.keys()).issubset({"version", "runs", "properties"}))
        self.assertEqual(json.dumps(sarif_doc).encode("utf-8").count(36), 0)


if __name__ == "__main__":
    unittest.main()
