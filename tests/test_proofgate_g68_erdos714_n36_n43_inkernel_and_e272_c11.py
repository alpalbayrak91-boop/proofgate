# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate G6.8 — Erdos #714 n = 34..43 In-Kernel & Erdos #272 H4 Case III c = 11.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Zero literal dollar signs (chr(36) == 0).
"""

from __future__ import annotations
from pathlib import Path
import unittest

from tools.proofgate_g68_erdos714_n36_n43_inkernel_and_e272_c11 import (
    build_2block_z21_family,
    build_coupled_multi_apex_2z17_tower_n34_to_43,
    exact_kst_degree_triple_upper_bound,
    proofgate_g68_erdos714_n40_to_43_and_e272_c11_gate_bps,
    run_proofgate_g68_audit,
    verify_erdos272_c11_far_pair_disjointness,
)


class TestProofGateG68Erdos714N36To43AndE272C11(unittest.TestCase):
    def test_01_pure_ast_zero_globals(self) -> None:
        self.assertEqual(
            proofgate_g68_erdos714_n40_to_43_and_e272_c11_gate_bps.__code__.co_names,
            (),
        )

    def test_02_coupled_multi_apex_2z17_tower_n34_to_43(self) -> None:
        tower = build_coupled_multi_apex_2z17_tower_n34_to_43()
        expected_edges = {
            34: 204,
            35: 212,
            36: 221,
            37: 231,
            38: 241,
            39: 252,
            40: 263,
            41: 274,
            42: 286,
            43: 298,
        }
        expected_kst = {
            34: 235,
            35: 246,
            36: 258,
            37: 270,
            38: 282,
            39: 295,
            40: 307,
            41: 320,
            42: 333,
            43: 346,
        }
        for n, exp_e in expected_edges.items():
            self.assertTrue(tower[n]["is_k33_free"], f"n={n} must be K3,3-free")
            self.assertEqual(tower[n]["k33_count"], 0)
            self.assertEqual(tower[n]["edges"], exp_e)
            self.assertEqual(tower[n]["kst_exact_ub"], expected_kst[n])
        # Verify +34 edge gain over 12-regular 2-block Z_21 (252 edges) at n = 42
        self.assertEqual(tower[42]["edges"] - 252, 34)

    def test_03_2block_z21_family(self) -> None:
        z21 = build_2block_z21_family()
        for key in ("z21_4_4_8", "z21_6_6_6"):
            self.assertTrue(z21[key]["is_k33_free"])
            self.assertEqual(z21[key]["edges"], 252)
            self.assertEqual(z21[key]["min_deg"], 12)
            self.assertEqual(z21[key]["max_deg"], 12)

    def test_04_kst_degree_triple_bounds_n40_to_43(self) -> None:
        expected = {
            40: (307, 19760),
            41: (320, 21320),
            42: (333, 22960),
            43: (346, 24682),
        }
        for n, (ub, budget) in expected.items():
            res = exact_kst_degree_triple_upper_bound(n)
            self.assertEqual(res["kst_exact_ub"], ub)
            self.assertEqual(res["zarankiewicz_budget"], budget)

    def test_05_erdos272_c11_far_pair_disjointness_and_2098139_bound(self) -> None:
        res = verify_erdos272_c11_far_pair_disjointness()
        self.assertEqual(res["c"], 11)
        self.assertEqual(res["N"], 2049)
        self.assertEqual(res["z"], 1025)
        self.assertEqual(res["total_c_pairs"], 55)
        self.assertEqual(res["far_pair_count"], 36)
        self.assertEqual(res["near_pair_count"], 19)
        self.assertEqual(res["overlap_count"], 0)
        self.assertTrue(res["all_36_far_pairs_disjoint"])
        self.assertEqual(res["total_pairs_on_N"], 2098176)
        self.assertEqual(res["min_deficit"], 37)
        self.assertEqual(res["max_g_card"], 2098139)

    def test_06_gate_out_of_domain_and_fail_closed(self) -> None:
        self.assertEqual(
            proofgate_g68_erdos714_n40_to_43_and_e272_c11_gate_bps(
                308, 274, 286, 298, 2098139, 1
            ),
            -35000,
        )
        self.assertEqual(
            proofgate_g68_erdos714_n40_to_43_and_e272_c11_gate_bps(
                263, 274, 286, 298, 2098177, 1
            ),
            -35000,
        )
        self.assertEqual(
            proofgate_g68_erdos714_n40_to_43_and_e272_c11_gate_bps(
                262, 274, 286, 298, 2098139, 1
            ),
            -29000,
        )
        self.assertEqual(
            proofgate_g68_erdos714_n40_to_43_and_e272_c11_gate_bps(
                263, 274, 286, 298, 2098138, 1
            ),
            -29000,
        )

    def test_07_gate_canonical_and_supermodularity(self) -> None:
        base = proofgate_g68_erdos714_n40_to_43_and_e272_c11_gate_bps(
            263, 274, 286, 298, 2098139, 1
        )
        self.assertEqual(base, 2343420)
        f10 = proofgate_g68_erdos714_n40_to_43_and_e272_c11_gate_bps(
            264, 274, 286, 298, 2098139, 1
        )
        f01 = proofgate_g68_erdos714_n40_to_43_and_e272_c11_gate_bps(
            263, 274, 286, 299, 2098139, 1
        )
        f11 = proofgate_g68_erdos714_n40_to_43_and_e272_c11_gate_bps(
            264, 274, 286, 299, 2098139, 1
        )
        self.assertEqual(f11 - f10 - f01 + base, 4)

    def test_08_full_audit_and_kural3_zero_dollar_signs(self) -> None:
        report = run_proofgate_g68_audit()
        self.assertEqual(report["status"], "PASS")
        self.assertEqual(report["gate_bps"], 2343420)
        root = Path(__file__).resolve().parent.parent
        for rel in (
            "formal/ProofGateG68Erdos714N36To43InKernelAndE272C11Soundness.lean",
            "tools/proofgate_g68_erdos714_n36_n43_inkernel_and_e272_c11.py",
            "tests/test_proofgate_g68_erdos714_n36_n43_inkernel_and_e272_c11.py",
        ):
            p = root / rel
            if p.exists():
                text = p.read_text(encoding="utf-8")
                self.assertNotIn(chr(36), text, f"KURAL-3 violation in {rel}")


if __name__ == "__main__":
    unittest.main()
