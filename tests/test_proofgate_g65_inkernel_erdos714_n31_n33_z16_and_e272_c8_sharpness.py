# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate G6.5 — Erdos #714 n = 30..33 In-Kernel, Asymmetric 2-Block Z_16,
OEIS-Absent E_{2block}(1..17), and Erdos #272 H4 Case III c = 8 Exact 32,880 Sharpness.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Zero literal dollar signs (chr(36) == 0).
"""

from __future__ import annotations

from pathlib import Path
import unittest

from tools.proofgate_g65_inkernel_erdos714_n31_n33_z16_and_e272_c8_sharpness import (
    E2BLOCK_M1_TO_17_EXPECTED,
    G30_DEG10_COSET_APEX_MASKS,
    exact_g30_apex_spectrum,
    exact_kst_degree_triple_upper_bound,
    proofgate_g65_inkernel_gate_bps,
    run_proofgate_g65_inkernel_audit,
    verify_2block_zm_sequence_m1_to_17,
    verify_erdos272_c8_disjointness_and_sharpness,
    verify_erdos714_n30_to_33_and_z16_family,
)


class TestProofGateG65InKernelErdos714AndE272C8(unittest.TestCase):
    def test_01_pure_ast_zero_globals(self) -> None:
        self.assertEqual(proofgate_g65_inkernel_gate_bps.__code__.co_names, ())

    def test_02_erdos714_n30_to_33_tower_and_z16_asymmetric_biregular(self) -> None:
        res = verify_erdos714_n30_to_33_and_z16_family()
        self.assertTrue(res["g30"]["is_k33_free"])
        self.assertEqual(res["g30"]["edges"], 165)
        self.assertEqual((res["g30"]["min_deg"], res["g30"]["max_deg"]), (10, 12))

        self.assertTrue(res["g31"]["is_k33_free"])
        self.assertEqual(res["g31"]["edges"], 175)
        self.assertGreaterEqual(res["g31"]["edges"], 172)

        self.assertTrue(res["g32"]["is_k33_free"])
        self.assertEqual(res["g32"]["edges"], 185)
        self.assertGreaterEqual(res["g32"]["edges"], 184)

        self.assertTrue(res["g33"]["is_k33_free"])
        self.assertEqual(res["g33"]["edges"], 195)

        asym = res["z16_asym_10x12"]
        self.assertTrue(asym["is_k33_free"])
        self.assertEqual(asym["edges"], 176)
        self.assertEqual(asym["degrees"][:16], [10] * 16)
        self.assertEqual(asym["degrees"][16:], [12] * 16)

        sym = res["z16_sym_11reg"]
        self.assertTrue(sym["is_k33_free"])
        self.assertEqual(sym["edges"], 176)
        self.assertEqual((sym["min_deg"], sym["max_deg"]), (11, 11))

    def test_03_exact_g30_1apex_and_2apex_branch_and_bound(self) -> None:
        spec = exact_g30_apex_spectrum()
        self.assertEqual(spec["base_high_overlap_pairs"], 420)
        self.assertEqual(spec["count_deg_ge_11"], 0)
        self.assertEqual(spec["count_deg_10"], 3)
        self.assertEqual(spec["count_deg_9"], 35)
        self.assertEqual(spec["count_deg_8"], 195)
        self.assertEqual(spec["deg10_masks"], G30_DEG10_COSET_APEX_MASKS)
        self.assertEqual(spec["max_uncoupled_2apex_added"], 20)
        self.assertEqual(spec["uncoupled_20_pair_count"], 3)
        self.assertEqual(spec["max_coupled_2apex_added"], 17)

    def test_04_kst_exact_ceilings_n30_to_33(self) -> None:
        expected = {
            30: (191, 8120),
            31: (202, 8990),
            32: (212, 9920),
            33: (223, 10912),
        }
        for n_val, (ub, budget) in expected.items():
            info = exact_kst_degree_triple_upper_bound(n_val)
            self.assertEqual(info["kst_exact_ub"], ub)
            self.assertEqual(info["zarankiewicz_budget"], budget)

    def test_05_2block_zm_sequence_m1_to_17_and_dual_prefix(self) -> None:
        seq = verify_2block_zm_sequence_m1_to_17(exhaustive_up_to=6)
        self.assertEqual(seq["certified_m1_to_17"], E2BLOCK_M1_TO_17_EXPECTED)
        self.assertEqual(seq["exhaustive_prefix"], (1, 6, 12, 18, 30, 39))
        self.assertTrue(seq["prefix_matches"])

    def test_06_erdos272_c8_disjointness_and_constructive_32880_sharpness(self) -> None:
        e272 = verify_erdos272_c8_disjointness_and_sharpness()
        self.assertEqual(e272["c"], 8)
        self.assertEqual(e272["N"], 257)
        self.assertEqual(e272["z"], 129)
        self.assertEqual(e272["internal_3ap"], 0)
        self.assertEqual(e272["total_c_pairs"], 28)
        self.assertEqual(e272["far_pair_count"], 15)
        self.assertEqual(e272["near_pair_count"], 13)
        self.assertEqual(e272["far_overlap_count"], 0)
        self.assertTrue(e272["all_15_far_pairs_disjoint"])
        self.assertEqual(e272["u7_in_range_completions"], (65, 257))
        self.assertEqual(e272["total_pairs_on_N"], 32896)
        self.assertEqual(e272["min_deficit"], 16)
        self.assertEqual(e272["upper_bound_g_card"], 32880)
        self.assertEqual(e272["witness_size2_count"], 248)
        self.assertEqual(e272["witness_size3_count"], 32605)
        self.assertEqual(e272["witness_core27_count"], 27)
        self.assertEqual(e272["witness_total_distinct_sets"], 32880)
        self.assertTrue(e272["witness_is_valid_ap_family"])

    def test_07_gate_out_of_domain_fail_closed_and_supermodularity(self) -> None:
        self.assertEqual(
            proofgate_g65_inkernel_gate_bps(203, 185, 195, 176, 32880, 1), -35000
        )
        self.assertEqual(
            proofgate_g65_inkernel_gate_bps(175, 185, 195, 176, 32897, 1), -35000
        )
        self.assertEqual(
            proofgate_g65_inkernel_gate_bps(174, 185, 195, 176, 32880, 1), -29000
        )
        self.assertEqual(
            proofgate_g65_inkernel_gate_bps(175, 185, 195, 175, 32880, 1), -29000
        )
        self.assertEqual(
            proofgate_g65_inkernel_gate_bps(175, 185, 195, 176, 32879, 1), -29000
        )
        base = proofgate_g65_inkernel_gate_bps(175, 185, 195, 176, 32880, 1)
        self.assertEqual(base, 3467190)
        f10 = proofgate_g65_inkernel_gate_bps(176, 185, 195, 176, 32880, 1)
        f01 = proofgate_g65_inkernel_gate_bps(175, 186, 195, 176, 32880, 1)
        f11 = proofgate_g65_inkernel_gate_bps(176, 186, 195, 176, 32880, 1)
        self.assertEqual(f11 - f10 - f01 + base, 4)

    def test_08_full_audit_and_kural3_zero_dollar_signs(self) -> None:
        report = run_proofgate_g65_inkernel_audit()
        self.assertEqual(report["status"], "PASS")
        self.assertEqual(report["gate_bps"], 3467190)
        root = Path(__file__).resolve().parent.parent
        for rel in (
            "formal/ProofGateG65InKernelErdos714N31N33Z16AndE272C8Sharpness.lean",
            "tools/proofgate_g65_inkernel_erdos714_n31_n33_z16_and_e272_c8_sharpness.py",
            "tests/test_proofgate_g65_inkernel_erdos714_n31_n33_z16_and_e272_c8_sharpness.py",
        ):
            p = root / rel
            if p.exists():
                text = p.read_text(encoding="utf-8")
                self.assertNotIn(chr(36), text, f"KURAL-3 violation in {rel}")
                self.assertTrue(
                    text.startswith("# SPDX-License-Identifier: MIT")
                    or text.startswith("-- SPDX-License-Identifier: MIT")
                )


if __name__ == "__main__":
    unittest.main()
