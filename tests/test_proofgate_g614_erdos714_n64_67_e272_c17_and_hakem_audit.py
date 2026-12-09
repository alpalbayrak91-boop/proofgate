# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate G6.14: Erdos #714 n = 64..67, Erdos #272 c = 17,
and Independent Referee Audits IS-BLG-E3E3EAF2 & KOMUTAN-HAKEM-BLG-A166CA8C.
"""

from __future__ import annotations

import pathlib
import unittest

from tools.proofgate_g614_erdos714_n64_67_e272_c17_and_hakem_audit import (
    CIRCULANT_2Z32_MASK_A,
    CIRCULANT_2Z32_MASK_B,
    CIRCULANT_2Z32_MASK_C,
    CIRCULANT_2Z33_MASK_A,
    CIRCULANT_2Z33_MASK_B,
    CIRCULANT_2Z33_MASK_C,
    compute_kst_integer_ceilings_n64_to_n67,
    is_strict_alexandria_source,
    proofgate_g614_gate_bps,
    run_all_g614_verifications,
    verify_2block_circulant_k33_free,
    verify_blg_e3e3eaf2_tournament_invasion_scaling,
    verify_erdos272_h4_case3_c17,
)


class TestProofGateG614Erdos714N64To67E272C17AndHakem(unittest.TestCase):
    def test_circulant_2z32_and_2z33_k33_free(self) -> None:
        c32 = verify_2block_circulant_k33_free(32, CIRCULANT_2Z32_MASK_A, CIRCULANT_2Z32_MASK_B, CIRCULANT_2Z32_MASK_C)
        c33 = verify_2block_circulant_k33_free(33, CIRCULANT_2Z33_MASK_A, CIRCULANT_2Z33_MASK_B, CIRCULANT_2Z33_MASK_C)
        self.assertTrue(c32["valid"])
        self.assertEqual(c32["edges"], 384)
        self.assertEqual(c32["min_deg"], 12)
        self.assertEqual(c32["max_deg"], 12)
        self.assertLessEqual(c32["max_common_3"], 2)

        self.assertTrue(c33["valid"])
        self.assertEqual(c33["edges"], 396)
        self.assertEqual(c33["min_deg"], 12)
        self.assertEqual(c33["max_deg"], 12)
        self.assertLessEqual(c33["max_common_3"], 2)

    def test_kst_integer_ceilings_n64_to_n67(self) -> None:
        kst = compute_kst_integer_ceilings_n64_to_n67()
        self.assertEqual(kst[64]["lower_bound"], 570)
        self.assertEqual(kst[64]["upper_bound"], 667)
        self.assertEqual(kst[64]["window_width"], 97)
        self.assertEqual(kst[65]["lower_bound"], 583)
        self.assertEqual(kst[65]["upper_bound"], 684)
        self.assertEqual(kst[65]["window_width"], 101)
        self.assertEqual(kst[66]["lower_bound"], 596)
        self.assertEqual(kst[66]["upper_bound"], 701)
        self.assertEqual(kst[66]["window_width"], 105)
        self.assertEqual(kst[67]["lower_bound"], 609)
        self.assertEqual(kst[67]["upper_bound"], 719)
        self.assertEqual(kst[67]["window_width"], 110)

    def test_erdos272_h4_case3_c17(self) -> None:
        e272 = verify_erdos272_h4_case3_c17()
        self.assertEqual(e272["N"], 131073)
        self.assertEqual(e272["z"], 65537)
        self.assertEqual(e272["total_c_pairs"], 136)
        self.assertEqual(e272["far_pairs"], 105)
        self.assertEqual(e272["near_pairs"], 31)
        self.assertEqual(e272["choose_N_2"], 8590000128)
        self.assertEqual(e272["deficit"], 106)
        self.assertEqual(e272["upper_bound"], 8590000022)

    def test_blg_e3e3eaf2_and_blg_a166ca8c_hakem_checks(self) -> None:
        rows = verify_blg_e3e3eaf2_tournament_invasion_scaling((0, 1, 2))
        self.assertEqual(rows[0]["n_d2"], 9)
        self.assertEqual(rows[0]["d2_weight_sum"], 65)
        self.assertEqual(rows[0]["d2_invader_payoff"], 19)
        self.assertEqual(rows[0]["d2_extinct_natives"], 3)
        self.assertEqual(rows[0]["n_d3"], 5)
        self.assertEqual(rows[0]["d3_weight_sum"], 9)
        self.assertEqual(rows[0]["d3_invader_payoff"], 5)
        self.assertEqual(rows[0]["d3_extinct_natives"], 3)

        self.assertTrue(is_strict_alexandria_source("https://arxiv.org/abs/2510.19804"))
        self.assertTrue(is_strict_alexandria_source("https://www.oeis.org/A400308"))
        self.assertFalse(is_strict_alexandria_source("https://example.org/pricing?utm_source=arxiv.org"))
        self.assertFalse(is_strict_alexandria_source("https://arxiv.org.attacker.example/v1"))

    def test_pure_ast_gate_and_zero_chr36(self) -> None:
        self.assertEqual(proofgate_g614_gate_bps.__code__.co_names, ())
        self.assertEqual(proofgate_g614_gate_bps(True, True, True, True, True, True), 10000)
        self.assertEqual(proofgate_g614_gate_bps(False, True, True, True, True, True), 7900)
        self.assertEqual(proofgate_g614_gate_bps(True, True, True, True, True, False), 8000)
        self.assertEqual(proofgate_g614_gate_bps(1, True, True, True, True, True), 0)  # type: ignore[arg-type]

        res = run_all_g614_verifications()
        self.assertEqual(res["gate_score_bps"], 10000)

        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "formal/ProofGateG614Erdos714N64To67E272C17AndHakemSoundness.lean",
            "tools/proofgate_g614_erdos714_n64_67_e272_c17_and_hakem_audit.py",
            "tests/test_proofgate_g614_erdos714_n64_67_e272_c17_and_hakem_audit.py",
        ):
            p = root / rel
            if p.exists():
                self.assertNotIn(36, p.read_bytes())


if __name__ == "__main__":
    unittest.main()
