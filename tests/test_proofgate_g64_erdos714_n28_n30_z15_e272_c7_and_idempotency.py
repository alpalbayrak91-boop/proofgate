# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate G6.4: Erdos #714 n=28..30 Z_12/Z_15 witnesses,
Erdos #272 H4 Case III c=7 (N=129, z=65, |G|<=8245), and BLG-508F364B KomutIdIdempotencyKilidi.
"""

from __future__ import annotations

import pathlib
import unittest

from vitrin.proofgate_g64_erdos714_n28_n30_z15_e272_c7_and_idempotency import (
    ERDOS714_N28_E146_Z15_HEX_MASKS,
    ERDOS714_N29_E151_Z12_HEX_MASKS,
    ERDOS714_N29_E155_Z15_HEX_MASKS,
    ERDOS714_N30_E159_Z12_HEX_MASKS,
    ERDOS714_N30_E165_Z15_HEX_MASKS,
    count_n28_and_n29_z12_extension_spectra,
    proofgate_g64_erdos714_n28_n30_z15_e272_c7_gate_bps,
    run_all_verifications,
    verify_erdos272_c7_dyadic_tower_deficit,
    verify_k33_free_bitmasks,
    verify_komut_id_idempotency_state_machine,
)


class TestProofGateG64Erdos714Z15E272C7AndIdempotency(unittest.TestCase):
    def test_erdos714_n28_n29_n30_z12_and_z15_witnesses(self) -> None:
        v29_z12 = verify_k33_free_bitmasks(ERDOS714_N29_E151_Z12_HEX_MASKS)
        v30_z12 = verify_k33_free_bitmasks(ERDOS714_N30_E159_Z12_HEX_MASKS)
        v28_z15 = verify_k33_free_bitmasks(ERDOS714_N28_E146_Z15_HEX_MASKS)
        v29_z15 = verify_k33_free_bitmasks(ERDOS714_N29_E155_Z15_HEX_MASKS)
        v30_z15 = verify_k33_free_bitmasks(ERDOS714_N30_E165_Z15_HEX_MASKS)

        self.assertTrue(v29_z12["valid"])
        self.assertEqual(v29_z12["edges"], 151)
        self.assertEqual(v29_z12["triple_sum"], 4275)

        self.assertTrue(v30_z12["valid"])
        self.assertEqual(v30_z12["edges"], 159)
        self.assertEqual(v30_z12["triple_sum"], 4672)

        self.assertTrue(v28_z15["valid"])
        self.assertEqual(v28_z15["edges"], 146)
        self.assertEqual(v28_z15["triple_sum"], 4014)

        self.assertTrue(v29_z15["valid"])
        self.assertEqual(v29_z15["edges"], 155)
        self.assertEqual(v29_z15["triple_sum"], 4506)

        self.assertTrue(v30_z15["valid"])
        self.assertEqual(v30_z15["edges"], 165)
        self.assertEqual(v30_z15["triple_sum"], 5100)

    def test_n28_and_n29_z12_extension_spectra(self) -> None:
        sp = count_n28_and_n29_z12_extension_spectra()
        self.assertEqual(sp["n28_forb_triples"], 1289)
        self.assertEqual(sp["n28_valid_deg3"], 1987)
        self.assertEqual(sp["n28_valid_deg6"], 326)
        self.assertEqual(sp["n28_valid_deg7"], 17)
        self.assertEqual(sp["n28_valid_deg8"], 0)
        self.assertEqual(sp["n29_forb_triples"], 1374)
        self.assertEqual(sp["n29_valid_deg3"], 2280)
        self.assertEqual(sp["n29_valid_deg7"], 74)
        self.assertEqual(sp["n29_valid_deg8"], 2)
        self.assertEqual(sp["n29_valid_deg9"], 0)

    def test_erdos272_c7_n129_z65_deficit(self) -> None:
        e272 = verify_erdos272_c7_dyadic_tower_deficit()
        self.assertEqual(e272["N"], 129)
        self.assertEqual(e272["z"], 65)
        self.assertEqual(e272["choose_129_2"], 8256)
        self.assertEqual(e272["good_pairs_in_C"], 0)
        self.assertEqual(e272["near_bad_pairs"], 11)
        self.assertEqual(e272["far_bad_pairs"], 10)
        self.assertEqual(e272["zigzag_min_loss"], 11)
        self.assertEqual(e272["exact_max_family_size"], 8245)

    def test_komut_id_idempotency_blg508f364b(self) -> None:
        idemp = verify_komut_id_idempotency_state_machine()
        self.assertTrue(idemp["fresh_first_allowed"])
        self.assertFalse(idemp["fresh_second_allowed"])
        self.assertTrue(idemp["fresh_second_blocked"])
        self.assertTrue(idemp["fresh_second_kanit_tekrari"])
        self.assertEqual(idemp["fresh_final_icra_sayisi"], 1)
        self.assertFalse(idemp["seed_first_allowed"])
        self.assertTrue(idemp["seed_first_blocked"])
        self.assertTrue(idemp["seed_second_blocked"])
        self.assertEqual(idemp["seed_final_icra_sayisi"], 1)
        self.assertEqual(idemp["seed_final_tekrar_sayisi"], 2)

    def test_pure_ast_gate_fail_closed_and_supermodular(self) -> None:
        fn = proofgate_g64_erdos714_n28_n30_z15_e272_c7_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        self.assertEqual(fn(True, 165, 181, 191, 8245, 146), 0)
        self.assertEqual(fn(154, 165, 181, 191, 8245, 146), 0)
        self.assertEqual(fn(155, 164, 181, 191, 8245, 146), 0)
        self.assertEqual(fn(155, 165, 182, 191, 8245, 146), 0)
        self.assertEqual(fn(155, 165, 181, 192, 8245, 146), 0)
        self.assertEqual(fn(155, 165, 181, 191, 8244, 146), 0)
        self.assertEqual(fn(155, 165, 181, 191, 8245, 145), 0)

        s00 = fn(155, 165, 181, 191, 8245, 146)
        s10 = fn(156, 165, 181, 191, 8245, 146)
        s01 = fn(155, 166, 181, 191, 8245, 146)
        s11 = fn(156, 166, 181, 191, 8245, 146)
        self.assertEqual(s00, 331770)
        self.assertEqual((s11 + s00) - (s10 + s01), 4)

        res = run_all_verifications()
        self.assertEqual(res["gate_score_bps"], 331770)

        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "vitrin/proofgate_g64_erdos714_n28_n30_z15_e272_c7_and_idempotency.py",
            "tests/test_proofgate_g64_erdos714_n28_n30_z15_e272_c7_and_idempotency.py",
            "formal/ProofGateG64Erdos714N28N30Z15E272C7AndIdempotencySoundness.lean",
        ):
            p = root / rel
            if p.exists():
                self.assertNotIn(36, p.read_bytes())


if __name__ == "__main__":
    unittest.main()
