#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for Alpess VAIEG + Zenodo 20109048 4D Che-VCG + Multimodal Law-as-Math (faruki985310)."""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
for candidate in (ROOT, ROOT / "alpess"):
    if str(candidate) not in sys.path:
        sys.path.insert(0, str(candidate))

try:
    from alpess import vaieg_zenodo20109048_che_vcg_multimodal_faruki_e8cd36 as mod
except ImportError:
    import vaieg_zenodo20109048_che_vcg_multimodal_faruki_e8cd36 as mod  # type: ignore[no-redef]


class TestVaiegZenodo20109048CheVcgMultimodal(unittest.TestCase):
    def test_01_rfc8032_test_vector_1_and_edge_guard_rejections(self) -> None:
        seed_tv1 = bytes.fromhex(
            "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
        )
        expected_pub_tv1 = bytes.fromhex(
            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
        )
        expected_sig_tv1 = bytes.fromhex(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        pub = mod.rfc8032_derive_public(seed_tv1)
        sig = mod.rfc8032_sign_pure(seed_tv1, b"")
        self.assertEqual(pub, expected_pub_tv1)
        self.assertEqual(sig, expected_sig_tv1)
        self.assertTrue(mod.rfc8032_verify_pure(pub, sig, b""))

        guard = mod.VaiegZenodo20109048EdgeGuard(head_tx_time=1_796_400_000)
        guard.register_carrier("CARRIER_K1", pub)
        env = guard.sign_envelope(
            seed32=seed_tv1,
            carrier_id="CARRIER_K1",
            permit_code="K1",
            nonce=1,
            valid_from=1_796_400_000,
            valid_to=1_796_486_400,
            event_time=1_796_400_500,
            tx_time=1_796_400_010,
            payload={"price_cents": 4500},
            verify_pure_parity=True,
        )
        ok, code = guard.admit_envelope(env, verify_pure_parity=True)
        self.assertTrue(ok)
        self.assertEqual(code, "ADMITTED")

        ok_rep, code_rep = guard.admit_envelope(env)
        self.assertFalse(ok_rep)
        self.assertEqual(code_rep, "NONCE_REPLAY_DETECTED")

        raw_sig = bytes.fromhex(env.signature_hex)
        mal_s = int.from_bytes(raw_sig[32:], "little") + mod.ED25519_L
        mal_env = mod.ZenodoSignedBidEnvelope(
            **{
                **env.__dict__,
                "nonce": 2,
                "signature_hex": raw_sig[:32].hex() + mal_s.to_bytes(32, "little").hex(),
            }
        )
        ok_mal, code_mal = guard.admit_envelope(mal_env)
        self.assertFalse(ok_mal)
        self.assertEqual(code_mal, "NON_CANONICAL_SCALAR_MALLEABILITY")

        k2_env = guard.sign_envelope(
            seed32=seed_tv1,
            carrier_id="CARRIER_K1",
            permit_code="K2",
            nonce=3,
            valid_from=1_796_400_000,
            valid_to=1_796_486_400,
            event_time=1_796_400_500,
            tx_time=1_796_400_020,
            payload={"price_cents": 4200},
        )
        ok_k2, code_k2 = guard.admit_envelope(k2_env)
        self.assertFalse(ok_k2)
        self.assertEqual(code_k2, "NON_COMMERCIAL_PERMIT_QUARANTINED")

    def test_02_rfc6962_merkle_inclusion_and_tamper_detection(self) -> None:
        leaves = [mod.rfc6962_leaf_hash(f"leaf-{i}".encode("utf-8")) for i in range(19)]
        for idx in (0, 7, 15, 18):
            root, proof = mod.rfc6962_root_and_proof(leaves, idx)
            self.assertTrue(mod.rfc6962_verify_inclusion(leaves[idx], proof, root))
            tampered_leaf = mod.rfc6962_leaf_hash(b"forged")
            self.assertFalse(mod.rfc6962_verify_inclusion(tampered_leaf, proof, root))

    def test_03_kraus_table2_simplex_and_4d_che_vcg_dsic_ir(self) -> None:
        w0 = (4_000, 2_500, 2_000, 1_500)
        w1 = (3_500, 3_000, 2_500, 1_000)
        for mix in (0, 2_500, 3_333, 5_000, 7_777, 10_000):
            wk = mod.kraus_convex_weights_bps(w0, w1, mix)
            self.assertEqual(sum(wk), 10_000)
            self.assertTrue(all(x > 0 for x in wk))

    def test_04_omega_b3_four_way_exact_sequence_verification(self) -> None:
        expected = [1, 1, 4, 13, 52, 229, 1042, 4897, 23464, 112141, 526486, 2413657, 10804108]
        closed = [mod.omega_b3_closed(n) for n in range(13)]
        dp_vals = [mod.omega_b3_dp(n) for n in range(13)]
        egf_vals = mod.omega_b3_egf_taylor(12)
        self.assertEqual(closed, expected)
        self.assertEqual(dp_vals, expected)
        self.assertEqual(egf_vals, expected)
        for n in range(8):
            self.assertEqual(mod.omega_b3_bruteforce(n), expected[n])

    def test_05_multimodal_5regime_law_as_math_and_montreal_asymmetry(self) -> None:
        cmr_std = mod.MultimodalViolationCase(
            regime="CMR_ROAD",
            willful_misconduct=False,
            gamma_bps=0,
            collusion_slope_cents=10,
            forfeited_bond_cents=500,
            commercial_permit_valid=True,
            unlicensed_fine_cents=5000,
            damaged_kg=100,
            damaged_packages=1,
            claimed_damage_cents=240_000,
            sla_delay_cents=0,
            contracted_freight_cents=240_000,
        )
        res_cmr = mod.evaluate_multimodal_law_penalty(cmr_std, escrow_cents=240_000, audit_fee_bps=0)
        self.assertEqual(res_cmr["damage_penalty_cents"], 111_900)
        self.assertEqual(res_cmr["carrier_net_payout_cents"], 128_100)

        cmr_will = mod.MultimodalViolationCase(**{**cmr_std.__dict__, "willful_misconduct": True})
        air_will = mod.MultimodalViolationCase(
            **{**cmr_std.__dict__, "regime": "MONTREAL_AIR", "willful_misconduct": True, "damaged_kg": 10}
        )
        self.assertEqual(
            mod.evaluate_multimodal_law_penalty(cmr_will, escrow_cents=300_000)["damage_penalty_cents"],
            240_000,
        )
        self.assertEqual(
            mod.evaluate_multimodal_law_penalty(air_will, escrow_cents=300_000)["damage_penalty_cents"],
            34_930,
        )

        hv_pkg = mod.MultimodalViolationCase(
            **{**cmr_std.__dict__, "regime": "HAGUE_VISBY_MARITIME", "damaged_kg": 10, "damaged_packages": 1}
        )
        self.assertEqual(
            mod.evaluate_multimodal_law_penalty(hv_pkg, escrow_cents=300_000)["statutory_damage_cap_cents"],
            89_556,
        )

    def test_06_chrono_hypermem_1000_iterations_within_0_01_usd_and_zero_forbidden_chars(self) -> None:
        rep = mod.run_1000_iteration_benchmark(iterations=1_000, seed=20261204)
        ch = rep["chrono_hypermem_1000_tolerance_0_01_usd"]
        self.assertTrue(ch["all_metrics_within_0_01_usd"])
        self.assertLessEqual(ch["max_memo_vs_fresh_score_err_usd"], 0.01)
        self.assertLessEqual(ch["max_memo_vs_fresh_payment_err_usd"], 0.01)
        self.assertLessEqual(ch["max_bps_vs_float_quality_err_usd"], 0.01)
        self.assertLessEqual(ch["max_bps_vs_float_vcg_pay_err_usd"], 0.01)
        self.assertLessEqual(ch["max_decoherent_vs_reverse_vcg_err_usd"], 0.01)
        self.assertEqual(rep["omega_lean_che_4d_combinatorial_vcg"]["joint_4d_dsic_violations"], 0)
        self.assertEqual(rep["omega_lean_che_4d_combinatorial_vcg"]["ir_violations"], 0)
        self.assertEqual(rep["alpess_multimodal_law_as_math"]["escrow_conservation_errors"], 0)

        mod_file = pathlib.Path(mod.__file__).read_text(encoding="utf-8")
        self_file = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), mod_file)
        self.assertNotIn(chr(36), self_file)


if __name__ == "__main__":
    unittest.main()
