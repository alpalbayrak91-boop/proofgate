#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Bulut v15 Research (KONU-8-ALPESS-PLATFORM)
# SPDX-License-Identifier: MIT
"""Unit tests for Failsafe-Free 50-Node FreightGraph VCG + Bailey-Cavallo + OMEGA-LEAN + Ed25519."""
from __future__ import annotations

import copy
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.alpess_freight_vcg50_bailey_cavallo_ed25519 import (
    ARTIFACT_REL_PATH,
    ED25519_L,
    LEAN_REL_PATH,
    brute_force_bw_tier_counts,
    build_alpess_corridor_graph50,
    build_signed_proof_artifact,
    bw_eulerian_lucas_closed_form,
    bw_eulerian_transfer_traces,
    ed25519_public_key,
    ed25519_sign,
    ed25519_verify,
    reproduce_naive_failsafe_dsic_counterexample,
    run_bailey_cavallo_multislot50,
    run_omega_lean_hierarchy_check,
    verify_bailey_cavallo_simulation_suite,
    verify_signed_proof_artifact,
)


class TestAlpessFreightBaileyCavalloEd25519(unittest.TestCase):
    def test_01_rfc8032_vectors_and_malleability_guard(self) -> None:
        # RFC 8032 Section 7.1 TEST 1 (empty) & TEST 2 (1-byte 0x72)
        sk1 = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        pk1 = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
        sig1 = bytes.fromhex(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        self.assertEqual(ed25519_public_key(sk1), pk1)
        self.assertEqual(ed25519_sign(sk1, b""), sig1)
        self.assertTrue(ed25519_verify(pk1, b"", sig1))
        self.assertFalse(ed25519_verify(pk1, b"x", sig1))

        sk2 = bytes.fromhex("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb")
        pk2 = bytes.fromhex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")
        sig2 = bytes.fromhex(
            "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
            "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
        )
        self.assertEqual(ed25519_public_key(sk2), pk2)
        self.assertEqual(ed25519_sign(sk2, b"\x72"), sig2)
        self.assertTrue(ed25519_verify(pk2, b"\x72", sig2))

        s_val = int.from_bytes(sig1[32:], "little")
        mal_sig = sig1[:32] + (s_val + ED25519_L).to_bytes(33, "little")[:32]
        self.assertFalse(ed25519_verify(pk1, b"", mal_sig))

    def test_02_red_team_naive_failsafe_dsic_counterexample(self) -> None:
        cex = reproduce_naive_failsafe_dsic_counterexample()
        self.assertEqual(cex["truthful_gross_clarke_cents"], 0)
        self.assertEqual(cex["truthful_raw_subgame_rebate_cents"], 12000)
        self.assertEqual(cex["truthful_hub0_utility_cents"], 100000)
        self.assertEqual(cex["shaded_gross_clarke_cents"], 170000)
        self.assertEqual(cex["shaded_hub0_utility_cents"], 104000)
        self.assertEqual(cex["dsic_violation_gain_cents"], 4000)

    def test_03_failsafe_free_bailey_cavallo_dsic_bb_and_guo94(self) -> None:
        g50 = build_alpess_corridor_graph50()
        self.assertEqual(len(g50.edges), 196)
        sim = verify_bailey_cavallo_simulation_suite()
        self.assertEqual(sim["dsic_trials"], 1000)
        self.assertEqual(sim["dsic_violations"], 0)
        self.assertEqual(sim["ir_violations"], 0)
        self.assertEqual(sim["unconditional_bb_violations"], 0)
        self.assertEqual(sim["guo_50hub_2slot_worst_case"]["redistribution_ratio_pct"], 94)
        # Verify 100% Strong Budget Balance when (m+2)-nd bid equals (m+1)-st bid
        sbb_bids = {h: (10000 if h < 4 else 0) for h in range(50)}
        sbb_res = run_bailey_cavallo_multislot50(2, sbb_bids)
        self.assertEqual(sbb_res["gross_vcg_basis"], 1000000)
        self.assertEqual(sbb_res["total_bailey_cavallo_rebate_basis"], 1000000)
        self.assertEqual(sbb_res["alpess_escrow_basis"], 0)

    def test_04_omega_lean_4tier_bruteforce_and_eulerian_recurrence(self) -> None:
        tr = bw_eulerian_transfer_traces(15)
        cf = bw_eulerian_lucas_closed_form(15)
        self.assertEqual(tr, cf)
        self.assertEqual(tr[:8], [8, 32, 152, 768, 3968, 20672, 108032, 565248])
        for idx in range(12):
            self.assertEqual(tr[idx + 3], 8 * tr[idx + 2] - 16 * tr[idx + 1] + 8 * tr[idx])
        for m in (1, 2, 3):
            bf = brute_force_bw_tier_counts(m)
            self.assertEqual(bf["eulerian_cap3_new"], tr[m - 1])
        omega = run_omega_lean_hierarchy_check()
        self.assertEqual(omega["oeis_local_392167_matches"], 0)

    def test_05_proofgate_ed25519_merkle_artifact_and_tamper_detection(self) -> None:
        artifact = build_signed_proof_artifact(REPO_ROOT)
        self.assertTrue(verify_signed_proof_artifact(artifact))
        leaf0 = artifact["leaves"][0]["payload"]
        self.assertEqual(leaf0["static_verdict"], "ACCEPT")
        self.assertEqual(leaf0["static_primary_code"], "STATIC_ACCEPT_NOT_COMPILED")
        self.assertEqual(leaf0["public_printed_theorem_count"], 25)
        self.assertEqual(leaf0["print_axioms_coverage_bps"], 10000)
        self.assertIn(leaf0["kernel_replay_verdict"], ("ACCEPT", "SKIPPED_NO_TOOLCHAIN"))

        tampered = copy.deepcopy(artifact)
        tampered["leaves"][1]["payload"]["simulation"]["dsic_violations"] = 1
        self.assertFalse(verify_signed_proof_artifact(tampered))

    def test_06_strict_zero_ascii36_currency_hygiene(self) -> None:
        targets = [
            LEAN_REL_PATH,
            "tools/alpess_freight_vcg50_bailey_cavallo_ed25519.py",
            "tests/test_alpess_freight_vcg50_bailey_cavallo_ed25519.py",
        ]
        art_file = REPO_ROOT / ARTIFACT_REL_PATH
        if art_file.is_file():
            targets.append(ARTIFACT_REL_PATH)
        for rel in targets:
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"ASCII 36 violation in {rel}")


if __name__ == "__main__":
    unittest.main()
