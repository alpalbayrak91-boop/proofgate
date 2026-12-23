#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Bulut v15 Research (KONU-8-ALPESS-PLATFORM)
# SPDX-License-Identifier: MIT
"""Unit tests for 50-Node FreightGraph VCG + ProofGate trust=0 + OMEGA-LEAN + Ed25519 Artifact."""
from __future__ import annotations

import copy
import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.alpess_freight_vcg50_proofgate_omega import (
    ARTIFACT_REL_PATH,
    ED25519_L,
    LEAN_REL_PATH,
    brute_force_bw_cap2_circulations,
    build_alpess_wheel50,
    build_signed_proof_artifact,
    bw_cap2_recurrence_terms,
    bw_cap2_transfer_trace,
    ed25519_public_key,
    ed25519_sign,
    ed25519_verify,
    run_omega_lean_conjecture_check,
    verify_signed_proof_artifact,
    verify_vcg50_simulation_suite,
)


class TestAlpessFreightVcg50ProofGateOmega(unittest.TestCase):
    def test_01_rfc8032_section71_official_vector_and_tamper_reject(self) -> None:
        sk = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        expected_pk = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
        expected_sig = bytes.fromhex(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        pk = ed25519_public_key(sk)
        sig = ed25519_sign(sk, b"")
        self.assertEqual(pk, expected_pk)
        self.assertEqual(sig, expected_sig)
        self.assertTrue(ed25519_verify(pk, b"", sig))
        self.assertFalse(ed25519_verify(pk, b"tamper", sig))
        s_orig = int.from_bytes(sig[32:], "little")
        malleable_sig = sig[:32] + (s_orig + ED25519_L).to_bytes(33, "little")[:32]
        self.assertFalse(ed25519_verify(pk, b"", malleable_sig))

    def test_02_freightgraph50_topology_and_vcg_properties(self) -> None:
        g50 = build_alpess_wheel50()
        self.assertEqual(g50.num_nodes, 50)
        self.assertEqual(len(g50.arcs), 196)
        sim = verify_vcg50_simulation_suite()
        self.assertEqual(sim["dsic_unilateral_deviation_trials"], 1000)
        self.assertEqual(sim["dsic_violations"], 0)
        self.assertEqual(sim["cavallo_rebate_dsic_violations"], 0)
        self.assertEqual(sim["ir_violations"], 0)
        self.assertTrue(sim["weak_budget_balance_satisfied"])
        self.assertEqual(sim["green_laffont_counterexample"]["total_surplus_cents"], 95000)
        self.assertEqual(
            sim["sample_gross_vcg_revenue_cents"]
            - sim["sample_cavallo_rebate_cents"]
            - sim["sample_alpess_escrow_cents"],
            0,
        )

    def test_03_omega_lean_bw_cap2_bruteforce_and_recurrence_parity(self) -> None:
        traces = bw_cap2_transfer_trace(15)
        rec = bw_cap2_recurrence_terms(15)
        self.assertEqual(traces, rec)
        self.assertEqual(
            traces[:8],
            [7, 29, 127, 601, 2907, 14201, 69643, 342081],
        )
        for m in (1, 2, 3):
            self.assertEqual(brute_force_bw_cap2_circulations(m), traces[m - 1])
        for idx in range(11):
            lhs = traces[idx + 4]
            rhs = 7 * traces[idx + 3] - 10 * traces[idx + 2] - 2 * traces[idx + 1] + 4 * traces[idx]
            self.assertEqual(lhs, rhs)
        omega = run_omega_lean_conjecture_check()
        self.assertEqual(
            omega["oeis_candidate_bw_cap2_m49_50node_decimal"],
            "7844186815491051001764684646319507",
        )

    def test_04_proofgate_ed25519_merkle_artifact_and_zero_chr36(self) -> None:
        art_path = REPO_ROOT / ARTIFACT_REL_PATH
        if art_path.is_file():
            artifact = json.loads(art_path.read_text(encoding="utf-8"))
            self.assertEqual(artifact["leaves"][0]["payload"]["kernel_replay_verdict"], "ACCEPT")
        else:
            artifact = build_signed_proof_artifact(REPO_ROOT, run_kernel_replay=False)
        self.assertTrue(verify_signed_proof_artifact(artifact))
        leaf0 = artifact["leaves"][0]["payload"]
        self.assertEqual(leaf0["static_verdict"], "ACCEPT")
        self.assertIn(leaf0["static_primary_code"], ("STATIC_ACCEPT_NOT_COMPILED", "QED_ACCEPT"))
        self.assertEqual(leaf0["print_axioms_coverage_bps"], 10000)
        self.assertEqual(leaf0["public_printed_theorem_count"], 21)

        tampered = copy.deepcopy(artifact)
        tampered["leaves"][1]["payload"]["metrics"]["hub_count"] = 49
        self.assertFalse(verify_signed_proof_artifact(tampered))

        for rel in (LEAN_REL_PATH, "tools/alpess_freight_vcg50_proofgate_omega.py", "tests/test_alpess_freight_vcg50_proofgate_omega.py"):
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"ASCII 36 violation in {rel}")
        if art_path.is_file():
            self.assertNotIn(chr(36), art_path.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
