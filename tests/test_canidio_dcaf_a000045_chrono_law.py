# SPDX-License-Identifier: MIT
"""Unit tests for alpess.canidio_dcaf_a000045_chrono_law (zero ASCII 36)."""
from __future__ import annotations

from fractions import Fraction
import os
from pathlib import Path
import unittest

from alpess import canidio_dcaf_a000045_chrono_law as mod

REPO_ROOT = Path(__file__).resolve().parents[1]


class TestCanidioDcafA000045ChronoLaw(unittest.TestCase):
    def test_01_rfc8032_ed25519_vectors_and_edge_guard_replay(self) -> None:
        tv1_sk = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        tv1_pk = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
        tv1_sig = bytes.fromhex(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        self.assertEqual(mod.ed25519_pubkey(tv1_sk), tv1_pk)
        self.assertEqual(mod.ed25519_sign(tv1_sk, b""), tv1_sig)
        self.assertTrue(mod.ed25519_verify(tv1_pk, b"", tv1_sig))
        self.assertFalse(mod.ed25519_verify(tv1_pk, b"tampered", tv1_sig))

        guard = mod.Ed25519EdgeGuard()
        env = guard.sign_envelope(
            tv1_sk,
            bidder_id=1,
            round_id=7,
            bundle_mask=3,
            bid_micro_usd=125_000_000,
            neighbors_mask=6,
            event_time_ms=1_700_000_000,
            tx_time_ms=1_700_000_015,
            nonce="nonce-007",
        )
        ok1, code1 = guard.verify_envelope(env)
        self.assertTrue(ok1)
        self.assertEqual(code1, "ACCEPT")
        ok2, code2 = guard.verify_envelope(env)
        self.assertFalse(ok2)
        self.assertEqual(code2, "REJECT_REPLAY_NONCE")

    def test_02_oeis_a000045_and_canidio_revenue_equivalence(self) -> None:
        self.assertEqual(mod.oeis_a000045(10), [0, 1, 1, 2, 3, 5, 8, 13, 21, 34])
        res_fib = mod.verify_canidio_a000045_exact_horizon(
            expected_revenue_k=Fraction(180),
            beta=Fraction(95, 100),
            m1_units=100,
            horizon_t=12,
            burn_policy=False,
        )
        self.assertTrue(res_fib["revenue_equivalence_verified"])
        self.assertEqual(res_fib["exact_pdv_difference"], "0")
        self.assertLess(res_fib["variance_delta_or_post_p1"], 0.0)

        res_burn = mod.verify_canidio_a000045_exact_horizon(
            expected_revenue_k=Fraction(180),
            beta=Fraction(95, 100),
            m1_units=100,
            horizon_t=12,
            burn_policy=True,
        )
        self.assertTrue(res_burn["revenue_equivalence_verified"])
        self.assertEqual(res_burn["exact_pdv_difference"], "0")

    def test_03_duetting_stable_sampling_equivalence_and_example_3_9(self) -> None:
        res = mod.verify_duetting_stable_sampling_equivalence()
        self.assertTrue(res["coupling_invariance_zero_drift"])
        self.assertTrue(res["example_3_9_non_monotone_verified"])

    def test_04_oeis_absent_critical_diffusion_sequences_and_orbit_match(self) -> None:
        conv = mod.compute_critical_diffusion_pair_sequences(max_n=8)
        self.assertEqual(
            conv["P_CritSep"],
            [0, 1, 7, 90, 1976, 73512, 4820968, 594910800],
        )
        self.assertEqual(
            conv["A_CritPairs"],
            [0, 2, 42, 1080, 39520, 2205360, 202480656, 33315004800],
        )
        orb = mod.enumerate_epi4nw_orbit_census(max_n=6)
        self.assertEqual(orb["A_EPI4NW"], [0, 2, 24, 440, 13920, 774144])
        self.assertEqual(orb["A_Root2Conn"], [1, 2, 14, 288, 12784, 1092112])
        self.assertEqual(orb["A_CritPairs_orbit"], conv["A_CritPairs"][:6])
        self.assertGreater(orb["A_EPI4NW"][4], orb["A_Root2Conn"][4])
        self.assertGreater(orb["A_Root2Conn"][5], orb["A_EPI4NW"][5])

    def test_05_chrono_hypermem_dual_time_ic_ir_wbb_simulation(self) -> None:
        sim = mod.run_chrono_hypermem_10000_simulation(rounds=500, ed25519_spot_rounds=4)
        self.assertEqual(sim["ic_violations_count"], 0)
        self.assertEqual(sim["ir_violations_count"], 0)
        self.assertEqual(sim["wbb_violations_count"], 0)
        self.assertGreater(sim["epi4nw_positive_rounds"], 200)
        self.assertTrue(sim["ed25519_forged_rejected"])

    def test_06_zero_ascii36_and_lean4_trust0_certificate(self) -> None:
        lean_file = REPO_ROOT / "formal" / "AlpessCanidioDcafA000045ChronoSoundness.lean"
        py_file = REPO_ROOT / "alpess" / "canidio_dcaf_a000045_chrono_law.py"
        test_file = Path(__file__).resolve()
        for target in (lean_file, py_file, test_file):
            self.assertTrue(target.is_file(), f"Missing {target}")
            self.assertEqual(target.read_bytes().count(36), 0, f"ASCII 36 found in {target}")

        lean_bin, _ = mod.discover_lean4_toolchain()
        if lean_bin:
            cert = mod.compile_and_certify_lean4_artifact(lean_file)
            self.assertTrue(cert["compiled"], cert)
            self.assertEqual(cert["zero_axiom_theorems_verified"], 14)
            self.assertEqual(cert["axiom_dependencies"], [])
        elif os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1":
            self.fail("Lean 4 toolchain required under PROOFGATE_REQUIRE_LEAN_TESTS=1")


if __name__ == "__main__":
    unittest.main()
