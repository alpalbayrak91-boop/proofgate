#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""
test_konu5_zenodo_doi_chrono_omega_law_gate.py
Unit and property tests for HIBRIT-KESIF-202611300636-9D784B (KONU-5-FIRSAT-KOTA-RADARI).
"""

from __future__ import annotations

import json
import os
import sys
import unittest

_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, _ROOT)
sys.path.insert(0, os.path.join(_ROOT, "tools"))
sys.path.insert(0, os.path.abspath(os.path.dirname(__file__)))

from konu5_zenodo_doi_chrono_omega_law_gate import (
    BitemporalAssertion,
    COPYLEFT_RANK,
    ED25519_L,
    bayesian_429_posterior_mean,
    build_chrono_hypermem_12493_71ms_ledger,
    build_omega_lean_oeis_index,
    build_signed_zenodo_bundle,
    civil_to_days,
    day_of_year,
    ed25519_public_key,
    ed25519_sign,
    ed25519_verify,
    generate_full_konu5_report,
    is_leap_year,
    join_spdx,
    lock80_cap,
    parse_iso_date,
    parse_zenodo_doi,
    scan_sunflower_contradictions,
    spdx_compatible,
    valid_gregorian_date,
    verify_law_as_math_portfolio,
)


class TestKonu5ZenodoChronoOmegaLaw(unittest.TestCase):
    def test_01_rfc8032_official_vectors_and_malleability_rejection(self) -> None:
        tv1_seed = bytes.fromhex(
            "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
        )
        tv1_pub = ed25519_public_key(tv1_seed)
        tv1_sig = ed25519_sign(tv1_seed, b"")
        self.assertEqual(
            tv1_pub.hex(),
            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
        )
        self.assertEqual(
            tv1_sig.hex(),
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
        )
        self.assertTrue(ed25519_verify(tv1_pub, b"", tv1_sig))

        tv2_seed = bytes.fromhex(
            "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"
        )
        tv2_pub = ed25519_public_key(tv2_seed)
        tv2_sig = ed25519_sign(tv2_seed, b"\x72")
        self.assertEqual(
            tv2_pub.hex(),
            "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
        )
        self.assertTrue(ed25519_verify(tv2_pub, b"\x72", tv2_sig))

        s_orig = int.from_bytes(tv2_sig[32:], "little")
        malleable_s_bytes = (s_orig + ED25519_L).to_bytes(33, "little")[:32]
        self.assertFalse(ed25519_verify(tv2_pub, b"\x72", tv2_sig[:32] + malleable_s_bytes))

    def test_02_signed_zenodo_dois_and_merkle_root(self) -> None:
        bundle = build_signed_zenodo_bundle()
        self.assertEqual(
            bundle["public_key_hex"],
            "6ce45f2bde1165433feb4b713588c0144dc3c7fd6eec2295b424c87d457241f8",
        )
        self.assertEqual(
            bundle["merkle_root_hex"],
            "0a2b478e84c9a26ebaef3eca42c906ad86d031acde15e3820e20863f1084b42b",
        )
        self.assertTrue(bundle["merkle_root_verified"])
        recs = bundle["records"]
        self.assertEqual(len(recs), 2)
        self.assertEqual(recs[0]["doi"], "10.5281/zenodo.20932892")
        self.assertEqual(recs[1]["doi"], "10.5281/zenodo.22599367")
        self.assertTrue(recs[0]["verified"])
        self.assertTrue(recs[1]["verified"])

        pub = bytes.fromhex(bundle["public_key_hex"])
        sig1 = bytes.fromhex(recs[0]["signature_ed25519_hex"])
        self.assertFalse(ed25519_verify(pub, b"tampered", sig1))

    def test_03_doi_grammar_and_bitemporal_gregorian_dates(self) -> None:
        self.assertEqual(parse_zenodo_doi("10.5281/zenodo.20932892"), 20932892)
        self.assertEqual(parse_zenodo_doi("10.5281/zenodo.22599367"), 22599367)
        self.assertIsNone(parse_zenodo_doi("10.1000/zenodo.20932892"))
        self.assertIsNone(parse_zenodo_doi("10.5281/zenodo.020932892"))
        self.assertIsNone(parse_zenodo_doi("10.5281/zenodo."))
        self.assertIsNone(parse_zenodo_doi("10.5281/zenodo.20932892\n"))

        self.assertFalse(is_leap_year(2026))
        self.assertTrue(valid_gregorian_date(2026, 6, 26))
        self.assertTrue(valid_gregorian_date(2026, 9, 7))
        self.assertFalse(valid_gregorian_date(2026, 2, 29))
        self.assertFalse(valid_gregorian_date(2026, 6, 31))
        self.assertIsNone(parse_iso_date("2026-09-31"))

        self.assertEqual(day_of_year(2026, 6, 26), 177)
        self.assertEqual(day_of_year(2026, 9, 7), 250)
        self.assertEqual(civil_to_days(2026, 9, 7) - civil_to_days(2026, 6, 26), 73)
        self.assertEqual(civil_to_days(2026, 11, 20) - civil_to_days(2026, 9, 7), 74)
        self.assertEqual(civil_to_days(2026, 11, 20) - civil_to_days(2026, 6, 26), 147)

    def test_04_chrono_hypermem_12493_71ms_and_sunflower_cut(self) -> None:
        ledger = build_chrono_hypermem_12493_71ms_ledger()
        self.assertEqual(ledger["target_total_latency_ms"], "12493.71")
        self.assertEqual(ledger["target_total_latency_cms"], 1249371)
        self.assertEqual(ledger["upstream_429_timeout_penalty_ms"], "8854.00")
        self.assertEqual(ledger["verified_fallback_recovery_ms"], "3639.71")
        self.assertEqual(ledger["integrity_preserved_pct"], 100)
        self.assertEqual(ledger["lock80_daily_requests_from_1000"], 800)
        self.assertEqual(bayesian_429_posterior_mean(2, 2), (3, 8))

        conflicting = [
            BitemporalAssertion("P1", "zenodo", ("core_doi", "petal_a"), 1, 10, 50, 10, 50),
            BitemporalAssertion("P2", "zenodo", ("core_doi", "petal_b"), 1, 15, 45, 15, 45),
            BitemporalAssertion("P3", "zenodo", ("core_doi", "petal_c"), -1, 20, 40, 20, 40),
        ]
        cuts = scan_sunflower_contradictions(conflicting)
        self.assertEqual(len(cuts), 1)
        self.assertEqual(cuts[0]["core"], ["core_doi"])

    def test_05_omega_lean_oeis_indexing(self) -> None:
        idx = build_omega_lean_oeis_index()
        self.assertEqual(len(idx), 4)
        stellar = idx[0]
        self.assertEqual(stellar["terms"], [1, 2, 2, 3, 5, 7, 14, 29])
        self.assertEqual(stellar["sum"], 63)
        self.assertTrue(stellar["non_decreasing"])
        self.assertIn("A337745", stellar["oeis_reference"])

        months = idx[1]
        cum_days = idx[2]
        self.assertIn("A008685", months["oeis_reference"])
        self.assertIn("A061251", cum_days["oeis_reference"])
        self.assertEqual(cum_days["terms"][5] + 26, 177)
        self.assertEqual(cum_days["terms"][8] + 7, 250)

    def test_06_alpess_law_as_math_spdx_lattice_and_chr36_hygiene(self) -> None:
        portfolio = verify_law_as_math_portfolio("Apache-2.0")
        self.assertTrue(portfolio["all_inbound_compatible"])
        self.assertEqual(portfolio["total_cash_outflow_usd"], "0.00 USD")
        traps = portfolio["asymmetric_trap_checks"]
        self.assertFalse(traps["apache2_into_gpl2_only_static"])
        self.assertTrue(traps["apache2_into_gpl3_only_static"])
        self.assertFalse(traps["cc_by_4_into_gpl2_only_static"])
        self.assertFalse(traps["unlicensed_into_mit_data"])

        for a in COPYLEFT_RANK:
            for b in COPYLEFT_RANK:
                joined = join_spdx(a, b)
                self.assertGreaterEqual(COPYLEFT_RANK[joined], COPYLEFT_RANK[a])
                self.assertGreaterEqual(COPYLEFT_RANK[joined], COPYLEFT_RANK[b])

        full_report = generate_full_konu5_report()
        raw_json = json.dumps(full_report, sort_keys=True)
        self.assertNotIn(chr(36), raw_json)
        self.assertEqual(lock80_cap(250), 200)


if __name__ == "__main__":
    unittest.main()
