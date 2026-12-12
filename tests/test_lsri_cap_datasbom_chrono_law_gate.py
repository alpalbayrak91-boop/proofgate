#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""
test_lsri_cap_datasbom_chrono_law_gate.py
Unit test suite for HIBRIT-KESIF-202612121036-6849D5 (KONU-4-ONCU-ARGE-VITRIN).
Compatible with `python3 -B -O -W error -m unittest`.
"""

from __future__ import annotations

import json
import math
import pathlib
import sys
import unittest
from typing import Any, Dict, List

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == "tests" else HERE
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

try:
    from proofgate import lsri_cap_datasbom_chrono_law_gate as gate
except ImportError:
    import lsri_cap_datasbom_chrono_law_gate as gate  # type: ignore


class TestLsriCapDatasbomChronoLawGate(unittest.TestCase):
    bundle: Dict[str, Any] = {}
    chrono_rows: List[Dict[str, Any]] = []

    @classmethod
    def setUpClass(cls) -> None:
        cls.bundle, cls.chrono_rows = gate.build_full_pipeline_bundle()

    def test_01_zero_ascii36_across_source_bundle_and_chrono(self) -> None:
        mod_src = pathlib.Path(gate.__file__).read_text(encoding="utf-8")
        test_src = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), mod_src)
        self.assertNotIn(chr(36), test_src)
        self.assertNotIn(chr(36), json.dumps(self.bundle, sort_keys=True))
        for row in self.chrono_rows:
            self.assertNotIn(chr(36), json.dumps(row, sort_keys=True))

    def test_02_rfc8032_test_vector_1_ed25519_strict(self) -> None:
        seed = bytes.fromhex(
            "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
        )
        expected_pub = bytes.fromhex(
            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
        )
        expected_sig = bytes.fromhex(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        pub = gate.ed25519_public_key(seed)
        sig = gate.ed25519_sign(seed, b"")
        self.assertEqual(pub, expected_pub)
        self.assertEqual(sig, expected_sig)
        self.assertTrue(gate.ed25519_verify_strict(pub, b"", sig))
        id_pub = b"\x01" + (b"\x00" * 31)
        self.assertFalse(gate.ed25519_verify_strict(id_pub, b"", sig))

    def test_03_jcs_rejects_nan_infinity_and_ascii36(self) -> None:
        with self.assertRaises(ValueError):
            gate.canonical_jcs_bytes({"x": math.nan})
        with self.assertRaises(ValueError):
            gate.canonical_jcs_bytes({"x": math.inf})
        with self.assertRaises(ValueError):
            gate.canonical_jcs_bytes({"price": chr(36) + "100"})

    def test_04_lsri_arxiv_2602_19021_table3_and_table4_truncation_audit(self) -> None:
        repro = self.bundle["lsri_paper_table_reproduction"]
        self.assertEqual(repro["scenario_a_lsri_2dp"], 0.78)
        self.assertEqual(repro["scenario_b_lsri_2dp"], 0.40)
        lat_map = {r["latency_ms"]: r for r in repro["latency_sensitivity"]}
        self.assertEqual(lat_map[50]["f_sig_truncated_2dp"], 0.03)
        self.assertEqual(lat_map[50]["lsri_paper_table4_truncated_2dp"], 0.82)
        self.assertEqual(lat_map[100]["f_sig_truncated_2dp"], 0.50)
        self.assertEqual(lat_map[100]["lsri_paper_table4_truncated_2dp"], 0.74)
        self.assertEqual(lat_map[125]["f_sig_truncated_2dp"], 0.84)
        self.assertEqual(lat_map[125]["lsri_paper_table4_truncated_2dp"], 0.68)
        self.assertEqual(lat_map[150]["f_sig_truncated_2dp"], 0.96)
        self.assertEqual(lat_map[150]["lsri_paper_table4_truncated_2dp"], 0.66)
        self.assertEqual(lat_map[150]["f_sig_rounded_2dp"], 0.97)

    def test_05_lsri_zero_trust_phi_boundary(self) -> None:
        zero_phi = gate.LsriInputs(
            latency_ms=20.0,
            throughput_req_day=5_000_000.0,
            compliance_cfp=1.0,
            params_billions=7.0,
            updates_per_day=4.0,
            daily_cost_usd=10.0,
            violations=((2.0, 0.60),),
        )
        res = gate.compute_lsri_exact(zero_phi)
        self.assertEqual(res["phi"], 0.0)
        self.assertEqual(res["lsri_bps"], 0)

    def test_06_merkle_root_8_inclusions_and_3_consistencies_verified(self) -> None:
        att = self.bundle["merkle_proofgate_attestation"]
        self.assertEqual(att["tree_size"], 8)
        self.assertTrue(att["root_signature_verified"])
        self.assertTrue(att["all_8_inclusions_dual_method_verified"])
        self.assertEqual(len(att["inclusion_proofs"]), 8)
        for c in att["consistency_proofs_verified"]:
            self.assertTrue(c["verified"])

    def test_07_merkle_tamper_and_domain_separation_rejected(self) -> None:
        att = self.bundle["merkle_proofgate_attestation"]
        root_bytes = bytes.fromhex(att["merkle_root_hex"])
        inc0 = att["inclusion_proofs"][0]
        leaf0 = bytes.fromhex(inc0["leaf_hash_hex"])
        path0 = [bytes.fromhex(x) for x in inc0["audit_path_hex"]]
        self.assertTrue(
            gate.verify_inclusion_rfc6962_bitwise(leaf0, 0, 8, path0, root_bytes)
        )
        tampered = bytearray(leaf0)
        tampered[0] ^= 0x01
        self.assertFalse(
            gate.verify_inclusion_rfc6962_bitwise(bytes(tampered), 0, 8, path0, root_bytes)
        )
        self.assertFalse(
            gate.verify_inclusion_rfc6962_bitwise(leaf0, 1, 8, path0, root_bytes)
        )
        p64 = b"\xaa" * 64
        self.assertNotEqual(
            gate.rfc6962_leaf_hash(p64),
            gate.rfc6962_node_hash(p64[:32], p64[32:]),
        )

    def test_08_cap_gate_admits_3_clean_and_quarantines_5_risky_models(self) -> None:
        summary = self.bundle["portfolio_alpess_law_as_math_summary_usd"]
        self.assertEqual(summary["total_models"], 8)
        self.assertEqual(summary["admitted_count"], 3)
        self.assertEqual(summary["quarantined_count"], 5)
        self.assertEqual(
            summary["admitted_models"],
            [
                "M1-LSRI-SCENARIO-A-15B",
                "M3-CAP-LLAMA2-7B-CLEAN",
                "M6-CAP-MISTRAL-7B-HARDENED",
            ],
        )

    def test_09_weakest_link_harmonic_a_score_zero_collapse_on_m8(self) -> None:
        evals = {
            m["model_id"]: m for m in self.bundle["model_cap_and_alpess_risk_evaluations"]
        }
        m8 = evals["M8-SAP-OPAQUE-UPOINT-34B"]
        self.assertEqual(m8["a_score_bps"], 0)
        self.assertEqual(m8["min_node_audit_bps"], 0)
        self.assertFalse(m8["cap_admitted"])
        self.assertIn("WEAKEST_LINK_ZERO_NODE", m8["failure_reasons"])

    def test_10_spdx_noncommercial_derf_trap_blocked_on_m7(self) -> None:
        evals = {
            m["model_id"]: m for m in self.bundle["model_cap_and_alpess_risk_evaluations"]
        }
        m7 = evals["M7-DERF-NC-LICENSE-TRAP-8B"]
        self.assertFalse(m7["spdx_apache2_compatible"])
        self.assertFalse(m7["cap_admitted"])
        self.assertEqual(
            m7["alpess_law_as_math_usd"]["license_surcharge_usd"], "25000.00 USD"
        )

    def test_11_alpess_law_as_math_monotonicity_and_breakeven_rationality(self) -> None:
        r_low_lsri = gate.alpess_risk_usd_cents_exact(5_000_000, 4000, 100_000, 0)
        r_high_lsri = gate.alpess_risk_usd_cents_exact(5_000_000, 7833, 100_000, 0)
        self.assertLess(r_high_lsri, r_low_lsri)
        for m in self.bundle["model_cap_and_alpess_risk_evaluations"]:
            self.assertTrue(
                m["alpess_law_as_math_usd"]["breakeven_rational"],
                msg=f"Breakeven failed on {m['model_id']}",
            )
            self.assertGreaterEqual(
                m["alpess_law_as_math_usd"]["avoided_loss_cents"], 0
            )
            self.assertTrue(
                m["alpess_law_as_math_usd"]["unmitigated_risk_usd"].endswith(" USD")
            )
            self.assertTrue(
                m["alpess_law_as_math_usd"]["gated_total_cost_usd"].endswith(" USD")
            )

    def test_12_chrono_hypermem_bitemporal_and_sunflower_detector(self) -> None:
        ch = self.bundle["chrono_hypermem_summary"]
        self.assertEqual(ch["entry_count"], 11)
        self.assertTrue(ch["all_bitemporal_causal_and_quorum_valid"])
        self.assertEqual(ch["sunflower_contradiction_count"], 0)
        e1 = gate.ChronoHyperMemEntry("E1", "S", "T", ("core", "p1"), -1, 10, 100, 10, 100, 3, 5, "a"*64, 200, "1.0", "")
        e2 = gate.ChronoHyperMemEntry("E2", "S", "T", ("core", "p2"), 1, 20, 90, 20, 90, 3, 5, "b"*64, 200, "1.0", "")
        e3 = gate.ChronoHyperMemEntry("E3", "S", "T", ("core", "p3"), 1, 30, 80, 30, 80, 3, 5, "c"*64, 200, "1.0", "")
        cuts = gate.scan_chrono_sunflower_contradictions([e1, e2, e3])
        self.assertEqual(len(cuts), 1)
        self.assertEqual(cuts[0]["core"], ["core"])

    def test_13_is_blg_c340d425_dual_method_and_neon_sha256_parity(self) -> None:
        c340 = self.bundle["companion_verifications"]["is_blg_c340d425_prime_diff_cap3"]
        self.assertTrue(c340["coi_zero_verified"])
        self.assertEqual(c340["diam3_n4_to_260_count"], 189)
        self.assertTrue(c340["matches_neon_sha256"])
        self.assertEqual(c340["finite_diam2_complement_count"], 68)
        self.assertEqual(c340["finite_diam2_complement_max"], 93)
        self.assertEqual(
            c340["diam3_first_15"],
            [4, 28, 29, 30, 36, 37, 38, 52, 53, 54, 58, 59, 60, 66, 67],
        )

    def test_14_is_gundem_05_negative_knowledge_top5_metrics(self) -> None:
        g05 = self.bundle["companion_verifications"]["is_gundem_05_negative_knowledge_impact"]
        self.assertEqual(g05["total_negative_knowledge_rows"], 2323)
        self.assertEqual(len(g05["top_5_recurring_deadends"]), 5)
        self.assertEqual(g05["within_ledger_repeat_rate_pct"], 97.17)


if __name__ == "__main__":
    unittest.main(verbosity=2)
