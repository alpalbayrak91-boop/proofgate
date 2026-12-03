# SPDX-License-Identifier: MIT
"""
Unit Tests for ProofGate G5.8 Erdos #714 (n=16..20), IS-AMULAYI-E22393 & IS-BLG-228755D5
=========================================================================================
Author: Alp Albayrak (ORCID: 0009-0008-9737-4477)
Currency Policy: USD only (0 occurrences of ASCII-36).
"""

import unittest
from pathlib import Path
from tools.proofgate_g58_erdos714_n16_20_and_amulayi_verifier import (
    G16_ADJ,
    G17_PALEY_ADJ,
    G18_ADJ,
    G19_ADJ,
    G20_GALOIS_ADJ,
    audit_amulayi_4_subtasks,
    audit_erdos1099_vose_and_jsp000912,
    audit_erdos714_n16_to_20,
    count_valid_ext_dual,
    extend_graph_by_mask,
    proofgate_g58_gate_bps,
    run_full_g58_audit,
)


class TestProofGateG58Erdos714AndAmulayi(unittest.TestCase):
    def test_erdos714_n16_to_20_witnesses_and_paley_trap(self) -> None:
        res = audit_erdos714_n16_to_20()
        self.assertTrue(res["g16_ok"])
        self.assertTrue(res["g17_paley_trap_ok"])
        self.assertTrue(res["g18_ok"])
        self.assertTrue(res["g19_to_20_unique_ok"])
        self.assertEqual(count_valid_ext_dual(G17_PALEY_ADJ, 4), 102)
        self.assertEqual(count_valid_ext_dual(G17_PALEY_ADJ, 5), 0)
        self.assertEqual(count_valid_ext_dual(G19_ADJ, 9), 1)
        self.assertEqual(extend_graph_by_mask(G19_ADJ, 111522), G20_GALOIS_ADJ)

    def test_amulayi_4_subtasks_invariants(self) -> None:
        amu = audit_amulayi_4_subtasks()
        self.assertTrue(amu["sub3_ok"])
        self.assertTrue(amu["sub4_ok"])
        self.assertAlmostEqual(amu["vs2"], 5.780347, places=6)
        self.assertTrue(amu["sub8_ok"])
        self.assertTrue(amu["sub9_ok"])
        self.assertTrue(amu["amulayi_all_ok"])

    def test_erdos1099_vose_and_jsp000912_audit(self) -> None:
        e1099 = audit_erdos1099_vose_and_jsp000912()
        self.assertTrue(e1099["vose_seq_ok"])
        self.assertTrue(e1099["erdos1099_ok"])

    def test_supermodular_gate_10000_iff(self) -> None:
        for mask in range(64):
            bits = [bool((mask >> i) & 1) for i in range(6)]
            score = proofgate_g58_gate_bps(*bits)
            if mask == 63:
                self.assertEqual(score, 10000)
            else:
                self.assertLess(score, 10000)

    def test_full_g58_audit_and_zero_ascii36(self) -> None:
        report = run_full_g58_audit()
        self.assertEqual(report["gate_bps"], 10000)
        for rel in [
            "formal/ProofGateG58Erdos714N16To20PaleyAndAmulayiSoundness.lean",
            "tools/proofgate_g58_erdos714_n16_20_and_amulayi_verifier.py",
            "tests/test_proofgate_g58_erdos714_n16_20_and_amulayi.py",
        ]:
            p = Path(rel)
            if p.exists():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
