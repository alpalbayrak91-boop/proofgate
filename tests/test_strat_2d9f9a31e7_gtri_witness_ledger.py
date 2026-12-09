# SPDX-License-Identifier: MIT
import json
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestStrat2d9f9a31e7GtriWitnessLedger(unittest.TestCase):
    def test_witness_ledger_integrity(self):
        p = ROOT / "results" / "strat_2d9f9a31e7_gtri_shannon_ramsey_lean_witnesses.json"
        self.assertTrue(p.exists())
        d = json.loads(p.read_text(encoding="utf-8"))
        self.assertEqual(d["package_code"], "STRAT-2D9F9A31E7")
        self.assertEqual(d["currency"], "USD")
        self.assertEqual(d["spent_usd"], 0.0)
        lv = d["lean_verification"]
        self.assertEqual(lv["exit_code"], 0)
        self.assertEqual(lv["sorry_count"], 0)
        self.assertEqual(lv["decide_count"], 0)
        self.assertEqual(len(lv["theorems_verified"]), 6)
        self.assertEqual(lv["axioms"], ["propext", "Classical.choice", "Quot.sound"])
        c = d["n8_connected_census"]
        self.assertEqual(c["total_connected_graphs"], 11117)
        self.assertEqual(c["H2_gt_H1"], 263)
        self.assertEqual(c["H2_gt_H0"], 0)
        f3 = c["fifo3_on_263_H2_gt_H1"]
        self.assertEqual(f3["H3_gt_H2_rise"] + f3["H3_eq_H2_plateau"] + f3["H3_lt_H2_drop"], 263)


if __name__ == "__main__":
    unittest.main()
