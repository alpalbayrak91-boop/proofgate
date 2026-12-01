# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate G97 v1.0.0 (LeanSafeHRC + Bowerbird + Exp-Eval + AST Vendi)."""

from __future__ import annotations

import json
import unittest

from proofgate.g97_leansafehrc_bowerbird_expeval_vendi_gate import (
    ExpEvalItem,
    SafetyObservation,
    TrajectoryStep,
    audit_bowerbird_trajectory,
    audit_expeval_vendi,
    audit_leansafehrc_monitor,
    compute_ensemble_bps,
    evaluate_risk_level,
    export_g97_sarif,
    run_self_benchmark,
    select_canonical_action,
)


DIVERSE_SNIPPETS = [
    "def f(x):\n    return x + 1\n",
    "class Box:\n    def __init__(self, v):\n        self.v = v\n",
    "import math\nfor i in range(10):\n    if i % 2 == 0:\n        y = math.sqrt(i)\n",
    "try:\n    d = {k: v for k, v in [(1, 2), (3, 4)]}\nexcept KeyError as err:\n    raise ValueError(str(err))\n",
    "async def fetch(xs):\n    return [z * 2 for z in xs if z > 0]\n",
]


class TestProofGateG97(unittest.TestCase):
    def test_01_leansafehrc_canonical_policy_clean(self) -> None:
        rep = audit_leansafehrc_monitor([
            SafetyObservation("s0", 0, 0, 0, False, "continue"),
            SafetyObservation("s1", 1, 0, 0, False, "throttle"),
            SafetyObservation("s2", 0, 2, 0, False, "hold"),
            SafetyObservation("s3", 0, 0, 3, False, "emergency_stop"),
            SafetyObservation("s4", 0, 0, 0, True, "emergency_stop"),
        ])
        self.assertTrue(rep.passed)
        self.assertEqual(rep.canonical_actions["s4"], "emergency_stop")

    def test_02_leansafehrc_rejects_unsafe_continuation(self) -> None:
        rep = audit_leansafehrc_monitor([
            SafetyObservation("bad_high", 2, 0, 0, False, "continue"),
        ])
        self.assertFalse(rep.passed)
        rule_ids = {f["rule_id"] for f in rep.findings}
        self.assertIn("PG97-R1-UNSAFE-CONTINUATION", rule_ids)
        self.assertIn("PG97-R1-POLICY-DEVIATION", rule_ids)

    def test_03_leansafehrc_rejects_non_minimal_intervention(self) -> None:
        rep = audit_leansafehrc_monitor([
            SafetyObservation("over_stop", 0, 0, 0, False, "emergency_stop"),
        ])
        self.assertFalse(rep.passed)
        rule_ids = {f["rule_id"] for f in rep.findings}
        self.assertIn("PG97-R1-NON-MINIMAL-INTERVENTION", rule_ids)

    def test_04_leansafehrc_rejects_bool_injection(self) -> None:
        with self.assertRaises(ValueError):
            evaluate_risk_level(True, 0, 0, False)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            select_canonical_action("low", 1)  # type: ignore[arg-type]

    def test_05_bowerbird_clean_strict_improvement(self) -> None:
        rep = audit_bowerbird_trajectory(
            [
                TrajectoryStep(0, ("c1",), 1, 100),
                TrajectoryStep(1, ("c1", "c2"), 1, 150),
            ],
            incumbent_val_bps=7000,
            candidate_val_bps=8200,
            turn_budget=3,
            token_budget=500,
        )
        self.assertTrue(rep.passed)
        self.assertTrue(rep.playbook_retained)
        self.assertEqual(rep.unrecovered_regressions, ())
        self.assertEqual(rep.total_step_reward, 198)

    def test_06_bowerbird_rejects_unrecovered_regression(self) -> None:
        rep = audit_bowerbird_trajectory(
            [
                TrajectoryStep(0, ("c1", "c2"), 1, 100),
                TrajectoryStep(1, ("c1", "c3"), 1, 100),
            ],
            incumbent_val_bps=7000,
            candidate_val_bps=8500,
            turn_budget=5,
            token_budget=500,
        )
        self.assertFalse(rep.passed)
        self.assertFalse(rep.playbook_retained)
        self.assertEqual(rep.unrecovered_regressions, ("c2",))
        self.assertIn("PG97-R2-UNRECOVERED-REGRESSION", {f["rule_id"] for f in rep.findings})

    def test_07_bowerbird_rejects_non_improvement_and_budget(self) -> None:
        rep = audit_bowerbird_trajectory(
            [TrajectoryStep(0, ("c1",), 4, 600)],
            incumbent_val_bps=8000,
            candidate_val_bps=8000,
            turn_budget=3,
            token_budget=500,
        )
        self.assertFalse(rep.passed)
        rids = {f["rule_id"] for f in rep.findings}
        self.assertIn("PG97-R2-BUDGET-EXCEEDED", rids)
        self.assertIn("PG97-R2-PLAYBOOK-NON-IMPROVEMENT", rids)

    def test_08_expeval_ensemble_bounds_and_clean_vendi(self) -> None:
        self.assertEqual(compute_ensemble_bps(7000, 9000, 0), 7000)
        self.assertEqual(compute_ensemble_bps(7000, 9000, 10000), 9000)
        self.assertEqual(compute_ensemble_bps(7000, 9000, 5000), 8000)
        rep = audit_expeval_vendi(
            [
                ExpEvalItem("e1", 8200, ("a", "b"), ("a", "b"), False),
                ExpEvalItem("e2", 7000, ("a", "b"), ("a", "b"), True, 9000, 5000),
            ],
            DIVERSE_SNIPPETS,
            query_budget=1,
            min_vendi=2.50,
        )
        self.assertTrue(rep.passed)
        self.assertGreaterEqual(rep.vendi_score, 2.50)
        self.assertEqual(rep.item_ensemble_bps["e2"], 8000)

    def test_09_expeval_rejects_low_evidence_budget_and_vendi_collapse(self) -> None:
        clones = ["def f(x):\n    return x + 1\n"] * 4
        rep = audit_expeval_vendi(
            [
                ExpEvalItem("e1", 9000, ("a", "b", "c", "d"), ("a",), True, 9000, 5000),
                ExpEvalItem("e2", 9000, ("a", "b"), ("a", "b"), True, 9000, 5000),
            ],
            clones,
            query_budget=1,
            min_evidence_bps=8000,
            min_vendi=2.50,
        )
        self.assertFalse(rep.passed)
        rids = {f["rule_id"] for f in rep.findings}
        self.assertIn("PG97-R3-LOW-EVIDENCE-COVERAGE", rids)
        self.assertIn("PG97-R3-QUERY-BUDGET-EXCEEDED", rids)
        self.assertIn("PG97-R3-VENDI-COLLAPSE", rids)

    def test_10_sarif_and_rfc6962_zero_chr36(self) -> None:
        bench = run_self_benchmark()
        self.assertTrue(bench["overall_passed"])
        self.assertGreaterEqual(bench["vendi_score"], 2.50)
        self.assertEqual(len(bench["rfc6962_merkle_root"]), 64)
        self.assertNotIn(chr(36), json.dumps(bench))

        s_rep = audit_leansafehrc_monitor([SafetyObservation("bad", 3, 0, 0, False, "continue")])
        b_rep = audit_bowerbird_trajectory(
            [TrajectoryStep(0, ("c1",), 1, 50)],
            incumbent_val_bps=7000,
            candidate_val_bps=8000,
            turn_budget=2,
            token_budget=100,
        )
        e_rep = audit_expeval_vendi(
            [ExpEvalItem("e1", 8500, ("a",), ("a",), False)],
            DIVERSE_SNIPPETS,
            query_budget=1,
        )
        sarif = export_g97_sarif(s_rep, b_rep, e_rep)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertFalse(sarif["runs"][0]["properties"]["overall_passed"])
        self.assertNotIn(chr(36), json.dumps(sarif))


if __name__ == "__main__":
    unittest.main()
