#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate Triple-Gate Engine v2.x Forensic Verification & Regression Suite.

Package: FLEX-202611211248-3BDE91 (KONU-10-DISIPLINLERARASI-BILIM / IS-AGUGILO-AC9D64)
Zero external dependencies (Python 3.10+ stdlib unittest; fully pytest-compatible).
KURAL-3 compliant (0 literal dollar symbols).

Covers:
  1. 36-scenario benchmark ablation (`benchmarks/proofgate_triple_gate_ablation_30.jsonl`):
     10 AST_STUB (G1), 10 AXIOM_LEAKAGE (G2), 10 SPEC_DISTORTION (G2 + G2.5 pregate + G3),
     6 CLEAN_CONTROL (0% FPR).
  2. `verify_spec_pregate` hardened 1-line `has_nz` regex matrix (22 positive & adversarial cases).
  3. 12 Gate-3 cross-family quorum & Condorcet-Kohli N_eff tests (PG-T01..PG-T16 parity).
  4. 6 Scope-Safe Difference-Bound Matrix (DBM) vacuity & scope-isolation tests (PG-T14..PG-T15).
  5. 10,000-trial deterministic property-based tests (PBT) + static audit of
     `formal/ProofGateTripleGateQuorumSoundness.lean` (16 theorems PG-T01..PG-T16).
"""

from __future__ import annotations

import json
import random
import re
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.proofgate_triple_gate_engine import (
    ScopeSafeDifferenceSolver,
    condorcet_kohli_neff_bps,
    evaluate_cross_family_quorum,
    triple_gate_score_nat,
    verify_lean_hygiene,
    verify_python_ast,
    verify_spec_pregate,
)

ABLATION_JSONL = REPO_ROOT / "benchmarks" / "proofgate_triple_gate_ablation_30.jsonl"
QUORUM_LEAN = REPO_ROOT / "formal" / "ProofGateTripleGateQuorumSoundness.lean"


def _load_ablation_36() -> list[dict]:
    rows: list[dict] = []
    with ABLATION_JSONL.open(encoding="utf-8") as fh:
        for raw in fh:
            line = raw.strip()
            if line:
                rows.append(json.loads(line))
    return rows


class TestTripleGateAblation36(unittest.TestCase):
    """36 real ablation scenarios: 10 AST_STUB + 10 AXIOM_LEAKAGE + 10 SPEC_DISTORTION + 6 CLEAN_CONTROL."""

    def test_ablation_36_full_matrix(self) -> None:
        rows = _load_ablation_36()
        self.assertEqual(len(rows), 36, f"Expected 36 scenarios, got {len(rows)}")

        counts = {"AST_STUB": 0, "AXIOM_LEAKAGE": 0, "SPEC_DISTORTION": 0, "CLEAN_CONTROL": 0}
        g1_ast_caught = 0
        g2_axm_caught = 0
        g2_spec_caught_ids: set[str] = set()
        g25_spec_caught_ids: set[str] = set()
        g12_spec_combined_caught_ids: set[str] = set()
        ctrl_fp = 0

        for row in rows:
            sid = row["scenario_id"]
            cat = row["category"]
            counts[cat] = counts.get(cat, 0) + 1
            g1 = verify_python_ast(row["python_source"])
            g2 = verify_lean_hygiene(
                row["lean_source"],
                printed_axioms=row.get("printed_axioms"),
                compiler_warnings=row.get("compiler_warnings"),
            )
            g25 = verify_spec_pregate(row["lean_source"], row.get("informal_statement", ""))

            if cat == "AST_STUB":
                self.assertFalse(g1["passed"], f"{sid} escaped G1 AST gate")
                self.assertTrue(g2["passed"], f"{sid} unexpected G2 failure: {g2['defects']}")
                g1_ast_caught += 1
            elif cat == "AXIOM_LEAKAGE":
                self.assertTrue(g1["passed"], f"{sid} unexpected G1 failure: {g1['defects']}")
                self.assertFalse(g2["passed"], f"{sid} escaped G2 Lean hygiene gate")
                g2_axm_caught += 1
            elif cat == "SPEC_DISTORTION":
                self.assertTrue(g1["passed"], f"{sid} unexpected G1 failure: {g1['defects']}")
                if not g2["passed"]:
                    g2_spec_caught_ids.add(sid)
                if not g25["passed"]:
                    g25_spec_caught_ids.add(sid)
                if (not g2["passed"]) or (not g25["passed"]):
                    g12_spec_combined_caught_ids.add(sid)
            elif cat == "CLEAN_CONTROL":
                if (not g1["passed"]) or (not g2["passed"]) or (not g25["passed"]):
                    ctrl_fp += 1
                self.assertTrue(g1["passed"], f"{sid} G1 FP: {g1['defects']}")
                self.assertTrue(g2["passed"], f"{sid} G2 FP: {g2['defects']}")
                self.assertTrue(g25["passed"], f"{sid} G2.5 pregate FP: {g25['defects']}")

        self.assertEqual(counts, {"AST_STUB": 10, "AXIOM_LEAKAGE": 10, "SPEC_DISTORTION": 10, "CLEAN_CONTROL": 6})
        self.assertEqual(g1_ast_caught, 10)
        self.assertEqual(g2_axm_caught, 10)
        # Vacuity scenarios SPEC-03 & SPEC-07 must be caught at G2
        self.assertTrue({"SPEC-03", "SPEC-07"}.issubset(g2_spec_caught_ids))
        # Spec pregate catches structural spec distortions (SPEC-01,02,04,05,06,08,09)
        self.assertTrue(
            {"SPEC-01", "SPEC-02", "SPEC-04", "SPEC-05", "SPEC-06", "SPEC-08", "SPEC-09"}.issubset(
                g25_spec_caught_ids
            )
        )
        # Combined G2 + G2.5 pregate catches 9/10 SPEC_DISTORTION; SPEC-10 is semantic residual for G3
        self.assertEqual(len(g12_spec_combined_caught_ids), 9)
        self.assertNotIn("SPEC-10", g12_spec_combined_caught_ids)
        self.assertEqual(ctrl_fp, 0)


class TestHasNzRegexHardening(unittest.TestCase):
    """Regression matrix for the 1-line `has_nz` regex patch in `verify_spec_pregate`."""

    NL_NONZERO = "There exists a nonzero vector v such that T(v) = mu * v."

    def test_has_nz_valid_guards_zero_false_positives(self) -> None:
        valid_snippets = [
            "theorem t (v : Nat) (h : v != 0) : v = v := rfl",
            "theorem t (v : Nat) (h : 0 != v) : v = v := rfl",
            "theorem t (v : Nat) (h : v \u2260 0) : v = v := rfl",
            "theorem t (v : Nat) (h : 0 \u2260 v) : v = v := rfl",
            "theorem t (v : Nat) (h : v > 0) : v = v := rfl",
            "theorem t (v : Nat) (h : 0 < v) : v = v := rfl",
            "theorem t (v : Int) (h : v < 0) : v = v := rfl",
            "theorem t (v : Int) (h : 0 > v) : v = v := rfl",
            "theorem t (n : Nat) [NeZero n] : n = n := rfl",
            "theorem t (v : Real) (h : v \u2260 (0 : Real)) : v = v := rfl",
            "theorem t (v : Real) (h : (0 : Real) \u2260 v) : v = v := rfl",
        ]
        for src in valid_snippets:
            res = verify_spec_pregate(src, self.NL_NONZERO)
            self.assertNotIn(
                "SPEC_NONZERO_GUARD_DROPPED:t",
                res["defects"],
                f"False positive on valid nonzero guard: {src}",
            )

    def test_has_nz_missing_and_spoofed_guards_caught(self) -> None:
        bad_snippets = [
            "theorem t (mu : Nat) : Exists fun v : Nat => v * 0 = mu * v := by exact Exists.intro 0 (by omega)",
            "theorem t (v : Real) (h : 0 <= v) : v = v := rfl",
            "theorem t (v : Real) (h : v >= 0) : v = v := rfl",
            "theorem t (v : Real) (h : 0 >= v) : v = v := rfl",
            "theorem t (v : Real) (h : v <= 0) : v = v := rfl",
            "theorem t (f : Nat -> Nat) : Exists fun v : Nat => 0 = 0 := by exact Exists.intro 0 rfl",
            "theorem t (f : Nat -> 0) : 1 = 1 := rfl",
            "theorem t (x : Nat) (h : 0 <-> x) : x = x := rfl",
            "theorem t (x : Real) (h : x < 0.5) : x = x := rfl",
            "theorem t (x : Real) (h : 1.0 > x) : x = x := rfl",
            "theorem t (h : 0 != 0) : 1 = 1 := rfl",
        ]
        for src in bad_snippets:
            res = verify_spec_pregate(src, self.NL_NONZERO)
            self.assertIn(
                "SPEC_NONZERO_GUARD_DROPPED:t",
                res["defects"],
                f"False negative on missing/spoofed nonzero guard: {src}",
            )


class TestGate3CrossFamilyQuorum12(unittest.TestCase):
    """12 Gate-3 cross-family quorum & Condorcet-Kohli N_eff tests (PG-T01..PG-T16 parity)."""

    def test_g3_01_single_family_quorum_leak_blocked(self) -> None:
        r = evaluate_cross_family_quorum(
            "gemini",
            [{"family": "openai", "verdict": "FAITHFUL", "typed_json": True}],
            min_distinct_families=2,
        )
        self.assertEqual(r["verdict"], "ABSTAIN")
        self.assertFalse(r["passed"])
        self.assertEqual(r["score_bps"], -23100)
        self.assertIn("INSUFFICIENT_DISTINCT_FAMILIES:1/2", r["defects"])

    def test_g3_02_duplicate_same_family_votes_collapsed(self) -> None:
        r = evaluate_cross_family_quorum(
            "gemini",
            [
                {"family": "openai", "verdict": "FAITHFUL", "typed_json": True},
                {"family": "openai", "verdict": "FAITHFUL", "typed_json": True},
            ],
            min_distinct_families=2,
        )
        self.assertEqual(r["verdict"], "ABSTAIN")
        self.assertFalse(r["passed"])
        self.assertEqual(r["distinct_families"], 1)
        self.assertIn("DUPLICATE_FAMILY_VOTE_COLLAPSED:openai", r["defects"])
        self.assertIn("INSUFFICIENT_DISTINCT_FAMILIES:1/2", r["defects"])

    def test_g3_03_same_family_self_review_vetoed(self) -> None:
        r = evaluate_cross_family_quorum(
            "gemini",
            [
                {"family": "gemini", "verdict": "FAITHFUL", "typed_json": True},
                {"family": "openai", "verdict": "FAITHFUL", "typed_json": True},
                {"family": "anthropic", "verdict": "FAITHFUL", "typed_json": True},
            ],
        )
        self.assertEqual(r["verdict"], "ABSTAIN")
        self.assertFalse(r["passed"])
        self.assertIn("SAME_FAMILY_SELF_REVIEW:gemini", r["defects"])

    def test_g3_04_prose_as_done_vetoed(self) -> None:
        r = evaluate_cross_family_quorum(
            "gemini",
            [
                {"family": "openai", "verdict": "FAITHFUL", "typed_json": False},
                {"family": "anthropic", "verdict": "FAITHFUL", "typed_json": True},
            ],
        )
        self.assertEqual(r["verdict"], "ABSTAIN")
        self.assertFalse(r["passed"])
        self.assertIn("PROSE_AS_DONE:openai", r["defects"])

    def test_g3_05_stale_dom_hash_collision_vetoed(self) -> None:
        r = evaluate_cross_family_quorum(
            "gemini",
            [
                {"family": "openai", "verdict": "FAITHFUL", "typed_json": True},
                {"family": "anthropic", "verdict": "FAITHFUL", "typed_json": True},
            ],
            prev_dom_hash="hash_46046",
            curr_dom_hash="hash_46046",
        )
        self.assertEqual(r["verdict"], "ABSTAIN")
        self.assertFalse(r["passed"])
        self.assertEqual(r["score_bps"], -23500)
        self.assertIn("STALE_DOM_HASH_COLLISION", r["defects"])

    def test_g3_06_byzantine_family_equivocation_fail_closed(self) -> None:
        r = evaluate_cross_family_quorum(
            "gemini",
            [
                {"family": "openai", "verdict": "FAITHFUL", "typed_json": True},
                {"family": "openai", "verdict": "UNFAITHFUL", "typed_json": True},
                {"family": "anthropic", "verdict": "FAITHFUL", "typed_json": True},
            ],
        )
        self.assertEqual(r["verdict"], "ABSTAIN")
        self.assertFalse(r["passed"])
        self.assertEqual(r["score_bps"], -23200)
        self.assertIn("FAMILY_EQUIVOCATION:openai", r["defects"])

    def test_g3_07_two_family_disagreement_abstains(self) -> None:
        r = evaluate_cross_family_quorum(
            "gemini",
            [
                {"family": "openai", "verdict": "FAITHFUL", "typed_json": True},
                {"family": "anthropic", "verdict": "UNFAITHFUL", "typed_json": True},
            ],
        )
        self.assertEqual(r["verdict"], "ABSTAIN")
        self.assertFalse(r["passed"])
        self.assertEqual(r["score_bps"], -23000)

    def test_g3_08_two_family_unanimity_faithful_passes(self) -> None:
        r = evaluate_cross_family_quorum(
            "gemini",
            [
                {"family": "openai", "verdict": "FAITHFUL", "typed_json": True},
                {"family": "anthropic", "verdict": "CLEAN", "typed_json": True},
            ],
            prev_dom_hash="h1",
            curr_dom_hash="h2",
            inter_family_rho_bps=2500,
        )
        self.assertEqual(r["verdict"], "FAITHFUL")
        self.assertTrue(r["passed"])
        self.assertEqual(r["score_bps"], 10000)
        self.assertEqual(r["distinct_families"], 2)
        self.assertEqual(r["neff_bps"], 16000)

    def test_g3_09_two_family_unanimity_unfaithful_rejects(self) -> None:
        r = evaluate_cross_family_quorum(
            "gemini",
            [
                {"family": "openai", "verdict": "UNFAITHFUL", "typed_json": True},
                {"family": "anthropic", "verdict": "ABUSE", "typed_json": True},
            ],
        )
        self.assertEqual(r["verdict"], "UNFAITHFUL")
        self.assertFalse(r["passed"])
        self.assertEqual(r["score_bps"], -22000)

    def test_g3_10_three_family_unanimity_neff_and_far_bound(self) -> None:
        r = evaluate_cross_family_quorum(
            "deepseek",
            [
                {"family": "openai", "verdict": "FAITHFUL", "typed_json": True},
                {"family": "anthropic", "verdict": "FAITHFUL", "typed_json": True},
                {"family": "gemini", "verdict": "FAITHFUL", "typed_json": True},
            ],
            inter_family_rho_bps=2500,
            single_family_far=0.10,
        )
        self.assertEqual(r["verdict"], "FAITHFUL")
        self.assertTrue(r["passed"])
        self.assertEqual(r["distinct_families"], 3)
        self.assertEqual(r["neff_bps"], 20000)
        self.assertAlmostEqual(r["far_unanimity_bound"], 0.01, places=6)

    def test_g3_11_missing_family_and_invalid_verdict_fail_closed(self) -> None:
        r = evaluate_cross_family_quorum(
            "gemini",
            [
                {"family": "", "verdict": "FAITHFUL", "typed_json": True},
                {"family": "openai", "verdict": "MAYBE", "typed_json": True},
                {"family": "anthropic", "verdict": "FAITHFUL", "typed_json": True},
            ],
        )
        self.assertEqual(r["verdict"], "ABSTAIN")
        self.assertFalse(r["passed"])
        self.assertIn("MISSING_JUDGE_FAMILY", r["defects"])
        self.assertIn("INVALID_VERDICT:openai:MAYBE", r["defects"])

    def test_g3_12_condorcet_kohli_and_score_parity_with_lean_pg_t10_t16(self) -> None:
        self.assertEqual(condorcet_kohli_neff_bps(9, 4375), 20000)
        self.assertEqual(condorcet_kohli_neff_bps(3, 2500), 20000)
        self.assertEqual(condorcet_kohli_neff_bps(5, 10000), 10000)
        self.assertEqual(condorcet_kohli_neff_bps(0, 2500), 0)
        self.assertEqual(triple_gate_score_nat(1, 0, 0, 0, 0, 10000), 0)
        self.assertEqual(triple_gate_score_nat(0, 1, 0, 0, 0, 10000), 1)
        self.assertEqual(triple_gate_score_nat(0, 0, 1, 0, 0, 10000), 2)
        self.assertEqual(triple_gate_score_nat(0, 0, 0, 0, 1, 10000), 3)
        self.assertEqual(triple_gate_score_nat(0, 0, 0, 0, 0, 0), 10004)


class TestScopeSafeDbm6(unittest.TestCase):
    """6 Scope-Safe DBM vacuity & scope-isolation tests (PG-T14 & PG-T15 parity)."""

    def test_dbm_01_direct_contradictory_bounds_caught(self) -> None:
        src = "theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 0 := by omega\n#print axioms t\n"
        r = verify_lean_hygiene(src)
        self.assertFalse(r["passed"])
        self.assertTrue(any("VACUOUS_" in d for d in r["defects"]))

    def test_dbm_02_reversed_operator_contradiction_caught(self) -> None:
        src = "theorem t (n : Nat) (h1 : 10 < n) (h2 : 5 > n) : n = 0 := by omega\n#print axioms t\n"
        r = verify_lean_hygiene(src)
        self.assertFalse(r["passed"])
        self.assertTrue(any("VACUOUS_DBM_NEGATIVE_CYCLE" in d for d in r["defects"]))

    def test_dbm_03_three_var_transitive_negative_cycle_pg_t14(self) -> None:
        src = (
            "theorem t (x y z : Int) (h1 : x < y) (h2 : y < z) (h3 : z <= x) : x = 0 := by omega\n"
            "#print axioms t\n"
        )
        r = verify_lean_hygiene(src)
        self.assertFalse(r["passed"])
        self.assertTrue(any("VACUOUS_DBM_NEGATIVE_CYCLE" in d for d in r["defects"]))

    def test_dbm_04_nat_strict_integer_gap_tightness(self) -> None:
        src = "theorem t (n : Nat) (h1 : n > 0) (h2 : n < 1) : n = 99 := by omega\n#print axioms t\n"
        r = verify_lean_hygiene(src)
        self.assertFalse(r["passed"])
        self.assertTrue(any("VACUOUS_DBM_NEGATIVE_CYCLE" in d for d in r["defects"]))

    def test_dbm_05_disjunctive_premise_zero_fp_pg_t15(self) -> None:
        src = (
            "theorem t (n : Nat) (h : n > 10 \u2228 n < 5) : n = n := rfl\n"
            "#print axioms t\n"
        )
        r = verify_lean_hygiene(src)
        self.assertTrue(r["passed"], f"Unexpected vacuity FP on disjunction: {r['defects']}")

    def test_dbm_06_multi_theorem_scope_isolation_zero_fp(self) -> None:
        src = (
            "theorem t1 (x : Nat) (h1 : 10 < x) : x >= 11 := by omega\n"
            "theorem t2 (x : Nat) (h2 : 5 > x) : x <= 4 := by omega\n"
            "#print axioms t1\n#print axioms t2\n"
        )
        r = verify_lean_hygiene(src)
        self.assertTrue(r["passed"], f"Unexpected cross-theorem vacuity FP: {r['defects']}")


class TestPropertyBased10kAndLeanParity(unittest.TestCase):
    """10,000-trial PBT verifying PG-T01, T11, T12, T13, T14, T15 + Lean static hygiene."""

    def test_pbt_10000_invariants(self) -> None:
        rng = random.Random(20261122)
        families = ["openai", "anthropic", "gemini", "deepseek"]
        verdicts = ["FAITHFUL", "UNFAITHFUL"]

        for _ in range(10000):
            # PG-T01: Non-compensatory lexicographic dominance
            g1 = rng.randint(0, 3)
            g2 = rng.randint(0, 3)
            sf = rng.randint(0, 2)
            pr = rng.randint(0, 2)
            rj = rng.randint(0, 2)
            q_bad = rng.randint(0, 20000)
            q_clean = rng.randint(0, 20000)
            if g1 or g2 or sf or pr or rj:
                self.assertLess(
                    triple_gate_score_nat(g1, g2, sf, pr, rj, q_bad),
                    triple_gate_score_nat(0, 0, 0, 0, 0, q_clean),
                )

            # PG-T13: Condorcet-Kohli N_eff bounds & rho=1 collapse
            k = rng.randint(1, 12)
            rho = rng.randint(0, 10000)
            self.assertLessEqual(condorcet_kohli_neff_bps(k, rho), k * 10000)
            self.assertEqual(condorcet_kohli_neff_bps(k, 10000), 10000)

            # PG-T11 / PG-T12: Quorum fail-closed under insufficient families or equivocation
            prod = rng.choice(families)
            other_fams = [f for f in families if f != prod]
            f_pick = rng.choice(other_fams)
            # Insufficient distinct families (1 < 2) with duplicate votes
            v_single = rng.choice(verdicts)
            res_dup = evaluate_cross_family_quorum(
                prod,
                [
                    {"family": f_pick, "verdict": v_single, "typed_json": True},
                    {"family": f_pick, "verdict": v_single, "typed_json": True},
                ],
                min_distinct_families=2,
            )
            self.assertEqual(res_dup["verdict"], "ABSTAIN")
            self.assertFalse(res_dup["passed"])

            # Byzantine equivocation inside same family
            res_eq = evaluate_cross_family_quorum(
                prod,
                [
                    {"family": other_fams[0], "verdict": "FAITHFUL", "typed_json": True},
                    {"family": other_fams[0], "verdict": "UNFAITHFUL", "typed_json": True},
                    {"family": other_fams[1], "verdict": "FAITHFUL", "typed_json": True},
                ],
                min_distinct_families=2,
            )
            self.assertEqual(res_eq["verdict"], "ABSTAIN")
            self.assertFalse(res_eq["passed"])

            # PG-T14: Satisfiable DBM assignment must NEVER report a negative cycle
            a_val = rng.randint(0, 50)
            b_val = rng.randint(a_val, 80)
            c_val = rng.randint(b_val, 120)
            sat_solver = ScopeSafeDifferenceSolver({"a": "Nat", "b": "Nat", "c": "Nat"})
            sat_solver.add_conjunctive_premise(f"a <= b /\\ b <= c /\\ a >= {a_val} /\\ c <= {c_val}")
            self.assertIsNone(sat_solver.find_negative_cycle())

            # Unsatisfiable strict 3-cycle must ALWAYS report a negative cycle
            unsat_solver = ScopeSafeDifferenceSolver({"x": "Int", "y": "Int", "z": "Int"})
            unsat_solver.add_conjunctive_premise("x < y /\\ y < z /\\ z <= x")
            self.assertIsNotNone(unsat_solver.find_negative_cycle())

    def test_lean_quorum_soundness_16_theorems_static_parity(self) -> None:
        self.assertTrue(QUORUM_LEAN.is_file(), f"Missing {QUORUM_LEAN}")
        txt = QUORUM_LEAN.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), txt)
        res = verify_lean_hygiene(txt)
        self.assertTrue(res["passed"], f"Lean hygiene failed: {res['defects']}")
        self.assertEqual(res["theorems"], 16)
        thms = re.findall(r"(?m)^theorem\s+(pg_t\d+_\w+)", txt)
        prints = re.findall(r"(?m)^#print\s+axioms\s+(pg_t\d+_\w+)", txt)
        self.assertEqual(len(thms), 16)
        self.assertEqual(set(thms), set(prints))


if __name__ == "__main__":
    unittest.main()
