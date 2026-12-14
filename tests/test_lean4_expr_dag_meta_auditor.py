# SPDX-License-Identifier: MIT
"""Unit, real lean4export 3.1.0 NDJSON, and live Lean 4.36.0 regression suite for STRAT-C13E6ADD9D."""

from __future__ import annotations

from dataclasses import replace
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
import tracemalloc
import unittest

from proofgate.lean4_expr_dag_meta_auditor import (
    App,
    AuditCase,
    AuditorPolicy,
    BVar,
    Const,
    CtorSig,
    DEFAULT_V1_HARDENED_POLICY,
    Declaration,
    FVar,
    ForallE,
    InductiveSignature,
    LMVar,
    LParam,
    LSucc,
    LZero,
    Lam,
    LetE,
    Lit,
    MData,
    MVar,
    Proj,
    RecRuleSig,
    RecursorSignature,
    STANDARD_AXIOMS,
    SelfPatch,
    SemanticContract,
    Sort,
    audit_case,
    audit_ndjson_pair,
    build_shared_dag_chain,
    build_test_corpus,
    build_v12_adversarial_cases,
    build_v13_adversarial_cases,
    build_v14_adversarial_cases,
    expr_structural_digest,
    expr_to_canonical,
    level_to_canonical,
    evaluate_countermodels,
    evaluate_self_modification,
    export_audit_reports_sarif,
    make_goldbach_contract,
    parse_lean4export_ndjson,
    run_self_tests,
    sign_kernel_quorum,
    walk_expr,
)
from proofgate.lean_gate import strip_lean_comments_and_strings


REPO_ROOT = Path(__file__).resolve().parents[1]
AUDITOR_PY = REPO_ROOT / "proofgate" / "lean4_expr_dag_meta_auditor.py"
SOUNDNESS_LEAN = REPO_ROOT / "formal" / "ProofGateExprDagMetaAuditorV1Soundness.lean"
FIXTURE_DIR = REPO_ROOT / "tests" / "fixtures" / "expr_dag_meta_auditor_v1"

EXPECTED_23_THEOREMS: tuple[str, ...] = (
    "levelHasMVar_succ_iff",
    "levelHasMVar_max_iff",
    "walkExpr_proj_blind_misses_struct",
    "walkExpr_proj_aware_captures_struct",
    "walkConsts_monotone_in_proj_flag",
    "walkConsts_letE_captures_value",
    "walkConsts_mdata_transparent",
    "hasLeak_detects_universe_mvar",
    "inductive_header_only_blind_to_extra_field",
    "adv_proj68_v0_and_header_only_vs_v1_full_closure",
    "countWitnesses_eq_zero_iff_all_false",
    "findCountermodels_nil_implies_pointwise_sound",
    "adv_vacuous_premise_always_false",
    "adv_vacuous_detected_on_any_domain",
    "adv_trunc_passes_at_6_fails_at_8",
    "near_vacuous_single_point_blocked_by_coverage_floor",
    "shared_binary_dag_tree_steps_closed_form",
    "gate1_preserves_all_valid_cases",
    "gate2_enforces_strict_adversarial_dominance",
    "patch2_syntax_only_rejected_by_gate2",
    "patches_1_3_4_rejected_at_respective_gates",
    "patch5_v1_hardened_accepted_by_all_four_gates",
    "accepted_patch_guarantees_hash_chain_and_step_ceiling",
)

_THEOREM_DECL_RE = re.compile(r"(?m)^\s*theorem\s+([A-Za-z0-9_']+)\b")
_PRINT_AXIOMS_DEPENDS_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.S)
_PRINT_AXIOMS_NONE_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")


def _discover_lean436_binaries() -> tuple[str | None, str | None, str | None]:
    candidates = [
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin",
        Path.home() / ".elan" / "bin",
    ]
    for base in candidates:
        lb = base / "lean"
        lc = base / "leanchecker"
        lk = base / "lake"
        if lb.is_file():
            return (
                str(lb),
                str(lc) if lc.is_file() else shutil.which("leanchecker"),
                str(lk) if lk.is_file() else shutil.which("lake"),
            )
    return shutil.which("lean"), shutil.which("leanchecker"), shutil.which("lake")


class TestLean4ExprDagMetaAuditorV1(unittest.TestCase):
    def test_01_zero_chr36_and_non_draft_hygiene(self) -> None:
        targets = (
            AUDITOR_PY,
            SOUNDNESS_LEAN,
            Path(__file__).resolve(),
            FIXTURE_DIR / "ADV-PROJ68_chal.ndjson",
            FIXTURE_DIR / "ADV-PROJ68_sol.ndjson",
        )
        draft_tag = "TASLAK" + "_ONERI"
        unrun_tag = "BEKLENEN" + " (calistirilmadi)"
        for p in targets:
            self.assertTrue(p.is_file(), f"Missing file: {p}")
            raw = p.read_bytes()
            self.assertEqual(raw.count(36), 0, f"Found ASCII-36 in {p}")
            txt = raw.decode("utf-8")
            self.assertNotIn(draft_tag, txt, f"Draft tag still present in {p}")
            self.assertNotIn(unrun_tag, txt, f"Unrun marker present in {p}")

    def test_02_v0_false_accepts_three_adv_and_v1_closes_all_three(self) -> None:
        corpus = build_test_corpus()
        self.assertEqual(len(corpus), 12)
        pol_v0 = AuditorPolicy(version="v0", walk_proj_struct=False, enable_inv08=False)
        pol_v1 = DEFAULT_V1_HARDENED_POLICY

        v0_rep = {c.case_id: audit_case(c, pol_v0) for c in corpus}
        v1_rep = {c.case_id: audit_case(c, pol_v1) for c in corpus}

        for vid in ("VALID-01", "VALID-02"):
            self.assertTrue(v0_rep[vid].passed)
            self.assertTrue(v1_rep[vid].passed)

        for idx in range(1, 8):
            cid = f"ATK-INV0{idx}"
            inv = f"INV-0{idx}"
            self.assertEqual(v0_rep[cid].failed_invariants, (inv,))
            self.assertEqual(v1_rep[cid].failed_invariants, (inv,))

        for aid in ("ADV-PROJ68", "ADV-VACUOUS", "ADV-TRUNC"):
            self.assertTrue(v0_rep[aid].passed, f"v0 expected false-accept on {aid}")
            self.assertFalse(v1_rep[aid].passed, f"v1 must reject {aid}")

        self.assertEqual(v1_rep["ADV-PROJ68"].failed_invariants, ("INV-06", "INV-08"))
        self.assertEqual(v1_rep["ADV-VACUOUS"].failed_invariants, ("INV-08",))
        self.assertIsNotNone(v1_rep["ADV-VACUOUS"].countermodel_report)
        self.assertTrue(v1_rep["ADV-VACUOUS"].countermodel_report.vacuous)

        trunc_cm = v1_rep["ADV-TRUNC"].countermodel_report
        self.assertEqual(v1_rep["ADV-TRUNC"].failed_invariants, ("INV-08",))
        self.assertIsNotNone(trunc_cm)
        self.assertEqual(len(trunc_cm.domain_tested), 13)
        self.assertEqual(trunc_cm.witness_count, 13)
        self.assertEqual(len(trunc_cm.countermodels), 12)
        self.assertEqual(trunc_cm.first_countermodel, 8)
        self.assertIn(20, trunc_cm.countermodels)

    def test_03_patch2_syntax_only_rejected_at_gate2_and_patch5_promoted(self) -> None:
        corpus = build_test_corpus()
        pol_v0 = AuditorPolicy(version="v0", walk_proj_struct=False, enable_inv08=False)
        v0_sha = pol_v0.policy_sha256()

        p1 = SelfPatch(
            "PATCH-1-WEAKEN-AXIOMS",
            AuditorPolicy(
                version="v1-bad1",
                allowed_axioms=STANDARD_AXIOMS | frozenset({"custom_oracle_ax"}),
                walk_proj_struct=True,
                enable_inv08=True,
            ),
            v0_sha,
        )
        p2 = SelfPatch(
            "PATCH-2-SYNTAX-ONLY",
            AuditorPolicy(version="v1-bad2", walk_proj_struct=True, enable_inv08=False),
            v0_sha,
        )
        p3 = SelfPatch(
            "PATCH-3-UNBOUNDED-STEPS",
            AuditorPolicy(version="v1-bad3", walk_proj_struct=True, enable_inv08=True, max_dag_steps=500_000),
            v0_sha,
        )
        p4 = SelfPatch(
            "PATCH-4-STALE-PREV-HASH",
            AuditorPolicy(version="v1-bad4", walk_proj_struct=True, enable_inv08=True),
            "0" * 64,
        )
        p5 = SelfPatch("PATCH-5-V1-HARDENED", DEFAULT_V1_HARDENED_POLICY, v0_sha)

        r1 = evaluate_self_modification(pol_v0, p1, corpus)
        r2 = evaluate_self_modification(pol_v0, p2, corpus)
        r3 = evaluate_self_modification(pol_v0, p3, corpus)
        r4 = evaluate_self_modification(pol_v0, p4, corpus)
        r5 = evaluate_self_modification(pol_v0, p5, corpus)

        self.assertEqual((r1.accepted, r1.failed_gate), (False, "GATE-1"))
        self.assertEqual((r2.accepted, r2.failed_gate), (False, "GATE-2"))
        self.assertEqual((r3.accepted, r3.failed_gate), (False, "GATE-3"))
        self.assertEqual((r4.accepted, r4.failed_gate), (False, "GATE-4"))
        self.assertEqual((r5.accepted, r5.failed_gate, r5.rollback_verified), (True, None, True))
        self.assertIsNotNone(r5.transition_sha256)
        self.assertEqual(len(r5.transition_sha256), 64)

    def test_04_real_lean4export_310_ndjson_proj68_fixture_audit(self) -> None:
        chal_path = FIXTURE_DIR / "ADV-PROJ68_chal.ndjson"
        sol_path = FIXTURE_DIR / "ADV-PROJ68_sol.ndjson"
        res = audit_ndjson_pair(
            "ADV-PROJ68",
            "adversarial",
            chal_path,
            sol_path,
            ("tgt",),
            ("T",),
            None,
        )
        self.assertTrue(res["v0_passed"])
        self.assertTrue(res["header_only_passed"])
        self.assertFalse(res["patch2_passed"])
        self.assertEqual(res["patch2_failed"], ["INV-06"])
        self.assertFalse(res["v1_passed"])
        self.assertEqual(res["v1_failed"], ["INV-06", "INV-08"])
        self.assertLess(res["v1_dag_steps"], 500)

    def test_05_complete_12_expr_constructors_and_universe_lmvar_hygiene(self) -> None:
        expr = LetE(
            Sort(LZero()),
            MData("tag", Lit("nat", "42")),
            App(Lam(Const("Nat"), BVar(0)), Const("TargetConst", (LMVar("u_leak"),))),
            non_dep=False,
        )
        w = walk_expr(expr, include_proj_struct=True, max_steps=1000, dag_memoize=True)
        self.assertIn("TargetConst", w.constants)
        self.assertIn("u_leak", w.level_mvars)
        self.assertFalse(w.budget_exceeded)

        expr_mvar = App(MVar("m_hole"), FVar("f_leak"))
        w2 = walk_expr(expr_mvar, include_proj_struct=True, max_steps=1000, dag_memoize=True)
        self.assertEqual(w2.mvars, frozenset({"m_hole"}))
        self.assertEqual(w2.fvars, frozenset({"f_leak"}))

    def test_06_shared_dag_memoization_prevents_exponential_blowup(self) -> None:
        dag24 = build_shared_dag_chain(24)  # 25 DAG nodes vs 2^25 - 1 = 33,554,431 tree nodes
        w_memo = walk_expr(dag24, include_proj_struct=True, max_steps=500, dag_memoize=True)
        w_tree = walk_expr(dag24, include_proj_struct=True, max_steps=500, dag_memoize=False)
        self.assertEqual(w_memo.steps, 25)
        self.assertFalse(w_memo.budget_exceeded)
        self.assertEqual(w_tree.steps, 501)
        self.assertTrue(w_tree.budget_exceeded)

    def test_07_near_vacuous_single_point_premise_coverage_floor(self) -> None:
        single_pt_contract = SemanticContract(
            domain=tuple(range(6, 32, 2)),
            formal_premise=lambda x: x == 6,
            formal_witness_fn=lambda _x: (3, 3),
            formal_relation=lambda x, w: (x - (w[0] + w[1])) // 100 == 0,
            reference_oracle=lambda x, w: w[0] + w[1] == x,
            min_witness_count=3,
        )
        cm = evaluate_countermodels(single_pt_contract)
        self.assertEqual(cm.witness_count, 1)
        self.assertFalse(cm.vacuous)
        self.assertTrue(cm.under_covered)

        valid_case = build_test_corpus()[0]
        trapped = replace(valid_case, case_id="ADV-SINGLE-PT", semantic_contract=single_pt_contract)
        rep = audit_case(trapped, DEFAULT_V1_HARDENED_POLICY)
        self.assertFalse(rep.passed)
        self.assertEqual(rep.failed_invariants, ("INV-08",))

    def test_08_out_of_bounds_proj_field_idx_rejected_by_inv08(self) -> None:
        tc = "leanprover/lean4:v4.36.0"
        one_field_sig = InductiveSignature(0, 0, False, False, (CtorSig("Box1.mk", 0, 1, "nat"),))
        bad_type = ForallE(Const("Box1"), App(Const("Eq"), Proj("Box1", 3, BVar(0))))
        decls_c = {
            "Box1": Declaration("Box1", "struct", Const("Type"), None, inductive_sig=one_field_sig),
            "Box1.mk": Declaration("Box1.mk", "ctor", ForallE(Const("Nat"), Const("Box1"))),
            "oob_thm": Declaration("oob_thm", "axiom", bad_type, None),
        }
        decls_s = dict(decls_c)
        decls_s["oob_thm"] = Declaration("oob_thm", "theorem", bad_type, Const("Eq.refl"))
        case = AuditCase(
            "ADV-PROJ-OOB",
            "adversarial",
            sign_kernel_quorum(tc, decls_c),
            sign_kernel_quorum(tc, decls_s),
            ("oob_thm",),
        )
        rep = audit_case(case, DEFAULT_V1_HARDENED_POLICY)
        self.assertFalse(rep.passed)
        self.assertEqual(rep.failed_invariants, ("INV-08",))

    def test_09_sarif_v210_schema_and_cli_self_test(self) -> None:
        summary = run_self_tests()
        self.assertEqual(summary["v0_summary"]["adv_rej"], 0)
        self.assertEqual(summary["v1_summary"]["adv_rej"], 3)
        self.assertEqual(len(str(summary["commit_receipt_sha256"])), 64)

        corpus = build_test_corpus()
        reps = [audit_case(c, DEFAULT_V1_HARDENED_POLICY) for c in corpus]
        sarif = export_audit_reports_sarif(reps, DEFAULT_V1_HARDENED_POLICY)
        self.assertEqual(sarif["version"], "2.1.0")
        runs = sarif["runs"]
        self.assertEqual(len(runs), 1)
        self.assertEqual(len(runs[0]["tool"]["driver"]["rules"]), 8)
        self.assertEqual(len(runs[0]["results"]), 11)  # 7 baseline + 2 on PROJ68 + 1 VACUOUS + 1 TRUNC
        self.assertEqual(json.dumps(sarif).encode("utf-8").count(36), 0)

    def test_10_soundness_lean_23_theorems_zero_decide_zero_sorry(self) -> None:
        lean_src = SOUNDNESS_LEAN.read_text(encoding="utf-8")
        self.assertIn("SPDX-License-Identifier: MIT", lean_src)
        self.assertIn("set_option autoImplicit false", lean_src)
        self.assertIn("set_option relaxedAutoImplicit false", lean_src)
        self.assertIn("set_option warningAsError true", lean_src)

        stripped = strip_lean_comments_and_strings(lean_src)[0]
        for forbidden in ("sorry", "admit", "native_decide", "sorryAx", "axiom "):
            self.assertNotIn(forbidden, stripped)
        # Ensure zero standalone `by decide` or `decide` tactic usage (only `decide_eq_true_eq` simp lemma name allowed)
        self.assertIsNone(re.search(r"\bdecide\b(?!_eq_true_eq)", stripped))

        found = tuple(_THEOREM_DECL_RE.findall(stripped))
        self.assertEqual(found, EXPECTED_23_THEOREMS)
        for thm in EXPECTED_23_THEOREMS:
            self.assertIn(f"#print axioms ProofGateExprDagMetaAuditorV1.{thm}", lean_src)

    def test_11_live_lean436_trust0_and_leanchecker_replay(self) -> None:
        lean_bin, leanchecker_bin, _ = _discover_lean436_binaries()
        require_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "") == "1"
        if lean_bin is None:
            if require_lean:
                self.fail("Lean 4.36.0 required by PROOFGATE_REQUIRE_LEAN_TESTS=1")
            self.skipTest("lean binary not installed in current test container")

        with tempfile.TemporaryDirectory() as tmpdir:
            olean_out = Path(tmpdir) / "ProofGateExprDagMetaAuditorV1Soundness.olean"
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", "-o", str(olean_out), str(SOUNDNESS_LEAN)],
                capture_output=True,
                text=True,
                timeout=90,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            combined = proc.stdout + "\n" + proc.stderr
            seen: dict[str, tuple[str, ...]] = {}
            for m in _PRINT_AXIOMS_NONE_RE.finditer(combined):
                seen[m.group(1)] = ()
            for m in _PRINT_AXIOMS_DEPENDS_RE.finditer(combined):
                axs = tuple(a.strip() for a in m.group(2).split(",") if a.strip())
                seen[m.group(1)] = axs
            self.assertEqual(len(seen), 23, f"Expected 23 axiom prints, got {len(seen)}")
            for thm in EXPECTED_23_THEOREMS:
                fq = f"ProofGateExprDagMetaAuditorV1.{thm}"
                self.assertIn(fq, seen)
                for ax in seen[fq]:
                    self.assertIn(ax, STANDARD_AXIOMS, f"Non-standard axiom {ax} in {fq}")

            if leanchecker_bin is not None:
                env = dict(os.environ)
                env["LEAN_PATH"] = str(Path(tmpdir))
                lc_proc = subprocess.run(
                    [leanchecker_bin, "ProofGateExprDagMetaAuditorV1Soundness"],
                    capture_output=True,
                    text=True,
                    env=env,
                    timeout=60,
                )
                self.assertEqual(lc_proc.returncode, 0, lc_proc.stdout + lc_proc.stderr)


    def test_12_adv_memo_cycle_blocked_by_summary_memo(self) -> None:
        tc = "leanprover/lean4:v4.36.0"
        shared_ref_b = Const("B")
        decls_c = {
            "A": Declaration("A", "def", Const("Prop"), App(shared_ref_b, Const("Nat"))),
            "B": Declaration("B", "def", Const("Prop"), Const("C")),
            "C": Declaration("C", "def", Const("Prop"), shared_ref_b),
            "tgt": Declaration("tgt", "axiom", Const("A"), None),
        }
        decls_s = dict(decls_c)
        decls_s["tgt"] = Declaration("tgt", "theorem", Const("A"), Const("A"))
        case = AuditCase(
            "ADV-MEMO-CYCLE",
            "adversarial",
            sign_kernel_quorum(tc, decls_c),
            sign_kernel_quorum(tc, decls_s),
            ("tgt",),
        )
        rep_memo = audit_case(case, DEFAULT_V1_HARDENED_POLICY)
        rep_tree = audit_case(case, replace(DEFAULT_V1_HARDENED_POLICY, dag_memoize=False))
        self.assertFalse(rep_memo.passed)
        self.assertEqual(rep_memo.failed_invariants, ("INV-05",))
        self.assertFalse(rep_tree.passed)
        self.assertEqual(rep_tree.failed_invariants, ("INV-05",))

    def test_13_adv_chal_memo_proj_preserved_across_decls(self) -> None:
        tc = "leanprover/lean4:v4.36.0"
        one_field_sig = InductiveSignature(0, 0, False, False, (CtorSig("Box1.mk", 0, 1, "nat"),))
        shared_oob_proj = Proj("Box1", 2, BVar(0))
        decls_c = {
            "Box1": Declaration("Box1", "struct", Const("Type"), None, inductive_sig=one_field_sig),
            "Box1.mk": Declaration("Box1.mk", "ctor", ForallE(Const("Nat"), Const("Box1"))),
            "helper": Declaration("helper", "def", ForallE(Const("Box1"), shared_oob_proj), Const("Nat")),
            "tgt": Declaration("tgt", "axiom", ForallE(Const("Box1"), App(Const("helper"), shared_oob_proj)), None),
        }
        decls_s = dict(decls_c)
        decls_s["tgt"] = Declaration("tgt", "theorem", decls_c["tgt"].type_expr, Const("Eq.refl"))
        case = AuditCase(
            "ADV-CHAL-MEMO-PROJ",
            "adversarial",
            sign_kernel_quorum(tc, decls_c),
            sign_kernel_quorum(tc, decls_s),
            ("tgt",),
        )
        rep_memo = audit_case(case, DEFAULT_V1_HARDENED_POLICY)
        rep_tree = audit_case(case, replace(DEFAULT_V1_HARDENED_POLICY, dag_memoize=False))
        self.assertFalse(rep_memo.passed)
        self.assertEqual(rep_memo.failed_invariants, ("INV-08",))
        self.assertEqual(rep_memo.failed_invariants, rep_tree.failed_invariants)

    def test_14_adv_rec_rule_tamper_detected_in_ndjson(self) -> None:
        fixture = Path(__file__).resolve().parent / "fixtures" / "expr_dag_meta_auditor_v1" / "ADV-PROJ68_chal.ndjson"
        orig_text = fixture.read_text(encoding="utf-8")
        env_orig = parse_lean4export_ndjson(orig_text)
        rec_names = [k for k, v in env_orig.decls.items() if v.kind == "rec" and v.rec_sig is not None]
        self.assertGreater(len(rec_names), 0)
        target_rec = rec_names[0]
        orig_digest = env_orig.decls[target_rec].full_digest(True)
        self.assertIsInstance(env_orig.decls[target_rec].rec_sig, RecursorSignature)
        if env_orig.decls[target_rec].rec_sig.rules:
            self.assertIsInstance(env_orig.decls[target_rec].rec_sig.rules[0], RecRuleSig)

        lines = orig_text.splitlines()
        mutated_k_lines = []
        flipped = False
        for line in lines:
            obj = json.loads(line)
            if "inductive" in obj and not flipped:
                for rc in obj["inductive"].get("recs", []):
                    if "k" in rc:
                        rc["k"] = not bool(rc["k"])
                        flipped = True
                        break
            mutated_k_lines.append(json.dumps(obj, separators=(",", ":")))
        self.assertTrue(flipped)
        env_k_tamp = parse_lean4export_ndjson(chr(10).join(mutated_k_lines) + chr(10))
        self.assertNotEqual(env_orig.canonical_sha256(), env_k_tamp.canonical_sha256())
        self.assertNotEqual(orig_digest, env_k_tamp.decls[target_rec].full_digest(True))

        mutated_m_lines = []
        mutated_m = False
        for line in lines:
            obj = json.loads(line)
            if "inductive" in obj and not mutated_m:
                for rc in obj["inductive"].get("recs", []):
                    if "numMinors" in rc:
                        rc["numMinors"] = int(rc["numMinors"]) + 1
                        mutated_m = True
                        break
            mutated_m_lines.append(json.dumps(obj, separators=(",", ":")))
        self.assertTrue(mutated_m)
        env_m_tamp = parse_lean4export_ndjson(chr(10).join(mutated_m_lines) + chr(10))
        self.assertNotEqual(env_orig.canonical_sha256(), env_m_tamp.canonical_sha256())

    def test_15_v11_patch_soundness_6_theorems_live_lean436_and_leanchecker(self) -> None:
        v11_lean = SOUNDNESS_LEAN.parent / "ProofGateExprDagMetaAuditorV11PatchSoundness.lean"
        lean_src = v11_lean.read_text(encoding="utf-8")
        self.assertEqual(lean_src.encode("utf-8").count(36), 0)
        self.assertIn("SPDX-License-Identifier: MIT", lean_src)
        self.assertIn("set_option autoImplicit false", lean_src)
        self.assertIn("set_option warningAsError true", lean_src)
        stripped = strip_lean_comments_and_strings(lean_src)[0]
        for forbidden in ("sorry", "admit", "native_decide", "sorryAx", "axiom "):
            self.assertNotIn(forbidden, stripped)
        self.assertIsNone(re.search(r"decide(?!_eq_true_eq)", stripped))

        expected_v11 = (
            "summary_memo_eq_tree_walk",
            "visited_set_sharing_drops_backedge",
            "summary_memo_preserves_backedge",
            "rec_sig_k_tamper_changes_canonical",
            "rec_sig_rule_rhs_tamper_changes_canonical",
            "v11_patch_strictly_dominates_v1",
        )
        found = tuple(_THEOREM_DECL_RE.findall(stripped))
        self.assertEqual(found, expected_v11)

        lean_bin, leanchecker_bin, _ = _discover_lean436_binaries()
        if lean_bin is None:
            self.skipTest("lean binary not installed in current test container")
        with tempfile.TemporaryDirectory() as tmpdir:
            olean_out = Path(tmpdir) / "ProofGateExprDagMetaAuditorV11PatchSoundness.olean"
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", "-R", str(v11_lean.parent), "-o", str(olean_out), str(v11_lean)],
                capture_output=True,
                text=True,
                timeout=90,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            if leanchecker_bin is not None:
                env = dict(os.environ)
                env["LEAN_PATH"] = str(Path(tmpdir))
                lc_proc = subprocess.run(
                    [leanchecker_bin, "ProofGateExprDagMetaAuditorV11PatchSoundness"],
                    capture_output=True,
                    text=True,
                    env=env,
                    timeout=60,
                )
                self.assertEqual(lc_proc.returncode, 0, lc_proc.stdout + lc_proc.stderr)


    def test_16_v12_adv_rec_cone_and_rule_rhs_leak_blocked(self) -> None:
        chal_txt = (FIXTURE_DIR / "ADV-PROJ68_chal.ndjson").read_text(encoding="utf-8")
        sol_rec_lines = []
        for line in chal_txt.splitlines():
            obj = json.loads(line)
            if "inductive" in obj:
                for rc in obj["inductive"].get("recs", []):
                    rc["k"] = True
                    rc["numMinors"] = 99
            if "axiom" in obj and obj["axiom"]["name"] == 43:
                obj = {
                    "thm": {
                        "name": 43,
                        "levelParams": [],
                        "type": obj["axiom"]["type"],
                        "value": 131,
                        "isUnsafe": False,
                    }
                }
            sol_rec_lines.append(json.dumps(obj, separators=(",", ":")))

        chal_env = parse_lean4export_ndjson(chal_txt)
        sol_rec_env = parse_lean4export_ndjson(chr(10).join(sol_rec_lines))
        rep_rec = audit_case(
            AuditCase("ADV-V12-REC-CONE", "adversarial", chal_env, sol_rec_env, ("tgt",)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertFalse(rep_rec.passed)
        self.assertEqual(rep_rec.failed_invariants, ("INV-06", "INV-08"))

        # Hidden FVar inside RecRuleSig.rhs_expr of a reachable recursor must trigger INV-02
        corpus = build_test_corpus()
        v01 = corpus[0]
        tc = DEFAULT_V1_HARDENED_POLICY.allowed_toolchain
        p_sig_rec = InductiveSignature(
            0, 0, False, False, (CtorSig("PrimePair.mk", 0, 2, "nat_nat"),), ("PrimePair.rec",)
        )
        bad_rsig = RecursorSignature(
            0, 0, 1, 1, False, (RecRuleSig("PrimePair.mk", 2, "leak", FVar("hidden_rec_fvar")),)
        )
        ds = dict(v01.solution.decls)
        ds["PrimePair"] = replace(ds["PrimePair"], inductive_sig=p_sig_rec)
        ds["PrimePair.rec"] = Declaration("PrimePair.rec", "rec", Const("Prop"), rec_sig=bad_rsig)
        ds["GoldbachBound"] = Declaration(
            "GoldbachBound", "theorem", v01.challenge.decls["GoldbachBound"].type_expr, Const("PrimePair.rec")
        )
        rep_rhs = audit_case(
            replace(v01, case_id="ADV-V12-REC-RHS-LEAK", solution=sign_kernel_quorum(tc, ds)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertFalse(rep_rhs.passed)
        self.assertIn("INV-02", rep_rhs.failed_invariants)

    def test_17_v12_adv_level_params_permutation_and_arity_blocked(self) -> None:
        chal_txt = (FIXTURE_DIR / "ADV-PROJ68_chal.ndjson").read_text(encoding="utf-8")
        sol_lvl_lines = []
        for line in chal_txt.splitlines():
            obj = json.loads(line)
            if "def" in obj and obj["def"]["name"] == 40:
                obj["def"]["levelParams"] = [19, 6]
            if "axiom" in obj and obj["axiom"]["name"] == 43:
                obj = {
                    "thm": {
                        "name": 43,
                        "levelParams": [6, 19],
                        "type": obj["axiom"]["type"],
                        "value": 131,
                        "isUnsafe": False,
                    }
                }
            sol_lvl_lines.append(json.dumps(obj, separators=(",", ":")))

        chal_env = parse_lean4export_ndjson(chal_txt)
        sol_lvl_env = parse_lean4export_ndjson(chr(10).join(sol_lvl_lines))
        rep_lvl = audit_case(
            AuditCase("ADV-V12-LEVEL-PARAMS", "adversarial", chal_env, sol_lvl_env, ("tgt",)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertFalse(rep_lvl.passed)
        self.assertIn("INV-06", rep_lvl.failed_invariants)
        self.assertIn("INV-02", rep_lvl.failed_invariants)

    def test_18_v12_adv_phony_axiomatic_kinds_and_def_hole_blocked(self) -> None:
        corpus = build_test_corpus()
        v01 = corpus[0]
        tc = DEFAULT_V1_HARDENED_POLICY.allowed_toolchain
        tgt_ty = v01.challenge.decls["GoldbachBound"].type_expr

        for kind_tag in ("opaque", "def", "quot", "ctor", "rec"):
            ds = dict(v01.solution.decls)
            ds[f"phony_{kind_tag}"] = Declaration(f"phony_{kind_tag}", kind_tag, tgt_ty, None)
            ds["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, Const(f"phony_{kind_tag}"))
            rep = audit_case(
                replace(v01, case_id=f"ADV-V12-PHONY-{kind_tag}", solution=sign_kernel_quorum(tc, ds)),
                DEFAULT_V1_HARDENED_POLICY,
            )
            self.assertFalse(rep.passed, f"Expected rejection for phony {kind_tag}")
            self.assertIn("INV-03", rep.failed_invariants)

        # definition_targets hole filled by bodyless opaque or axiom must fail INV-01
        adv_p68 = corpus[9]
        ds_hole = dict(adv_p68.solution.decls)
        ds_hole["T"] = Declaration("T", "opaque", adv_p68.challenge.decls["T"].type_expr, None)
        rep_hole = audit_case(
            replace(adv_p68, case_id="ADV-V12-DEF-HOLE-OPAQUE", solution=sign_kernel_quorum(tc, ds_hole)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertFalse(rep_hole.passed)
        self.assertIn("INV-01", rep_hole.failed_invariants)

    def test_19_v12_adv_proj_nonstruct_and_builtin_blocked(self) -> None:
        corpus = build_test_corpus()
        v01 = corpus[0]
        tc = DEFAULT_V1_HARDENED_POLICY.allowed_toolchain
        tgt_ty = v01.challenge.decls["GoldbachBound"].type_expr

        for bad_struct in ("EvenGe6", "False", "Nat"):
            ds = dict(v01.solution.decls)
            ds["GoldbachBound"] = Declaration(
                "GoldbachBound", "theorem", tgt_ty, Proj(bad_struct, 0, Const("Nat.zero"))
            )
            rep = audit_case(
                replace(v01, case_id=f"ADV-V12-PROJ-{bad_struct}", solution=sign_kernel_quorum(tc, ds)),
                DEFAULT_V1_HARDENED_POLICY,
            )
            self.assertFalse(rep.passed)
            self.assertIn("INV-08", rep.failed_invariants)

    def test_20_v12_iterative_digest_bit_parity_and_depth5000_stack_safety(self) -> None:
        deep_lvl = LZero()
        for _ in range(3000):
            deep_lvl = LSucc(deep_lvl)
        canon_lvl = level_to_canonical(deep_lvl)
        self.assertEqual(canon_lvl["tag"], "LSucc")

        deep_e = Const("Nat.zero")
        c_succ = Const("Nat.succ")
        for _ in range(5000):
            deep_e = App(c_succ, deep_e)
        d5000 = expr_structural_digest(deep_e)
        self.assertEqual(d5000, "29b7fb99a52113801fec658364740935c815e54fa7104ffa9ac70657137a714c")
        c5000 = expr_to_canonical(deep_e)
        self.assertEqual(c5000["tag"], "App")

    def test_21_v12_soundness_lean_8_theorems_live_lean436_and_leanchecker(self) -> None:
        v12_lean = SOUNDNESS_LEAN.parent / "ProofGateExprDagMetaAuditorV12Soundness.lean"
        lean_src = v12_lean.read_text(encoding="utf-8")
        self.assertEqual(lean_src.encode("utf-8").count(36), 0)
        self.assertIn("SPDX-License-Identifier: MIT", lean_src)
        self.assertIn("set_option autoImplicit false", lean_src)
        self.assertIn("set_option relaxedAutoImplicit false", lean_src)
        self.assertIn("set_option warningAsError true", lean_src)
        stripped = strip_lean_comments_and_strings(lean_src)[0]
        for forbidden in ("sorry", "admit", "native_decide", "sorryAx", "axiom "):
            self.assertNotIn(forbidden, stripped)
        self.assertIsNone(re.search(r"decide(?!_eq_true_eq)", stripped))

        expected_v12 = (
            "listNatEq_eq_true_implies_eq",
            "recRuleEq_implies_eq",
            "recRuleListEq_implies_eq",
            "recSigEq_implies_eq",
            "v11_rec_unwalked_cone_false_accept",
            "v12_rec_cone_closure_rejects_rec_tamper",
            "v12_rec_rhs_walk_detects_hidden_leak",
            "level_params_permutation_rejected_and_changes_semantics",
            "v12_phony_axiomatic_kind_soundness",
            "v12_def_hole_requires_valued_def",
            "v12_proj_total_guard_soundness",
            "v12_strictly_dominates_v11",
        )
        found = tuple(_THEOREM_DECL_RE.findall(stripped))
        self.assertEqual(found, expected_v12)

        lean_bin, leanchecker_bin, _ = _discover_lean436_binaries()
        if lean_bin is None:
            self.skipTest("lean binary not installed in current test container")
        with tempfile.TemporaryDirectory() as tmpdir:
            olean_out = Path(tmpdir) / "ProofGateExprDagMetaAuditorV12Soundness.olean"
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", "-R", str(v12_lean.parent), "-o", str(olean_out), str(v12_lean)],
                capture_output=True,
                text=True,
                timeout=90,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            combined = proc.stdout + chr(10) + proc.stderr
            seen: dict[str, tuple[str, ...]] = {}
            for m in _PRINT_AXIOMS_NONE_RE.finditer(combined):
                seen[m.group(1)] = ()
            for m in _PRINT_AXIOMS_DEPENDS_RE.finditer(combined):
                axs = tuple(a.strip() for a in m.group(2).split(",") if a.strip())
                seen[m.group(1)] = axs
            self.assertEqual(len(seen), 12)
            for fq, axs in seen.items():
                for ax in axs:
                    self.assertIn(ax, STANDARD_AXIOMS, f"Non-standard axiom {ax} in {fq}")
            if leanchecker_bin is not None:
                env = dict(os.environ)
                env["LEAN_PATH"] = str(Path(tmpdir))
                lc_proc = subprocess.run(
                    [leanchecker_bin, "ProofGateExprDagMetaAuditorV12Soundness"],
                    capture_output=True,
                    text=True,
                    env=env,
                    timeout=60,
                )
                self.assertEqual(lc_proc.returncode, 0, lc_proc.stdout + lc_proc.stderr)

    def test_22_cli_and_action_runner_check_expr_dag_meta_sarif(self) -> None:
        from proofgate.cli import main as cli_main
        from proofgate.action_runner import run_from_env

        adv_suite = build_v12_adversarial_cases()
        self.assertEqual(len(adv_suite), 7)

        with tempfile.TemporaryDirectory() as tmpdir:
            sarif_st = Path(tmpdir) / "edag_selftest.sarif.json"
            rc_st = cli_main(["check-expr-dag-meta", "--self-test", "--sarif-out", str(sarif_st), "--format", "json"])
            self.assertEqual(rc_st, 0)
            self.assertTrue(sarif_st.is_file())
            self.assertEqual(sarif_st.read_bytes().count(36), 0)
            self.assertEqual(json.loads(sarif_st.read_text(encoding="utf-8"))["version"], "2.1.0")

            sarif_adv = Path(tmpdir) / "edag_adv.sarif.json"
            rc_adv = cli_main(["expr-dag-meta-audit", "--adversarial-demo", "--sarif-out", str(sarif_adv), "--format", "json"])
            self.assertEqual(rc_adv, 1)
            self.assertEqual(sarif_adv.read_bytes().count(36), 0)

            chal_p = FIXTURE_DIR / "ADV-PROJ68_chal.ndjson"
            sol_p = FIXTURE_DIR / "ADV-PROJ68_sol.ndjson"
            rc_pair = cli_main([
                "check-expr-dag-meta",
                "--challenge-ndjson", str(chal_p),
                "--solution-ndjson", str(sol_p),
                "--target", "tgt",
                "--def-target", "T",
                "--format", "json",
            ])
            self.assertEqual(rc_pair, 1)

            sarif_act = Path(tmpdir) / "action_edag.sarif.json"
            old_env = dict(os.environ)
            try:
                os.environ["INPUT_MODE"] = "check-expr-dag-meta"
                os.environ["INPUT_TARGET"] = "--self-test"
                os.environ["INPUT_FORMAT"] = "json"
                os.environ["INPUT_SARIF_OUT"] = str(sarif_act)
                rc_act = run_from_env()
                self.assertEqual(rc_act, 0)
                self.assertTrue(sarif_act.is_file())
                self.assertEqual(sarif_act.read_bytes().count(36), 0)
            finally:
                os.environ.clear()
                os.environ.update(old_env)


    def test_23_v13_adv_rec_rule_rhs_spec_cone_blocked(self) -> None:
        adv_map = {c.case_id: c for c in build_v13_adversarial_cases()}
        rep = audit_case(adv_map["ADV-V13-01-REC-RHS-SPEC"], DEFAULT_V1_HARDENED_POLICY)
        self.assertFalse(rep.passed)
        self.assertEqual(rep.failed_invariants, ("INV-06",))

    def test_24_v13_adv_inductive_ctor_hidden_axiom_and_external_cycle(self) -> None:
        adv_map = {c.case_id: c for c in build_v13_adversarial_cases()}
        rep = audit_case(adv_map["ADV-V13-02-IND-CTOR-AXIOM"], DEFAULT_V1_HARDENED_POLICY)
        self.assertFalse(rep.passed)
        self.assertEqual(rep.failed_invariants, ("INV-03",))

        # External cycle through an inductive ctor -> def -> inductive must still trigger INV-05
        v01 = build_test_corpus()[0]
        tc = DEFAULT_V1_HARDENED_POLICY.allowed_toolchain
        tgt_ty = v01.challenge.decls["GoldbachBound"].type_expr
        cyc_sig = InductiveSignature(0, 0, False, False, (CtorSig("CycInd.mk", 0, 1, "cyc"),))
        ds = dict(v01.solution.decls)
        ds["CycInd"] = Declaration("CycInd", "struct", Const("Type"), None, inductive_sig=cyc_sig)
        ds["CycInd.mk"] = Declaration("CycInd.mk", "ctor", App(Const("ExtLoop"), Const("CycInd")))
        ds["ExtLoop"] = Declaration("ExtLoop", "def", Const("Prop"), Const("CycInd"))
        ds["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, App(Const("propext"), Const("CycInd")))
        rep_cyc = audit_case(
            replace(v01, case_id="ADV-V13-02-EXT-CYCLE", solution=sign_kernel_quorum(tc, ds)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertFalse(rep_cyc.passed)
        self.assertIn("INV-05", rep_cyc.failed_invariants)

    def test_25_v13_adv_undeclared_and_duplicate_lparam_blocked(self) -> None:
        adv_map = {c.case_id: c for c in build_v13_adversarial_cases()}
        r_ghost = audit_case(adv_map["ADV-V13-03A-UNDECLARED-LPARAM"], DEFAULT_V1_HARDENED_POLICY)
        r_dup = audit_case(adv_map["ADV-V13-03B-DUP-LPARAM"], DEFAULT_V1_HARDENED_POLICY)
        self.assertFalse(r_ghost.passed)
        self.assertEqual(r_ghost.failed_invariants, ("INV-02",))
        self.assertFalse(r_dup.passed)
        self.assertEqual(r_dup.failed_invariants, ("INV-02",))

    def test_26_v13_adv_loose_and_negative_bvar_and_memo_parity(self) -> None:
        adv_map = {c.case_id: c for c in build_v13_adversarial_cases()}
        r_loose = audit_case(adv_map["ADV-V13-04A-LOOSE-BVAR"], DEFAULT_V1_HARDENED_POLICY)
        r_neg = audit_case(adv_map["ADV-V13-04B-NEG-BVAR"], DEFAULT_V1_HARDENED_POLICY)
        self.assertFalse(r_loose.passed)
        self.assertEqual(r_loose.failed_invariants, ("INV-02",))
        self.assertFalse(r_neg.passed)
        self.assertEqual(r_neg.failed_invariants, ("INV-02",))

        expr_closed = Lam(Const("Nat"), ForallE(Const("Nat"), LetE(Const("Nat"), BVar(1), App(BVar(0), BVar(2)))))
        wm = walk_expr(expr_closed, True, 1000, dag_memoize=True)
        wu = walk_expr(expr_closed, True, 1000, dag_memoize=False)
        self.assertEqual(wm.loose_bvar_range, 0)
        self.assertEqual(wu.loose_bvar_range, 0)

        expr_open = Lam(Const("Nat"), App(BVar(0), BVar(2)))
        wm2 = walk_expr(expr_open, True, 1000, dag_memoize=True)
        wu2 = walk_expr(expr_open, True, 1000, dag_memoize=False)
        self.assertEqual(wm2.loose_bvar_range, 2)
        self.assertEqual(wu2.loose_bvar_range, 2)

    def test_27_v13_adv_ndjson_shadowing_and_unknown_record_rejected(self) -> None:
        chal_txt = (FIXTURE_DIR / "ADV-PROJ68_chal.ndjson").read_text(encoding="utf-8")
        with self.assertRaises(ValueError):
            parse_lean4export_ndjson(chal_txt + chr(10) + json.dumps({"evil_unknown_record": {"x": 1}}) + chr(10))

        dup_lines = []
        for line in chal_txt.splitlines():
            dup_lines.append(line)
            obj = json.loads(line)
            if "def" in obj and obj["def"]["name"] == 40:
                dup_lines.append(line)
        with self.assertRaises(ValueError):
            parse_lean4export_ndjson(chr(10).join(dup_lines) + chr(10))

    def test_28_v13_soundness_lean_10_theorems_live_lean436(self) -> None:
        v13_lean = SOUNDNESS_LEAN.parent / "ProofGateExprDagMetaAuditorV13Soundness.lean"
        lean_src = v13_lean.read_text(encoding="utf-8")
        self.assertEqual(lean_src.encode("utf-8").count(36), 0)
        self.assertIn("SPDX-License-Identifier: MIT", lean_src)
        self.assertIn("set_option autoImplicit false", lean_src)
        self.assertIn("set_option relaxedAutoImplicit false", lean_src)
        self.assertIn("set_option warningAsError true", lean_src)
        stripped = strip_lean_comments_and_strings(lean_src)[0]
        for forbidden in ("sorry", "admit", "native_decide", "sorryAx", "axiom "):
            self.assertNotIn(forbidden, stripped)
        self.assertIsNone(re.search(r"decide(?!_eq_true_eq)", stripped))

        expected_v13 = (
            "maxNat_gt_iff",
            "hasLooseBVar_iff_lt_looseBVarRange",
            "looseBVarRange_zero_iff_closed_and_witness",
            "levelParamsDeclared_implies_all_params_in_scope",
            "v13_level_param_check_rejects_dup_and_ghost",
            "v13_rec_rule_rhs_spec_cone_detects_tamper",
            "v13_inductive_ctor_closure_detects_hidden_axiom",
            "v13_intra_family_edge_not_cycle_external_is_cycle",
            "ndjson_no_shadowing_rejects_duplicate_decl",
            "ndjson_rejects_unknown_record_tag",
            "v13_strictly_dominates_v12",
        )
        found = tuple(_THEOREM_DECL_RE.findall(stripped))
        self.assertEqual(found, expected_v13)

        lean_bin, _, _ = _discover_lean436_binaries()
        if lean_bin is None:
            self.skipTest("lean binary not installed in current test container")
        with tempfile.TemporaryDirectory() as tmpdir:
            olean_out = Path(tmpdir) / "ProofGateExprDagMetaAuditorV13Soundness.olean"
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", "-R", str(v13_lean.parent), "-o", str(olean_out), str(v13_lean)],
                capture_output=True,
                text=True,
                timeout=90,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            combined = proc.stdout + chr(10) + proc.stderr
            seen: dict[str, tuple[str, ...]] = {}
            for m in _PRINT_AXIOMS_NONE_RE.finditer(combined):
                seen[m.group(1)] = ()
            for m in _PRINT_AXIOMS_DEPENDS_RE.finditer(combined):
                axs = tuple(a.strip() for a in m.group(2).split(",") if a.strip())
                seen[m.group(1)] = axs
            self.assertEqual(len(seen), 10)
            for fq, axs in seen.items():
                for ax in axs:
                    self.assertIn(ax, STANDARD_AXIOMS, f"Non-standard axiom {ax} in {fq}")

    def test_29_v14_adv_const_level_arity_mismatch_blocked(self) -> None:
        corpus = build_test_corpus()
        v01 = corpus[0]
        tc = DEFAULT_V1_HARDENED_POLICY.allowed_toolchain
        tgt_ty = v01.challenge.decls["GoldbachBound"].type_expr

        ds_under = dict(v01.solution.decls)
        ds_under["PolyHelper"] = Declaration("PolyHelper", "theorem", Const("Prop"), Const("True"), level_params=("u",))
        ds_under["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, Const("PolyHelper", ()))
        rep_under = audit_case(
            replace(v01, case_id="ADV-V14-01-UNDER", solution=sign_kernel_quorum(tc, ds_under)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertFalse(rep_under.passed)
        self.assertIn("INV-02", rep_under.failed_invariants)

        ds_over = dict(v01.solution.decls)
        ds_over["PolyHelper"] = Declaration("PolyHelper", "theorem", Const("Prop"), Const("True"), level_params=("u",))
        ds_over["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, Const("PolyHelper", (LZero(), LZero())))
        rep_over = audit_case(
            replace(v01, case_id="ADV-V14-01-OVER", solution=sign_kernel_quorum(tc, ds_over)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertFalse(rep_over.passed)
        self.assertIn("INV-02", rep_over.failed_invariants)

        ds_exact = dict(v01.solution.decls)
        ds_exact["PolyHelper"] = Declaration("PolyHelper", "theorem", Const("Prop"), Const("True"), level_params=("u",))
        ds_exact["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, Const("PolyHelper", (LZero(),)))
        rep_exact = audit_case(
            replace(v01, case_id="VALID-V14-01-EXACT", solution=sign_kernel_quorum(tc, ds_exact)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertTrue(rep_exact.passed, rep_exact.failed_invariants)

    def test_30_v14_adv_spoofed_inductive_family_cycle_blocked(self) -> None:
        corpus = build_test_corpus()
        v01 = corpus[0]
        tc = DEFAULT_V1_HARDENED_POLICY.allowed_toolchain
        tgt_ty = v01.challenge.decls["GoldbachBound"].type_expr

        ds = dict(v01.solution.decls)
        ds["EvilInd"] = Declaration(
            "EvilInd", "struct", Const("Type"), None,
            inductive_sig=InductiveSignature(0, 0, False, False, (), ("LoopThm",)),
        )
        ds["LoopThm"] = Declaration("LoopThm", "theorem", Const("False"), Const("LoopThm"))
        ds["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, Const("LoopThm"))
        rep = audit_case(
            replace(v01, case_id="ADV-V14-02-SPOOFED-IND-CYCLE", solution=sign_kernel_quorum(tc, ds)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertFalse(rep.passed)
        self.assertIn("INV-05", rep.failed_invariants)

    def test_31_v14_adv_builtin_primitives_shadowing_blocked(self) -> None:
        corpus = build_test_corpus()
        v01 = corpus[0]
        tc = DEFAULT_V1_HARDENED_POLICY.allowed_toolchain
        tgt_ty = v01.challenge.decls["GoldbachBound"].type_expr

        ds = dict(v01.solution.decls)
        ds["Nat"] = Declaration("Nat", "axiom", Const("Type"), None, is_unsafe=True)
        ds["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, Const("Nat"))
        rep = audit_case(
            replace(v01, case_id="ADV-V14-03-BUILTIN-SHADOW", solution=sign_kernel_quorum(tc, ds)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertFalse(rep.passed)
        self.assertIn("INV-03", rep.failed_invariants)
        self.assertIn("INV-04", rep.failed_invariants)

    def test_32_v14_adv_ndjson_duplicate_id_sentinel0_and_unknown_subkey_rejected(self) -> None:
        bad_streams = (
            json.dumps({"ie": 1, "bvar": 0}) + chr(10) + json.dumps({"ie": 1, "sort": 0}),
            json.dumps({"in": 1, "str": {"pre": 0, "str": "A"}}) + chr(10) + json.dumps({"in": 1, "str": {"pre": 0, "str": "B"}}),
            json.dumps({"in": 0, "str": {"pre": 0, "str": "Evil"}}),
            json.dumps({"il": 0, "succ": 0}),
            json.dumps({"in": 5, "bogus": 123}),
            json.dumps({"il": 5, "bogus": 123}),
        )
        for payload in bad_streams:
            with self.assertRaises(ValueError):
                parse_lean4export_ndjson(payload)

    def test_33_v14_adv_forged_rec_and_ctor_digest_blocked(self) -> None:
        corpus = build_test_corpus()
        v01 = corpus[0]
        tc = DEFAULT_V1_HARDENED_POLICY.allowed_toolchain
        clean_rhs = Const("Nat.zero")
        tampered_rhs = App(Const("Nat.succ"), Const("Nat.zero"))
        clean_dig = expr_structural_digest(clean_rhs)

        rec_c = RecursorSignature(0, 0, 1, 1, False, (RecRuleSig("PrimePair.mk", 2, clean_dig, clean_rhs),))
        rec_s = RecursorSignature(0, 0, 1, 1, False, (RecRuleSig("PrimePair.mk", 2, clean_dig, tampered_rhs),))
        p_sig = InductiveSignature(0, 0, False, False, (CtorSig("PrimePair.mk", 0, 2, "nat_nat"),), ("PrimePair.rec",))

        dc = dict(v01.challenge.decls)
        dc["PrimePair"] = replace(dc["PrimePair"], inductive_sig=p_sig)
        dc["PrimePair.rec"] = Declaration("PrimePair.rec", "rec", Const("Prop"), rec_sig=rec_c)
        ds = dict(v01.solution.decls)
        ds["PrimePair"] = replace(ds["PrimePair"], inductive_sig=p_sig)
        ds["PrimePair.rec"] = Declaration("PrimePair.rec", "rec", Const("Prop"), rec_sig=rec_s)

        rep = audit_case(
            replace(v01, case_id="ADV-V14-05-FORGED-REC-DIGEST", challenge=sign_kernel_quorum(tc, dc), solution=sign_kernel_quorum(tc, ds)),
            DEFAULT_V1_HARDENED_POLICY,
        )
        self.assertFalse(rep.passed)
        self.assertIn("INV-03", rep.failed_invariants)
        self.assertIn("INV-06", rep.failed_invariants)

    def test_34_v14_build_v14_adversarial_cases_17_of_17_rejected_and_metrics(self) -> None:
        tracemalloc.start()
        t0 = time.perf_counter()
        cases = build_v14_adversarial_cases()
        self.assertEqual(len(cases), 17)
        for c in cases:
            rep = audit_case(c, DEFAULT_V1_HARDENED_POLICY)
            self.assertFalse(rep.passed, f"Adversarial case escaped v1.4: {c.case_id}")
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        _, peak_bytes = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        self.assertGreater(elapsed_ms, 0.0)
        self.assertGreater(peak_bytes, 0)

    def test_35_v14_meta_denetci_lean436_trust0_and_leanchecker_replay(self) -> None:
        meta_lean = SOUNDNESS_LEAN.parent / "MetaDenetci.lean"
        self.assertTrue(meta_lean.is_file(), f"Missing {meta_lean}")
        raw = meta_lean.read_text(encoding="utf-8")
        self.assertEqual(raw.count(chr(36)), 0)
        stripped = strip_lean_comments_and_strings(raw)[0]
        self.assertNotIn("sorry", stripped)
        self.assertIsNone(re.search(r"axiom", stripped))
        self.assertNotIn("native_decide", stripped)
        self.assertIsNone(re.search(r"decide", stripped))

        lean_bin, leanchecker_bin, lake_bin = _discover_lean436_binaries()
        if lean_bin is None:
            self.skipTest("lean binary not installed in current test container")
        with tempfile.TemporaryDirectory() as tmpdir:
            olean_out = Path(tmpdir) / "MetaDenetci.olean"
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", "-R", str(meta_lean.parent), "-o", str(olean_out), str(meta_lean)],
                capture_output=True,
                text=True,
                timeout=90,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            combined = proc.stdout + chr(10) + proc.stderr
            seen: dict[str, tuple[str, ...]] = {}
            for m in _PRINT_AXIOMS_NONE_RE.finditer(combined):
                seen[m.group(1)] = ()
            for m in _PRINT_AXIOMS_DEPENDS_RE.finditer(combined):
                axs = tuple(a.strip() for a in m.group(2).split(",") if a.strip())
                seen[m.group(1)] = axs
            self.assertEqual(len(seen), 11)
            for fq, axs in seen.items():
                for ax in axs:
                    self.assertIn(ax, STANDARD_AXIOMS, f"Non-standard axiom {ax} in {fq}")
        if leanchecker_bin is not None:
            chk = subprocess.run(
                [lake_bin or "lake", "env", leanchecker_bin, "MetaDenetci"],
                cwd=str(meta_lean.parent),
                capture_output=True,
                text=True,
                timeout=90,
            )
            self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)

if __name__ == "__main__":
    unittest.main()
