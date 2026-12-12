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


if __name__ == "__main__":
    unittest.main()
