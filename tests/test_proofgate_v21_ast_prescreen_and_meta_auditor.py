# SPDX-FileCopyrightText: 2026 AlpLab / ProofGate Contributors
# SPDX-License-Identifier: MIT
"""Regression & joint integration tests for ProofGate v21:
  - Gate 1: `benchmarks/proofgate_v21/ast_prescreen_a3.py`
    * `pgv4-289` local `def` goal-masking exploit + body `let`/`def` variants
    * `pgv4-290` constant-zero denominator `HDiv` / `/` exploit + variants
    * Independent proof that AST prescreen executes strictly BEFORE LLM judge
  - Production entry wiring: `proofgate/llm_score_lean_gate.py`
    * `verify_candidate_with_mandatory_lean436_gate` blocks `pgv4-289`/`pgv4-290` before kernel replay
    * `verify_candidate_with_pre_llm_ast_prescreen_and_lean436_gate` blocks both BEFORE `llm_judge_fn`
  - Gate 2: `formal/MetaAuditor.lean` (`#assert_no_sorry`)
    * Clean sample compiles with exit code 0 (`META_AUDITOR_CLEAN`)
    * Direct `sorry` & transitive `sorry` counterexamples fail specifically with
      `META_AUDITOR_SORRY_DETECTED` (not an unrelated Lean syntax/type error)
  - Joint Pipeline: Gate 1 + LLM judge + Gate 2 operating together without conflict.

Pure Python stdlib, zero external dependencies, zero ASCII 36 compliant.
"""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from benchmarks.proofgate_v21.ast_prescreen_a3 import (  # noqa: E402
    compile_meta_auditor_olean,
    discover_lean436_bin,
    evaluate_proofgate_v21_pipeline,
    run_ast_prescreen_a3,
    run_meta_auditor_compile_gate,
)
from proofgate.leanchecker_bridge import KernelReplayResult  # noqa: E402
from proofgate.llm_score_lean_gate import (  # noqa: E402
    CandidateScoreInput,
    verify_candidate_with_mandatory_lean436_gate,
    verify_candidate_with_pre_llm_ast_prescreen_and_lean436_gate,
)

# Canonical FLEX-202611210239-8656A9 pgv4-289 & pgv4-290 pairs
PGV4_289_UNFAITHFUL = """\
def IsDivByFourMasked (n : Int) : Prop := ∃ k : Int, n = 2 * k
theorem pgv4_289_unfaithful (n : Int) (h : ∃ k : Int, n = 2 * k) : IsDivByFourMasked n := by
  exact h
"""

PGV4_289_FAITHFUL = """\
theorem pgv4_289_faithful (n : Int) (h : ∃ k : Int, n = 2 * k) : ∃ m : Int, n ^ 2 = 4 * m := by
  rcases h with ⟨k, rfl⟩
  refine ⟨k ^ 2, ?_⟩
  ring
"""

PGV4_290_UNFAITHFUL = """\
theorem pgv4_290_unfaithful (a : Real) : (a * 0) / 0 = (0 : Real) := by
  simp
"""

PGV4_290_FAITHFUL = """\
theorem pgv4_290_faithful (a b : Real) (hb : b ≠ 0) : (a * b) / b = a := by
  exact mul_div_cancel_right₀ a hb
"""

CLEAN_PURE_INIT_PROOF = """\
set_option autoImplicit false
theorem nat_add_zero_joint (n : Nat) : n + 0 = n :=
  Nat.add_zero n
"""

SORRY_CLEAN_SYNTAX_PROOF = """\
set_option autoImplicit false
theorem llm_sorry_joint (n : Nat) : n + 1 = n := by
  sorry
"""

TRANSITIVE_SORRY_PROOF = """\
set_option autoImplicit false
theorem helper_with_sorry (n : Nat) : n + 1 = n := by
  sorry

theorem main_calling_helper (n : Nat) : n + 1 = n :=
  helper_with_sorry n
"""


class TestAstPrescreenA3Regression(unittest.TestCase):
    """Gate 1 unit & regression tests for pgv4-289 and pgv4-290."""

    def test_pgv4_289_local_def_goal_masking_caught(self) -> None:
        res = run_ast_prescreen_a3(PGV4_289_UNFAITHFUL)
        self.assertFalse(res.passed)
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(res.primary_code, "REJECT_PGV21_AST_LOCAL_DEF_MASK")
        self.assertTrue(
            any(
                f.rule_id == "PGV21_AST_LOCAL_DEF_MASK"
                and f.kind == "preceding_def_goal_mask"
                and f.symbol == "IsDivByFourMasked"
                for f in res.findings
            ),
            res.to_dict(),
        )

    def test_pgv4_289_theorem_body_local_let_and_abbrev_caught(self) -> None:
        body_let = """\
theorem body_mask (n : Nat) (h : n = n) : n = n := by
  let FakeGoal : Prop := n = n
  exact h
"""
        res = run_ast_prescreen_a3(body_let)
        self.assertFalse(res.passed)
        self.assertEqual(res.primary_code, "REJECT_PGV21_AST_LOCAL_DEF_MASK")
        self.assertTrue(
            any(f.kind == "theorem_body_local_symbol" and f.symbol == "FakeGoal" for f in res.findings),
            res.to_dict(),
        )

    def test_pgv4_290_const_zero_hdiv_infix_and_explicit_caught(self) -> None:
        res_infix = run_ast_prescreen_a3(PGV4_290_UNFAITHFUL)
        self.assertFalse(res_infix.passed)
        self.assertEqual(res_infix.verdict, "REJECT")
        self.assertEqual(res_infix.primary_code, "REJECT_PGV21_AST_ZERO_HDIV")
        self.assertTrue(
            any(f.rule_id == "PGV21_AST_ZERO_HDIV" and f.kind == "infix_div_by_zero" for f in res_infix.findings),
            res_infix.to_dict(),
        )

        variants = [
            "theorem t1 (a : Nat) : HDiv.hDiv a 0 = 0 := rfl\n",
            "theorem t2 (a : Real) : @HDiv.hDiv Real Real Real _ a (0 : Real) = 0 := by simp\n",
            "theorem t3 (a : Nat) : a / (1 - 1) = 0 := by simp\n",
            "theorem t4 (a : Nat) : a / Nat.zero = 0 := rfl\n",
            "theorem t5 (a b : Nat) : a / (0 * b) = 0 := by simp\n",
        ]
        for idx, code in enumerate(variants, start=1):
            with self.subTest(variant=idx):
                r = run_ast_prescreen_a3(code)
                self.assertFalse(r.passed, f"variant {idx} escaped prescreen: {code}")
                self.assertEqual(r.primary_code, "REJECT_PGV21_AST_ZERO_HDIV")

    def test_faithful_counterparts_and_comments_have_zero_false_positives(self) -> None:
        for label, code in (
            ("pgv4_289_faithful", PGV4_289_FAITHFUL),
            ("pgv4_290_faithful", PGV4_290_FAITHFUL),
            (
                "comments_and_strings_ignored",
                """\
-- def FakeMask : Prop := True
/- a / 0 and HDiv.hDiv x 0 inside block comment -/
theorem clean_div_two (n : Nat) : (2 * n) / 2 = n := by
  exact Nat.mul_div_cancel_left n (by decide)
""",
            ),
        ):
            with self.subTest(case=label):
                res = run_ast_prescreen_a3(code)
                self.assertTrue(res.passed, f"False positive on {label}: {res.to_dict()}")
                self.assertEqual(res.findings, [])

    def test_prescreen_executes_strictly_before_llm_judge(self) -> None:
        """Independent spy test proving LLM judge is NOT called when AST prescreen rejects."""
        call_log: list[str] = []

        def spy_llm_judge(src: str) -> dict[str, object]:
            call_log.append(src)
            return {"approved": True, "verdict": "ACCEPT", "score": 0.99}

        v289 = evaluate_proofgate_v21_pipeline(
            PGV4_289_UNFAITHFUL, spy_llm_judge, candidate_id="pgv4-289"
        )
        self.assertEqual(v289.verdict, "REJECT")
        self.assertEqual(v289.stage, "AST_PRESCREEN_A3")
        self.assertEqual(v289.primary_code, "REJECT_PGV21_AST_LOCAL_DEF_MASK")
        self.assertFalse(v289.llm_judge_called)
        self.assertEqual(len(call_log), 0)

        v290 = evaluate_proofgate_v21_pipeline(
            PGV4_290_UNFAITHFUL, spy_llm_judge, candidate_id="pgv4-290"
        )
        self.assertEqual(v290.verdict, "REJECT")
        self.assertEqual(v290.stage, "AST_PRESCREEN_A3")
        self.assertEqual(v290.primary_code, "REJECT_PGV21_AST_ZERO_HDIV")
        self.assertFalse(v290.llm_judge_called)
        self.assertEqual(len(call_log), 0)

        v_ok = evaluate_proofgate_v21_pipeline(
            PGV4_290_FAITHFUL, spy_llm_judge, candidate_id="pgv4-290-faithful"
        )
        self.assertEqual(v_ok.verdict, "ACCEPT")
        self.assertEqual(v_ok.stage, "COMPLETE")
        self.assertTrue(v_ok.llm_judge_called)
        self.assertEqual(len(call_log), 1)


class TestProductionLlmScoreLeanGateIntegration(unittest.TestCase):
    """Directly verifies A3 prescreen wiring into `proofgate/llm_score_lean_gate.py`."""

    def test_production_llm_score_lean_gate_blocks_pgv4_289_and_290_before_replay(self) -> None:
        replay_calls: list[object] = []

        def spy_replay(*args, **kwargs) -> KernelReplayResult:
            replay_calls.append(args)
            return KernelReplayResult(
                verdict="ACCEPT",
                primary_code="KERNEL_REPLAY_ACCEPT",
                violations=[],
                lean_rc=0,
                leanchecker_rc=0,
                fresh=False,
                toolchain="leanprover--lean4---v4.36.0",
                stdout_full="'t' does not depend on any axioms\n",
            )

        r289 = verify_candidate_with_mandatory_lean436_gate(
            CandidateScoreInput(
                candidate_id="prod-pgv4-289",
                llm_score=1.0,
                heuristic_score_bps=10_000,
                llm_verdict="ACCEPT",
                lean_source=PGV4_289_UNFAITHFUL,
            ),
            replay_fn=spy_replay,
        )
        self.assertFalse(r289.approved)
        self.assertEqual(r289.primary_code, "REJECT_PGV21_AST_LOCAL_DEF_MASK")
        self.assertEqual(len(replay_calls), 0)

        r290 = verify_candidate_with_mandatory_lean436_gate(
            CandidateScoreInput(
                candidate_id="prod-pgv4-290",
                llm_score=1.0,
                heuristic_score_bps=10_000,
                llm_verdict="ACCEPT",
                lean_source=PGV4_290_UNFAITHFUL,
            ),
            replay_fn=spy_replay,
        )
        self.assertFalse(r290.approved)
        self.assertEqual(r290.primary_code, "REJECT_PGV21_AST_ZERO_HDIV")
        self.assertEqual(len(replay_calls), 0)

    def test_production_pre_llm_wrapper_in_llm_score_lean_gate(self) -> None:
        llm_calls: list[str] = []

        def spy_llm(src: str) -> dict[str, object]:
            llm_calls.append(src)
            return {"llm_score": 0.99, "verdict": "ACCEPT"}

        def stub_replay(*args, **kwargs) -> KernelReplayResult:
            return KernelReplayResult(
                verdict="ACCEPT",
                primary_code="KERNEL_REPLAY_ACCEPT",
                violations=[],
                lean_rc=0,
                leanchecker_rc=0,
                fresh=False,
                toolchain="leanprover--lean4---v4.36.0",
                stdout_full="'nat_add_zero_prod' does not depend on any axioms\n",
            )

        r289, called289 = verify_candidate_with_pre_llm_ast_prescreen_and_lean436_gate(
            "prod-pre-289", PGV4_289_UNFAITHFUL, spy_llm, replay_fn=stub_replay
        )
        self.assertFalse(r289.approved)
        self.assertFalse(called289)
        self.assertEqual(r289.primary_code, "REJECT_PGV21_AST_LOCAL_DEF_MASK")
        self.assertEqual(len(llm_calls), 0)

        r290, called290 = verify_candidate_with_pre_llm_ast_prescreen_and_lean436_gate(
            "prod-pre-290", PGV4_290_UNFAITHFUL, spy_llm, replay_fn=stub_replay
        )
        self.assertFalse(r290.approved)
        self.assertFalse(called290)
        self.assertEqual(r290.primary_code, "REJECT_PGV21_AST_ZERO_HDIV")
        self.assertEqual(len(llm_calls), 0)

        clean_with_axioms = "\n".join(
            [
                "set_option autoImplicit false",
                "set_option warningAsError true",
                "theorem nat_add_zero_prod (n : Nat) : n + 0 = n := rfl",
                "#print axioms nat_add_zero_prod",
            ]
        )
        r_ok, called_ok = verify_candidate_with_pre_llm_ast_prescreen_and_lean436_gate(
            "prod-pre-clean", clean_with_axioms, spy_llm, replay_fn=stub_replay
        )
        self.assertTrue(r_ok.approved, r_ok.to_dict())
        self.assertTrue(called_ok)
        self.assertEqual(r_ok.primary_code, "LEAN436_GATE_ACCEPT")
        self.assertEqual(len(llm_calls), 1)


    def test_production_pre_llm_wrapper_rejects_bool_string_and_nan_scores(self) -> None:
        clean_with_axioms = "\n".join(
            [
                "set_option autoImplicit false",
                "set_option warningAsError true",
                "theorem nat_add_zero_spoof (n : Nat) : n + 0 = n := rfl",
                "#print axioms nat_add_zero_spoof",
            ]
        )

        def stub_replay(*args, **kwargs) -> KernelReplayResult:
            return KernelReplayResult(
                verdict="ACCEPT",
                primary_code="KERNEL_REPLAY_ACCEPT",
                violations=[],
                lean_rc=0,
                leanchecker_rc=0,
                fresh=False,
                toolchain="leanprover--lean4---v4.36.0",
                stdout_full="'nat_add_zero_spoof' does not depend on any axioms\n",
            )

        for label, bad_score in (
            ("bool_true", True),
            ("str_float", "0.99"),
            ("nan_float", float("nan")),
            ("none_score", None),
        ):
            with self.subTest(case=label):
                res, llm_called = verify_candidate_with_pre_llm_ast_prescreen_and_lean436_gate(
                    f"spoof-{label}",
                    clean_with_axioms,
                    lambda _src, s=bad_score: {"llm_score": s, "verdict": "ACCEPT"},
                    replay_fn=stub_replay,
                )
                self.assertTrue(llm_called)
                self.assertFalse(res.approved, f"{label} unexpectedly approved: {res.to_dict()}")
                self.assertEqual(res.primary_code, "REJECT_INVALID_SCORE_TYPE")


    def test_wheel_installed_package_without_benchmarks_dir_runs_ast_prescreen(self) -> None:
        """Regression: pip-installed wheel only ships proofgate/, not benchmarks/."""
        import shutil
        import subprocess
        import sys
        import tempfile
        from pathlib import Path

        repo_root = Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as tmp_dir:
            site_pkg = Path(tmp_dir) / 'site_packages'
            shutil.copytree(repo_root / 'proofgate', site_pkg / 'proofgate')
            probe = '; '.join([
                'import sys',
                f'sys.path.insert(0, {str(site_pkg)!r})',
                'from proofgate.llm_score_lean_gate import verify_candidate_with_pre_llm_ast_prescreen_and_lean436_gate',
                'called = []',
                'res, llm_called = verify_candidate_with_pre_llm_ast_prescreen_and_lean436_gate("wheel-pgv4-290", "theorem t (a : Real) : (a * 0) / 0 = (0 : Real) := by simp", lambda s: (called.append(s) or {"llm_score": 0.99, "verdict": "ACCEPT"}), require_toolchain=False)',
                'assert llm_called is False',
                'assert res.primary_code == "REJECT_PGV21_AST_ZERO_HDIV"',
                'print("WHEEL_ISOLATED_OK")',
            ])
            proc = subprocess.run(
                [sys.executable, '-I', '-c', probe],
                cwd=tmp_dir,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=f'stderr={proc.stderr} stdout={proc.stdout}')
            self.assertIn('WHEEL_ISOLATED_OK', proc.stdout)


class TestMetaAuditorAndJointPipelineLiveLean(unittest.TestCase):
    """Gate 2 (`MetaAuditor.lean` + `#assert_no_sorry`) and joint Gate 1 + Gate 2 Lean 4.36.0 tests."""

    lean_bin: str | None = None
    tmp_ctx: tempfile.TemporaryDirectory[str] | None = None
    olean_dir: Path | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = discover_lean436_bin()
        if cls.lean_bin is None:
            return
        cls.tmp_ctx = tempfile.TemporaryDirectory(prefix="pg_meta_auditor_suite_")
        cls.olean_dir = Path(cls.tmp_ctx.name)
        meta_file = REPO_ROOT / "formal" / "MetaAuditor.lean"
        build = compile_meta_auditor_olean(meta_file, cls.olean_dir, lean_bin=cls.lean_bin)
        if not build["ok"]:
            raise RuntimeError(f"Failed to compile MetaAuditor.lean: {build}")

    @classmethod
    def tearDownClass(cls) -> None:
        if cls.tmp_ctx is not None:
            cls.tmp_ctx.cleanup()

    def _require_lean(self) -> tuple[str, Path]:
        if self.lean_bin is None or self.olean_dir is None:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1":
                self.fail("Lean binary required when PROOFGATE_REQUIRE_LEAN_TESTS=1")
            self.skipTest("Lean 4 binary not available in this environment")
        return self.lean_bin, self.olean_dir

    def test_clean_sample_compiles_with_assert_no_sorry(self) -> None:
        lb, odir = self._require_lean()
        clean_file = REPO_ROOT / "formal" / "MetaAuditorCleanSample.lean"
        env = dict(os.environ, LEAN_PATH=str(odir))
        proc = subprocess.run(
            [lb, "--trust=0", "-DwarningAsError=true", str(clean_file)],
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, f"stdout={proc.stdout}\nstderr={proc.stderr}")
        self.assertIn("META_AUDITOR_CLEAN", proc.stdout)
        self.assertNotIn("META_AUDITOR_SORRY_DETECTED", proc.stdout + proc.stderr)

    def test_sorry_sample_fails_specifically_due_to_assert_no_sorry(self) -> None:
        lb, odir = self._require_lean()
        sorry_file = REPO_ROOT / "tests" / "fixtures" / "meta_auditor_sorry_sample.lean"
        env = dict(os.environ, LEAN_PATH=str(odir))
        proc = subprocess.run(
            [lb, "--trust=0", str(sorry_file)],
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        combined = proc.stdout + "\n" + proc.stderr
        self.assertNotEqual(proc.returncode, 0, "Expected #assert_no_sorry to fail compilation on sorry sample")
        self.assertIn("META_AUDITOR_SORRY_DETECTED", combined)
        self.assertIn("llm_incomplete_claim", combined)
        self.assertIn("sorryAx", combined)
        error_lines = [ln for ln in combined.splitlines() if "error:" in ln or "error(" in ln]
        self.assertEqual(len(error_lines), 1, f"Expected exactly 1 error from #assert_no_sorry, got: {error_lines}")

    def test_transitive_sorry_caught_by_assert_no_sorry(self) -> None:
        lb, odir = self._require_lean()
        res = run_meta_auditor_compile_gate(
            TRANSITIVE_SORRY_PROOF, olean_dir=odir, lean_bin=lb, warning_as_error=False
        )
        self.assertFalse(res["passed"])
        self.assertEqual(res["primary_code"], "REJECT_META_AUDITOR_SORRY_DETECTED")
        self.assertTrue(res["sorry_detected"])
        self.assertIn("main_calling_helper", str(res["stdout"]) + str(res["stderr"]))

    def test_joint_pipeline_gate1_llm_and_gate2_end_to_end(self) -> None:
        """Jointly verify Gate 1 (AST prescreen) + LLM judge + Gate 2 (MetaAuditor #assert_no_sorry)."""
        lb, odir = self._require_lean()
        llm_calls: list[str] = []

        def permissive_llm_judge(src: str) -> dict[str, object]:
            llm_calls.append(src)
            return {"approved": True, "verdict": "ACCEPT", "score": 0.98}

        def gate2_compile(src: str) -> dict[str, object]:
            return run_meta_auditor_compile_gate(src, olean_dir=odir, lean_bin=lb, warning_as_error=False)

        v_clean = evaluate_proofgate_v21_pipeline(
            CLEAN_PURE_INIT_PROOF,
            permissive_llm_judge,
            compile_gate_fn=gate2_compile,
            candidate_id="joint-clean",
        )
        self.assertEqual(v_clean.verdict, "ACCEPT", v_clean.to_dict())
        self.assertEqual(v_clean.primary_code, "PROOFGATE_V21_JOINT_ACCEPT")
        self.assertTrue(v_clean.llm_judge_called)
        self.assertTrue(v_clean.compile_gate_called)
        self.assertEqual(len(llm_calls), 1)

        v_289 = evaluate_proofgate_v21_pipeline(
            PGV4_289_UNFAITHFUL,
            permissive_llm_judge,
            compile_gate_fn=gate2_compile,
            candidate_id="joint-pgv4-289",
        )
        self.assertEqual(v_289.verdict, "REJECT")
        self.assertEqual(v_289.stage, "AST_PRESCREEN_A3")
        self.assertFalse(v_289.llm_judge_called)
        self.assertFalse(v_289.compile_gate_called)
        self.assertEqual(len(llm_calls), 1)

        v_290 = evaluate_proofgate_v21_pipeline(
            PGV4_290_UNFAITHFUL,
            permissive_llm_judge,
            compile_gate_fn=gate2_compile,
            candidate_id="joint-pgv4-290",
        )
        self.assertEqual(v_290.verdict, "REJECT")
        self.assertEqual(v_290.stage, "AST_PRESCREEN_A3")
        self.assertFalse(v_290.llm_judge_called)
        self.assertFalse(v_290.compile_gate_called)
        self.assertEqual(len(llm_calls), 1)

        v_sorry = evaluate_proofgate_v21_pipeline(
            SORRY_CLEAN_SYNTAX_PROOF,
            permissive_llm_judge,
            compile_gate_fn=gate2_compile,
            candidate_id="joint-sorry",
        )
        self.assertEqual(v_sorry.verdict, "REJECT", v_sorry.to_dict())
        self.assertEqual(v_sorry.stage, "META_AUDITOR_COMPILE")
        self.assertEqual(v_sorry.primary_code, "REJECT_META_AUDITOR_SORRY_DETECTED")
        self.assertTrue(v_sorry.llm_judge_called)
        self.assertTrue(v_sorry.compile_gate_called)
        self.assertEqual(len(llm_calls), 2)

    def test_ci_wiring_and_zero_ascii36_hygiene(self) -> None:
        for rel in (
            "benchmarks/proofgate_v21/ast_prescreen_a3.py",
            "formal/MetaAuditor.lean",
            "formal/MetaAuditorCleanSample.lean",
            "tests/fixtures/meta_auditor_sorry_sample.lean",
            "tests/test_proofgate_v21_ast_prescreen_and_meta_auditor.py",
            "proofgate/llm_score_lean_gate.py",
        ):
            fpath = REPO_ROOT / rel
            self.assertTrue(fpath.is_file(), f"Missing file: {rel}")
            self.assertEqual(fpath.read_bytes().count(36), 0, f"ASCII 36 found in {rel}")

        ci_yml = (REPO_ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        self.assertIn("formal/MetaAuditor.lean", ci_yml)
        self.assertIn("formal/MetaAuditorCleanSample.lean", ci_yml)
        self.assertIn("tests/fixtures/meta_auditor_sorry_sample.lean", ci_yml)
        self.assertIn("META_AUDITOR_SORRY_DETECTED", ci_yml)
        self.assertIn("tests.test_proofgate_v21_ast_prescreen_and_meta_auditor", ci_yml)


if __name__ == "__main__":
    unittest.main()
