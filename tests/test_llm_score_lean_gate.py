# SPDX-License-Identifier: MIT
"""Tests for mandatory Lean 4.36.0 (--trust=0, -DwarningAsError=true, 0 sorry) gating over LLM/heuristic scores."""
from __future__ import annotations

import json
import os
import pathlib
import tempfile
import unittest

from proofgate.leanchecker_bridge import KernelReplayResult, discover_lean_toolchain
from proofgate.llm_score_lean_gate import (
    CandidateScoreInput,
    evaluate_candidates_with_lean436_gate,
    export_llm_score_lean_gate_sarif_v210,
    extract_lean_version_from_toolchain,
    parse_axioms_from_lean_stdout,
    run_self_test,
    verify_candidate_with_mandatory_lean436_gate,
)

CLEAN_LEAN_PROOF = "\n".join(
    [
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "theorem nat_add_zero_id (n : Nat) : n + 0 = n := rfl",
        "#print axioms nat_add_zero_id",
    ]
)

SORRY_LEAN_PROOF = "\n".join(
    [
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "theorem fake_claim : 1 = 2 := by sorry",
        "#print axioms fake_claim",
    ]
)


def _make_replay_stub(
    *,
    verdict: str = "ACCEPT",
    primary_code: str = "KERNEL_REPLAY_ACCEPT",
    violations: list[str] | None = None,
    lean_rc: int | None = 0,
    leanchecker_rc: int | None = 0,
    toolchain: str | None = "leanprover--lean4---v4.36.0",
    stdout_full: str = "'nat_add_zero_id' does not depend on any axioms\n",
):
    def _stub(*args, **kwargs) -> KernelReplayResult:
        return KernelReplayResult(
            verdict=verdict,
            primary_code=primary_code,
            violations=list(violations or []),
            lean_rc=lean_rc,
            leanchecker_rc=leanchecker_rc,
            fresh=bool(kwargs.get("fresh", False)),
            toolchain=toolchain,
            stdout_full=stdout_full,
        )

    return _stub


class TestLlmScoreMandatoryLean436Gate(unittest.TestCase):
    def test_high_llm_and_heuristic_scores_alone_are_rejected_without_lean_proof(self) -> None:
        cand = CandidateScoreInput(
            candidate_id="llm-perfect-no-lean",
            llm_score=1.0,
            heuristic_score_bps=10_000,
            llm_verdict="ACCEPT",
            lean_source=None,
        )
        res = verify_candidate_with_mandatory_lean436_gate(
            cand, replay_fn=_make_replay_stub()
        )
        self.assertFalse(res.approved)
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(res.primary_code, "REJECT_LLM_SCORE_ONLY_UNVERIFIED")
        self.assertTrue(res.llm_score_passed)
        self.assertTrue(res.heuristic_score_passed)
        self.assertFalse(res.lean_gate_passed)
        self.assertTrue(res.score_only_bypass_blocked)

    def test_sorry_proof_rejected_even_with_perfect_llm_and_heuristic_scores(self) -> None:
        called = {"count": 0}

        def _spy_replay(*args, **kwargs):
            called["count"] += 1
            return _make_replay_stub()(*args, **kwargs)

        cand = CandidateScoreInput(
            candidate_id="llm-perfect-with-sorry",
            llm_score=0.99,
            heuristic_score_bps=9950,
            llm_verdict="APPROVE",
            lean_source=SORRY_LEAN_PROOF,
        )
        res = verify_candidate_with_mandatory_lean436_gate(cand, replay_fn=_spy_replay)
        self.assertFalse(res.approved)
        self.assertEqual(res.primary_code, "REJECT_STATIC_SORRY_OR_BYPASS")
        self.assertEqual(res.sorry_count, 1)
        self.assertTrue(res.score_only_bypass_blocked)
        self.assertEqual(called["count"], 0)

    def test_nonzero_trust_level_and_disabled_warning_as_error_rejected(self) -> None:
        res_trust = verify_candidate_with_mandatory_lean436_gate(
            CandidateScoreInput(
                candidate_id="bad-trust",
                llm_score=1.0,
                heuristic_score_bps=10_000,
                llm_verdict="ACCEPT",
                lean_source=CLEAN_LEAN_PROOF,
                trust_level=1,
                warning_as_error=True,
            ),
            replay_fn=_make_replay_stub(),
        )
        self.assertFalse(res_trust.approved)
        self.assertEqual(res_trust.primary_code, "REJECT_UNTRUSTED_LEAN_FLAGS")

        res_wae = verify_candidate_with_mandatory_lean436_gate(
            CandidateScoreInput(
                candidate_id="bad-wae",
                llm_score=1.0,
                heuristic_score_bps=10_000,
                llm_verdict="ACCEPT",
                lean_source=CLEAN_LEAN_PROOF,
                trust_level=0,
                warning_as_error=False,
            ),
            replay_fn=_make_replay_stub(),
        )
        self.assertFalse(res_wae.approved)
        self.assertEqual(res_wae.primary_code, "REJECT_UNTRUSTED_LEAN_FLAGS")

    def test_lean_version_below_436_is_rejected(self) -> None:
        cand = CandidateScoreInput(
            candidate_id="old-lean-435",
            llm_score=0.95,
            heuristic_score_bps=9200,
            llm_verdict="ACCEPT",
            lean_source=CLEAN_LEAN_PROOF,
        )
        res = verify_candidate_with_mandatory_lean436_gate(
            cand,
            replay_fn=_make_replay_stub(toolchain="leanprover--lean4---v4.35.0"),
        )
        self.assertFalse(res.approved)
        self.assertEqual(res.primary_code, "REJECT_LEAN_VERSION_BELOW_436")
        self.assertTrue(res.score_only_bypass_blocked)

    def test_missing_toolchain_never_approves_fail_closed(self) -> None:
        cand = CandidateScoreInput(
            candidate_id="missing-toolchain",
            llm_score=1.0,
            heuristic_score_bps=10_000,
            llm_verdict="ACCEPT",
            lean_source=CLEAN_LEAN_PROOF,
        )
        res = verify_candidate_with_mandatory_lean436_gate(
            cand,
            require_toolchain=False,
            replay_fn=_make_replay_stub(
                verdict="SKIPPED_NO_TOOLCHAIN",
                primary_code="SKIPPED_NO_TOOLCHAIN",
                lean_rc=None,
                leanchecker_rc=None,
                toolchain=None,
                stdout_full="",
            ),
        )
        self.assertFalse(res.approved)
        self.assertEqual(res.primary_code, "REJECT_MISSING_LEAN_TOOLCHAIN")

    def test_lean_compile_or_leanchecker_failure_rejected(self) -> None:
        cand = CandidateScoreInput(
            candidate_id="compile-fail",
            llm_score=0.99,
            heuristic_score_bps=9900,
            llm_verdict="ACCEPT",
            lean_source=CLEAN_LEAN_PROOF,
        )
        res = verify_candidate_with_mandatory_lean436_gate(
            cand,
            replay_fn=_make_replay_stub(
                verdict="REJECT",
                primary_code="REJECT_LEAN_COMPILE",
                violations=["REJECT_LEAN_COMPILE"],
                lean_rc=1,
                leanchecker_rc=None,
            ),
        )
        self.assertFalse(res.approved)
        self.assertEqual(res.primary_code, "REJECT_LEAN_KERNEL_GATE_FAILED")

    def test_sorry_ax_or_custom_axiom_in_print_axioms_stdout_rejected(self) -> None:
        cand = CandidateScoreInput(
            candidate_id="sorryax-stdout",
            llm_score=1.0,
            heuristic_score_bps=10_000,
            llm_verdict="ACCEPT",
            lean_source=CLEAN_LEAN_PROOF,
        )
        res_sorry = verify_candidate_with_mandatory_lean436_gate(
            cand,
            replay_fn=_make_replay_stub(
                stdout_full="'nat_add_zero_id' depends on axioms: [propext, sorryAx]\n"
            ),
        )
        self.assertFalse(res_sorry.approved)
        self.assertEqual(res_sorry.primary_code, "REJECT_NONSTANDARD_OR_SORRY_AXIOM")
        self.assertEqual(res_sorry.sorry_count, 1)
        self.assertIn("sorryAx", res_sorry.nonstandard_axioms)

        res_custom = verify_candidate_with_mandatory_lean436_gate(
            cand,
            replay_fn=_make_replay_stub(
                stdout_full="'nat_add_zero_id' depends on axioms: [propext, MyCustomAxiom]\n"
            ),
        )
        self.assertFalse(res_custom.approved)
        self.assertEqual(res_custom.primary_code, "REJECT_NONSTANDARD_OR_SORRY_AXIOM")
        self.assertIn("MyCustomAxiom", res_custom.nonstandard_axioms)

    def test_bool_and_nan_score_spoofing_rejected(self) -> None:
        res_bool = verify_candidate_with_mandatory_lean436_gate(
            CandidateScoreInput(
                candidate_id="bool-spoof",
                llm_score=True,  # type: ignore[arg-type]
                heuristic_score_bps=9000,
                lean_source=CLEAN_LEAN_PROOF,
            ),
            replay_fn=_make_replay_stub(),
        )
        self.assertFalse(res_bool.approved)
        self.assertEqual(res_bool.primary_code, "REJECT_INVALID_SCORE_TYPE")

        res_nan = verify_candidate_with_mandatory_lean436_gate(
            CandidateScoreInput(
                candidate_id="nan-spoof",
                llm_score=float("nan"),
                heuristic_score_bps=9000,
                lean_source=CLEAN_LEAN_PROOF,
            ),
            replay_fn=_make_replay_stub(),
        )
        self.assertFalse(res_nan.approved)
        self.assertEqual(res_nan.primary_code, "REJECT_INVALID_SCORE_TYPE")

    def test_valid_lean436_candidate_accepted_and_sarif_zero_chr36(self) -> None:
        captured: dict[str, object] = {}

        def _capture_replay(path, **kwargs):
            captured["trust_level"] = kwargs.get("trust_level")
            captured["warning_as_error"] = kwargs.get("warning_as_error")
            return _make_replay_stub(
                stdout_full="'nat_add_zero_id' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            )(path, **kwargs)

        cand = CandidateScoreInput(
            candidate_id="valid-436",
            llm_score=0.96,
            heuristic_score_bps=9400,
            llm_verdict="ACCEPT",
            lean_source=CLEAN_LEAN_PROOF,
        )
        res = verify_candidate_with_mandatory_lean436_gate(cand, replay_fn=_capture_replay)
        self.assertTrue(res.approved)
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertEqual(res.primary_code, "LEAN436_GATE_ACCEPT")
        self.assertEqual(res.lean_version, "4.36.0")
        self.assertEqual(res.sorry_count, 0)
        self.assertEqual(captured["trust_level"], 0)
        self.assertIs(captured["warning_as_error"], True)

        # Batch + SARIF v2.1.0 + self-test
        batch = evaluate_candidates_with_lean436_gate(
            [
                CandidateScoreInput(
                    candidate_id="bypass-1",
                    llm_score=1.0,
                    heuristic_score_bps=10_000,
                    lean_source=None,
                ),
                cand,
            ],
            replay_fn=_capture_replay,
        )
        self.assertEqual(batch["verdict"], "REJECT")
        self.assertEqual(batch["accepted_count"], 1)
        self.assertEqual(batch["rejected_count"], 1)
        self.assertEqual(batch["score_only_bypass_blocked_count"], 1)

        sarif = export_llm_score_lean_gate_sarif_v210(
            verify_candidate_with_mandatory_lean436_gate(
                CandidateScoreInput(
                    candidate_id="bypass-sarif",
                    llm_score=1.0,
                    heuristic_score_bps=10_000,
                    lean_source=None,
                ),
                replay_fn=_capture_replay,
            )
        )
        sarif_raw = json.dumps(sarif)
        self.assertNotIn(chr(36), sarif_raw)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(sarif["runs"][0]["results"][0]["ruleId"], "PG-LLM-LEAN-001")

        st = run_self_test()
        self.assertEqual(st["verdict"], "ACCEPT")

    def test_helpers_and_optional_live_lean436_replay(self) -> None:
        self.assertEqual(
            extract_lean_version_from_toolchain("leanprover--lean4---v4.36.0"),
            (4, 36, 0),
        )
        self.assertIsNone(extract_lean_version_from_toolchain("v4.٣٦.0"))
        ax, nonstd, saw_sorry, cnt = parse_axioms_from_lean_stdout(
            "'t1' does not depend on any axioms\n't2' depends on axioms: [propext, Quot.sound]\n"
        )
        self.assertEqual(ax, ["propext", "Quot.sound"])
        self.assertEqual(nonstd, [])
        self.assertFalse(saw_sorry)
        self.assertEqual(cnt, 2)

        tc = discover_lean_toolchain()
        if tc is None:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1":
                self.fail("Expected Lean 4.36.0 toolchain when PROOFGATE_REQUIRE_LEAN_TESTS=1")
            return
        ver = extract_lean_version_from_toolchain(tc.toolchain_name)
        if ver is not None and ver >= (4, 36, 0):
            with tempfile.TemporaryDirectory() as td:
                p = pathlib.Path(td) / "LiveOk.lean"
                p.write_text(CLEAN_LEAN_PROOF + "\n", encoding="utf-8")
                live_ok = verify_candidate_with_mandatory_lean436_gate(
                    CandidateScoreInput(
                        candidate_id="live-436-ok",
                        llm_score=0.99,
                        heuristic_score_bps=9900,
                        llm_verdict="ACCEPT",
                        lean_path=str(p),
                    )
                )
                self.assertTrue(live_ok.approved, live_ok.to_dict())


    def test_multiline_wrapped_clean_axioms_accepted(self) -> None:
        """Regression PG-LLM-AX-WRAP-01: Lean 4.36.0 80-col wrapped #print axioms must parse."""
        wrapped_clean = (
            "'ProofGateLlmScoreLean436Gate.below_lean_436_minor_always_rejects' "
            "depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        )
        ax, nonstd, saw_sorry, cnt = parse_axioms_from_lean_stdout(wrapped_clean)
        self.assertEqual(ax, ["propext", "Classical.choice", "Quot.sound"])
        self.assertEqual(nonstd, [])
        self.assertFalse(saw_sorry)
        self.assertEqual(cnt, 1)

        def _mock_wrapped_clean(*args: Any, **kwargs: Any) -> KernelReplayResult:
            return KernelReplayResult(
                verdict="ACCEPT",
                primary_code="KERNEL_REPLAY_ACCEPT",
                violations=[],
                lean_rc=0,
                leanchecker_rc=0,
                fresh=False,
                toolchain="leanprover--lean4---v4.36.0",
                stdout_full=wrapped_clean,
            )

        res = verify_candidate_with_mandatory_lean436_gate(
            CandidateScoreInput(
                candidate_id="wrapped-clean-436",
                llm_score=0.99,
                heuristic_score_bps=9800,
                llm_verdict="ACCEPT",
                lean_source=CLEAN_LEAN_PROOF,
            ),
            replay_fn=_mock_wrapped_clean,
        )
        self.assertTrue(res.approved, res.to_dict())
        self.assertEqual(res.primary_code, "LEAN436_GATE_ACCEPT")
        self.assertEqual(res.axioms_found, ["propext", "Classical.choice", "Quot.sound"])

    def test_multiline_wrapped_sorry_or_custom_axiom_bypass_rejected(self) -> None:
        """Regression PG-LLM-AX-WRAP-01: wrapped sorryAx/custom axiom after clean theorem must REJECT."""
        wrapped_bypass = (
            "'ok' does not depend on any axioms\n"
            "'VeryLongNamespace.very_long_theorem_name_exceeding_eighty_columns' "
            "depends on axioms: [propext,\n sorryAx,\n EvilCustomAxiom]\n"
        )
        ax, nonstd, saw_sorry, cnt = parse_axioms_from_lean_stdout(wrapped_bypass)
        self.assertTrue(saw_sorry)
        self.assertIn("sorryAx", nonstd)
        self.assertIn("EvilCustomAxiom", nonstd)
        self.assertEqual(cnt, 2)

        def _mock_wrapped_bypass(*args: Any, **kwargs: Any) -> KernelReplayResult:
            return KernelReplayResult(
                verdict="ACCEPT",
                primary_code="KERNEL_REPLAY_ACCEPT",
                violations=[],
                lean_rc=0,
                leanchecker_rc=0,
                fresh=False,
                toolchain="leanprover--lean4---v4.36.0",
                stdout_full=wrapped_bypass,
            )

        res = verify_candidate_with_mandatory_lean436_gate(
            CandidateScoreInput(
                candidate_id="wrapped-bypass-436",
                llm_score=1.0,
                heuristic_score_bps=10_000,
                llm_verdict="ACCEPT",
                lean_source=CLEAN_LEAN_PROOF,
            ),
            replay_fn=_mock_wrapped_bypass,
        )
        self.assertFalse(res.approved)
        self.assertEqual(res.primary_code, "REJECT_NONSTANDARD_OR_SORRY_AXIOM")
        self.assertIn("REJECT_SORRY_AX_IN_KERNEL_STDOUT", res.violations)
        self.assertIn("EvilCustomAxiom", res.nonstandard_axioms)

    def test_truncated_axioms_block_rejected_fail_closed(self) -> None:
        """Regression PG-LLM-AX-WRAP-01: unclosed/truncated depends-on-axioms block must REJECT."""
        truncated = (
            "'ok' does not depend on any axioms\n"
            "'Long.thm' depends on axioms: [propext,\n Classical.choice"
        )
        _ax, nonstd, _saw_sorry, _cnt = parse_axioms_from_lean_stdout(truncated)
        self.assertIn("<truncated_or_malformed_axioms_block>", nonstd)

        def _mock_truncated(*args: Any, **kwargs: Any) -> KernelReplayResult:
            return KernelReplayResult(
                verdict="ACCEPT",
                primary_code="KERNEL_REPLAY_ACCEPT",
                violations=[],
                lean_rc=0,
                leanchecker_rc=0,
                fresh=False,
                toolchain="leanprover--lean4---v4.36.0",
                stdout_full=truncated,
            )

        res = verify_candidate_with_mandatory_lean436_gate(
            CandidateScoreInput(
                candidate_id="truncated-ax-436",
                llm_score=1.0,
                heuristic_score_bps=10_000,
                llm_verdict="ACCEPT",
                lean_source=CLEAN_LEAN_PROOF,
            ),
            replay_fn=_mock_truncated,
        )
        self.assertFalse(res.approved)
        self.assertEqual(res.primary_code, "REJECT_NONSTANDARD_OR_SORRY_AXIOM")

if __name__ == "__main__":
    unittest.main()
