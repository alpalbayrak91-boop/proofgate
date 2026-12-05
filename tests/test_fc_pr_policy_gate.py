# SPDX-License-Identifier: MIT
"""Unit tests for tools/proofgate_fc_pr_policy_gate.py (PR #9284 & #9290 profiles)."""

import os
import unittest

import proofgate.fc_pr_policy_gate as gate


def _make_long_proof(name: str, lines: int) -> str:
    body = "\n".join(f"  have h{i} : True := trivial" for i in range(lines))
    return (
        "@[category research solved, AMS 5]\n"
        f"theorem {name} : True := by\n"
        f"{body}\n"
        "  trivial\n"
    )


class TestProofGateFCPRPolicyGate(unittest.TestCase):
    def test_pr9284_erdos210_700_line_inline_rejected(self) -> None:
        src = _make_long_proof("erdos_210.variants.seven", 700)
        rep = gate.analyze_lean_source(src, "FormalConjectures/ErdosProblems/210.lean")
        self.assertFalse(rep.passed)
        codes = {v.code for v in rep.violations}
        self.assertIn("LONG_INLINE_PROOF_REJECTED", codes)
        self.assertGreater(rep.max_proof_lines, 50)

    def test_pr9290_erdos395_320_line_inline_rejected(self) -> None:
        src = _make_long_proof("erdos_395.variants.sharp", 320)
        rep = gate.analyze_lean_source(src, "FormalConjectures/ErdosProblems/395.lean")
        self.assertFalse(rep.passed)
        codes = {v.code for v in rep.violations}
        self.assertIn("LONG_INLINE_PROOF_REJECTED", codes)
        self.assertGreater(rep.max_proof_lines, 50)

    def test_valid_palomar_external_stub_passes(self) -> None:
        src = (
            '@[category research solved, AMS 5 51,\n'
            '  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000099&version=1"]\n'
            'theorem erdos_210.variants.seven : True := by\n'
            '  sorry\n'
        )
        rep = gate.analyze_lean_source(src, "FormalConjectures/ErdosProblems/210.lean")
        self.assertTrue(rep.passed)
        self.assertEqual(len(rep.violations), 0)
        self.assertTrue(rep.declarations[0].preserves_by_sorry)

    def test_short_clean_inline_proof_passes(self) -> None:
        src = (
            "@[category textbook, AMS 5]\n"
            "theorem short_lemma : True := by\n"
            "  trivial\n"
        )
        rep = gate.analyze_lean_source(src, "FormalConjectures/ErdosProblems/999.lean")
        self.assertTrue(rep.passed)
        self.assertEqual(len(rep.violations), 0)

    def test_soft_warning_between_26_and_50_lines(self) -> None:
        src = _make_long_proof("medium_lemma", 30)
        rep = gate.analyze_lean_source(src, "FormalConjectures/ErdosProblems/998.lean")
        self.assertTrue(rep.passed)
        codes = {v.code for v in rep.violations}
        self.assertIn("PROOF_NEAR_LINE_LIMIT", codes)

    def test_mathlib_for_mathlib_exempt_from_line_limit(self) -> None:
        src = _make_long_proof("helper_big", 120)
        rep = gate.analyze_lean_source(
            src, "FormalConjecturesForMathlib/Combinatorics/Helper.lean"
        )
        self.assertTrue(rep.passed)
        self.assertTrue(rep.declarations[0].is_mathlib_exempt)

    def test_invalid_palomar_url_rejected(self) -> None:
        src = (
            '@[category research solved, AMS 5,\n'
            '  formal_proof using lean4 at "https://github.com/user/repo"]\n'
            'theorem bad_url : True := by\n'
            '  sorry\n'
        )
        rep = gate.analyze_lean_source(src, "FormalConjectures/ErdosProblems/100.lean")
        self.assertFalse(rep.passed)
        self.assertIn("INVALID_PALOMAR_URL", {v.code for v in rep.violations})

    def test_forbidden_tokens_rejected_but_comments_ignored(self) -> None:
        clean_comment = "-- native_decide and sorryAx in comment\ntheorem ok : True := by\n  trivial\n"
        rep_ok = gate.analyze_lean_source(clean_comment, "FormalConjectures/ErdosProblems/1.lean")
        self.assertTrue(rep_ok.passed)

        bad_code = "axiom badAx : False\ntheorem bad : True := by\n  native_decide\n"
        rep_bad = gate.analyze_lean_source(bad_code, "FormalConjectures/ErdosProblems/2.lean")
        self.assertFalse(rep_bad.passed)
        self.assertIn("native_decide", rep_bad.forbidden_tokens)
        self.assertIn("axiom ", rep_bad.forbidden_tokens)

    def test_type_of_check_extraction_and_enforcement(self) -> None:
        with_typeof = "theorem check_stmt (h : True) : type_of% @Erdos210.erdos_210.variants.seven := h\n"
        rep = gate.analyze_lean_source(with_typeof, "Check.lean", require_type_of=True)
        self.assertTrue(rep.passed)
        self.assertIn("Erdos210.erdos_210.variants.seven", rep.type_of_targets)

        missing = "theorem no_check : True := trivial\n"
        rep2 = gate.analyze_lean_source(missing, "Check.lean", require_type_of=True)
        self.assertFalse(rep2.passed)
        self.assertIn("MISSING_TYPE_OF_CHECK", {v.code for v in rep2.violations})

    def test_unified_diff_evaluation(self) -> None:
        diff = (
            "diff --git a/FormalConjectures/ErdosProblems/395.lean b/FormalConjectures/ErdosProblems/395.lean\n"
            "--- a/FormalConjectures/ErdosProblems/395.lean\n"
            "+++ b/FormalConjectures/ErdosProblems/395.lean\n"
            "@@ -1,1 +1,4 @@\n"
            '+@[category research solved, AMS 5 60, formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000100"]\n'
            "+theorem erdos_395.variants.sharp : True := by\n"
            "+  sorry\n"
        )
        pr_rep = gate.analyze_unified_diff(diff)
        self.assertTrue(pr_rep.passed)
        self.assertEqual(pr_rep.error_count, 0)

    def test_opsec_no_dollar_sign(self) -> None:
        for mod_file in (getattr(gate, "__file__", None), globals().get("__file__")):
            if mod_file and os.path.isfile(mod_file):
                with open(mod_file, "r", encoding="utf-8") as fh:
                    self.assertNotIn(chr(36), fh.read())


if __name__ == "__main__":
    unittest.main(verbosity=2)
