# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate v8.5.3 isolateDom double-negation and
wrapper-polarity hardening (Empty-based double negation, True/Unit->P,
And/Iff-True/triple-negated class contradictions) while preserving 7/7
contravariant clean targets and 17/17 formal soundness receipts.
"""
from __future__ import annotations

import ast
import json
import os
import pathlib
import shutil
import subprocess
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.proofgate_v85_meta_extern_guard import audit_lean_source_inv10b  # noqa: E402

_ELAN_LEAN = pathlib.Path.home() / ".elan" / "bin" / "lean"
LEAN_BIN = shutil.which("lean") or (str(_ELAN_LEAN) if _ELAN_LEAN.exists() else None)
REQUIRE_LEAN = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "0") == "1"


class TestProofGateV85IsolateDomDnegWrapHardening(unittest.TestCase):
    def test_01_static_tokens_and_hygiene(self) -> None:
        v85_path = ROOT / "formal" / "ProofGateV85MetaAuditAndExternTrustSoundness.lean"
        v85_text = v85_path.read_text(encoding="utf-8")
        self.assertEqual(v85_text.count(chr(36)), 0)
        self.assertEqual(audit_lean_source_inv10b(v85_text), [])
        for token in (
            "extractNegatedClassHeads",
            "bad_m1_empty_double_neg_ef",
            "bad_m2_empty_double_neg_fe",
            "bad_m4_and_neg_class",
            "bad_m5_iff_neg_class",
            "bad_m6_true_imp_eq_zero",
            "bad_m7_triple_neg_class",
            "clean_m1_imp_from_empty_zero",
            "clean_m2_and_neg_nezero_with_zero",
            "clean_m3_true_imp_ne_zero",
            "PG85_DNEG_WRAP_MUTATION_JSON:",
        ):
            self.assertIn(token, v85_text, f"Missing dneg/wrap hardening token: {token}")
        self_txt = pathlib.Path(__file__).resolve().read_text(encoding="utf-8")
        self.assertEqual(self_txt.count(chr(36)), 0)
        n_assert = sum(1 for n in ast.walk(ast.parse(self_txt)) if isinstance(n, ast.Assert))
        self.assertEqual(n_assert, 0)

    def test_02_live_lean_dneg_wrap_and_17_of_17_receipt(self) -> None:
        if not REQUIRE_LEAN:
            self.skipTest("Set PROOFGATE_REQUIRE_LEAN_TESTS=1 to run live Lean dneg/wrap check")
        if not LEAN_BIN:
            self.fail("lean binary required when PROOFGATE_REQUIRE_LEAN_TESTS=1")
        v85_path = ROOT / "formal" / "ProofGateV85MetaAuditAndExternTrustSoundness.lean"
        res = subprocess.run(
            [LEAN_BIN, "--trust=0", "-DwarningAsError=true", str(v85_path)],
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(res.returncode, 0, f"Lean compile failed: {res.stderr}\n{res.stdout}")
        axiom_lines = [ln for ln in res.stdout.splitlines() if "PG85FormalSoundness.t" in ln]
        self.assertEqual(len(axiom_lines), 17)
        for ln in axiom_lines:
            self.assertNotIn("sorryAx", ln)
        mut_lines = [ln for ln in res.stdout.splitlines() if ln.startswith("PG85_DNEG_WRAP_MUTATION_JSON:")]
        self.assertEqual(len(mut_lines), 1)
        receipt = json.loads(mut_lines[0].split("PG85_DNEG_WRAP_MUTATION_JSON:", 1)[1])
        self.assertEqual(receipt["mut_bad_total"], 6)
        self.assertEqual(receipt["mut_bad_caught"], 6)
        self.assertEqual(receipt["mut_clean_total"], 7)
        self.assertEqual(receipt["mut_clean_fp"], 0)
        self.assertTrue(receipt["mut_all_ok"])


if __name__ == "__main__":
    unittest.main()
