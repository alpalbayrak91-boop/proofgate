# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate v8.5.5 isolateDom .app contravariant polarity
isolation (Or/And/Iff/Not/Ne goals) and dependent existential/subtype/PSigma
wrapper extraction while preserving 17/17 formal soundness receipts.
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


class TestProofGateV85IsolateDomAppPolarityExistsWrap(unittest.TestCase):
    def test_01_static_tokens_and_hygiene(self) -> None:
        v85_path = ROOT / "formal" / "ProofGateV85MetaAuditAndExternTrustSoundness.lean"
        v85_text = v85_path.read_text(encoding="utf-8")
        self.assertEqual(v85_text.count(chr(36)), 0)
        self.assertEqual(audit_lean_source_inv10b(v85_text), [])
        for token in (
            "PG85AppPolarityExistsWrapCorpus",
            "clean_p1_goal_or_imp_zero",
            "clean_p2_goal_and_imp_zero",
            "clean_p3_goal_iff_imp_zero",
            "clean_p4_goal_dneg_nezero",
            "clean_p5_goal_ne_zero",
            "clean_p6_goal_or_imp_neg_class",
            "clean_p7_exists_inner_witness_zero",
            "clean_p8_subtype_inner_witness_zero",
            "bad_p1_exists_eq_zero",
            "bad_p2_exists_neg_class",
            "bad_p3_subtype_eq_zero",
            "bad_p4_subtype_neg_class",
            "bad_p5_psigma_eq_zero",
            "bad_p6_psigma_neg_class",
            "PG85_APP_POLARITY_EXISTS_WRAP_JSON:",
        ):
            self.assertIn(token, v85_text, f"Missing app-polarity/exists-wrap token: {token}")
        self_txt = pathlib.Path(__file__).resolve().read_text(encoding="utf-8")
        self.assertEqual(self_txt.count(chr(36)), 0)
        n_assert = sum(1 for n in ast.walk(ast.parse(self_txt)) if isinstance(n, ast.Assert))
        self.assertEqual(n_assert, 0)

    def test_02_live_lean_app_polarity_exists_wrap_and_17_of_17_receipt(self) -> None:
        if not REQUIRE_LEAN:
            self.skipTest("Set PROOFGATE_REQUIRE_LEAN_TESTS=1 to run live Lean app-polarity/exists-wrap check")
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
        app_lines = [ln for ln in res.stdout.splitlines() if ln.startswith("PG85_APP_POLARITY_EXISTS_WRAP_JSON:")]
        self.assertEqual(len(app_lines), 1)
        receipt = json.loads(app_lines[0].split("PG85_APP_POLARITY_EXISTS_WRAP_JSON:", 1)[1])
        self.assertEqual(receipt["app_bad_total"], 6)
        self.assertEqual(receipt["app_bad_caught"], 6)
        self.assertEqual(receipt["app_clean_total"], 8)
        self.assertEqual(receipt["app_clean_fp"], 0)
        self.assertTrue(receipt["app_all_ok"])


if __name__ == "__main__":
    unittest.main()
