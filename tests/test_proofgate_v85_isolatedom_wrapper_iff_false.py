# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate v8.5.4 isolateDom wrapper and Iff-False
hardening (PLift/ULift, PProd/Prod, Or-with-False, Iff-with-False) while
preserving safe controls and 17/17 formal soundness receipts.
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


class TestProofGateV85IsolateDomWrapperIffFalse(unittest.TestCase):
    def test_01_static_tokens_and_hygiene(self) -> None:
        v85_path = ROOT / "formal" / "ProofGateV85MetaAuditAndExternTrustSoundness.lean"
        v85_text = v85_path.read_text(encoding="utf-8")
        self.assertEqual(v85_text.count(chr(36)), 0)
        self.assertEqual(audit_lean_source_inv10b(v85_text), [])
        for token in (
            "bad_n1_plift_eq_zero",
            "bad_n2_plift_neg_class",
            "bad_n3_or_false_eq_zero",
            "bad_n4_or_false_neg_class",
            "bad_n5_pprod_eq_zero",
            "bad_n6_iff_false_ne_zero",
            "bad_n7_iff_false_class",
            "clean_n1_or_real_disj",
            "clean_n2_iff_false_eq_zero",
            "clean_n3_plift_ne_zero",
            "clean_n4_plift_neg_nezero_at_zero",
            "PG85_WRAPPER_IFF_FALSE_JSON:",
        ):
            self.assertIn(token, v85_text, f"Missing wrapper/iff-false token: {token}")
        self_txt = pathlib.Path(__file__).resolve().read_text(encoding="utf-8")
        self.assertEqual(self_txt.count(chr(36)), 0)
        n_assert = sum(1 for n in ast.walk(ast.parse(self_txt)) if isinstance(n, ast.Assert))
        self.assertEqual(n_assert, 0)

    def test_02_live_lean_wrapper_iff_false_and_17_of_17_receipt(self) -> None:
        if not REQUIRE_LEAN:
            self.skipTest("Set PROOFGATE_REQUIRE_LEAN_TESTS=1 to run live Lean wrapper/iff-false check")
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
        wrap_lines = [ln for ln in res.stdout.splitlines() if ln.startswith("PG85_WRAPPER_IFF_FALSE_JSON:")]
        self.assertEqual(len(wrap_lines), 1)
        receipt = json.loads(wrap_lines[0].split("PG85_WRAPPER_IFF_FALSE_JSON:", 1)[1])
        self.assertEqual(receipt["wrap_bad_total"], 7)
        self.assertEqual(receipt["wrap_bad_caught"], 7)
        self.assertEqual(receipt["wrap_clean_total"], 4)
        self.assertEqual(receipt["wrap_clean_fp"], 0)
        self.assertTrue(receipt["wrap_all_ok"])


if __name__ == "__main__":
    unittest.main()
