# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate v8.5.2 isolateDom contravariant polarity
isolation and negated-class contradiction detection.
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


class TestProofGateV85IsolateDomContraPolarity(unittest.TestCase):
    def test_01_static_tokens_and_inv10b_hygiene(self) -> None:
        v85_path = ROOT / "formal" / "ProofGateV85MetaAuditAndExternTrustSoundness.lean"
        v85_text = v85_path.read_text(encoding="utf-8")
        self.assertEqual(v85_text.count(chr(36)), 0)
        self.assertEqual(audit_lean_source_inv10b(v85_text), [])
        for token in (
            "extractNegatedClassHead",
            "checkNegatedClassConflict",
            "inDom : Bool := false",
            "clean_contra_01_outer_cs",
            "clean_contra_02_neg_nezero",
            "clean_contra_03_nested_imp",
            "clean_contra_04_double_dom",
            "bad_contra_01_nezero_imp_false",
            "bad_contra_02_neg_nezero_before_class",
            "bad_contra_03_nezero_arrow_empty",
            "PG85_CONTRA_POLARITY_AUDIT_JSON:",
        ):
            self.assertIn(token, v85_text, f"Missing contravariant polarity token: {token}")
        self_txt = pathlib.Path(__file__).resolve().read_text(encoding="utf-8")
        self.assertEqual(self_txt.count(chr(36)), 0)
        n_assert = sum(1 for n in ast.walk(ast.parse(self_txt)) if isinstance(n, ast.Assert))
        self.assertEqual(n_assert, 0)

    def test_02_live_lean_contravariant_polarity_and_17_of_17_receipt(self) -> None:
        if not REQUIRE_LEAN:
            self.skipTest("Set PROOFGATE_REQUIRE_LEAN_TESTS=1 to run live Lean contravariant polarity check")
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
        contra_lines = [ln for ln in res.stdout.splitlines() if ln.startswith("PG85_CONTRA_POLARITY_AUDIT_JSON:")]
        self.assertEqual(len(contra_lines), 1)
        contra = json.loads(contra_lines[0].split("PG85_CONTRA_POLARITY_AUDIT_JSON:", 1)[1])
        self.assertEqual(contra["contra_bad_total"], 3)
        self.assertEqual(contra["contra_bad_caught"], 3)
        self.assertEqual(contra["contra_clean_total"], 4)
        self.assertEqual(contra["contra_clean_fp"], 0)
        self.assertTrue(contra["contra_all_ok"])


if __name__ == "__main__":
    unittest.main()
