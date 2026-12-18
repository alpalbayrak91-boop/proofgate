# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate v8.5.2 isolateDom contravariant cs-leak fix.

Reproduces and locks down the residual contravariant polarity leak in
formal/ProofGateV85MetaAuditAndExternTrustSoundness.lean where isolateDom=true
cleared classBinders (domCB/letCB) but still leaked outer constraint bindings
(cs) into contravariant forall/let/lam domain subexpressions.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
V85_LEAN_PATH = REPO_ROOT / "formal" / "ProofGateV85MetaAuditAndExternTrustSoundness.lean"


class TestProofGateV85IsolateDomCsLeakRegression(unittest.TestCase):
    """Verify isolateDom isolates both classBinders and cs across contravariant domains."""

    def test_01_walk_ctor_and_expr_isolate_cs_under_isolatedom(self) -> None:
        text = V85_LEAN_PATH.read_text(encoding="utf-8")
        # Both walkCtorWith and walkExprWith must define isolated domCs/letCs
        # and never pass raw `cs` with `domCB` or `letCB`.
        self.assertGreaterEqual(
            text.count("let domCs := if isolateDom then [] else cs"),
            3,
            "Expected domCs isolation in walkCtorWith.forallE, walkExprWith.forallE, and walkExprWith.lam",
        )
        self.assertGreaterEqual(
            text.count("let letCs := if isolateDom then [] else cs"),
            2,
            "Expected letCs isolation in walkCtorWith.letE and walkExprWith.letE",
        )
        self.assertNotIn(
            "roles cs domCB",
            text,
            "Found unisolated outer cs passed alongside domCB into contravariant domain",
        )
        self.assertNotIn(
            "roles cs letCB",
            text,
            "Found unisolated outer cs passed alongside letCB into let type/value",
        )

    def test_02_clean09_contravariant_witness_in_corpus_and_targets(self) -> None:
        text = V85_LEAN_PATH.read_text(encoding="utf-8")
        self.assertIn(
            "theorem clean09_contravariant_nezero_under_zero",
            text,
            "Missing satisfiable contravariant cs-leak clean witness clean09",
        )
        self.assertIn(
            "`PG85CounterModelCorpus.clean09_contravariant_nezero_under_zero",
            text,
            "clean09 witness must be registered in cleanTargets for #eval verification",
        )

    def test_03_seventeen_print_axioms_receipts_preserved(self) -> None:
        text = V85_LEAN_PATH.read_text(encoding="utf-8")
        print_axioms_lines = re.findall(r"^#print axioms PG85FormalSoundness\.t\d+_\w+", text, flags=re.M)
        self.assertEqual(
            len(print_axioms_lines),
            17,
            f"Expected exactly 17 #print axioms receipts, found {len(print_axioms_lines)}",
        )

    def test_04_live_lean_isolatedom_cs_leak_zero_fp_and_17_of_17_axioms(self) -> None:
        if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "0") != "1":
            self.skipTest("Set PROOFGATE_REQUIRE_LEAN_TESTS=1 to run live Lean compile")
        lean_bin = shutil.which("lean")
        self.assertIsNotNone(lean_bin, "lean binary not found on PATH")
        res = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(V85_LEAN_PATH)],
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        self.assertEqual(res.returncode, 0, f"Lean failed: {res.stdout}\n{res.stderr}")
        axiom_lines = [ln for ln in res.stdout.splitlines() if "PG85FormalSoundness.t" in ln]
        self.assertEqual(len(axiom_lines), 17, f"Expected 17 axiom receipts, got {len(axiom_lines)}")
        for forbidden in ("sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "Lean.ofReduceNat"):
            self.assertNotIn(forbidden, res.stdout)
        json_lines = [ln for ln in res.stdout.splitlines() if ln.startswith("PG85_UNIFIED_AUDIT_JSON:")]
        self.assertEqual(len(json_lines), 1)
        receipt = json.loads(json_lines[0].split("PG85_UNIFIED_AUDIT_JSON:", 1)[1])
        self.assertTrue(receipt["all_ok"])
        self.assertEqual(receipt["pg85_caught"], 11)
        self.assertEqual(receipt["pg85_clean_fp"], 0)
        self.assertGreaterEqual(receipt["pg84_clean_fp"], 3)
        self.assertEqual(receipt["formal_theorems"], 17)


if __name__ == "__main__":
    unittest.main()
