# SPDX-License-Identifier: MIT
"""Internal ProofGate regression fixture for claim-scope vs. tree-reality audits.

Models the verified structural pattern from THE-ERIKSSON-PROGRAMME (internal
regression fixture only; zero external network calls):
- YangMillsCore.lean import closure has 0 live axioms and 0 sorry.
- YangMills/Experimental/ (excluded from YangMillsCore and CORE_DIRS) contains
  14 live axiom declarations across 7 files, plus 1 commented-out axiom in
  BakryEmerySpike.lean.
- Naive whole-tree scanning triggers a false-positive refutation of the core,
  while claim-only trusting without checking excluded subtrees misses scope
  contradictions.
"""

from __future__ import annotations

import pathlib
import shutil
import tempfile
import unittest

from proofgate.claim_scope_audit import (
    audit_claim_scope_vs_reality,
    compute_import_closure,
    scan_tree_axioms_and_sorry,
)

FIXTURE_ROOT = (
    pathlib.Path(__file__).resolve().parent / "fixtures" / "eriksson_claim_scope_v1"
)


class TestErikssonClaimScopeRegression(unittest.TestCase):
    def test_01_core_import_closure_excludes_experimental_and_is_clean(self) -> None:
        closure = compute_import_closure(FIXTURE_ROOT, ["YangMills"])
        self.assertEqual(
            sorted(closure),
            [
                "YangMills.lean",
                "YangMills/L0_Lattice/FiniteLattice.lean",
                "YangMills/P8_PhysicalGap/SUN_Compact.lean",
                "YangMillsCore.lean",
            ],
        )
        self.assertFalse(any("Experimental/" in p for p in closure))

    def test_02_comment_aware_scan_counts_14_live_axioms_and_ignores_commented(self) -> None:
        findings = scan_tree_axioms_and_sorry(FIXTURE_ROOT)
        self.assertNotIn(
            "YangMills/Experimental/BakryEmery/BakryEmerySpike.lean",
            findings,
        )
        self.assertEqual(len(findings), 7)
        total_axioms = sum(len(v["axiom"]) for v in findings.values())
        self.assertEqual(total_axioms, 14)

    def test_03_scope_audit_distinguishes_excluded_experimental_vs_contradiction(self) -> None:
        res_excluded = audit_claim_scope_vs_reality(
            FIXTURE_ROOT,
            claimed_roots=["YangMillsCore"],
            excluded_dirs=["YangMills/Experimental"],
            readme_claims_whole_tree_zero=False,
        )
        self.assertEqual(res_excluded["verdict"], "CORE_CLEAN_WITH_EXCLUDED_EXPERIMENTAL")
        self.assertEqual(res_excluded["in_scope_axiom_count"], 0)
        self.assertEqual(res_excluded["excluded_axiom_count"], 14)
        self.assertFalse(res_excluded["scope_contradiction"])

        res_contra = audit_claim_scope_vs_reality(
            FIXTURE_ROOT,
            claimed_roots=["YangMillsCore"],
            excluded_dirs=["YangMills/Experimental"],
            readme_claims_whole_tree_zero=True,
        )
        self.assertEqual(res_contra["verdict"], "CORE_CLEAN_SCOPE_CONTRADICTION")
        self.assertTrue(res_contra["scope_contradiction"])
        self.assertEqual(res_contra["in_scope_axiom_count"], 0)
        self.assertEqual(res_contra["excluded_axiom_count"], 14)

    def test_04_fail_closed_when_experimental_leaks_into_core_import_closure(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_root = pathlib.Path(tmpdir) / "repo"
            shutil.copytree(FIXTURE_ROOT, tmp_root)
            core_file = tmp_root / "YangMillsCore.lean"
            core_file.write_text(
                core_file.read_text(encoding="utf-8")
                + "import YangMills.Experimental.Semigroup.HilleYosidaDecomposition\n",
                encoding="utf-8",
            )
            res = audit_claim_scope_vs_reality(
                tmp_root,
                claimed_roots=["YangMillsCore"],
                excluded_dirs=["YangMills/Experimental"],
                readme_claims_whole_tree_zero=False,
            )
            self.assertEqual(res["verdict"], "IN_SCOPE_VIOLATION")
            self.assertEqual(res["in_scope_axiom_count"], 2)
            self.assertIn(
                "YangMills/Experimental/Semigroup/HilleYosidaDecomposition.lean",
                res["in_scope_violations"],
            )

    def test_05_zero_chr36_kural3_compliance_in_new_files(self) -> None:
        mod_path = pathlib.Path(__file__).resolve().parents[1] / "proofgate" / "claim_scope_audit.py"
        self.assertNotIn(bytes([36]), mod_path.read_bytes())
        self.assertNotIn(bytes([36]), pathlib.Path(__file__).read_bytes())
