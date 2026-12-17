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
- Also tests v2 hardening (CS-B1..CS-B5) and the `check-claim-scope` CLI gate.
"""

from __future__ import annotations

import io
import json
import pathlib
import shutil
import tempfile
import unittest
from contextlib import redirect_stdout

from proofgate.claim_scope_audit import (
    audit_claim_scope_vs_reality,
    compute_import_closure,
    parse_lean_imports,
    scan_lean_file_tokens,
    scan_tree_axioms_and_sorry,
)
from proofgate.cli import main as cli_main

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

    def test_06_cs_b1_string_literals_do_not_trigger_false_positives(self) -> None:
        src = (
            '-- SPDX-License-Identifier: MIT\n'
            'def msg1 : String := "sorry and sorryAx and admit"\n'
            'def msg2 : String := "\nimport YangMills.Experimental.Fake\naxiom fake : True"\n'
            'theorem ok : True := trivial\n'
        )
        self.assertEqual(parse_lean_imports(src), [])
        self.assertEqual(scan_lean_file_tokens(src), {"axiom": [], "sorry": []})

    def test_07_cs_b2_missing_or_empty_claimed_roots_fail_closed(self) -> None:
        res_empty = audit_claim_scope_vs_reality(
            FIXTURE_ROOT,
            claimed_roots=[],
            excluded_dirs=["YangMills/Experimental"],
        )
        self.assertEqual(res_empty["verdict"], "MISSING_CLAIMED_ROOT")

        res_missing = audit_claim_scope_vs_reality(
            FIXTURE_ROOT,
            claimed_roots=["NonExistentCore"],
            excluded_dirs=["YangMills/Experimental"],
        )
        self.assertEqual(res_missing["verdict"], "MISSING_CLAIMED_ROOT")
        self.assertEqual(res_missing["missing_claimed_roots"], ["NonExistentCore"])

    def test_08_cs_b3_unclaimed_unexcluded_findings_fail_closed(self) -> None:
        res_unclaimed = audit_claim_scope_vs_reality(
            FIXTURE_ROOT,
            claimed_roots=["YangMillsCore"],
            excluded_dirs=[],
            readme_claims_whole_tree_zero=False,
        )
        self.assertEqual(res_unclaimed["verdict"], "CORE_CLEAN_WITH_UNCLAIMED_FINDINGS")
        self.assertEqual(res_unclaimed["unclaimed_axiom_count"], 14)
        self.assertFalse(res_unclaimed["scope_contradiction"])

        res_unclaimed_contra = audit_claim_scope_vs_reality(
            FIXTURE_ROOT,
            claimed_roots=["YangMillsCore"],
            excluded_dirs=[],
            readme_claims_whole_tree_zero=True,
        )
        self.assertEqual(res_unclaimed_contra["verdict"], "CORE_CLEAN_SCOPE_CONTRADICTION")
        self.assertTrue(res_unclaimed_contra["scope_contradiction"])
        self.assertEqual(res_unclaimed_contra["unclaimed_axiom_count"], 14)

    def test_09_cs_b4_path_traversal_claimed_roots_rejected(self) -> None:
        res_trav = audit_claim_scope_vs_reality(
            FIXTURE_ROOT,
            claimed_roots=["../outside.lean", "/etc/passwd.lean"],
            excluded_dirs=["YangMills/Experimental"],
        )
        self.assertEqual(res_trav["verdict"], "MISSING_CLAIMED_ROOT")
        self.assertEqual(
            res_trav["missing_claimed_roots"],
            ["../outside.lean", "/etc/passwd.lean"],
        )
        self.assertEqual(res_trav["import_closure_count"], 0)

    def test_10_cs_b5_lean4_module_imports_attr_axioms_and_admit_detected(self) -> None:
        src = (
            "private import Foo.Bar\n"
            "public meta import Baz.Qux\n"
            "import all Alpha.Beta\n"
            '@[extern "c_fn"] axiom ext_ax : True\n'
            "theorem t1 : True := by admit\n"
            "theorem t2 : True := sorryAx True false\n"
        )
        self.assertEqual(
            parse_lean_imports(src),
            ["Foo.Bar", "Baz.Qux", "Alpha.Beta"],
        )
        tokens = scan_lean_file_tokens(src)
        self.assertEqual(tokens["axiom"], [4])
        self.assertEqual(tokens["sorry"], [5, 6])

    def test_11_cli_check_claim_scope_exit_codes_and_json(self) -> None:
        buf1 = io.StringIO()
        with redirect_stdout(buf1):
            rc_strict = cli_main(
                [
                    "check-claim-scope",
                    str(FIXTURE_ROOT),
                    "--claimed-root",
                    "YangMillsCore",
                    "--excluded-dir",
                    "YangMills/Experimental",
                ]
            )
        self.assertEqual(rc_strict, 1)
        data1 = json.loads(buf1.getvalue())
        self.assertEqual(data1["verdict"], "CORE_CLEAN_WITH_EXCLUDED_EXPERIMENTAL")

        buf2 = io.StringIO()
        with redirect_stdout(buf2):
            rc_allow = cli_main(
                [
                    "check-claim-scope",
                    str(FIXTURE_ROOT),
                    "--claimed-root",
                    "YangMillsCore",
                    "--excluded-dir",
                    "YangMills/Experimental",
                    "--allow-excluded-experimental",
                ]
            )
        self.assertEqual(rc_allow, 0)

        buf3 = io.StringIO()
        with redirect_stdout(buf3):
            rc_contra = cli_main(
                [
                    "check-claim-scope",
                    str(FIXTURE_ROOT),
                    "--claimed-root",
                    "YangMillsCore",
                    "--excluded-dir",
                    "YangMills/Experimental",
                    "--allow-excluded-experimental",
                    "--readme-claims-whole-tree-zero",
                ]
            )
        self.assertEqual(rc_contra, 1)
        data3 = json.loads(buf3.getvalue())
        self.assertEqual(data3["verdict"], "CORE_CLEAN_SCOPE_CONTRADICTION")

    def test_12_all_fixture_lean_files_have_spdx_mit_header(self) -> None:
        lean_files = sorted(FIXTURE_ROOT.rglob("*.lean"))
        self.assertEqual(len(lean_files), 13)
        for lf in lean_files:
            self.assertIn("SPDX-License-Identifier: MIT", lf.read_text(encoding="utf-8"))
