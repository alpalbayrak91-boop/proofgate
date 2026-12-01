#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and integration tests for IS-PG-04 ProofGate 3-example one-command pip demo.

Wrapped in `unittest.TestCase` for 100% `unittest` / `pytest` loader parity,
zero host-path literals (PG-FFSM-R6), and zero ASCII-36 characters (KURAL-3).
"""
from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

try:
    from proofgate.demo_3examples import (  # type: ignore
        EXPECTED_CLAIMCHECK_PUBLIC_THEOREMS, LEGACY_UNGUARDED_NATSUB_TRAP_SOURCE,
        _audit_lean_v3_structural, build_executed_notebook_dict, build_markdown_demo_doc,
        canonical_jcs_bytes, compute_inv10_transitive_closure, compute_raw_vendi_vs2_claimcheck20,
        evaluate_claimcheck_sae_gate, export_demo_sarif_v210, lookup_scope_debruijn,
        main as demo_main, run_demo_suite, run_self_test, verify_notebook_dict, verify_rfc6962_inclusion,
    )
except ImportError:
    from tools.proofgate_3example_demo_runner import (  # noqa: E402
    EXPECTED_CLAIMCHECK_PUBLIC_THEOREMS,
    LEGACY_UNGUARDED_NATSUB_TRAP_SOURCE,
    _audit_lean_v3_structural,
    build_executed_notebook_dict,
    build_markdown_demo_doc,
    canonical_jcs_bytes,
    compute_inv10_transitive_closure,
    compute_raw_vendi_vs2_claimcheck20,
    evaluate_claimcheck_sae_gate,
    export_demo_sarif_v210,
    lookup_scope_debruijn,
    main as demo_main,
    run_demo_suite,
    run_self_test,
    verify_notebook_dict,
    verify_rfc6962_inclusion,
)


class TestProofGate3ExampleDemoRunner(unittest.TestCase):
    """Comprehensive verification for IS-PG-04 (BLG-81F11F44, BLG-DC5842AF & Silent-Fallback Unmasking)."""

    def setUp(self) -> None:
        self.suite = run_demo_suite("all")

    def test_01_suite_pass_and_three_examples_present(self) -> None:
        self.assertEqual(self.suite["suite_verdict"], "PASS")
        self.assertTrue(self.suite["all_expectations_met"])
        self.assertEqual(self.suite["example_count"], 3)
        self.assertEqual(self.suite["cross_findings"], ["BLG-81F11F44", "BLG-DC5842AF"])
        self.assertEqual(self.suite["one_command_cli"], "proofgate-demo --format table")

    def test_02_ex1_faithful_constructive_accepts_all_gates(self) -> None:
        ex1 = self.suite["examples"][0]
        self.assertEqual(ex1["example_id"], "EX1_FAITHFUL_ZERO_SORRY")
        self.assertEqual(ex1["overall_verdict"], "ACCEPT")
        self.assertEqual(ex1["leangate_v3"]["verdict"], "ACCEPT")
        self.assertEqual(ex1["leangate_v3"]["gate_bps"], 65400)
        inv10_block = ex1["blg_81f11f44_inv10_and_parity"]
        self.assertEqual(inv10_block["inv10_closure"]["verdict"], "ACCEPT")
        self.assertEqual(inv10_block["inv10_closure"]["score_inv10_bps"], 20000)
        self.assertEqual(inv10_block["decl_axiom_parity"]["score_bps"], 20000)
        self.assertFalse(inv10_block["ambient_prelude_false_positive"])
        ccs = ex1["blg_dc5842af_claimcheck_sae"]
        self.assertEqual(ccs["decision"], "acceptFaithful")
        self.assertEqual(ccs["score_bps"], 20005)
        self.assertTrue(ccs["manifest_sync_20_of_20"])

    def test_03_ex2_subtle_zero_sorry_caught_fail_closed(self) -> None:
        ex2 = self.suite["examples"][1]
        self.assertEqual(ex2["example_id"], "EX2_SUBTLE_VACUOUS_ALIAS_SHADOW")
        self.assertEqual(ex2["naive_zero_sorry_verdict"], "FALSE_ACCEPT")
        self.assertEqual(ex2["overall_verdict"], "REJECT")
        v3 = ex2["leangate_v3"]
        self.assertEqual(v3["verdict"], "REJECT")
        self.assertEqual(v3["gate_bps"], -27200)
        self.assertIn("REJECT_UNINHABITED_ALIAS_VACUITY", v3["violations"])
        self.assertIn("REJECT_G30_PREFIX_DIVZERO", v3["violations"])
        self.assertIn("REJECT_PRIVATE_THEOREM", v3["violations"])
        self.assertEqual(v3["lookup_scope_shadow_idx"], 0)
        parity = ex2["blg_81f11f44_inv10_and_parity"]["decl_axiom_parity"]
        self.assertEqual(parity["verdict"], "REJECT")
        self.assertEqual(parity["score_bps"], 5)

    def test_04_ex3_transitive_sorry_and_classical_choice_caught(self) -> None:
        ex3 = self.suite["examples"][2]
        self.assertEqual(ex3["example_id"], "EX3_TRANSITIVE_SORRY_CLASSICAL_LEAK")
        self.assertEqual(ex3["overall_verdict"], "REJECT")
        inv10 = ex3["blg_81f11f44_inv10_and_parity"]["inv10_closure"]
        self.assertEqual(inv10["verdict"], "REJECT")
        self.assertEqual(inv10["score_inv10_bps"], 1)
        self.assertIn("sorryAx", inv10["transitive_nonstandard_axioms"])
        self.assertIn("Classical.choice", inv10["transitive_nonstandard_axioms"])
        root_2hop = inv10["per_root"]["ProofGateDemo.Ex3TransitiveLeak.public_claim_via_2hop_sorry"]
        self.assertIn("ProofGateDemo.Ex3TransitiveLeak.hidden_sorry_leaf", root_2hop["visited_nodes"])
        self.assertIn("sorryAx", root_2hop["reachable_axioms"])
        ccs = ex3["blg_dc5842af_claimcheck_sae"]
        self.assertEqual(ccs["decision"], "rejectKernelHygiene")
        self.assertEqual(ccs["score_bps"], 0)
        self.assertGreaterEqual(20005 - ccs["score_bps"], 10001)

    def test_05_blg_81f11f44_cycle_safe_inv10_graph(self) -> None:
        cyc = compute_inv10_transitive_closure(
            dep_graph={"t_a": ("t_b",), "t_b": ("t_a", "t_leaf"), "t_leaf": ()},
            direct_axioms={"t_a": (), "t_b": (), "t_leaf": ("sorryAx",)},
            roots=("t_a",),
            allow_classical=False,
        )
        self.assertEqual(cyc["verdict"], "REJECT")
        self.assertEqual(cyc["score_inv10_bps"], 1)
        self.assertIn("sorryAx", cyc["transitive_nonstandard_axioms"])

    def test_06_blg_dc5842af_manifest_sync_and_raw_vendi_vs2(self) -> None:
        v20 = compute_raw_vendi_vs2_claimcheck20()
        self.assertEqual(v20["theorem_count"], EXPECTED_CLAIMCHECK_PUBLIC_THEOREMS)
        self.assertTrue(v20["passed"])
        self.assertGreaterEqual(v20["raw_vs2_frobenius"], 3.0)
        drift_16 = evaluate_claimcheck_sae_gate(
            sorry_count=0,
            admit_count=0,
            custom_axiom_count=0,
            native_decide_count=0,
            unsafe_count=0,
            prov_tc=(4, 3, 2, 2, 2, 1, 2, 2),
            req_tc=(1, 1, 0, 0, 0, 0, 0, 0),
            sae_flags=0,
            manifest_actual_count=16,
            manifest_expected_count=20,
        )
        self.assertEqual(drift_16["decision"], "rejectClaimCheckLeak")
        self.assertEqual(drift_16["score_bps"], 3)
        self.assertEqual(lookup_scope_debruijn(["y", "x"], "x"), 1)
        self.assertEqual(lookup_scope_debruijn(["y", "y"], "y"), 0)

    def test_07_rfc6962_merkle_inclusion_proofs_valid(self) -> None:
        self.assertEqual(len(self.suite["rfc6962_merkle_root"]), 64)
        for idx, ex in enumerate(self.suite["examples"]):
            proof = self.suite["rfc6962_inclusion_proofs"][idx]
            ok = verify_rfc6962_inclusion(
                canonical_jcs_bytes(ex),
                leaf_index=idx,
                tree_size=self.suite["rfc6962_tree_size"],
                audit_path_hex=proof["audit_path"],
                expected_root_hex=self.suite["rfc6962_merkle_root"],
            )
            self.assertTrue(ok)

    def test_08_executed_notebook_nbformat45_and_cell_dag(self) -> None:
        nb = build_executed_notebook_dict()
        ver = verify_notebook_dict(nb)
        self.assertTrue(ver["passed"])
        self.assertEqual(ver["nbformat"], 4)
        self.assertEqual(ver["nbformat_minor"], 5)
        self.assertEqual(ver["execution_counts"], [1, 2, 3, 4, 5])
        self.assertEqual(ver["kural3_chr36_count"], 0)

    def test_09_cli_formats_and_disk_generation_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            nb_path = tmp_dir / "proofgate_3example_onecmd_demo.ipynb"
            md_path = tmp_dir / "PROOFGATE_3EXAMPLE_DEMO.md"

            buf_tbl = io.StringIO()
            with redirect_stdout(buf_tbl):
                rc_tbl = demo_main([
                    "--format", "table",
                    "--write-notebook", str(nb_path),
                    "--write-markdown", str(md_path),
                ])
            self.assertEqual(rc_tbl, 0)
            self.assertIn("EX1_FAITHFUL_ZERO_SORRY", buf_tbl.getvalue())
            self.assertTrue(nb_path.is_file())
            self.assertTrue(md_path.is_file())

            buf_ver = io.StringIO()
            with redirect_stdout(buf_ver):
                rc_ver = demo_main(["--verify-notebook", str(nb_path)])
            self.assertEqual(rc_ver, 0)
            self.assertTrue(json.loads(buf_ver.getvalue())["passed"])

            buf_sarif = io.StringIO()
            with redirect_stdout(buf_sarif):
                rc_sarif = demo_main(["--format", "sarif"])
            self.assertEqual(rc_sarif, 0)
            sarif_doc = json.loads(buf_sarif.getvalue())
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertGreaterEqual(len(sarif_doc["runs"][0]["results"]), 6)

    def test_10_self_test_and_kural3_zero_chr36_across_deliverables(self) -> None:
        st = run_self_test()
        self.assertEqual(st["status"], "PASS")
        md_txt = build_markdown_demo_doc(self.suite)
        sarif_txt = json.dumps(export_demo_sarif_v210(self.suite), ensure_ascii=False)
        self.assertEqual(md_txt.count(chr(36)), 0)
        self.assertEqual(sarif_txt.count(chr(36)), 0)
        self.assertIn("0.0000 USD", md_txt)
        for rel in (
            "proofgate/demo_3examples.py",
            "tools/proofgate_3example_demo_runner.py",
            "tests/test_proofgate_3example_demo_runner.py",
            "notebooks/proofgate_3example_onecmd_demo.ipynb",
            "docs/PROOFGATE_3EXAMPLE_DEMO.md",
            "formal/ProofGateSilentFallbackParitySoundness.lean",
        ):
            cand = REPO_ROOT / rel
            if cand.is_file():
                self.assertEqual(cand.read_bytes().count(36), 0, f"ASCII-36 found in {rel}")

    def test_11_legacy_unguarded_natsub_rejected_by_both_live_and_mirror(self) -> None:
        res_live = _audit_lean_v3_structural(LEGACY_UNGUARDED_NATSUB_TRAP_SOURCE, allow_offline_mirror=False)
        self.assertEqual(res_live["verdict"], "REJECT")
        self.assertEqual(res_live["gate_bps"], -27200)
        self.assertIn("REJECT_PG_G30_JUNK_NATSUB", res_live["violations"])
        with mock.patch.dict(sys.modules, {"proofgate.lean_v3_hardened_gate": None}):
            res_mirror = _audit_lean_v3_structural(LEGACY_UNGUARDED_NATSUB_TRAP_SOURCE, allow_offline_mirror=True)
        self.assertEqual(res_mirror["verdict"], "REJECT")
        self.assertEqual(res_mirror["violations"], res_live["violations"])

    def test_12_mandatory_live_gate_fails_closed_when_import_blocked(self) -> None:
        with mock.patch.dict(sys.modules, {"proofgate.lean_v3_hardened_gate": None}):
            with self.assertRaises(RuntimeError) as ctx:
                _audit_lean_v3_structural(LEGACY_UNGUARDED_NATSUB_TRAP_SOURCE, allow_offline_mirror=False)
            self.assertIn("REJECT_MISSING_LIVE_GATE", str(ctx.exception))

    def test_13_package_entrypoint_and_pyproject_console_script_wired(self) -> None:
        pyp = REPO_ROOT / "pyproject.toml"
        if pyp.is_file():
            txt = pyp.read_text(encoding="utf-8")
            self.assertIn('proofgate-demo = "proofgate.demo_3examples:main"', txt)
        offline_suite = run_demo_suite("all", allow_offline_mirror=True)
        self.assertEqual(offline_suite["suite_sha256"], self.suite["suite_sha256"])
        self.assertEqual(offline_suite["rfc6962_merkle_root"], self.suite["rfc6962_merkle_root"])

    def test_14_formal_silent_fallback_lean_hygiene_and_axiom_parity(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateSilentFallbackParitySoundness.lean"
        if lean_path.is_file():
            lean_txt = lean_path.read_text(encoding="utf-8")
            self.assertIn("set_option autoImplicit false", lean_txt)
            self.assertIn("set_option warningAsError true", lean_txt)
            self.assertNotIn("sorry", lean_txt.lower())
            thms = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_txt)
            self.assertEqual(len(thms), 13)
            for t in thms:
                self.assertIn(f"#print axioms {t}", lean_txt)


if __name__ == "__main__":
    unittest.main()
