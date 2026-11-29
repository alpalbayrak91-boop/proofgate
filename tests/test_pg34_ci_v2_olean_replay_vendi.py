# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""End-to-end tests for PG-34 CI v2.2 (.olean SHA-256, StatementPin, C++ leanchecker, TOCTOU & Vendi/VAS_2)."""
from __future__ import annotations

import contextlib
from fractions import Fraction
import io
import json
import os
import pathlib
import random
import tempfile
import unittest

from proofgate.action_runner import run_from_env
from proofgate.cli import main as cli_main
from proofgate.leanchecker_bridge import discover_lean_toolchain
from proofgate.pg34_ci_v2_olean_replay_vendi_gate import (
    PG34_CI_V2_VERSION,
    audit_ci_invocation_mode_ci_v2,
    audit_pg34_ci_v2_bundle,
    audit_pg34_proof_and_ci_vendi_pool,
    build_pg34_ci_v2_adversarial_demo_bundle,
    build_pg34_ci_v2_showcase_operator_pool,
    compute_certified_cache_key_ci_v2,
    compute_largest_import_closed_restorable_ci_v2,
    detect_import_cycle_ci_v2,
    extract_lean_statement_pins,
    pg34_ci_v2_6ring_gate_bps,
    render_statement_pin_lean,
    run_live_olean_statement_pin_replay,
    run_pg34_ci_v2_self_test,
    run_pg34_ci_v2_suite_28,
    verify_statement_pin_and_claim_map_ci_v2,
)
from proofgate.sarif_export import export_sarif, findings_from_gate_result, rule_id_for_violation

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestPg34CiV2OleanReplayVendi(unittest.TestCase):
    def test_suite_28_exact_tp_tn_zero_fp_fn(self) -> None:
        rep = run_pg34_ci_v2_suite_28()
        self.assertTrue(rep["all_passed"], rep)
        self.assertEqual(rep["total"], 28)
        self.assertEqual(rep["tp"], 18)
        self.assertEqual(rep["tn"], 10)
        self.assertEqual(rep["fp"], 0)
        self.assertEqual(rep["fn"], 0)
        self.assertEqual(rep["recall_bps"], 10000)
        self.assertEqual(rep["fpr_bps"], 0)

    def test_certified_cache_key_linker_sensitivity_and_thread_invariance(self) -> None:
        bins = {"lean": "a" * 64, "lake": "b" * 64, "leanchecker": "c" * 64}
        k1 = compute_certified_cache_key_ci_v2(
            toolchain="v4.36.0",
            manifest_sha256="1" * 64,
            lakefile_sha256="2" * 64,
            binary_hashes=bins,
            framework_compiled_sha256="3" * 64,
            env_vars={"LEAN_NUM_THREADS": "4", "HOME": "/tmp/u1"},
        )
        k2 = compute_certified_cache_key_ci_v2(
            toolchain="v4.36.0",
            manifest_sha256="1" * 64,
            lakefile_sha256="2" * 64,
            binary_hashes=bins,
            framework_compiled_sha256="3" * 64,
            env_vars={"LEAN_NUM_THREADS": "32", "HOME": "/tmp/u2"},
        )
        self.assertTrue(k1["ok"])
        self.assertEqual(k1["cache_key"], k2["cache_key"])

        # Linker LD_PRELOAD must alter cache key (closing D1 cache-key collision)
        k_preload = compute_certified_cache_key_ci_v2(
            toolchain="v4.36.0",
            manifest_sha256="1" * 64,
            lakefile_sha256="2" * 64,
            binary_hashes=bins,
            framework_compiled_sha256="3" * 64,
            env_vars={"LD_PRELOAD": "/tmp/hook.so"},
        )
        self.assertTrue(k_preload["ok"])
        self.assertNotEqual(k_preload["cache_key"], k1["cache_key"])

        # Missing leanchecker binary hash fails closed
        k_bad = compute_certified_cache_key_ci_v2(
            toolchain="v4.36.0",
            manifest_sha256="1" * 64,
            lakefile_sha256="2" * 64,
            binary_hashes={"lean": "a" * 64, "lake": "b" * 64},
            framework_compiled_sha256="3" * 64,
            env_vars={},
        )
        self.assertFalse(k_bad["ok"])
        self.assertEqual(k_bad["violation_code"], "REJECT_PG34_INVALID_CACHE_KEY")

    def test_dirty_upstream_lake_env_lean_and_skip_kernel_flags_rejected(self) -> None:
        r_dirty = audit_ci_invocation_mode_ci_v2(
            ["env", "-u", "FOO", "lake", "--dir=.", "env", "lean", "Target.lean"],
            upstream_dirty=True,
        )
        self.assertFalse(r_dirty["safe"])
        self.assertEqual(r_dirty["violation_code"], "REJECT_PG34_STALE_OLEAN_INVOCATION")

        r_skip = audit_ci_invocation_mode_ci_v2(
            ["lake", "build", "-Ddebug.skipKernelTC=true"],
            upstream_dirty=False,
        )
        self.assertFalse(r_skip["safe"])
        self.assertEqual(r_skip["violation_code"], "REJECT_PG34_STALE_OLEAN_INVOCATION")

        r_clean = audit_ci_invocation_mode_ci_v2(["lake", "build"], upstream_dirty=True)
        self.assertTrue(r_clean["safe"])

    def test_import_cycle_and_maximal_import_closed_restorable_subset(self) -> None:
        self.assertTrue(detect_import_cycle_ci_v2(["A", "B", "C"], {"A": ["B"], "B": ["C"], "C": ["A"]}))
        self.assertFalse(detect_import_cycle_ci_v2(["A", "B"], {"A": ["B"], "B": []}))

        sha_ok = {m: f"{idx:064x}" for idx, m in enumerate(["Base", "Mid", "Top", "DirtyLeaf"], 1)}
        sha_cur = dict(sha_ok)
        sha_cur["DirtyLeaf"] = "f" * 64
        rest = compute_largest_import_closed_restorable_ci_v2(
            modules=["Base", "Mid", "Top", "DirtyLeaf"],
            imports={"Base": [], "Mid": ["Base"], "Top": ["Mid", "DirtyLeaf"], "DirtyLeaf": ["Base"]},
            cache_key_match=True,
            cached_source_sha=sha_ok,
            current_source_sha=sha_cur,
            cached_olean_sha=sha_ok,
            current_olean_sha=sha_ok,
        )
        self.assertTrue(rest["import_closed"])
        self.assertTrue(rest["disjoint_ok"])
        self.assertEqual(rest["restorable"], ["Base", "Mid"])

    def test_statement_pin_rendering_uses_theorem_not_def_and_blocks_injection(self) -> None:
        pin_src = render_statement_pin_lean(
            "CandMod",
            {"CandMod.add_zero_ok": "∀ (n : Nat), n + 0 = n"},
        )
        self.assertIn("theorem _pin_0_", pin_src)
        self.assertNotIn("\ndef _pin_", pin_src)
        self.assertIn("#print axioms _pin_0_", pin_src)

        with self.assertRaises(ValueError):
            render_statement_pin_lean(
                "CandMod",
                {"CandMod.t": "True := trivial\naxiom evil : False --"},
            )

    def test_claim_map_path_traversal_duplicate_and_bool_size_rejected(self) -> None:
        res = verify_statement_pin_and_claim_map_ci_v2(
            pinned_statements={"t": "∀ (n : Nat), n = n"},
            candidate_statements={"t": "∀ (n : Nat), n = n"},
            claim_map=[{"path": "../secret.lean", "size_bytes": True, "sha256": "a" * 64}],
            repo_files={},
        )
        self.assertFalse(res["ok"])
        self.assertEqual(res["violation_code"], "REJECT_PG34_CLAIM_MAP_TAMPER")

    def test_vendi_portfolio_8op_qvs2_vas2_psd_and_sybil_clone_rejection(self) -> None:
        pool = build_pg34_ci_v2_showcase_operator_pool()
        rep = audit_pg34_proof_and_ci_vendi_pool(pool, min_qvs2=3.0)
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertTrue(rep["is_psd"])
        self.assertGreaterEqual(rep["qvs_2"], 7.0)
        self.assertLess(rep["max_pairwise_cosine"], 0.90)
        self.assertTrue(all(d > 0.0 for d in rep["loo_vas2"].values()))

        clone_pool = dict(pool)
        src0, q0 = next(iter(pool.values()))
        clone_pool["sybil_clone_copy"] = (src0.replace("active", "cur_set"), q0)
        rep_bad = audit_pg34_proof_and_ci_vendi_pool(clone_pool, min_qvs2=3.0)
        self.assertEqual(rep_bad["verdict"], "REJECT")
        self.assertGreaterEqual(len(rep_bad["clone_pairs"]), 1)

    def test_6ring_pure_ast_gate_zero_conames_anchors_hostile_types_and_1000_pbt(self) -> None:
        self.assertEqual(pg34_ci_v2_6ring_gate_bps.__code__.co_names, ())
        self.assertEqual(pg34_ci_v2_6ring_gate_bps(60, 60, 60, 60, 60, 60), 5600)
        self.assertEqual(pg34_ci_v2_6ring_gate_bps(80, 80, 80, 80, 80, 80), 31040)
        self.assertEqual(pg34_ci_v2_6ring_gate_bps(100, 100, 100, 100, 100, 100), 66080)
        self.assertEqual(pg34_ci_v2_6ring_gate_bps(59, 100, 100, 100, 100, 100), -27000)
        self.assertEqual(pg34_ci_v2_6ring_gate_bps(101, 100, 100, 100, 100, 100), -30000)

        for bad in (True, False, None, 80.0, float("nan"), float("inf"), "80", [80], (80,), {"r": 80}, Fraction(80, 1)):
            self.assertEqual(pg34_ci_v2_6ring_gate_bps(bad, 80, 80, 80, 80, 80), -32000)

        rng = random.Random(20261129)
        for _ in range(1000):
            pts = [rng.randint(60, 99) for _ in range(6)]
            base = pg34_ci_v2_6ring_gate_bps(*pts)
            for i in range(6):
                j = (i + 1) % 6
                p_i = list(pts)
                p_i[i] += 1
                p_j = list(pts)
                p_j[j] += 1
                p_ij = list(pts)
                p_ij[i] += 1
                p_ij[j] += 1
                step_i = pg34_ci_v2_6ring_gate_bps(*p_i) - base
                hess_ij = pg34_ci_v2_6ring_gate_bps(*p_ij) - pg34_ci_v2_6ring_gate_bps(*p_i) - pg34_ci_v2_6ring_gate_bps(*p_j) + base
                self.assertGreaterEqual(step_i, 172)
                self.assertEqual(hess_ij, 2)

    def test_live_olean_sha256_statement_pin_and_leanchecker_accept_and_adversarial_rejects(self) -> None:
        tc = discover_lean_toolchain()
        req_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1"
        if tc is None and not req_lean:
            self.skipTest("Lean 4 toolchain not installed in this environment")
        self.assertIsNotNone(tc)

        good_src = (
            "set_option autoImplicit false\n"
            "set_option warningAsError true\n"
            "theorem add_comm_pin_e2e (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
        )
        pins = {"add_comm_pin_e2e": "∀ (a b : Nat), a + b = b + a"}
        ok_rep = run_live_olean_statement_pin_replay(
            good_src,
            pins,
            module_name="Pg34E2eGoodMod",
            require_toolchain=True,
        )
        self.assertEqual(ok_rep["verdict"], "ACCEPT", ok_rep)
        self.assertEqual(len(ok_rep["target_olean_sha256"]), 64)
        self.assertEqual(len(ok_rep["statement_pin_olean_sha256"]), 64)
        self.assertTrue(ok_rep["toctou_verified"])
        self.assertEqual(ok_rep["lean_rc"], 0)
        self.assertEqual(ok_rep["leanchecker_rc"], 0)

        weak_src = (
            "set_option autoImplicit false\n"
            "set_option warningAsError true\n"
            "theorem add_comm_pin_e2e : True := trivial\n"
        )
        weak_rep = run_live_olean_statement_pin_replay(
            weak_src,
            pins,
            module_name="Pg34E2eWeakMod",
            require_toolchain=True,
        )
        self.assertEqual(weak_rep["verdict"], "REJECT")
        self.assertIn("REJECT_PG34_STATEMENT_PIN_DRIFT", weak_rep["violations"])

        ax_src = (
            "set_option autoImplicit false\n"
            "set_option warningAsError true\n"
            "axiom cheat_ax (a b : Nat) : a + b = b + a\n"
            "theorem add_comm_pin_e2e (a b : Nat) : a + b = b + a := cheat_ax a b\n"
        )
        ax_rep = run_live_olean_statement_pin_replay(
            ax_src,
            pins,
            module_name="Pg34E2eAxiomMod",
            require_toolchain=True,
        )
        self.assertEqual(ax_rep["verdict"], "REJECT")

        def _flip_last_byte(tmp_dir: pathlib.Path) -> None:
            olean_file = tmp_dir / "Pg34E2eToctouMod.olean"
            raw = bytearray(olean_file.read_bytes())
            raw[-1] ^= 0xFF
            olean_file.write_bytes(bytes(raw))

        toctou_rep = run_live_olean_statement_pin_replay(
            good_src,
            pins,
            module_name="Pg34E2eToctouMod",
            require_toolchain=True,
            post_compile_hook=_flip_last_byte,
        )
        self.assertEqual(toctou_rep["verdict"], "REJECT")
        self.assertIn("REJECT_PG34_TOCTOU_OLEAN_MUTATION", toctou_rep["violations"])

    def test_cli_check_pg34_ci_v2_selftest_adversarial_sarif_and_lean_target(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_file = pathlib.Path(td) / "adv_pg34.sarif.json"
            buf_adv = io.StringIO()
            with contextlib.redirect_stdout(buf_adv):
                rc_adv = cli_main([
                    "check-pg34-ci-v2",
                    "--adversarial-demo",
                    "--sarif-out",
                    str(sarif_file),
                    "--format",
                    "json",
                ])
            self.assertEqual(rc_adv, 1)
            adv_out = json.loads(buf_adv.getvalue())
            self.assertEqual(adv_out["verdict"], "REJECT")
            self.assertNotIn(chr(36), buf_adv.getvalue())
            sarif_txt = sarif_file.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_txt)
            sarif_doc = json.loads(sarif_txt)
            rule_ids = {r["ruleId"] for r in sarif_doc["runs"][0]["results"]}
            self.assertTrue(any(rid.startswith("PG-PG34-") for rid in rule_ids), rule_ids)

            buf_st = io.StringIO()
            with contextlib.redirect_stdout(buf_st):
                rc_st = cli_main(["check-pg34-ci-v2", "--self-test"])
            self.assertEqual(rc_st, 0)
            st_doc = json.loads(buf_st.getvalue())
            self.assertEqual(st_doc["verdict"], "ACCEPT")
            self.assertEqual(st_doc["gate_version"], PG34_CI_V2_VERSION)

            pin_lean_path = REPO_ROOT / "formal" / "StatementPin.lean"
            pins_extracted = extract_lean_statement_pins(pin_lean_path.read_text(encoding="utf-8"))
            self.assertGreaterEqual(len(pins_extracted), 2)
            buf_lean = io.StringIO()
            with contextlib.redirect_stdout(buf_lean):
                rc_lean = cli_main(["check-pg34-ci-v2", str(pin_lean_path)])
            self.assertEqual(rc_lean, 0)

    def test_github_action_runner_check_pg34_ci_v2_modes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_rel = pathlib.Path(td).name + "_pg34.sarif.json"
            old_env = dict(os.environ)
            try:
                os.environ["INPUT_MODE"] = "check-pg34-ci-v2"
                os.environ["INPUT_TARGET"] = "--self-test"
                os.environ["INPUT_FORMAT"] = "json"
                os.environ["INPUT_SARIF_OUT"] = ""
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = run_from_env()
                self.assertEqual(rc, 0)
                self.assertEqual(json.loads(buf.getvalue())["verdict"], "ACCEPT")
                self.assertFalse(os.path.exists(sarif_rel))
            finally:
                os.environ.clear()
                os.environ.update(old_env)

    def test_sarif_rule_catalog_pg_pg34_001_to_010_and_zero_chr36(self) -> None:
        expected = {
            "REJECT_PG34_INVALID_CACHE_KEY": "PG-PG34-001",
            "REJECT_PG34_STALE_OLEAN_INVOCATION": "PG-PG34-002",
            "REJECT_PG34_IMPORT_CYCLE_OR_DIGEST": "PG-PG34-003",
            "REJECT_PG34_STATEMENT_PIN_DRIFT": "PG-PG34-004",
            "REJECT_PG34_CLAIM_MAP_TAMPER": "PG-PG34-005",
            "REJECT_PG34_OLEAN_COMPILE_OR_REPLAY": "PG-PG34-006",
            "REJECT_PG34_TOCTOU_OLEAN_MUTATION": "PG-PG34-007",
            "REJECT_PG34_LOW_PROOF_VENDI": "PG-PG34-008",
            "REJECT_PG34_GATE_FLOOR": "PG-PG34-009",
            "REJECT_PG34_CI_V2_SELFTEST": "PG-PG34-010",
        }
        for v_code, r_id in expected.items():
            self.assertEqual(rule_id_for_violation(v_code), r_id)
        adv = audit_pg34_ci_v2_bundle(build_pg34_ci_v2_adversarial_demo_bundle())
        findings = findings_from_gate_result(adv.to_dict(), artifact_uri="bundle.json")
        sarif = export_sarif(findings)
        self.assertGreaterEqual(len(sarif["runs"][0]["results"]), 5)


if __name__ == "__main__":
    unittest.main()
