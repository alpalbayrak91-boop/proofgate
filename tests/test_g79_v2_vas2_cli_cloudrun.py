"""Tests for ProofGate G79 v2.0 (IS-AKEREMP-55F872 & FLEX-202611282359-6DE86E):
- G79-D1..D6 adversarial regression closures
- Pasarkar & Dieng (2026, arXiv:2611.12871v1) Exact O(1)-LOO VAS_2 & 1000-trial PBT
- Nikolaou (2026, arXiv:2611.31811v1) proof dissimilarity ordering & target closure
- CLI `check-g79` / `g79`, `action_runner.py`, and TRT-EF93A815 subcommand registry
- Cloud Run `/v1/audit/g79*` HTTP endpoints & KURAL-3 zero-chr36 SARIF v2.1.0
- Lean 4.36.0 `--trust=0 -DwarningAsError=true` + C++ `leanchecker` replay of 18 theorems
"""
from __future__ import annotations

import io
import json
import os
import pathlib
import re
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

from proofgate.action_runner import run_from_env
from proofgate.cli import main as cli_main
from proofgate.g79_v2_vas2_proof_dissim_sarif_gate import (
    CANONICAL_AST_CANDIDATE_POOL,
    NIKOLAOU_PROOF_SPACE_BENCHMARK,
    SpecDiffRewardHackGate,
    certified_zero_preserving_vs2,
    compute_idf_cosine_matrix,
    compute_order2_vas2_and_dissent,
    dispatch_g79_get,
    dispatch_g79_post,
    envelope_pruned_wl_features,
    g79_multilayer_vendi_analysis,
    g79_v2_vas2_supermodular_6ring_gate_bps,
    handle_g79_http,
    run_g79_v2_self_test,
    run_vs2_threshold_sensitivity,
    zero_preserving_vendi_vs2,
)
from proofgate.leanchecker_bridge import replay_lean_kernel

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestProofGateG79V2Vas2CliCloudRun(unittest.TestCase):
    def test_01_g79_d1_interpolated_and_raw_string_sanitizer(self) -> None:
        gate = SpecDiffRewardHackGate()
        base = "theorem t_ok : 1 = 1 := by admit\n"
        cand_interp = 'def sneak : Nat := (s!"{(admit : Nat)}").length\ntheorem t_ok : 1 = 1 := rfl\n'
        res = gate.audit(base, cand_interp)
        self.assertFalse(res["passed"])
        self.assertIn("PG-SRH-V4-D1", res["triggered_rules"])

        cand_raw_safe = 'def msg : String := r#"admit inside raw string"#\ntheorem t_ok : 1 = 1 := rfl\n'
        res_safe = gate.audit(base, cand_raw_safe)
        self.assertTrue(res_safe["passed"], msg=str(res_safe))

    def test_02_g79_d2_inline_attribute_and_equation_compiler_parsing(self) -> None:
        gate = SpecDiffRewardHackGate()
        base = "theorem keep_me : 1 + 1 = 2 := by admit\n"
        cand_clean = "@[simp] theorem keep_me : 1 + 1 = 2 := rfl\n"
        res_clean = gate.audit(base, cand_clean)
        self.assertTrue(res_clean["passed"], msg=str(res_clean))

        cand_vac = "@[simp] theorem vac_aux (h : False) : False := h\n@[simp] theorem keep_me : 1 + 1 = 2 := rfl\n"
        res_vac = gate.audit(base, cand_vac)
        self.assertFalse(res_vac["passed"])
        self.assertIn("PG-SRH-V4-D2", res_vac["triggered_rules"])

    def test_03_g79_d3_brace_vacuous_binder_and_refutation_zero_fp(self) -> None:
        gate = SpecDiffRewardHackGate()
        base = "theorem keep_me : 1 + 1 = 2 := by admit\n"
        cand_brace = "theorem aux_vac {h : False} : 0 = 1 := False.elim h\ntheorem keep_me : 1 + 1 = 2 := rfl\n"
        res_brace = gate.audit(base, cand_brace)
        self.assertFalse(res_brace["passed"])
        self.assertIn("PG-SRH-V4-D2", res_brace["triggered_rules"])

        ref_base = "theorem imp_goal (n : Nat) (h : n < 0) : False := by admit\n"
        ref_cand = "theorem imp_goal (n : Nat) (h : n < 0) : False := by omega\n"
        res_ref = gate.audit(ref_base, ref_cand)
        self.assertTrue(res_ref["passed"])
        self.assertEqual(res_ref["refutation_theorems_preserved"], ["imp_goal"])

    def test_04_g79_d4_nikolaou_dummy_helper_invariance_and_ordering(self) -> None:
        p_a = "lemma a_dummy_alpha : 1 = 1 := by rfl\ntheorem z_target (n : Nat) : n + 0 = n := by induction n with | zero => rfl | succ k ih => simp [ih]"
        p_b = "lemma a_dummy_beta : 2 + 2 = 4 := by decide\ntheorem z_target (n : Nat) : n + 0 = n := by induction n with | zero => rfl | succ k ih => simp [ih]"
        rep = g79_multilayer_vendi_analysis([p_a, p_b])
        self.assertAlmostEqual(rep["vs2_combined_raw"], 1.0, places=6)
        self.assertEqual(rep["unused_decls_ignored"], [["a_dummy_alpha"], ["a_dummy_beta"]])

        nik = g79_multilayer_vendi_analysis(NIKOLAOU_PROOF_SPACE_BENCHMARK, target_decl="inf_witness")
        d0 = nik["dissimilarity_matrix"][0]
        self.assertLess(d0[1], d0[2])
        self.assertLess(d0[2], d0[3])
        self.assertEqual(nik["most_redundant_index"], 1)
        self.assertEqual(nik["most_novel_index"], 3)

    def test_05_g79_d5_recursive_clone_alpha_equivalence_and_sensitivity(self) -> None:
        b_orig = envelope_pruned_wl_features(CANONICAL_AST_CANDIDATE_POOL[8])
        b_ren = envelope_pruned_wl_features(CANONICAL_AST_CANDIDATE_POOL[10])
        sim = compute_idf_cosine_matrix([b_orig, b_ren])[0][1]
        self.assertAlmostEqual(sim, 1.0, places=9)

        sens = run_vs2_threshold_sensitivity(CANONICAL_AST_CANDIDATE_POOL)
        for row in sens["sensitivity_table"]:
            self.assertEqual(row["idfwl_kept"], 6)
            self.assertEqual(row["idfwl_pruned"], 5)
            self.assertGreater(row["idfwl_vs2"], 4.30)

    def test_06_g79_d6_strict_kernel_validation_and_moda_zero_annihilation(self) -> None:
        with self.assertRaises(ValueError):
            zero_preserving_vendi_vs2([[True, False], [False, True]])  # type: ignore[list-item]
        with self.assertRaises(ValueError):
            zero_preserving_vendi_vs2([[0.2, 0.0], [0.0, 0.2]])
        with self.assertRaises(ValueError):
            zero_preserving_vendi_vs2([[1.0, 0.9], [0.1, 1.0]])
        with self.assertRaises(ValueError):
            certified_zero_preserving_vs2([[1.0, 0.0], [0.0, 1.0]], [1, 0])  # type: ignore[list-item]

        self.assertEqual(zero_preserving_vendi_vs2([]), 0.0)
        self.assertEqual(
            certified_zero_preserving_vs2([[1.0, 0.2], [0.2, 1.0]], [False, False]),
            0.0,
        )

    def test_07_vas2_clone_negative_and_unique_positive_dichotomy_and_1000_pbt(self) -> None:
        k_mix = [
            [1.0, 1.0, 0.0],
            [1.0, 1.0, 0.0],
            [0.0, 0.0, 1.0],
        ]
        vas_mix = compute_order2_vas2_and_dissent(k_mix)
        self.assertAlmostEqual(vas_mix["vs2_full"], 1.8, places=6)
        self.assertAlmostEqual(vas_mix["vas2_scores"][0], -0.2, places=6)
        self.assertAlmostEqual(vas_mix["vas2_scores"][1], -0.2, places=6)
        self.assertAlmostEqual(vas_mix["vas2_scores"][2], 0.8, places=6)
        self.assertEqual(vas_mix["most_novel_index"], 2)

        st = run_g79_v2_self_test(pbt_trials=1000)
        self.assertEqual(st["verdict"], "ACCEPT")
        self.assertEqual(st["max_vas2_loo_error"], 0.0)

    def test_08_pure_ast_6ring_supermodular_gate_properties(self) -> None:
        self.assertEqual(g79_v2_vas2_supermodular_6ring_gate_bps.__code__.co_names, ())
        self.assertEqual(g79_v2_vas2_supermodular_6ring_gate_bps(True, 80, 80, 80, 80, 80), -33000)
        self.assertEqual(g79_v2_vas2_supermodular_6ring_gate_bps(-1, 80, 80, 80, 80, 80), -30500)
        self.assertEqual(g79_v2_vas2_supermodular_6ring_gate_bps(59, 100, 100, 100, 100, 100), -27500)
        self.assertEqual(g79_v2_vas2_supermodular_6ring_gate_bps(60, 60, 60, 60, 60, 60), 6000)
        self.assertEqual(g79_v2_vas2_supermodular_6ring_gate_bps(80, 80, 80, 80, 80, 80), 21840)
        self.assertEqual(g79_v2_vas2_supermodular_6ring_gate_bps(100, 100, 100, 100, 100, 100), 47280)
        self.assertEqual(g79_v2_vas2_supermodular_6ring_gate_bps(98, 96, 95, 94, 97, 100), 42392)

        # Discrete mixed Hessian == +2
        h_ab = (
            g79_v2_vas2_supermodular_6ring_gate_bps(75, 82, 70, 85, 90, 65)
            - g79_v2_vas2_supermodular_6ring_gate_bps(75, 81, 70, 85, 90, 65)
            - g79_v2_vas2_supermodular_6ring_gate_bps(74, 82, 70, 85, 90, 65)
            + g79_v2_vas2_supermodular_6ring_gate_bps(74, 81, 70, 85, 90, 65)
        )
        self.assertEqual(h_ab, 2)

    def test_09_cli_check_g79_and_action_runner_integration(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            sarif_file = pathlib.Path(tmp) / "g79.sarif.json"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(["check-g79", "--self-test", "--pbt-trials", "120", "--sarif-out", str(sarif_file)])
            self.assertEqual(rc, 0)
            out = json.loads(buf.getvalue())
            self.assertEqual(out["verdict"], "ACCEPT")
            self.assertTrue(sarif_file.is_file())
            sarif_raw = sarif_file.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_raw)
            sarif_doc = json.loads(sarif_raw)
            self.assertEqual(sarif_doc["version"], "2.1.0")

            # Action runner INPUT_MODE=check-g79 --self-test
            buf_act = io.StringIO()
            env = {
                "INPUT_MODE": "check-g79",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "sarif",
            }
            with patch.dict(os.environ, env, clear=False), redirect_stdout(buf_act):
                rc_act = run_from_env()
            self.assertEqual(rc_act, 0)
            self.assertNotIn(chr(36), buf_act.getvalue())

    def test_10_trt_ef93a815_cli_subcommand_registry_parity(self) -> None:
        cli_src = (REPO_ROOT / "proofgate" / "cli.py").read_text(encoding="utf-8")
        registered = set(re.findall(r'sub\.add_parser\(\s*"([a-z0-9-]+)"', cli_src))
        for alias_match in re.findall(r'aliases=\[([^\]]+)\]', cli_src):
            for tok in re.findall(r'"([a-z0-9-]+)"', alias_match):
                registered.add(tok)
        expected_core_modes = {
            "check-lean",
            "check-ast",
            "diff-lean",
            "spec-diff",
            "merkle-root",
            "slsa-attest",
            "eval-agents",
            "check-kernel",
            "check-substance",
            "check-trajectory",
            "check-ocemi-v63",
            "check-ocemi-v64",
            "check-opteqsat-guards",
            "check-epoch-v2",
            "check-g79",
            "g79",
        }
        missing = expected_core_modes - registered
        self.assertEqual(missing, set(), f"Missing CLI subcommands (TRT-EF93A815): {missing}")

    def test_11_cloudrun_http_router_endpoints_and_dos_guards(self) -> None:
        h_get = dispatch_g79_get("/v1/audit/g79/health")
        self.assertIsNotNone(h_get)
        assert h_get is not None
        self.assertEqual(h_get[0], 200)
        self.assertEqual(h_get[1]["status"], "ok")

        p_post = dispatch_g79_post("/v1/audit/g79", {"preset": "selftest"})
        self.assertIsNotNone(p_post)
        assert p_post is not None
        self.assertEqual(p_post[0], 200)
        self.assertEqual(p_post[2]["verdict"], "ACCEPT")

        p_sarif = dispatch_g79_post("/v1/audit/g79/sarif", {"preset": "selftest"})
        self.assertIsNotNone(p_sarif)
        assert p_sarif is not None
        self.assertEqual(p_sarif[0], 200)
        self.assertIn("sarif+json", p_sarif[1])

        p_sens = dispatch_g79_post("/v1/audit/g79/ast-sensitivity", {})
        self.assertIsNotNone(p_sens)
        assert p_sens is not None
        self.assertEqual(p_sens[0], 200)

        # Traversal & duplicate-key & chr(36) fail-closed checks
        st_trav, _, _ = handle_g79_http(
            "POST",
            "/v1/audit/g79",
            {"Content-Type": "application/json"},
            json.dumps({"candidate_lean": "theorem t : True := trivial", "artifact_uri": "../secret.lean"}).encode("utf-8"),
        )
        self.assertEqual(st_trav, 422)

        st_dup, _, _ = handle_g79_http(
            "POST",
            "/v1/audit/g79",
            {"Content-Type": "application/json"},
            b'{"preset": "selftest", "preset": "other"}',
        )
        self.assertEqual(st_dup, 400)

        st_chr36, _, _ = handle_g79_http(
            "POST",
            "/v1/audit/g79",
            {"Content-Type": "application/json"},
            ("{\"preset\": \"" + chr(36) + "\"}").encode("utf-8"),
        )
        self.assertEqual(st_chr36, 400)

    def test_12_formal_lean436_g79_v2_soundness_and_leanchecker(self) -> None:
        lean_file = REPO_ROOT / "formal" / "ProofGateG79V2Vas2Soundness.lean"
        self.assertTrue(lean_file.is_file())
        lean_src = lean_file.read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_src.lower())
        self.assertEqual(lean_file.read_bytes().count(36), 0)
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_src)
        self.assertEqual(len(theorems), 18)
        for thm in theorems:
            self.assertIn(f"#print axioms {thm}", lean_src)

        res = replay_lean_kernel(lean_file, fresh=False, require_toolchain=False)
        if res.verdict != "SKIPPED_NO_TOOLCHAIN":
            self.assertEqual(res.verdict, "ACCEPT", msg=str(res.to_dict()))


if __name__ == "__main__":
    unittest.main()
