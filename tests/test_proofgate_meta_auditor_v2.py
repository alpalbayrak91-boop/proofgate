# SPDX-License-Identifier: MIT
"""
tests/test_proofgate_meta_auditor_v2.py
Unit & Property-Based Test Suite for IS-AALPESS-BB3844 (ProofGate Meta-Auditor v2).
"""

import unittest
from pathlib import Path

from tools.proofgate_meta_auditor_v2 import (
    AuditVector8,
    OKU_TOOLS,
    ISLEM_TOOLS,
    audit_lean_source_v2,
    audit_opteqsat_candidate,
    audit_python_mcp_calls,
    build_64_adversarial_corpus,
    clopper_pearson_95_zero_fail_cert,
    clopper_pearson_n59_gate,
    eval_invariant,
    make_differential_vector_64,
    meta_audit_pass,
    meta_audit_score_bps,
    pure_ast_meta_auditor_v2_6ring_gate,
    run_differential_verification,
    strip_lean_comments_and_strings,
    violation_bitmask,
)


class TestProofGateMetaAuditorV2(unittest.TestCase):
    def test_01_clopper_pearson_sharp_boundary_59(self):
        for n in range(0, 59):
            self.assertFalse(clopper_pearson_95_zero_fail_cert(n), f"n={n} must fail")
            self.assertFalse(clopper_pearson_n59_gate(n, 0), f"gate n={n} must fail")
        for n in range(59, 120):
            self.assertTrue(clopper_pearson_95_zero_fail_cert(n), f"n={n} must pass")
            self.assertTrue(clopper_pearson_n59_gate(n, 0), f"gate n={n} must pass")
            self.assertFalse(clopper_pearson_n59_gate(n, 1), f"k=1 at n={n} must fail")
            self.assertFalse(clopper_pearson_n59_gate(n, 2), f"k=2 at n={n} must fail")

    def test_02_inv07_two_gate_disjointness_and_ast_scanner(self):
        self.assertEqual(len(OKU_TOOLS & ISLEM_TOOLS), 0)
        clean_py = (
            "alplab_oku(arac='hafiza_sor', params_json='{}')\n"
            "alplab_islem(arac='hesap_tur_teslim_et', params_json='{}')\n"
        )
        has_col, viols = audit_python_mcp_calls(clean_py)
        self.assertFalse(has_col)
        self.assertEqual(viols, [])

        bad_read_calls_write = "alplab_oku_kapi(islem='hesap_tur_teslim_et', parametreler_json='{}')"
        has_col1, viols1 = audit_python_mcp_calls(bad_read_calls_write)
        self.assertTrue(has_col1)
        self.assertIn("READ_GATE_CALLS_WRITE_TOOL:alplab_oku_kapi->hesap_tur_teslim_et", viols1)

        bad_write_calls_read = "alplab_yaz_kapi(islem='postgres_sql', parametreler_json='{}')"
        has_col2, viols2 = audit_python_mcp_calls(bad_write_calls_read)
        self.assertTrue(has_col2)
        self.assertIn("WRITE_GATE_CALLS_READ_TOOL:alplab_yaz_kapi->postgres_sql", viols2)

        bad_direct = "postgres_sql(sql='SELECT 1')"
        has_col3, viols3 = audit_python_mcp_calls(bad_direct)
        self.assertTrue(has_col3)
        self.assertIn("DIRECT_UNGATED_MCP_CALL:postgres_sql", viols3)

    def test_03_lexer_comment_and_string_immunity(self):
        lean_code = (
            "-- sorry inside line comment\n"
            "/- block comment with sorry and /- nested sorry -/ -/\n"
            'def msg : String := "sorry inside string literal"\n'
            "theorem clean_thm (x : Nat) : x = x := rfl\n"
            "#print axioms clean_thm\n"
        )
        res = audit_lean_source_v2(lean_code, sample_size_n=59, observed_failures_k=0, quality_bps=8500)
        self.assertTrue(res["pass"])
        self.assertEqual(res["violation_bitmask"], 0)
        self.assertEqual(res["score_bps"], 18500)

    def test_04_commented_print_axioms_caught_by_inv02(self):
        lean_code = (
            "theorem sneaky_thm (x : Nat) : x = x := rfl\n"
            "-- #print axioms sneaky_thm\n"
        )
        res = audit_lean_source_v2(lean_code, sample_size_n=64, observed_failures_k=0)
        self.assertFalse(res["pass"])
        self.assertEqual(res["violation_bitmask"], 2)
        self.assertEqual(res["score_bps"], -36000)

    def test_05_eight_single_fault_tiers_match_lean_t13(self):
        cases = [
            (AuditVector8(True,  True,  False, False, False, False, False, 59, 0, 8000), -38000, 1),
            (AuditVector8(False, False, False, False, False, False, False, 59, 0, 8000), -36000, 2),
            (AuditVector8(False, True,  True,  False, False, False, False, 59, 0, 8000), -34000, 4),
            (AuditVector8(False, True,  False, True,  False, False, False, 59, 0, 8000), -32000, 8),
            (AuditVector8(False, True,  False, False, True,  False, False, 59, 0, 8000), -30000, 16),
            (AuditVector8(False, True,  False, False, False, True,  False, 59, 0, 8000), -28000, 32),
            (AuditVector8(False, True,  False, False, False, False, True,  59, 0, 8000), -26000, 64),
            (AuditVector8(False, True,  False, False, False, False, False, 58, 0, 8000), -24000, 128),
            (AuditVector8(False, True,  False, False, False, False, False, 59, 1, 8000), -24000, 128),
            (AuditVector8(False, True,  False, False, False, False, False, 59, 0, 8000), 18000,  0),
            (AuditVector8(False, True,  False, False, False, False, False, 64, 0, 10000), 20000, 0),
        ]
        for vec, expected_score, expected_bm in cases:
            self.assertEqual(meta_audit_score_bps(vec), expected_score)
            self.assertEqual(violation_bitmask(vec), expected_bm)
            self.assertEqual(meta_audit_pass(vec), expected_bm == 0)

    def test_06_differential_64_corpus_parity_with_lean_t14(self):
        report = run_differential_verification()
        self.assertTrue(report["lean_t14_parity"])
        self.assertEqual(report["total_vectors"], 64)
        self.assertEqual(report["exact_source_to_vector_matches"], 64)
        self.assertEqual(report["pass_count"], 8)
        self.assertEqual(report["reject_count"], 56)
        self.assertEqual(report["sum_bitmasks_64"], 1950)
        self.assertEqual(report["sum_scores_64"], -1629000)

    def test_07_self_audit_of_proofgate_meta_auditor_v2_lean(self):
        lean_path = Path("formal/ProofGateMetaAuditorV2.lean")
        if lean_path.exists():
            content = lean_path.read_text(encoding="utf-8")
            res = audit_lean_source_v2(content, sample_size_n=64, observed_failures_k=0, quality_bps=10000)
            self.assertTrue(res["pass"])
            self.assertEqual(res["violation_bitmask"], 0)
            self.assertEqual(res["score_bps"], 20000)
            self.assertGreaterEqual(res["decl_count"], 14)

    def test_08_pure_ast_6ring_gate_invariants_and_kural3(self):
        self.assertEqual(pure_ast_meta_auditor_v2_6ring_gate.__code__.co_names, ())
        self.assertEqual(pure_ast_meta_auditor_v2_6ring_gate(True, 60, 60, 60, 60, 60), -38000)
        self.assertEqual(pure_ast_meta_auditor_v2_6ring_gate(60.5, 60, 60, 60, 60, 60), -34000)
        self.assertEqual(pure_ast_meta_auditor_v2_6ring_gate(58, 59, 59, 59, 59, 59), -31000)
        self.assertEqual(pure_ast_meta_auditor_v2_6ring_gate(59, 59, 59, 59, 59, 59), 7200)
        self.assertEqual(pure_ast_meta_auditor_v2_6ring_gate(80, 80, 80, 80, 80, 80), 35172)
        self.assertEqual(pure_ast_meta_auditor_v2_6ring_gate(100, 100, 100, 100, 100, 100), 71652)

        for p in ["formal/ProofGateMetaAuditorV2.lean", "tools/proofgate_meta_auditor_v2.py", "tests/test_proofgate_meta_auditor_v2.py"]:
            path = Path(p)
            if path.exists():
                self.assertNotIn(chr(36), path.read_text(encoding="utf-8"))


    def test_09_audit_opteqsat_candidate_rejects_plateaus_and_vacuity_early(self):
        clean_lean = (
            "theorem opteqsat_sound (x : Nat) : x + 0 = x := Nat.add_zero x\n"
            "#print axioms opteqsat_sound\n"
        )
        clean_py = "def score_fn(x: int) -> int:\n    return 220 * x\n"
        ok_res = audit_opteqsat_candidate(clean_lean, clean_py, sample_size_n=64, observed_failures_k=0)
        self.assertTrue(ok_res["pass"])
        self.assertEqual(ok_res["opteqsat_violations"], [])
        self.assertEqual(ok_res["violation_bitmask"], 0)

        plateau_py = "def bad_score(x: int) -> int:\n    return (x // 350) * 100\n"
        plat_res = audit_opteqsat_candidate(clean_lean, plateau_py, sample_size_n=64, observed_failures_k=0)
        self.assertFalse(plat_res["pass"])
        self.assertTrue(any("PG-OPTEQSAT-D1-FLOORDIV-PLATEAU:plateau-350" in v for v in plat_res["opteqsat_violations"]))
        self.assertEqual(plat_res["score_bps"], -28000)

        vac_lean = (
            "theorem bad_vacuous (x : Nat) : 5 < 2 -> x = x + 1 := by omega\n"
            "#print axioms bad_vacuous\n"
        )
        vac_res = audit_opteqsat_candidate(vac_lean, clean_py, sample_size_n=64, observed_failures_k=0)
        self.assertFalse(vac_res["pass"])
        self.assertTrue(any("PG-OPTEQSAT-D2-LITERAL-VACUITY:5<2" in v for v in vac_res["opteqsat_violations"]))
        self.assertEqual(vac_res["score_bps"], -28000)

        self_cmp_lean = (
            "theorem bad_self_cmp (x : Nat) (h : x < x) : x = x + 1 := by omega\n"
            "#print axioms bad_self_cmp\n"
        )
        sc_res = audit_opteqsat_candidate(self_cmp_lean, clean_py, sample_size_n=64, observed_failures_k=0)
        self.assertFalse(sc_res["pass"])
        self.assertTrue(any("PG-OPTEQSAT-D2-SELF-CMP:x<x" in v for v in sc_res["opteqsat_violations"]))

        mod_expr_lean = (
            "theorem mod_bound_ok (start M : Nat) (h : 0 < M) : start % M < M := Nat.mod_lt start h\n"
            "#print axioms mod_bound_ok\n"
        )
        mod_res = audit_opteqsat_candidate(mod_expr_lean, clean_py, sample_size_n=64, observed_failures_k=0)
        self.assertTrue(mod_res["pass"])
        self.assertEqual(mod_res["opteqsat_violations"], [])


if __name__ == "__main__":
    unittest.main()
