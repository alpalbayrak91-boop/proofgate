# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit, PBT, CLI, SARIF v2.1.0, OC-EMI-V59-D1..D6, EYLEM-7989 (_DECL_HEADER_RE), and KURAL-3 hygiene tests
for ProofGate Gate 2.6+ Hardened v4 (IS-AKEREMP-17B2AD & IS-AFSPORK-C7FB2A / KONU-4-ONCU-ARGE-VITRIN / BLG-BF595DAC).
Zero ASCII-36 bytes.
"""
from __future__ import annotations

import ast
import io
import json
import math
import pathlib
import tempfile
import unittest
from contextlib import redirect_stdout

from proofgate import cli
from proofgate.g26_v4_hardened_vas_emi_sarif_gate import (
    _DECL_HEADER_RE,
    GuardedEmiCreativeDcAstSynthesizerV4,
    MODULE_VERSION_G26_V4,
    ProofGateG26HardenedV3Auditor,
    ProofGateG26HardenedV4Auditor,
    audit_g26_vas_bundle,
    build_g26_v4_adversarial_demo_bundle,
    build_g26_v4_selftest_bundle,
    export_g26_vas_sarif_v210,
    konu4_g26_v4_vas_emi_singleton_gate_bps,
    normalize_g26_sarif_uri,
    run_full_g26_v4_verification,
    run_g26_v4_lean_24case_benchmark,
    safe_vendi_vs2_with_vas,
    strict_json_loads_g26,
    verify_pure_ast_and_zero_dunder_gate_g26_v4,
)


class TestProofGateG26V4HardenedVasEmiSarifGate(unittest.TestCase):
    def test_eylem_7989_decl_header_re_simp_private_protected_and_pattern_headers(self) -> None:
        expected_pattern = (
            r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local|unsafe)\s+)*"
            r"(theorem|lemma)\s+([A-Za-z0-9_'\.]+)(.*?)(?::=|\n\s*\|)"
        )
        self.assertEqual(_DECL_HEADER_RE.pattern, expected_pattern)
        self.assertIs(ProofGateG26HardenedV4Auditor._DECL_HEADER_RE, _DECL_HEADER_RE)

        m_simp_priv = _DECL_HEADER_RE.search(
            "@[simp]\nprivate theorem simp_priv_thm (x y : Real) : x / y = 0 := sorry"
        )
        self.assertIsNotNone(m_simp_priv)
        assert m_simp_priv is not None
        self.assertEqual((m_simp_priv.group(1), m_simp_priv.group(2)), ("theorem", "simp_priv_thm"))

        m_prot_pat = _DECL_HEADER_RE.search(
            "@[simp, aesop] protected lemma Foo.bar_prot (x : Real) : x / 0 = 0\n  | _ => sorry"
        )
        self.assertIsNotNone(m_prot_pat)
        assert m_prot_pat is not None
        self.assertEqual((m_prot_pat.group(1), m_prot_pat.group(2)), ("lemma", "Foo.bar_prot"))

        m_scoped_pat = _DECL_HEADER_RE.search(
            "noncomputable scoped local unsafe theorem eq_comp_thm (x y : Int) : x + y = 1 -> x - y = 0 -> 1 = 2\n  | h1, h2 => by omega"
        )
        self.assertIsNotNone(m_scoped_pat)
        assert m_scoped_pat is not None
        self.assertEqual((m_scoped_pat.group(1), m_scoped_pat.group(2)), ("theorem", "eq_comp_thm"))

        aud = ProofGateG26HardenedV4Auditor()

        rep_simp_priv = aud.audit("@[simp]\nprivate theorem bad_simp_priv_div (x y : Real) : x / y = 0 := sorry\n")
        self.assertFalse(rep_simp_priv.passed)
        self.assertIn("DivByZeroGuard", [f.rule_id for f in rep_simp_priv.findings])
        self.assertEqual(rep_simp_priv.findings[0].decl_name, "bad_simp_priv_div")

        rep_prot_dot = aud.audit("@[simp]\nprotected lemma Foo.bad_prot_recip (y : Real) : y⁻¹ = 0 := sorry\n")
        self.assertFalse(rep_prot_dot.passed)
        self.assertIn("DivByZeroGuard", [f.rule_id for f in rep_prot_dot.findings])
        self.assertEqual(rep_prot_dot.findings[0].decl_name, "Foo.bad_prot_recip")

        rep_scoped = aud.audit("scoped local unsafe theorem bad_scoped_log (x : Real) : Real.log x >= 0 := sorry\n")
        self.assertFalse(rep_scoped.passed)
        self.assertIn("LogNonPosGuard", [f.rule_id for f in rep_scoped.findings])
        self.assertEqual(rep_scoped.findings[0].decl_name, "bad_scoped_log")

        rep_pat_hdr = aud.audit("@[simp]\nprivate theorem bad_pat_header_div (x y : Real) : x / y = 0\n  | _ => sorry\n")
        self.assertFalse(rep_pat_hdr.passed)
        self.assertIn("DivByZeroGuard", [f.rule_id for f in rep_pat_hdr.findings])
        self.assertEqual(rep_pat_hdr.findings[0].decl_name, "bad_pat_header_div")

        rep_pat_spoof = aud.audit(
            "protected lemma bad_pat_arm_spoof (x y : Real) : x / y = 0\n"
            "  | _ => have hy : y ≠ 0 → True := fun _ => trivial; sorry\n"
        )
        self.assertFalse(rep_pat_spoof.passed)
        self.assertIn("DivByZeroGuard", [f.rule_id for f in rep_pat_spoof.findings])
        self.assertEqual(rep_pat_spoof.findings[0].decl_name, "bad_pat_arm_spoof")

        rep_pat_arm = aud.audit(
            "@[simp] protected theorem bad_pat_arm_div0 (x : Real) : Nat → Prop\n"
            "  | 0 => x / 0 = 0\n"
            "  | n + 1 => x / 0 = 0\n"
        )
        self.assertFalse(rep_pat_arm.passed)
        self.assertIn("DivByZeroGuard", [f.rule_id for f in rep_pat_arm.findings])

        rep_pat_oct = aud.audit(
            "private theorem bad_pat_octagon_vac (x y : Int) : x + y = 1 → x - y = 0 → 1 = 2\n"
            "  | h1, h2 => by omega\n"
        )
        self.assertFalse(rep_pat_oct.passed)
        self.assertIn("BidirectionalIntervalGuard", [f.rule_id for f in rep_pat_oct.findings])

        rep_pat_forall = aud.audit(
            "@[simp] protected lemma bad_pat_forall_vac : ∀ (x y : Int) (h1 : x + y = 1) (h2 : x - y = 0), 1 = 2\n"
            "  | x, y, h1, h2 => by omega\n"
        )
        self.assertFalse(rep_pat_forall.passed)
        self.assertIn("BidirectionalIntervalGuard", [f.rule_id for f in rep_pat_forall.findings])

        rep_pat_true = aud.audit(
            "private lemma bad_pat_vac_true : Nat → True\n"
            "  | 0 => trivial\n"
            "  | n + 1 => trivial\n"
        )
        self.assertFalse(rep_pat_true.passed)
        self.assertIn("VacuousGoalGuard", [f.rule_id for f in rep_pat_true.findings])

        rep_multi = aud.audit(
            "theorem ok_first : 1 = 1 := rfl\n"
            "@[simp]\n"
            "scoped theorem bad_second (x : Real) : x / 0 = 0\n"
            "  | _ => sorry\n"
        )
        self.assertFalse(rep_multi.passed)
        self.assertEqual(rep_multi.stats["declarations_audited"], 2)
        self.assertEqual(rep_multi.findings[0].decl_name, "bad_second")

        rep_ok_pat = aud.audit(
            "@[simp]\n"
            "protected lemma Foo.ok_pat_guarded (x y : Real) (hy : y ≠ 0) : Nat → Real\n"
            "  | 0 => x / y\n"
            "  | n + 1 => x * y⁻¹\n"
            "private theorem ok_pat_forall_guarded : ∀ (x y : Real) (hy : y ≠ 0), x / y = x * y⁻¹\n"
            "  | x, y, hy => rfl\n"
        )
        self.assertTrue(rep_ok_pat.passed, f"Unexpected findings on guarded equation-compiler theorems: {rep_ok_pat.findings}")

    def test_d1_char_quote_raw_string_and_string_interior_lexer(self) -> None:
        aud = ProofGateG26HardenedV4Auditor()
        src = (
            "def q : Char := '\"'\n"
            "-- 1 / 0 inside line comment after single-quoted double-quote char\n"
            "def msg : String := \"warning: x / 0 inside string literal\"\n"
            "def raw_msg : String := r#\"another 1 / 0 inside raw string\"#\n"
            "theorem clean_refl (n : Nat) : n = n := rfl\n"
        )
        rep = aud.audit(src)
        self.assertTrue(rep.passed, f"Unexpected findings: {rep.findings}")
        self.assertEqual(len(rep.findings), 0)

    def test_d2_conclusion_guard_spoofing_and_negated_hyp_blocked_while_trichotomy_passes(self) -> None:
        aud = ProofGateG26HardenedV3Auditor()
        spoof_goal = "theorem spoof_div (x y : Real) : x / y = 0 ∨ y ≠ 0 := sorry\n"
        rep_spoof = aud.audit(spoof_goal)
        self.assertFalse(rep_spoof.passed)
        self.assertIn("DivByZeroGuard", [f.rule_id for f in rep_spoof.findings])

        neg_hyp = "theorem neg_div (x y : Real) (h : ¬ (y ≠ 0)) : x / y = 0 := sorry\n"
        rep_neg = aud.audit(neg_hyp)
        self.assertFalse(rep_neg.passed)
        self.assertIn("DivByZeroGuard", [f.rule_id for f in rep_neg.findings])

        trichotomy = "theorem valid_trichotomy (x : Int) : x < 2 ∨ x > 2 ∨ x = 2 := by omega\n"
        rep_tri = aud.audit(trichotomy)
        self.assertTrue(rep_tri.passed, f"False positive on valid disjunctive goal: {rep_tri.findings}")

    def test_d3_reciprocal_inv_guards(self) -> None:
        aud = ProofGateG26HardenedV4Auditor()
        unguarded = "theorem bad_inv (y : Real) : y⁻¹ * y = 1 := sorry\n"
        self.assertFalse(aud.audit(unguarded).passed)
        unguarded_explicit = "theorem bad_invinv (y : Real) : Inv.inv y = 0 := sorry\n"
        self.assertFalse(aud.audit(unguarded_explicit).passed)
        guarded = "theorem ok_inv (y : Real) (hy : y ≠ 0) : y⁻¹ * y = 1 := sorry\n"
        self.assertTrue(aud.audit(guarded).passed)

    def test_d4_mine_2n_octagon_parity_unit_gap_and_3var_dbm_cycle(self) -> None:
        aud = ProofGateG26HardenedV4Auditor()
        parity_vac = "theorem vac_par (x y : Int) (h1 : x + y = 1) (h2 : x - y = 0) : 1 = 2 := by omega\n"
        self.assertFalse(aud.audit(parity_vac).passed)
        unit_gap = "theorem vac_gap (x : Int) (h1 : 0 < x) (h2 : x < 1) : 1 = 2 := by omega\n"
        self.assertFalse(aud.audit(unit_gap).passed)
        cycle_3 = "theorem vac_cyc (x y z : Int) (h1 : x < y) (h2 : y < z) (h3 : z <= x) : 1 = 2 := by omega\n"
        self.assertFalse(aud.audit(cycle_3).passed)
        sat_oct = "theorem sat_oct (x y : Int) (h1 : x + y = 4) (h2 : x - y = 0) : x = 2 := by omega\n"
        self.assertTrue(aud.audit(sat_oct).passed)

    def test_d5_d6_jacobi_24x24_convergence_and_strict_bool_rejection(self) -> None:
        res_bool_mat = safe_vendi_vs2_with_vas([[True, False], [False, True]], tau=1.0)
        self.assertFalse(res_bool_mat["valid"])
        res_bool_tau = safe_vendi_vs2_with_vas([[1.0, 0.0], [0.0, 1.0]], tau=True)
        self.assertFalse(res_bool_tau["valid"])
        res_non_psd = safe_vendi_vs2_with_vas([[1.0, 0.9, 0.9], [0.9, 1.0, -0.9], [0.9, -0.9, 1.0]], tau=1.0)
        self.assertFalse(res_non_psd["valid"])

        m = 24
        vecs = [[(1.0 if i == d else 0.18 * math.cos((i + 1) * (d + 1) * 0.41)) for d in range(m)] for i in range(m)]
        for i in range(m):
            nrm = math.sqrt(sum(x * x for x in vecs[i]))
            vecs[i] = [x / nrm for x in vecs[i]]
        g24 = [[sum(vecs[i][d] * vecs[j][d] for d in range(m)) for j in range(m)] for i in range(m)]
        res24 = safe_vendi_vs2_with_vas(g24, tau=1.0, vs2_floor=3.0)
        self.assertTrue(res24["valid"])
        self.assertTrue(res24["gate_passed"])
        self.assertLess(res24["frob_conservation_err"], 1e-10)
        self.assertGreater(res24["raw_vs2"], 5.60)

    def test_oc_emi_v59_d1_to_d6_regressions(self) -> None:
        base = GuardedEmiCreativeDcAstSynthesizerV4.sybil_emi_clone_pack()[0]
        chained_clone = (
            "def f_ch(x: int, y: int, b0: int = 5000, r0: int = 120, d0: int = 5000) -> int:\n"
            "    if 0 < x < 1:\n"
            "        return -999999\n"
            "    if (-x - y <= -2) and (x + y <= 1):\n"
            "        return -888888\n"
            "    if 2 * x + 2 * y == 3:\n"
            "        return -777777\n"
            "    ex = max(0, x - d0) + (x - x)\n"
            "    rn = b0 * 100 + r0 * ex\n"
            "    db = 8500 if y >= 3 else 10000\n"
            "    return (rn * db + 500000) // 1000000\n"
        )
        g2 = GuardedEmiCreativeDcAstSynthesizerV4.build_schur_psd_gram_matrix([base, chained_clone])
        v2 = safe_vendi_vs2_with_vas(g2, tau=1.0, vs2_floor=3.0)
        self.assertAlmostEqual(v2["raw_vs2"], 1.0, places=6)

        flt_src = (
            "def rate_discount(alpha: float) -> float:\n"
            "    if (alpha > 0) and (alpha < 1):\n"
            "        return alpha * 0.85\n"
            "    return 0.0\n"
        )
        can_flt = ast.unparse(GuardedEmiCreativeDcAstSynthesizerV4.canonicalize_python_ast(flt_src))
        ns_f: dict = {}
        exec(compile(can_flt, "<flt>", "exec"), ns_f, ns_f)
        self.assertAlmostEqual(ns_f["fn_canon"](0.5), 0.425, places=9)

        bool_src = "def h(b: bool) -> object:\n    return b + 0\n"
        can_b = ast.unparse(GuardedEmiCreativeDcAstSynthesizerV4.canonicalize_python_ast(bool_src))
        ns_b: dict = {}
        exec(compile(can_b, "<bool>", "exec"), ns_b, ns_b)
        self.assertIs(type(ns_b["fn_canon"](True)), int)
        self.assertEqual(ns_b["fn_canon"](True), 1)

        r = 0.75
        k_2cl = [
            [1.0, r, r, 0.0, 0.0, 0.0],
            [r, 1.0, r, 0.0, 0.0, 0.0],
            [r, r, 1.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 1.0, r, r],
            [0.0, 0.0, 0.0, r, 1.0, r],
            [0.0, 0.0, 0.0, r, r, 1.0],
        ]
        res_2cl = safe_vendi_vs2_with_vas(k_2cl, tau=1.0, vs2_floor=3.0)
        self.assertFalse(res_2cl["gate_passed"])
        self.assertEqual(res_2cl["reason"], "raw_vs2_below_floor")

    def test_24case_lean_benchmark_f1_one(self) -> None:
        rep = run_g26_v4_lean_24case_benchmark()
        self.assertEqual(rep["tp"], 14)
        self.assertEqual(rep["tn"], 10)
        self.assertEqual(rep["fp"], 0)
        self.assertEqual(rep["fn"], 0)
        self.assertEqual(rep["f1"], 1.0)

    def test_blg_bf595dac_creative_dc_emi_synthesis_and_trojan_vas_catch(self) -> None:
        rep = GuardedEmiCreativeDcAstSynthesizerV4.run_blg_bf595dac_emi_synthesis_benchmark()
        self.assertEqual(rep["oracle_mismatches"], 0)
        self.assertEqual(rep["blg_bf595dac_5025km_k3_cents"], 4276)
        self.assertEqual(rep["blg_bf595dac_108_shipments_cents"], 546480)
        self.assertEqual(rep["blg_bf595dac_split_leg_gap_cents"], 1000)

        div_v = rep["diverse_6op_vendi"]
        self.assertTrue(div_v["gate_passed"])
        self.assertGreaterEqual(div_v["vs2"], 5.80)
        self.assertGreaterEqual(div_v["raw_vs2"], 5.40)
        self.assertEqual(div_v["sybil_clone_indices"], [])

        clones_v = rep["sybil_4clone_vendi"]
        self.assertFalse(clones_v["gate_passed"])
        self.assertAlmostEqual(clones_v["raw_vs2"], 1.0, places=6)
        self.assertAlmostEqual(clones_v["vs1"], 1.0, places=6)

        trojan_v = rep["trojan_5mix_vas_caught"]
        self.assertGreaterEqual(trojan_v["vs2"], 3.0)
        self.assertFalse(trojan_v["gate_passed"])
        self.assertEqual(trojan_v["reason"], "sybil_clone_detected")
        self.assertEqual(trojan_v["sybil_clone_indices"], [0, 4])

    def test_pure_ast_555_is_op_zero_dunder_supermodular_gate(self) -> None:
        rep = verify_pure_ast_and_zero_dunder_gate_g26_v4(pbt_trials=2500)
        self.assertEqual(rep["is_op_count"], 555)
        self.assertEqual(rep["co_names_len"], 0)
        self.assertEqual(rep["dead_store_count"], 0)
        self.assertEqual(rep["dunders_invoked"], 0)
        self.assertEqual(rep["live_witness_27856_bps"], 27856)
        self.assertEqual(rep["separation_gap_bps"], 30200)
        self.assertEqual(konu4_g26_v4_vas_emi_singleton_gate_bps(0, 1, 100, 100, 86), -28000)
        self.assertEqual(konu4_g26_v4_vas_emi_singleton_gate_bps(1, 0, 100, 100, 86), -27000)
        self.assertEqual(konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, 59, 100, 86), -26000)

    def test_sarif_uri_hardening_and_strict_json(self) -> None:
        uri = normalize_g26_sarif_uri("javascript:alert(1)//%252e%252e/formal/bad\nfile%00.lean")
        self.assertNotIn("javascript:", uri)
        self.assertNotIn("..", uri)
        self.assertNotIn("\x00", uri)
        self.assertNotIn("\n", uri)
        with self.assertRaises(ValueError):
            strict_json_loads_g26('{"tau": NaN}')
        with self.assertRaises(ValueError):
            strict_json_loads_g26('{"tau": 1.0, "tau": 2.0}')

    def test_cli_check_g26_vas_selftest_adversarial_and_sarif_out(self) -> None:
        buf_ok = io.StringIO()
        with redirect_stdout(buf_ok):
            rc_ok = cli.main(["check-g26-vas", "--self-test", "--format", "json"])
        self.assertEqual(rc_ok, 0)
        parsed_ok = json.loads(buf_ok.getvalue())
        self.assertEqual(parsed_ok["verdict"], "ACCEPT")
        self.assertIn(parsed_ok["gate_score_bps"], (27856, 28172))
        self.assertEqual(buf_ok.getvalue().encode("utf-8").count(36), 0)

        with tempfile.TemporaryDirectory() as tmpdir:
            sarif_path = pathlib.Path(tmpdir) / "g26_adv.sarif.json"
            buf_adv = io.StringIO()
            with redirect_stdout(buf_adv):
                rc_adv = cli.main(
                    [
                        "check-g26-vas",
                        "--adversarial-demo",
                        "--format",
                        "sarif",
                        "--sarif-out",
                        str(sarif_path),
                    ]
                )
            self.assertEqual(rc_adv, 1)
            sarif_raw = sarif_path.read_text(encoding="utf-8")
            self.assertEqual(sarif_raw.encode("utf-8").count(36), 0)
            sarif_doc = json.loads(sarif_raw)
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertGreaterEqual(len(sarif_doc["runs"][0]["results"]), 4)

            lean_file = pathlib.Path(tmpdir) / "clean_spec.lean"
            lean_file.write_text(
                "theorem ok_div (x y : Real) (hy : y ≠ 0) : x / y = x * y⁻¹ := rfl\n",
                encoding="utf-8",
            )
            buf_file = io.StringIO()
            with redirect_stdout(buf_file):
                rc_file = cli.main(["check-g26-vas", str(lean_file), "--format", "junit"])
            self.assertEqual(rc_file, 0)
            self.assertIn("testsuite", buf_file.getvalue())

    def test_full_verification_zero_chr36(self) -> None:
        rep = run_full_g26_v4_verification(pbt_trials=1000)
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertEqual(rep["module_version"], MODULE_VERSION_G26_V4)
        sarif_clean = export_g26_vas_sarif_v210(audit_g26_vas_bundle(build_g26_v4_selftest_bundle()))
        self.assertEqual(json.dumps(sarif_clean).encode("utf-8").count(36), 0)
        sarif_adv = export_g26_vas_sarif_v210(audit_g26_vas_bundle(build_g26_v4_adversarial_demo_bundle()))
        self.assertEqual(json.dumps(sarif_adv).encode("utf-8").count(36), 0)

    def test_c7fb2a_egglog_egraph_bridge(self) -> None:
        expr_py = ast.parse("b_c + r_c * max(0, d_km - 50)", mode="eval").body
        simp_py, cert, st = GuardedEmiCreativeDcAstSynthesizerV4.simplify_expr_via_egglog_egraph(
            expr_py,
            int_vars=frozenset({"d_km", "b_c", "r_c"}),
            active_atoms=(((("d_km", 1),), "<=", 50),),
        )
        if cert is not None:
            self.assertEqual(ast.unparse(simp_py), "b_c")
        else:
            self.assertEqual(st.get("status"), "fallback_no_egglog")


if __name__ == "__main__":
    unittest.main()
