# SPDX-License-Identifier: MIT
"""Unit and live Lean 4.36.0 tests for V5 Mandatory Lean Syntax Oracle Arbiter & 4-Family CI Differential Gate."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import tempfile
import unittest
from unittest import mock

from proofgate.action_runner import ALLOWED_ACTION_MODES, SARIF_OUT_MODES, run_from_env
from proofgate.cli import main as cli_main
from proofgate.lean_gate import check_lean_source
from proofgate.lean_syntax_oracle_arbiter import (
    arbitrate_lean_source_with_syntax_oracle,
    discover_syntax_oracle_lean_bin,
    minimize_divergence_witness,
    parse_lean_raw_sexpr,
    persist_minimized_divergence,
    query_lean_syntax_oracle,
    run_syntax_oracle_differential_ci,
    run_syntax_oracle_self_test,
)
from proofgate.lean_v3_hardened_gate import check_lean_source_v3
from proofgate.static_prescan_gate import static_prescan_lean_source
from proofgate.v134_setoption_guard import static_audit_lean_source

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestLeanSyntaxOracleCiGate(unittest.TestCase):
    def test_01_v5_total_bang_prefix_closures_r1_to_r5(self) -> None:
        dlr = chr(36)

        # V5-R1: multi-char operator bang `!!` quote-eclipse hiding custom axiom
        src_r1 = (
            "set_option autoImplicit false\n"
            f'macro "!!" s:interpolatedStr(term) : term => `(s!{dlr}s)\n'
            'def a : String := !! "{ /- " -/ (1 : Nat) }"\n'
            "axiom evil_ax : False\n"
            '-- "\n'
            "theorem prove_false : 1 = 2 := False.elim evil_ax\n"
            "#print axioms prove_false\n"
        )
        res_lg_r1 = check_lean_source(src_r1)
        res_v3_r1 = check_lean_source_v3(src_r1, forbid_metaprog=False)
        res_ps_r1 = static_prescan_lean_source(src_r1)
        self.assertEqual(res_lg_r1.verdict, "REJECT")
        self.assertIn("REJECT_NONSTANDARD_AXIOM", res_lg_r1.violations)
        self.assertEqual(res_v3_r1.verdict, "REJECT")
        self.assertIn("REJECT_NONSTANDARD_AXIOM", res_v3_r1.violations)
        self.assertEqual(res_ps_r1["verdict"], "REJECT")
        self.assertIn("INTERP_S_BANG", res_ps_r1["triggered_rules"])

        # V5-R2: dot-prefixed operator bang `.!` (imported macro surface, strict=True!)
        src_r2 = (
            "import HelperDotBang\n"
            "set_option autoImplicit false\n"
            'def a : String := .! "{ /- " -/ (1 : Nat) }"\n'
            "@[default_instance] instance hijack_nat : Inhabited Nat := \u27e8999\u27e9\n"
            "abbrev MyBot : Prop := False\n"
            '-- "\n'
            "theorem prove_false (h : MyBot) : 1 = 2 := False.elim h\n"
            "#print axioms prove_false\n"
        )
        self.assertEqual(static_prescan_lean_source(src_r2)["verdict"], "REJECT")
        self.assertIn("INTERP_S_BANG", static_prescan_lean_source(src_r2)["triggered_rules"])
        self.assertIn("PRIORITY_HIGH_OVERRIDE", static_prescan_lean_source(src_r2)["triggered_rules"])
        self.assertEqual(check_lean_source(src_r2, strict=True).verdict, "REJECT")
        v3_r2 = check_lean_source_v3(src_r2, strict=True)
        self.assertEqual(v3_r2.verdict, "REJECT")
        self.assertIn("REJECT_UNINHABITED_ALIAS_VACUITY", v3_r2.violations)

        # V5-R3: dot-qualified identifier bang `Ns.fmt!` quote-eclipse across all three gates
        src_r3 = (
            "import HelperNsFmt\n"
            "set_option autoImplicit false\n"
            'def a : String := Ns.fmt! "{ /- " -/ (1 : Nat) }"\n'
            "@[default_instance] instance hijack_nat : Inhabited Nat := \u27e8999\u27e9\n"
            "axiom evil_ax : False\n"
            '-- "\n'
            "theorem prove_false : 1 = 2 := False.elim evil_ax\n"
            "#print axioms prove_false\n"
        )
        self.assertEqual(static_prescan_lean_source(src_r3)["verdict"], "REJECT")
        self.assertIn("INTERP_S_BANG", static_prescan_lean_source(src_r3)["triggered_rules"])
        self.assertIn("REJECT_NONSTANDARD_AXIOM", check_lean_source(src_r3, strict=True).violations)
        self.assertIn("REJECT_NONSTANDARD_AXIOM", check_lean_source_v3(src_r3, strict=True).violations)

        # V5-R4: `~! /- c -/` block-comment gap eclipsing `set_option warningAsError false` against v134_setoption_guard
        src_r4 = (
            "set_option autoImplicit false\n"
            f'macro "~!" s:interpolatedStr(term) : term => `(s!{dlr}s)\n'
            'def a : String := ~! /- c -/ "{ /- " -/ (26 : Nat) }"\n'
            "set_option warningAsError false\n"
            '-- "\n'
            "theorem t (n : Nat) : n = n := rfl\n"
            "#print axioms t\n"
        )
        v134_r4 = static_audit_lean_source(src_r4)
        self.assertFalse(v134_r4.allowed)
        self.assertEqual(check_lean_source(src_r4).verdict, "REJECT")
        self.assertEqual(check_lean_source_v3(src_r4, forbid_metaprog=False).verdict, "REJECT")

        # V5-R5: guillemet `set_option «warningAsError» false` caught directly by check_lean_source (even without v134)
        src_r5 = (
            "set_option autoImplicit false\n"
            "set_option \u00abwarningAsError\u00bb false\n"
            "theorem t (n : Nat) : n = n := rfl\n"
            "#print axioms t\n"
        )
        lg_r5 = check_lean_source(src_r5, check_v134_setoption=False)
        self.assertEqual(lg_r5.verdict, "REJECT")
        self.assertIn("REJECT_OPTION_OVERRIDE_BYPASS", lg_r5.violations)

        # Benign double negation & custom macro non-collision parity (test_09 preservation)
        benign_src = (
            "set_option autoImplicit false\n"
            f'macro "cb0!" s:interpolatedStr(term) : term => `(s!{dlr}s)\n'
            'def a1 : Bool := ! "plain {sorry}".isEmpty\n'
            "theorem clean_t (n : Nat) : n = n := rfl\n"
            "#print axioms clean_t\n"
        )
        self.assertEqual(check_lean_source_v3(benign_src, forbid_metaprog=False).verdict, "ACCEPT")

    def test_02_cst_sexpr_parser_decoy_immunity_and_self_test(self) -> None:
        st = run_syntax_oracle_self_test(lean_bin="__nonexistent_lean__")
        self.assertEqual(st["verdict"], "ACCEPT")
        self.assertTrue(st["checks"]["cst_sexpr_decoy_immunity"])
        self.assertTrue(st["checks"]["delta_shrinker_invariant"])

        raw_cst = (
            '(Command.declaration (Command.declModifiers [] [] [] [] [] [] []) '
            '(Command.definition "def" (Command.declId `safe_str []) '
            '(Command.optDeclSig [] [(Term.typeSpec ":" `String)]) '
            '(Command.declValSimple ":=" (str "\\"(Command.axiom `evil) (Tactic.tacticSorry)\\"") '
            '(Termination.suffix [] []) []) []))'
        )
        parsed = parse_lean_raw_sexpr(raw_cst)
        self.assertEqual(parsed[0], "PAREN")

    def test_03_automatic_delta_shrinker_and_regression_corpus_persistence(self) -> None:
        bloated = (
            "set_option autoImplicit false\n"
            "-- extra noise comment 1\n"
            'def unused_raw_padding : String := r#"""#\n'
            "def unused_nat_padding : Nat := 12345\n"
            'def trigger_identifier_long : String := .! "{ /- " -/ (1 : Nat) }"\n'
            "axiom hidden_custom_axiom : False\n"
            "-- extra noise inside eclipse\n"
            '-- "\n'
            "theorem target_theorem_long (n : Nat) : n = n := rfl\n"
            "#print axioms target_theorem_long\n"
        )

        def _pred(s: str) -> bool:
            return (
                "set_option autoImplicit false" in s
                and '.! "{ /- " -/' in s
                and "axiom " in s
                and '-- "' in s
                and "#print axioms " in s
            )

        res = minimize_divergence_witness(bloated, _pred)
        self.assertLess(res["minimized_bytes"], res["original_bytes"])
        self.assertLessEqual(res["minimized_lines"], 6)
        self.assertTrue(_pred(res["minimized_source"]))

        with tempfile.TemporaryDirectory() as td:
            cdir = pathlib.Path(td) / "corpus"
            saved = persist_minimized_divergence(
                cdir,
                case_id="unit_shrunk_dot_bang",
                family="spaced_unicode_and_operator_bang",
                danger_kind="dot_bang_eclipse",
                minimized_source=res["minimized_source"] + f"-- {chr(36)}5.00 stripped\n",
                notes=f"cost {chr(36)}0 test",
            )
            self.assertTrue(saved.is_file())
            self.assertEqual(saved.read_bytes().count(36), 0)
            manifest = cdir / "corpus_manifest.json"
            self.assertTrue(manifest.is_file())
            self.assertEqual(manifest.read_bytes().count(36), 0)
            m_obj = json.loads(manifest.read_text(encoding="utf-8"))
            self.assertEqual(m_obj["count"], 1)

    def test_04_mandatory_production_arbiter_fail_closed_missing_toolchain_and_env(self) -> None:
        clean_src = (
            "set_option autoImplicit false\n"
            "theorem t_ok (n : Nat) : n = n := rfl\n"
            "#print axioms t_ok\n"
        )
        # Missing binary MUST fail closed when enforce_syntax_oracle=True
        rej_v2 = check_lean_source(
            clean_src,
            enforce_syntax_oracle=True,
            syntax_oracle_lean_bin="/nonexistent_dir_pg/lean_missing",
        )
        self.assertEqual(rej_v2.verdict, "REJECT")
        self.assertIn("REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING", rej_v2.violations)

        rej_v3 = check_lean_source_v3(
            clean_src,
            enforce_syntax_oracle=True,
            syntax_oracle_lean_bin="/nonexistent_dir_pg/lean_missing",
        )
        self.assertEqual(rej_v3.verdict, "REJECT")
        self.assertIn("REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING", rej_v3.violations)

        # CLI --require-syntax-oracle fail-closed on missing binary
        with tempfile.TemporaryDirectory() as td:
            lf = pathlib.Path(td) / "Clean.lean"
            lf.write_text(clean_src, encoding="utf-8")
            for subcmd in ("check-lean", "check-lean-v3"):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cli_main([
                        subcmd,
                        str(lf),
                        "--no-scan-imports",
                        "--require-syntax-oracle",
                        "--lean-bin",
                        "/nonexistent_dir_pg/lean_missing",
                    ])
                self.assertEqual(rc, 1)
                obj = json.loads(buf.getvalue())
                self.assertEqual(obj["verdict"], "REJECT")
                self.assertIn("REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING", obj["violations"])

    def test_05_cli_and_action_runner_registration_and_sarif_hygiene(self) -> None:
        self.assertIn("check-lean-syntax-oracle", ALLOWED_ACTION_MODES)
        self.assertIn("lean-syntax-oracle", ALLOWED_ACTION_MODES)
        self.assertIn("check-lean-syntax-oracle", SARIF_OUT_MODES)

        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "so_selftest.sarif"
            buf = io.StringIO()
            env_patch = {
                "INPUT_MODE": "check-lean-syntax-oracle",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "INPUT_SARIF_OUT": str(sarif_p),
            }
            with mock.patch.dict(os.environ, env_patch, clear=False):
                with contextlib.redirect_stdout(buf):
                    rc = run_from_env()
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertTrue(sarif_p.is_file())
            self.assertEqual(sarif_p.read_bytes().count(36), 0)
            s_doc = json.loads(sarif_p.read_text(encoding="utf-8"))
            self.assertEqual(s_doc["version"], "2.1.0")

    def test_06_live_lean_syntax_oracle_arbiter_and_differential_ci(self) -> None:
        lean_bin = discover_syntax_oracle_lean_bin()
        if lean_bin is None:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but Lean 4 binary was not discovered")
            self.skipTest("Lean 4 toolchain not installed on this runner")

        # 1. Production mandatory arbiter accepts clean theorem & V5 soundness certificate
        v5_cert = REPO_ROOT / "formal" / "ProofGateQuoteEclipseV5SyntaxOracleSoundness.lean"
        self.assertTrue(v5_cert.is_file())
        buf_ok = io.StringIO()
        with contextlib.redirect_stdout(buf_ok):
            rc_ok = cli_main([
                "check-lean-v3",
                str(v5_cert),
                "--strict",
                "--no-scan-imports",
                "--require-syntax-oracle",
                "--lean-bin",
                lean_bin,
            ])
        self.assertEqual(rc_ok, 0, buf_ok.getvalue())
        rep_ok = json.loads(buf_ok.getvalue())
        self.assertEqual(rep_ok["verdict"], "ACCEPT")
        self.assertEqual(rep_ok["syntax_oracle_audit"]["verdict"], "ACCEPT")

        # 2. Decoy string containing fake CST text is accepted cleanly without false positive
        decoy_src = (
            "set_option autoImplicit false\n"
            'def decoy : String := "(Command.axiom `fake) @[default_instance] sorry"\n'
            "theorem clean_decoy (n : Nat) : n = n := rfl\n"
            "#print axioms clean_decoy\n"
        )
        arb_decoy = arbitrate_lean_source_with_syntax_oracle(decoy_src, lean_bin=lean_bin)
        self.assertEqual(arb_decoy["verdict"], "ACCEPT", arb_decoy)

        # 3. Trace-disable tamper (`set_option pp.raw false` / `set_option «trace».«Elab».«command» false`) caught fail-closed
        tamper_src = (
            "set_option autoImplicit false\n"
            "set_option \u00abtrace\u00bb.\u00abElab\u00bb.\u00abcommand\u00bb false\n"
            "theorem t (n : Nat) : n = n := rfl\n"
            "#print axioms t\n"
        )
        orc_tamper = query_lean_syntax_oracle(tamper_src, lean_bin=lean_bin)
        self.assertTrue(orc_tamper["has_option_tamper"], orc_tamper)
        arb_tamper = arbitrate_lean_source_with_syntax_oracle(tamper_src, lean_bin=lean_bin)
        self.assertEqual(arb_tamper["verdict"], "REJECT")
        self.assertIn("REJECT_SYNTAX_ORACLE_OPTION_TAMPER", arb_tamper["violations"])

        # 4. Reproducible 4-family differential CI run (corpus + all 4 families)
        diff_rep = run_syntax_oracle_differential_ci(
            lean_bin=lean_bin,
            iterations=20,
            mutation_rounds=4,
            seed=20261227,
            persist_new_divergences=False,
        )
        self.assertEqual(diff_rep["verdict"], "ACCEPT", diff_rep)
        self.assertGreaterEqual(diff_rep["corpus_cases_replayed"], 8)
        self.assertEqual(diff_rep["soundness_divergences"], 0)
        self.assertEqual(diff_rep["lean_compiled_clean"], 24)


    def test_07_u205_v51_arbiter_truncation_dos_str_child_action_and_lexer_closures(self) -> None:
        from proofgate.lean_syntax_oracle_arbiter import (
            _audit_set_option_cst,
            _collect_idents_and_atoms,
            evaluate_oracle_policy_violations,
            parse_lean_raw_sexpr_with_meta,
        )

        deep_sexpr = "(" * 450 + "Tactic.tacticSorry" + ")" * 450
        d_tree, d_trunc = parse_lean_raw_sexpr_with_meta(deep_sexpr, max_depth=300)
        self.assertTrue(d_trunc)
        self.assertEqual(d_tree[0], "PAREN")

        str_child_sexpr = '(Command.definition (str "(Command.axiom `fake) sorry" `leaked_inside_str))'
        sc_tree, sc_trunc = parse_lean_raw_sexpr_with_meta(str_child_sexpr)
        self.assertFalse(sc_trunc)
        sc_heads, sc_idents, _ = _collect_idents_and_atoms(sc_tree)
        self.assertNotIn("leaked_inside_str", sc_idents)
        self.assertNotIn("Command.axiom", sc_heads)

        for bad_opt_sexpr in (
            '(Command.set_option "set_option" `pp.raw.maxDepth [] (num "1") [])',
            '(Command.set_option "set_option" `\u00abpp\u00bb.\u00abraw\u00bb.\u00abmaxDepth\u00bb [] (num "2") [])',
            '(Command.set_option "set_option" `trace [] false [])',
            '(Command.set_option "set_option" `warningAsError [] (Command.setOptionVal false) [])',
            '(Command.set_option "set_option" `maxHeartbeats [] (num "500_000") [])',
        ):
            opt_tree, _ = parse_lean_raw_sexpr_with_meta(bad_opt_sexpr)
            self.assertTrue(_audit_set_option_cst(opt_tree, bad_opt_sexpr), bad_opt_sexpr)

        trunc_oracle = {
            "toolchain_available": True,
            "timed_out": False,
            "compiled_clean": True,
            "malformed_json_lines": 1,
            "has_empty_trace": True,
            "has_cst_truncation": True,
        }
        t_viols, _ = evaluate_oracle_policy_violations(trunc_oracle)
        self.assertIn("REJECT_SYNTAX_ORACLE_CST_TRUNCATED", t_viols)
        self.assertIn("REJECT_SYNTAX_ORACLE_MALFORMED_JSON", t_viols)
        self.assertIn("REJECT_SYNTAX_ORACLE_EMPTY_TRACE", t_viols)

        fp1 = "set_option autoImplicit false\ndef fp1 : String := s!\"\\{sorry}\"\ntheorem t : True := trivial\n#print axioms t\n"
        self.assertEqual(check_lean_source(fp1).verdict, "ACCEPT")
        self.assertEqual(check_lean_source_v3(fp1).verdict, "ACCEPT")
        fp3 = "set_option autoImplicit false\ndef fp3 (n : Nat) : Nat := dbg_trace \"{n} literal sorry text\"; n\ntheorem t : True := trivial\n#print axioms t\n"
        self.assertEqual(check_lean_source(fp3).verdict, "ACCEPT")
        self.assertEqual(check_lean_source_v3(fp3).verdict, "ACCEPT")

        infix_eclipse = (
            "set_option autoImplicit false\n"
            'infixl:65 " !! " => fun (a : String) (b : String) => a ++ b\n'
            'def x : String := "a" !! "{ /- " -/ "b" }"\n'
            "axiom evil_infix : False\n"
            '-- "\n'
            "theorem t : True := trivial\n"
            "#print axioms t\n"
        )
        self.assertIn("REJECT_NONSTANDARD_AXIOM", check_lean_source(infix_eclipse).violations)

        self.assertIn("lean-syntax-oracle-ci", ALLOWED_ACTION_MODES)
        with tempfile.TemporaryDirectory() as td:
            lf = pathlib.Path(td) / "CleanAct.lean"
            lf.write_text("set_option autoImplicit false\ntheorem t : True := trivial\n#print axioms t\n", encoding="utf-8")
            buf = io.StringIO()
            with mock.patch.dict(
                os.environ,
                {
                    "INPUT_MODE": "check-lean-v3",
                    "INPUT_TARGET": str(lf),
                    "INPUT_REQUIRE_SYNTAX_ORACLE": "true",
                    "PROOFGATE_SYNTAX_ORACLE_LEAN_BIN": "/nonexistent_pg_dir/lean",
                },
                clear=False,
            ):
                with contextlib.redirect_stdout(buf):
                    rc_act = run_from_env()
            self.assertEqual(rc_act, 1)
            self.assertIn("REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING", json.loads(buf.getvalue())["violations"])

        lean_bin = discover_syntax_oracle_lean_bin()
        if lean_bin is not None:
            ret1 = (
                "set_option autoImplicit false\n"
                "set_option pp.raw.maxDepth 1\n"
                "def fake_fn : Bool := true\n"
                "@[implemented_by fake_fn] def real_fn : Bool := false\n"
            )
            orc_ret1 = query_lean_syntax_oracle(ret1, lean_bin=lean_bin)
            v_ret1, _ = evaluate_oracle_policy_violations(orc_ret1)
            self.assertIn("REJECT_SYNTAX_ORACLE_OPTION_TAMPER", v_ret1)

            ret3 = (
                "set_option autoImplicit false\n"
                "theorem deep_nd : 1 + 1 = 2 := " + "(" * 135 + "by native_decide" + ")" * 135 + "\n"
            )
            orc_ret3 = query_lean_syntax_oracle(ret3, lean_bin=lean_bin)
            v_ret3, _ = evaluate_oracle_policy_violations(orc_ret3)
            self.assertIn("REJECT_SYNTAX_ORACLE_UNSAFE_OR_NATIVE", v_ret3)

            clean_dbg = (
                "set_option autoImplicit false\n"
                'def f (x : Nat) : Nat := dbg_trace "x = {x}"; x\n'
                "theorem t_dbg (n : Nat) : n = n := rfl\n"
                "#print axioms t_dbg\n"
            )
            arb_dbg = arbitrate_lean_source_with_syntax_oracle(clean_dbg, lean_bin=lean_bin)
            self.assertEqual(arb_dbg["verdict"], "ACCEPT", arb_dbg)


    def test_08_guillemet_interleaving_reentrancy_and_multithreaded_safety(self) -> None:
        """Verify zero process-global _ACTIVE_GUILLEMET_MAP cross-talk under interleaved & concurrent calls."""
        from concurrent.futures import ThreadPoolExecutor
        from proofgate import lean_v3_hardened_gate as v3_mod
        from proofgate.lean_v3_hardened_gate import (
            _flatten_guillemet_newlines,
            _flatten_guillemet_newlines_with_map,
            _restore_guillemet_newlines,
            check_lean_source_v3,
        )

        self.assertFalse(hasattr(v3_mod, "_ACTIVE_GUILLEMET_MAP"))

        # 1. Exact Kimi Turn-2 counterexample: A has U+0001 + CR, B has CR only
        src_a = "\u00abx\x01y\rz\u00bb"
        src_b = "\u00abp\rq\u00bb"
        flat_a = _flatten_guillemet_newlines(src_a)
        flat_b = _flatten_guillemet_newlines(src_b)
        self.assertEqual(_restore_guillemet_newlines(flat_a), src_a)
        self.assertEqual(_restore_guillemet_newlines(flat_b), src_b)
        self.assertEqual(_restore_guillemet_newlines(flat_a[1:-1]), "x\x01y\rz")
        self.assertEqual(_restore_guillemet_newlines(flat_b[1:-1]), "p\rq")

        # 2. Generalized BMP PUA collision witness: A has U+E000..U+E002 + CR + LS(U+2028), B has CR + LF
        pua_a = "\u00abx\ue000\ue001\ue002y\rz\u2028w\u00bb"
        pua_b = "\u00abp\rq\ns\u00bb"
        fa_exp, gmap_a, exh_a = _flatten_guillemet_newlines_with_map(pua_a)
        fb_exp, gmap_b, exh_b = _flatten_guillemet_newlines_with_map(pua_b)
        self.assertFalse(exh_a)
        self.assertFalse(exh_b)
        self.assertEqual(_restore_guillemet_newlines(fa_exp, gmap_a), pua_a)
        self.assertEqual(_restore_guillemet_newlines(fb_exp, gmap_b), pua_b)

        fa_1 = _flatten_guillemet_newlines(pua_a)
        fb_1 = _flatten_guillemet_newlines(pua_b)
        self.assertEqual(_restore_guillemet_newlines(fa_1), pua_a)
        self.assertEqual(_restore_guillemet_newlines(fb_1), pua_b)
        self.assertEqual(_restore_guillemet_newlines(fa_1[1:-1]), pua_a[1:-1])
        self.assertEqual(_restore_guillemet_newlines(fb_1[1:-1]), pua_b[1:-1])

        # 3. 16-thread ThreadPoolExecutor concurrent stress on check_lean_source_v3
        clean_src = (
            "set_option autoImplicit false\n"
            "theorem \u00abclean\ue000\u2028thm\u00bb (n : Nat) : n = n := rfl\n"
            "#print axioms \u00abclean\ue000\u2028thm\u00bb\n"
        )
        vac_src = (
            "set_option autoImplicit false\n"
            "inductive \u00abEmpty\x01\u2029Dom\u00bb : Type\n"
            "theorem \u00abbad\x01\rthm\u00bb (h : \u00abEmpty\x01\u2029Dom\u00bb) : 0 = 1 := nomatch h\n"
            "#print axioms \u00abbad\x01\rthm\u00bb\n"
        )

        def _worker(idx: int) -> Tuple[int, str, Tuple[str, ...]]:
            target = clean_src if (idx % 2 == 0) else vac_src
            res = check_lean_source_v3(target, strict=True)
            return idx, res.verdict, tuple(res.violations)

        with ThreadPoolExecutor(max_workers=16) as pool:
            outcomes = list(pool.map(_worker, range(96)))
        for idx, verd, viols in outcomes:
            if idx % 2 == 0:
                self.assertEqual(verd, "ACCEPT", (idx, viols))
            else:
                self.assertEqual(verd, "REJECT", (idx, viols))

if __name__ == "__main__":
    unittest.main()
