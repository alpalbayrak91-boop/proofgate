# SPDX-License-Identifier: MIT
"""Comprehensive verification suite for ProofGate G77 v2.0.0 + KONU-4 CreativeDC/IaI qVS_2 & D7a..D7c."""
from __future__ import annotations

import ast
from contextlib import redirect_stdout
import hashlib
import inspect
import io
import json
import pathlib
import re
import unittest

from proofgate.cli import main as cli_main
from proofgate.g77_semanteq_auxspec_eg_vendi_gate import (
    audit_semanteq_proof_term as legacy_v077_audit_semanteq,
    build_g77_selftest_bundle,
)
from proofgate.g77_v20_hardened_semanteq_auxspec_eg_vendi_gate import (
    FORMAL_SOUNDNESS_LEAN_V2_PATH,
    FORMAL_SOUNDNESS_LEAN_V2_SHA256,
    audit_g77_v2_bundle,
    handle_g77_v2_http,
    audit_semanteq_proof_term_v2,
    proofgate_g77_v2_hardened_gate_bps,
    run_g77_creativedc_qvs_showcase_benchmark,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestG77V20CreativeDcQvsD7Showcase(unittest.TestCase):
    def test_01_pure_ast_6ring_gate_zero_call_and_hostile_type_probes(self) -> None:
        self.assertEqual(proofgate_g77_v2_hardened_gate_bps.__code__.co_names, ())
        fn_src = inspect.getsource(proofgate_g77_v2_hardened_gate_bps)
        tree = ast.parse(fn_src)
        forbidden = (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.Try, ast.Import, ast.ImportFrom)
        for node in ast.walk(tree):
            self.assertFalse(isinstance(node, forbidden), f"Forbidden AST node in pure-AST gate: {type(node).__name__}")

        # Anchors matching Lean theorem d6_gate_min_lock80_max_anchors
        self.assertEqual(proofgate_g77_v2_hardened_gate_bps(60, 60, 60, 60, 60, 60), 5_400)
        self.assertEqual(proofgate_g77_v2_hardened_gate_bps(80, 80, 80, 80, 80, 80), 30_600)
        self.assertEqual(proofgate_g77_v2_hardened_gate_bps(100, 100, 100, 100, 100, 100), 65_400)

        # Hostile non-int probes (bool, float, NaN, Inf, str, list, tuple, None)
        for bad in (True, False, 60.0, 80.5, float("nan"), float("inf"), "80", [80], (80,), None):
            self.assertEqual(proofgate_g77_v2_hardened_gate_bps(bad, 80, 80, 80, 80, 80), -31_200)  # type: ignore[arg-type]

        self.assertEqual(proofgate_g77_v2_hardened_gate_bps(-1, 80, 80, 80, 80, 80), -29_200)
        self.assertEqual(proofgate_g77_v2_hardened_gate_bps(101, 80, 80, 80, 80, 80), -29_200)
        self.assertEqual(proofgate_g77_v2_hardened_gate_bps(59, 100, 100, 100, 100, 100), -27_200)

    def test_02_d7a_let_have_clear_shadowing_and_d7b_interpolated_hole_closed(self) -> None:
        # D7a: `let h := witnessQ; id h` bypasses naive token check in v0.77.0
        d7a_let = "theorem t : P <-> Q := \u27e8fun h => let h := thmQ; id h, fun h => let h := thmP; id h\u27e9"
        res_d7a = audit_semanteq_proof_term_v2(d7a_let)
        self.assertEqual(res_d7a.verdict, "REJECTED_TRUE_DETOUR")
        self.assertIn("PG77-SEMANTEQ-SHADOWED-LET-OR-CLEAR", res_d7a.findings)

        # D7a tactic `clear h` before `exact thmQ`
        d7a_clear = "theorem t : P <-> Q := \u27e8by intro h; clear h; exact thmQ, by intro h; clear h; exact thmP\u27e9"
        self.assertEqual(legacy_v077_audit_semanteq(d7a_clear).verdict, "ACCEPTED")
        res_clear = audit_semanteq_proof_term_v2(d7a_clear)
        self.assertEqual(res_clear.verdict, "REJECTED_TRUE_DETOUR")
        self.assertIn("PG77-SEMANTEQ-SHADOWED-LET-OR-CLEAR", res_clear.findings)

        # D7b: `s!"{by sorry}"` interpolated string hole bypasses v0.77.0 string stripper
        d7b_interp = 'def _leak := s!"{by sorry}"\ntheorem t : P <-> P := Iff.rfl'
        self.assertEqual(legacy_v077_audit_semanteq(d7b_interp).verdict, "ACCEPTED")
        res_d7b = audit_semanteq_proof_term_v2(d7b_interp)
        self.assertEqual(res_d7b.verdict, "REJECTED_UNSOUND")
        self.assertIn("PG77-UNSOUND-SORRY", res_d7b.findings)

        # Raw string r#"by sorry"# is benign text, NOT an active sorry
        raw_benign = 'def _doc := r#"example "by sorry" inside raw string"#\ntheorem t : P <-> P := Iff.rfl'
        self.assertEqual(audit_semanteq_proof_term_v2(raw_benign).verdict, "ACCEPTED")

    def test_03_d7c_creativedc_iai_8op_pure_ast_qvs2_showcase(self) -> None:
        rep = run_g77_creativedc_qvs_showcase_benchmark()
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertEqual(rep["n_operators"], 8)
        self.assertEqual(rep["grid_size"], 343)
        self.assertTrue(rep["all_exact_postconditions"])
        self.assertGreaterEqual(rep["pruned_wl_vs1"], 5.0)
        self.assertGreaterEqual(rep["pruned_wl_vs2"], 4.5)
        self.assertGreaterEqual(rep["pruned_wl_qvs2"], 4.5)
        self.assertGreater(rep["pruned_wl_vs1"], rep["raw_ast_vs1"])
        self.assertTrue(rep["mutant_rejected_by_qvs2"])
        self.assertEqual(rep["flagged_clones"], [])

        # Bundle-level D7c rejection when quality_scores expose broken mutants
        low_q_bundle = {
            "vectors": [
                [1.0, 0.0, 0.0, 0.0, 0.0],
                [0.0, 1.0, 0.0, 0.0, 0.0],
                [0.0, 0.0, 1.0, 0.0, 0.0],
                [0.0, 0.0, 0.0, 1.0, 0.0],
                [0.0, 0.0, 0.0, 0.0, 1.0],
            ],
            "quality_scores": [1.0, 0.25, 0.25, 0.25, 0.25],
        }
        res_low_q = audit_g77_v2_bundle(low_q_bundle)
        self.assertEqual(res_low_q["verdict"], "REJECT")
        self.assertIn("PG77-VENDI-QVS2-BELOW-THRESHOLD", res_low_q["violations"])
        self.assertEqual(res_low_q["gate_bps"], -27_200)

    def test_04_cli_v2_cloudrun_v2_and_formal_lean_28_theorem_parity(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli_main(["check-g77", "--creativedc-qvs-showcase", "--format", "json"])
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(buf.getvalue())["verdict"], "ACCEPT")

        st_h, _, b_h = handle_g77_v2_http("GET", "/v2/audit/g77/health", {}, b"")
        self.assertEqual(st_h, 200)
        self.assertEqual(json.loads(b_h.decode("utf-8"))["version"], "2.0.0")

        st_ok, _, b_ok = handle_g77_v2_http(
            "POST",
            "/v2/audit/g77",
            {"Content-Type": "application/json"},
            json.dumps(build_g77_selftest_bundle()).encode("utf-8"),
        )
        self.assertEqual(st_ok, 200)
        self.assertEqual(json.loads(b_ok.decode("utf-8"))["gate_bps"], 65_400)

        lean_path = REPO_ROOT / FORMAL_SOUNDNESS_LEAN_V2_PATH
        self.assertTrue(lean_path.is_file())
        raw_bytes = lean_path.read_bytes()
        self.assertEqual(hashlib.sha256(raw_bytes).hexdigest(), FORMAL_SOUNDNESS_LEAN_V2_SHA256)
        lean_txt = raw_bytes.decode("utf-8")
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_txt)
        self.assertEqual(len(theorems), 28)
        for thm in theorems:
            self.assertIn(f"#print axioms {thm}", lean_txt)


if __name__ == "__main__":
    unittest.main()
