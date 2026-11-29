# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Zero-dependency unittest & pytest verification suite for ProofGate DecidableCliqueUnroller v2.0.0."""
from __future__ import annotations

import io
import json
import pathlib
import shutil
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout

try:
    from proofgate.decidable_clique_unroller import (
        MODULE_VERSION,
        RULE_CLASSICAL_DECREL,
        RULE_NATIVE_DECIDE_BYPASS,
        RULE_POWERSET_BOTTLENECK,
        audit_lean_clique_bottlenecks,
        benchmark_witness_family,
        build_adj_bitmasks,
        count_k_cliques_bitmask,
        export_clique_unroller_sarif_v210,
        main as cli_main,
        strip_lean4_comments_and_strings,
        synthesize_unrolled_lean4_module,
        vendi_vs2_zero_preserving,
        verify_clique_degree_bound_bitmask,
    )
except ModuleNotFoundError:
    from github.proofgate.proofgate.decidable_clique_unroller import (
        MODULE_VERSION,
        RULE_CLASSICAL_DECREL,
        RULE_NATIVE_DECIDE_BYPASS,
        RULE_POWERSET_BOTTLENECK,
        audit_lean_clique_bottlenecks,
        benchmark_witness_family,
        build_adj_bitmasks,
        count_k_cliques_bitmask,
        export_clique_unroller_sarif_v210,
        main as cli_main,
        strip_lean4_comments_and_strings,
        synthesize_unrolled_lean4_module,
        vendi_vs2_zero_preserving,
        verify_clique_degree_bound_bitmask,
    )


def _find_lean_binary() -> str | None:
    in_path = shutil.which("lean")
    if in_path:
        return in_path
    elan_lean = pathlib.Path.home() / ".elan" / "bin" / "lean"
    if elan_lean.is_file():
        return str(elan_lean)
    return None


class TestDecidableCliqueUnroller(unittest.TestCase):
    def test_module_version_v2(self) -> None:
        self.assertEqual(MODULE_VERSION, "2.0.0")

    def test_detects_classical_and_powerset_bottlenecks(self) -> None:
        bad_lean = (
            "import Mathlib.Combinatorics.SimpleGraph.Clique\n"
            "open Classical\n"
            "theorem t (G : SimpleGraph (Fin 23)) : G.cliqueFinset 3 = \u2205 := by\n"
            "  decide\n"
        )
        res = audit_lean_clique_bottlenecks(bad_lean)
        rule_ids = {f.rule_id for f in res.findings}
        self.assertEqual(res.verdict, "REWRITE_RECOMMENDED")
        self.assertEqual(res.detected_n, 23)
        self.assertEqual(res.powerset_candidates, 1 << 23)
        self.assertIn(RULE_CLASSICAL_DECREL, rule_ids)
        self.assertIn(RULE_POWERSET_BOTTLENECK, rule_ids)

    def test_detects_open_scoped_classical_multiline_fin_and_native_decide_bypass(self) -> None:
        bad_lean = (
            "open scoped Classical in\n"
            "theorem helper (H : SimpleGraph (Fin 5)) : H.CliqueFree 3 := by decide\n"
            "theorem main_thm (G : SimpleGraph\n"
            "  (Fin 23)) : SimpleGraph.CliqueFree G 4 := by native_decide\n"
        )
        res = audit_lean_clique_bottlenecks(bad_lean)
        rule_ids = {f.rule_id for f in res.findings}
        self.assertEqual(res.verdict, "REWRITE_RECOMMENDED")
        self.assertEqual(res.detected_n, 23)
        self.assertEqual(res.powerset_candidates, 1 << 23)
        self.assertIn(RULE_CLASSICAL_DECREL, rule_ids)
        self.assertIn(RULE_POWERSET_BOTTLENECK, rule_ids)
        self.assertIn(RULE_NATIVE_DECIDE_BYPASS, rule_ids)

    def test_zero_false_positive_on_comments_and_strings(self) -> None:
        commented_lean = (
            "-- open Classical\n"
            "/- nested /- Classical.decRel -/ G.cliqueFinset 3 -/\n"
            'def msg : String := "SimpleGraph.cliqueFinset Classical.propDecidable native_decide"\n'
            "def ok (x' : Nat) : Nat := x'\n"
        )
        clean = strip_lean4_comments_and_strings(commented_lean)
        self.assertNotIn("Classical", clean)
        self.assertNotIn("cliqueFinset", clean)
        res = audit_lean_clique_bottlenecks(commented_lean)
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertEqual(res.findings, [])

    def test_no_global_bleed_when_mixed_with_unrolled(self) -> None:
        mixed_lean = (
            "def ok : Bool := triangleFreeUnrolled c5Graph\n"
            "theorem bad (G : SimpleGraph (Fin 10)) : G.cliqueFinset 3 = \u2205 := by decide\n"
        )
        res = audit_lean_clique_bottlenecks(mixed_lean)
        self.assertEqual(res.verdict, "REWRITE_RECOMMENDED")
        self.assertTrue(any(f.rule_id == RULE_POWERSET_BOTTLENECK for f in res.findings))

    def test_zero_false_positive_on_synthesized_modules_k3_k4_k5(self) -> None:
        c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
        for k in (3, 4, 5):
            for standalone in (False, True):
                code = synthesize_unrolled_lean4_module(
                    f"c5K{k}", 5, k, c5_edges, standalone=standalone
                )
                self.assertNotIn(chr(36), code)
                self.assertNotIn("&&&", code)
                self.assertIn("Nat.testBit", code)
                self.assertNotIn("so" + "rry", code.lower())
                res = audit_lean_clique_bottlenecks(code)
                self.assertEqual(res.verdict, "ACCEPT")
                self.assertEqual(res.findings, [])

    def test_standalone_synthesized_k5_ramsey_witness_compiles_under_lean_trust0(self) -> None:
        lean_bin = _find_lean_binary()
        if lean_bin is None:
            return
        cayley_r53 = [
            (u, v)
            for u in range(13)
            for v in range(u + 1, 13)
            if (v - u) % 13 not in {1, 5, 8, 12}
        ]
        code = synthesize_unrolled_lean4_module(
            "cayley13Synth", 13, 5, cayley_r53, standalone=True
        )
        with tempfile.TemporaryDirectory() as tmpdir:
            lean_file = pathlib.Path(tmpdir) / "Cayley13Synth.lean"
            lean_file.write_text(code, encoding="utf-8")
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_file)],
                capture_output=True,
                text=True,
                timeout=45,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=f"Lean stderr: {proc.stderr}")
            self.assertEqual(proc.stderr.strip(), "")
            self.assertIn("'cayley13Synth_clique_free' depends on axioms: [propext]", proc.stdout)
            self.assertNotIn("Classical.choice", proc.stdout)

    def test_sarif_v210_export_and_path_traversal_guard(self) -> None:
        bad_lean = "open Classical\ntheorem t (G : SimpleGraph (Fin 8)) : G.CliqueFree 3 := by decide\n"
        res = audit_lean_clique_bottlenecks(bad_lean)
        sarif = export_clique_unroller_sarif_v210(res, artifact_uri="formal/Test.lean")
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"][0]["results"]), 2)
        self.assertEqual(len(sarif["runs"][0]["tool"]["driver"]["rules"]), 3)
        with self.assertRaises(ValueError):
            export_clique_unroller_sarif_v210(res, artifact_uri="../escape.lean")

    def test_bitmask_counter_detects_actual_cliques_k3_k4_k5(self) -> None:
        k5_edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
        masks = build_adj_bitmasks(5, k5_edges)
        c3, _ = count_k_cliques_bitmask(5, masks, 3)
        c4, _ = count_k_cliques_bitmask(5, masks, 4)
        c5, _ = count_k_cliques_bitmask(5, masks, 5)
        self.assertEqual(c3, 10)
        self.assertEqual(c4, 5)
        self.assertEqual(c5, 1)

    def test_erdos_laskar_g23_universal_degree_sum_bound(self) -> None:
        edges = [(2 * i, 2 * i + 1) for i in range(7)] + [
            (u, w) for u in range(14) for w in range(14, 23)
        ]
        self.assertEqual(len(edges), 133)
        masks = build_adj_bitmasks(23, edges)
        rep = verify_clique_degree_bound_bitmask(23, masks, 3, strict_upper_scaled_sum=69, scale=2)
        self.assertEqual(rep["cliques_checked"], 63)
        self.assertEqual(rep["max_scaled_deg_sum"], 68)
        self.assertTrue(rep["all_hold"])

        # Adding edge (14, 15) inside A creates triangles of degree sum 15 + 15 + 10 = 40 (2*40 = 80 >= 69)
        heavy_masks = build_adj_bitmasks(23, edges + [(14, 15)])
        heavy_rep = verify_clique_degree_bound_bitmask(23, heavy_masks, 3, strict_upper_scaled_sum=69, scale=2)
        self.assertFalse(heavy_rep["all_hold"])
        self.assertGreaterEqual(heavy_rep["max_scaled_deg_sum"], 80)

    def test_benchmark_witnesses_clique_free_extended_8_and_vendi(self) -> None:
        report = benchmark_witness_family()
        self.assertEqual(len(report["benchmarks"]), 6)
        self.assertEqual(len(report["extended_benchmarks"]), 8)
        for row in report["benchmarks"]:
            self.assertEqual(row["cliques_found"], 0)
            self.assertLess(row["bitmask_nodes"], row["powerset_2n"])

        ext_map = {r["graph"]: r for r in report["extended_benchmarks"]}
        self.assertEqual(ext_map["cayley_r53_n13"]["cliques_found"], 0)
        self.assertEqual(ext_map["erdos_laskar_g23"]["cliques_found"], 63)
        self.assertTrue(ext_map["erdos_laskar_g23"]["universal_deg_bound_ok"])
        self.assertEqual(ext_map["erdos_laskar_g23"]["max_two_deg_sum"], 68)

        vs6 = report["vendi_vs2_rbf"]
        self.assertLessEqual(vs6["vs2_filtered"], vs6["rank_eps"] + 1e-6)
        self.assertGreaterEqual(vs6["vs2_filtered"], 3.0)

        vs8 = report["vendi_extended_8"]
        self.assertLessEqual(vs8["vs2_filtered"], vs8["rank_eps"] + 1e-6)
        self.assertGreaterEqual(vs8["vs2_filtered"], 4.0)
        self.assertGreaterEqual(vs8["vs1_filtered"], vs8["vs2_filtered"] - 1e-6)
        self.assertEqual(len(report["receipt_sha256"]), 64)

    def test_deadend_k4_v1585_clone_invariance_secia_and_non_psd_guard(self) -> None:
        clone_gram = [[1.0] * 5 for _ in range(5)]
        res_clone = vendi_vs2_zero_preserving(clone_gram, tau=1.0, trunc_k=3)
        self.assertAlmostEqual(res_clone["vs2_raw"], 1.0, places=6)
        self.assertAlmostEqual(res_clone["vs2_filtered"], 1.0, places=6)
        self.assertAlmostEqual(res_clone["vs1_filtered"], 1.0, places=6)
        self.assertAlmostEqual(res_clone["vs2_truncated"], 1.0, places=6)

        secia = [[1.0 if i == j else 0.98 for j in range(20)] for i in range(20)]
        res_secia = vendi_vs2_zero_preserving(secia, tau=1.0)
        self.assertLess(res_secia["vs2_filtered"], 1.15)

        with self.assertRaises(ValueError):
            vendi_vs2_zero_preserving(clone_gram, tau=0.5)

        # Indefinite matrix [[1, 2], [2, 1]] has eigenvalues {3, -1} -> must fail-closed
        with self.assertRaises(ValueError):
            vendi_vs2_zero_preserving([[1.0, 2.0], [2.0, 1.0]], tau=1.0)

    def test_cli_modes_and_kural3_hygiene(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli_main(["--benchmark"])
        self.assertEqual(rc, 0)
        out_text = buf.getvalue()
        self.assertNotIn(chr(36), out_text)
        parsed = json.loads(out_text)
        self.assertEqual(parsed["cost_usd"], "0.0000 USD")

        buf2 = io.StringIO()
        with redirect_stdout(buf2):
            rc2 = cli_main(["--synthesize-demo"])
        self.assertEqual(rc2, 0)
        self.assertIn("c5Demo_clique_free", buf2.getvalue())
        self.assertNotIn(chr(36), buf2.getvalue())


if __name__ == "__main__":
    unittest.main()
