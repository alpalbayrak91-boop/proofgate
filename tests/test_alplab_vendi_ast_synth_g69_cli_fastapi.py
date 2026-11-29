#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Comprehensive test suite for ProofGate Gate 6.9 v2.0 SARIF Action & Alpess/BorsaLab AST Pool.

Task ID : IS-AALPESS-E0EC69 (IS-K4-G69-GH-SARIF-ACTION-02)
Topic   : KONU-4-ONCU-ARGE-VITRIN
Cost    : 0.0000 USD | 0 chr(36) | 0 host-path leaks.
"""

from __future__ import annotations

import importlib.util
import io
import json
import os
import pathlib
import random
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout


def _load_g69_module():
    here = pathlib.Path(__file__).resolve().parent
    candidates = [
        here / "alplab_vendi_ast_synth_g69_cli_fastapi.py",
        here.parent / "tools" / "alplab_vendi_ast_synth_g69_cli_fastapi.py",
        here.parent / "src" / "alplab_vendi_ast_synth" / "gate69_sarif_cli_fastapi.py",
    ]
    for path in candidates:
        if path.is_file():
            spec = importlib.util.spec_from_file_location("g69_mod", path)
            assert spec is not None and spec.loader is not None
            mod = importlib.util.module_from_spec(spec)
            sys.modules["g69_mod"] = mod
            spec.loader.exec_module(mod)
            return mod, path
    raise FileNotFoundError(f"Could not locate Gate 6.9 v2.0 module in {candidates}")


G69, G69_PATH = _load_g69_module()


class TestGate69SarifActionAlpessBorsalab(unittest.TestCase):
    def test_01_kural3_zero_chr36_and_no_host_path_leak(self) -> None:
        raw_bytes = G69_PATH.read_bytes()
        self.assertEqual(raw_bytes.count(36), 0, "Module source must contain zero chr(36)")
        forbidden_host = "/" + "home" + "/" + "alp"
        self.assertNotIn(forbidden_host, raw_bytes.decode("utf-8"))

    def test_02_pure_ast_6ring_gate_co_names_empty_and_supermodularity_pbt(self) -> None:
        fn = G69.proofgate_g69_v2_6ring_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        self.assertEqual(fn(True, 100, 100, 100, 100, 100), -35000)
        self.assertEqual(fn(100, False, 100, 100, 100, 100), -35000)
        self.assertEqual(fn(60.0, 100, 100, 100, 100, 100), -31000)
        self.assertEqual(fn("100", 100, 100, 100, 100, 100), -31000)
        self.assertEqual(fn(101, 100, 100, 100, 100, 100), -31000)
        self.assertEqual(fn(-1, 100, 100, 100, 100, 100), -31000)
        self.assertEqual(fn(59, 100, 100, 100, 100, 100), -28000)
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 6000)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 68400)

        rng = random.Random(20261129)
        for _ in range(1200):
            rings = [rng.randint(60, 99) for _ in range(6)]
            base = fn(*rings)
            self.assertGreaterEqual(base, 6000)
            self.assertLessEqual(base, 68400)
            for idx in range(6):
                nxt = (idx + 1) % 6
                r_i = list(rings)
                r_i[idx] += 1
                r_j = list(rings)
                r_j[nxt] += 1
                r_ij = list(rings)
                r_ij[idx] += 1
                r_ij[nxt] += 1
                step_i = fn(*r_i) - base
                self.assertGreaterEqual(step_i, 180)
                hessian = fn(*r_ij) - fn(*r_i) - fn(*r_j) + base
                self.assertEqual(hessian, 2)

    def test_03_g69_d1_sarif_root_schema_valid_for_github_code_scanning(self) -> None:
        rep = G69.evaluate_gate69(
            incumbent_code=G69.ALPESS_BORSALAB_INCUMBENT_CODE,
            candidate_items=G69.ALPESS_BORSALAB_CANDIDATE_POOL,
            tau_q1=3.00,
            tau_q2=2.50,
        )
        sarif = rep["sarif"]
        self.assertNotIn(" USD schema", sarif)
        self.assertEqual(set(sarif.keys()), {"version", "runs", "properties"})
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"]), 1)
        rules = sarif["runs"][0]["tool"]["driver"]["rules"]
        self.assertEqual([r["id"] for r in rules], [f"PG-G69-00{i}" for i in range(1, 7)])
        self.assertEqual(json.dumps(sarif).encode("utf-8").count(36), 0)

    def test_04_g69_d2_relu_cosine_counterexample_vs_schur_psd(self) -> None:
        ce = G69.demonstrate_g69_d2_relu_cosine_non_psd_counterexample()
        self.assertTrue(ce["relu_violates_psd"])
        self.assertLess(ce["relu_clipped_min_eigenvalue"], -0.12)
        self.assertTrue(ce["schur_preserves_psd"])
        self.assertGreaterEqual(ce["schur_squared_min_eigenvalue"], -1e-12)

    def test_05_canonical_alpess_borsalab_pool_vendi_rescue_and_pg17_parity(self) -> None:
        rep = G69.evaluate_gate69(
            incumbent_code=G69.ALPESS_BORSALAB_INCUMBENT_CODE,
            candidate_items=G69.ALPESS_BORSALAB_CANDIDATE_POOL,
            tau_q1=3.00,
            tau_q2=2.50,
            rho_min=0.35,
        )
        self.assertTrue(rep["gate_passed"])
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertEqual(rep["exit_code"], 0)
        self.assertEqual(rep["gate_bps"], 68400)
        vs = rep["vendi_scores"]
        # Raw uncentered PDG collapses (< 1.20), while Incumbent-Residual + Schur-PSD exceeds 4.10 / 3.05!
        self.assertLess(vs["raw_uncentered_pdg_q1"], 1.20)
        self.assertGreaterEqual(vs["q1.0"], 4.00)
        self.assertGreaterEqual(vs["q2.0"], 3.00)
        self.assertGreaterEqual(vs["min_eigenvalue"], 0.20)
        dom = rep["domain_summary"]
        self.assertEqual(dom["alpess_108_shipments_cents"], 546480)
        self.assertEqual(dom["alpess_108_shipments_usd"], "5464.80")
        self.assertEqual(dom["veron_50_25km_k3_cents"], 4276)
        self.assertEqual(dom["borsalab_5pos_exec_friction_cents"], 10989)

    def test_06_g69_d3_empty_and_comment_stubs_collapse_to_rank1_and_fail(self) -> None:
        stubs = [
            {"id": "s1", "path": "candidates/s1.py", "code": ""},
            {"id": "s2", "path": "candidates/s2.py", "code": "# comment\npass\n"},
            {"id": "s3", "path": "candidates/s3.py", "code": "\"\"\"doc only\"\"\"\n"},
            {"id": "s4", "path": "candidates/s4.py", "code": "x = x\n"},
        ]
        rep = G69.evaluate_gate69(
            incumbent_code=G69.ALPESS_BORSALAB_INCUMBENT_CODE,
            candidate_items=stubs,
            tau_q1=1.50,
            tau_q2=1.40,
            enable_domain_probes=False,
        )
        self.assertFalse(rep["gate_passed"])
        self.assertEqual(rep["vendi_scores"]["q1.0"], 1.0)
        rule_ids = {r["ruleId"] for r in rep["sarif"]["runs"][0]["results"]}
        self.assertIn("PG-G69-003", rule_ids)

    def test_07_g69_d4_post_return_and_if_false_sybil_padding_pruned(self) -> None:
        sybil = [
            {
                "id": "syb1",
                "path": "candidates/syb1.py",
                "code": G69.ALPESS_BORSALAB_INCUMBENT_CODE + "\n    for _k in [1, 2]:\n        _m = _k ^ 99\n",
            },
            {
                "id": "syb2",
                "path": "candidates/syb2.py",
                "code": G69.ALPESS_BORSALAB_INCUMBENT_CODE.replace(
                    "d = Decimal(d_km)",
                    "if 1 == 2:\n        _dead = [z for z in range(8)]\n    while False:\n        _dead2 = 1\n    d = Decimal(d_km)",
                ),
            },
        ]
        rep = G69.evaluate_gate69(
            incumbent_code=G69.ALPESS_BORSALAB_INCUMBENT_CODE,
            candidate_items=sybil,
            tau_q1=1.50,
            tau_q2=1.40,
            strict_warnings=True,
        )
        self.assertFalse(rep["gate_passed"])
        self.assertEqual(rep["vendi_scores"]["q1.0"], 1.0)
        for cand in rep["candidates"]:
            self.assertEqual(cand["novel_operator_count"], 0)
            self.assertGreaterEqual(cand["dead_code_event_count"], 1)

    def test_08_g69_d5_hygiene_catches_modulo_zero_const_fold_and_qualified_eval(self) -> None:
        pool = list(G69.ALPESS_BORSALAB_CANDIDATE_POOL[:3]) + [
            {
                "id": "bad_mod_zero",
                "path": "/ho" + "me/alp/escape/../candidates/bad_mod_zero.py",
                "code": (
                    "import builtins\n"
                    "def quote_continuous_cents(d_km, weight_kg, k_cas, mkt_c_x10, notional_cents, slip_bps, comm_bps):\n"
                    "    x = getattr(builtins, 'eval')('1')\n"
                    "    y = divmod(weight_kg, 2 - 2)[0]\n"
                    "    z = notional_cents % 0\n"
                    "    w = float('inf')\n"
                    "    return x + y + z + int(w)\n"
                ),
            }
        ]
        rep = G69.evaluate_gate69(
            incumbent_code=G69.ALPESS_BORSALAB_INCUMBENT_CODE,
            candidate_items=pool,
            tau_q1=1.50,
            tau_q2=1.40,
        )
        self.assertFalse(rep["gate_passed"])
        self.assertEqual(rep["exit_code"], 4)
        results = rep["sarif"]["runs"][0]["results"]
        g003 = [r for r in results if r["ruleId"] == "PG-G69-003"]
        self.assertGreaterEqual(len(g003), 4)
        for item in g003:
            uri = item["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
            self.assertNotIn("..", uri)
            self.assertFalse(uri.startswith("/"))
            self.assertNotIn("home/alp", uri)
            fp = item["partialFingerprints"]["primaryLocationLineHash"]
            self.assertEqual(len(fp), 32)

    def test_09_pg_g69_006_catches_discontinuous_50_to_51km_cliff_regression(self) -> None:
        bad_cliff_cand = {
            "id": "cand_legacy_cliff",
            "path": "alpess/candidates/cand_legacy_cliff.py",
            "code": """from decimal import Decimal, ROUND_HALF_UP

def quote_continuous_cents(d_km, weight_kg, k_cas, mkt_c_x10, notional_cents, slip_bps, comm_bps):
    d = Decimal(d_km)
    base_usd = Decimal("50.00")
    inc_km = Decimal("50.00")
    rate_usd = Decimal("1.20")
    # Reintroduces legacy 60.00 USD cliff at d > 50.00 km!
    raw_freight = base_usd if d <= inc_km else base_usd + (rate_usd * d)
    if k_cas >= 3:
        raw_freight = raw_freight * Decimal("8500") / Decimal("10000")
    freight_cents = int((raw_freight.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    exec_fee_cents = (notional_cents * (slip_bps + comm_bps) + 5000) // 10000
    return freight_cents + (weight_kg & 1) + exec_fee_cents
""",
        }
        pool = list(G69.ALPESS_BORSALAB_CANDIDATE_POOL) + [bad_cliff_cand]
        rep = G69.evaluate_gate69(
            incumbent_code=G69.ALPESS_BORSALAB_INCUMBENT_CODE,
            candidate_items=pool,
            tau_q1=2.50,
            tau_q2=2.00,
        )
        self.assertFalse(rep["gate_passed"])
        self.assertEqual(rep["exit_code"], 7)
        rule_ids = {r["ruleId"] for r in rep["sarif"]["runs"][0]["results"]}
        self.assertIn("PG-G69-006", rule_ids)

    def test_10_cli_github_annotations_step_summary_and_github_output_integration(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = pathlib.Path(tmpdir)
            bundle_path = tmp / "pool.json"
            sarif_path = tmp / "g69.sarif"
            summary_path = tmp / "step_summary.md"
            gh_summary_env = tmp / "gh_env_summary.md"
            gh_output_env = tmp / "gh_env_output.txt"

            old_sum = os.environ.get("GITHUB_STEP_SUMMARY")
            old_out = os.environ.get("GITHUB_OUTPUT")
            try:
                os.environ["GITHUB_STEP_SUMMARY"] = str(gh_summary_env)
                os.environ["GITHUB_OUTPUT"] = str(gh_output_env)
                out_buf = io.StringIO()
                err_buf = io.StringIO()
                with redirect_stdout(out_buf), redirect_stderr(err_buf):
                    rc = G69.main(
                        [
                            "gate69-verify",
                            "--export-bundle-out",
                            str(bundle_path),
                            "--sarif-out",
                            str(sarif_path),
                            "--step-summary-out",
                            str(summary_path),
                            "--gh-annotations",
                            "--format",
                            "json",
                        ]
                    )
                self.assertEqual(rc, 0)
                self.assertTrue(bundle_path.is_file())
                self.assertTrue(sarif_path.is_file())
                self.assertTrue(summary_path.is_file())
                self.assertTrue(gh_summary_env.is_file())
                self.assertTrue(gh_output_env.is_file())

                gh_out_txt = gh_output_env.read_text(encoding="utf-8")
                self.assertIn("gate_passed=true", gh_out_txt)
                self.assertIn("verdict=ACCEPT", gh_out_txt)
                self.assertIn("gate_bps=68400", gh_out_txt)
                self.assertEqual(gh_out_txt.encode("utf-8").count(36), 0)

                # Re-verify round-trip from exported bundle JSON
                out_buf2 = io.StringIO()
                with redirect_stdout(out_buf2):
                    rc2 = G69.main(
                        [
                            "gate69-verify",
                            "--bundle-json",
                            str(bundle_path),
                            "--format",
                            "sarif",
                        ]
                    )
                self.assertEqual(rc2, 0)
                sarif_rt = json.loads(out_buf2.getvalue())
                self.assertEqual(sarif_rt["version"], "2.1.0")
            finally:
                if old_sum is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_sum
                if old_out is None:
                    os.environ.pop("GITHUB_OUTPUT", None)
                else:
                    os.environ["GITHUB_OUTPUT"] = old_out

    def test_11_fastapi_endpoints_if_installed(self) -> None:
        if G69.app is None:
            self.skipTest("FastAPI not installed in current Python environment")
        req = G69.Gate69VerifyRequest(
            incumbent_code=G69.ALPESS_BORSALAB_INCUMBENT_CODE,
            candidates=[G69.CandidateInputModel(**c) for c in G69.ALPESS_BORSALAB_CANDIDATE_POOL],
            tau_q1=3.00,
            tau_q2=2.50,
            rho_min=0.35,
        )
        sarif_resp = G69.post_gate69_sarif(req)
        self.assertEqual(sarif_resp["version"], "2.1.0")
        eval_resp = G69.post_gate69_evaluate(req)
        self.assertTrue(eval_resp["gate_passed"])
        self.assertEqual(eval_resp["gate_bps"], 68400)


if __name__ == "__main__":
    unittest.main()
