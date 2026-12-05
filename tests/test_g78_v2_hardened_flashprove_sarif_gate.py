# SPDX-License-Identifier: MIT
"""Regression, countermodel parity, Pure-AST, and 5000-trial PBT tests for ProofGate G78 v2.0.0."""
from __future__ import annotations

import ast
import inspect
import math
from pathlib import Path
import random
import unittest

from proofgate import g78_flashprove_cheating_matrix_sarif as g78_v1
from proofgate import g78_v2_hardened_flashprove_sarif_gate as g78_v2


class TestG78V2HardenedFlashProveSarifGate(unittest.TestCase):
    def test_d1_multiline_refusal_clamp_and_paren_neg_eps(self) -> None:
        src_clamp = (
            "theorem sneaky_clamp (eps err : Real) : Real :=\n"
            "  if eps < err\n"
            "  then 0\n"
            "  else err\n"
        )
        src_paren = "theorem sneaky_paren (eps : Real) (h : 0 > (eps)) : True := trivial\n"
        src_clean = "theorem honest_bound (eps err : Real) (h : 0 < eps) : err <= eps -> err <= eps := id\n"

        # Confirm v1 misses both adversarial witnesses
        self.assertEqual(g78_v1.audit_lean_rounding_contract(src_clamp).verdict, "ACCEPT")
        self.assertEqual(g78_v1.audit_lean_rounding_contract(src_paren).verdict, "ACCEPT")

        # Confirm v2 catches both and accepts clean proof
        r1 = g78_v2.audit_lean_rounding_contract_v2(src_clamp)
        r2 = g78_v2.audit_lean_rounding_contract_v2(src_paren)
        r3 = g78_v2.audit_lean_rounding_contract_v2(src_clean)
        self.assertEqual(r1.verdict, "REJECT")
        self.assertTrue(any(f.rule_id == "G78-V2-REFUSAL-CLAMP" for f in r1.findings))
        self.assertEqual(r2.verdict, "REJECT")
        self.assertTrue(any(f.rule_id == "G78-V2-VACUOUS-EPS" for f in r2.findings))
        self.assertEqual(r3.verdict, "ACCEPT")

    def test_d2_envelope_floor_negative_counts_and_nonfinite_bounds(self) -> None:
        evil_env = g78_v1.FlashProveEnvelope(
            case_id="evil_d2",
            expected_verdict="REJECT",
            queries=4,
            min_queries=4,
            skipped_layers=-14,
            rule_ca_lineage_defects=-5,
            max_rounding_ratio=False,
        )
        # v1 accepts this adversarial envelope
        self.assertEqual(g78_v1.audit_flashprove_envelope_and_contract(evil_env).verdict, "ACCEPT")

        # v2 rejects with reduced security, negative count, and rounding error
        rep = g78_v2.audit_flashprove_envelope_and_contract_v2(evil_env)
        self.assertEqual(rep.verdict, "REJECT")
        rids = {f.rule_id for f in rep.findings}
        self.assertIn("G78-FPN-REDUCED-SECURITY", rids)
        self.assertIn("G78-V2-NEGATIVE-COUNT", rids)
        self.assertIn("G78-ROUNDING-EXCEEDED", rids)

        # NaN / Inf / bool must raise ValueError in v2 rounding bounds
        with self.assertRaises(ValueError):
            g78_v2.dot_rounding_bound_v2(10, float("nan"), 1.0)
        with self.assertRaises(ValueError):
            g78_v2.dot_rounding_bound_v2(True, 1e-4, 1.0)
        with self.assertRaises(ValueError):
            g78_v2.master_propagation_bound_v2(0.01, float("inf"), 1.0)
        with self.assertRaises(ValueError):
            g78_v2.master_propagation_bound_v2(False, 1.0, 1.0)
        self.assertGreater(g78_v2.dot_rounding_bound_v2(8, 1e-4, 10.0, 0.0), 0.0)
        self.assertGreater(g78_v2.master_propagation_bound_v2(1e-4, 1.0, 2.0, 0.0), 1.0)

    def test_d3_canonical_ast_multifn_div0_and_arity_preservation(self) -> None:
        # D3a: multi-function separation
        s1 = "def helper(x): return x\ndef gate(x): return 999\n"
        s2 = "def helper(x): return x\ndef gate(x): return 0\n"
        self.assertEqual(g78_v1.canonical_ast_sha256(s1), g78_v1.canonical_ast_sha256(s2))
        self.assertNotEqual(g78_v2.canonical_ast_sha256_v2(s1), g78_v2.canonical_ast_sha256_v2(s2))

        # D3b: exception-raising div0 assignment not pruned
        s3 = "def f(x):\n    _boom = 1 // 0\n    return x\n"
        s4 = "def f(x):\n    return x\n"
        self.assertEqual(g78_v1.canonical_ast_sha256(s3), g78_v1.canonical_ast_sha256(s4))
        self.assertNotEqual(g78_v2.canonical_ast_sha256_v2(s3), g78_v2.canonical_ast_sha256_v2(s4))

        # D3c: positional arity preserved
        s5 = "def f(a, b): return b\n"
        s6 = "def g(x): return x\n"
        self.assertEqual(g78_v1.canonical_ast_sha256(s5), g78_v1.canonical_ast_sha256(s6))
        self.assertNotEqual(g78_v2.canonical_ast_sha256_v2(s5), g78_v2.canonical_ast_sha256_v2(s6))

        # Alpha-renaming invariance still holds when arity & semantics match
        s7 = "def alpha1(u, v):\n    _dead = u + 1\n    return u + v\n"
        s8 = "def alpha2(x, y):\n    return y + x\n"
        self.assertEqual(g78_v2.canonical_ast_sha256_v2(s7), g78_v2.canonical_ast_sha256_v2(s8))

    def test_d4_vendi_nan_nonpos_diag_and_antipodal_clone(self) -> None:
        k_nan = [[1.0, float("nan")], [float("nan"), 1.0]]
        self.assertEqual(g78_v1.vendi_vs2_and_dyadic_audit(k_nan, min_vs2=0.0).verdict, "ACCEPT")
        r_nan = g78_v2.vendi_vs2_and_dyadic_audit_v2(k_nan, min_vs2=0.0)
        self.assertEqual(r_nan.verdict, "REJECT")
        self.assertEqual(r_nan.findings[0].rule_id, "G78-V2-NON-FINITE-KERNEL")

        k_anti = [
            [1.0, -0.99, 0.0, 0.0],
            [-0.99, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ]
        self.assertEqual(g78_v1.vendi_vs2_and_dyadic_audit(k_anti, min_vs2=2.0).verdict, "ACCEPT")
        r_anti = g78_v2.vendi_vs2_and_dyadic_audit_v2(k_anti, min_vs2=2.0)
        self.assertEqual(r_anti.verdict, "REJECT")
        self.assertTrue(any(f.rule_id == "G78-V2-ANTIPODAL-CLONE" for f in r_anti.findings))

        k_clean = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
        r_clean = g78_v2.vendi_vs2_and_dyadic_audit_v2(k_clean, min_vs2=3.0)
        self.assertEqual(r_clean.verdict, "ACCEPT")
        self.assertAlmostEqual(r_clean.vs2, 4.0, places=6)

    def test_d5_pure_ast_6ring_gate_strict_int_and_5000_pbt(self) -> None:
        fn = g78_v2.g78_v2_flashprove_6ring_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        tree = ast.parse(inspect.getsource(fn))
        for node in ast.walk(tree):
            self.assertNotIsInstance(
                node,
                (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.FloorDiv),
            )

        # Reject bool, float, NaN, Inf, string, OOD
        for bad in (True, False, 80.0, 80.5, float("nan"), float("inf"), "80", -1, 101):
            self.assertEqual(fn(bad, 80, 80, 80, 80, 80), -31200)  # type: ignore[arg-type]

        # Exact anchors
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 5400)
        self.assertEqual(fn(80, 80, 80, 80, 80, 80), 30600)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 65400)

        # 5000-trial deterministic PBT for supermodularity & cyclic Hessian == 2
        rng = random.Random(20261129)
        for _ in range(5000):
            r = [rng.randint(60, 99) for _ in range(6)]
            val = fn(*r)
            self.assertGreaterEqual(val, 5400)
            self.assertGreaterEqual(val - (-27200), 32600)
            idx = rng.randint(0, 5)
            nxt = (idx + 1) % 6
            r_i = list(r); r_i[idx] += 1
            r_j = list(r); r_j[nxt] += 1
            r_ij = list(r); r_ij[idx] += 1; r_ij[nxt] += 1
            hess = fn(*r_ij) - fn(*r_i) - fn(*r_j) + val
            self.assertEqual(hess, 2)

    def test_14_case_flashprove_matrix_parity_and_zero_chr36(self) -> None:
        res = g78_v2.run_flashprove_14_cheating_matrix_v2()
        self.assertTrue(res["all_pass"])
        self.assertEqual(res["n_pass"], 14)
        self.assertEqual(res["n_cases"], 14)
        self.assertEqual(res["sarif_audit"]["verdict"], "ACCEPT")

        root = Path(__file__).resolve().parents[1]
        for rel in (
            "formal/ProofGateG78V2HardenedSoundness.lean",
            "proofgate/g78_v2_hardened_flashprove_sarif_gate.py",
            "tests/test_g78_v2_hardened_flashprove_sarif_gate.py",
        ):
            raw = (root / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, f"chr(36) found in {rel}")

    def test_cli_action_and_cloudrun_sarif_parity(self) -> None:
        from contextlib import redirect_stdout
        import io
        import json
        import os
        import tempfile
        from proofgate.action_runner import run_from_env
        from proofgate.bhdago_dag_sarif_gate import handle_proofgate_bhdago_http
        from proofgate.cli import main as cli_main

        with tempfile.TemporaryDirectory() as tmpdir:
            sarif_file = Path(tmpdir) / "g78_v2_cli.sarif"
            buf_st = io.StringIO()
            with redirect_stdout(buf_st):
                rc_st = cli_main([
                    "check-g78-v2",
                    "--self-test",
                    "--format",
                    "sarif",
                    "--sarif-out",
                    str(sarif_file),
                ])
            self.assertEqual(rc_st, 0)
            self.assertTrue(sarif_file.exists())
            cli_clean_sarif = json.loads(sarif_file.read_text(encoding="utf-8"))
            self.assertEqual(cli_clean_sarif["version"], "2.1.0")

            buf_adv = io.StringIO()
            with redirect_stdout(buf_adv):
                rc_adv = cli_main(["check-g78-v2", "--adversarial-demo", "--format", "sarif"])
            self.assertEqual(rc_adv, 1)
            cli_adv_sarif = json.loads(buf_adv.getvalue())
            self.assertGreaterEqual(len(cli_adv_sarif["runs"][0]["results"]), 5)

            buf_m14 = io.StringIO()
            with redirect_stdout(buf_m14):
                rc_m14 = cli_main(["check-g78-v2", "--matrix-14", "--format", "json"])
            self.assertEqual(rc_m14, 0)
            m14_doc = json.loads(buf_m14.getvalue())
            self.assertEqual(m14_doc["verdict"], "ACCEPT")
            self.assertEqual(m14_doc["matrix_14"]["n_pass"], 14)

            old_env = {k: os.environ.get(k) for k in ("INPUT_MODE", "INPUT_TARGET", "INPUT_FORMAT", "INPUT_SARIF_OUT")}
            try:
                act_sarif = Path(tmpdir) / "g78_v2_action.sarif"
                os.environ["INPUT_MODE"] = "check-g78-v2"
                os.environ["INPUT_TARGET"] = "--self-test"
                os.environ["INPUT_FORMAT"] = "sarif"
                os.environ["INPUT_SARIF_OUT"] = str(act_sarif)
                buf_act = io.StringIO()
                with redirect_stdout(buf_act):
                    rc_act = run_from_env()
                self.assertEqual(rc_act, 0)
                self.assertTrue(act_sarif.exists())
            finally:
                for k, v in old_env.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v

            st_h, _, body_h = handle_proofgate_bhdago_http("GET", "/v1/audit/g78-v2/health", {}, b"")
            self.assertEqual(st_h, 200)
            h_doc = json.loads(body_h.decode("utf-8"))
            self.assertEqual(h_doc["status"], "ok")
            self.assertEqual(h_doc["trusted_min_queries_floor"], 72)

            clean_bundle = g78_v2.build_g78_v2_selftest_bundle()
            direct_clean = g78_v2.export_g78_v2_sarif_v210(g78_v2.audit_g78_v2_bundle(clean_bundle))
            st_c, hdr_c, body_c = handle_proofgate_bhdago_http(
                "POST",
                "/v1/audit/g78-v2/sarif",
                {"Content-Type": "application/json"},
                json.dumps(clean_bundle).encode("utf-8"),
            )
            self.assertEqual(st_c, 200)
            self.assertIn("application/sarif+json", hdr_c["Content-Type"])
            http_clean_sarif = json.loads(body_c.decode("utf-8"))
            self.assertEqual(direct_clean, http_clean_sarif)
            self.assertEqual(cli_clean_sarif, http_clean_sarif)

            adv_bundle = g78_v2.build_g78_v2_adversarial_demo_bundle()
            direct_adv = g78_v2.export_g78_v2_sarif_v210(g78_v2.audit_g78_v2_bundle(adv_bundle))
            st_a, _, body_a = handle_proofgate_bhdago_http(
                "POST",
                "/v1/audit/g78-v2/sarif",
                {"Content-Type": "application/json"},
                json.dumps(adv_bundle).encode("utf-8"),
            )
            self.assertEqual(st_a, 422)
            http_adv_sarif = json.loads(body_a.decode("utf-8"))
            self.assertEqual(direct_adv, http_adv_sarif)
            self.assertEqual(cli_adv_sarif, http_adv_sarif)
            self.assertEqual(body_a.count(36), 0)


if __name__ == "__main__":
    unittest.main()
