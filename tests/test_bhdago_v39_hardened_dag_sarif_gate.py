"""Comprehensive regression & 10,000-trial PBT suite for ProofGate BHDAGO-DAG v3.9.1 (`IS-AGUGILO-410A11`)."""
from __future__ import annotations

import inspect
import json
import os
import pathlib
import random
import tempfile
import unittest
from unittest.mock import patch
import warnings

from proofgate import bhdago_dag_sarif_gate as g
from proofgate.action_runner import run_from_env
from proofgate.cli import main as cli_main
from proofgate.substance_linter import audit_lean_substance


class TestProofGateBhdagoV391Hardened(unittest.TestCase):
    def setUp(self) -> None:
        self.diverse = g.build_bhdago_v39_selftest_bundle()
        self.clones = {
            "artifact_uri": "src/bhdago_clones.py",
            "candidates": [
                {"candidate_id": "cl1", "code": "def veron_dispatch_quote(x, y):\n    return 2 * (x + y)\n"},
                {"candidate_id": "cl2", "code": "def veron_dispatch_quote(x, y):\n    return 2 * x + 2 * y\n"},
                {"candidate_id": "cl3", "code": "def veron_dispatch_quote(x, y):\n    pad = 0.1 * x + 0.2 * x - 0.3 * x\n    return 2 * x + 2 * y + pad\n"},
                {"candidate_id": "cl4", "code": "def veron_dispatch_quote(a, b):\n    s = b + a\n    return s * 2\n"},
            ],
        }

    def test_01_d1_ast_allowlist_and_diamond_blowup_closed(self) -> None:
        self.assertFalse(g.check_bhdago_ast_allowlist("def f(x):\n    return x.__class__.__mro__\n")[0])
        self.assertFalse(g.check_bhdago_ast_allowlist("def f(x):\n    return 2 ** (10 + 10000000)\n")[0])
        self.assertFalse(g.check_bhdago_ast_allowlist("def f(x):\n    return 2 ** (-99)\n")[0])
        self.assertFalse(g.check_bhdago_ast_allowlist("def f(x):\n    return 0 ** (-1)\n")[0])
        self.assertFalse(g.check_bhdago_ast_allowlist("def __init__(__x):\n    return 1\n")[0])
        self.assertFalse(g.check_bhdago_ast_allowlist("def f(x):\n    return 'str_payload'\n")[0])
        self.assertFalse(g.check_bhdago_ast_allowlist("def f(x):\n    return float()\n")[0])
        nl = chr(10)
        diamond = "def f(x):" + nl + "    a0 = x + x" + nl + nl.join(f"    a{k} = a{k-1} + a{k-1}" for k in range(1, 14)) + nl + "    return a13" + nl
        ok_dm, errs_dm = g.check_bhdago_ast_allowlist(diamond)
        self.assertFalse(ok_dm)
        self.assertIn("PG-BHDAGO-001_EXPANDED_AST_BLOWUP", errs_dm)
        self.assertTrue(g.check_bhdago_ast_allowlist("def f(x):\n    return math.tanh(x) + 2 ** 3\n")[0])

    def test_02_d2_and_d6_egraph_injectivity_and_partial_domain_safety(self) -> None:
        self.assertNotEqual(g.egraph_canonical_sexpr("def f(x):\n    return True\n"), g.egraph_canonical_sexpr("def f(x):\n    return False\n"))
        self.assertNotEqual(g.egraph_canonical_sexpr("def f(x):\n    return not (x < 0)\n"), g.egraph_canonical_sexpr("def f(x):\n    return not (x > 999)\n"))
        self.assertNotEqual(g.egraph_canonical_sexpr("def f(x):\n    return 0 < x < 10\n"), g.egraph_canonical_sexpr("def f(x):\n    return 100 < x < 200\n"))
        self.assertNotEqual(g.egraph_canonical_sexpr("def f(x):\n    return x + 1\n"), g.egraph_canonical_sexpr("def f(x, y):\n    return x + 1\n"))
        v1 = g._sexpr_vec(g.egraph_canonical_sexpr("def f(x):\n    return x + 1\n"))
        v2 = g._sexpr_vec(g.egraph_canonical_sexpr("def f(x):\n    return x + 999\n"))
        self.assertNotEqual(v1, v2)
        s_zero = g.egraph_canonical_sexpr("def f(x):\n    return 0\n")
        s_mul_div = g.egraph_canonical_sexpr("def f(x):\n    return 0 * (1 / x)\n")
        s_sub_div = g.egraph_canonical_sexpr("def f(x):\n    return (1 / x) - (1 / x)\n")
        s_mul_log = g.egraph_canonical_sexpr("def f(x):\n    return 0 * math.log(x)\n")
        self.assertNotEqual(s_mul_div, s_zero)
        self.assertNotEqual(s_sub_div, s_zero)
        self.assertNotEqual(s_mul_log, s_zero)
        self.assertEqual(g.egraph_canonical_sexpr("def f(x):\n    return 0 * (x + 5)\n"), s_zero)
        self.assertEqual(g.egraph_canonical_sexpr("def f(x):\n    return (x + 5) - (x + 5)\n"), s_zero)

    def test_03_d3_strict_json_and_policy_floor(self) -> None:
        hdrs = {"Content-Type": "application/json"}
        st_nan, _, _ = g.handle_proofgate_bhdago_http("POST", "/v1/synth/bhdago-dag", hdrs, b'{"candidates": [], "min_dual_vendi": NaN}')
        self.assertEqual(st_nan, 400)
        st_dup, _, _ = g.handle_proofgate_bhdago_http("POST", "/v1/synth/bhdago-dag", hdrs, b'{"candidates": [], "candidates": []}')
        self.assertEqual(st_dup, 400)
        res_low = g.audit_bhdago_dag_bundle({**self.diverse, "min_dual_vendi": 1.0})
        self.assertEqual(res_low["verdict"], "REJECT")
        self.assertIn("PG-BHDAGO-003_FLOOR_BELOW_POLICY", res_low["violations"])
        res_bool = g.audit_bhdago_dag_bundle({**self.diverse, "min_dual_vendi": True})
        self.assertEqual(res_bool["verdict"], "REJECT")
        res_str_cands = g.audit_bhdago_dag_bundle({"candidates": "abcd"})
        self.assertEqual(res_str_cands["verdict"], "REJECT")

    def test_04_d4_sarif_uri_and_len_prefixed_fingerprint(self) -> None:
        for bad_uri in [
            "%252e%252e/etc/passwd",
            "%25252e%25252e/etc/passwd",
            "javascript:alert(1)",
            "data:text/html,hi",
            "https://evil.example/a.py",
            "foo" + chr(10) + "bar.py",
            "a%00b.py",
            "price_" + chr(36) + "5.py",
            "/etc/passwd",
        ]:
            self.assertIsNone(g.normalize_sarif_uri(bad_uri)[0], msg=bad_uri)
        self.assertEqual(g.normalize_sarif_uri("./formal/bhdago.lean"), ("formal/bhdago.lean", None))
        sarif = g.export_bhdago_dag_sarif_v210({"findings": [{"rule_id": "PG-1", "line": 2, "level": "error", "message": "cost " + chr(36) + "9"}]})
        raw_sarif = json.dumps(sarif, ensure_ascii=False)
        self.assertNotIn(chr(36), raw_sarif)
        self.assertIn("[ASCII36_REDACTED]", raw_sarif)

    def test_05_d5_jacobi_rejects_indefinite_kernel(self) -> None:
        non_psd = [[1.0, 0.9, 0.9], [0.9, 1.0, -0.9], [0.9, -0.9, 1.0]]
        ok, rsn, _, min_e = g.jacobi_symmetric_eigenvalues_v39(non_psd)
        self.assertFalse(ok)
        self.assertIn("non_psd", rsn)
        self.assertAlmostEqual(min_e, -0.8, places=6)

    def test_06_zero_dunder_6ring_and_5slot_gates_and_10k_pbt(self) -> None:
        for fn in (g.proofgate_bhdago_v391_6ring_gate_bps, g.proofgate_bhdago_v39_hardened_gate_bps):
            self.assertEqual(fn.__code__.co_names, ())
            src = inspect.getsource(fn)
            self.assertNotIn(chr(36), src)
            with warnings.catch_warnings(record=True) as w:
                warnings.simplefilter("always")
                compile(src, "<gate>", "exec")
            self.assertEqual(len(w), 0)

        hits: list[str] = []
        class HostileInt(int):
            def __eq__(self, o): hits.append("eq"); return super().__eq__(o)
            def __le__(self, o): hits.append("le"); return super().__le__(o)
            def __lt__(self, o): hits.append("lt"); return super().__lt__(o)
            def __hash__(self): hits.append("hash"); return super().__hash__()
            def __bool__(self): hits.append("bool"); return super().__bool__()
            def __int__(self): hits.append("int"); return super().__int__()

        fn6 = g.proofgate_bhdago_v391_6ring_gate_bps
        for pos in range(6):
            for hv in [True, False, None, 1.0, float("nan"), "95", HostileInt(95), 999, -5]:
                args = [95, 95, 95, 95, 95, 95]
                args[pos] = hv  # type: ignore[assignment]
                expected = -35000 if isinstance(hv, bool) else -30000
                self.assertEqual(fn6(*args), expected)
        self.assertEqual(hits, [])
        self.assertEqual(fn6(80, 80, 80, 80, 80, 80), 13200)
        self.assertEqual(fn6(100, 100, 100, 100, 100, 100), 66000)
        self.assertEqual(fn6(79, 100, 100, 100, 100, 100), -26000)

        fn5 = g.proofgate_bhdago_v39_hardened_gate_bps
        self.assertEqual(fn5(1, 1, 60, 60, 60), 4200)
        self.assertEqual(fn5(1, 1, 100, 100, 100), 30600)
        self.assertEqual(fn5(1, 1, 96, 95, 97), 27094)

        rng = random.Random(20261129)
        for _ in range(10000):
            r = [rng.randint(80, 99) for _ in range(6)]
            v00 = fn6(*r)
            r1p = list(r); r1p[0] += 1
            r2p = list(r); r2p[1] += 1
            r12p = list(r); r12p[0] += 1; r12p[1] += 1
            self.assertGreaterEqual(fn6(*r1p) - v00, 400)
            self.assertEqual(fn6(*r12p) - fn6(*r1p) - fn6(*r2p) + v00, 2)

    def test_07_bundle_http_cli_action_and_lean_substance_10000bps(self) -> None:
        res_ok = g.audit_bhdago_dag_bundle(self.diverse)
        self.assertEqual(res_ok["verdict"], "ACCEPT")
        self.assertGreaterEqual(res_ok["dual_vendi_min"], 3.0)
        self.assertEqual(res_ok["gate_6ring_bps"], 66000)
        res_cl = g.audit_bhdago_dag_bundle(self.clones)
        self.assertEqual(res_cl["verdict"], "REJECT")
        self.assertEqual(res_cl["unique_eclasses"], 1)

        st_h, _, b_h = g.handle_proofgate_bhdago_http("GET", "/healthz", {}, b"")
        self.assertEqual(st_h, 200)
        self.assertEqual(json.loads(b_h.decode("utf-8"))["aws_lock80_cap_usd"], "800.00 USD")
        st_ok, _, _ = g.handle_proofgate_bhdago_http(
            "POST", "/v1/synth/bhdago-dag", {"Content-Type": "application/json"}, json.dumps(self.diverse).encode("utf-8")
        )
        self.assertEqual(st_ok, 200)
        st_v39, _, _ = g.handle_proofgate_bhdago_http(
            "POST", "/v1/synth/bhdago-dag-v39?format=sarif", {"Content-Type": "application/json"}, json.dumps(self.clones).encode("utf-8")
        )
        self.assertEqual(st_v39, 422)

        with tempfile.TemporaryDirectory() as td:
            p_ok = pathlib.Path(td) / "ok.json"
            p_ok.write_text(json.dumps(self.diverse), encoding="utf-8")
            self.assertEqual(cli_main(["synth-bhdago-dag", str(p_ok), "--format", "sarif"]), 0)
            self.assertEqual(cli_main(["check-bhdago-v39", "--self-test"]), 0)
            self.assertEqual(cli_main(["check-bhdago-v39", "--adversarial-demo"]), 1)
            with patch.dict(os.environ, {"INPUT_MODE": "synth-bhdago-dag", "INPUT_TARGET": str(p_ok), "INPUT_FORMAT": "json"}, clear=False):
                self.assertEqual(run_from_env(), 0)

        lean_path = pathlib.Path(__file__).resolve().parents[1] / "formal" / "ProofGateBhdagoV39HardenedSoundness.lean"
        sub_rep = audit_lean_substance(lean_path.read_text(encoding="utf-8"))
        self.assertEqual(sub_rep["verdict"], "ACCEPT")
        self.assertEqual(sub_rep["total_theorems"], 24)
        self.assertEqual(sub_rep["trivial_count"], 0)
        self.assertEqual(sub_rep["substance_bps"], 10000)


if __name__ == "__main__":
    unittest.main()
