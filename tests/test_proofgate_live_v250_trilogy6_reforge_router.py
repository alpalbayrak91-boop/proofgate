#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit & ASGI 3.0 test suite for ProofGate-Live v2.5.0 Unified Router (PGLIVE-V25-D1..D6)."""
from __future__ import annotations

import asyncio
from fractions import Fraction
import itertools
import json
from pathlib import Path
import random
import unittest
from typing import Any, Dict, List

try:
    from proofgate import live_v250_trilogy6_reforge_unified_router as v250
except ImportError:
    try:
        from vitrin import proofgate_live_v250_trilogy6_reforge_unified_router as v250  # type: ignore[no-redef]
    except ImportError:
        import live_v250_trilogy6_reforge_unified_router as v250  # type: ignore[no-redef]


def _run_asgi_request(
    method: str,
    path: str,
    *,
    query_string: bytes = b"",
    headers: List[tuple[bytes, bytes]] | None = None,
    body: bytes = b"",
) -> tuple[int, Dict[str, str], bytes]:
    hdrs = headers if headers is not None else []
    scope = {
        "type": "http",
        "asgi": {"version": "3.0"},
        "http_version": "1.1",
        "method": method,
        "path": path,
        "query_string": query_string,
        "headers": hdrs,
    }
    sent_events: List[Dict[str, Any]] = []
    fed = False

    async def receive() -> Dict[str, Any]:
        nonlocal fed
        if not fed:
            fed = True
            return {"type": "http.request", "body": body, "more_body": False}
        return {"type": "http.disconnect"}

    async def send(msg: Dict[str, Any]) -> None:
        sent_events.append(msg)

    asyncio.run(v250.app(scope, receive, send))
    start_ev = next(e for e in sent_events if e["type"] == "http.response.start")
    body_ev = b"".join(e.get("body", b"") for e in sent_events if e["type"] == "http.response.body")
    out_hdrs = {k.decode("latin-1"): v.decode("latin-1") for k, v in start_ev["headers"]}
    return int(start_ev["status"]), out_hdrs, body_ev


class TestProofGateLiveV250Trilogy6ReforgeRouter(unittest.TestCase):
    def test_01_kural3_zero_chr36_in_sources(self) -> None:
        mod_bytes = Path(v250.__file__).read_bytes()
        test_bytes = Path(__file__).read_bytes()
        self.assertEqual(mod_bytes.count(36), 0)
        self.assertEqual(test_bytes.count(36), 0)

    def test_02_pure_ast_6ring_gate_co_names_empty_and_lean_parity(self) -> None:
        fn = v250.proofgate_live_v250_reforge_6ring_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        self.assertEqual(fn(True, 80, 80, 80, 80, 80), -35000)
        self.assertEqual(fn(False, 80, 80, 80, 80, 80), -35000)
        self.assertEqual(fn(80.0, 80, 80, 80, 80, 80), -31000)  # type: ignore[arg-type]
        self.assertEqual(fn(-1, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(101, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(59, 60, 60, 60, 60, 60), -28500)
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 6600)
        self.assertEqual(fn(60, 60, 60, 60, 60, 60) - fn(59, 60, 60, 60, 60, 60), 35100)
        self.assertEqual(fn(80, 80, 80, 80, 80, 80), 35400)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 75060)

        rng = random.Random(20261130)
        for _ in range(1000):
            xs = [rng.randint(60, 99) for _ in range(6)]
            hess = (
                fn(xs[0] + 1, xs[1] + 1, xs[2], xs[3], xs[4], xs[5])
                - fn(xs[0] + 1, xs[1], xs[2], xs[3], xs[4], xs[5])
                - fn(xs[0], xs[1] + 1, xs[2], xs[3], xs[4], xs[5])
                + fn(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5])
            )
            self.assertEqual(hess, 2)

    def test_03_d1_trilogy6_health_and_rules_endpoints(self) -> None:
        for ep in ("/v1/audit/trilogy6-core-v21/health", "/v2/audit/core-v21/health"):
            st, _, raw = v250.handle_unified_v250_http("GET", ep, {}, b"")
            self.assertEqual(st, 200)
            obj = json.loads(raw.decode("utf-8"))
            self.assertEqual(obj["router_version"], "2.5.0")
            self.assertTrue(obj["non_vacuous_schema_enforced"])

        st_r, _, raw_r = v250.handle_unified_v250_http("GET", "/v1/audit/trilogy6-core-v21/rules", {}, b"")
        self.assertEqual(st_r, 200)
        robj = json.loads(raw_r.decode("utf-8"))
        rule_ids = {r["id"] for r in robj["rules"]}
        self.assertIn("PG-CORE21-006", rule_ids)

    def test_04_d2_trilogy6_vacuous_empty_and_unknown_key_rejected(self) -> None:
        for ep in ("/v1/audit/trilogy6-core-v21", "/v2/audit/core-v21", "/check-core-v21"):
            st, _, raw = v250.handle_unified_v250_http(
                "POST", ep, {"Content-Type": "application/json"}, b"{}"
            )
            self.assertEqual(st, 422)
            obj = json.loads(raw.decode("utf-8"))
            self.assertEqual(obj["verdict"], "REJECT")
            self.assertEqual(obj["code"], "PG-CORE21-006")

        st_u, _, raw_u = v250.handle_unified_v250_http(
            "POST",
            "/v1/audit/trilogy6-core-v21",
            {"Content-Type": "application/json"},
            b'{"lean_src":"axiom h : False"}',
        )
        self.assertEqual(st_u, 422)
        self.assertEqual(json.loads(raw_u.decode("utf-8"))["code"], "PG-CORE21-006")

    def test_05_d1_trilogy6_clean_and_malicious_sarif_dispatch(self) -> None:
        clean_payload = json.dumps(
            {
                "lean_source": "set_option autoImplicit false\ntheorem clean_add (a : Nat) : a + 0 = a := rfl\n",
                "python_source": "def ok_fn(a, b):\n    return a + b\n",
                "jcs_document": {"\uE000": 1, "\U00010000": 2, "z": -0.0},
                "merkle_leaves_utf8": ["l0", "l1", "l2"],
            }
        ).encode("utf-8")
        st_ok, _, raw_ok = v250.handle_unified_v250_http(
            "POST", "/v1/audit/trilogy6-core-v21", {"Content-Type": "application/json"}, clean_payload
        )
        self.assertEqual(st_ok, 200)
        ok_obj = json.loads(raw_ok.decode("utf-8"))
        self.assertEqual(ok_obj["verdict"], "ACCEPT")
        self.assertEqual(ok_obj["jcs_canonical"], '{"z":0,"' + chr(0x10000) + '":2,"' + chr(0xE000) + '":1}')

        bad_payload = json.dumps(
            {
                "lean_source": "theorem cheat : True := by sorry\n",
                "python_source": "x = [0] * (1 << 25)\n",
            }
        ).encode("utf-8")
        st_bad, hdr_bad, raw_bad = v250.handle_unified_v250_http(
            "POST", "/v1/audit/trilogy6-core-v21/sarif", {"Content-Type": "application/json"}, bad_payload
        )
        self.assertEqual(st_bad, 422)
        self.assertIn("application/sarif+json", hdr_bad["Content-Type"])
        sdoc = json.loads(raw_bad.decode("utf-8"))
        self.assertEqual(sdoc["version"], "2.1.0")
        self.assertGreaterEqual(len(sdoc["runs"][0]["results"]), 1)

    def test_06_d3_strict_bool_format_and_malformed_field_422(self) -> None:
        bad_bool = b'{"lean_source":"theorem t : True := trivial","fail_on_findings":"enable"}'
        st_b, _, _ = v250.handle_unified_v250_http(
            "POST", "/v1/audit/trilogy6-core-v21", {"Content-Type": "application/json"}, bad_bool
        )
        self.assertEqual(st_b, 422)

        st_f, _, _ = v250.handle_unified_v250_http(
            "POST",
            "/v1/audit/trilogy6-core-v21?format=xml",
            {"Content-Type": "application/json"},
            b'{"lean_source":"theorem t : True := trivial"}',
        )
        self.assertEqual(st_f, 422)

        st_type, _, _ = v250.handle_unified_v250_http(
            "POST",
            "/v1/audit/trilogy6-core-v21",
            {"Content-Type": "application/json"},
            b'{"lean_source":12345}',
        )
        self.assertEqual(st_type, 422)

    def test_07_d4_d5_multipass_uri_chr36_and_briar_query_shield(self) -> None:
        for uri in (
            "/v2/audit/health?q=" + chr(36),
            "/v2/audit/health?q=%24",
            "/v2/audit/health?q=%2524",
            "/v2/audit/health?q=%252524",
            "/v2/audit/briar-rts/health?q=%24",
            "/v1/audit/trilogy6-core-v21/health?q=%2524",
        ):
            st, _, raw = v250.handle_unified_v250_http("GET", uri, {}, b"")
            self.assertEqual(st, 422, msg=f"Expected 422 for {uri}")
            self.assertEqual(json.loads(raw.decode("utf-8"))["code"], "REJECT_KURAL3_CHR36_URI")

    def test_08_d6_reforge_five_axis_catches_offtrigger_regression(self) -> None:
        payload = json.dumps(
            {
                "repair_case": {
                    "syntax_clean": True,
                    "trigger_fixed": True,
                    "off_trigger_preserved": True,
                    "security_clean": True,
                    "cost_bounded": True,
                    "reference_expr": "0 if x == 0 else x + 5",
                    "candidate_expr": "0 if x == 0 else x + 99",
                    "off_trigger_inputs": [{"x": 1}, {"x": 4}],
                }
            }
        ).encode("utf-8")
        st, _, raw = v250.handle_unified_v250_http(
            "POST", "/v2/audit/reforge-poma", {"Content-Type": "application/json"}, payload
        )
        self.assertEqual(st, 422)
        obj = json.loads(raw.decode("utf-8"))
        self.assertEqual(obj["verdict"], "REJECT")
        self.assertEqual(obj["sections"]["reforge_repair_audit"]["off_trigger_mismatches"], 2)
        self.assertTrue(obj["sections"]["reforge_repair_audit"]["testbench_overcount_gap"])

    def test_09_d6_poma_midchain_attrition_vs_final_flag_spoof(self) -> None:
        payload = json.dumps(
            {
                "poma_stages": [
                    {"stage": "parse_ast", "verified": True},
                    {"stage": "check_farkas_inv", "verified": False},
                    {"stage": "emit_final_badge", "verified": True},
                ]
            }
        ).encode("utf-8")
        st, _, raw = v250.handle_unified_v250_http(
            "POST", "/v2/audit/reforge-poma", {"Content-Type": "application/json"}, payload
        )
        self.assertEqual(st, 422)
        obj = json.loads(raw.decode("utf-8"))
        poma = obj["sections"]["poma_chain_audit"]
        self.assertTrue(poma["final_flag_only"])
        self.assertFalse(poma["poma_chain_valid"])
        self.assertTrue(poma["final_flag_spoof_detected"])
        self.assertEqual(poma["first_attrition_stage"], "check_farkas_inv")

    def test_10_d6_crosscheck_tropical_farkas_certificate(self) -> None:
        good = {
            "crosscheck_certificate": {
                "initial_potential": 20,
                "step_cost": 2,
                "cost_envelope_cap": 30,
                "tropical_branches": [4, 9, 6],
                "farkas_multipliers": [1, 3, 0],
                "transitions": [{"v_curr": 20, "v_next": 18}, {"v_curr": 18, "v_next": 15}],
            }
        }
        st_ok, _, raw_ok = v250.handle_unified_v250_http(
            "POST",
            "/v2/audit/reforge-poma",
            {"Content-Type": "application/json"},
            json.dumps(good).encode("utf-8"),
        )
        self.assertEqual(st_ok, 200)
        self.assertEqual(json.loads(raw_ok.decode("utf-8"))["sections"]["crosscheck_cost_audit"]["total_certified_cost"], 29)

        bad = {
            "crosscheck_certificate": {
                "initial_potential": 20,
                "step_cost": 2,
                "cost_envelope_cap": 30,
                "tropical_branches": [4, 9],
                "farkas_multipliers": [1],
                "transitions": [{"v_curr": 10, "v_next": 10}],
            }
        }
        st_bad, _, _ = v250.handle_unified_v250_http(
            "POST",
            "/v2/audit/reforge-poma",
            {"Content-Type": "application/json"},
            json.dumps(bad).encode("utf-8"),
        )
        self.assertEqual(st_bad, 422)

    def test_11_d6_modulo_currying_and_binder_permutation_sybil_detection(self) -> None:
        payload = {
            "theorem_signatures": [
                "theorem t1 (a : Nat) (b : Nat) : add a b = add b a",
                "theorem t2 (p : Nat \u00d7 Nat) : add p.2 p.1 = add p.1 p.2",
            ]
        }
        st, _, raw = v250.handle_unified_v250_http(
            "POST",
            "/v2/audit/reforge-poma",
            {"Content-Type": "application/json"},
            json.dumps(payload).encode("utf-8"),
        )
        self.assertEqual(st, 422)
        bh = json.loads(raw.decode("utf-8"))["sections"]["binder_hash_audit"]
        self.assertEqual(bh["sybil_collision_count"], 1)

    def test_12_ten_operator_vendi_portfolio_and_closed_ebh_lift(self) -> None:
        port = v250.evaluate_v250_ten_operator_portfolio(include_sybil_clone=False)
        self.assertEqual(port["verdict"], "ACCEPT")
        self.assertEqual(port["operator_count"], 10)
        self.assertGreaterEqual(port["vs_1"], 8.0)
        self.assertGreaterEqual(port["qvs_2"], 3.0)
        self.assertEqual(port["closed_ebh_alpha_020"]["baseline_ebh_k"], 1)
        self.assertEqual(port["closed_ebh_alpha_020"]["closed_ebh_k"], 10)

        syb = v250.evaluate_v250_ten_operator_portfolio(include_sybil_clone=True)
        self.assertEqual(syb["verdict"], "REJECT")
        self.assertLess(syb["min_vas_2"], 0.0)

    def test_13_asgi_lifespan_duplicate_header_and_body_guards(self) -> None:
        st, hdrs, raw = _run_asgi_request(
            "POST",
            "/v2/audit/reforge-poma/benchmark",
            headers=[(b"content-type", b"application/json"), (b"content-length", b"2")],
            body=b"{}",
        )
        self.assertEqual(st, 200)
        self.assertEqual(hdrs["x-content-type-options"], "nosniff")
        self.assertEqual(json.loads(raw.decode("utf-8"))["verdict"], "ACCEPT")

        st_dup, _, _ = _run_asgi_request(
            "POST",
            "/v2/audit/reforge-poma/benchmark",
            headers=[
                (b"content-type", b"application/json"),
                (b"content-length", b"2"),
                (b"content-length", b"2"),
            ],
            body=b"{}",
        )
        self.assertEqual(st_dup, 400)

    def test_14_rfc6962_merkle_inclusion_proofs_all_positions(self) -> None:
        leaves = [f"leaf_{i}".encode("utf-8") for i in range(7)]
        root = v250.rfc6962_merkle_root_hex_v250(leaves)
        for idx in range(len(leaves)):
            pr = v250.op_rfc6962_unbalanced_merkle_prover(leaves, idx)
            self.assertTrue(pr["verified"])
            self.assertEqual(pr["root_sha256"], root)

    def test_15_exhaustive_1023_subset_closed_ebh_verification(self) -> None:
        evs = [
            Fraction(52, 1),
            Fraction(17, 2),
            Fraction(15, 2),
            Fraction(13, 2),
            Fraction(11, 2),
            Fraction(9, 2),
            Fraction(7, 2),
            Fraction(5, 2),
            Fraction(3, 2),
            Fraction(1, 2),
        ]
        alpha = Fraction(1, 5)
        res = v250.op_closed_ebh_worst_null_selector(evs, alpha)
        self.assertEqual(res["baseline_ebh_k"], 1)
        self.assertEqual(res["closed_ebh_k"], 10)
        subset_count = 0
        for r in range(1, 11):
            for comb in itertools.combinations(range(10), r):
                subset_count += 1
                avg_null = sum((evs[i] for i in comb), Fraction(0, 1)) / Fraction(r, 1)
                self.assertGreaterEqual(avg_null * Fraction(10, r), Fraction(1, 1) / alpha)
        self.assertEqual(subset_count, 1023)

    def test_16_self_test_entrypoint_zero_chr36(self) -> None:
        summary = v250.run_unified_v250_self_test()
        self.assertEqual(summary["chr36"], 0)
        self.assertEqual(summary["defects_closed_verified"], ["D1", "D2", "D3", "D4", "D5", "D6"])
        self.assertGreaterEqual(summary["route_count"], 18)


if __name__ == "__main__":
    unittest.main()
