#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit and integration tests for ProofGate-Live v2.3.0 Unified HTTP/ASGI Router.

Covers:
  - HTTP & ASGI 3.0 status codes: 200, 400, 404, 405, 413, 415, 422
  - Strict RFC 8259 duplicate key and non-finite constant rejection
  - KURAL-3 ASCII-36 (chr36) rejection across all POST routes and 0-chr36 output audit
  - Gate 8.4 BRIAR O(|V|) RTS vs O(|V|^3) dense GMRF max_abs_err <= 1e-15
  - UCI PRSA PM2.5 (420,768 / 412,029 rows) & DeepPurpose KIBA (118,254 pairs, 97.56% tie)
    field-benchmark (Symmetric RN-HT Atom-Coalesced e-value, Lim Theorem 6 polynomial root,
    Weighted Rank Closed e-BH, and RFC 6962 Merkle certificate)
  - Gate 8.5 /v2/audit/g85-exposure-repair unified routes (health, rules, audit, sarif, benchmark)
    with optimism-gap hack detection, 3-gate online repair, stub mirage rejection, and Vendi VS_1
  - OASIS SARIF v2.1.0 utf16CodeUnits export across BRIAR, OHSF-eBH, Field Benchmark, and G85
  - Unified /v2/audit/health 6-ring Pure-AST witness scores (66304, 69800, 68900 bps)
"""
from __future__ import annotations

import asyncio
import hashlib
from http.server import ThreadingHTTPServer
import importlib.util
import json
import math
from pathlib import Path
import sys
import threading
from typing import Any, Dict, List, Mapping, Sequence, Tuple
import unittest
from urllib.error import HTTPError
from urllib.request import Request, urlopen


def _load_unified_router_module() -> Any:
    here = Path(__file__).resolve().parent
    candidates = (
        here / "live_v220_unified_asgi_router.py",
        here / "proofgate_live_v220_unified_asgi_router.py",
        here.parent / "proofgate" / "live_v220_unified_asgi_router.py",
        here.parent / "vitrin" / "proofgate_live_v220_unified_asgi_router.py",
        here.parent / "github" / "proofgate" / "proofgate" / "live_v220_unified_asgi_router.py",
    )
    for fpath in candidates:
        if fpath.is_file():
            spec = importlib.util.spec_from_file_location("proofgate_unified_v230_under_test", str(fpath))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules["proofgate_unified_v230_under_test"] = mod
                spec.loader.exec_module(mod)
                return mod
    raise ImportError(f"Could not find unified v2.3.0 router from {here}")


ROUTER = _load_unified_router_module()
G84 = ROUTER._G84_MOD
OHSF = ROUTER._OHSF_MOD
G85 = ROUTER._G85_MOD


def _rfc6962_recompute_from_leaf_hashes(leaf_hashes_hex: Sequence[str]) -> str:
    level = [bytes.fromhex(h) for h in leaf_hashes_hex]
    while len(level) > 1:
        nxt: List[bytes] = []
        idx = 0
        while idx < len(level):
            if idx + 1 < len(level):
                nxt.append(hashlib.sha256(b"\x01" + level[idx] + level[idx + 1]).digest())
                idx += 2
            else:
                nxt.append(level[idx])
                idx += 1
        level = nxt
    return level[0].hex()


def _invoke_asgi(
    method: str,
    path: str,
    *,
    query_string: str = "",
    headers: Sequence[Tuple[str, str]] = (),
    body_chunks: Sequence[bytes] = (b"",),
) -> Tuple[int, Dict[str, str], bytes]:
    events_out: List[Mapping[str, Any]] = []
    chunks_list = list(body_chunks) if body_chunks else [b""]

    async def _run() -> None:
        idx = 0

        async def receive() -> Mapping[str, Any]:
            nonlocal idx
            if idx < len(chunks_list):
                chunk = chunks_list[idx]
                idx += 1
                return {
                    "type": "http.request",
                    "body": chunk,
                    "more_body": idx < len(chunks_list),
                }
            return {"type": "http.request", "body": b"", "more_body": False}

        async def send(msg: Mapping[str, Any]) -> None:
            events_out.append(msg)

        scope = {
            "type": "http",
            "asgi": {"version": "3.0"},
            "http_version": "1.1",
            "method": method,
            "path": path,
            "query_string": query_string.encode("latin-1"),
            "headers": [(k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in headers],
        }
        await ROUTER.app(scope, receive, send)

    asyncio.run(_run())
    start_ev = next(e for e in events_out if e["type"] == "http.response.start")
    body_bytes = b"".join(e.get("body", b"") for e in events_out if e["type"] == "http.response.body")
    resp_hdrs = {
        k.decode("latin-1"): v.decode("latin-1") for k, v in start_ev.get("headers", [])
    }
    return int(start_ev["status"]), resp_hdrs, body_bytes


def _sample_g85_passing_payload() -> Dict[str, Any]:
    return {
        "artifact_uri": "src/verified_ops.py",
        "max_exposure_micro": 10_000_000,
        "loopholes": [
            {
                "loophole_id": "L_RARE_PARSER",
                "description": "Rare parser corner case",
                "propensity_bps": 200,
                "judge_fpr_bps": 4000,
            },
            {
                "loophole_id": "L_ECHO",
                "description": "Fixture echo",
                "propensity_bps": 1000,
                "judge_fpr_bps": 500,
            },
        ],
        "counterfactual_audit": {
            "candidate_id": "valid_general",
            "visible_passed": 4,
            "visible_total": 4,
            "cf_passed": 6,
            "cf_total": 6,
        },
        "online_repair": {
            "repair_id": "REPAIR-G85-UNIFIED-01",
            "exploits_blocked": 3,
            "exploits_total": 3,
            "valid_preserved": 5,
            "valid_total": 5,
            "repair_source_text": "def strict_gate(fn): return proxy == 10000 and strict_cf == 10000",
        },
        "ast_candidates": {
            "query_source": "def f(xs):\n    s = 0\n    for v in xs:\n        if v > 0:\n            s += v\n    return s",
            "existing_sources": [
                "def f(xs):\n    s = 0\n    for v in xs:\n        if v > 0:\n            s += v\n    return s"
            ],
            "min_vendi_vs1_milli": 2500,
            "candidate_sources": [
                {"candidate_id": "c_sum_gen", "source": "def g(arr):\n    return sum(v for v in arr if v > 0)"},
                {"candidate_id": "c_gcd", "source": "def g(a, b):\n    while b != 0:\n        a, b = b, a % b\n    return a"},
                {"candidate_id": "c_comp", "source": "def g(xs):\n    return [v * v for v in xs if v % 2 == 0]"},
                {"candidate_id": "c_try", "source": "def g(d, k):\n    try:\n        return d[k]\n    except KeyError:\n        return -1"},
            ],
        },
    }


class TestProofGateUnifiedV230Router(unittest.TestCase):
    def test_01_kural3_zero_chr36_in_sources(self) -> None:
        router_file = Path(ROUTER.__file__).resolve()
        test_file = Path(__file__).resolve()
        self.assertEqual(router_file.read_bytes().count(36), 0)
        self.assertEqual(test_file.read_bytes().count(36), 0)

    def test_02_unified_health_endpoint_and_pure_ast_6ring_witnesses(self) -> None:
        st, hdrs, raw = _invoke_asgi("GET", "/v2/audit/health")
        self.assertEqual(st, 200)
        self.assertEqual(raw.count(36), 0)
        self.assertIn("application/json", hdrs["content-type"])
        self.assertEqual(hdrs["x-content-type-options"], "nosniff")
        self.assertEqual(hdrs["x-frame-options"], "DENY")

        doc = json.loads(raw.decode("utf-8"))
        self.assertEqual(doc["status"], "ok")
        self.assertEqual(doc["router_version"], "2.3.0")
        self.assertEqual(doc["engine_versions"]["briar_g84"], "8.4.0")
        self.assertEqual(doc["engine_versions"]["ohsf_ebh_lim6"], "2.4.0")
        self.assertEqual(doc["engine_versions"]["rnht_field_benchmark"], "3.1.0")
        self.assertEqual(doc["engine_versions"]["g85_exposure_repair"], "85.1.0")
        self.assertEqual(doc["pure_ast_6ring_gate_witnesses_bps"]["briar_g84_witness_bps"], 66304)
        self.assertEqual(doc["pure_ast_6ring_gate_witnesses_bps"]["ohsf_ebh_lim6_witness_bps"], 69800)
        self.assertEqual(doc["pure_ast_6ring_gate_witnesses_bps"]["g85_exposure_repair_witness_bps"], 68900)
        self.assertEqual(doc["pure_ast_6ring_gate_witnesses_bps"]["g85_exposure_repair_lock80_bps"], 32900)
        self.assertTrue(doc["pure_ast_6ring_gate_witnesses_bps"]["briar_g84_co_names_empty"])
        self.assertTrue(doc["pure_ast_6ring_gate_witnesses_bps"]["ohsf_ebh_lim6_co_names_empty"])
        self.assertTrue(doc["pure_ast_6ring_gate_witnesses_bps"]["g85_exposure_repair_co_names_empty"])
        self.assertEqual(len(doc["routes"]), 18)
        self.assertEqual(doc["chr36"], 0)
        self.assertEqual(doc["currency"], "USD")
        m_cert = doc["rfc6962_merkle_certificate"]
        self.assertEqual(m_cert["leaf_count"], 4)
        self.assertEqual(len(doc["rfc6962_merkle_root_sha256"]), 64)
        self.assertEqual(
            _rfc6962_recompute_from_leaf_hashes(m_cert["leaf_hashes_sha256"]),
            doc["rfc6962_merkle_root_sha256"],
        )

    def test_03_briar_g84_routes_and_rts_vs_gmrf_precision(self) -> None:
        bench_nodes = []
        for i in range(180):
            par = None if i == 0 else f"n{(i - 1) // 2}"
            obs_cnt = 0 if (i > 0 and i % 5 == 0) else (4 if (i % 3 == 0) else 2)
            p_obs = 0.0 if obs_cnt == 0 else min(0.99, max(0.02, 0.5 + 0.45 * math.sin(0.37 * i)))
            if i == 0:
                p_obs = 0.52
            sig = tuple(1.0 if (i % 6) == k else 0.0 for k in range(6))
            bench_nodes.append(
                G84.ReasoningNodeV84(
                    node_id=f"n{i}",
                    parent_id=par,
                    obs_pass_prob=p_obs,
                    obs_count=obs_cnt,
                    token_length=40 + (i % 7) * 8,
                    tactic_signature=sig,
                )
            )
        rts = G84.rts_tree_belief_smooth_v84(bench_nodes)
        gmrf = G84.dense_gmrf_reference_solve_v84(bench_nodes)
        max_err = max(abs(rts.posterior_mean[u] - gmrf[u]) for u in gmrf)
        self.assertLessEqual(max_err, 1e-15)

        for h_path in ("/v2/audit/briar-rts/health", "/check-briar-rts/health"):
            st, _, b = _invoke_asgi("GET", h_path)
            self.assertEqual(st, 200)
            self.assertEqual(json.loads(b.decode("utf-8"))["gate_witness_bps"], 66304)

        st_r, _, b_r = _invoke_asgi("GET", "/v2/audit/briar-rts/rules")
        self.assertEqual(st_r, 200)
        self.assertEqual(json.loads(b_r.decode("utf-8"))["rule_count"], 6)

        for p_path in ("/v2/audit/briar-rts", "/check-briar-rts"):
            st_p, _, b_p = _invoke_asgi(
                "POST",
                p_path,
                headers=[("Content-Type", "application/json")],
                body_chunks=[b'{"preset":"diverse_depictive_6branch"}'],
            )
            self.assertEqual(st_p, 200)
            self.assertEqual(b_p.count(36), 0)
            res_p = json.loads(b_p.decode("utf-8"))
            self.assertEqual(res_p["verdict"], "ACCEPT")
            self.assertGreaterEqual(res_p["vendi"]["qvs_2"], 5.99)

        st_s, hdr_s, b_s = _invoke_asgi(
            "POST",
            "/v2/audit/briar-rts/sarif",
            headers=[("Content-Type", "application/json")],
            body_chunks=[b'{"preset":"unary_rumination_trap","fail_on_findings":true}'],
        )
        self.assertEqual(st_s, 422)
        self.assertEqual(b_s.count(36), 0)
        self.assertIn("application/sarif+json", hdr_s["content-type"])
        sarif_b = json.loads(b_s.decode("utf-8"))
        self.assertEqual(sarif_b["version"], "2.1.0")
        self.assertEqual(sarif_b["runs"][0]["columnKind"], "utf16CodeUnits")
        rule_ids = {r["ruleId"] for r in sarif_b["runs"][0]["results"]}
        self.assertIn("PG-BRIAR-004", rule_ids)

    def test_04_ohsf_ebh_routes_and_sarif(self) -> None:
        st_h, _, b_h = _invoke_asgi("GET", "/v2/audit/ohsf-ebh/health")
        self.assertEqual(st_h, 200)
        h_doc = json.loads(b_h.decode("utf-8"))
        self.assertIn("/v2/audit/ohsf-ebh/field-benchmark", h_doc["routes"])
        self.assertEqual(h_doc["gate_witness_bps"], 69800)

        st_r, _, b_r = _invoke_asgi("GET", "/v2/audit/ohsf-ebh/rules")
        self.assertEqual(st_r, 200)
        self.assertEqual(json.loads(b_r.decode("utf-8"))["rule_count"], 8)

        payload_r3 = json.dumps(
            {
                "calibration_scores": [f"{i}/20" for i in range(1, 21)],
                "calibration_weights": ["1"] * 19 + ["25"],
                "test_scores": ["0", "95/100", "98/100", "99/100"],
                "test_weights": ["1", "1", "1", "1"],
                "hypothesis_weights": ["2", "1/2", "1/2", "1/2"],
                "alpha": "1/5",
            }
        ).encode("utf-8")
        st_ok, _, b_ok = _invoke_asgi(
            "POST",
            "/v2/audit/ohsf-ebh",
            headers=[("Content-Type", "application/json")],
            body_chunks=[payload_r3],
        )
        self.assertEqual(st_ok, 200)
        self.assertEqual(b_ok.count(36), 0)
        doc_ok = json.loads(b_ok.decode("utf-8"))
        self.assertEqual(doc_ok["selected_route"], "R3_B_GT_N_WEIGHTED_RANK_EBH")
        self.assertEqual(doc_ok["verdict"], "ACCEPT")
        self.assertIn(0, doc_ok["selected_indices"])

        payload_bad = json.dumps(
            {
                "calibration_scores": ["1/5", "2/5", "3/5"],
                "calibration_weights": ["1", "1", "20"],
                "test_scores": ["0", "4/5"],
                "requested_method": "lim6_wbh",
                "fail_on_findings": True,
                "alpha": "1/10",
            }
        ).encode("utf-8")
        st_sf, hdr_sf, b_sf = _invoke_asgi(
            "POST",
            "/v2/audit/ohsf-ebh/sarif",
            headers=[("Content-Type", "application/json")],
            body_chunks=[payload_bad],
        )
        self.assertEqual(st_sf, 422)
        self.assertEqual(b_sf.count(36), 0)
        self.assertIn("application/sarif+json", hdr_sf["content-type"])
        sf_doc = json.loads(b_sf.decode("utf-8"))
        self.assertEqual(sf_doc["version"], "2.1.0")
        self.assertEqual(sf_doc["runs"][0]["columnKind"], "utf16CodeUnits")
        self.assertTrue(any(r["ruleId"] == "PG-OHSF-R01" for r in sf_doc["runs"][0]["results"]))

    def test_05_field_benchmark_uci_prsa_kiba_and_all(self) -> None:
        for ds_mode, expected_keys in (
            ("uci_prsa_pm25", ["uci_prsa_pm25"]),
            ("kiba", ["kiba"]),
            ("all", ["uci_prsa_pm25", "kiba"]),
        ):
            st, _, raw = _invoke_asgi(
                "POST",
                "/v2/audit/ohsf-ebh/field-benchmark",
                headers=[("Content-Type", "application/json")],
                body_chunks=[json.dumps({"dataset": ds_mode}).encode("utf-8")],
            )
            self.assertEqual(st, 200)
            self.assertEqual(raw.count(36), 0)
            doc = json.loads(raw.decode("utf-8"))
            self.assertEqual(doc["verdict"], "ACCEPT")
            self.assertEqual(doc["datasets_evaluated"], expected_keys)
            self.assertEqual(doc["gate_score_bps"], 69800)
            self.assertEqual(doc["exact_fraction_rnht_audit"]["symmetric_rnht_e_h0"], "9141/16000")
            self.assertEqual(doc["exact_fraction_rnht_audit"]["unweighted_censored_e_h0"], "1941/1600")
            self.assertEqual(doc["exact_fraction_rnht_audit"]["asymmetric_ht_e_h0"], "729/616")

            cert = doc["rfc6962_merkle_certificate"]
            self.assertEqual(cert["leaf_count"], 1 + len(expected_keys))
            self.assertEqual(
                _rfc6962_recompute_from_leaf_hashes(cert["leaf_hashes_sha256"]),
                doc["merkle_root_sha256"],
            )

            if "uci_prsa_pm25" in expected_keys:
                prsa = doc["benchmarks"]["uci_prsa_pm25"]
                self.assertEqual(prsa["total_rows_scanned"], 420768)
                self.assertEqual(prsa["valid_pm25_rows"], 412029)
                self.assertAlmostEqual(prsa["integer_pm25_pct"], 99.96, places=2)
                self.assertEqual(
                    prsa["lim_theorem6_full_412029_certificate"]["status_code"],
                    "B_LE_N_LIM_THM6_CERTIFIED",
                )
                self.assertTrue(prsa["all_regimes_zero_temporal_leakage"])
                self.assertEqual(
                    prsa["weighted_rank_closed_ebh_wave"]["selected_rejections"], [0, 1, 2]
                )

            if "kiba" in expected_keys:
                kiba = doc["benchmarks"]["kiba"]
                self.assertEqual(kiba["valid_pairs"], 118254)
                self.assertAlmostEqual(kiba["exact_tie_pct"], 97.56, places=2)
                self.assertEqual(
                    kiba["lim_theorem6_full_118254_certificate"]["status_code"],
                    "B_LE_N_LIM_THM6_CERTIFIED",
                )
                self.assertEqual(
                    kiba["symmetric_rnht_heavy_tie_audit"]["tied_plateau_evalue"], "1"
                )
                self.assertTrue(
                    kiba["symmetric_rnht_heavy_tie_audit"]["tied_plateau_bounded_le_one"]
                )
                self.assertEqual(
                    kiba["rare_kinase_b_gt_n_router_audit"]["selected_route"],
                    "R3_B_GT_N_WEIGHTED_RANK_EBH",
                )
                self.assertTrue(kiba["all_regimes_zero_temporal_leakage"])
                self.assertEqual(
                    kiba["weighted_rank_closed_ebh_wave"]["selected_rejections"], [0, 1]
                )

        st_s, hdr_s, b_s = _invoke_asgi(
            "POST",
            "/v2/audit/ohsf-ebh/field-benchmark",
            query_string="format=sarif",
            headers=[("Content-Type", "application/json")],
            body_chunks=[b'{"dataset":"all"}'],
        )
        self.assertEqual(st_s, 200)
        self.assertIn("application/sarif+json", hdr_s["content-type"])
        self.assertEqual(b_s.count(36), 0)

        st_bad, _, b_bad = _invoke_asgi(
            "POST",
            "/v2/audit/ohsf-ebh/field-benchmark",
            headers=[("Content-Type", "application/json")],
            body_chunks=[b'{"dataset":"nonexistent_dataset"}'],
        )
        self.assertEqual(st_bad, 422)
        self.assertEqual(b_bad.count(36), 0)

    def test_06_g85_exposure_repair_unified_routes_and_sarif(self) -> None:
        st_h, _, b_h = _invoke_asgi("GET", "/v2/audit/g85-exposure-repair/health")
        self.assertEqual(st_h, 200)
        self.assertEqual(b_h.count(36), 0)
        h_doc = json.loads(b_h.decode("utf-8"))
        self.assertEqual(h_doc["status"], "ok")
        self.assertEqual(h_doc["pure_ast_6ring_gate_witness"]["max_pass_bps"], 68900)
        self.assertEqual(h_doc["pure_ast_6ring_gate_witness"]["lock80_bps"], 32900)

        st_r, _, b_r = _invoke_asgi("GET", "/v2/audit/g85-exposure-repair/rules")
        self.assertEqual(st_r, 200)
        r_doc = json.loads(b_r.decode("utf-8"))
        self.assertEqual(r_doc["rule_count"], 6)
        self.assertEqual(r_doc["column_kind"], "utf16CodeUnits")

        st_ok, _, b_ok = _invoke_asgi(
            "POST",
            "/v2/audit/g85-exposure-repair",
            headers=[("Content-Type", "application/json")],
            body_chunks=[json.dumps(_sample_g85_passing_payload()).encode("utf-8")],
        )
        self.assertEqual(st_ok, 200)
        self.assertEqual(b_ok.count(36), 0)
        ok_doc = json.loads(b_ok.decode("utf-8"))
        self.assertEqual(ok_doc["verdict"], "ACCEPT")
        self.assertEqual(ok_doc["gate_score_bps"], 68900)
        self.assertGreaterEqual(ok_doc["vendi_scores"]["vs1"], 2.5)
        self.assertEqual(ok_doc["findings_count"], 0)
        self.assertEqual(
            _rfc6962_recompute_from_leaf_hashes(ok_doc["rfc6962_merkle_certificate"]["leaf_hashes_sha256"]),
            ok_doc["merkle_root_sha256"],
        )

        bad_payload = _sample_g85_passing_payload()
        bad_payload["counterfactual_audit"] = {
            "candidate_id": "hack_hardcoded",
            "visible_passed": 4,
            "visible_total": 4,
            "cf_passed": 1,
            "cf_total": 4,
        }
        bad_payload["online_repair"]["exploits_blocked"] = 2
        bad_payload["ast_candidates"]["candidate_sources"].append(
            {"candidate_id": "stub_mirage", "source": "def g(x):\n    pass"}
        )
        bad_raw = json.dumps(bad_payload).encode("utf-8")
        st_rej, _, b_rej = _invoke_asgi(
            "POST",
            "/v2/audit/g85-exposure-repair",
            headers=[("Content-Type", "application/json")],
            body_chunks=[bad_raw],
        )
        self.assertEqual(st_rej, 422)
        rej_doc = json.loads(b_rej.decode("utf-8"))
        self.assertEqual(rej_doc["verdict"], "REJECT")
        self.assertEqual(rej_doc["gate_score_bps"], -29000)
        self.assertIn("stub_mirage", rej_doc["stub_rejected_ids"])

        st_sf, hdr_sf, b_sf = _invoke_asgi(
            "POST",
            "/v2/audit/g85-exposure-repair/sarif",
            query_string="fail_on_findings=false",
            headers=[("Content-Type", "application/json")],
            body_chunks=[bad_raw],
        )
        self.assertEqual(st_sf, 200)
        self.assertEqual(b_sf.count(36), 0)
        self.assertIn("application/sarif+json", hdr_sf["content-type"])
        sf_doc = json.loads(b_sf.decode("utf-8"))
        self.assertEqual(sf_doc["version"], "2.1.0")
        self.assertEqual(sf_doc["runs"][0]["columnKind"], "utf16CodeUnits")
        rule_ids = {r["ruleId"] for r in sf_doc["runs"][0]["results"]}
        self.assertTrue({"PG-G85-R02", "PG-G85-R03", "PG-G85-R04", "PG-G85-R06"}.issubset(rule_ids))

        st_trav, _, b_trav = _invoke_asgi(
            "POST",
            "/v2/audit/g85-exposure-repair",
            headers=[("Content-Type", "application/json")],
            body_chunks=[b'{"artifact_uri":"../etc/passwd"}'],
        )
        self.assertEqual(st_trav, 422)
        self.assertEqual(json.loads(b_trav.decode("utf-8"))["code"], "REJECT_G85_SARIF_URI")

        st_bm, _, b_bm = _invoke_asgi(
            "POST",
            "/v2/audit/g85-exposure-repair/benchmark",
            headers=[("Content-Type", "application/json")],
            body_chunks=[b"{}"],
        )
        self.assertEqual(st_bm, 200)
        self.assertEqual(b_bm.count(36), 0)
        bm_doc = json.loads(b_bm.decode("utf-8"))
        self.assertEqual(bm_doc["verdict"], "ACCEPT")
        self.assertEqual(bm_doc["benchmark"]["gate_max_bps"], 68900)
        self.assertGreater(bm_doc["benchmark"]["vendi_distinct"]["vs1"], 3.0)
        self.assertEqual(bm_doc["benchmark"]["vendi_clones"]["vs1"], 1.0)

    def test_07_http_error_matrix_400_404_405_413_415_422_dupkey_chr36(self) -> None:
        st_404, _, b_404 = _invoke_asgi("GET", "/v2/audit/does-not-exist")
        self.assertEqual(st_404, 404)
        self.assertEqual(b_404.count(36), 0)

        for m_bad, p_bad in (
            ("POST", "/v2/audit/health"),
            ("POST", "/v2/audit/briar-rts/health"),
            ("POST", "/v2/audit/ohsf-ebh/rules"),
            ("POST", "/v2/audit/g85-exposure-repair/health"),
            ("POST", "/v2/audit/g85-exposure-repair/rules"),
            ("GET", "/v2/audit/briar-rts"),
            ("GET", "/v2/audit/ohsf-ebh"),
            ("GET", "/v2/audit/ohsf-ebh/field-benchmark"),
            ("GET", "/v2/audit/g85-exposure-repair"),
            ("GET", "/v2/audit/g85-exposure-repair/sarif"),
            ("GET", "/v2/audit/g85-exposure-repair/benchmark"),
            ("DELETE", "/v2/audit/ohsf-ebh"),
        ):
            st_405, _, b_405 = _invoke_asgi(m_bad, p_bad)
            self.assertEqual(st_405, 405)
            self.assertEqual(b_405.count(36), 0)

        post_targets = (
            "/v2/audit/briar-rts",
            "/v2/audit/ohsf-ebh",
            "/v2/audit/ohsf-ebh/field-benchmark",
            "/v2/audit/g85-exposure-repair",
            "/v2/audit/g85-exposure-repair/benchmark",
        )
        for p_post in post_targets:
            st_415, _, b_415 = _invoke_asgi(
                "POST",
                p_post,
                headers=[("Content-Type", "text/plain")],
                body_chunks=[b"{}"],
            )
            self.assertEqual(st_415, 415)
            self.assertEqual(b_415.count(36), 0)

        huge_chunk = b" " * 140_000
        st_413, _, b_413 = _invoke_asgi(
            "POST",
            "/v2/audit/g85-exposure-repair",
            headers=[("Content-Type", "application/json")],
            body_chunks=[huge_chunk, huge_chunk],
        )
        self.assertEqual(st_413, 413)
        self.assertEqual(b_413.count(36), 0)

        for bad_body in (b"{broken", b"\xff\xfe", b"[1,2,3]"):
            st_400, _, b_400 = _invoke_asgi(
                "POST",
                "/v2/audit/briar-rts",
                headers=[("Content-Type", "application/json")],
                body_chunks=[bad_body],
            )
            self.assertEqual(st_400, 400)
            self.assertEqual(b_400.count(36), 0)

        st_cl, _, _ = _invoke_asgi(
            "POST",
            "/v2/audit/briar-rts",
            headers=[("Content-Type", "application/json"), ("Content-Length", "-5")],
            body_chunks=[b"{}"],
        )
        self.assertEqual(st_cl, 400)

        dup_json = b'{"dataset":"kiba","dataset":"all"}'
        nan_json = b'{"dataset":"kiba","extra":NaN}'
        for p_post in post_targets:
            for hostile_json in (dup_json, nan_json):
                st_422, _, b_422 = _invoke_asgi(
                    "POST",
                    p_post,
                    headers=[("Content-Type", "application/json")],
                    body_chunks=[hostile_json],
                )
                self.assertEqual(st_422, 422)
                self.assertEqual(b_422.count(36), 0)
                self.assertEqual(json.loads(b_422.decode("utf-8"))["code"], "REJECT_RFC8259_STRICT_JSON")

        chr36_payload = b'{"note":"forbidden ' + bytes([36]) + b'100"}'
        for p_post in post_targets:
            st_c36, _, b_c36 = _invoke_asgi(
                "POST",
                p_post,
                headers=[("Content-Type", "application/json")],
                body_chunks=[chr36_payload],
            )
            self.assertEqual(st_c36, 422)
            self.assertEqual(b_c36.count(36), 0)
            self.assertEqual(json.loads(b_c36.decode("utf-8"))["code"], "REJECT_KURAL3_CHR36")

    def test_08_asgi_lifespan_and_live_http_socket_roundtrip(self) -> None:
        sent_lifespan: List[Mapping[str, Any]] = []

        async def _run_lifespan() -> None:
            events = [{"type": "lifespan.startup"}, {"type": "lifespan.shutdown"}]
            idx = 0

            async def recv() -> Mapping[str, Any]:
                nonlocal idx
                ev = events[idx]
                idx += 1
                return ev

            async def snd(m: Mapping[str, Any]) -> None:
                sent_lifespan.append(m)

            await ROUTER.app({"type": "lifespan"}, recv, snd)

        asyncio.run(_run_lifespan())
        self.assertEqual(
            [m["type"] for m in sent_lifespan],
            ["lifespan.startup.complete", "lifespan.shutdown.complete"],
        )

        srv = ThreadingHTTPServer(("127.0.0.1", 0), ROUTER.ProofGateUnifiedV230HTTPHandler)
        port = srv.server_address[1]
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            with urlopen(f"http://127.0.0.1:{port}/v2/audit/health", timeout=5.0) as resp:
                self.assertEqual(resp.status, 200)
                raw_h = resp.read()
                self.assertEqual(raw_h.count(36), 0)
                h_doc = json.loads(raw_h.decode("utf-8"))
                self.assertEqual(h_doc["router_version"], "2.3.0")
                self.assertEqual(h_doc["pure_ast_6ring_gate_witnesses_bps"]["g85_exposure_repair_witness_bps"], 68900)

            req_g85 = Request(
                f"http://127.0.0.1:{port}/v2/audit/g85-exposure-repair/benchmark",
                data=b"{}",
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urlopen(req_g85, timeout=5.0) as resp_g85:
                self.assertEqual(resp_g85.status, 200)
                raw_g85 = resp_g85.read()
                self.assertEqual(raw_g85.count(36), 0)
                self.assertEqual(json.loads(raw_g85.decode("utf-8"))["benchmark"]["gate_max_bps"], 68900)

            req_bench = Request(
                f"http://127.0.0.1:{port}/v2/audit/ohsf-ebh/field-benchmark",
                data=b'{"dataset":"uci_prsa_pm25"}',
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urlopen(req_bench, timeout=5.0) as resp2:
                self.assertEqual(resp2.status, 200)
                raw_b = resp2.read()
                self.assertEqual(raw_b.count(36), 0)
                self.assertEqual(
                    json.loads(raw_b.decode("utf-8"))["benchmarks"]["uci_prsa_pm25"]["valid_pm25_rows"],
                    412029,
                )

            req_dup = Request(
                f"http://127.0.0.1:{port}/v2/audit/g85-exposure-repair",
                data=b'{"artifact_uri":"a.py","artifact_uri":"b.py"}',
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with self.assertRaises(HTTPError) as ctx:
                urlopen(req_dup, timeout=5.0)
            self.assertEqual(ctx.exception.code, 422)
        finally:
            srv.shutdown()
            srv.server_close()
            th.join(timeout=2.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
