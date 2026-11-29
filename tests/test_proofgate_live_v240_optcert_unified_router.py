#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Regression & formal hygiene suite for ProofGate-Live v2.4.0 OptCert + Unified Router."""
from __future__ import annotations

import asyncio
from fractions import Fraction
from http.server import ThreadingHTTPServer
import json
from pathlib import Path
import random
import threading
from typing import Any, Dict, List, Mapping, Sequence, Tuple
import unittest
from urllib.error import HTTPError
from urllib.request import Request, urlopen

from proofgate import live_v240_optcert_unified_asgi_router as v240
from proofgate import optcert_prefixmin_ebh_dur_gate as optcert
from proofgate.lean_gate import check_lean_source
from proofgate.substance_linter import audit_lean_substance

REPO_ROOT = Path(__file__).resolve().parents[1]


def _invoke_v240_asgi(
    method: str,
    path: str,
    *,
    query_string: str = "",
    raw_headers: Sequence[Tuple[bytes, bytes]] = (),
    body_chunks: Sequence[bytes] = (b"",),
) -> Tuple[int, Dict[str, str], bytes]:
    events_out: List[Mapping[str, Any]] = []
    chunks = list(body_chunks) if body_chunks else [b""]

    async def _run() -> None:
        idx = 0

        async def receive() -> Mapping[str, Any]:
            nonlocal idx
            if idx < len(chunks):
                piece = chunks[idx]
                idx += 1
                return {"type": "http.request", "body": piece, "more_body": idx < len(chunks)}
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
            "headers": list(raw_headers),
        }
        await v240.app(scope, receive, send)

    asyncio.run(_run())
    start_ev = next(e for e in events_out if e["type"] == "http.response.start")
    body_bytes = b"".join(e.get("body", b"") for e in events_out if e["type"] == "http.response.body")
    resp_hdrs = {k.decode("latin-1"): v.decode("latin-1") for k, v in start_ev.get("headers", [])}
    return int(start_ev["status"]), resp_hdrs, body_bytes


class TestProofGateLiveV240OptCertUnifiedRouter(unittest.TestCase):
    def test_01_pure_ast_6ring_gate_co_names_and_non_int_spoof(self) -> None:
        fn = optcert.proofgate_v240_optcert_6ring_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 6500)
        self.assertEqual(fn(80, 80, 80, 80, 80, 80), 34700)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 72500)
        self.assertEqual(fn(59, 100, 100, 100, 100, 100), -29000)
        self.assertEqual(fn(-1, 80, 80, 80, 80, 80), -35000)
        self.assertEqual(fn(101, 80, 80, 80, 80, 80), -35000)
        for spoof in (True, False, None, 80.0, 80.5, float("nan"), "80", [80], {"r": 80}):
            self.assertEqual(fn(spoof, 80, 80, 80, 80, 80), -35000)  # type: ignore[arg-type]

        # Cyclic adjacent mixed Hessian == +2 bps
        h12 = fn(76, 84, 70, 85, 90, 65) - fn(76, 83, 70, 85, 90, 65) - fn(75, 84, 70, 85, 90, 65) + fn(75, 83, 70, 85, 90, 65)
        self.assertEqual(h12, 2)

    def test_02_optcert_witness_5321_and_250_random_pbt_trials(self) -> None:
        w = optcert.optcert_prefixmin_ebh(["5", "3", "2", "1"], "1/2", seed_tag="PBT-5321")
        self.assertEqual(w["ebh_rejection_count"], 0)
        self.assertEqual(w["uebh_guaranteed_count"], 0)
        self.assertEqual(w["optcert_guaranteed_count"], 2)
        self.assertEqual(w["expected_discoveries_optcert"], "27/8")
        self.assertEqual(w["conditional_certificates"], ["5/2", "5/2", "2", "1"])

        rng = random.Random(20261129)
        for _ in range(250):
            k = rng.randint(1, 14)
            alpha = Fraction(rng.randint(1, 9), 10)
            evals = [Fraction(rng.randint(0, 80), rng.randint(1, 5)) for _ in range(k)]
            u_val = Fraction(rng.randint(1, 32), 32)
            res = optcert.optcert_prefixmin_ebh(evals, alpha, u_draw=u_val)
            self.assertTrue(res["conditional_certification_verified"])
            self.assertTrue(res["pointwise_dominance_verified"])
            self.assertGreaterEqual(res["optcert_guaranteed_count"], res["ebh_rejection_count"])
            self.assertGreaterEqual(res["optcert_realized_count"], res["optcert_guaranteed_count"])
            for cert_s, ev in zip(res["conditional_certificates"], evals):
                self.assertLessEqual(Fraction(cert_s), ev)

    def test_03_pdg_wl_separates_isomorphic_bag_pair_and_10op_portfolio(self) -> None:
        iso = optcert.compute_pdg_wl_vendi_and_dur(list(optcert.ISOMORPHIC_BAG_PAIR))
        self.assertGreater(iso["vs_2"], iso["bag_vs_2"] + 0.20)
        self.assertGreater(iso["vns_2"], 0.20)

        bench = optcert.run_optcert_v240_benchmark()
        self.assertEqual(bench["verdict"], "ACCEPT")
        vendi_10 = bench["portfolio_10op_audit"]["pdg_wl_vendi_dur"]
        self.assertGreaterEqual(vendi_10["vs_1"], 7.5)
        self.assertGreaterEqual(vendi_10["dur_1"], 0.75)
        self.assertGreater(vendi_10["vns_2"], 4.0)

    def test_04_pglive_v24_d1_uri_and_query_chr36_fail_closed_no_crash(self) -> None:
        # Raw ASCII-36 and percent-encoded %24 in GET 404 path and query string
        for method, bad_uri in (
            ("GET", "/v2/audit/missing_" + chr(36) + "route"),
            ("GET", "/v2/audit/missing_%24route"),
            ("POST", "/v2/audit/ohsf-ebh/field-benchmark?dataset=%24kiba"),
            ("PUT", "/v2/audit/" + chr(36) + "put"),
        ):
            st, _, raw = v240.handle_unified_v240_http(
                method, bad_uri, {"Content-Type": "application/json"}, b"{}"
            )
            self.assertEqual(st, 422)
            self.assertEqual(raw.count(36), 0)
            self.assertEqual(json.loads(raw.decode("utf-8"))["code"], "REJECT_KURAL3_CHR36_URI")

    def test_05_pglive_v24_d2_vacuous_empty_and_unknown_key_rejected(self) -> None:
        for path in ("/v2/audit/g85-exposure-repair", "/v2/audit/optcert-ebh"):
            st_empty, _, raw_empty = v240.handle_unified_v240_http(
                "POST", path, {"Content-Type": "application/json"}, b"{}"
            )
            self.assertEqual(st_empty, 422)
            self.assertEqual(raw_empty.count(36), 0)

            st_unk, _, raw_unk = v240.handle_unified_v240_http(
                "POST",
                path,
                {"Content-Type": "application/json"},
                b'{"candidates":[{"id":"x"}]}',
            )
            self.assertEqual(st_unk, 422)
            self.assertEqual(raw_unk.count(36), 0)

    def test_06_pglive_v24_d3_strict_bool_blocks_downgrade_and_str_false_bug(self) -> None:
        reject_optcert = {
            "evalues": ["1", "1"],
            "alpha": "1/10",
            "min_expected_discoveries": "2",
        }
        # Default fail_on_findings=True -> 422 REJECT
        st_def, _, raw_def = v240.handle_unified_v240_http(
            "POST",
            "/v2/audit/optcert-ebh",
            {"Content-Type": "application/json"},
            json.dumps(reject_optcert).encode("utf-8"),
        )
        self.assertEqual(st_def, 422)
        self.assertEqual(json.loads(raw_def.decode("utf-8"))["verdict"], "REJECT")

        # Non-boolean fail_on_findings ("enable", "on", 2) MUST return 422 REJECT_INVALID_BOOLEAN_PARAM, NOT 200!
        for bad_flag in ("enable", "on", 2, [True]):
            p_bad = dict(reject_optcert, fail_on_findings=bad_flag)
            st_b, _, raw_b = v240.handle_unified_v240_http(
                "POST",
                "/v2/audit/optcert-ebh",
                {"Content-Type": "application/json"},
                json.dumps(p_bad).encode("utf-8"),
            )
            self.assertEqual(st_b, 422)
            self.assertEqual(json.loads(raw_b.decode("utf-8"))["code"], "REJECT_INVALID_BOOLEAN_PARAM")

        # String include_sarif="false" in body must fail-closed 422, while ?include_sarif=false must NOT attach sarif_v210
        st_str_inc, _, _ = v240.handle_unified_v240_http(
            "POST",
            "/v2/audit/optcert-ebh",
            {"Content-Type": "application/json"},
            b'{"evalues":["20","20"],"alpha":"1/2","include_sarif":"false"}',
        )
        self.assertEqual(st_str_inc, 422)

        st_q_inc, _, raw_q_inc = v240.handle_unified_v240_http(
            "POST",
            "/v2/audit/optcert-ebh?include_sarif=false",
            {"Content-Type": "application/json"},
            b'{"evalues":["20","20"],"alpha":"1/2"}',
        )
        self.assertEqual(st_q_inc, 200)
        self.assertNotIn("sarif_v210", json.loads(raw_q_inc.decode("utf-8")))

    def test_07_pglive_v24_d4_duplicate_header_and_cl_mismatch_rejected_400(self) -> None:
        # Duplicate Content-Length in ASGI 3.0 raw headers
        st_dup, _, raw_dup = _invoke_v240_asgi(
            "POST",
            "/v2/audit/optcert-ebh/benchmark",
            raw_headers=[
                (b"content-type", b"application/json"),
                (b"content-length", b"2"),
                (b"Content-Length", b"999"),
            ],
            body_chunks=[b"{}"],
        )
        self.assertEqual(st_dup, 400)
        self.assertEqual(json.loads(raw_dup.decode("utf-8"))["code"], "BAD_DUPLICATE_HEADER")

        # Declared Content-Length=500 vs actual 2 bytes
        st_mm, _, raw_mm = v240.handle_unified_v240_http(
            "POST",
            "/v2/audit/optcert-ebh/benchmark",
            {"Content-Type": "application/json", "Content-Length": "500"},
            b"{}",
        )
        self.assertEqual(st_mm, 400)
        self.assertEqual(json.loads(raw_mm.decode("utf-8"))["error"], "BAD_CONTENT_LENGTH_MISMATCH")

    def test_08_pglive_v24_d5_unsupported_format_rejected_422(self) -> None:
        for url in (
            "/v2/audit/ohsf-ebh/field-benchmark?format=xml",
            "/v2/audit/optcert-ebh/benchmark?format=yaml",
        ):
            st_f, _, raw_f = v240.handle_unified_v240_http(
                "POST", url, {"Content-Type": "application/json"}, b"{}"
            )
            self.assertEqual(st_f, 422)
            self.assertEqual(json.loads(raw_f.decode("utf-8"))["code"], "REJECT_UNSUPPORTED_FORMAT")

    def test_09_live_socket_all_5_families_and_sarif_export(self) -> None:
        srv = ThreadingHTTPServer(("127.0.0.1", 0), v240.ProofGateUnifiedV240HTTPHandler)
        port = srv.server_address[1]
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            for gpath in (
                "/v2/audit/health",
                "/v2/audit/briar-rts/health",
                "/v2/audit/ohsf-ebh/health",
                "/v2/audit/g85-exposure-repair/health",
                "/v2/audit/optcert-ebh/health",
                "/v2/audit/optcert-ebh/rules",
            ):
                with urlopen(f"http://127.0.0.1:{port}{gpath}", timeout=5.0) as r:
                    self.assertEqual(r.status, 200)
                    b = r.read()
                    self.assertEqual(b.count(36), 0)

            req_sarif = Request(
                f"http://127.0.0.1:{port}/v2/audit/optcert-ebh/sarif",
                data=b'{"evalues":["20","15","10"],"alpha":"1/2"}',
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urlopen(req_sarif, timeout=5.0) as rs:
                self.assertEqual(rs.status, 200)
                self.assertIn("application/sarif+json", rs.headers.get("Content-Type", ""))
                sdoc = json.loads(rs.read().decode("utf-8"))
                self.assertEqual(sdoc["version"], "2.1.0")
                self.assertEqual(sdoc["runs"][0]["columnKind"], "utf16CodeUnits")
        finally:
            srv.shutdown()
            srv.server_close()
            th.join(timeout=2.0)

    def test_10_lean436_soundness_file_hygiene_and_10000bps_substance(self) -> None:
        lean_file = REPO_ROOT / "formal" / "ProofGateLiveV24OptCertEbhRouterSoundness.lean"
        self.assertTrue(lean_file.is_file())
        src = lean_file.read_text(encoding="utf-8")
        self.assertEqual(src.encode("utf-8").count(36), 0)

        lg = check_lean_source(src)
        self.assertEqual(lg.verdict, "ACCEPT", lg.violations)
        self.assertEqual(lg.theorem_count, 25)
        self.assertEqual(lg.printed_theorem_count, 25)
        self.assertEqual(lg.cov_bps, 10000)

        sub = audit_lean_substance(src)
        self.assertEqual(sub["verdict"], "ACCEPT", sub["violations"])
        self.assertEqual(sub["total_theorems"], 25)
        self.assertEqual(sub["substantive_count"], 25)
        self.assertEqual(sub["substance_bps"], 10000)


if __name__ == "__main__":
    unittest.main(verbosity=2)
