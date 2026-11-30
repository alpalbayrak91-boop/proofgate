# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Property-based (PBT) UTF-16 span, size-bound, ASGI 3.0 & FastAPI tests for `/check-g83-v2` & `/v2/audit/reporeuse`."""
from __future__ import annotations

import asyncio
import json
from pathlib import Path
import random
from typing import Any, Dict, List, Tuple
import unittest

from proofgate.g83_v20_hardened_mixgreedy_splice_gate import (
    build_g83_v20_adversarial_demo_bundle,
    build_g83_v20_clean_selftest_bundle,
)
from proofgate.g83_v20_reporeuse_v23_live_router import (
    MAX_G83_REPOR_BODY_BYTES,
    REPOREUSE_LIVE_WITNESS_BPS,
    asgi_app,
    build_g83_reporeuse_fastapi_router,
    compute_utf16_region_from_source,
    utf16_code_units_len,
)
from proofgate.live_v270_bartleby_specguard_unified_router import (
    ProofGateLiveV270UnifiedASGIApp,
    handle_unified_v270_http,
)


def _run_asgi(
    app: Any,
    method: str,
    path: str,
    body: bytes = b"",
    query_string: bytes = b"",
    headers: List[Tuple[bytes, bytes]] | None = None,
) -> Tuple[int, Dict[str, str], bytes]:
    scope = {
        "type": "http",
        "asgi": {"version": "3.0"},
        "http_version": "1.1",
        "method": method,
        "path": path,
        "query_string": query_string,
        "headers": headers or [(b"content-type", b"application/json")],
    }
    sent: List[Dict[str, Any]] = []
    fed = False

    async def receive() -> Dict[str, Any]:
        nonlocal fed
        if not fed:
            fed = True
            return {"type": "http.request", "body": body, "more_body": False}
        return {"type": "http.disconnect"}

    async def send(msg: Dict[str, Any]) -> None:
        sent.append(msg)

    asyncio.run(app(scope, receive, send))
    start_msg = next(m for m in sent if m["type"] == "http.response.start")
    body_bytes = b"".join(m.get("body", b"") for m in sent if m["type"] == "http.response.body")
    resp_hdrs = {k.decode("latin-1"): v.decode("latin-1") for k, v in start_msg.get("headers", [])}
    return int(start_msg["status"]), resp_hdrs, body_bytes


class G83AndRepoReuseLiveRouterPBTTests(unittest.TestCase):
    def test_utf16_span_pbt_against_utf16le_oracle_80_trials(self) -> None:
        rng = random.Random(20261201)
        alphabet = [
            "a", "z", "_", "0", " ",
            "ğ", "ü", "ş", "ı", "ö", "ç", "İ",
            "λ", "∀", "∃", "∑",
            chr(0x1F680), chr(0x1F9EA), chr(0x1F9EC), chr(0x1D538),
        ]
        for _ in range(80):
            n_lines = rng.randint(1, 6)
            lines = []
            for _l in range(n_lines):
                ln_len = rng.randint(1, 24)
                lines.append("".join(rng.choice(alphabet) for _ in range(ln_len)))
            src = "\n".join(lines) + "\n"
            self.assertEqual(utf16_code_units_len(src), len(src.encode("utf-16-le")) // 2)

            s_line = rng.randint(1, n_lines)
            e_line = rng.randint(s_line, n_lines)
            line_str = lines[s_line - 1]
            char_idx = rng.randint(0, len(line_str))
            col_utf8 = len(line_str[:char_idx].encode("utf-8"))

            reg = compute_utf16_region_from_source(src, s_line, e_line, col_utf8)
            expected_col = 1 + (len(line_str[:char_idx].encode("utf-16-le")) // 2)
            self.assertEqual(reg["startLine"], s_line)
            self.assertEqual(reg["endLine"], e_line)
            self.assertEqual(reg["startColumn"], expected_col)
            self.assertGreaterEqual(reg["endColumn"], reg["startColumn"] if s_line == e_line else 1)
            sliced_bytes = src.encode("utf-8")[reg["byteOffset"] : reg["byteOffset"] + reg["byteLength"]]
            sliced_str = sliced_bytes.decode("utf-8")
            self.assertEqual(reg["charLength"], len(sliced_str.encode("utf-16-le")) // 2)

    def test_size_bounds_pbt_check_g83_v2_and_reporeuse(self) -> None:
        oversized = b"{" + b" " * (MAX_G83_REPOR_BODY_BYTES + 16) + b"}"
        for endpoint in ("/check-g83-v2", "/v2/audit/reporeuse"):
            st, _h, raw = _run_asgi(asgi_app, "POST", endpoint, body=oversized)
            self.assertEqual(st, 413)
            doc = json.loads(raw.decode("utf-8"))
            self.assertEqual(doc["primary_code"], "REJECT_PAYLOAD_TOO_LARGE")

        clean_bundle = [r.__dict__ for r in build_g83_v20_clean_selftest_bundle()]
        base_json = json.dumps({"rollouts": clean_bundle}).encode("utf-8")
        pad_len = MAX_G83_REPOR_BODY_BYTES - len(base_json)
        exact_body = base_json[:-1] + (b" " * pad_len) + b"}"
        self.assertEqual(len(exact_body), MAX_G83_REPOR_BODY_BYTES)
        st_ok, _h2, raw_ok = _run_asgi(asgi_app, "POST", "/check-g83-v2", body=exact_body)
        self.assertEqual(st_ok, 200)
        self.assertEqual(json.loads(raw_ok.decode("utf-8"))["verdict"], "ACCEPT")

    def test_check_g83_v2_clean_and_adversarial_sarif_utf16(self) -> None:
        clean_payload = {
            "artifact_uri": "src/clean_pool.py",
            "rollouts": [r.__dict__ for r in build_g83_v20_clean_selftest_bundle()],
        }
        st, _hdrs, body = _run_asgi(asgi_app, "POST", "/check-g83-v2", json.dumps(clean_payload).encode("utf-8"))
        self.assertEqual(st, 200)
        doc = json.loads(body.decode("utf-8"))
        self.assertEqual(doc["verdict"], "ACCEPT")
        self.assertGreaterEqual(doc["gate_bps"], 5800)
        self.assertIn("utf16_sample_regions", doc)

        adv_rollouts = [r.__dict__ for r in build_g83_v20_adversarial_demo_bundle()]
        adv_rollouts[0]["source"] = "# " + chr(0x1F680) + " astral header\n" + adv_rollouts[0]["source"]
        adv_payload = {"artifact_uri": "src/adv_pool.py", "rollouts": adv_rollouts}
        st_s, hdrs_s, sarif_raw = _run_asgi(
            asgi_app, "POST", "/check-g83-v2/sarif", json.dumps(adv_payload).encode("utf-8")
        )
        self.assertEqual(st_s, 422)
        self.assertIn("application/sarif+json", hdrs_s.get("content-type", ""))
        sarif = json.loads(sarif_raw.decode("utf-8"))
        self.assertEqual(sarif["version"], "2.1.0")
        results = sarif["runs"][0]["results"]
        self.assertGreater(len(results), 0)
        reg0 = results[0]["locations"][0]["physicalLocation"]["region"]
        self.assertGreaterEqual(reg0["startLine"], 1)
        self.assertGreaterEqual(reg0["startColumn"], 1)
        self.assertIn("charLength", reg0)

    def test_unified_v270_healthz_64952_and_reporeuse_endpoints(self) -> None:
        self.assertEqual(REPOREUSE_LIVE_WITNESS_BPS, 64952)
        unified_app = ProofGateLiveV270UnifiedASGIApp()
        st_h, _hh, h_raw = _run_asgi(unified_app, "GET", "/healthz")
        self.assertEqual(st_h, 200)
        h_doc = json.loads(h_raw.decode("utf-8"))
        self.assertEqual(h_doc["reporeuse_v23_bps"], 64952)
        self.assertIn("/check-g83-v2", h_doc["g83_v20_routes"])
        self.assertIn("/v2/audit/reporeuse", h_doc["reporeuse_v23_routes"])

        inc = {
            "pkg/core.py": "def compute_margin_bps(rev: int, cost: int) -> int:\n    diff = rev - cost\n    if rev <= 0:\n        return 0\n    return (diff * 10000) // rev\n"
        }
        cand_clone = {
            "pkg/new_mod.py": "# " + chr(0x1F9EA) + " UTF-16 astral comment\ndef calc_profit_bps(a: int, b: int) -> int:\n    d = a - b\n    if a <= 0:\n        return 0\n    return (d * 10000) // a\n"
        }
        st_r, hdr_r, r_raw = handle_unified_v270_http(
            "POST",
            "/v2/audit/reporeuse/sarif",
            {"content-type": "application/json"},
            json.dumps({"incumbent_sources": inc, "candidate_sources": cand_clone}).encode("utf-8"),
        )
        self.assertEqual(st_r, 422)
        self.assertIn("application/sarif+json", hdr_r["Content-Type"])
        r_sarif = json.loads(r_raw.decode("utf-8"))
        rule_ids = [r["ruleId"] for r in r_sarif["runs"][0]["results"]]
        self.assertIn("PG-REPOR-001", rule_ids)
        reg = r_sarif["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["region"]
        self.assertEqual(reg["startLine"], 2)

    def test_kural3_zero_chr36_and_optional_fastapi_router(self) -> None:
        root = Path(__file__).resolve().parent.parent
        for rel in (
            "proofgate/g83_v20_reporeuse_v23_live_router.py",
            "proofgate/live_v270_bartleby_specguard_unified_router.py",
            "tests/test_g83_v20_and_reporeuse_live_router_pbt.py",
        ):
            raw = (root / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, f"ASCII-36 found in {rel}")

        bad_body = ("{\"rollouts\": [{\"sample_id\": \"x\", \"arm_id\": \"a\", \"source\": \"x = '" + chr(36) + "'\"}]}").encode("utf-8")
        st_bad, _hb, raw_bad = _run_asgi(asgi_app, "POST", "/check-g83-v2", bad_body)
        self.assertEqual(st_bad, 422)
        self.assertEqual(json.loads(raw_bad.decode("utf-8"))["primary_code"], "REJECT_KURAL3_CHR36_BODY")

        router = build_g83_reporeuse_fastapi_router()
        if router is not None:
            route_paths = {getattr(r, "path", "") for r in router.routes}
            self.assertIn("/check-g83-v2", route_paths)
            self.assertIn("/v2/audit/reporeuse", route_paths)
            self.assertIn("/healthz", route_paths)


if __name__ == "__main__":
    unittest.main()
