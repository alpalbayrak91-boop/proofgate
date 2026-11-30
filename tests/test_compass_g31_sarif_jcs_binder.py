#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut Research
# SPDX-License-Identifier: MIT
"""Unit and ASGI 3.0 protocol test suite for `compass_g31_sarif_jcs_binder.py`.

Covers:
  1. KURAL-3 strict zero-ASCII-36 (`chr(36) == 0`) byte hygiene across source, test, SARIF, and receipts.
  2. RFC 8785 (JCS) canonical float/UTF-16-BE key ordering, lone-surrogate rejection, and safe-int bounds.
  3. 4-leaf RFC 6962 SHA-256 Merkle audit receipt (`inclusion_proofs` 0..3 + `2->4` consistency proof)
     and tamper rejection across every leaf, hash, audit path, and consistency path.
  4. Compass G31 backward cone pruning, scope mismatch, nested unterminated comment, fabricated axiom,
     unsafe decl, duplicate FQN, sorry token, vacuous goal/hypothesis, div-by-zero, and empty-stub
     zero-norm Vendi `VS_2` / total `DUR` diversity collapse.
  5. Pure-AST (`__code__.co_names == ()`) 5-slot and cyclic-5 supermodular readiness gates.
  6. OASIS SARIF v2.1.0 schema properties, `utf16CodeUnits`, `ruleIndex`, and `primaryLocationLineHash`
     stability under line shifts.
  7. Lightweight ASGI 3.0 `/v1/audit/compass-g31` (`/sarif`, `/health`, `/rules`, lifespan, chunked body,
     RFC 9112 duplicate/mismatched header `400`, `404`, `405`, `413`, `415`, `%24` KURAL-3 `422`,
     `\u0024` escape `422`, and `fail_on_findings=false` HTTP `200` override) plus CLI execution.
"""
from __future__ import annotations

import asyncio
import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple
import unittest

_HERE = Path(__file__).resolve().parent
_MOD_PATH = (_HERE.parent / "proofgate" / "compass_g31_sarif_jcs_binder.py") if (_HERE.parent / "proofgate" / "compass_g31_sarif_jcs_binder.py").is_file() else (_HERE / "compass_g31_sarif_jcs_binder.py")

if "compass_g31_sarif_jcs_binder" in sys.modules:
    binder = sys.modules["compass_g31_sarif_jcs_binder"]
else:
    _spec = importlib.util.spec_from_file_location("compass_g31_sarif_jcs_binder", str(_MOD_PATH))
    assert _spec is not None and _spec.loader is not None
    binder = importlib.util.module_from_spec(_spec)
    sys.modules["compass_g31_sarif_jcs_binder"] = binder
    _spec.loader.exec_module(binder)


async def _run_asgi_request(
    app_callable: Any,
    *,
    method: str = "POST",
    path: str = "/v1/audit/compass-g31",
    query_string: bytes = b"",
    headers: Optional[Sequence[Tuple[bytes, bytes]]] = None,
    body_chunks: Sequence[bytes] = (b"{}",),
) -> Tuple[int, Dict[str, str], bytes]:
    scope: Dict[str, Any] = {
        "type": "http",
        "asgi": {"version": "3.0", "spec_version": "2.3"},
        "http_version": "1.1",
        "method": method,
        "scheme": "http",
        "path": path,
        "query_string": query_string,
        "headers": list(headers) if headers is not None else [(b"content-type", b"application/json")],
    }
    queue: List[Dict[str, Any]] = []
    if not body_chunks:
        queue.append({"type": "http.request", "body": b"", "more_body": False})
    else:
        for idx, chunk in enumerate(body_chunks):
            queue.append(
                {
                    "type": "http.request",
                    "body": chunk,
                    "more_body": idx < (len(body_chunks) - 1),
                }
            )

    sent: List[Mapping[str, Any]] = []

    async def receive() -> Mapping[str, Any]:
        if queue:
            return queue.pop(0)
        return {"type": "http.request", "body": b"", "more_body": False}

    async def send(message: Mapping[str, Any]) -> None:
        sent.append(message)

    await app_callable(scope, receive, send)
    start_msg = next(m for m in sent if m["type"] == "http.response.start")
    body_bytes = b"".join(bytes(m.get("body", b"")) for m in sent if m["type"] == "http.response.body")
    hdr_dict = {
        bytes(k).decode("latin-1"): bytes(v).decode("latin-1")
        for k, v in start_msg.get("headers", ())
    }
    return int(start_msg["status"]), hdr_dict, body_bytes


class CompassG31SarifJcsBinderTests(unittest.TestCase):
    def test_01_kural3_zero_chr36_in_source_and_test_files(self) -> None:
        if _MOD_PATH.is_file():
            mod_bytes = _MOD_PATH.read_bytes()
            self.assertEqual(mod_bytes.count(36), 0, "Module source must contain zero ASCII-36 bytes")
        this_path = Path(__file__).resolve()
        if this_path.is_file():
            test_bytes = this_path.read_bytes()
            self.assertEqual(test_bytes.count(36), 0, "Test source must contain zero ASCII-36 bytes")
        with self.assertRaises(ValueError):
            binder.assert_zero_chr36("cost " + chr(36) + "1.00")

    def test_02_rfc8785_jcs_canonicalization_and_utf16be_key_sort(self) -> None:
        obj = {"\ue000": 1, "\U00010000": 2, "a": -0.0, "b": 4.0, "c": 1e-6}
        dumped = binder.canonical_json_dumps(obj)
        self.assertEqual(dumped, '{"a":0,"b":4,"c":0.000001,"\U00010000":2,"\ue000":1}')
        with self.assertRaises(ValueError):
            binder.canonical_json_dumps({"bad": float("nan")})
        with self.assertRaises(ValueError):
            binder.canonical_json_dumps({"bad": 10**20})
        with self.assertRaises(ValueError):
            binder.canonical_json_dumps({"surrogate": "\ud800"})

    def test_03_pure_ast_readiness_gates_co_names_empty_and_supermodular(self) -> None:
        self.assertEqual(binder.compass_g31_readiness_gate_bps.__code__.co_names, ())
        self.assertEqual(binder.compass_g31_cyclic5_readiness_bps.__code__.co_names, ())

        for fn in (binder.compass_g31_readiness_gate_bps, binder.compass_g31_cyclic5_readiness_bps):
            self.assertEqual(fn(True, 100, 100, 100, 100), -30000)
            self.assertEqual(fn(False, 100, 100, 100, 100), -30000)
            self.assertEqual(fn(80.0, 100, 100, 100, 100), -29000)  # type: ignore[arg-type]
            self.assertEqual(fn(101, 100, 100, 100, 100), -29000)
            self.assertEqual(fn(-1, 100, 100, 100, 100), -29000)
            self.assertEqual(fn(59, 100, 100, 100, 100), -26000)
            self.assertEqual(fn(60, 60, 60, 60, 60), 11400)
            self.assertEqual(fn(100, 100, 100, 100, 100), 39000)

        g00 = binder.compass_g31_cyclic5_readiness_bps(80, 70, 70, 80, 80)
        g10 = binder.compass_g31_cyclic5_readiness_bps(80, 90, 70, 80, 80)
        g01 = binder.compass_g31_cyclic5_readiness_bps(80, 70, 90, 80, 80)
        g11 = binder.compass_g31_cyclic5_readiness_bps(80, 90, 90, 80, 80)
        self.assertGreater(g11 - g10 - g01 + g00, 0)

    def test_04_clean_audit_4leaf_merkle_receipt_and_cone_pruning(self) -> None:
        bundle = binder.bind_compass_g31_sarif_and_jcs_receipt(
            binder.DEFAULT_CLEAN_LEAN_SOURCE,
            artifact_uri="formal/CleanSpec.lean",
            target_theorems=["AlpLab.CompassG31.thm_compass_clean"],
        )
        self.assertEqual(bundle["verdict"], "ACCEPT")
        self.assertTrue(bundle["passed"])
        self.assertEqual(bundle["gate_bps"], 39000)
        self.assertEqual(bundle["cyclic5_bps"], 39000)
        self.assertEqual(bundle["finding_count"], 0)
        self.assertIn("AlpLab.CompassG31.thm_compass_clean", bundle["compass_cone"]["review_cone_nodes"])
        self.assertIn("AlpLab.CompassG31.helper_unused", bundle["compass_cone"]["pruned_nodes"])

        receipt = bundle["rfc6962_jcs_receipt"]
        self.assertEqual(receipt["tree_size"], 4)
        self.assertEqual(len(receipt["inclusion_proofs"]), 4)
        self.assertTrue(binder.verify_compass_g31_jcs_receipt(receipt))

        tampered_leaf = copy.deepcopy(receipt)
        tampered_leaf["leaf_payloads"]["verdict"]["gate_bps"] = 38999
        self.assertFalse(binder.verify_compass_g31_jcs_receipt(tampered_leaf))

        tampered_path = copy.deepcopy(receipt)
        tampered_path["inclusion_proofs"][2]["audit_path"][0] = "0" * 64
        self.assertFalse(binder.verify_compass_g31_jcs_receipt(tampered_path))

        tampered_cons = copy.deepcopy(receipt)
        tampered_cons["consistency_proof_2_to_4"]["old_root"] = "f" * 64
        self.assertFalse(binder.verify_compass_g31_jcs_receipt(tampered_cons))

    def test_05_adversarial_lean_and_empty_stub_diversity_collapse_sarif(self) -> None:
        lean_adv = (
            "/- outer /- nested unclosed comment\n"
            "namespace Bad\n"
            "end Mismatch\n"
        )
        unclosed_bundle = binder.bind_compass_g31_sarif_and_jcs_receipt(lean_adv)
        self.assertEqual(unclosed_bundle["verdict"], "REJECT")
        self.assertGreaterEqual(unclosed_bundle["finding_count"], 1)
        self.assertTrue(binder.verify_compass_g31_jcs_receipt(unclosed_bundle["rfc6962_jcs_receipt"]))

        stub_cands = [
            "def f(x):\n    return x + 1\n",
            "pass\n",
            "def empty_stub():\n    '''docstring only'''\n    pass\n",
            "pass\n",
        ]
        adv_bundle = binder.bind_compass_g31_sarif_and_jcs_receipt(
            binder.DEFAULT_ADVERSARIAL_LEAN_SOURCE,
            artifact_uri="formal/AdversarialSpec.lean",
            candidates=stub_cands,
        )
        self.assertEqual(adv_bundle["verdict"], "REJECT")
        self.assertEqual(adv_bundle["gate_bps"], -26000)
        self.assertEqual(adv_bundle["diversity"]["zero_norm_count"], 3)
        self.assertFalse(adv_bundle["diversity"]["passes_diversity_gate"])
        sarif_ids = {f["sarif_rule_id"] for f in adv_bundle["findings"]}
        self.assertIn("PG-G31-001", sarif_ids)
        self.assertIn("PG-G31-003", sarif_ids)
        self.assertIn("PG-G31-005", sarif_ids)
        self.assertIn("PG-G31-013", sarif_ids)

        sarif_doc = adv_bundle["sarif"]
        self.assertEqual(sarif_doc["version"], "2.1.0")
        run0 = sarif_doc["runs"][0]
        self.assertEqual(run0["columnKind"], "utf16CodeUnits")
        self.assertEqual(len(run0["tool"]["driver"]["rules"]), 13)
        for res in run0["results"]:
            fp = res["partialFingerprints"]["primaryLocationLineHash"]
            self.assertTrue(fp.endswith(":1"))
            self.assertEqual(len(fp), 18)

    def test_06_extended_semantic_guards_dup_unsafe_vacuous_and_div0(self) -> None:
        lean_multi = (
            "namespace Multi\n"
            "unsafe def bad_u : Nat := 0\n"
            "theorem dup_t : 1 = 1 := rfl\n"
            "theorem dup_t : 1 = 1 := rfl\n"
            "theorem vac_goal : True := trivial\n"
            "theorem vac_hyp (h : False) : 1 = 2 := False.elim h\n"
            "def div_zero (x : Nat) : Nat := x / 0\n"
            "end Multi\n"
        )
        res = binder.bind_compass_g31_sarif_and_jcs_receipt(lean_multi)
        self.assertEqual(res["verdict"], "REJECT")
        found_sarif_ids = {f["sarif_rule_id"] for f in res["findings"]}
        self.assertIn("PG-G31-002", found_sarif_ids)
        self.assertIn("PG-G31-004", found_sarif_ids)
        self.assertIn("PG-G31-006", found_sarif_ids)
        self.assertIn("PG-G31-007", found_sarif_ids)
        self.assertIn("PG-G31-010", found_sarif_ids)

    def test_07_primary_location_line_hash_invariant_under_line_shift(self) -> None:
        src_v1 = "axiom bad_ax : False\n"
        src_v2 = "-- header comment\n\naxiom bad_ax : False\n"
        h1 = binder.compute_primary_location_line_hash(src_v1, 1, "PG-G31-003")
        h2 = binder.compute_primary_location_line_hash(src_v2, 3, "PG-G31-003")
        self.assertEqual(h1, h2)

    def test_08_uri_confinement_blocks_traversal_and_encoded_chr36(self) -> None:
        self.assertEqual(
            binder.sanitize_sarif_artifact_uri("formal\\sub/./Spec.lean"),
            "formal/sub/Spec.lean",
        )
        for bad_uri in (
            "/etc/passwd",
            "../secret.lean",
            "formal/%2e%2e/secret.lean",
            "https://example.com/Spec.lean",
            "formal/price_%24_leak.lean",
            "formal/double_%2524_leak.lean",
        ):
            with self.assertRaises(ValueError):
                binder.sanitize_sarif_artifact_uri(bad_uri)

    def test_09_asgi_30_endpoints_chunked_streaming_and_protocol_guards(self) -> None:
        async def _scenario() -> None:
            life_events: List[Mapping[str, Any]] = []
            life_in = [
                {"type": "lifespan.startup"},
                {"type": "lifespan.shutdown"},
            ]

            async def life_recv() -> Mapping[str, Any]:
                return life_in.pop(0)

            async def life_send(m: Mapping[str, Any]) -> None:
                life_events.append(m)

            await binder.app({"type": "lifespan"}, life_recv, life_send)
            self.assertEqual(
                [m["type"] for m in life_events],
                ["lifespan.startup.complete", "lifespan.shutdown.complete"],
            )

            st_h, hdr_h, body_h = await _run_asgi_request(
                binder.app, method="GET", path="/v1/audit/compass-g31/health", headers=[], body_chunks=()
            )
            self.assertEqual(st_h, 200)
            self.assertEqual(hdr_h["x-proofgate-kural3-currency"], "USD")
            self.assertEqual(json.loads(body_h)["rule_count"], 13)

            st_r, _, body_r = await _run_asgi_request(
                binder.app, method="GET", path="/v1/audit/compass-g31/rules", headers=[], body_chunks=()
            )
            self.assertEqual(st_r, 200)
            self.assertEqual(json.loads(body_r)["count"], 13)

            req_bytes = json.dumps({"preset": "clean", "artifact_uri": "formal/ChunkedClean.lean"}).encode("utf-8")
            mid = len(req_bytes) // 2
            st_ok, hdr_ok, body_ok = await _run_asgi_request(
                binder.app,
                method="POST",
                path="/v1/audit/compass-g31",
                headers=[
                    (b"content-type", b"application/json; charset=utf-8"),
                    (b"content-length", str(len(req_bytes)).encode("latin-1")),
                ],
                body_chunks=(req_bytes[:mid], req_bytes[mid:]),
            )
            self.assertEqual(st_ok, 200)
            self.assertEqual(body_ok.count(36), 0)
            parsed_ok = json.loads(body_ok)
            self.assertEqual(parsed_ok["verdict"], "ACCEPT")
            self.assertEqual(hdr_ok["x-proofgate-merkle-root"], parsed_ok["rfc6962_jcs_receipt"]["merkle_root"])
            self.assertTrue(binder.verify_compass_g31_jcs_receipt(parsed_ok["rfc6962_jcs_receipt"]))

            adv_req = json.dumps({"preset": "adversarial"}).encode("utf-8")
            st_s422, hdr_s422, body_s422 = await _run_asgi_request(
                binder.app,
                method="POST",
                path="/v1/audit/compass-g31/sarif",
                body_chunks=(adv_req,),
            )
            self.assertEqual(st_s422, 422)
            self.assertTrue(hdr_s422["content-type"].startswith("application/sarif+json"))
            sarif_parsed = json.loads(body_s422)
            self.assertEqual(sarif_parsed["version"], "2.1.0")
            self.assertGreaterEqual(len(sarif_parsed["runs"][0]["results"]), 2)

            st_s200, _, _ = await _run_asgi_request(
                binder.app,
                method="POST",
                path="/v1/audit/compass-g31/sarif",
                query_string=b"fail_on_findings=false",
                body_chunks=(adv_req,),
            )
            self.assertEqual(st_s200, 200)

            st_405, _, _ = await _run_asgi_request(binder.app, method="GET", path="/v1/audit/compass-g31", headers=[])
            self.assertEqual(st_405, 405)

            st_415, _, _ = await _run_asgi_request(
                binder.app,
                method="POST",
                path="/v1/audit/compass-g31",
                headers=[(b"content-type", b"text/plain")],
                body_chunks=(b"{}",),
            )
            self.assertEqual(st_415, 415)

            st_413, _, _ = await _run_asgi_request(
                binder.app,
                method="POST",
                path="/v1/audit/compass-g31",
                body_chunks=(b"x" * (binder.MAX_HTTP_BODY_BYTES + 10),),
            )
            self.assertEqual(st_413, 413)

            st_400_nan, _, _ = await _run_asgi_request(
                binder.app,
                method="POST",
                path="/v1/audit/compass-g31",
                body_chunks=(b'{"preset":"clean","min_vs2":NaN}',),
            )
            self.assertEqual(st_400_nan, 400)

            st_400_dup, _, _ = await _run_asgi_request(
                binder.app,
                method="POST",
                path="/v1/audit/compass-g31",
                headers=[
                    (b"content-type", b"application/json"),
                    (b"content-length", b"2"),
                    (b"content-length", b"2"),
                ],
                body_chunks=(b"{}",),
            )
            self.assertEqual(st_400_dup, 400)

            st_400_mismatch, _, _ = await _run_asgi_request(
                binder.app,
                method="POST",
                path="/v1/audit/compass-g31",
                headers=[
                    (b"content-type", b"application/json"),
                    (b"content-length", b"99"),
                ],
                body_chunks=(b"{}",),
            )
            self.assertEqual(st_400_mismatch, 400)

            st_422_uri, _, body_422_uri = await _run_asgi_request(
                binder.app,
                method="POST",
                path="/v1/audit/compass-g31",
                query_string=b"tag=%2524",
                body_chunks=(req_bytes,),
            )
            self.assertEqual(st_422_uri, 422)
            self.assertEqual(json.loads(body_422_uri)["code"], "REJECT_KURAL3_CHR36_URI")

            escaped_chr36_body = b'{"lean_source":"theorem t : True := trivial -- \\u0024"}'
            st_422_esc, _, body_422_esc = await _run_asgi_request(
                binder.app,
                method="POST",
                path="/v1/audit/compass-g31",
                body_chunks=(escaped_chr36_body,),
            )
            self.assertEqual(st_422_esc, 422)
            self.assertEqual(json.loads(body_422_esc)["code"], "REJECT_KURAL3_CHR36_JSON_ESCAPE")

            st_404, _, _ = await _run_asgi_request(
                binder.app, method="GET", path="/v1/audit/unknown-route", headers=[]
            )
            self.assertEqual(st_404, 404)

        asyncio.run(_scenario())

    def test_10_cli_sarif_and_receipt_output_files(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            sarif_p = tdir / "compass_g31.sarif"
            rec_p = tdir / "compass_g31.receipt.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_ok = binder.run_cli(
                    [
                        "--preset",
                        "clean",
                        "--sarif-out",
                        str(sarif_p),
                        "--receipt-out",
                        str(rec_p),
                    ]
                )
                rc_fail = binder.run_cli(["--preset", "adversarial"])
                rc_nofail = binder.run_cli(["--preset", "adversarial", "--no-fail-on-findings"])
            self.assertEqual(rc_ok, 0)
            self.assertEqual(rc_fail, 1)
            self.assertEqual(rc_nofail, 0)
            self.assertEqual(buf.getvalue().encode("utf-8").count(36), 0)
            self.assertEqual(sarif_p.read_bytes().count(36), 0)
            self.assertEqual(rec_p.read_bytes().count(36), 0)
            rec_loaded = json.loads(rec_p.read_text(encoding="utf-8"))
            self.assertTrue(binder.verify_compass_g31_jcs_receipt(rec_loaded))


if __name__ == "__main__":
    unittest.main(verbosity=2)
