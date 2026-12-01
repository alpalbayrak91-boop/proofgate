# SPDX-License-Identifier: MIT
"""ProofGate-Live /v2/decl-axiom-parity ASGI 3.0 + FastAPI SARIF Router (v4.0.0).

IS-AMAHOKA-94CC33 deliverable for KONU-4-ONCU-ARGE-VITRIN.
Wraps `proofgate.decl_axiom_parity_gate` (v4.0.0 Hardened, D1..D16, mirrored by
`formal/ProofGateDeclAxiomParitySoundness.lean` 24/24 Lean 4.36.0 0-sorry theorems)
as a zero-dependency ASGI 3.0 application and an optional FastAPI APIRouter.

Endpoints:
  - GET  /v2/health/decl-axiom-parity
  - POST /v2/decl-axiom-parity

Fail-closed on bool/negative/malformed inputs, path-traversal artifact_uri, and
oversized payloads. Zero external dependencies, zero chr(36) bytes (KURAL-3).
"""
from __future__ import annotations

import json
import re
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Tuple

from proofgate.decl_axiom_parity_gate import (
    MODULE_VERSION_DECL_AXIOM_PARITY,
    export_decl_axiom_parity_sarif_v210,
    live_chr36_scan,
    run_self_test,
    verify_proof_decl_axiom_parity,
)

ROUTER_VERSION = "1.0.0"
ENDPOINT_AUDIT = "/v2/decl-axiom-parity"
ENDPOINT_HEALTH = "/v2/health/decl-axiom-parity"
MAX_BODY_BYTES = 524288
DEFAULT_ARTIFACT_URI = "formal/ProofGateDeclAxiomParitySoundness.lean"
_SAFE_URI_RE = re.compile(r"\A[A-Za-z0-9._/-]{1,256}\Z")


def _is_strict_bool(val: Any) -> bool:
    return type(val) is bool


def _is_strict_pos_int(val: Any) -> bool:
    return type(val) is int and val > 0


def _validate_artifact_uri(uri: Any) -> Tuple[bool, str]:
    if not isinstance(uri, str) or not uri:
        return False, "artifact_uri must be a non-empty string"
    if uri.startswith("/") or "\\" in uri or ".." in uri.split("/"):
        return False, "artifact_uri must be a relative path without parent traversal"
    if not _SAFE_URI_RE.match(uri):
        return False, "artifact_uri contains disallowed characters"
    return True, uri


def evaluate_decl_axiom_parity_payload(
    payload: Mapping[str, Any],
) -> Tuple[int, Dict[str, Any]]:
    """Validate and execute a POST /v2/decl-axiom-parity request payload."""
    if not isinstance(payload, Mapping):
        return 400, {"error": "json_object_required"}

    lean_source = payload.get("lean_source")
    if not isinstance(lean_source, str) or not lean_source.strip():
        return 422, {"error": "lean_source must be a non-empty string"}

    print_axioms_stdout = payload.get("print_axioms_stdout")
    if not isinstance(print_axioms_stdout, str):
        return 422, {"error": "print_axioms_stdout must be a string"}

    expected_theorem_count = payload.get("expected_theorem_count")
    if not _is_strict_pos_int(expected_theorem_count):
        return 422, {
            "error": "expected_theorem_count must be a strict positive integer (non-bool)"
        }

    allow_classical = payload.get("allow_classical", True)
    strict_phantom_receipts = payload.get("strict_phantom_receipts", True)
    strict_duplicate_receipts = payload.get("strict_duplicate_receipts", True)
    for field_name, field_val in (
        ("allow_classical", allow_classical),
        ("strict_phantom_receipts", strict_phantom_receipts),
        ("strict_duplicate_receipts", strict_duplicate_receipts),
    ):
        if not _is_strict_bool(field_val):
            return 422, {"error": f"{field_name} must be a strict boolean"}

    artifact_uri_raw = payload.get("artifact_uri", DEFAULT_ARTIFACT_URI)
    uri_ok, uri_or_err = _validate_artifact_uri(artifact_uri_raw)
    if not uri_ok:
        return 422, {"error": uri_or_err}

    response_format = payload.get("response_format", "envelope")
    if response_format not in ("envelope", "sarif"):
        return 422, {"error": "response_format must be 'envelope' or 'sarif'"}

    audit_res = verify_proof_decl_axiom_parity(
        lean_source=lean_source,
        print_axioms_stdout=print_axioms_stdout,
        expected_theorem_count=expected_theorem_count,
        allow_classical=allow_classical,
        strict_phantom_receipts=strict_phantom_receipts,
        strict_duplicate_receipts=strict_duplicate_receipts,
    )
    sarif_doc = export_decl_axiom_parity_sarif_v210(
        audit_res,
        artifact_uri=uri_or_err,
    )
    result_dict = audit_res.to_dict()
    chr36_hits = live_chr36_scan(
        (
            json.dumps(result_dict, sort_keys=True),
            json.dumps(sarif_doc, sort_keys=True),
        )
    )
    if chr36_hits > 0:
        return 500, {"error": "kural3_chr36_violation", "chr36_count": chr36_hits}

    if response_format == "sarif":
        return 200, sarif_doc

    return 200, {
        "endpoint": ENDPOINT_AUDIT,
        "router_version": ROUTER_VERSION,
        "module_version": MODULE_VERSION_DECL_AXIOM_PARITY,
        "artifact_uri": uri_or_err,
        "result": result_dict,
        "sarif": sarif_doc,
        "chr36_count": chr36_hits,
    }


def build_health_payload() -> Dict[str, Any]:
    """Return deterministic health & self-test summary for /v2/health/decl-axiom-parity."""
    st = run_self_test()
    passed = st.get("status") == "PASS" and int(st.get("chr36_count", 0)) == 0
    return {
        "status": "ok" if passed else "degraded",
        "gate": "ProofGate.DeclAxiomParityGate",
        "endpoint": ENDPOINT_AUDIT,
        "router_version": ROUTER_VERSION,
        "module_version": MODULE_VERSION_DECL_AXIOM_PARITY,
        "self_test_passed": bool(passed),
        "self_test_checks": int(st.get("self_test_checks", 0)),
        "d1_to_d16_closed": bool(
            st.get("d1_to_d4_closed", False)
            and st.get("d5_to_d10_closed", False)
            and st.get("d11_to_d16_closed", False)
        ),
        "chr36_count": int(st.get("chr36_count", 0)),
    }


async def _read_body(receive: Callable[[], Awaitable[Dict[str, Any]]]) -> bytes:
    chunks: List[bytes] = []
    total = 0
    while True:
        event = await receive()
        body = event.get("body", b"")
        if body:
            total += len(body)
            if total > MAX_BODY_BYTES:
                raise OverflowError("payload_too_large")
            chunks.append(body)
        if not event.get("more_body", False):
            break
    return b"".join(chunks)


async def _send_json(
    send: Callable[[Dict[str, Any]], Awaitable[None]],
    status: int,
    data: Mapping[str, Any],
    *,
    content_type: bytes = b"application/json; charset=utf-8",
) -> None:
    raw = json.dumps(data, sort_keys=True, separators=(",", ":")).encode("utf-8")
    await send(
        {
            "type": "http.response.start",
            "status": status,
            "headers": [
                (b"content-type", content_type),
                (b"content-length", str(len(raw)).encode("ascii")),
                (b"x-proofgate-gate", b"DeclAxiomParity-v4.0.0"),
            ],
        }
    )
    await send({"type": "http.response.body", "body": raw, "more_body": False})


async def decl_axiom_parity_asgi_app(
    scope: Mapping[str, Any],
    receive: Callable[[], Awaitable[Dict[str, Any]]],
    send: Callable[[Dict[str, Any]], Awaitable[None]],
) -> None:
    """Pure ASGI 3.0 application serving /v2/health/decl-axiom-parity and /v2/decl-axiom-parity."""
    if scope.get("type") != "http":
        return
    method = str(scope.get("method", "GET")).upper()
    path = str(scope.get("path", "/"))

    if path == ENDPOINT_HEALTH:
        if method != "GET":
            await _send_json(send, 405, {"error": "method_not_allowed", "allowed": ["GET"]})
            return
        await _send_json(send, 200, build_health_payload())
        return

    if path == ENDPOINT_AUDIT:
        if method != "POST":
            await _send_json(send, 405, {"error": "method_not_allowed", "allowed": ["POST"]})
            return
        try:
            raw = await _read_body(receive)
        except OverflowError:
            await _send_json(send, 413, {"error": "payload_too_large", "max_bytes": MAX_BODY_BYTES})
            return
        try:
            payload = json.loads(raw.decode("utf-8"))
        except Exception:
            await _send_json(send, 400, {"error": "invalid_json"})
            return
        if not isinstance(payload, dict):
            await _send_json(send, 400, {"error": "json_object_required"})
            return
        status, data = evaluate_decl_axiom_parity_payload(payload)
        ct = (
            b"application/sarif+json; charset=utf-8"
            if status == 200 and payload.get("response_format") == "sarif"
            else b"application/json; charset=utf-8"
        )
        await _send_json(send, status, data, content_type=ct)
        return

    await _send_json(send, 404, {"error": "not_found", "path": path})


def build_fastapi_router() -> Optional[Any]:
    """Return a FastAPI APIRouter mounted at /v2 if fastapi is installed, else None."""
    try:
        from fastapi import APIRouter, HTTPException
    except ImportError:
        return None

    router = APIRouter(prefix="/v2", tags=["proofgate-decl-axiom-parity"])

    @router.get("/health/decl-axiom-parity")
    def health_decl_axiom_parity() -> Dict[str, Any]:
        return build_health_payload()

    @router.post("/decl-axiom-parity")
    def audit_decl_axiom_parity(payload: Dict[str, Any]) -> Dict[str, Any]:
        status, data = evaluate_decl_axiom_parity_payload(payload)
        if status != 200:
            raise HTTPException(status_code=status, detail=data)
        return data

    return router


def attach_to_fastapi_app(app: Any) -> bool:
    """Attach the /v2/decl-axiom-parity router to an existing FastAPI app."""
    router = build_fastapi_router()
    if router is None:
        return False
    app.include_router(router)
    return True
