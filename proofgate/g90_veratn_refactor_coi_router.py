# SPDX-License-Identifier: MIT
"""ProofGate Cloud Run /v1/audit/g90 ASGI 3.0 & Optional FastAPI Router.

Wires vitrin/proofgate_g90_veratn_refactor_coi_vendi_gate.py (VERA-TN trust-boundary
verification, RefactorPlatform AST-aware chunking, COI-Reachability numerator-preserving
cleanup, 6-ring zero-call pure-AST supermodular gate, and Schur-Hadamard PSD Vendi)
to a fail-closed HTTP handler, pure-stdlib ASGI 3.0 application, and optional FastAPI
APIRouter.

SPDX-License-Identifier: MIT
"""
from __future__ import annotations

from dataclasses import asdict
import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

try:
    from fastapi import Request, Response  # type: ignore[import-not-found]
except ImportError:  # pragma: no cover
    Request = Any  # type: ignore[assignment,misc]
    Response = Any  # type: ignore[assignment,misc]
from urllib.parse import urlsplit

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parent
_VITRIN_CANDIDATES = (
    _REPO_ROOT / "vitrin",
)
for _cand in _VITRIN_CANDIDATES:
    if _cand.is_dir() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))

from proofgate_g90_veratn_refactor_coi_vendi_gate import (  # type: ignore[import-not-found]
    FLOOR_THRESHOLD,
    GATE_VERSION,
    LOCK80_TARGET,
    SCORE_LOCK80,
    SCORE_MAX,
    SCORE_MIN,
    G90CertificationReport,
    audit_pure_ast_zero_call_ring,
    evaluate_g90_certification,
    run_canonical_benchmark,
)

G90_ROUTER_VERSION = "1.0.0"
G90_BASE_PATH = "/v1/audit/g90"
G90_MAX_BODY_BYTES = 524_288  # 512 KiB fail-closed cap
G90_MAX_POOL_SIZE = 64
G90_MAX_VECTOR_DIM = 128
G90_MAX_CHUNKS = 64
G90_MAX_UNREACHABLE_PROOFS = 256

G90_ENDPOINTS: Tuple[str, ...] = (
    G90_BASE_PATH,
    f"{G90_BASE_PATH}/sarif",
    f"{G90_BASE_PATH}/health",
    f"{G90_BASE_PATH}/rules",
    f"{G90_BASE_PATH}/benchmark",
)

G90_RULE_CATALOG: Tuple[Dict[str, str], ...] = (
    {
        "id": "PG-G90-VERATN-BOUNDARY",
        "ring": "r0",
        "level": "error",
        "summary": "VERA-TN (arXiv:2609.27386v1) trust-boundary violation: generated ranking code mutated trusted allocator or imported forbidden module.",
    },
    {
        "id": "PG-G90-REFACTOR-CHUNK",
        "ring": "r1",
        "level": "error",
        "summary": "RefactorPlatform (arXiv:2609.04898v2) AST-chunking or cross-file symbol propagation failure.",
    },
    {
        "id": "PG-G90-COI-NUMERATOR-INFLATION",
        "ring": "r2",
        "level": "error",
        "summary": "COI-Reachability (arXiv:2610.17449v1) numerator-preserving cleanup violation or unproved unreachable bin removal.",
    },
    {
        "id": "PG-G90-PURE-AST-CALL",
        "ring": "r3",
        "level": "error",
        "summary": "Pure-AST zero-call ring invariant violated (co_names must remain empty).",
    },
    {
        "id": "PG-G90-SCHUR-VENDI-PSD",
        "ring": "r4",
        "level": "error",
        "summary": "Schur-Hadamard PSD Vendi diversity fell below floor or kernel matrix lost positive semidefiniteness.",
    },
    {
        "id": "PG-G90-SARIF-URI-TRAVERSAL",
        "ring": "r5",
        "level": "error",
        "summary": "SARIF v2.1.0 artifact URI failed path-traversal or scheme safety check.",
    },
    {
        "id": "PG-G90-CERT-BLOCKED",
        "ring": "aggregate",
        "level": "error",
        "summary": "Aggregate 6-ring supermodular gate score fell below SCORE_MIN (7000 bps).",
    },
)


class G90RequestError(ValueError):
    """Raised on fail-closed HTTP request validation failure."""

    def __init__(self, message: str, status_code: int = 400, code: str = "BAD_REQUEST") -> None:
        super().__init__(message)
        self.status_code = status_code
        self.code = code


def canonical_json_bytes_g90(payload: Any) -> bytes:
    """Deterministic UTF-8 JSON serialization rejecting NaN and Infinity."""
    text = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return text.encode("utf-8")


def _require_strict_int(val: Any, field_name: str, *, allow_negative: bool = False) -> int:
    if type(val) is not int:
        raise G90RequestError(f"Field '{field_name}' must be a strict integer (bool rejected).", 400, "INVALID_INT")
    if not allow_negative and val < 0:
        raise G90RequestError(f"Field '{field_name}' must be non-negative.", 400, "NEGATIVE_INT")
    return val


def _require_str(val: Any, field_name: str, *, allow_empty: bool = False) -> str:
    if not isinstance(val, str):
        raise G90RequestError(f"Field '{field_name}' must be a string.", 400, "INVALID_STR")
    if not allow_empty and not val.strip():
        raise G90RequestError(f"Field '{field_name}' must be non-empty.", 400, "EMPTY_STR")
    return val


def _parse_feature_matrix(raw: Any, field_name: str) -> List[List[float]]:
    if not isinstance(raw, list) or not raw:
        raise G90RequestError(f"Field '{field_name}' must be a non-empty list of vectors.", 400, "INVALID_MATRIX")
    if len(raw) > G90_MAX_POOL_SIZE:
        raise G90RequestError(
            f"Field '{field_name}' exceeds max pool size ({G90_MAX_POOL_SIZE}).",
            400,
            "POOL_TOO_LARGE",
        )
    out: List[List[float]] = []
    expected_dim: Optional[int] = None
    for idx, row in enumerate(raw):
        if not isinstance(row, list) or not row:
            raise G90RequestError(f"Row {idx} of '{field_name}' must be a non-empty list.", 400, "INVALID_VECTOR")
        if len(row) > G90_MAX_VECTOR_DIM:
            raise G90RequestError(
                f"Row {idx} of '{field_name}' exceeds max dim ({G90_MAX_VECTOR_DIM}).",
                400,
                "DIM_TOO_LARGE",
            )
        if expected_dim is None:
            expected_dim = len(row)
        elif len(row) != expected_dim:
            raise G90RequestError(f"Row {idx} of '{field_name}' has inconsistent dimension.", 400, "DIM_MISMATCH")
        vec: List[float] = []
        for elem in row:
            if type(elem) not in (int, float):
                raise G90RequestError(
                    f"Element in '{field_name}[{idx}]' must be finite number (bool rejected).",
                    400,
                    "INVALID_FLOAT",
                )
            fval = float(elem)
            if not math.isfinite(fval):
                raise G90RequestError(f"Non-finite float in '{field_name}[{idx}]'.", 400, "NON_FINITE")
            vec.append(fval)
        out.append(vec)
    return out


def _parse_unreachable_proofs(raw: Any) -> Tuple[Tuple[str, bool], ...]:
    if not isinstance(raw, list):
        raise G90RequestError("Field 'unreachable_proofs' must be a list of [bin_id, proved] pairs.", 400, "INVALID_PROOFS")
    if len(raw) > G90_MAX_UNREACHABLE_PROOFS:
        raise G90RequestError(
            f"Field 'unreachable_proofs' exceeds cap ({G90_MAX_UNREACHABLE_PROOFS}).",
            400,
            "PROOFS_TOO_LARGE",
        )
    out: List[Tuple[str, bool]] = []
    for idx, item in enumerate(raw):
        if not isinstance(item, (list, tuple)) or len(item) != 2:
            raise G90RequestError(f"unreachable_proofs[{idx}] must be a 2-element pair.", 400, "INVALID_PROOF_PAIR")
        bin_id, proved = item[0], item[1]
        if not isinstance(bin_id, str) or not bin_id.strip():
            raise G90RequestError(f"unreachable_proofs[{idx}][0] must be a non-empty string.", 400, "INVALID_BIN_ID")
        if type(proved) is not bool:
            raise G90RequestError(f"unreachable_proofs[{idx}][1] must be a strict bool.", 400, "INVALID_PROVED_FLAG")
        out.append((bin_id, proved))
    return tuple(out)


def _parse_tie_break_latencies(raw: Any) -> Tuple[Tuple[int, int], ...]:
    if raw is None:
        return ((100, 4), (100, 7), (90, 2))
    if not isinstance(raw, list) or not raw:
        raise G90RequestError("Field 'tie_break_latencies' must be a non-empty list of [priority, latency] pairs.", 400, "INVALID_LATENCIES")
    out: List[Tuple[int, int]] = []
    for idx, item in enumerate(raw):
        if not isinstance(item, (list, tuple)) or len(item) != 2:
            raise G90RequestError(f"tie_break_latencies[{idx}] must be a 2-element pair.", 400, "INVALID_LATENCY_PAIR")
        p = _require_strict_int(item[0], f"tie_break_latencies[{idx}][0]", allow_negative=True)
        lat = _require_strict_int(item[1], f"tie_break_latencies[{idx}][1]", allow_negative=False)
        out.append((p, lat))
    return tuple(out)


def parse_g90_audit_request(body_bytes: bytes) -> Dict[str, Any]:
    """Fail-closed JSON parsing and strict schema validation for POST /v1/audit/g90."""
    if len(body_bytes) > G90_MAX_BODY_BYTES:
        raise G90RequestError(
            f"Request body {len(body_bytes)} bytes exceeds {G90_MAX_BODY_BYTES} byte cap.",
            413,
            "PAYLOAD_TOO_LARGE",
        )
    try:
        text = body_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise G90RequestError(f"Request body is not valid UTF-8: {exc}", 400, "INVALID_UTF8") from exc

    def _reject_constant(token: str) -> Any:
        raise G90RequestError(f"Non-standard JSON constant '{token}' is forbidden.", 400, "NON_FINITE_JSON")

    try:
        data = json.loads(text, parse_constant=_reject_constant)
    except G90RequestError:
        raise
    except json.JSONDecodeError as exc:
        raise G90RequestError(f"Malformed JSON payload: {exc.msg}", 400, "MALFORMED_JSON") from exc

    if not isinstance(data, dict):
        raise G90RequestError("JSON body must be an object.", 400, "ROOT_NOT_OBJECT")

    veratn_source = _require_str(data.get("veratn_source"), "veratn_source")

    raw_chunks = data.get("refactor_chunks")
    if not isinstance(raw_chunks, list) or not raw_chunks or len(raw_chunks) > G90_MAX_CHUNKS:
        raise G90RequestError(
            f"Field 'refactor_chunks' must be a non-empty list (<= {G90_MAX_CHUNKS}).",
            400,
            "INVALID_CHUNKS",
        )
    refactor_chunks = [_require_str(c, f"refactor_chunks[{i}]") for i, c in enumerate(raw_chunks)]

    renamed_symbols = data.get("renamed_symbols", {})
    if not isinstance(renamed_symbols, dict) or not all(
        isinstance(k, str) and isinstance(v, str) for k, v in renamed_symbols.items()
    ):
        raise G90RequestError("Field 'renamed_symbols' must be a string-to-string mapping.", 400, "INVALID_RENAMED_SYMBOLS")

    target_files = data.get("target_files", {})
    if not isinstance(target_files, dict) or not all(
        isinstance(k, str) and isinstance(v, str) for k, v in target_files.items()
    ):
        raise G90RequestError("Field 'target_files' must be a string-to-string mapping.", 400, "INVALID_TARGET_FILES")

    coi_target_expr = _require_str(data.get("coi_target_expr"), "coi_target_expr")
    hits_before = _require_strict_int(data.get("hits_before"), "hits_before")
    hits_after_cleanup = _require_strict_int(data.get("hits_after_cleanup"), "hits_after_cleanup")
    simulator_confirmed_added_hits = _require_strict_int(
        data.get("simulator_confirmed_added_hits"), "simulator_confirmed_added_hits"
    )
    raw_denom = _require_strict_int(data.get("raw_denom"), "raw_denom")
    unreachable_proofs = _parse_unreachable_proofs(data.get("unreachable_proofs", []))

    ast_feature_vectors = _parse_feature_matrix(data.get("ast_feature_vectors"), "ast_feature_vectors")
    coi_feature_vectors = _parse_feature_matrix(data.get("coi_feature_vectors"), "coi_feature_vectors")
    if len(ast_feature_vectors) != len(coi_feature_vectors):
        raise G90RequestError(
            "Fields 'ast_feature_vectors' and 'coi_feature_vectors' must have equal row counts.",
            400,
            "POOL_COUNT_MISMATCH",
        )

    sarif_artifact_uri = _require_str(
        data.get("sarif_artifact_uri", "vitrin/proofgate_g90_veratn_refactor_coi_vendi_gate.py"),
        "sarif_artifact_uri",
    )
    tie_break_latencies = _parse_tie_break_latencies(data.get("tie_break_latencies"))

    return {
        "veratn_source": veratn_source,
        "refactor_chunks": refactor_chunks,
        "renamed_symbols": renamed_symbols,
        "target_files": target_files,
        "coi_target_expr": coi_target_expr,
        "hits_before": hits_before,
        "hits_after_cleanup": hits_after_cleanup,
        "simulator_confirmed_added_hits": simulator_confirmed_added_hits,
        "raw_denom": raw_denom,
        "unreachable_proofs": unreachable_proofs,
        "ast_feature_vectors": ast_feature_vectors,
        "coi_feature_vectors": coi_feature_vectors,
        "sarif_artifact_uri": sarif_artifact_uri,
        "tie_break_latencies": tie_break_latencies,
    }


def report_to_response_dict(report: G90CertificationReport) -> Dict[str, Any]:
    """Convert G90CertificationReport into deterministic JSON-safe dict."""
    body = asdict(report)
    body["rings"] = list(report.rings)
    body["router_version"] = G90_ROUTER_VERSION
    body["thresholds"] = {
        "floor_threshold": FLOOR_THRESHOLD,
        "lock80_target": LOCK80_TARGET,
        "score_min_bps": SCORE_MIN,
        "score_lock80_bps": SCORE_LOCK80,
        "score_max_bps": SCORE_MAX,
    }
    return body


def _make_json_response(
    status_code: int,
    payload: Any,
    *,
    content_type: str = "application/json; charset=utf-8",
    extra_headers: Optional[Mapping[str, str]] = None,
) -> Tuple[int, Dict[str, str], bytes]:
    body = canonical_json_bytes_g90(payload)
    headers: Dict[str, str] = {
        "content-type": content_type,
        "content-length": str(len(body)),
        "x-proofgate-gate": GATE_VERSION,
        "x-proofgate-router": G90_ROUTER_VERSION,
        "cache-control": "no-store",
    }
    if extra_headers:
        for k, v in extra_headers.items():
            headers[k.lower()] = v
    return status_code, headers, body


def handle_g90_http_request(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Pure synchronous fail-closed HTTP handler for ProofGate G90 endpoints."""
    norm_method = method.upper().strip()
    path = urlsplit(raw_path).path.rstrip("/") or "/"
    lower_headers = {k.lower(): v for k, v in headers.items()}

    if path not in G90_ENDPOINTS:
        return _make_json_response(
            404,
            {"ok": False, "error": "NOT_FOUND", "message": f"Unknown route: {path}", "endpoints": list(G90_ENDPOINTS)},
        )

    if path == f"{G90_BASE_PATH}/health":
        if norm_method != "GET":
            return _make_json_response(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        r3_score, r3_meta = audit_pure_ast_zero_call_ring()
        return _make_json_response(
            200,
            {
                "ok": True,
                "status": "healthy",
                "gate_version": GATE_VERSION,
                "router_version": G90_ROUTER_VERSION,
                "pure_ast_r3_score": r3_score,
                "co_names_len": len(r3_meta["co_names"]),
                "endpoints": list(G90_ENDPOINTS),
            },
        )

    if path == f"{G90_BASE_PATH}/rules":
        if norm_method != "GET":
            return _make_json_response(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return _make_json_response(
            200,
            {
                "ok": True,
                "gate_version": GATE_VERSION,
                "router_version": G90_ROUTER_VERSION,
                "rule_count": len(G90_RULE_CATALOG),
                "rules": list(G90_RULE_CATALOG),
            },
        )

    if path == f"{G90_BASE_PATH}/benchmark":
        if norm_method != "GET":
            return _make_json_response(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        bench = run_canonical_benchmark()
        bench_sha = hashlib.sha256(canonical_json_bytes_g90(bench)).hexdigest()
        return _make_json_response(
            200,
            {"ok": True, "gate_version": GATE_VERSION, "benchmark_sha256": bench_sha, "benchmark": bench},
            extra_headers={"x-proofgate-receipt-sha256": bench_sha},
        )

    # POST-only audit endpoints: /v1/audit/g90 and /v1/audit/g90/sarif
    if norm_method != "POST":
        return _make_json_response(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})

    if len(body_bytes) > G90_MAX_BODY_BYTES:
        return _make_json_response(
            413,
            {
                "ok": False,
                "error": "PAYLOAD_TOO_LARGE",
                "message": f"Request body {len(body_bytes)} bytes exceeds {G90_MAX_BODY_BYTES} byte cap.",
            },
        )

    ctype = lower_headers.get("content-type", "").split(";", 1)[0].strip().lower()
    if ctype != "application/json":
        return _make_json_response(
            415,
            {
                "ok": False,
                "error": "UNSUPPORTED_MEDIA_TYPE",
                "message": "Content-Type must be application/json.",
            },
        )

    try:
        parsed = parse_g90_audit_request(body_bytes)
    except G90RequestError as exc:
        return _make_json_response(
            exc.status_code,
            {"ok": False, "error": exc.code, "message": str(exc)},
        )

    report = evaluate_g90_certification(**parsed)
    extra = {
        "x-proofgate-receipt-sha256": report.receipt_sha256,
        "x-proofgate-certified": "true" if report.certified else "false",
        "x-proofgate-score-bps": str(report.gate_score_bps),
    }
    if path == f"{G90_BASE_PATH}/sarif":
        return _make_json_response(
            200,
            report.sarif_payload,
            content_type="application/sarif+json; charset=utf-8",
            extra_headers=extra,
        )
    return _make_json_response(200, report_to_response_dict(report), extra_headers=extra)


async def g90_asgi_app(
    scope: Mapping[str, Any],
    receive: Callable[[], Awaitable[Mapping[str, Any]]],
    send: Callable[[Mapping[str, Any]], Awaitable[None]],
) -> None:
    """Zero-dependency ASGI 3.0 entrypoint for ProofGate G90 Cloud Run deployment."""
    if scope.get("type") != "http":
        return

    method = str(scope.get("method", "GET"))
    raw_path = str(scope.get("path", "/"))
    raw_headers = scope.get("headers", [])
    headers: Dict[str, str] = {}
    for k_bytes, v_bytes in raw_headers:
        k = k_bytes.decode("latin-1") if isinstance(k_bytes, (bytes, bytearray)) else str(k_bytes)
        v = v_bytes.decode("latin-1") if isinstance(v_bytes, (bytes, bytearray)) else str(v_bytes)
        headers[k.lower()] = v

    chunks: List[bytes] = []
    total = 0
    oversized = False
    while True:
        event = await receive()
        chunk = event.get("body", b"") or b""
        if isinstance(chunk, str):
            chunk = chunk.encode("utf-8")
        total += len(chunk)
        if total > G90_MAX_BODY_BYTES:
            oversized = True
            break
        chunks.append(chunk)
        if not event.get("more_body", False):
            break

    if oversized:
        status_code, resp_headers, resp_body = _make_json_response(
            413,
            {
                "ok": False,
                "error": "PAYLOAD_TOO_LARGE",
                "message": f"Streaming body exceeded {G90_MAX_BODY_BYTES} byte cap.",
            },
        )
    else:
        status_code, resp_headers, resp_body = handle_g90_http_request(
            method=method,
            raw_path=raw_path,
            headers=headers,
            body_bytes=b"".join(chunks),
        )

    asgi_headers = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in resp_headers.items()]
    await send({"type": "http.response.start", "status": status_code, "headers": asgi_headers})
    await send({"type": "http.response.body", "body": resp_body, "more_body": False})


def build_g90_fastapi_router() -> Any:
    """Optionally construct a FastAPI APIRouter when fastapi is installed."""
    try:
        from fastapi import APIRouter, Request, Response  # type: ignore[import-not-found]
    except ImportError as exc:
        raise RuntimeError("fastapi is not installed; use g90_asgi_app directly.") from exc

    router = APIRouter(prefix=G90_BASE_PATH, tags=["proofgate-g90"])

    async def _bridge(request: Request) -> Response:
        body = await request.body()
        status_code, resp_headers, resp_body = handle_g90_http_request(
            method=request.method,
            raw_path=request.url.path,
            headers=dict(request.headers),
            body_bytes=body,
        )
        ctype = resp_headers.pop("content-type", "application/json; charset=utf-8")
        resp_headers.pop("content-length", None)
        return Response(content=resp_body, status_code=status_code, headers=resp_headers, media_type=ctype)

    router.add_api_route("", _bridge, methods=["POST"])
    router.add_api_route("/sarif", _bridge, methods=["POST"])
    router.add_api_route("/health", _bridge, methods=["GET"])
    router.add_api_route("/rules", _bridge, methods=["GET"])
    router.add_api_route("/benchmark", _bridge, methods=["GET"])
    return router
