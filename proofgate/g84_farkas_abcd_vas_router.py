# SPDX-License-Identifier: MIT
"""ProofGate Cloud Run /v2/audit/g84-farkas-abcd-vas FastAPI Router & SARIF v2.1.0 Gate.

Wires vitrin/proofgate_g84_crosscheck_farkas_abcd_vas_gate.py (CrossCheck I integer
Farkas/tropical verification + AbCD confidence-weighted equivalence debate +
leave-one-out VAS_2) to a fail-closed Cloud Run HTTP handler, FastAPI APIRouter,
and pure-stdlib ASGI 3.0 entrypoint.

Hardened in FLEX-202611291224-ED27BA (KONU-3-LEAN4-META-DENETIM):
- G84-CM-D1: Exact 5-rule catalog parity between /rules and SARIF v2.1.0 driver.
- G84-CM-D5: RFC 8259 duplicate JSON key rejection, KURAL-3 zero-chr(36) URI/body
  enforcement, Content-Type media-type gate, and 512 KiB limit across all POST routes.
"""
from __future__ import annotations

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
from urllib.parse import parse_qs, unquote, urlsplit

# Ensure vitrin/ or container /app is importable from repo root, package, or Cloud Run
_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parent
for _cand_dir in (_REPO_ROOT / "vitrin", _REPO_ROOT, _THIS_DIR):
    if _cand_dir.is_dir() and str(_cand_dir) not in sys.path:
        sys.path.insert(0, str(_cand_dir))

from proofgate_g84_crosscheck_farkas_abcd_vas_gate import (  # type: ignore[import-not-found]
    DEFAULT_MAX_SYBIL_RATIO,
    DEFAULT_MIN_CONFIDENCE_MARGIN,
    DEFAULT_VENDI_FLOOR,
    SCHEMA_VERSION as G84_SCHEMA_VERSION,
    DebateSubmission,
    FarkasCostCertificate,
    FarkasTransition,
    G84AuditReport,
    TropicalBranchSpec,
    audit_g84_crosscheck_abcd_vas_pool,
    build_g84_sarif_v210,
    run_g84_benchmark,
)

G84_ROUTER_VERSION = "1.2.0"
G84_BASE_PATH = "/v2/audit/g84-farkas-abcd-vas"
G84_MAX_BODY_BYTES = 524_288  # 512 KiB fail-closed cap
G84_MAX_SUBMISSIONS = 64

G84_ENDPOINTS: Tuple[str, ...] = (
    G84_BASE_PATH,
    f"{G84_BASE_PATH}/sarif",
    f"{G84_BASE_PATH}/health",
    f"{G84_BASE_PATH}/rules",
    f"{G84_BASE_PATH}/benchmark",
)

G84_RULE_CATALOG: Tuple[Dict[str, str], ...] = (
    {
        "id": "PG-G84-FARKAS-CERT-INVALID",
        "level": "error",
        "summary": "CrossCheck I integer-only Farkas cost certificate failed soundness check.",
    },
    {
        "id": "PG-G84-TROPICAL-ENVELOPE-VIOLATION",
        "level": "error",
        "summary": "Tropical (max,+) cost envelope understated a branch or AST lower bound.",
    },
    {
        "id": "PG-G84-HOMOGENEOUS-SYBIL-COLLUSION",
        "level": "error",
        "summary": "Homogeneous committee submitted alpha-renamed Sybil clones to inflate vote.",
    },
    {
        "id": "PG-G84-LOW-VENDI",
        "level": "error",
        "summary": "Order-2 Vendi score fell below KONU-4 floor.",
    },
    {
        "id": "PG-G84-LOW-CONFIDENCE-DISAGREEMENT",
        "level": "warning",
        "summary": "AbCD confidence-weighted margin fell below threshold.",
    },
)


class G84RequestError(ValueError):
    """Raised on fail-closed request validation failure."""

    def __init__(self, message: str, status_code: int = 400) -> None:
        super().__init__(message)
        self.status_code = status_code


def assert_kural3_zero_chr36(text: str) -> None:
    """Enforce KURAL-3 zero ASCII-36 invariant across serialized outputs."""
    if text.encode("utf-8", errors="replace").count(36) != 0:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte in output")


def _has_uri_chr36(url_or_path: str) -> bool:
    dec = unquote(url_or_path or "")
    return (
        (url_or_path or "").encode("utf-8", errors="replace").count(36) != 0
        or dec.encode("utf-8", errors="replace").count(36) != 0
    )


def canonical_json_bytes_g84(payload: Any) -> bytes:
    """Deterministic UTF-8 JSON serialization rejecting NaN/Infinity and ASCII-36."""
    txt = json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    )
    assert_kural3_zero_chr36(txt)
    return txt.encode("utf-8")


def _reject_duplicate_json_keys(pairs: Sequence[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise G84RequestError(f"Duplicate JSON key rejected: {k!r}", status_code=400)
        out[k] = v
    return out


def _require_strict_int(val: Any, field: str) -> int:
    if type(val) is not int:
        raise G84RequestError(f"Field '{field}' must be a strict integer (got {type(val).__name__}).")
    return val


def _require_finite_number(val: Any, field: str) -> float:
    if type(val) not in (int, float):
        raise G84RequestError(f"Field '{field}' must be a finite number (got {type(val).__name__}).")
    fval = float(val)
    if not math.isfinite(fval):
        raise G84RequestError(f"Field '{field}' must be finite (got {val!r}).")
    return fval


def _require_nonempty_str(val: Any, field: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise G84RequestError(f"Field '{field}' must be a non-empty string.")
    return val


def _require_int_tuple(val: Any, field: str) -> Tuple[int, ...]:
    if not isinstance(val, list):
        raise G84RequestError(f"Field '{field}' must be a list of strict integers.")
    return tuple(_require_strict_int(item, f"{field}[{idx}]") for idx, item in enumerate(val))


def _parse_farkas_cert(raw: Any, prefix: str) -> FarkasCostCertificate:
    if not isinstance(raw, dict):
        raise G84RequestError(f"{prefix} must be a JSON object.")
    cert_id = _require_nonempty_str(raw.get("cert_id"), f"{prefix}.cert_id")
    initial_bound = _require_strict_int(raw.get("initial_bound"), f"{prefix}.initial_bound")
    potential_init = _require_strict_int(raw.get("potential_init"), f"{prefix}.potential_init")

    raw_transitions = raw.get("transitions", [])
    if not isinstance(raw_transitions, list):
        raise G84RequestError(f"{prefix}.transitions must be a list.")
    transitions: List[FarkasTransition] = []
    for idx, tr in enumerate(raw_transitions):
        tp = f"{prefix}.transitions[{idx}]"
        if not isinstance(tr, dict):
            raise G84RequestError(f"{tp} must be a JSON object.")
        transitions.append(
            FarkasTransition(
                name=_require_nonempty_str(tr.get("name"), f"{tp}.name"),
                phi_before=_require_strict_int(tr.get("phi_before"), f"{tp}.phi_before"),
                phi_after=_require_strict_int(tr.get("phi_after"), f"{tp}.phi_after"),
                step_cost=_require_strict_int(tr.get("step_cost"), f"{tp}.step_cost"),
                farkas_multipliers=_require_int_tuple(
                    tr.get("farkas_multipliers"), f"{tp}.farkas_multipliers"
                ),
                guard_slacks=_require_int_tuple(tr.get("guard_slacks"), f"{tp}.guard_slacks"),
            )
        )

    raw_branches = raw.get("tropical_branches", [])
    if not isinstance(raw_branches, list):
        raise G84RequestError(f"{prefix}.tropical_branches must be a list.")
    branches: List[TropicalBranchSpec] = []
    for idx, br in enumerate(raw_branches):
        bp = f"{prefix}.tropical_branches[{idx}]"
        if not isinstance(br, dict):
            raise G84RequestError(f"{bp} must be a JSON object.")
        branches.append(
            TropicalBranchSpec(
                branch_id=_require_nonempty_str(br.get("branch_id"), f"{bp}.branch_id"),
                arm_costs=_require_int_tuple(br.get("arm_costs"), f"{bp}.arm_costs"),
                claimed_envelope=_require_strict_int(
                    br.get("claimed_envelope"), f"{bp}.claimed_envelope"
                ),
            )
        )

    return FarkasCostCertificate(
        cert_id=cert_id,
        initial_bound=initial_bound,
        potential_init=potential_init,
        transitions=tuple(transitions),
        tropical_branches=tuple(branches),
    )


def _check_optional_json_content_type(headers: Mapping[str, str]) -> None:
    ct_val: Optional[str] = None
    for k, v in headers.items():
        if k.lower() == "content-type":
            ct_val = v
            break
    if ct_val is None or not ct_val.strip():
        return
    media = ct_val.split(";", 1)[0].strip().lower()
    if media != "application/json" and not (media.startswith("application/") and media.endswith("+json")):
        raise G84RequestError(
            "Unsupported Media Type: expected application/json", status_code=415
        )


def parse_g84_audit_request(raw_body: bytes) -> Dict[str, Any]:
    """Parse and strictly validate a G84 audit JSON payload."""
    if len(raw_body) > G84_MAX_BODY_BYTES:
        raise G84RequestError(
            f"Request body exceeds {G84_MAX_BODY_BYTES} byte limit.", status_code=413
        )
    if raw_body.count(36) != 0:
        raise G84RequestError(
            "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.", status_code=422
        )
    try:
        text = raw_body.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise G84RequestError(f"Request body is not valid UTF-8: {exc}") from exc

    def _reject_constant(token: str) -> Any:
        raise G84RequestError(f"Non-finite JSON constant rejected: {token}")

    try:
        obj = json.loads(
            text,
            parse_constant=_reject_constant,
            object_pairs_hook=_reject_duplicate_json_keys,
        )
    except G84RequestError:
        raise
    except json.JSONDecodeError as exc:
        raise G84RequestError(f"Malformed JSON body: {exc}") from exc

    if not isinstance(obj, dict):
        raise G84RequestError("Top-level JSON payload must be an object.")

    raw_subs = obj.get("submissions")
    if not isinstance(raw_subs, list) or len(raw_subs) == 0:
        raise G84RequestError("Field 'submissions' must be a non-empty list.")
    if len(raw_subs) > G84_MAX_SUBMISSIONS:
        raise G84RequestError(
            f"Too many submissions ({len(raw_subs)} > {G84_MAX_SUBMISSIONS})."
        )

    submissions: List[DebateSubmission] = []
    for idx, item in enumerate(raw_subs):
        sp = f"submissions[{idx}]"
        if not isinstance(item, dict):
            raise G84RequestError(f"{sp} must be a JSON object.")
        conf = _require_finite_number(item.get("confidence"), f"{sp}.confidence")
        if conf < 0.0 or conf > 1.0:
            raise G84RequestError(f"{sp}.confidence must be in [0.0, 1.0] (got {conf}).")
        source = item.get("source")
        if not isinstance(source, str):
            raise G84RequestError(f"{sp}.source must be a string.")
        submissions.append(
            DebateSubmission(
                submission_id=_require_nonempty_str(item.get("submission_id"), f"{sp}.submission_id"),
                family_id=_require_nonempty_str(item.get("family_id"), f"{sp}.family_id"),
                answer_key=_require_nonempty_str(item.get("answer_key"), f"{sp}.answer_key"),
                confidence=conf,
                source=source,
                cost_cert=_parse_farkas_cert(item.get("cost_cert"), f"{sp}.cost_cert"),
            )
        )

    vendi_floor = _require_finite_number(
        obj.get("vendi_floor", DEFAULT_VENDI_FLOOR), "vendi_floor"
    )
    if vendi_floor < 0.0:
        raise G84RequestError("Field 'vendi_floor' must be >= 0.0.")

    max_sybil_ratio = _require_finite_number(
        obj.get("max_sybil_ratio", DEFAULT_MAX_SYBIL_RATIO), "max_sybil_ratio"
    )
    if max_sybil_ratio < 0.0 or max_sybil_ratio > 1.0:
        raise G84RequestError("Field 'max_sybil_ratio' must be in [0.0, 1.0].")

    min_confidence_margin = _require_finite_number(
        obj.get("min_confidence_margin", DEFAULT_MIN_CONFIDENCE_MARGIN),
        "min_confidence_margin",
    )
    if min_confidence_margin < 0.0 or min_confidence_margin > 1.0:
        raise G84RequestError("Field 'min_confidence_margin' must be in [0.0, 1.0].")

    artifact_uri = obj.get("artifact_uri", "pool://g84")
    if not isinstance(artifact_uri, str) or not artifact_uri.strip():
        raise G84RequestError("Field 'artifact_uri' must be a non-empty string.")

    include_sarif = obj.get("include_sarif", False)
    if type(include_sarif) is not bool:
        raise G84RequestError("Field 'include_sarif' must be a boolean.")

    return {
        "submissions": submissions,
        "vendi_floor": vendi_floor,
        "max_sybil_ratio": max_sybil_ratio,
        "min_confidence_margin": min_confidence_margin,
        "artifact_uri": artifact_uri,
        "include_sarif": include_sarif,
    }


def build_g84_health_payload() -> Dict[str, Any]:
    return {
        "status": "ok",
        "service": "proofgate-live",
        "gate": "G84-CrossCheckI-Farkas-AbCD-VAS2",
        "router_version": G84_ROUTER_VERSION,
        "schema_version": G84_SCHEMA_VERSION,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
        "endpoints": list(G84_ENDPOINTS),
        "rule_count": len(G84_RULE_CATALOG),
    }


def build_g84_rules_payload() -> Dict[str, Any]:
    return {
        "schema_version": G84_SCHEMA_VERSION,
        "router_version": G84_ROUTER_VERSION,
        "sarif_version": "2.1.0",
        "rule_count": len(G84_RULE_CATALOG),
        "rules": [dict(r) for r in G84_RULE_CATALOG],
    }


def _json_headers(content_type: str = "application/json; charset=utf-8") -> Dict[str, str]:
    return {
        "Content-Type": content_type,
        "X-ProofGate-Gate": "G84",
        "X-ProofGate-Schema": G84_SCHEMA_VERSION,
        "Cache-Control": "no-store",
    }


def handle_g84_farkas_abcd_vas_http(
    method: str,
    url_or_path: str,
    headers: Mapping[str, str],
    raw_body: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Cloud Run / ASGI HTTP handler for /v2/audit/g84-farkas-abcd-vas*."""
    if _has_uri_chr36(url_or_path):
        return (
            422,
            _json_headers(),
            canonical_json_bytes_g84(
                {
                    "error": "KURAL-3 violation: forbidden ASCII-36 byte in URI; write USD only.",
                    "gate": "G84",
                    "verdict": "REJECT",
                }
            ),
        )
    verb = (method or "").upper()
    parsed_url = urlsplit(url_or_path or "")
    path = parsed_url.path.rstrip("/") or "/"
    qs = parse_qs(parsed_url.query)
    want_sarif_qs = qs.get("format", [""])[0].lower() == "sarif"

    if path == f"{G84_BASE_PATH}/health":
        if verb != "GET":
            return 405, _json_headers(), canonical_json_bytes_g84({"error": "Method Not Allowed", "allowed": ["GET"]})
        return 200, _json_headers(), canonical_json_bytes_g84(build_g84_health_payload())

    if path == f"{G84_BASE_PATH}/rules":
        if verb != "GET":
            return 405, _json_headers(), canonical_json_bytes_g84({"error": "Method Not Allowed", "allowed": ["GET"]})
        return 200, _json_headers(), canonical_json_bytes_g84(build_g84_rules_payload())

    if path == f"{G84_BASE_PATH}/benchmark":
        if verb != "POST":
            return 405, _json_headers(), canonical_json_bytes_g84({"error": "Method Not Allowed", "allowed": ["POST"]})
        if len(raw_body) > G84_MAX_BODY_BYTES:
            return (
                413,
                _json_headers(),
                canonical_json_bytes_g84(
                    {
                        "error": f"Request body exceeds {G84_MAX_BODY_BYTES} byte limit.",
                        "gate": "G84",
                        "verdict": "ERROR",
                    }
                ),
            )
        if raw_body.count(36) != 0:
            return (
                422,
                _json_headers(),
                canonical_json_bytes_g84(
                    {
                        "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
                        "gate": "G84",
                        "verdict": "REJECT",
                    }
                ),
            )
        bench = run_g84_benchmark()
        body = canonical_json_bytes_g84(bench)
        return 200, _json_headers(), body

    if path in (G84_BASE_PATH, f"{G84_BASE_PATH}/sarif"):
        if verb != "POST":
            return 405, _json_headers(), canonical_json_bytes_g84({"error": "Method Not Allowed", "allowed": ["POST"]})
        try:
            _check_optional_json_content_type(headers)
            req = parse_g84_audit_request(raw_body)
        except G84RequestError as exc:
            return (
                exc.status_code,
                _json_headers(),
                canonical_json_bytes_g84({"error": str(exc), "gate": "G84", "verdict": "REJECT" if exc.status_code == 422 else "ERROR"}),
            )

        report: G84AuditReport = audit_g84_crosscheck_abcd_vas_pool(
            submissions=req["submissions"],
            vendi_floor=req["vendi_floor"],
            max_sybil_ratio=req["max_sybil_ratio"],
            min_confidence_margin=req["min_confidence_margin"],
        )
        sarif_doc = build_g84_sarif_v210(report, artifact_uri=req["artifact_uri"])
        http_status = 200 if report.verdict == "PASS" else 422

        if path == f"{G84_BASE_PATH}/sarif" or want_sarif_qs:
            return (
                http_status,
                _json_headers("application/sarif+json; charset=utf-8"),
                canonical_json_bytes_g84(sarif_doc),
            )

        rep_dict = report.to_dict()
        resp_obj: Dict[str, Any] = {
            "endpoint": G84_BASE_PATH,
            "router_version": G84_ROUTER_VERSION,
            "verdict": report.verdict,
            "report": rep_dict,
            "report_sha256": hashlib.sha256(canonical_json_bytes_g84(rep_dict)).hexdigest(),
        }
        if req["include_sarif"]:
            resp_obj["sarif"] = sarif_doc
        return http_status, _json_headers(), canonical_json_bytes_g84(resp_obj)

    return 404, _json_headers(), canonical_json_bytes_g84({"error": "Not Found", "path": path})


def build_g84_farkas_abcd_vas_fastapi_router() -> Any:
    """Build a FastAPI APIRouter mounted at /v2/audit/g84-farkas-abcd-vas."""
    from fastapi import APIRouter, Request, Response  # type: ignore[import-not-found]

    router = APIRouter(
        prefix=G84_BASE_PATH,
        tags=["ProofGate-G84-Farkas-AbCD-VAS"],
    )

    @router.get("/health")
    async def _health() -> Response:
        st, hdrs, body = handle_g84_farkas_abcd_vas_http("GET", f"{G84_BASE_PATH}/health", {}, b"")
        return Response(content=body, status_code=st, headers=hdrs)

    @router.get("/rules")
    async def _rules() -> Response:
        st, hdrs, body = handle_g84_farkas_abcd_vas_http("GET", f"{G84_BASE_PATH}/rules", {}, b"")
        return Response(content=body, status_code=st, headers=hdrs)

    @router.post("")
    async def _audit_root(request: Request) -> Response:
        raw = await request.body()
        st, hdrs, body = handle_g84_farkas_abcd_vas_http(
            "POST", str(request.url), dict(request.headers), raw
        )
        return Response(content=body, status_code=st, headers=hdrs)

    @router.post("/sarif")
    async def _audit_sarif(request: Request) -> Response:
        raw = await request.body()
        st, hdrs, body = handle_g84_farkas_abcd_vas_http(
            "POST", f"{G84_BASE_PATH}/sarif", dict(request.headers), raw
        )
        return Response(content=body, status_code=st, headers=hdrs)

    @router.post("/benchmark")
    async def _benchmark(request: Request) -> Response:
        raw = await request.body()
        st, hdrs, body = handle_g84_farkas_abcd_vas_http(
            "POST", f"{G84_BASE_PATH}/benchmark", dict(request.headers), raw
        )
        return Response(content=body, status_code=st, headers=hdrs)

    return router


async def g84_farkas_abcd_vas_asgi_app(
    scope: Mapping[str, Any],
    receive: Callable[[], Awaitable[Mapping[str, Any]]],
    send: Callable[[Mapping[str, Any]], Awaitable[None]],
) -> None:
    """Pure-stdlib ASGI 3.0 callable for Cloud Run / Uvicorn deployment."""
    if scope.get("type") != "http":
        return
    chunks: List[bytes] = []
    total = 0
    while True:
        event = await receive()
        chunk = event.get("body", b"")
        if chunk:
            total += len(chunk)
            if total > G84_MAX_BODY_BYTES + 1:
                chunks = [b"x" * (G84_MAX_BODY_BYTES + 1)]
                break
            chunks.append(chunk)
        if not event.get("more_body", False):
            break
    raw_body = b"".join(chunks)
    raw_headers = {
        k.decode("latin1"): v.decode("latin1")
        for k, v in scope.get("headers", ())
    }
    path = str(scope.get("path", "/"))
    qs_bytes = scope.get("query_string", b"")
    if qs_bytes:
        path = f"{path}?{qs_bytes.decode('latin1')}"
    st, hdrs, body = handle_g84_farkas_abcd_vas_http(
        str(scope.get("method", "GET")), path, raw_headers, raw_body
    )
    await send(
        {
            "type": "http.response.start",
            "status": st,
            "headers": [
                (k.lower().encode("latin1"), v.encode("latin1"))
                for k, v in hdrs.items()
            ],
        }
    )
    await send({"type": "http.response.body", "body": body, "more_body": False})
