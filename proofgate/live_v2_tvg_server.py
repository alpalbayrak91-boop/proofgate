# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate Cloud Run /v2/tvg-audit & /v2/heat-vendi-audit Zero-Dependency HTTP Server & FastAPI Adapter.

Work Item: IS-AFSPORK-E311B3 | Package: SAAT-fsporkulubu9-202611281835 | Topic: KONU-4-ONCU-ARGE-VITRIN
Serves:
  - GET  /health, GET /healthz
  - GET  /v2/tvg-audit/health
  - POST /v2/tvg-audit, POST /v2/tvg-audit/sarif
  - GET  /v2/heat-vendi-audit/health
  - POST /v2/heat-vendi-audit, POST /v2/heat-vendi-audit/sarif

Guarantees:
  - 100% Python 3.11 stdlib runtime for slim Docker / Cloud Run scale-to-zero containers.
  - Lazy FastAPI APIRouter & FastAPI app builders when fastapi is installed.
  - Strict-CSP3 headers, 256 KB body limit, duplicate-key & non-finite JSON token rejection.
  - KURAL-3 compliant: zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from typing import Any, Dict, List, Mapping, Optional, Tuple
from urllib.parse import parse_qs, urlparse

from .tvg_v33_wl_eqnorm_qvs_gate import (
    PACKAGE_CODE_V33,
    TVG_V33_VERSION,
    WORK_ITEM_ID_V33,
    assert_kural3_zero_chr36,
    audit_heat_vendi_v33_standalone,
    audit_tvg_v33_bundle,
    export_heat_vendi_v33_sarif_v210,
    export_tvg_v33_sarif_v210,
)

MAX_HTTP_BODY_BYTES = 262_144
STRICT_CLOUDRUN_HEADERS: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Referrer-Policy": "no-referrer",
    "Cache-Control": "no-store",
}


def _reject_non_finite_constant(token: str) -> Any:
    raise ValueError(f"Non-standard JSON constant rejected: {token!r}")


def _strict_no_dup_object_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key rejected: {k!r}")
        out[k] = v
    return out


def _canonical_utf8_bytes(data: Mapping[str, Any]) -> bytes:
    rendered = json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36(rendered)
    return rendered.encode("utf-8")


def build_v2_tvg_health_payload() -> Dict[str, Any]:
    return {
        "status": "ok",
        "service": "proofgate-live",
        "tvg_version": TVG_V33_VERSION,
        "work_item_id": WORK_ITEM_ID_V33,
        "package_code": PACKAGE_CODE_V33,
        "endpoints": [
            "/health",
            "/healthz",
            "/v2/tvg-audit",
            "/v2/tvg-audit/sarif",
            "/v2/tvg-audit/health",
            "/v2/heat-vendi-audit",
            "/v2/heat-vendi-audit/sarif",
            "/v2/heat-vendi-audit/health",
        ],
        "fail_closed_psd_422": True,
        "fail_closed_skew_symmetry_422": True,
        "fail_closed_heat_spectrum_422": True,
        "wl_height": 3,
        "eqnorm_enabled": True,
        "trt_775e62b6_registry_manifest": True,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }


def handle_v2_tvg_cloudrun_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdrs = {**STRICT_CLOUDRUN_HEADERS, "Content-Type": "application/json; charset=utf-8"}
    sarif_hdrs = {**STRICT_CLOUDRUN_HEADERS, "Content-Type": "application/sarif+json; charset=utf-8"}

    if path in ("/health", "/healthz", "/v2/tvg-audit/health", "/v2/heat-vendi-audit/health"):
        if method.upper() != "GET":
            return 405, json_hdrs, _canonical_utf8_bytes({"error": "METHOD_NOT_ALLOWED", "verdict": "REJECT"})
        hp = build_v2_tvg_health_payload()
        hp["endpoint"] = path
        return 200, json_hdrs, _canonical_utf8_bytes(hp)

    if path not in (
        "/v2/tvg-audit",
        "/v2/tvg-audit/sarif",
        "/v2/heat-vendi-audit",
        "/v2/heat-vendi-audit/sarif",
    ):
        return 404, json_hdrs, _canonical_utf8_bytes({"error": "NOT_FOUND", "path": path})

    if method.upper() != "POST":
        return 405, json_hdrs, _canonical_utf8_bytes({"error": "METHOD_NOT_ALLOWED", "verdict": "REJECT"})

    if len(body_bytes) > MAX_HTTP_BODY_BYTES:
        return 413, json_hdrs, _canonical_utf8_bytes({"error": "CONTENT_TOO_LARGE", "verdict": "REJECT"})

    norm_hdrs = {k.lower(): v for k, v in headers.items()}
    ct = norm_hdrs.get("content-type", "").split(";", 1)[0].strip().lower()
    if body_bytes and ct != "application/json":
        return 415, json_hdrs, _canonical_utf8_bytes({"error": "UNSUPPORTED_MEDIA_TYPE", "verdict": "REJECT"})

    if not body_bytes or not body_bytes.strip():
        req_obj: Dict[str, Any] = {}
    else:
        try:
            decoded = body_bytes.decode("utf-8", errors="strict")
            if decoded.encode("utf-8").count(36) != 0:
                return 422, json_hdrs, _canonical_utf8_bytes({
                    "http_status": 422,
                    "verdict": "REJECT",
                    "primary_code": "REJECT_KURAL3_CHR36_422",
                    "error": "Request contains forbidden ASCII-36 byte; write USD only",
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                })
            parsed_json = json.loads(
                decoded,
                parse_constant=_reject_non_finite_constant,
                object_pairs_hook=_strict_no_dup_object_pairs,
            )
        except (UnicodeDecodeError, ValueError) as exc:
            msg = str(exc).replace(chr(36), "USD")
            return 400, json_hdrs, _canonical_utf8_bytes({
                "http_status": 400,
                "verdict": "REJECT",
                "primary_code": "BAD_JSON_OR_UTF8_400",
                "error": msg,
            })
        if not isinstance(parsed_json, dict):
            return 400, json_hdrs, _canonical_utf8_bytes({
                "http_status": 400,
                "verdict": "REJECT",
                "primary_code": "JSON_ROOT_NOT_OBJECT_400",
                "error": "Request JSON body must be an object",
            })
        req_obj = parsed_json

    want_sarif = (
        path.endswith("/sarif")
        or str(query.get("format", [req_obj.get("format", "json")])[0]).strip().lower() == "sarif"
    )

    if path.startswith("/v2/tvg-audit"):
        res = audit_tvg_v33_bundle(
            req_obj,
            non_psd_demo=bool(req_obj.get("non_psd_demo", False)) if isinstance(req_obj.get("non_psd_demo", False), bool) else False,
        )
        status = int(res.get("http_status", 200))
        if want_sarif:
            sarif_doc = res.get("sarif_v210") or export_tvg_v33_sarif_v210(res)
            return status, sarif_hdrs, _canonical_utf8_bytes(sarif_doc)
        return status, json_hdrs, _canonical_utf8_bytes(res)

    res_hv = audit_heat_vendi_v33_standalone(req_obj)
    status_hv = int(res_hv.get("http_status", 200))
    if want_sarif:
        sarif_hv = res_hv.get("sarif_v210") or export_heat_vendi_v33_sarif_v210(res_hv)
        return status_hv, sarif_hdrs, _canonical_utf8_bytes(sarif_hv)
    return status_hv, json_hdrs, _canonical_utf8_bytes(res_hv)


class ProofGateV2TvgHTTPHandler(BaseHTTPRequestHandler):
    server_version = f"ProofGateTVGv33/{TVG_V33_VERSION}"

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        cl_raw = self.headers.get("Content-Length", "0")
        try:
            cl = int(cl_raw)
        except ValueError:
            payload = _canonical_utf8_bytes({"error": "INVALID_CONTENT_LENGTH", "verdict": "REJECT"})
            self.send_response(400)
            for k, v in STRICT_CLOUDRUN_HEADERS.items():
                self.send_header(k, v)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
            return
        if cl < 0:
            cl = 0
        body = self.rfile.read(min(cl, MAX_HTTP_BODY_BYTES + 1)) if cl > 0 else b""
        st, hdrs, out_bytes = handle_v2_tvg_cloudrun_http(method, self.path, dict(self.headers.items()), body)
        self.send_response(st)
        for k, v in hdrs.items():
            self.send_header(k, v)
        self.send_header("Content-Length", str(len(out_bytes)))
        self.end_headers()
        self.wfile.write(out_bytes)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch("POST")


def create_v2_tvg_http_server(host: str = "127.0.0.1", port: int = 0) -> ThreadingHTTPServer:
    srv = ThreadingHTTPServer((host, port), ProofGateV2TvgHTTPHandler)
    srv.daemon_threads = True
    return srv


def serve_proofgate_v2_tvg_cloudrun(host: str = "0.0.0.0", port: int = 8080) -> None:
    srv = create_v2_tvg_http_server(host=host, port=port)
    srv.serve_forever()


def build_v2_tvg_heat_fastapi_router() -> Any:
    """Lazy FastAPI APIRouter builder for /v2/tvg-audit & /v2/heat-vendi-audit."""
    from fastapi import APIRouter
    from fastapi.responses import JSONResponse

    router = APIRouter(tags=["proofgate-v2-tvg-v33"])

    @router.get("/v2/tvg-audit/health")
    def get_tvg_v33_health() -> Dict[str, Any]:
        hp = build_v2_tvg_health_payload()
        hp["endpoint"] = "/v2/tvg-audit/health"
        return hp

    @router.post("/v2/tvg-audit")
    def post_tvg_v33_audit(payload: Optional[Dict[str, Any]] = None) -> Any:
        res = audit_tvg_v33_bundle(payload or {})
        return JSONResponse(status_code=int(res.get("http_status", 200)), content=res)

    @router.get("/v2/heat-vendi-audit/health")
    def get_heat_v33_health() -> Dict[str, Any]:
        hp = build_v2_tvg_health_payload()
        hp["endpoint"] = "/v2/heat-vendi-audit/health"
        return hp

    @router.post("/v2/heat-vendi-audit")
    def post_heat_v33_audit(payload: Optional[Dict[str, Any]] = None) -> Any:
        res = audit_heat_vendi_v33_standalone(payload or {})
        return JSONResponse(status_code=int(res.get("http_status", 200)), content=res)

    return router


def build_v2_tvg_heat_fastapi_app() -> Any:
    from fastapi import FastAPI

    app = FastAPI(title="ProofGate-Live TVG v3.3 Service", version=TVG_V33_VERSION)
    app.include_router(build_v2_tvg_heat_fastapi_router())
    return app
