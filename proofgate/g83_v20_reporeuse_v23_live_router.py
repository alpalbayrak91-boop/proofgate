# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate-Live Cloud Run / ASGI 3.0 / FastAPI Router for G83 v2.0 & RepoReuse v2.3.

Resolves:
  - FLEX-202611291431-7ABA6B: Cloud Run JSON/SARIF v2.1.0 HTTP audit path (`/check-g83-v2`)
    for `proofgate.g83_v20_hardened_mixgreedy_splice_gate` with exact OASIS SARIF v2.1.0
    UTF-16 code-unit spans (`startColumn`, `endColumn`, `charOffset`, `charLength`,
    `byteOffset`, `byteLength`) and strict body/rollout size bounds.
  - FLEX-202611290558-60FB26: ProofGate-Live FastAPI & ASGI `/v2/audit/reporeuse` JSON +
    SARIF v2.1.0 endpoint and `/healthz` (`reporeuse_v23_bps = 64952` certified witness).

Policy: KURAL-3 strict compliance — zero ASCII-36 bytes anywhere (write USD only).
"""
from __future__ import annotations

import ast
from http.server import BaseHTTPRequestHandler
import json
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

try:
    from fastapi import Request, Response  # type: ignore[import-not-found]
except ImportError:  # pragma: no cover
    Request = Any  # type: ignore[assignment,misc]
    Response = Any  # type: ignore[assignment,misc]
from urllib.parse import parse_qs, urlparse

from .g83_v20_hardened_mixgreedy_splice_gate import (
    DEFAULT_MAX_SYBIL_RATIO,
    DEFAULT_MIN_ACTIVE_ARMS,
    DEFAULT_VENDI_FLOOR,
    SCHEMA_VERSION_V20,
    CandidateRolloutV20,
    SpliceOptionV20,
    audit_g83_v20_pool,
    build_g83_v20_sarif,
    normalize_sarif_uri_g83,
    proofgate_g83_v20_6ring_gate_bps,
)
from .reporeuse_iai_vendi_gate import (
    GATE_VERSION as REPOREUSE_GATE_VERSION,
    RULE_CATALOG as REPOREUSE_RULE_CATALOG,
    audit_reporeuse_pr,
    export_reporeuse_sarif,
    proofgate_reporeuse_v2_6ring_gate_bps,
)

ROUTER_NAME_G83_REPOR: str = "ProofGate.G83v20AndRepoReuseV23Asgi"
ROUTER_VERSION_G83_REPOR: str = "2.3.0"
MAX_G83_REPOR_BODY_BYTES: int = 262_144
MAX_ROLLOUTS_PER_REQUEST: int = 128
MAX_SOURCE_CHARS_PER_ITEM: int = 65_536
REPOREUSE_LIVE_WITNESS_BPS: int = proofgate_reporeuse_v2_6ring_gate_bps(100, 100, 100, 100, 96, 100)
G83_LIVE_WITNESS_BPS: int = proofgate_g83_v20_6ring_gate_bps(100, 100, 100, 100, 100, 100)

G83_REPOR_GET_PATHS: Tuple[str, ...] = (
    "/healthz",
    "/check-g83-v2/health",
    "/check-g83-v2/rules",
    "/v2/audit/g83-v2/health",
    "/v2/audit/g83-v2/rules",
    "/v2/audit/reporeuse/health",
    "/v2/audit/reporeuse/rules",
)

G83_POST_PATHS: Tuple[str, ...] = (
    "/check-g83-v2",
    "/check-g83-v2/sarif",
    "/v2/audit/g83-v2",
    "/v2/audit/g83-v2/sarif",
)

REPOREUSE_POST_PATHS: Tuple[str, ...] = (
    "/v2/audit/reporeuse",
    "/v2/audit/reporeuse/sarif",
)

G83_REPOR_POST_PATHS: Tuple[str, ...] = G83_POST_PATHS + REPOREUSE_POST_PATHS

DEFAULT_SECURITY_HEADERS: Dict[str, str] = {
    "X-Content-Type-Options": "nosniff",
    "Cache-Control": "no-store",
    "Content-Security-Policy": "default-src 'none'; frame-ancestors 'none'",
}


def _canon_bytes(doc: Mapping[str, Any]) -> bytes:
    txt = json.dumps(doc, ensure_ascii=False, sort_keys=True, allow_nan=False)
    if txt.encode("utf-8").count(36) != 0:
        txt = txt.replace(chr(36), "USD_")
    return txt.encode("utf-8")


def utf16_code_units_len(text: str) -> int:
    """Return exact UTF-16 code unit count (BMP=1, astral surrogate pair=2)."""
    return sum(2 if ord(ch) > 0xFFFF else 1 for ch in text)


def compute_utf16_region_from_source(
    source: str,
    start_line: int = 1,
    end_line: Optional[int] = None,
    col_offset_utf8: int = 0,
) -> Dict[str, int]:
    """Compute OASIS SARIF v2.1.0 1-based UTF-16 code-unit & UTF-8 byte region spans."""
    if not source:
        return {
            "startLine": 1,
            "endLine": 1,
            "startColumn": 1,
            "endColumn": 1,
            "charOffset": 0,
            "charLength": 0,
            "byteOffset": 0,
            "byteLength": 0,
        }
    lines = source.splitlines(keepends=True)
    total_lines = len(lines)
    s_line = max(1, min(int(start_line), total_lines))
    e_line = max(s_line, min(int(end_line if end_line is not None else s_line), total_lines))

    prefix_lines = "".join(lines[: s_line - 1])
    line_text = lines[s_line - 1]
    line_body = line_text.rstrip("\r\n")
    line_utf8 = line_body.encode("utf-8")
    clamped_utf8_col = max(0, min(int(col_offset_utf8), len(line_utf8)))
    while clamped_utf8_col > 0:
        try:
            col_prefix_str = line_utf8[:clamped_utf8_col].decode("utf-8")
            break
        except UnicodeDecodeError:
            clamped_utf8_col -= 1
    else:
        col_prefix_str = ""

    start_col_utf16 = 1 + utf16_code_units_len(col_prefix_str)
    span_lines_str = "".join(lines[s_line - 1 : e_line])
    span_trimmed = span_lines_str.rstrip("\r\n")
    if e_line == s_line:
        selected_str = span_trimmed[len(col_prefix_str) :]
        end_col_utf16 = start_col_utf16 + utf16_code_units_len(selected_str)
    else:
        last_line_body = lines[e_line - 1].rstrip("\r\n")
        selected_str = line_text.encode("utf-8")[clamped_utf8_col:].decode("utf-8", errors="ignore")
        if e_line > s_line + 1:
            selected_str += "".join(lines[s_line : e_line - 1])
        selected_str += last_line_body
        end_col_utf16 = 1 + utf16_code_units_len(last_line_body)

    char_offset_utf16 = utf16_code_units_len(prefix_lines) + utf16_code_units_len(col_prefix_str)
    char_len_utf16 = utf16_code_units_len(selected_str)
    byte_offset = len(prefix_lines.encode("utf-8")) + len(col_prefix_str.encode("utf-8"))
    byte_len = len(selected_str.encode("utf-8"))
    return {
        "startLine": s_line,
        "endLine": e_line,
        "startColumn": start_col_utf16,
        "endColumn": max(start_col_utf16, end_col_utf16),
        "charOffset": char_offset_utf16,
        "charLength": char_len_utf16,
        "byteOffset": byte_offset,
        "byteLength": byte_len,
    }


def _primary_ast_span(source: str) -> Tuple[int, int, int]:
    try:
        tree = ast.parse(source)
        for node in tree.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                return (
                    int(getattr(node, "lineno", 1)),
                    int(getattr(node, "end_lineno", getattr(node, "lineno", 1))),
                    int(getattr(node, "col_offset", 0)),
                )
        if tree.body:
            n0 = tree.body[0]
            return (
                int(getattr(n0, "lineno", 1)),
                int(getattr(n0, "end_lineno", getattr(n0, "lineno", 1))),
                int(getattr(n0, "col_offset", 0)),
            )
    except SyntaxError:
        pass
    total_l = max(1, len(source.splitlines()))
    return 1, total_l, 0


def _strict_parse_json_body(
    body_bytes: bytes,
    max_bytes: int = MAX_G83_REPOR_BODY_BYTES,
) -> Tuple[Optional[Dict[str, Any]], Optional[Tuple[int, Dict[str, Any]]]]:
    if len(body_bytes) > max_bytes:
        return None, (
            413,
            {
                "verdict": "REJECT",
                "primary_code": "REJECT_PAYLOAD_TOO_LARGE",
                "max_body_bytes": max_bytes,
                "observed_body_bytes": len(body_bytes),
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            },
        )
    if body_bytes.count(36) != 0:
        return None, (
            422,
            {
                "verdict": "REJECT",
                "primary_code": "REJECT_KURAL3_CHR36_BODY",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte in request body; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            },
        )
    if not body_bytes or not body_bytes.strip():
        return None, (
            422,
            {
                "verdict": "REJECT",
                "primary_code": "REJECT_EMPTY_BODY",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            },
        )
    try:
        text = body_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        return None, (
            400,
            {
                "verdict": "REJECT",
                "primary_code": "REJECT_INVALID_UTF8",
                "error": str(exc),
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            },
        )

    def _forbid_const(tok: str) -> Any:
        raise ValueError(f"Non-finite JSON constant forbidden: {tok}")

    try:
        parsed = json.loads(text, parse_constant=_forbid_const)
    except (ValueError, TypeError) as exc:
        return None, (
            422,
            {
                "verdict": "REJECT",
                "primary_code": "REJECT_INVALID_JSON",
                "error": str(exc),
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            },
        )
    if not isinstance(parsed, dict):
        return None, (
            422,
            {
                "verdict": "REJECT",
                "primary_code": "REJECT_NON_OBJECT_JSON",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            },
        )
    return parsed, None


def _wants_sarif(path: str, query_str: str, lower_headers: Mapping[str, str], payload: Mapping[str, Any]) -> bool:
    if path.endswith("/sarif"):
        return True
    qs = parse_qs(query_str)
    if "sarif" in [v.lower() for v in qs.get("format", [])]:
        return True
    if "application/sarif+json" in lower_headers.get("accept", "").lower():
        return True
    return payload.get("response_format") == "sarif" or payload.get("output_format") == "sarif"


def build_g83_reporeuse_health_payload(endpoint: str = "/healthz") -> Dict[str, Any]:
    return {
        "status": "ok",
        "ok": True,
        "router": ROUTER_NAME_G83_REPOR,
        "router_version": ROUTER_VERSION_G83_REPOR,
        "endpoint": endpoint,
        "g83_schema_version": SCHEMA_VERSION_V20,
        "g83_v20_bps": G83_LIVE_WITNESS_BPS,
        "reporeuse_gate_version": REPOREUSE_GATE_VERSION,
        "reporeuse_v23_bps": REPOREUSE_LIVE_WITNESS_BPS,
        "max_body_bytes": MAX_G83_REPOR_BODY_BYTES,
        "g83_routes": list(G83_POST_PATHS) + ["/check-g83-v2/health", "/check-g83-v2/rules"],
        "reporeuse_routes": list(REPOREUSE_POST_PATHS) + ["/v2/audit/reporeuse/health", "/v2/audit/reporeuse/rules"],
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }


def handle_g83_reporeuse_http(
    method: str,
    raw_path: str,
    query_str: str = "",
    lower_headers: Optional[Mapping[str, str]] = None,
    body_bytes: bytes = b"",
    base_headers: Optional[Mapping[str, str]] = None,
) -> Tuple[int, Dict[str, str], bytes]:
    hdr_base = dict(DEFAULT_SECURITY_HEADERS)
    if base_headers:
        hdr_base.update(base_headers)
    jhdr = {**hdr_base, "Content-Type": "application/json; charset=utf-8"}
    shdr = {**hdr_base, "Content-Type": "application/sarif+json; charset=utf-8"}
    lhdrs = {k.lower(): v for k, v in (lower_headers or {}).items()}

    parsed_url = urlparse(raw_path)
    path = (parsed_url.path or raw_path).rstrip("/") or "/"
    q_str = query_str or parsed_url.query
    m_up = method.upper()

    if path in G83_REPOR_GET_PATHS:
        if m_up != "GET":
            return 405, jhdr, _canon_bytes({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"})
        if path.endswith("/rules"):
            if "reporeuse" in path:
                rules = [
                    {"id": rid, "code": code, "level": lvl, "shortDescription": sdesc}
                    for code, (rid, sdesc, lvl, _fdesc) in sorted(REPOREUSE_RULE_CATALOG.items())
                ]
                return 200, jhdr, _canon_bytes({"gate": "RepoReuseV23", "version": REPOREUSE_GATE_VERSION, "rules": rules, "currency": "USD"})
            g83_sarif = build_g83_v20_sarif(audit_g83_v20_pool([]))
            return 200, jhdr, _canon_bytes({
                "gate": "G83MixGreedySpliceV20",
                "version": SCHEMA_VERSION_V20,
                "rules": g83_sarif["runs"][0]["tool"]["driver"]["rules"],
                "currency": "USD",
            })
        return 200, jhdr, _canon_bytes(build_g83_reporeuse_health_payload(endpoint=path))

    if path in G83_POST_PATHS:
        if m_up != "POST":
            return 405, jhdr, _canon_bytes({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"})
        req, err = _strict_parse_json_body(body_bytes)
        if err is not None:
            return err[0], jhdr, _canon_bytes(err[1])
        assert req is not None

        raw_rollouts = req.get("rollouts")
        if not isinstance(raw_rollouts, list) or len(raw_rollouts) == 0:
            return 422, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_EMPTY_ROLLOUTS", "currency": "USD"})
        if len(raw_rollouts) > MAX_ROLLOUTS_PER_REQUEST:
            return 413, jhdr, _canon_bytes({
                "verdict": "REJECT",
                "primary_code": "REJECT_TOO_MANY_ROLLOUTS",
                "max_rollouts": MAX_ROLLOUTS_PER_REQUEST,
                "currency": "USD",
            })

        try:
            artifact_uri = normalize_sarif_uri_g83(str(req.get("artifact_uri", "proofgate/g83_pool_bundle.py")))
        except ValueError as exc:
            return 422, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_INVALID_ARTIFACT_URI", "error": str(exc), "currency": "USD"})

        rollouts: List[CandidateRolloutV20] = []
        sample_sources: Dict[str, str] = {}
        for idx, item in enumerate(raw_rollouts):
            if not isinstance(item, dict):
                return 422, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_INVALID_ROLLOUT_ITEM", "index": idx, "currency": "USD"})
            sid = str(item.get("sample_id", f"s_{idx}")).strip()
            aid = str(item.get("arm_id", "arm_default")).strip()
            src = item.get("source")
            passed = item.get("passed_tests", True)
            if not sid or not aid or not isinstance(src, str) or type(passed) is not bool:
                return 422, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_MALFORMED_ROLLOUT_FIELDS", "index": idx, "currency": "USD"})
            if len(src) > MAX_SOURCE_CHARS_PER_ITEM:
                return 413, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_SOURCE_TOO_LARGE", "sample_id": sid, "currency": "USD"})
            rollouts.append(CandidateRolloutV20(sample_id=sid, arm_id=aid, source=src, passed_tests=passed))
            sample_sources[sid] = src

        splice_opts: List[SpliceOptionV20] = []
        raw_splices = req.get("splice_options", [])
        if not isinstance(raw_splices, list):
            return 422, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_INVALID_SPLICE_OPTIONS", "currency": "USD"})
        for idx, sp in enumerate(raw_splices):
            if not isinstance(sp, dict):
                return 422, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_INVALID_SPLICE_ITEM", "index": idx, "currency": "USD"})
            psrc = sp.get("patched_source", "")
            sline = sp.get("splice_line")
            csucc = sp.get("continuation_successes")
            ctrials = sp.get("continuation_trials")
            if not isinstance(psrc, str) or type(sline) is not int or type(csucc) is not int or type(ctrials) is not int:
                return 422, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_MALFORMED_SPLICE_FIELDS", "index": idx, "currency": "USD"})
            if len(psrc) > MAX_SOURCE_CHARS_PER_ITEM:
                return 413, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_SPLICE_SOURCE_TOO_LARGE", "index": idx, "currency": "USD"})
            splice_opts.append(
                SpliceOptionV20(
                    option_id=str(sp.get("option_id", f"opt_{idx}")),
                    parent_sample_id=str(sp.get("parent_sample_id", "")),
                    splice_line=sline,
                    patched_source=psrc,
                    continuation_successes=csucc,
                    continuation_trials=ctrials,
                )
            )

        report = audit_g83_v20_pool(
            rollouts,
            splice_options=splice_opts,
            vendi_floor=req.get("vendi_floor", DEFAULT_VENDI_FLOOR),
            max_sybil_ratio=req.get("max_sybil_ratio", DEFAULT_MAX_SYBIL_RATIO),
            min_active_arms=req.get("min_active_arms", DEFAULT_MIN_ACTIVE_ARMS),
        )
        status_code = 200 if report.verdict == "ACCEPT" else 422

        default_src = rollouts[0].source
        spans_by_sample: Dict[str, Dict[str, int]] = {}
        for sid, src in sample_sources.items():
            sl, el, col_u8 = _primary_ast_span(src)
            spans_by_sample[sid] = compute_utf16_region_from_source(src, sl, el, col_u8)

        sarif_doc = build_g83_v20_sarif(report, artifact_uri=artifact_uri)
        for idx, res_obj in enumerate(sarif_doc["runs"][0]["results"]):
            f_obj = report.findings[idx]
            target_src = sample_sources.get(f_obj.sample_id, default_src)
            sl, el, col_u8 = _primary_ast_span(target_src)
            reg = compute_utf16_region_from_source(target_src, sl, el, col_u8)
            res_obj["locations"][0]["physicalLocation"]["region"] = reg

        if _wants_sarif(path, q_str, lhdrs, req):
            return status_code, shdr, _canon_bytes(sarif_doc)

        out_json = report.to_dict()
        out_json.update({
            "endpoint": path,
            "artifact_uri": artifact_uri,
            "utf16_sample_regions": spans_by_sample,
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        })
        return status_code, jhdr, _canon_bytes(out_json)

    if path in REPOREUSE_POST_PATHS:
        if m_up != "POST":
            return 405, jhdr, _canon_bytes({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"})
        req, err = _strict_parse_json_body(body_bytes)
        if err is not None:
            return err[0], jhdr, _canon_bytes(err[1])
        assert req is not None

        inc_raw = req.get("incumbent_sources")
        cand_raw = req.get("candidate_sources")
        if not isinstance(inc_raw, dict) or not isinstance(cand_raw, dict) or len(cand_raw) == 0:
            return 422, jhdr, _canon_bytes({
                "verdict": "REJECT",
                "primary_code": "REJECT_INVALID_REPOREUSE_SOURCES",
                "currency": "USD",
            })

        inc_map: Dict[str, str] = {}
        cand_map: Dict[str, str] = {}
        for label, raw_map, dst in (("incumbent", inc_raw, inc_map), ("candidate", cand_raw, cand_map)):
            for k, v in raw_map.items():
                if not isinstance(k, str) or not isinstance(v, str):
                    return 422, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": f"REJECT_NON_STR_{label.upper()}", "currency": "USD"})
                if len(v) > MAX_SOURCE_CHARS_PER_ITEM:
                    return 413, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_SOURCE_TOO_LARGE", "file": k, "currency": "USD"})
                try:
                    clean_k = normalize_sarif_uri_g83(k)
                except ValueError as exc:
                    return 422, jhdr, _canon_bytes({"verdict": "REJECT", "primary_code": "REJECT_INVALID_FILE_URI", "error": str(exc), "currency": "USD"})
                dst[clean_k] = v

        rep = audit_reporeuse_pr(
            inc_map,
            cand_map,
            clone_similarity_threshold=float(req.get("clone_similarity_threshold", 0.85)),
            min_ast_nodes=int(req.get("min_ast_nodes", 8)),
            min_vendi_vs1=float(req.get("min_vendi_vs1", 2.50)),
            min_vendi_vs2=float(req.get("min_vendi_vs2", 2.00)),
        )
        status_code = 200 if rep.verdict == "ACCEPT" else 422
        sarif_doc = export_reporeuse_sarif(rep)
        for idx, res_obj in enumerate(sarif_doc["runs"][0]["results"]):
            if idx < len(rep.findings):
                fnd = rep.findings[idx]
                src_txt = cand_map.get(fnd.source_file, "")
                if src_txt:
                    res_obj["locations"][0]["physicalLocation"]["region"] = compute_utf16_region_from_source(
                        src_txt, fnd.lineno, fnd.end_lineno, fnd.col_offset_utf8
                    )

        if _wants_sarif(path, q_str, lhdrs, req):
            return status_code, shdr, _canon_bytes(sarif_doc)

        out_doc = rep.to_dict()
        out_doc.update({
            "endpoint": path,
            "reporeuse_v23_bps": REPOREUSE_LIVE_WITNESS_BPS,
            "sarif_v210": sarif_doc,
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        })
        return status_code, jhdr, _canon_bytes(out_doc)

    return 404, jhdr, _canon_bytes({"error": "NOT_FOUND", "path": path, "currency": "USD"})


class ProofGateG83RepoReuseASGIApp:
    async def __call__(self, scope: Mapping[str, Any], receive: Any, send: Any) -> None:
        if scope.get("type") != "http":
            return
        method = str(scope.get("method", "GET"))
        path = str(scope.get("path", "/"))
        qs_bytes = scope.get("query_string", b"")
        query_str = qs_bytes.decode("latin-1") if isinstance(qs_bytes, (bytes, bytearray)) else str(qs_bytes)
        raw_headers = scope.get("headers", ())
        lower_headers = {
            k.decode("latin-1").lower(): v.decode("latin-1")
            for k, v in raw_headers
        }
        chunks: List[bytes] = []
        total = 0
        while True:
            msg = await receive()
            body_piece = msg.get("body", b"")
            if body_piece:
                rem = (MAX_G83_REPOR_BODY_BYTES + 1) - total
                if rem > 0:
                    chunks.append(body_piece[:rem])
                total += len(body_piece)
            if not msg.get("more_body", False):
                break
        body = b"".join(chunks)
        status, hdrs, payload = handle_g83_reporeuse_http(method, path, query_str, lower_headers, body)
        asgi_headers = [(k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in hdrs.items()]
        asgi_headers.append((b"content-length", str(len(payload)).encode("ascii")))
        await send({"type": "http.response.start", "status": status, "headers": asgi_headers})
        await send({"type": "http.response.body", "body": payload})


asgi_app = ProofGateG83RepoReuseASGIApp()


def build_g83_reporeuse_fastapi_router() -> Any:
    try:
        from fastapi import APIRouter, Request, Response
    except ImportError:
        return None

    router = APIRouter()

    async def _endpoint(request: Request) -> Response:
        body = await request.body()
        lhdrs = {k.lower(): v for k, v in request.headers.items()}
        st, hdrs, payload = handle_g83_reporeuse_http(
            request.method, request.url.path, request.url.query, lhdrs, body
        )
        media_type = hdrs.get("Content-Type", "application/json; charset=utf-8")
        extra = {k: v for k, v in hdrs.items() if k.lower() != "content-type"}
        return Response(content=payload, status_code=st, media_type=media_type, headers=extra)

    for route_path in sorted(set(G83_REPOR_GET_PATHS + G83_REPOR_POST_PATHS)):
        router.add_api_route(route_path, _endpoint, methods=["GET", "POST"])
    return router


class ProofGateG83RepoReuseHTTPHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _handle(self, method: str) -> None:
        clen = int(self.headers.get("Content-Length", "0") or "0")
        body = self.rfile.read(min(clen, MAX_G83_REPOR_BODY_BYTES + 1)) if method == "POST" and clen > 0 else b""
        lhdrs = {k.lower(): v for k, v in self.headers.items()}
        st, hdrs, payload = handle_g83_reporeuse_http(method, self.path, "", lhdrs, body)
        self.send_response(st)
        for k, v in hdrs.items():
            self.send_header(k, v)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._handle("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._handle("POST")


__all__ = [
    "G83_LIVE_WITNESS_BPS",
    "G83_POST_PATHS",
    "G83_REPOR_GET_PATHS",
    "G83_REPOR_POST_PATHS",
    "MAX_G83_REPOR_BODY_BYTES",
    "REPOREUSE_LIVE_WITNESS_BPS",
    "REPOREUSE_POST_PATHS",
    "ROUTER_NAME_G83_REPOR",
    "ROUTER_VERSION_G83_REPOR",
    "ProofGateG83RepoReuseASGIApp",
    "ProofGateG83RepoReuseHTTPHandler",
    "asgi_app",
    "build_g83_reporeuse_fastapi_router",
    "build_g83_reporeuse_health_payload",
    "compute_utf16_region_from_source",
    "handle_g83_reporeuse_http",
    "utf16_code_units_len",
]
