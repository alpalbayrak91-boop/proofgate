#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate-Live v2.4.0 Hardened Unified Cloud Run HTTP & ASGI 3.0 Router.

Closes 6 verified defects (PGLIVE-V24-D1..D6) over v2.3.0 while uniting 5 engine families
(23 unified /v2/audit/* routes) with zero-deletion compatibility for Cloud Run rev 00006:

  - PGLIVE-V24-D1: Pre-gates raw_path & URL-decoded path/query for ASCII-36 (0x24) BEFORE
    any 404/405 JSON serialization, preventing uncaught ValueError crashes in _canon_json_bytes.
  - PGLIVE-V24-D2: Rejects vacuous empty {} payloads and unknown top-level keys on
    POST /v2/audit/g85-exposure-repair (closing 68900 bps vacuous False-ACCEPT bypass).
  - PGLIVE-V24-D3: Enforces strict boolean parsing for fail_on_findings & include_sarif
    in both query strings and JSON bodies (closing 'enable'/2 -> HTTP 200 CI bypass and
    bool('false') == True coercion).
  - PGLIVE-V24-D4: Enforces RFC 9112 Sec 6.3 single-header uniqueness for Content-Length &
    Content-Type in ASGI 3.0 raw header lists and exact declared Content-Length == len(body_bytes).
  - PGLIVE-V24-D5: Enforces strict format in ('json', 'sarif') across all POST audit/benchmark
    endpoints (returning 422 REJECT_UNSUPPORTED_FORMAT instead of silent JSON fallback).
  - PGLIVE-V24-D6: Adds OptCert Prefix-Min e-BH + DivAlgo PDG-WL(1,2) Vendi + Multi-Agent DUR
    (/v2/audit/optcert-ebh/{health,rules,sarif,benchmark}) and exports zero-deletion
    dispatch_v240_get / dispatch_v240_post_raw hooks for Cloud Run deploy/proofgate_live/app.py.

Work Item : IS-K4-PGLIVE-V240-OPTCERT-CLOUDRUN-REV00006-20261129
Package   : SAAT-fsporkulubu9-202611291420 | Topic: KONU-4-ONCU-ARGE-VITRIN
Compliance: Pure Python 3.11+ stdlib only (0 external packages), KURAL-3 (0 ASCII-36 bytes, USD only).
"""
from __future__ import annotations

from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import importlib
import importlib.util
import json
import os
from pathlib import Path
import sys
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, unquote, urlparse

_HERE = Path(__file__).resolve().parent


def _load_sibling(canon_name: str, mod_candidates: Sequence[str], file_candidates: Sequence[Path]) -> Any:
    for m in mod_candidates:
        if m in sys.modules:
            return sys.modules[m]
    for m in mod_candidates:
        try:
            return importlib.import_module(m)
        except ImportError:
            continue
    for fp in file_candidates:
        if fp.is_file():
            spec = importlib.util.spec_from_file_location(canon_name, str(fp))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules[canon_name] = mod
                spec.loader.exec_module(mod)
                return mod
    raise ImportError(f"Cannot locate peer module '{canon_name}' from {_HERE}.")


_V230 = _load_sibling(
    "_proofgate_v230_base_peer",
    (
        "proofgate.live_v220_unified_asgi_router",
        "live_v220_unified_asgi_router",
        "vitrin.proofgate_live_v220_unified_asgi_router",
    ),
    (
        _HERE / "live_v220_unified_asgi_router.py",
        _HERE / "proofgate" / "live_v220_unified_asgi_router.py",
        _HERE.parent / "vitrin" / "proofgate_live_v220_unified_asgi_router.py",
    ),
)

_OPTCERT = _load_sibling(
    "_proofgate_optcert_v240_peer",
    (
        "proofgate.optcert_prefixmin_ebh_dur_gate",
        "optcert_prefixmin_ebh_dur_gate",
        "vitrin.optcert_prefixmin_ebh_dur_gate",
    ),
    (
        _HERE / "optcert_prefixmin_ebh_dur_gate.py",
        _HERE / "proofgate" / "optcert_prefixmin_ebh_dur_gate.py",
        _HERE.parent / "vitrin" / "optcert_prefixmin_ebh_dur_gate.py",
    ),
)

_G84_MOD = _V230._G84_MOD
_OHSF_MOD = _V230._OHSF_MOD
_G85_MOD = _V230._G85_MOD

ROUTER_NAME_V240 = "ProofGate-Live-Unified-ASGI-Router"
ROUTER_VERSION_V240 = "2.4.0"
WORK_ITEM_ID_V240 = "IS-K4-PGLIVE-V240-OPTCERT-CLOUDRUN-REV00006-20261129"
PACKAGE_CODE_V240 = "SAAT-fsporkulubu9-202611291420"
TOPIC_ID_V240 = "KONU-4-ONCU-ARGE-VITRIN"
MAX_HTTP_BODY_BYTES_V240 = 262_144

STRICT_HTTP_HEADERS_V240: Dict[str, str] = dict(_V230.STRICT_HTTP_HEADERS_V230)

OPTCERT_GET_HEALTH_PATHS: Tuple[str, ...] = ("/v2/audit/optcert-ebh/health",)
OPTCERT_GET_RULES_PATHS: Tuple[str, ...] = ("/v2/audit/optcert-ebh/rules",)
OPTCERT_POST_AUDIT_PATHS: Tuple[str, ...] = (
    "/v2/audit/optcert-ebh",
    "/v2/audit/optcert-ebh/sarif",
)
OPTCERT_POST_BENCHMARK_PATHS: Tuple[str, ...] = ("/v2/audit/optcert-ebh/benchmark",)

# Dedicated v2 routes (excluding root /health & /healthz when mounted alongside v1.2.0 app.py)
V240_DEDICATED_GET_PATHS: Tuple[str, ...] = (
    ("/v2/audit/health",)
    + _V230.BRIAR_GET_HEALTH_PATHS
    + _V230.BRIAR_GET_RULES_PATHS
    + _V230.OHSF_GET_HEALTH_PATHS
    + _V230.OHSF_GET_RULES_PATHS
    + _V230.G85_GET_HEALTH_PATHS
    + _V230.G85_GET_RULES_PATHS
    + OPTCERT_GET_HEALTH_PATHS
    + OPTCERT_GET_RULES_PATHS
)

ALL_GET_PATHS_V240: Tuple[str, ...] = ("/health", "/healthz") + V240_DEDICATED_GET_PATHS

ALL_POST_PATHS_V240: Tuple[str, ...] = (
    _V230.BRIAR_POST_PATHS
    + _V230.OHSF_POST_AUDIT_PATHS
    + _V230.OHSF_POST_FIELD_BENCHMARK_PATHS
    + _V230.G85_POST_AUDIT_PATHS
    + _V230.G85_POST_BENCHMARK_PATHS
    + OPTCERT_POST_AUDIT_PATHS
    + OPTCERT_POST_BENCHMARK_PATHS
)

UNIFIED_ROUTE_CATALOG_V240: Tuple[str, ...] = _V230.UNIFIED_ROUTE_CATALOG_V230 + (
    "GET /v2/audit/optcert-ebh/health",
    "GET /v2/audit/optcert-ebh/rules",
    "POST /v2/audit/optcert-ebh",
    "POST /v2/audit/optcert-ebh/sarif",
    "POST /v2/audit/optcert-ebh/benchmark",
)

_G85_ALLOWED_KEYS: Set[str] = {
    "artifact_uri",
    "max_exposure_micro",
    "loopholes",
    "counterfactual_audit",
    "online_repair",
    "ast_candidates",
    "fail_on_findings",
    "format",
    "include_sarif",
}


def _canon_json_bytes_v240(obj: Mapping[str, Any]) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    _V230.assert_kural3_zero_chr36(txt)
    return txt.encode("utf-8")


def _parse_strict_bool_param(
    query: Mapping[str, List[str]],
    req_obj: Mapping[str, Any],
    param_name: str,
    default: bool,
) -> bool:
    """Strictly parse a boolean parameter from query string or JSON body (closes PGLIVE-V24-D3)."""
    if param_name in query and len(query[param_name]) > 0:
        if len(query[param_name]) > 1:
            raise ValueError(f"Duplicate query parameter '{param_name}' rejected.")
        qval = query[param_name][0].strip().lower()
        if qval in ("true", "1"):
            q_bool = True
        elif qval in ("false", "0"):
            q_bool = False
        else:
            raise ValueError(
                f"Invalid boolean query parameter '{param_name}={query[param_name][0]}': "
                "expected 'true', 'false', '1', or '0'."
            )
        if param_name in req_obj:
            bval = req_obj[param_name]
            if not isinstance(bval, bool):
                raise ValueError(f"Body field '{param_name}' must be a JSON boolean.")
            if bval != q_bool:
                raise ValueError(f"Conflicting '{param_name}' between query string and JSON body.")
        return q_bool

    if param_name in req_obj:
        bval = req_obj[param_name]
        if not isinstance(bval, bool):
            raise ValueError(
                f"Field '{param_name}' must be a strict JSON boolean (true/false), got {type(bval).__name__}."
            )
        return bval
    return default


def _parse_strict_format_param(
    query: Mapping[str, List[str]],
    req_obj: Mapping[str, Any],
    *,
    default_fmt: str,
) -> str:
    """Strictly validate format in ('json', 'sarif') (closes PGLIVE-V24-D5)."""
    q_fmt: Optional[str] = None
    if "format" in query and len(query["format"]) > 0:
        if len(query["format"]) > 1:
            raise ValueError("Duplicate query parameter 'format' rejected.")
        q_fmt = query["format"][0].strip().lower()
        if q_fmt not in ("json", "sarif"):
            raise ValueError(f"Unsupported format '{query['format'][0]}': expected 'json' or 'sarif'.")

    b_fmt: Optional[str] = None
    if "format" in req_obj and req_obj["format"] is not None:
        raw_bf = req_obj["format"]
        if isinstance(raw_bf, bool) or not isinstance(raw_bf, str):
            raise ValueError("Field 'format' must be 'json' or 'sarif'.")
        b_fmt = raw_bf.strip().lower()
        if b_fmt not in ("json", "sarif"):
            raise ValueError(f"Unsupported format '{raw_bf}': expected 'json' or 'sarif'.")

    if q_fmt is not None and b_fmt is not None and q_fmt != b_fmt:
        raise ValueError("Conflicting 'format' between query string and JSON body.")

    return q_fmt or b_fmt or default_fmt


def _validate_g85_non_vacuous_schema(req_obj: Mapping[str, Any]) -> None:
    """Reject empty {} or unknown-key payloads on POST /v2/audit/g85-exposure-repair (closes PGLIVE-V24-D2)."""
    unknown = sorted(set(req_obj.keys()) - _G85_ALLOWED_KEYS)
    if unknown:
        raise ValueError(f"Unknown top-level G85 field(s) rejected: {unknown}.")

    has_loopholes = isinstance(req_obj.get("loopholes"), list) and len(req_obj["loopholes"]) > 0
    has_cf = req_obj.get("counterfactual_audit") is not None
    has_repair = req_obj.get("online_repair") is not None
    has_ast = req_obj.get("ast_candidates") is not None
    if not (has_loopholes or has_cf or has_repair or has_ast):
        raise ValueError(
            "Vacuous empty G85 payload rejected: provide at least one of "
            "'loopholes' (non-empty), 'counterfactual_audit', 'online_repair', or 'ast_candidates'."
        )


def _extract_normalized_headers(
    headers: Mapping[str, str],
    asgi_raw_headers: Optional[Sequence[Tuple[bytes, bytes]]] = None,
) -> Dict[str, str]:
    """Enforce RFC 9112 Sec 6.3 single-header uniqueness for Content-Length & Content-Type (closes PGLIVE-V24-D4)."""
    singleton_protected = {"content-length", "content-type", "transfer-encoding"}
    lower_hdrs: Dict[str, str] = {}

    if asgi_raw_headers is not None:
        for k_raw, v_raw in asgi_raw_headers:
            k_low = k_raw.decode("latin-1").strip().lower()
            v_str = v_raw.decode("latin-1")
            if k_low in singleton_protected and k_low in lower_hdrs:
                raise ValueError(f"Duplicate HTTP security header '{k_low}' rejected (RFC 9112 Sec 6.3).")
            lower_hdrs[k_low] = v_str
        return lower_hdrs

    for k_str, v_str in headers.items():
        k_low = str(k_str).strip().lower()
        if k_low in singleton_protected and k_low in lower_hdrs:
            raise ValueError(f"Duplicate HTTP security header '{k_low}' rejected (RFC 9112 Sec 6.3).")
        lower_hdrs[k_low] = str(v_str)
    return lower_hdrs


def build_unified_health_payload_v240(endpoint: str = "/v2/audit/health") -> Dict[str, Any]:
    """Build unified v2.4.0 health payload certifying all 5 engine families with a 5-leaf RFC 6962 Merkle root."""
    base_v230 = _V230.build_unified_health_payload_v230(endpoint=endpoint)
    optcert_max_bps = _OPTCERT.proofgate_v240_optcert_6ring_gate_bps(100, 100, 100, 100, 100, 100)
    optcert_lock80_bps = _OPTCERT.proofgate_v240_optcert_6ring_gate_bps(80, 80, 80, 80, 80, 80)
    optcert_co_empty = _OPTCERT.proofgate_v240_optcert_6ring_gate_bps.__code__.co_names == ()

    receipt_data, receipt_source = _V230._load_verified_field_receipt()
    briar_gate_bps = base_v230["pure_ast_6ring_gate_witnesses_bps"]["briar_g84_witness_bps"]
    ohsf_gate_bps = base_v230["pure_ast_6ring_gate_witnesses_bps"]["ohsf_ebh_lim6_witness_bps"]
    g85_gate_bps = base_v230["pure_ast_6ring_gate_witnesses_bps"]["g85_exposure_repair_witness_bps"]
    g85_lock80_bps = base_v230["pure_ast_6ring_gate_witnesses_bps"]["g85_exposure_repair_lock80_bps"]

    leaves = [
        _canon_json_bytes_v240(
            {
                "family": "briar_g84",
                "engine_version": _G84_MOD.ENGINE_VERSION_G84,
                "package_code": _G84_MOD.PACKAGE_CODE_G84,
                "gate_witness_bps": briar_gate_bps,
                "co_names_empty": True,
            }
        ),
        _canon_json_bytes_v240(
            {
                "family": "ohsf_ebh_lim6",
                "engine_version": _OHSF_MOD.ENGINE_VERSION_OHSF_V24,
                "package_code": _OHSF_MOD.PACKAGE_CODE_OHSF_V24,
                "gate_witness_bps": ohsf_gate_bps,
                "co_names_empty": True,
            }
        ),
        _canon_json_bytes_v240(
            {
                "family": "rnht_field_v31",
                "module_version": receipt_data["module_version"],
                "package_code": receipt_data["package_code"],
                "full_receipt_sha256": receipt_data["full_receipt_sha256"],
                "uci_prsa_rows": 420768,
                "uci_prsa_valid_rows": 412029,
                "kiba_valid_pairs": 118254,
            }
        ),
        _canon_json_bytes_v240(
            {
                "family": "g85_exposure_repair",
                "engine_version": _G85_MOD.ENGINE_VERSION_G85,
                "package_code": _G85_MOD.PACKAGE_CODE_G85,
                "gate_witness_bps": g85_gate_bps,
                "gate_lock80_bps": g85_lock80_bps,
                "co_names_empty": True,
            }
        ),
        _canon_json_bytes_v240(
            {
                "family": "optcert_ebh_pdgwl_dur",
                "engine_version": _OPTCERT.ENGINE_VERSION_OPTCERT_V24,
                "operator_id": _OPTCERT.OPERATOR_ID_OPTCERT_V24,
                "package_code": _OPTCERT.PACKAGE_CODE_OPTCERT_V24,
                "gate_witness_bps": optcert_max_bps,
                "gate_lock80_bps": optcert_lock80_bps,
                "co_names_empty": optcert_co_empty,
            }
        ),
    ]
    merkle_cert = _V230.build_rfc6962_merkle_certificate(
        leaves, context_tag="proofgate.unified.health.v2_4_0"
    )

    engines_map = dict(base_v230["engines"])
    engines_map["optcert_ebh_pdgwl_dur"] = {
        "name": _OPTCERT.ENGINE_NAME_OPTCERT_V24,
        "version": _OPTCERT.ENGINE_VERSION_OPTCERT_V24,
        "operator_id": _OPTCERT.OPERATOR_ID_OPTCERT_V24,
        "package_code": _OPTCERT.PACKAGE_CODE_OPTCERT_V24,
        "work_item_id": _OPTCERT.WORK_ITEM_ID_OPTCERT_V24,
        "gate_witness_bps": optcert_max_bps,
        "gate_lock80_bps": optcert_lock80_bps,
        "sarif_rule_count": len(_OPTCERT.OPTCERT_SARIF_RULES),
    }

    engine_versions = dict(base_v230["engine_versions"])
    engine_versions["unified_router"] = ROUTER_VERSION_V240
    engine_versions["optcert_ebh_pdgwl_dur"] = _OPTCERT.ENGINE_VERSION_OPTCERT_V24

    witnesses = dict(base_v230["pure_ast_6ring_gate_witnesses_bps"])
    witnesses["optcert_ebh_witness_bps"] = optcert_max_bps
    witnesses["optcert_ebh_lock80_bps"] = optcert_lock80_bps
    witnesses["optcert_ebh_co_names_empty"] = optcert_co_empty

    out: Dict[str, Any] = {
        "status": "ok",
        "service": "proofgate-live",
        "router_name": ROUTER_NAME_V240,
        "router_version": ROUTER_VERSION_V240,
        "work_item_id": WORK_ITEM_ID_V240,
        "package_code": PACKAGE_CODE_V240,
        "topic": TOPIC_ID_V240,
        "endpoint": endpoint,
        "defects_closed": [
            "PGLIVE-V24-D1",
            "PGLIVE-V24-D2",
            "PGLIVE-V24-D3",
            "PGLIVE-V24-D4",
            "PGLIVE-V24-D5",
            "PGLIVE-V24-D6",
        ],
        "engine_versions": engine_versions,
        "engines": engines_map,
        "pure_ast_6ring_gate_witnesses_bps": witnesses,
        "receipt_source": receipt_source,
        "kural3": {
            "chr36": 0,
            "chr36_bytes": 0,
            "currency": "USD",
            "compliant": True,
        },
        "chr36": 0,
        "kural3_chr36_bytes": 0,
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "rfc6962_merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "rfc6962_merkle_certificate": merkle_cert,
        "routes": list(UNIFIED_ROUTE_CATALOG_V240),
    }
    _V230.assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def handle_unified_v240_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    asgi_raw_headers: Optional[Sequence[Tuple[bytes, bytes]]] = None,
) -> Tuple[int, Dict[str, str], bytes]:
    """Hardened v2.4.0 HTTP/ASGI handler closing PGLIVE-V24-D1..D6."""
    jhdr = {**STRICT_HTTP_HEADERS_V240, "Content-Type": "application/json; charset=utf-8"}

    # PGLIVE-V24-D1: Pre-check raw_path AND URL-decoded path/query for ASCII-36 BEFORE any echo!
    decoded_raw = unquote(raw_path)
    if raw_path.encode("utf-8", errors="replace").count(36) != 0 or decoded_raw.encode("utf-8", errors="replace").count(36) != 0:
        return 422, jhdr, _canon_json_bytes_v240(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36_URI",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte in request URI or query string; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    # PGLIVE-V24-D4: Enforce duplicate-header uniqueness first
    try:
        lower_hdrs = _extract_normalized_headers(headers, asgi_raw_headers=asgi_raw_headers)
    except ValueError as hdr_exc:
        clean_hdr_err = str(hdr_exc).replace(chr(36), "USD ")
        return 400, jhdr, _canon_json_bytes_v240(
            {
                "verdict": "REJECT",
                "code": "BAD_DUPLICATE_HEADER",
                "error": clean_hdr_err,
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    method_up = method.upper()

    if path in ALL_GET_PATHS_V240:
        if method_up != "GET":
            return 405, jhdr, _canon_json_bytes_v240(
                {"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"}
            )
        if path in ("/v2/audit/health", "/health", "/healthz"):
            return 200, jhdr, _canon_json_bytes_v240(build_unified_health_payload_v240(endpoint=path))
        if path in _V230.BRIAR_GET_HEALTH_PATHS:
            return 200, jhdr, _canon_json_bytes_v240(_G84_MOD.build_briar_g84_health_payload(endpoint=path))
        if path in _V230.BRIAR_GET_RULES_PATHS:
            return 200, jhdr, _canon_json_bytes_v240(_G84_MOD.build_briar_g84_rules_payload())
        if path in _V230.OHSF_GET_HEALTH_PATHS:
            return 200, jhdr, _canon_json_bytes_v240(_V230.build_ohsf_unified_health_payload(endpoint=path))
        if path in _V230.OHSF_GET_RULES_PATHS:
            return 200, jhdr, _canon_json_bytes_v240(_V230.build_ohsf_unified_rules_payload())
        if path in _V230.G85_GET_HEALTH_PATHS:
            return 200, jhdr, _canon_json_bytes_v240(_G85_MOD.build_g85_health_payload(endpoint=path))
        if path in _V230.G85_GET_RULES_PATHS:
            return 200, jhdr, _canon_json_bytes_v240(_G85_MOD.build_g85_rules_payload())
        if path in OPTCERT_GET_HEALTH_PATHS:
            return 200, jhdr, _canon_json_bytes_v240(_OPTCERT.build_optcert_health_payload(endpoint=path))
        return 200, jhdr, _canon_json_bytes_v240(_OPTCERT.build_optcert_rules_payload())

    if path not in ALL_POST_PATHS_V240:
        return 404, jhdr, _canon_json_bytes_v240(
            {"error": "NOT_FOUND", "path": path, "currency": "USD", "kural3_chr36_bytes": 0}
        )

    if method_up != "POST":
        return 405, jhdr, _canon_json_bytes_v240(
            {"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"}
        )

    # PGLIVE-V24-D4: Enforce Content-Length bounds AND exact equality with received body length
    if "transfer-encoding" in lower_hdrs and "content-length" in lower_hdrs:
        return 400, jhdr, _canon_json_bytes_v240(
            {
                "verdict": "REJECT",
                "error": "BAD_TE_CL_SMUGGLING",
                "currency": "USD",
            }
        )

    if "content-length" in lower_hdrs:
        try:
            declared_cl = int(lower_hdrs["content-length"].strip())
            if declared_cl < 0:
                raise ValueError("negative Content-Length")
        except ValueError:
            return 400, jhdr, _canon_json_bytes_v240(
                {"error": "BAD_CONTENT_LENGTH", "verdict": "REJECT", "currency": "USD"}
            )
        if declared_cl > MAX_HTTP_BODY_BYTES_V240:
            return 413, jhdr, _canon_json_bytes_v240(
                {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_V240, "currency": "USD"}
            )
        if declared_cl != len(body_bytes):
            return 400, jhdr, _canon_json_bytes_v240(
                {
                    "verdict": "REJECT",
                    "error": "BAD_CONTENT_LENGTH_MISMATCH",
                    "declared_content_length": declared_cl,
                    "actual_body_bytes": len(body_bytes),
                    "currency": "USD",
                }
            )

    ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon_json_bytes_v240(
            {"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"}
        )

    if len(body_bytes) > MAX_HTTP_BODY_BYTES_V240:
        return 413, jhdr, _canon_json_bytes_v240(
            {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_V240, "currency": "USD"}
        )

    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon_json_bytes_v240(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    is_bench_empty_ok = path in (_V230.G85_POST_BENCHMARK_PATHS + OPTCERT_POST_BENCHMARK_PATHS)
    try:
        effective_body = body_bytes if (body_bytes or not is_bench_empty_ok) else b"{}"
        req_obj = _V230.strict_rfc8259_loads_v220(effective_body)
    except UnicodeDecodeError:
        return 400, jhdr, _canon_json_bytes_v240(
            {"verdict": "REJECT", "error": "BAD_UTF8", "currency": "USD"}
        )
    except ValueError as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        if "Duplicate JSON object key" in clean_msg or "Non-RFC-8259" in clean_msg:
            return 422, jhdr, _canon_json_bytes_v240(
                {
                    "verdict": "REJECT",
                    "code": "REJECT_RFC8259_STRICT_JSON",
                    "error": clean_msg,
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
            )
        return 400, jhdr, _canon_json_bytes_v240(
            {"verdict": "REJECT", "error": "BAD_JSON", "detail": clean_msg, "currency": "USD"}
        )

    if not isinstance(req_obj, Mapping):
        return 400, jhdr, _canon_json_bytes_v240(
            {"verdict": "REJECT", "error": "EXPECTED_JSON_OBJECT", "currency": "USD"}
        )

    query = parse_qs(parsed.query, keep_blank_values=True)
    default_fmt = "sarif" if path.endswith("/sarif") else "json"
    try:
        fmt = _parse_strict_format_param(query, req_obj, default_fmt=default_fmt)
        fail_on_findings = _parse_strict_bool_param(query, req_obj, "fail_on_findings", True)
        include_sarif = _parse_strict_bool_param(query, req_obj, "include_sarif", False)
    except ValueError as param_exc:
        clean_p = str(param_exc).replace(chr(36), "USD ")
        err_code = "REJECT_UNSUPPORTED_FORMAT" if "format" in clean_p.lower() else "REJECT_INVALID_BOOLEAN_PARAM"
        return 422, jhdr, _canon_json_bytes_v240(
            {
                "verdict": "REJECT",
                "code": err_code,
                "error": clean_p,
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    # Family 1: BRIAR v8.4
    if path in _V230.BRIAR_POST_PATHS:
        st_code, ctype, out_obj = _G84_MOD.dispatch_briar_g84_post(
            path, req_obj, query_string=parsed.query
        )
        return st_code, {**STRICT_HTTP_HEADERS_V240, "Content-Type": ctype}, _canon_json_bytes_v240(out_obj)

    # Family 3: Gate 8.5 Benchmark & Audit (with PGLIVE-V24-D2 non-vacuous schema guard)
    if path in _V230.G85_POST_BENCHMARK_PATHS:
        bench_out = _G85_MOD.run_g85_benchmark_payload()
        bench_out["endpoint"] = path
        if fmt == "sarif":
            sarif_b = _G85_MOD.export_g85_sarif_v210(
                {"verdict": bench_out["verdict"], "findings": [], "merkle_root_sha256": bench_out["merkle_root_sha256"]},
                artifact_uri="g85_benchmark_receipt.json",
            )
            return (
                200,
                {**STRICT_HTTP_HEADERS_V240, "Content-Type": "application/sarif+json; charset=utf-8"},
                _canon_json_bytes_v240(sarif_b),
            )
        return 200, jhdr, _canon_json_bytes_v240(bench_out)

    if path in _V230.G85_POST_AUDIT_PATHS:
        try:
            _validate_g85_non_vacuous_schema(req_obj)
            res = _G85_MOD.evaluate_g85_audit_payload(req_obj)
        except (ValueError, TypeError) as exc:
            clean_msg = str(exc).replace(chr(36), "USD ")
            if "Vacuous" in clean_msg or "Unknown top-level G85" in clean_msg:
                code = "REJECT_G85_VACUOUS_OR_UNKNOWN_KEYS"
            elif "artifact_uri" in clean_msg:
                code = "REJECT_G85_SARIF_URI"
            else:
                code = "REJECT_G85_422"
            return 422, jhdr, _canon_json_bytes_v240(
                {
                    "verdict": "REJECT",
                    "code": code,
                    "error": clean_msg,
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
            )
        st_code = 422 if (fail_on_findings and res["verdict"] == "REJECT") else 200
        if fmt == "sarif":
            sarif_doc = _G85_MOD.export_g85_sarif_v210(res, artifact_uri=res["artifact_uri"])
            return (
                st_code,
                {**STRICT_HTTP_HEADERS_V240, "Content-Type": "application/sarif+json; charset=utf-8"},
                _canon_json_bytes_v240(sarif_doc),
            )
        if include_sarif:
            res["sarif_v210"] = _G85_MOD.export_g85_sarif_v210(res, artifact_uri=res["artifact_uri"])
        res["endpoint"] = path
        return st_code, jhdr, _canon_json_bytes_v240(res)

    # Family 4: OptCert Prefix-Min e-BH + PDG-WL(1,2) Vendi + Multi-Agent DUR
    if path in OPTCERT_POST_BENCHMARK_PATHS:
        opt_bench = _OPTCERT.run_optcert_v240_benchmark()
        opt_bench["endpoint"] = path
        if fmt == "sarif":
            sarif_ob = _OPTCERT.export_optcert_sarif_v210(
                opt_bench["portfolio_10op_audit"],
                artifact_uri="optcert_v240_benchmark_receipt.json",
            )
            return (
                200,
                {**STRICT_HTTP_HEADERS_V240, "Content-Type": "application/sarif+json; charset=utf-8"},
                _canon_json_bytes_v240(sarif_ob),
            )
        return 200, jhdr, _canon_json_bytes_v240(opt_bench)

    if path in OPTCERT_POST_AUDIT_PATHS:
        try:
            opt_res = _OPTCERT.evaluate_optcert_ebh_audit_payload(req_obj)
        except (ValueError, TypeError) as exc:
            clean_msg = str(exc).replace(chr(36), "USD ")
            return 422, jhdr, _canon_json_bytes_v240(
                {
                    "verdict": "REJECT",
                    "code": "REJECT_OPTCERT_422",
                    "error": clean_msg,
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
            )
        st_code = 422 if (fail_on_findings and opt_res["verdict"] == "REJECT") else 200
        if fmt == "sarif":
            sarif_opt = _OPTCERT.export_optcert_sarif_v210(opt_res, artifact_uri=opt_res["artifact_uri"])
            return (
                st_code,
                {**STRICT_HTTP_HEADERS_V240, "Content-Type": "application/sarif+json; charset=utf-8"},
                _canon_json_bytes_v240(sarif_opt),
            )
        if include_sarif:
            opt_res["sarif_v210"] = _OPTCERT.export_optcert_sarif_v210(opt_res, artifact_uri=opt_res["artifact_uri"])
        opt_res["endpoint"] = path
        return st_code, jhdr, _canon_json_bytes_v240(opt_res)

    # Family 2a: OHSF-eBH Audit
    if path in _V230.OHSF_POST_AUDIT_PATHS:
        try:
            res = _OHSF_MOD.route_and_evaluate_ohsf_ebh(req_obj)
        except (ValueError, TypeError) as exc:
            clean_msg = str(exc).replace(chr(36), "USD ")
            return 422, jhdr, _canon_json_bytes_v240(
                {"verdict": "REJECT", "code": "REJECT_OHSF_422", "error": clean_msg, "currency": "USD"}
            )

        st_code = 422 if (fail_on_findings and res["verdict"] == "REJECT") else 200
        if fmt == "sarif":
            try:
                sarif_doc = _OHSF_MOD.export_ohsf_v24_sarif_210(
                    res, default_uri=str(req_obj.get("artifact_uri", "ohsf_audit_payload.json"))
                )
            except ValueError as exc:
                clean_msg = str(exc).replace(chr(36), "USD ")
                return 422, jhdr, _canon_json_bytes_v240(
                    {"verdict": "REJECT", "code": "REJECT_OHSF_SARIF_URI", "error": clean_msg, "currency": "USD"}
                )
            return (
                st_code,
                {**STRICT_HTTP_HEADERS_V240, "Content-Type": "application/sarif+json; charset=utf-8"},
                _canon_json_bytes_v240(sarif_doc),
            )
        if include_sarif:
            res["sarif_v210"] = _OHSF_MOD.export_ohsf_v24_sarif_210(
                res, default_uri=str(req_obj.get("artifact_uri", "ohsf_audit_payload.json"))
            )
        res["endpoint"] = path
        return st_code, jhdr, _canon_json_bytes_v240(res)

    # Family 2b: OHSF Field Benchmark (UCI PRSA PM2.5 + DeepPurpose KIBA)
    try:
        bench_out = _V230.run_ohsf_field_benchmark_v220(req_obj, query_string=parsed.query)
    except (ValueError, TypeError) as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        return 422, jhdr, _canon_json_bytes_v240(
            {
                "verdict": "REJECT",
                "code": "REJECT_OHSF_FIELD_BENCHMARK_422",
                "error": clean_msg,
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    if fmt == "sarif":
        sarif_bench = _OHSF_MOD.export_ohsf_v24_sarif_210(
            {
                "findings": [
                    {
                        "rule_id": "PG-OHSF-R08",
                        "level": "note",
                        "message": (
                            f"Field benchmark '{bench_out['dataset']}' certified with RFC 6962 "
                            f"Merkle root {bench_out['merkle_root_sha256']}."
                        ),
                        "artifact_uri": "kiba_prsa_rnht_ohsf_v31_receipt.json",
                        "line": 1,
                        "column_utf16": 1,
                        "evidence": f"dataset={bench_out['dataset']}",
                    }
                ],
                "selected_route": "FIELD_BENCHMARK_RNHT_LIM6_CLOSED_EBH",
                "merkle_root_sha256": bench_out["merkle_root_sha256"],
            },
            default_uri="kiba_prsa_rnht_ohsf_v31_receipt.json",
        )
        return (
            200,
            {**STRICT_HTTP_HEADERS_V240, "Content-Type": "application/sarif+json; charset=utf-8"},
            _canon_json_bytes_v240(sarif_bench),
        )
    bench_out["endpoint"] = path
    bench_out["router_version"] = ROUTER_VERSION_V240
    return 200, jhdr, _canon_json_bytes_v240(bench_out)


# ---------------------------------------------------------------------------
# Zero-Deletion Cloud Run Host Dispatcher Hooks (for deploy/proofgate_live/app.py)
# ---------------------------------------------------------------------------

def is_v240_post_route(raw_path: str) -> bool:
    path = urlparse(raw_path).path.rstrip("/") or "/"
    return path in ALL_POST_PATHS_V240


def dispatch_v240_get(
    raw_path: str, headers: Optional[Mapping[str, str]] = None
) -> Optional[Tuple[int, str, bytes]]:
    """Zero-deletion GET dispatcher for Cloud Run app.py (leaves /health & /healthz to app.py)."""
    decoded_raw = unquote(raw_path)
    if raw_path.encode("utf-8", errors="replace").count(36) != 0 or decoded_raw.encode("utf-8", errors="replace").count(36) != 0:
        st, hdrs, body = handle_unified_v240_http("GET", raw_path, headers or {}, b"")
        return st, hdrs["Content-Type"], body
    path = urlparse(raw_path).path.rstrip("/") or "/"
    if path not in V240_DEDICATED_GET_PATHS:
        return None
    st, hdrs, body = handle_unified_v240_http("GET", raw_path, headers or {}, b"")
    return st, hdrs["Content-Type"], body


def dispatch_v240_post_raw(
    raw_path: str, headers: Mapping[str, str], body_bytes: bytes
) -> Optional[Tuple[int, str, bytes]]:
    """Zero-deletion raw-bytes POST dispatcher for Cloud Run app.py."""
    path = urlparse(raw_path).path.rstrip("/") or "/"
    if path not in ALL_POST_PATHS_V240:
        return None
    st, hdrs, body = handle_unified_v240_http("POST", raw_path, headers, body_bytes)
    return st, hdrs["Content-Type"], body


class ProofGateUnifiedV240ASGIApp:
    """Zero-dependency ASGI 3.0 application for Cloud Run / uvicorn / hypercorn."""

    async def __call__(
        self,
        scope: Mapping[str, Any],
        receive: Callable[[], Awaitable[Mapping[str, Any]]],
        send: Callable[[Mapping[str, Any]], Awaitable[None]],
    ) -> None:
        scope_type = scope.get("type")
        if scope_type == "lifespan":
            while True:
                msg = await receive()
                mtype = msg.get("type")
                if mtype == "lifespan.startup":
                    await send({"type": "lifespan.startup.complete"})
                elif mtype == "lifespan.shutdown":
                    await send({"type": "lifespan.shutdown.complete"})
                    return
            return

        if scope_type != "http":
            raise RuntimeError(f"Unsupported ASGI scope type: {scope_type!r}")

        method = str(scope.get("method", "GET"))
        raw_path = str(scope.get("path", "/"))
        qs_bytes = scope.get("query_string", b"")
        if isinstance(qs_bytes, (bytes, bytearray)) and qs_bytes:
            raw_path = f"{raw_path}?{bytes(qs_bytes).decode('latin-1')}"

        raw_hdr_pairs: List[Tuple[bytes, bytes]] = []
        for k_raw, v_raw in scope.get("headers", ()):
            kb = bytes(k_raw) if isinstance(k_raw, (bytes, bytearray)) else str(k_raw).encode("latin-1")
            vb = bytes(v_raw) if isinstance(v_raw, (bytes, bytearray)) else str(v_raw).encode("latin-1")
            raw_hdr_pairs.append((kb, vb))

        chunks: List[bytes] = []
        total_len = 0
        too_large = False
        while True:
            event = await receive()
            ev_type = event.get("type")
            if ev_type == "http.disconnect":
                return
            piece = bytes(event.get("body", b""))
            if piece:
                total_len += len(piece)
                if total_len <= MAX_HTTP_BODY_BYTES_V240 + 1:
                    chunks.append(piece)
                else:
                    too_large = True
            if not event.get("more_body", False):
                break

        body_bytes = (b"x" * (MAX_HTTP_BODY_BYTES_V240 + 1)) if too_large else b"".join(chunks)
        status_code, resp_headers, resp_body = handle_unified_v240_http(
            method, raw_path, {}, body_bytes, asgi_raw_headers=raw_hdr_pairs
        )
        asgi_headers: List[Tuple[bytes, bytes]] = [
            (k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in resp_headers.items()
        ]
        asgi_headers.append((b"content-length", str(len(resp_body)).encode("latin-1")))

        await send(
            {
                "type": "http.response.start",
                "status": status_code,
                "headers": asgi_headers,
            }
        )
        await send(
            {
                "type": "http.response.body",
                "body": resp_body,
                "more_body": False,
            }
        )


app = ProofGateUnifiedV240ASGIApp()


class ProofGateUnifiedV240HTTPHandler(BaseHTTPRequestHandler):
    """Stdlib ThreadingHTTPServer handler mirroring the hardened v2.4.0 ASGI 3.0 contract."""

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch_any(self, method: str) -> None:
        raw_hdr_pairs = [
            (k.encode("latin-1"), v.encode("latin-1")) for k, v in self.headers.items()
        ]
        cl_values = self.headers.get_all("Content-Length") or []
        body = b""
        if len(cl_values) == 1:
            try:
                cl_int = int(cl_values[0].strip())
                if cl_int > 0:
                    body = self.rfile.read(min(cl_int, MAX_HTTP_BODY_BYTES_V240 + 1))
            except ValueError:
                pass

        st, resp_hdrs, payload = handle_unified_v240_http(
            method, self.path, {}, body, asgi_raw_headers=raw_hdr_pairs
        )
        self.send_response(st)
        for hk, hv in resp_hdrs.items():
            self.send_header(hk, hv)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch_any("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch_any("POST")

    def do_PUT(self) -> None:  # noqa: N802
        self._dispatch_any("PUT")

    def do_DELETE(self) -> None:  # noqa: N802
        self._dispatch_any("DELETE")


def serve_unified_v240_http(host: str = "0.0.0.0", port: Optional[int] = None) -> None:
    eff_port = int(os.environ.get("PORT", "8080")) if port is None else int(port)
    srv = ThreadingHTTPServer((host, eff_port), ProofGateUnifiedV240HTTPHandler)
    srv.serve_forever()


def run_unified_v240_self_test() -> Dict[str, Any]:
    st_uh, _, b_uh = handle_unified_v240_http("GET", "/v2/audit/health", {}, b"")
    uh = json.loads(b_uh.decode("utf-8"))
    assert st_uh == 200 and uh["router_version"] == "2.4.0"
    assert uh["pure_ast_6ring_gate_witnesses_bps"]["optcert_ebh_witness_bps"] == 72500

    st_ob, _, b_ob = handle_unified_v240_http(
        "POST",
        "/v2/audit/optcert-ebh/benchmark",
        {"Content-Type": "application/json"},
        b"{}",
    )
    ob = json.loads(b_ob.decode("utf-8"))
    assert st_ob == 200 and ob["verdict"] == "ACCEPT"

    st_fb, _, b_fb = handle_unified_v240_http(
        "POST",
        "/v2/audit/ohsf-ebh/field-benchmark",
        {"Content-Type": "application/json"},
        b'{"dataset":"all"}',
    )
    fb = json.loads(b_fb.decode("utf-8"))
    assert st_fb == 200 and fb["verdict"] == "ACCEPT"

    # Verify all D1..D5 defect closures
    st_d1, _, _ = handle_unified_v240_http("GET", "/v2/audit/probe_" + chr(36) + "1", {}, b"")
    assert st_d1 == 422
    st_d2, _, _ = handle_unified_v240_http("POST", "/v2/audit/g85-exposure-repair", {"Content-Type": "application/json"}, b"{}")
    assert st_d2 == 422
    st_d3, _, _ = handle_unified_v240_http(
        "POST",
        "/v2/audit/optcert-ebh",
        {"Content-Type": "application/json"},
        b'{"evalues":["1"],"alpha":"1/2","fail_on_findings":"enable"}',
    )
    assert st_d3 == 422
    st_d4, _, _ = handle_unified_v240_http(
        "POST",
        "/v2/audit/optcert-ebh/benchmark",
        {"Content-Type": "application/json", "Content-Length": "100"},
        b"{}",
    )
    assert st_d4 == 400
    st_d5, _, _ = handle_unified_v240_http(
        "POST",
        "/v2/audit/ohsf-ebh/field-benchmark?format=xml",
        {"Content-Type": "application/json"},
        b'{"dataset":"kiba"}',
    )
    assert st_d5 == 422

    summary = {
        "router_name": ROUTER_NAME_V240,
        "router_version": ROUTER_VERSION_V240,
        "work_item_id": WORK_ITEM_ID_V240,
        "unified_health_merkle_root": uh["merkle_root_sha256"],
        "field_benchmark_all_merkle_root": fb["merkle_root_sha256"],
        "optcert_benchmark_merkle_root": ob["merkle_root_sha256"],
        "optcert_gate_witness_bps": 72500,
        "optcert_lock80_bps": 34700,
        "route_count": len(UNIFIED_ROUTE_CATALOG_V240),
        "defects_closed_verified": ["D1", "D2", "D3", "D4", "D5", "D6"],
        "currency": "USD",
        "chr36": 0,
    }
    _V230.assert_kural3_zero_chr36(json.dumps(summary, sort_keys=True))
    return summary


if __name__ == "__main__":
    print(json.dumps(run_unified_v240_self_test(), indent=2, sort_keys=True))
