#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Zero-deletion Cloud Run adapter for ProofGate-Live v2.7.0 Unified Router.

Package: SAAT-fsporkulubu9-202611300135 | Topic: KONU-4-ONCU-ARGE-VITRIN
KURAL-3 compliant: zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

from typing import Any, Optional, Tuple
from urllib.parse import urlparse

from proofgate import cloudrun_v272_portfolio_ci_router as _v272
from proofgate import live_v250_trilogy6_reforge_unified_router as _v250
from proofgate import live_v260_trilogy6_parserdiff_unified_router as _v260
from proofgate import live_v270_bartleby_specguard_unified_router as _v270

_v240 = _v250._V240_MOD
_v230 = getattr(_v240, "_V230", None) if _v240 is not None else None

_V240_POST_FALLBACK: Tuple[str, ...] = (
    (
        _v230.OHSF_POST_AUDIT_PATHS
        + _v230.OHSF_POST_FIELD_BENCHMARK_PATHS
        + _v230.G85_POST_AUDIT_PATHS
        + _v230.G85_POST_BENCHMARK_PATHS
    )
    if _v230 is not None
    else _v270.OHSF_GUARDED_POST_PATHS_V270
) + (
    (_v240.OPTCERT_POST_AUDIT_PATHS + _v240.OPTCERT_POST_BENCHMARK_PATHS)
    if _v240 is not None
    else ()
)

_V240_DEDICATED_GET_FALLBACK: Tuple[str, ...] = (
    _v240.V240_DEDICATED_GET_PATHS if _v240 is not None else ("/v2/audit/health",)
)

_BRIAR_GET_EXCLUSION: Tuple[str, ...] = (
    (_v230.BRIAR_GET_HEALTH_PATHS + _v230.BRIAR_GET_RULES_PATHS)
    if _v230 is not None
    else _v270.BRIAR_GUARDED_GET_PATHS_V270
)

_CLOUDRUN_RAW_POST_PATHS = set(
    _V240_POST_FALLBACK
    + _v250.V250_NEW_POST_PATHS
    + _v260.V260_OWNED_POST_PATHS
    + _v270.SPECGUARD_POST_PATHS_V270
    + _v270.BARTLEBY_POST_PATHS_V270
    + _v270.BRIAR_GUARDED_POST_PATHS_V270
    + getattr(_v270, "DECL_AXIOM_PARITY_POST_PATHS_V270", ())
    + getattr(_v270, "COMPASS_G31_POST_PATHS_V270", ())
    + _v270.META_V2_POST_PATHS_V270
    + _v272.PORTFOLIO_CI_POST_PATHS_V272
)

_CLOUDRUN_DEDICATED_GET_SET = (
    set(_V240_DEDICATED_GET_FALLBACK)
    | set(_v250.V250_NEW_GET_PATHS)
    | set(_v260.V260_OWNED_GET_PATHS)
    | set(_v270.SPECGUARD_GET_PATHS_V270)
    | set(_v270.BARTLEBY_GET_PATHS_V270)
    | set(getattr(_v270, "DECL_AXIOM_PARITY_GET_PATHS_V270", ()))
    | set(getattr(_v270, "COMPASS_G31_GET_PATHS_V270", ()))
    | set(_v270.META_V2_GET_PATHS_V270)
    | set(_v272.PORTFOLIO_CI_GET_PATHS_V272)
)

_CLOUDRUN_GET_OR_405_PATHS = (
    (_CLOUDRUN_DEDICATED_GET_SET | _CLOUDRUN_RAW_POST_PATHS)
    - set(_BRIAR_GET_EXCLUSION)
    - {"/health", "/healthz"}
)


def _is_guarded_audit_prefix(raw_path: str) -> bool:
    return (
        raw_path.startswith("/v1/audit")
        or raw_path.startswith("/v2/audit")
        or raw_path.startswith("/check-")
    )


def dispatch_v240_cloudrun_get(raw_path: str, headers_obj: Any) -> Optional[Tuple[int, str, bytes]]:
    v272_res = _v272.dispatch_v272_portfolio_get(raw_path)
    if v272_res is not None:
        return v272_res
    if _is_guarded_audit_prefix(raw_path) and _v260.has_multipass_uri_chr36_v260(raw_path):
        raw_hdrs = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in headers_obj.items()]
        st, resp_hdrs, body = _v270.handle_unified_v270_http("GET", raw_path, {}, b"", asgi_raw_headers=raw_hdrs)
        return st, resp_hdrs["Content-Type"], body
    norm = urlparse(raw_path).path.rstrip("/") or "/"
    if norm not in _CLOUDRUN_GET_OR_405_PATHS:
        return None
    raw_hdrs = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in headers_obj.items()]
    st, resp_hdrs, body = _v270.handle_unified_v270_http("GET", raw_path, {}, b"", asgi_raw_headers=raw_hdrs)
    return st, resp_hdrs["Content-Type"], body


def should_intercept_v240_raw_post(raw_path: str) -> bool:
    if _is_guarded_audit_prefix(raw_path) and _v260.has_multipass_uri_chr36_v260(raw_path):
        return True
    norm = urlparse(raw_path).path.rstrip("/") or "/"
    return norm in _CLOUDRUN_RAW_POST_PATHS or norm in (
        _CLOUDRUN_DEDICATED_GET_SET - set(_BRIAR_GET_EXCLUSION) - {"/health", "/healthz"}
    )


def dispatch_v240_cloudrun_post_handler(handler: Any) -> Tuple[int, str, bytes]:
    raw_path = getattr(handler, "path", "/")
    norm = urlparse(raw_path).path.rstrip("/") or "/"
    if norm in _v272.PORTFOLIO_CI_POST_PATHS_V272 or norm in _v272.PORTFOLIO_CI_GET_PATHS_V272:
        try:
            clen = int(handler.headers.get("Content-Length", "0"))
        except ValueError:
            clen = 0
        body = handler.rfile.read(min(clen, _v272.MAX_BUNDLE_BYTES_V272 + 16)) if clen > 0 else b""
        v272_post = _v272.dispatch_v272_portfolio_post(raw_path, body)
        if v272_post is not None:
            return v272_post
    return _v270.dispatch_v270_cloudrun_post_handler(handler)
