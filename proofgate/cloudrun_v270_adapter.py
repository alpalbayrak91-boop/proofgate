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

from proofgate import live_v250_trilogy6_reforge_unified_router as _v250
from proofgate import live_v260_trilogy6_parserdiff_unified_router as _v260
from proofgate import live_v270_bartleby_specguard_unified_router as _v270

_v240 = _v250._V240_MOD

_CLOUDRUN_RAW_POST_PATHS = set(
    _v240._V230.OHSF_POST_AUDIT_PATHS
    + _v240._V230.OHSF_POST_FIELD_BENCHMARK_PATHS
    + _v240._V230.G85_POST_AUDIT_PATHS
    + _v240._V230.G85_POST_BENCHMARK_PATHS
    + _v240.OPTCERT_POST_AUDIT_PATHS
    + _v240.OPTCERT_POST_BENCHMARK_PATHS
    + _v250.V250_NEW_POST_PATHS
    + _v260.V260_OWNED_POST_PATHS
    + _v270.SPECGUARD_POST_PATHS_V270
    + _v270.BARTLEBY_POST_PATHS_V270
    + _v270.BRIAR_GUARDED_POST_PATHS_V270
    + _v270.COMPASS_G31_POST_PATHS_V270
    + _v270.META_V2_POST_PATHS_V270
)

_CLOUDRUN_GET_OR_405_PATHS = (
    set(_v240.V240_DEDICATED_GET_PATHS)
    | set(_v250.V250_NEW_GET_PATHS)
    | set(_v260.V260_OWNED_GET_PATHS)
    | set(_v270.SPECGUARD_GET_PATHS_V270)
    | set(_v270.BARTLEBY_GET_PATHS_V270)
    | set(_v270.COMPASS_G31_GET_PATHS_V270)
    | set(_v270.META_V2_GET_PATHS_V270)
    | _CLOUDRUN_RAW_POST_PATHS
) - set(_v240._V230.BRIAR_GET_HEALTH_PATHS + _v240._V230.BRIAR_GET_RULES_PATHS) - {"/health", "/healthz"}


def _is_guarded_audit_prefix(raw_path: str) -> bool:
    return (
        raw_path.startswith("/v1/audit")
        or raw_path.startswith("/v2/audit")
        or raw_path.startswith("/check-")
    )


def dispatch_v240_cloudrun_get(raw_path: str, headers_obj: Any) -> Optional[Tuple[int, str, bytes]]:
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
        (
            set(_v240.V240_DEDICATED_GET_PATHS)
            | set(_v250.V250_NEW_GET_PATHS)
            | set(_v260.V260_OWNED_GET_PATHS)
            | set(_v270.SPECGUARD_GET_PATHS_V270)
            | set(_v270.BARTLEBY_GET_PATHS_V270)
    | set(_v270.COMPASS_G31_GET_PATHS_V270)
    | set(_v270.META_V2_GET_PATHS_V270)
        )
        - set(_v240._V230.BRIAR_GET_HEALTH_PATHS + _v240._V230.BRIAR_GET_RULES_PATHS)
        - {"/health", "/healthz"}
    )


def dispatch_v240_cloudrun_post_handler(handler: Any) -> Tuple[int, str, bytes]:
    return _v270.dispatch_v270_cloudrun_post_handler(handler)
