#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate G90-G93 Cloud Run Hardened ASGI 3.0 & GitHub Action SARIF 2.1.0 Bridge.

Connects proofgate/g90_g93_unified_asgi_registry.py (unified_g90_g93_asgi_app)
to the proofgate-live Cloud Run surface and GitHub Code Scanning SARIF 2.1.0 CI:

  - CR-H1: KURAL-3 ASCII-36 (0x24) pre-gate on raw/decoded URI, query, and body.
  - CR-H2: RFC 9112 Sec 6.3 single-header uniqueness (Content-Length, Content-Type,
           Transfer-Encoding), TE+CL smuggling rejection, and exact CL == len(body).
  - CR-H3: RFC 8259 strict duplicate JSON key rejection (prevents gate shadowing).
  - CR-H4: ASGI 3.0 lifespan support, /v1/audit/pr/sarif & /v1/audit/pr/rules,
           strict boolean/format query & body parsing, zero-deletion Cloud Run hooks.
  - CR-H5: RFC 6962 domain-separated Merkle root (0x00 leaf / 0x01 node) over the
           4 gate receipts embedded into SARIF 2.1.0 properties & invocations.
  - CR-H6: Pure-AST zero-call (co_names == ()) 5-ring cyclic supermodular CI release
           gate over [60..100]^5 -> [8000..76000] bps (Hessian = +3 bps).

Work Item : IS-K4-PROOFGATE-G90-G93-CLOUDRUN-SARIF-BRIDGE-20261129
Package   : SAAT-workerk-202611292135 | Topic: KONU-4-ONCU-ARGE-VITRIN
Compliance: Pure Python 3.11+ stdlib only, 0 chr(36) bytes, USD only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Sequence, Tuple
from urllib.parse import parse_qs, unquote, urlparse

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from proofgate.g90_g93_unified_asgi_registry import (
    FLOOR_PENALTY,
    GATE_CATALOG,
    MAX_BODY_BYTES,
    QUORUM_SCORE_MAX,
    QUORUM_SCORE_MIN,
    REGISTERED_GATE_IDS,
    REGISTRY_ENDPOINTS,
    REGISTRY_VERSION,
    canonical_json_bytes,
    evaluate_pr_quorum_payload,
    handle_unified_http_request,
    unified_pr_quorum_gate,
)
from proofgate.g91_proteus_reforge_adaptr4j_gate import (
    g91_pure_ast_6ring_gate,
    verify_pure_ast_zero_call,
)
from proofgate.g92_reprocue_smartlens_skillslift_gate import g92_pure_ast_6ring_gate
from proofgate.g93_ghostapi_crosscheck_ax_thmhash_gate import g93_pure_ast_6ring_gate

BRIDGE_NAME = "ProofGate-G90-G93-CloudRun-SARIF-Bridge"
BRIDGE_VERSION = "1.0.0"
WORK_ITEM_ID = "IS-K4-PROOFGATE-G90-G93-CLOUDRUN-SARIF-BRIDGE-20261129"
PACKAGE_CODE = "SAAT-workerk-202611292135"
TOPIC_ID = "KONU-4-ONCU-ARGE-VITRIN"

CI_BOOL_PENALTY = -38000
CI_NONINT_PENALTY = -34000
CI_FLOOR_PENALTY = -30000
CI_SCORE_MIN = 8000
CI_SCORE_LOCK80 = 36000
CI_SCORE_MAX = 76000

BRIDGE_EXTRA_GET_PATHS: Tuple[str, ...] = (
    "/v1/audit/pr/rules",
    "/v1/audit/pr/health",
)
BRIDGE_EXTRA_POST_PATHS: Tuple[str, ...] = (
    "/v1/audit/pr/sarif",
)

BRIDGE_DEDICATED_GET_PATHS: Tuple[str, ...] = (
    "/v1/registry",
    "/v1/health",
    "/v1/health/g91",
    "/v1/health/g92",
    "/v1/health/g93",
    "/v1/audit/g90/health",
    "/v1/audit/g90/rules",
    "/v1/audit/g90/benchmark",
    *BRIDGE_EXTRA_GET_PATHS,
)

BRIDGE_ALL_GET_PATHS: Tuple[str, ...] = ("/health", "/healthz") + BRIDGE_DEDICATED_GET_PATHS

BRIDGE_ALL_POST_PATHS: Tuple[str, ...] = (
    "/v1/audit/g90",
    "/v1/audit/g90/sarif",
    "/v1/audit/g91",
    "/v1/audit/g92",
    "/v1/audit/g93",
    "/v1/audit/pr",
    *BRIDGE_EXTRA_POST_PATHS,
)

BRIDGE_ROUTE_CATALOG: Tuple[str, ...] = (
    "GET /healthz",
    "GET /v1/registry",
    "GET /v1/health",
    "GET /v1/audit/pr/health",
    "GET /v1/audit/pr/rules",
    "POST /v1/audit/pr",
    "POST /v1/audit/pr/sarif",
    "GET /v1/audit/g90/health",
    "GET /v1/audit/g90/rules",
    "GET /v1/audit/g90/benchmark",
    "POST /v1/audit/g90",
    "POST /v1/audit/g90/sarif",
    "GET /v1/health/g91",
    "POST /v1/audit/g91",
    "GET /v1/health/g92",
    "POST /v1/audit/g92",
    "GET /v1/health/g93",
    "POST /v1/audit/g93",
)

STRICT_SECURITY_HEADERS: Dict[str, str] = {
    "x-content-type-options": "nosniff",
    "x-frame-options": "DENY",
    "cache-control": "no-store",
    "x-proofgate-bridge": f"G90-G93-CloudRun-SARIF-v{BRIDGE_VERSION}",
}

SARIF_RULES_CATALOG: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-PR-QUORUM-G90-BLOCK",
        "name": "ProofGateG90VeratnRefactorCoiBlock",
        "shortDescription": {"text": "G90 VERA-TN / RefactorPlatform / COI-Reachability gate rejected PR."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2609.27386v1",
    },
    {
        "id": "PG-PR-QUORUM-G90-MISSING",
        "name": "ProofGateG90Missing",
        "shortDescription": {"text": "Required gate G90 was omitted from the PR audit bundle."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2609.27386v1",
    },
    {
        "id": "PG-PR-QUORUM-G91-BLOCK",
        "name": "ProofGateG91ProteusReforgeBlock",
        "shortDescription": {"text": "G91 Proteus-OT / REFORGE / AdaptR4j gate rejected PR."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2611.33227v1",
    },
    {
        "id": "PG-PR-QUORUM-G91-MISSING",
        "name": "ProofGateG91Missing",
        "shortDescription": {"text": "Required gate G91 was omitted from the PR audit bundle."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2611.33227v1",
    },
    {
        "id": "PG-PR-QUORUM-G92-BLOCK",
        "name": "ProofGateG92ReproCueSmartLensBlock",
        "shortDescription": {"text": "G92 ReproCue FSM / SmartLens / SkillsLift gate rejected PR."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2210.02410",
    },
    {
        "id": "PG-PR-QUORUM-G92-MISSING",
        "name": "ProofGateG92Missing",
        "shortDescription": {"text": "Required gate G92 was omitted from the PR audit bundle."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2210.02410",
    },
    {
        "id": "PG-PR-QUORUM-G93-BLOCK",
        "name": "ProofGateG93GhostApiCrossCheckBlock",
        "shortDescription": {"text": "G93 GhostAPI-V / CrossCheck / AX CAFE(S) / ThmHash gate rejected PR."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2611.33396v1",
    },
    {
        "id": "PG-PR-QUORUM-G93-MISSING",
        "name": "ProofGateG93Missing",
        "shortDescription": {"text": "Required gate G93 was omitted from the PR audit bundle."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2611.33396v1",
    },
)


# ---------------------------------------------------------------------------
# 1. Pure-AST Zero-Call (co_names == ()) 5-Ring CI SARIF Release Gate (CR-H6)
# ---------------------------------------------------------------------------

def g90_g93_ci_sarif_release_gate(s0, s1, s2, s3, s4):
    """Zero-call (co_names == ()) 5-ring cyclic supermodular CI SARIF release gate.

    Rings: (s0=pr_quorum, s1=cross_vendi, s2=sarif_schema, s3=merkle_receipt, s4=http_hardening).
    Domain: [60..100]^5 -> [8000..76000] bps.
    Penalties: bool -> -38000, non-int/OOB -> -34000, floor<60 -> -30000.
    Unit step >= +220 bps, cyclic adjacent mixed Hessian = +3 bps, non-adjacent = 0.
    """
    rings = (s0, s1, s2, s3, s4)
    for x in rings:
        if (x is True) or (x is False):
            return -38000
    zero = 0
    for x in rings:
        if x is None:
            return -34000
        if (x * zero) is not zero:
            return -34000
        if (x < 0) or (x > 100):
            return -34000
    for x in rings:
        if x < 60:
            return -30000
    d0 = s0 - 60
    d1 = s1 - 60
    d2 = s2 - 60
    d3 = s3 - 60
    d4 = s4 - 60
    linear = 220 * (d0 + d1 + d2 + d3 + d4)
    cyclic = 3 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d0)
    return 8000 + linear + cyclic


# ---------------------------------------------------------------------------
# 2. RFC 6962 Domain-Separated Merkle Tree (CR-H5) & Strict JSON / HTTP Guards
# ---------------------------------------------------------------------------

def rfc6962_leaf_hash(leaf_bytes: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + leaf_bytes).digest()


def rfc6962_node_hash(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def rfc6962_merkle_root(leaves: Sequence[bytes]) -> str:
    """Compute RFC 6962 Sec 2.1 MTH over a sequence of leaf byte strings."""
    n = len(leaves)
    if n == 0:
        return hashlib.sha256(b"").hexdigest()

    def _mth(slice_leaves: Sequence[bytes]) -> bytes:
        m = len(slice_leaves)
        if m == 1:
            return rfc6962_leaf_hash(slice_leaves[0])
        k = 1 << ((m - 1).bit_length() - 1)
        return rfc6962_node_hash(_mth(slice_leaves[:k]), _mth(slice_leaves[k:]))

    return _mth(leaves).hex()


def build_pr_merkle_certificate(pr_result: Mapping[str, Any]) -> Dict[str, Any]:
    """Build a 4-leaf RFC 6962 Merkle certificate across G90-G93 gate outcomes."""
    per_gate = pr_result.get("per_gate", {})
    leaves: List[bytes] = []
    leaf_hashes: Dict[str, str] = {}
    for gid in REGISTERED_GATE_IDS:
        entry = per_gate.get(gid, {})
        leaf_obj = {
            "gate_id": gid,
            "pr_id": pr_result.get("pr_id", ""),
            "commit_sha": pr_result.get("commit_sha", ""),
            "status": entry.get("status", "UNKNOWN"),
            "accepted": entry.get("accepted"),
            "gate_bps": entry.get("gate_bps"),
            "receipt_sha256": entry.get("receipt_sha256", ""),
        }
        leaf_bytes = canonical_json_bytes(leaf_obj)
        leaves.append(leaf_bytes)
        leaf_hashes[gid] = rfc6962_leaf_hash(leaf_bytes).hex()
    root_hex = rfc6962_merkle_root(leaves)
    return {
        "standard": "RFC-6962-Sec-2.1",
        "leaf_count": len(leaves),
        "leaf_order": list(REGISTERED_GATE_IDS),
        "leaf_hashes": leaf_hashes,
        "merkle_root_sha256": root_hex,
    }


def _assert_zero_chr36_bytes(raw: bytes) -> None:
    if raw.count(36) != 0:
        raise ValueError("KURAL-3 violation: ASCII-36 byte detected in output; write USD only.")


def _canon_safe_bytes(obj: Any) -> bytes:
    raw = canonical_json_bytes(obj)
    _assert_zero_chr36_bytes(raw)
    return raw


def strict_rfc8259_loads(body_bytes: bytes) -> Dict[str, Any]:
    """Strict UTF-8 RFC 8259 JSON object loader rejecting NaN/Inf and duplicate keys (CR-H3)."""
    text = body_bytes.decode("utf-8")

    def _reject_const(tok: str) -> Any:
        raise ValueError(f"NON_FINITE_JSON:{tok}")

    def _no_dup_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"DUPLICATE_JSON_KEY:{k}")
            out[k] = v
        return out

    data = json.loads(text, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const)
    if not isinstance(data, dict):
        raise ValueError("ROOT_NOT_OBJECT:JSON payload must be an object.")
    return data


def _normalize_singleton_headers(
    headers: Mapping[str, str],
    asgi_raw_headers: Optional[Sequence[Tuple[bytes, bytes]]] = None,
) -> Dict[str, str]:
    """Enforce RFC 9112 Sec 6.3 single-header uniqueness (CR-H2)."""
    protected = {"content-length", "content-type", "transfer-encoding"}
    out: Dict[str, str] = {}
    if asgi_raw_headers is not None:
        for k_b, v_b in asgi_raw_headers:
            k_low = k_b.decode("latin-1").strip().lower()
            v_str = v_b.decode("latin-1")
            if k_low in protected and k_low in out:
                raise ValueError(f"Duplicate HTTP security header '{k_low}' rejected (RFC 9112 Sec 6.3).")
            out[k_low] = v_str
        return out
    for k_s, v_s in headers.items():
        k_low = str(k_s).strip().lower()
        if k_low in protected and k_low in out:
            raise ValueError(f"Duplicate HTTP security header '{k_low}' rejected (RFC 9112 Sec 6.3).")
        out[k_low] = str(v_s)
    return out


def _parse_strict_bool(
    query: Mapping[str, List[str]],
    body_obj: Mapping[str, Any],
    name: str,
    default: bool,
) -> bool:
    q_val: Optional[bool] = None
    if name in query and query[name]:
        if len(query[name]) > 1:
            raise ValueError(f"Duplicate query parameter '{name}' rejected.")
        tok = query[name][0].strip().lower()
        if tok in ("true", "1"):
            q_val = True
        elif tok in ("false", "0"):
            q_val = False
        else:
            raise ValueError(f"Invalid boolean query parameter '{name}={query[name][0]}'.")
    b_val: Optional[bool] = None
    if name in body_obj:
        raw_b = body_obj[name]
        if not isinstance(raw_b, bool):
            raise ValueError(f"Body field '{name}' must be a strict JSON boolean.")
        b_val = raw_b
    if q_val is not None and b_val is not None and q_val != b_val:
        raise ValueError(f"Conflicting '{name}' between query string and JSON body.")
    if q_val is not None:
        return q_val
    if b_val is not None:
        return b_val
    return default


def _parse_strict_format(
    query: Mapping[str, List[str]],
    body_obj: Mapping[str, Any],
    default_fmt: str,
) -> str:
    q_fmt: Optional[str] = None
    if "format" in query and query["format"]:
        if len(query["format"]) > 1:
            raise ValueError("Duplicate query parameter 'format' rejected.")
        tok = query["format"][0].strip().lower()
        if tok not in ("json", "sarif"):
            raise ValueError(f"Unsupported format '{query['format'][0]}': expected 'json' or 'sarif'.")
        q_fmt = tok
    b_fmt: Optional[str] = None
    if "format" in body_obj and body_obj["format"] is not None:
        raw_f = body_obj["format"]
        if isinstance(raw_f, bool) or not isinstance(raw_f, str):
            raise ValueError("Field 'format' must be 'json' or 'sarif'.")
        tok = raw_f.strip().lower()
        if tok not in ("json", "sarif"):
            raise ValueError(f"Unsupported format '{raw_f}': expected 'json' or 'sarif'.")
        b_fmt = tok
    if q_fmt is not None and b_fmt is not None and q_fmt != b_fmt:
        raise ValueError("Conflicting 'format' between query string and JSON body.")
    return q_fmt or b_fmt or default_fmt


# ---------------------------------------------------------------------------
# 3. Enriched SARIF 2.1.0 & 5-Ring CI Release Score Builder
# ---------------------------------------------------------------------------

def _score_pr_for_ci_release(pr_result: Mapping[str, Any], merkle_cert: Mapping[str, Any]) -> Tuple[int, Dict[str, int]]:
    """Compute the 5-ring CI SARIF release gate score from PR quorum outputs."""
    merge_allow = pr_result.get("merge_decision") == "ALLOW"
    q_bps = pr_result.get("quorum_bps", FLOOR_PENALTY)
    if (not merge_allow) or (type(q_bps) is not int) or q_bps < QUORUM_SCORE_MIN:
        s0 = 0
    else:
        span = max(1, QUORUM_SCORE_MAX - QUORUM_SCORE_MIN)
        s0 = min(100, 60 + ((q_bps - QUORUM_SCORE_MIN) * 40) // span)

    vendi_obj = pr_result.get("cross_gate_vendi") or {}
    vs1 = float(vendi_obj.get("vs_1", 0.0) or 0.0)
    min_eig = float(vendi_obj.get("min_eigenvalue", -1.0) if vendi_obj.get("min_eigenvalue") is not None else -1.0)
    if min_eig < -1e-9 or vs1 < 2.50:
        s1 = 0
    else:
        # Map VS_1 in [2.50, 4.00] -> [60..100]
        s1 = min(100, 60 + int(round(((vs1 - 2.50) / 1.50) * 40.0)))

    sarif_ok = isinstance(pr_result.get("sarif"), Mapping) and pr_result["sarif"].get("version") == "2.1.0"
    s2 = 100 if (sarif_ok and len(SARIF_RULES_CATALOG) == 8) else 0

    root_hex = str(merkle_cert.get("merkle_root_sha256", ""))
    s3 = 100 if (len(root_hex) == 64 and merkle_cert.get("leaf_count") == 4) else 0

    s4 = 100  # Request passed CR-H1..CR-H4 pre-gates and zero-chr36 checks

    ci_bps = g90_g93_ci_sarif_release_gate(s0, s1, s2, s3, s4)
    rings = {
        "pr_quorum": s0,
        "cross_vendi": s1,
        "sarif_schema": s2,
        "merkle_receipt": s3,
        "http_hardening": s4,
    }
    return ci_bps, rings


import copy
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2


def build_enriched_pr_sarif_v210(
    pr_result: Mapping[str, Any],
    merkle_cert: Mapping[str, Any],
    ci_release_bps: int,
    ci_rings: Mapping[str, int],
) -> Dict[str, Any]:
    """Build GitHub Code Scanning compliant OASIS SARIF v2.1.0 document."""
    base_sarif = pr_result.get("sarif", {})
    base_runs = base_sarif.get("runs", []) if isinstance(base_sarif, Mapping) else []
    results = copy.deepcopy(list(base_runs[0].get("results", []))) if base_runs else []
    for _res in results:
        if not isinstance(_res, dict):
            continue
        for _loc in _res.get("locations", []):
            if not isinstance(_loc, dict):
                continue
            _pl = _loc.get("physicalLocation")
            if isinstance(_pl, dict):
                _al = _pl.get("artifactLocation")
                if isinstance(_al, dict) and "uri" in _al:
                    _al["uri"] = normalize_sarif_artifact_uri_v2(str(_al["uri"]))
    merge_allow = pr_result.get("merge_decision") == "ALLOW"

    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": BRIDGE_NAME,
                        "version": BRIDGE_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": list(SARIF_RULES_CATALOG),
                    }
                },
                "invocations": [
                    {
                        "executionSuccessful": bool(merge_allow),
                        "exitCode": 0 if merge_allow else 1,
                        "properties": {
                            "pr_id": pr_result.get("pr_id", ""),
                            "commit_sha": pr_result.get("commit_sha", ""),
                            "merge_decision": pr_result.get("merge_decision", "BLOCK"),
                            "quorum_bps": pr_result.get("quorum_bps", FLOOR_PENALTY),
                            "ci_release_bps": ci_release_bps,
                            "ci_rings": dict(ci_rings),
                            "pr_receipt_sha256": pr_result.get("pr_receipt_sha256", ""),
                            "rfc6962_merkle_root_sha256": merkle_cert.get("merkle_root_sha256", ""),
                            "failed_gates": list(pr_result.get("failed_gates", [])),
                            "currency": "USD",
                            "chr36": 0,
                        },
                    }
                ],
                "results": results,
            }
        ],
    }


def build_cloudrun_health_payload(endpoint: str = "/v1/audit/pr/health") -> Dict[str, Any]:
    """Certify all 6 pure-AST zero-call gates across G90-G93 + PR Quorum + CI Release."""
    st_base, _, body_base = handle_unified_http_request("GET", "/v1/health", {}, b"")
    base_h = json.loads(body_base.decode("utf-8")) if st_base == 200 else {"ok": False, "pure_ast_audits": {}}
    audits = dict(base_h.get("pure_ast_audits", {}))
    audits["ci_sarif_release"] = verify_pure_ast_zero_call(g90_g93_ci_sarif_release_gate)
    all_zero = all(bool(v.get("zero_co_names")) for v in audits.values()) and len(audits) == 6
    witnesses = {
        "pr_quorum_min_bps": unified_pr_quorum_gate(60, 60, 60, 60),
        "pr_quorum_max_bps": unified_pr_quorum_gate(100, 100, 100, 100),
        "ci_release_min_bps": g90_g93_ci_sarif_release_gate(60, 60, 60, 60, 60),
        "ci_release_lock80_bps": g90_g93_ci_sarif_release_gate(80, 80, 80, 80, 80),
        "ci_release_max_bps": g90_g93_ci_sarif_release_gate(100, 100, 100, 100, 100),
    }
    return {
        "ok": all_zero,
        "status": "ok" if all_zero else "degraded",
        "service": "proofgate-live",
        "bridge_name": BRIDGE_NAME,
        "bridge_version": BRIDGE_VERSION,
        "registry_version": REGISTRY_VERSION,
        "work_item_id": WORK_ITEM_ID,
        "package_code": PACKAGE_CODE,
        "topic": TOPIC_ID,
        "endpoint": endpoint,
        "hardening_controls": ["CR-H1", "CR-H2", "CR-H3", "CR-H4", "CR-H5", "CR-H6"],
        "registered_gates": list(REGISTERED_GATE_IDS),
        "pure_ast_audits": audits,
        "witnesses_bps": witnesses,
        "routes": list(BRIDGE_ROUTE_CATALOG),
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "chr36": 0,
    }


# ---------------------------------------------------------------------------
# 4. Hardened Cloud Run HTTP / ASGI 3.0 Handler & Zero-Deletion Hooks
# ---------------------------------------------------------------------------

def _json_resp(
    status_code: int,
    payload: Any,
    *,
    content_type: str = "application/json; charset=utf-8",
    extra_headers: Optional[Mapping[str, str]] = None,
) -> Tuple[int, Dict[str, str], bytes]:
    body = _canon_safe_bytes(payload)
    hdrs = dict(STRICT_SECURITY_HEADERS)
    hdrs["content-type"] = content_type
    hdrs["content-length"] = str(len(body))
    if extra_headers:
        for k, v in extra_headers.items():
            hdrs[k.lower()] = v
    return status_code, hdrs, body


def handle_g90_g93_cloudrun_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    asgi_raw_headers: Optional[Sequence[Tuple[bytes, bytes]]] = None,
) -> Tuple[int, Dict[str, str], bytes]:
    """Hardened Cloud Run HTTP dispatcher for ProofGate G90-G93 + /v1/audit/pr/sarif."""
    # CR-H1: Pre-gate raw & decoded URI/query for ASCII-36 before any echo
    decoded_uri = unquote(raw_path)
    if raw_path.encode("utf-8", errors="replace").count(36) != 0 or decoded_uri.encode("utf-8", errors="replace").count(36) != 0:
        return _json_resp(
            422,
            {
                "ok": False,
                "verdict": "REJECT",
                "error": "REJECT_KURAL3_CHR36_URI",
                "message": "KURAL-3 violation: forbidden ASCII-36 byte in request URI; write USD only.",
                "currency": "USD",
                "chr36": 0,
            },
        )

    # CR-H2: Enforce singleton security headers
    try:
        lower_hdrs = _normalize_singleton_headers(headers, asgi_raw_headers=asgi_raw_headers)
    except ValueError as exc:
        return _json_resp(
            400,
            {
                "ok": False,
                "verdict": "REJECT",
                "error": "BAD_DUPLICATE_HEADER",
                "message": str(exc).replace(chr(36), "USD "),
                "currency": "USD",
            },
        )

    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    norm_method = method.upper().strip()

    if path in BRIDGE_ALL_GET_PATHS:
        if norm_method != "GET":
            return _json_resp(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path})
        if path in ("/health", "/healthz", "/v1/audit/pr/health"):
            return _json_resp(200, build_cloudrun_health_payload(endpoint=path))
        if path == "/v1/audit/pr/rules":
            return _json_resp(
                200,
                {
                    "ok": True,
                    "bridge_version": BRIDGE_VERSION,
                    "sarif_version": "2.1.0",
                    "rule_count": len(SARIF_RULES_CATALOG),
                    "rules": list(SARIF_RULES_CATALOG),
                    "gates": GATE_CATALOG,
                    "currency": "USD",
                    "chr36": 0,
                },
            )
        # Delegate existing /v1/registry, /v1/health, /v1/health/g91..g93, /v1/audit/g90/*
        st, h, b = handle_unified_http_request("GET", path, lower_hdrs, b"")
        merged = {**STRICT_SECURITY_HEADERS, **{k.lower(): v for k, v in h.items()}}
        return st, merged, b

    if path not in BRIDGE_ALL_POST_PATHS:
        return _json_resp(
            404,
            {
                "ok": False,
                "error": "NOT_FOUND",
                "path": path,
                "routes": list(BRIDGE_ROUTE_CATALOG),
                "currency": "USD",
            },
        )

    if norm_method != "POST":
        return _json_resp(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path})

    # CR-H2: TE+CL smuggling & exact Content-Length check
    if "transfer-encoding" in lower_hdrs and "content-length" in lower_hdrs:
        return _json_resp(400, {"ok": False, "verdict": "REJECT", "error": "BAD_TE_CL_SMUGGLING", "currency": "USD"})

    if "content-length" in lower_hdrs:
        try:
            declared_cl = int(lower_hdrs["content-length"].strip())
            if declared_cl < 0:
                raise ValueError("negative")
        except ValueError:
            return _json_resp(400, {"ok": False, "verdict": "REJECT", "error": "BAD_CONTENT_LENGTH", "currency": "USD"})
        if declared_cl > MAX_BODY_BYTES:
            return _json_resp(413, {"ok": False, "error": "PAYLOAD_TOO_LARGE", "max_bytes": MAX_BODY_BYTES})
        if declared_cl != len(body_bytes):
            return _json_resp(
                400,
                {
                    "ok": False,
                    "verdict": "REJECT",
                    "error": "BAD_CONTENT_LENGTH_MISMATCH",
                    "declared_content_length": declared_cl,
                    "actual_body_bytes": len(body_bytes),
                    "currency": "USD",
                },
            )

    if len(body_bytes) > MAX_BODY_BYTES:
        return _json_resp(413, {"ok": False, "error": "PAYLOAD_TOO_LARGE", "max_bytes": MAX_BODY_BYTES})

    ctype = lower_hdrs.get("content-type", "").split(";", 1)[0].strip().lower()
    if ctype != "application/json":
        return _json_resp(
            415,
            {"ok": False, "error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"},
        )

    # CR-H1: Body ASCII-36 pre-gate
    if body_bytes.count(36) != 0:
        return _json_resp(
            422,
            {
                "ok": False,
                "verdict": "REJECT",
                "error": "REJECT_KURAL3_CHR36_BODY",
                "message": "KURAL-3 violation: forbidden ASCII-36 byte in request body; write USD only.",
                "currency": "USD",
                "chr36": 0,
            },
        )

    # CR-H3: Strict RFC 8259 duplicate-key & non-finite JSON rejection
    try:
        req_obj = strict_rfc8259_loads(body_bytes)
    except UnicodeDecodeError as exc:
        return _json_resp(400, {"ok": False, "error": "INVALID_UTF8", "message": str(exc)})
    except ValueError as exc:
        msg = str(exc).replace(chr(36), "USD ")
        if msg.startswith("DUPLICATE_JSON_KEY:"):
            return _json_resp(422, {"ok": False, "verdict": "REJECT", "error": "REJECT_DUPLICATE_JSON_KEY", "message": msg})
        if msg.startswith("NON_FINITE_JSON:"):
            return _json_resp(400, {"ok": False, "error": "NON_FINITE_JSON", "message": msg})
        if msg.startswith("ROOT_NOT_OBJECT:"):
            return _json_resp(400, {"ok": False, "error": "ROOT_NOT_OBJECT", "message": msg})
        return _json_resp(400, {"ok": False, "error": "MALFORMED_JSON", "message": msg})

    # Delegate individual gate POSTs to unified registry after CR-H1..CR-H3 checks
    if path not in ("/v1/audit/pr", "/v1/audit/pr/sarif"):
        st, h, b = handle_unified_http_request("POST", path, lower_hdrs, body_bytes)
        merged = {**STRICT_SECURITY_HEADERS, **{k.lower(): v for k, v in h.items()}}
        return st, merged, b

    # CR-H4: Strict format & fail_on_findings parsing for /v1/audit/pr and /v1/audit/pr/sarif
    query = parse_qs(parsed.query, keep_blank_values=True)
    default_fmt = "sarif" if path == "/v1/audit/pr/sarif" else "json"
    default_fail = True if path == "/v1/audit/pr/sarif" else False
    try:
        fmt = _parse_strict_format(query, req_obj, default_fmt=default_fmt)
        fail_on_findings = _parse_strict_bool(query, req_obj, "fail_on_findings", default_fail)
    except ValueError as exc:
        msg = str(exc).replace(chr(36), "USD ")
        err_code = "REJECT_UNSUPPORTED_FORMAT" if "format" in msg.lower() else "REJECT_INVALID_BOOLEAN_PARAM"
        return _json_resp(422, {"ok": False, "verdict": "REJECT", "error": err_code, "message": msg, "currency": "USD"})

    st_pr, pr_data = evaluate_pr_quorum_payload(req_obj)
    if st_pr != 200:
        return _json_resp(st_pr, pr_data)

    merkle_cert = build_pr_merkle_certificate(pr_data)
    ci_release_bps, ci_rings = _score_pr_for_ci_release(pr_data, merkle_cert)
    enriched_sarif = build_enriched_pr_sarif_v210(pr_data, merkle_cert, ci_release_bps, ci_rings)

    merge_decision = str(pr_data.get("merge_decision", "BLOCK"))
    http_status = 422 if (fail_on_findings and merge_decision != "ALLOW") else 200
    extra_hdrs = {
        "x-proofgate-gate": "G90-G93-PR-QUORUM",
        "x-proofgate-merge-decision": merge_decision,
        "x-proofgate-quorum-bps": str(pr_data.get("quorum_bps", FLOOR_PENALTY)),
        "x-proofgate-ci-release-bps": str(ci_release_bps),
        "x-proofgate-receipt-sha256": str(pr_data.get("pr_receipt_sha256", "")),
        "x-proofgate-merkle-root-sha256": str(merkle_cert["merkle_root_sha256"]),
    }

    if fmt == "sarif":
        return _json_resp(
            http_status,
            enriched_sarif,
            content_type="application/sarif+json; charset=utf-8",
            extra_headers=extra_hdrs,
        )

    enriched_json = dict(pr_data)
    enriched_json["bridge_version"] = BRIDGE_VERSION
    enriched_json["rfc6962_merkle_certificate"] = merkle_cert
    enriched_json["rfc6962_merkle_root_sha256"] = merkle_cert["merkle_root_sha256"]
    enriched_json["ci_release_bps"] = ci_release_bps
    enriched_json["ci_rings"] = ci_rings
    enriched_json["sarif"] = enriched_sarif
    enriched_json["currency"] = "USD"
    enriched_json["chr36"] = 0
    return _json_resp(http_status, enriched_json, extra_headers=extra_hdrs)


def dispatch_g90_g93_get(
    raw_path: str, headers: Optional[Mapping[str, str]] = None
) -> Optional[Tuple[int, str, bytes]]:
    """Zero-deletion Cloud Run GET hook for deploy/proofgate_live/app.py (leaves /health & /v2/* untouched)."""
    decoded = unquote(raw_path)
    path = urlparse(raw_path).path.rstrip("/") or "/"
    if path not in BRIDGE_DEDICATED_GET_PATHS:
        return None
    if raw_path.encode("utf-8", errors="replace").count(36) != 0 or decoded.encode("utf-8", errors="replace").count(36) != 0:
        st, hdrs, body = handle_g90_g93_cloudrun_http("GET", raw_path, headers or {}, b"")
        return st, hdrs["content-type"], body
    st, hdrs, body = handle_g90_g93_cloudrun_http("GET", raw_path, headers or {}, b"")
    return st, hdrs["content-type"], body


def dispatch_g90_g93_post_raw(
    raw_path: str, headers: Mapping[str, str], body_bytes: bytes
) -> Optional[Tuple[int, str, bytes]]:
    """Zero-deletion Cloud Run POST hook for deploy/proofgate_live/app.py (leaves /v2/* untouched)."""
    path = urlparse(raw_path).path.rstrip("/") or "/"
    if path not in BRIDGE_ALL_POST_PATHS:
        return None
    st, hdrs, body = handle_g90_g93_cloudrun_http("POST", raw_path, headers, body_bytes)
    return st, hdrs["content-type"], body


class ProofGateG90G93CloudRunASGIApp:
    """Zero-dependency ASGI 3.0 application with lifespan support for Cloud Run / uvicorn."""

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
            return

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
        oversized = False
        while True:
            event = await receive()
            if event.get("type") == "http.disconnect":
                return
            chunk = event.get("body", b"") or b""
            if isinstance(chunk, str):
                chunk = chunk.encode("utf-8")
            total_len += len(chunk)
            if total_len > MAX_BODY_BYTES:
                oversized = True
            else:
                chunks.append(bytes(chunk))
            if not event.get("more_body", False):
                break

        body_bytes = (b"x" * (MAX_BODY_BYTES + 1)) if oversized else b"".join(chunks)
        status_code, resp_hdrs, resp_body = handle_g90_g93_cloudrun_http(
            method, raw_path, {}, body_bytes, asgi_raw_headers=raw_hdr_pairs
        )
        asgi_headers = [(k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in resp_hdrs.items()]
        await send({"type": "http.response.start", "status": status_code, "headers": asgi_headers})
        await send({"type": "http.response.body", "body": resp_body, "more_body": False})


app = ProofGateG90G93CloudRunASGIApp()


class ProofGateG90G93HTTPHandler(BaseHTTPRequestHandler):
    """Stdlib ThreadingHTTPServer handler mirroring the Cloud Run ASGI 3.0 contract."""

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        raw_hdrs = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in self.headers.items()]
        cl_vals = self.headers.get_all("Content-Length") or []
        body = b""
        if len(cl_vals) == 1:
            try:
                cl_int = int(cl_vals[0].strip())
                if cl_int > 0:
                    body = self.rfile.read(min(cl_int, MAX_BODY_BYTES + 1))
            except ValueError:
                pass
        st, resp_hdrs, payload = handle_g90_g93_cloudrun_http(
            method, self.path, {}, body, asgi_raw_headers=raw_hdrs
        )
        self.send_response(st)
        for hk, hv in resp_hdrs.items():
            self.send_header(hk, hv)
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch("POST")


def serve_g90_g93_cloudrun_http(host: str = "0.0.0.0", port: Optional[int] = None) -> None:
    eff_port = int(os.environ.get("PORT", "8080")) if port is None else int(port)
    srv = ThreadingHTTPServer((host, eff_port), ProofGateG90G93HTTPHandler)
    srv.serve_forever()


# ---------------------------------------------------------------------------
# 5. GitHub Action SARIF 2.1.0 CI CLI Runner
# ---------------------------------------------------------------------------

def render_github_step_summary(result_json: Mapping[str, Any]) -> str:
    """Render a concise Markdown PR table for GITHUB_STEP_SUMMARY (0 chr(36), USD only)."""
    decision = str(result_json.get("merge_decision", "BLOCK"))
    pr_id = str(result_json.get("pr_id", "unknown"))
    commit_sha = str(result_json.get("commit_sha", ""))[:12]
    quorum_bps = result_json.get("quorum_bps", FLOOR_PENALTY)
    ci_bps = result_json.get("ci_release_bps", CI_FLOOR_PENALTY)
    receipt = str(result_json.get("pr_receipt_sha256", ""))[:16]
    merkle = str(result_json.get("rfc6962_merkle_root_sha256", ""))[:16]
    vendi = result_json.get("cross_gate_vendi") or {}
    vs1 = vendi.get("vs_1", 0.0)
    per_gate = result_json.get("per_gate", {})

    lines = [
        f"## ProofGate G90-G93 PR Quorum Report (`{decision}`)",
        "",
        f"- **PR:** `{pr_id}` | **Commit:** `{commit_sha}` | **Cost:** `0.0000 USD`",
        f"- **PR Quorum:** `{quorum_bps} bps` | **CI Release Gate:** `{ci_bps} bps` | **Cross-Gate Vendi VS_1:** `{vs1:.4f}`",
        f"- **PR Receipt SHA-256:** `{receipt}...` | **RFC 6962 Merkle Root:** `{merkle}...`",
        "",
        "| Gate | Status | HTTP | Gate Score (bps) | Ring [60..100] |",
        "| --- | --- | --- | --- | --- |",
    ]
    for gid in REGISTERED_GATE_IDS:
        g = per_gate.get(gid, {})
        lines.append(
            f"| `{gid.upper()}` | `{g.get('status', 'UNKNOWN')}` | `{g.get('http_status', 0)}` "
            f"| `{g.get('gate_bps', FLOOR_PENALTY)}` | `{g.get('normalized_ring_score', 0)}` |"
        )
    text = "\n".join(lines) + "\n"
    _assert_zero_chr36_bytes(text.encode("utf-8"))
    return text


def run_github_action_sarif_cli(argv: Optional[Sequence[str]] = None) -> int:
    """GitHub Action entrypoint: audit PR bundle -> SARIF 2.1.0 + GITHUB_OUTPUT + STEP_SUMMARY.

    Exit codes: 0 = ALLOW, 1 = BLOCK (fail-closed), 2 = input/security error.
    """
    parser = argparse.ArgumentParser(description="ProofGate G90-G93 GitHub Action SARIF 2.1.0 Runner")
    parser.add_argument("--bundle", required=True, help="Path to PR audit bundle JSON file")
    parser.add_argument("--sarif-out", default="proofgate_g90_g93.sarif", help="Output SARIF 2.1.0 file path")
    parser.add_argument("--receipt-out", default="", help="Optional full JSON receipt output path")
    parser.add_argument("--summary-out", default="", help="Optional Markdown summary path (falls back to GITHUB_STEP_SUMMARY)")
    parser.add_argument("--github-output", default="", help="Optional key=value output path (falls back to GITHUB_OUTPUT)")
    parser.add_argument("--min-quorum-bps", type=int, default=None, help="Override min_quorum_score_bps")
    parser.add_argument("--no-fail-on-block", action="store_true", help="Return exit 0 even on BLOCK (report-only mode)")
    args = parser.parse_args(argv)

    bundle_path = Path(args.bundle)
    if not bundle_path.is_file():
        print(json.dumps({"ok": False, "error": "BUNDLE_NOT_FOUND", "path": str(bundle_path)}), file=sys.stderr)
        return 2

    raw_bytes = bundle_path.read_bytes()
    if raw_bytes.count(36) != 0:
        print(json.dumps({"ok": False, "error": "REJECT_KURAL3_CHR36_BUNDLE", "currency": "USD"}), file=sys.stderr)
        return 2

    try:
        parsed_bundle = strict_rfc8259_loads(raw_bytes)
    except (UnicodeDecodeError, ValueError) as exc:
        print(json.dumps({"ok": False, "error": "INVALID_BUNDLE_JSON", "message": str(exc)}), file=sys.stderr)
        return 2

    if args.min_quorum_bps is not None:
        parsed_bundle["min_quorum_score_bps"] = args.min_quorum_bps

    req_bytes = _canon_safe_bytes(parsed_bundle)
    st, _, resp_bytes = handle_g90_g93_cloudrun_http(
        "POST",
        "/v1/audit/pr?format=json&fail_on_findings=false",
        {"Content-Type": "application/json", "Content-Length": str(len(req_bytes))},
        req_bytes,
    )
    if st != 200:
        print(resp_bytes.decode("utf-8"), file=sys.stderr)
        return 2

    result_json = json.loads(resp_bytes.decode("utf-8"))
    sarif_doc = result_json["sarif"]
    sarif_bytes = _canon_safe_bytes(sarif_doc)

    sarif_path = Path(args.sarif_out)
    sarif_path.parent.mkdir(parents=True, exist_ok=True)
    sarif_path.write_bytes(sarif_bytes)

    if args.receipt_out:
        rec_path = Path(args.receipt_out)
        rec_path.parent.mkdir(parents=True, exist_ok=True)
        rec_path.write_bytes(_canon_safe_bytes(result_json))

    summary_target = args.summary_out or os.environ.get("GITHUB_STEP_SUMMARY", "")
    if summary_target:
        sum_path = Path(summary_target)
        sum_path.parent.mkdir(parents=True, exist_ok=True)
        sum_path.write_text(render_github_step_summary(result_json), encoding="utf-8")

    gh_out_target = args.github_output or os.environ.get("GITHUB_OUTPUT", "")
    if gh_out_target:
        out_lines = [
            f"merge_decision={result_json['merge_decision']}",
            f"quorum_bps={result_json['quorum_bps']}",
            f"ci_release_bps={result_json['ci_release_bps']}",
            f"pr_receipt_sha256={result_json['pr_receipt_sha256']}",
            f"merkle_root_sha256={result_json['rfc6962_merkle_root_sha256']}",
            f"sarif_path={sarif_path.as_posix()}",
        ]
        gh_path = Path(gh_out_target)
        gh_path.parent.mkdir(parents=True, exist_ok=True)
        with gh_path.open("a", encoding="utf-8") as fh:
            fh.write("\n".join(out_lines) + "\n")

    allow = result_json.get("merge_decision") == "ALLOW"
    if allow or args.no_fail_on_block:
        return 0
    return 1


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "serve":
        serve_g90_g93_cloudrun_http()
    else:
        raise SystemExit(run_github_action_sarif_cli())
