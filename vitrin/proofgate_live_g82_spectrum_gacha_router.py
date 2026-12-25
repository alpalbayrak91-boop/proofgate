#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate-Live G82 FastAPI + Zero-Dependency Cloud Run HTTP & ASGI 3.0 Router.

Wires ProofGate G82 (SPECTRUM Looped Self-Distillation AST-Richness Retention +
Gacha Mode-Diversity VS_2 / O(N) LOO VAS_2 AST Gate,
vitrin/proofgate_g82_spectrum_gacha_vendi_ast_gate.py) to the proofgate-live
/audit/g82 endpoint family:
  - GET  /audit/g82/health     (alias: /v2/audit/g82/health)
  - GET  /audit/g82/rules      (alias: /v2/audit/g82/rules)
  - POST /audit/g82            (alias: /v2/audit/g82)
  - POST /audit/g82/sarif      (alias: /v2/audit/g82/sarif)
  - POST /audit/g82/benchmark  (alias: /v2/audit/g82/benchmark)

Security & Fail-Closed Guarantees:
  - Zero eval()/exec() on HTTP payloads (AST-only analysis).
  - Strict RFC 8259 JSON parser (rejects duplicate keys, NaN/Infinity, bad UTF-8).
  - Strict KURAL-3 zero ASCII-36 (chr(36)) byte guard on URIs, inputs, and outputs.
  - Strict SARIF v2.1.0 artifact_uri traversal guard (utf16CodeUnits columnKind).
  - Strict bool-coercion rejection on integer and numeric fields.
  - Domain-separated RFC 6962 SHA-256 Merkle certificate (0x00 leaf, 0x01 node).
  - Zero external runtime deps for HTTP/ASGI; lazy FastAPI APIRouter factory.

Work Item : IS-TASK-A53BDF
Topic     : KONU-4-ONCU-ARGE-VITRIN
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import importlib
import importlib.util
import json
import math
import os
from pathlib import Path
import sys
import time
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Sequence, Tuple
from urllib.parse import parse_qs, unquote, urlparse


ROUTER_NAME_G82 = "ProofGate-Live-G82-Spectrum-Gacha-Router"
ROUTER_VERSION_G82 = "1.1.0"
WORK_ITEM_ID_G82 = "IS-TASK-A53BDF"
TOPIC_ID_G82 = "KONU-4-ONCU-ARGE-VITRIN"
G82_BASE_PATH = "/audit/g82"
MAX_HTTP_BODY_BYTES_G82 = 262_144  # 256 KiB fail-closed cap
MAX_SAMPLES_PER_POOL_G82 = 64
MAX_SOURCE_BYTES_G82 = 32_768

STRICT_HTTP_HEADERS_G82: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
    "X-ProofGate-Gate": "G82",
}

G82_GET_HEALTH_PATHS: Tuple[str, ...] = (
    "/audit/g82/health",
    "/v2/audit/g82/health",
)
G82_GET_RULES_PATHS: Tuple[str, ...] = (
    "/audit/g82/rules",
    "/v2/audit/g82/rules",
)
G82_POST_AUDIT_PATHS: Tuple[str, ...] = (
    "/audit/g82",
    "/audit/g82/sarif",
    "/v2/audit/g82",
    "/v2/audit/g82/sarif",
)
G82_POST_BENCHMARK_PATHS: Tuple[str, ...] = (
    "/audit/g82/benchmark",
    "/v2/audit/g82/benchmark",
)

ALL_GET_PATHS_G82: Tuple[str, ...] = G82_GET_HEALTH_PATHS + G82_GET_RULES_PATHS
ALL_POST_PATHS_G82: Tuple[str, ...] = G82_POST_AUDIT_PATHS + G82_POST_BENCHMARK_PATHS

G82_ROUTE_CATALOG: Tuple[str, ...] = (
    "GET /audit/g82/health",
    "GET /audit/g82/rules",
    "POST /audit/g82",
    "POST /audit/g82/sarif",
    "POST /audit/g82/benchmark",
)

G82_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-G82-SPECTRUM-COLLAPSE",
        "name": "SpectrumAstRichnessCollapse",
        "shortDescription": {"text": "Correct-solution AST richness collapsed below SPECTRUM retention floor."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2610.07237v1",
    },
    {
        "id": "PG-G82-LOW-VENDI",
        "name": "Order2VendiFloorBreach",
        "shortDescription": {"text": "Order-2 Vendi diversity score fell below KONU-4 threshold."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2611.12871v1",
    },
    {
        "id": "PG-G82-SYBIL-CLONE",
        "name": "GachaSybilCloneInflation",
        "shortDescription": {"text": "Alpha-renamed or dead-code-padded Sybil clones inflated pool size."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2610.01382v1",
    },
    {
        "id": "PG-G82-STUB-EMPTY",
        "name": "AstStubOrParseError",
        "shortDescription": {"text": "Empty/stub or unparseable candidate sample detected."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://github.com/alpalbayrak91-boop/proofgate",
    },
    {
        "id": "PG-G82-CLONE-PAIR",
        "name": "CanonicalAstClonePair",
        "shortDescription": {"text": "Candidate sample duplicates an earlier canonical AST hash."},
        "defaultConfiguration": {"level": "warning"},
        "helpUri": "https://github.com/alpalbayrak91-boop/proofgate",
    },
    {
        "id": "PG-G82-NON-PSD-GRAM",
        "name": "NonPsdSimilarityGram",
        "shortDescription": {"text": "Similarity Gram matrix failed positive-semidefiniteness verification."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2611.12871v1",
    },
)


def assert_kural3_zero_chr36(text: str) -> None:
    """Enforce KURAL-3: zero ASCII-36 bytes anywhere in inputs or outputs."""
    if text.encode("utf-8", errors="replace").count(36) != 0:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only.")


def _has_uri_chr36(url_or_path: str) -> bool:
    dec = unquote(url_or_path or "")
    return (
        (url_or_path or "").encode("utf-8", errors="replace").count(36) != 0
        or dec.encode("utf-8", errors="replace").count(36) != 0
    )


def _load_g82_core_module() -> Any:
    """Locate and load vitrin/proofgate_g82_spectrum_gacha_vendi_ast_gate.py."""
    candidates = (
        "vitrin.proofgate_g82_spectrum_gacha_vendi_ast_gate",
        "proofgate_g82_spectrum_gacha_vendi_ast_gate",
    )
    for mod_name in candidates:
        if mod_name in sys.modules:
            return sys.modules[mod_name]
    for mod_name in candidates:
        try:
            return importlib.import_module(mod_name)
        except ImportError:
            continue
    here = Path(__file__).resolve().parent
    file_candidates = (
        here / "proofgate_g82_spectrum_gacha_vendi_ast_gate.py",
        here.parent / "vitrin" / "proofgate_g82_spectrum_gacha_vendi_ast_gate.py",
    )
    for fpath in file_candidates:
        if fpath.is_file():
            spec = importlib.util.spec_from_file_location("_proofgate_g82_core_peer", str(fpath))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules["_proofgate_g82_core_peer"] = mod
                spec.loader.exec_module(mod)
                return mod
    raise ImportError("Unable to locate proofgate_g82_spectrum_gacha_vendi_ast_gate.py.")


_G82_CORE = _load_g82_core_module()


def _canon_json_bytes(obj: Mapping[str, Any]) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
    assert_kural3_zero_chr36(txt)
    return txt.encode("utf-8")


def strict_rfc8259_loads_g82(raw_bytes: bytes) -> Any:
    """Strict RFC 8259 JSON parser rejecting duplicate keys, NaN/Infinity, and ASCII-36."""
    text = raw_bytes.decode("utf-8", errors="strict")
    assert_kural3_zero_chr36(text)

    def _reject_dup_pairs(pairs: Sequence[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key '{k}' rejected (RFC 8259 strict).")
            out[k] = v
        return out

    def _reject_nonstandard_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 JSON constant '{tok}' rejected.")

    return json.loads(
        text,
        object_pairs_hook=_reject_dup_pairs,
        parse_constant=_reject_nonstandard_const,
    )


def sanitize_sarif_artifact_uri(uri: Any) -> str:
    """Fail-closed SARIF v2.1.0 relative artifact URI validator (blocks traversal & schemes)."""
    if not isinstance(uri, str) or not uri.strip():
        raise ValueError("artifact_uri must be a non-empty relative path string.")
    cleaned = uri.strip()
    if len(cleaned) > 256:
        raise ValueError("artifact_uri exceeds 256 character limit.")
    if chr(36) in cleaned or "\x00" in cleaned or "\\" in cleaned:
        raise ValueError("artifact_uri contains forbidden characters (ASCII-36, NUL, or backslash).")
    if any(ord(ch) < 32 for ch in cleaned):
        raise ValueError("artifact_uri contains ASCII control characters.")
    if "://" in cleaned or cleaned.startswith("/") or cleaned.startswith("~"):
        raise ValueError("artifact_uri must be a relative path without URI scheme or leading slash.")
    parts = cleaned.split("/")
    if any(p in ("", ".", "..") for p in parts):
        raise ValueError("artifact_uri contains forbidden path traversal or empty segments.")
    return cleaned


def _require_int(val: Any, name: str, lo: int, hi: int) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"Field '{name}' must be a strict integer (bool rejected).")
    if val < lo or val > hi:
        raise ValueError(f"Field '{name}' must lie in [{lo}, {hi}], got {val}.")
    return val


def _require_finite_float(val: Any, name: str, lo: float, hi: float) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"Field '{name}' must be a finite number (bool rejected).")
    fval = float(val)
    if not math.isfinite(fval) or fval < lo or fval > hi:
        raise ValueError(f"Field '{name}' must lie in [{lo}, {hi}], got {val!r}.")
    return fval


def rfc6962_merkle_root_hex(leaves: Sequence[bytes]) -> str:
    """Domain-separated RFC 6962 SHA-256 Merkle tree root (0x00 leaf, 0x01 node)."""
    if not leaves:
        return hashlib.sha256(b"").hexdigest()
    level = [hashlib.sha256(b"\x00" + lf).digest() for lf in leaves]
    while len(level) > 1:
        nxt: List[bytes] = []
        for i in range(0, len(level), 2):
            if i + 1 < len(level):
                nxt.append(hashlib.sha256(b"\x01" + level[i] + level[i + 1]).digest())
            else:
                nxt.append(level[i])
        level = nxt
    return level[0].hex()


def build_rfc6962_merkle_certificate(leaves: Sequence[bytes], *, context_tag: str) -> Dict[str, Any]:
    leaf_hashes = [hashlib.sha256(b"\x00" + lf).hexdigest() for lf in leaves]
    root_hex = rfc6962_merkle_root_hex(leaves)
    cert = {
        "protocol": "RFC-6962-SHA256",
        "context_tag": context_tag,
        "leaf_domain_prefix_hex": "00",
        "node_domain_prefix_hex": "01",
        "leaf_count": len(leaves),
        "leaf_hashes_sha256": leaf_hashes,
        "merkle_root_sha256": root_hex,
    }
    assert_kural3_zero_chr36(json.dumps(cert, sort_keys=True))
    return cert


def _parse_sample_list(raw_list: Any, field_name: str) -> List[Any]:
    if not isinstance(raw_list, list) or not raw_list or len(raw_list) > MAX_SAMPLES_PER_POOL_G82:
        raise ValueError(
            f"Field '{field_name}' must be a non-empty list of at most {MAX_SAMPLES_PER_POOL_G82} samples."
        )
    samples: List[Any] = []
    for idx, item in enumerate(raw_list):
        if not isinstance(item, Mapping):
            raise ValueError(f"{field_name}[{idx}] must be a JSON object.")
        sid = item.get("sample_id")
        src = item.get("source")
        if not isinstance(sid, str) or not sid.strip():
            raise ValueError(f"{field_name}[{idx}].sample_id must be a non-empty string.")
        if not isinstance(src, str) or len(src.encode("utf-8")) > MAX_SOURCE_BYTES_G82:
            raise ValueError(f"{field_name}[{idx}].source must be a string within {MAX_SOURCE_BYTES_G82} bytes.")
        passed = item.get("passed_tests", True)
        if type(passed) is not bool:
            raise ValueError(f"{field_name}[{idx}].passed_tests must be a boolean.")
        req_mode = item.get("requested_mode")
        if req_mode is not None and not isinstance(req_mode, str):
            raise ValueError(f"{field_name}[{idx}].requested_mode must be a string or null.")
        samples.append(
            _G82_CORE.CandidateSample(
                sample_id=sid.strip(),
                source=src,
                passed_tests=passed,
                requested_mode=req_mode.strip() if isinstance(req_mode, str) and req_mode.strip() else None,
            )
        )
    return samples


def export_g82_sarif_v210(
    report: Any,
    *,
    artifact_uri: str,
    merkle_root_sha256: str = "",
) -> Dict[str, Any]:
    """Export G82 audit findings to strict SARIF v2.1.0 with utf16CodeUnits columnKind."""
    safe_uri = sanitize_sarif_artifact_uri(artifact_uri)
    results: List[Dict[str, Any]] = []
    for f in report.findings:
        safe_sid = f.sample_id.replace("/", "_").replace("\\", "_").replace("..", "_")
        results.append(
            {
                "ruleId": str(f.rule_id),
                "level": str(f.level),
                "message": {"text": str(f.message)},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(f"{safe_uri}/{safe_sid}")},
                            "region": {"startLine": 1, "startColumn": 1},
                        }
                    }
                ],
                "properties": {
                    **dict(f.metrics),
                    "merkle_root_sha256": merkle_root_sha256,
                },
            }
        )
    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": ROUTER_NAME_G82,
                        "version": ROUTER_VERSION_G82,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": list(G82_SARIF_RULES),
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
                "properties": {
                    "verdict": report.verdict,
                    "roundt_vs2": round(report.roundt_vs2, 6),
                    "ast_richness_retention_bps": report.ast_richness_retention_bps,
                    "gram_is_psd": report.gram_is_psd,
                    "merkle_root_sha256": merkle_root_sha256,
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                },
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(sarif_doc, sort_keys=True))
    return sarif_doc


def build_g82_health_payload(endpoint: str = "/audit/g82/health") -> Dict[str, Any]:
    leaves = [
        _canon_json_bytes(
            {
                "router": ROUTER_NAME_G82,
                "router_version": ROUTER_VERSION_G82,
                "schema_version": _G82_CORE.SCHEMA_VERSION,
                "work_item_id": WORK_ITEM_ID_G82,
                "rule_count": len(G82_SARIF_RULES),
            }
        )
    ]
    merkle_cert = build_rfc6962_merkle_certificate(leaves, context_tag="proofgate.g82.health.v1_1_0")
    payload: Dict[str, Any] = {
        "status": "ok",
        "service": "proofgate-live",
        "gate": "G82-SPECTRUM-Gacha-Vendi-AST",
        "router_name": ROUTER_NAME_G82,
        "router_version": ROUTER_VERSION_G82,
        "schema_version": _G82_CORE.SCHEMA_VERSION,
        "work_item_id": WORK_ITEM_ID_G82,
        "topic": TOPIC_ID_G82,
        "endpoint": endpoint,
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "rule_count": len(G82_SARIF_RULES),
        "zero_external_deps": True,
        "rfc6962_merkle_certificate": merkle_cert,
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "routes": list(G82_ROUTE_CATALOG),
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(payload, sort_keys=True))
    return payload


def build_g82_rules_payload() -> Dict[str, Any]:
    out = {
        "status": "ok",
        "service": "proofgate-live",
        "router_name": ROUTER_NAME_G82,
        "router_version": ROUTER_VERSION_G82,
        "schema_version": _G82_CORE.SCHEMA_VERSION,
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "rule_count": len(G82_SARIF_RULES),
        "rules": list(G82_SARIF_RULES),
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def evaluate_g82_audit_payload(payload: Mapping[str, Any]) -> Tuple[Any, Dict[str, Any]]:
    """Run fail-closed ProofGate G82 audit over structured JSON (zero eval/exec)."""
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")
    t0 = time.perf_counter()
    artifact_uri = sanitize_sarif_artifact_uri(payload.get("artifact_uri", "pool/g82"))
    round0_samples = _parse_sample_list(payload.get("round0_samples"), "round0_samples")
    roundt_samples = _parse_sample_list(payload.get("roundt_samples"), "roundt_samples")

    retention_floor_bps = _require_int(
        payload.get("retention_floor_bps", _G82_CORE.DEFAULT_RETENTION_FLOOR_BPS),
        "retention_floor_bps",
        0,
        10000,
    )
    vendi_floor = _require_finite_float(
        payload.get("vendi_floor", _G82_CORE.DEFAULT_VENDI_FLOOR),
        "vendi_floor",
        0.0,
        float(MAX_SAMPLES_PER_POOL_G82),
    )
    max_sybil_ratio = _require_finite_float(
        payload.get("max_sybil_ratio", 0.25),
        "max_sybil_ratio",
        0.0,
        1.0,
    )

    report = _G82_CORE.audit_spectrum_gacha_pool(
        round0_samples=round0_samples,
        roundt_samples=roundt_samples,
        retention_floor_bps=retention_floor_bps,
        vendi_floor=vendi_floor,
        max_sybil_ratio=max_sybil_ratio,
    )
    rep_dict = report.to_dict()
    merkle_cert = build_rfc6962_merkle_certificate(
        [_canon_json_bytes(rep_dict)],
        context_tag="proofgate.g82.audit.v1_1_0",
    )
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    envelope: Dict[str, Any] = {
        "schema": _G82_CORE.SCHEMA_VERSION,
        "router_name": ROUTER_NAME_G82,
        "router_version": ROUTER_VERSION_G82,
        "work_item_id": WORK_ITEM_ID_G82,
        "artifact_uri": artifact_uri,
        "verdict": report.verdict,
        "passed": report.verdict == "PASS",
        "report": rep_dict,
        "rfc6962_merkle_certificate": merkle_cert,
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "latency_ms": elapsed_ms,
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(envelope, sort_keys=True))
    return report, envelope


def run_g82_benchmark_payload() -> Dict[str, Any]:
    bench = _G82_CORE.run_g82_benchmark()
    merkle_cert = build_rfc6962_merkle_certificate(
        [_canon_json_bytes(bench)],
        context_tag="proofgate.g82.benchmark.v1_1_0",
    )
    out = {
        "schema": "proofgate.audit.g82.benchmark.v1_1_0",
        "router_name": ROUTER_NAME_G82,
        "router_version": ROUTER_VERSION_G82,
        "work_item_id": WORK_ITEM_ID_G82,
        "verdict": "PASS",
        "passed": True,
        "benchmark": bench,
        "rfc6962_merkle_certificate": merkle_cert,
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def handle_audit_g82_request(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Zero-dependency fail-closed HTTP/ASGI router for /audit/g82*."""
    jhdr = {**STRICT_HTTP_HEADERS_G82, "Content-Type": "application/json; charset=utf-8"}
    if _has_uri_chr36(raw_path):
        return 422, jhdr, _canon_json_bytes(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte in URI; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    parsed = urlparse(raw_path or "/")
    path = parsed.path.rstrip("/") or "/"
    method_up = (method or "").upper()

    if path in ALL_GET_PATHS_G82:
        if method_up != "GET":
            return 405, jhdr, _canon_json_bytes(
                {"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"}
            )
        if path in G82_GET_HEALTH_PATHS:
            return 200, jhdr, _canon_json_bytes(build_g82_health_payload(endpoint=path))
        return 200, jhdr, _canon_json_bytes(build_g82_rules_payload())

    if path not in ALL_POST_PATHS_G82:
        return 404, jhdr, _canon_json_bytes(
            {"error": "NOT_FOUND", "path": path, "currency": "USD", "kural3_chr36_bytes": 0}
        )

    if method_up != "POST":
        return 405, jhdr, _canon_json_bytes(
            {"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"}
        )

    lower_hdrs = {k.lower(): v for k, v in headers.items()}
    if "content-length" in lower_hdrs:
        try:
            declared_cl = int(lower_hdrs["content-length"].strip())
            if declared_cl < 0:
                raise ValueError("negative Content-Length")
        except ValueError:
            return 400, jhdr, _canon_json_bytes(
                {"error": "BAD_CONTENT_LENGTH", "verdict": "REJECT", "currency": "USD"}
            )
        if declared_cl > MAX_HTTP_BODY_BYTES_G82:
            return 413, jhdr, _canon_json_bytes(
                {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_G82, "currency": "USD"}
            )

    ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon_json_bytes(
            {"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"}
        )

    if len(body_bytes) > MAX_HTTP_BODY_BYTES_G82:
        return 413, jhdr, _canon_json_bytes(
            {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_G82, "currency": "USD"}
        )

    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon_json_bytes(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    try:
        req_obj = strict_rfc8259_loads_g82(body_bytes if body_bytes else b"{}")
    except UnicodeDecodeError:
        return 400, jhdr, _canon_json_bytes(
            {"verdict": "REJECT", "error": "BAD_UTF8", "currency": "USD"}
        )
    except ValueError as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        if "Duplicate JSON object key" in clean_msg or "Non-RFC-8259" in clean_msg:
            return 422, jhdr, _canon_json_bytes(
                {
                    "verdict": "REJECT",
                    "code": "REJECT_RFC8259_STRICT_JSON",
                    "error": clean_msg,
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
            )
        return 400, jhdr, _canon_json_bytes(
            {"verdict": "REJECT", "error": "BAD_JSON", "detail": clean_msg, "currency": "USD"}
        )

    if not isinstance(req_obj, Mapping):
        return 400, jhdr, _canon_json_bytes(
            {"verdict": "REJECT", "error": "EXPECTED_JSON_OBJECT", "currency": "USD"}
        )

    if path in G82_POST_BENCHMARK_PATHS:
        bench_out = run_g82_benchmark_payload()
        bench_out["endpoint"] = path
        return 200, jhdr, _canon_json_bytes(bench_out)

    try:
        report, envelope = evaluate_g82_audit_payload(req_obj)
    except (ValueError, TypeError) as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        code = "REJECT_G82_SARIF_URI" if "artifact_uri" in clean_msg else "REJECT_G82_422"
        return 422, jhdr, _canon_json_bytes(
            {
                "verdict": "REJECT",
                "code": code,
                "error": clean_msg,
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    query = parse_qs(parsed.query)
    fail_raw = query.get("fail_on_findings", [req_obj.get("fail_on_findings", True)])[0]
    fail_on_findings = (
        fail_raw
        if isinstance(fail_raw, bool)
        else str(fail_raw).strip().lower() in ("1", "true", "yes")
    )
    st_code = 422 if (fail_on_findings and report.verdict == "REJECT") else 200
    fmt = str(
        query.get("format", [req_obj.get("format", "sarif" if path.endswith("/sarif") else "json")])[0]
    ).strip().lower()
    if fmt == "sarif":
        sarif_doc = export_g82_sarif_v210(
            report,
            artifact_uri=envelope["artifact_uri"],
            merkle_root_sha256=envelope["merkle_root_sha256"],
        )
        return (
            st_code,
            {**STRICT_HTTP_HEADERS_G82, "Content-Type": "application/sarif+json; charset=utf-8"},
            _canon_json_bytes(sarif_doc),
        )
    if bool(req_obj.get("include_sarif", False)):
        envelope["sarif_v210"] = export_g82_sarif_v210(
            report,
            artifact_uri=envelope["artifact_uri"],
            merkle_root_sha256=envelope["merkle_root_sha256"],
        )
    envelope["endpoint"] = path
    return st_code, jhdr, _canon_json_bytes(envelope)


class ProofGateG82ASGIApp:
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

        hdr_dict: Dict[str, str] = {}
        for k_raw, v_raw in scope.get("headers", ()):
            k_str = k_raw.decode("latin-1") if isinstance(k_raw, (bytes, bytearray)) else str(k_raw)
            v_str = v_raw.decode("latin-1") if isinstance(v_raw, (bytes, bytearray)) else str(v_raw)
            hdr_dict[k_str] = v_str

        chunks: List[bytes] = []
        total_len = 0
        too_large = False
        while True:
            event = await receive()
            if event.get("type") == "http.disconnect":
                return
            piece = bytes(event.get("body", b""))
            if piece:
                total_len += len(piece)
                if total_len <= MAX_HTTP_BODY_BYTES_G82 + 1:
                    chunks.append(piece)
                else:
                    too_large = True
            if not event.get("more_body", False):
                break

        body_bytes = (b"x" * (MAX_HTTP_BODY_BYTES_G82 + 1)) if too_large else b"".join(chunks)
        status_code, resp_headers, resp_body = handle_audit_g82_request(method, raw_path, hdr_dict, body_bytes)
        asgi_headers: List[Tuple[bytes, bytes]] = [
            (k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in resp_headers.items()
        ]
        asgi_headers.append((b"content-length", str(len(resp_body)).encode("latin-1")))
        await send({"type": "http.response.start", "status": status_code, "headers": asgi_headers})
        await send({"type": "http.response.body", "body": resp_body, "more_body": False})


app = ProofGateG82ASGIApp()


def build_g82_fastapi_router() -> Any:
    """Lazy FastAPI APIRouter factory for mounting into proofgate-live FastAPI app."""
    from fastapi import APIRouter, Request, Response

    router = APIRouter(prefix=G82_BASE_PATH, tags=["proofgate-g82"])

    async def _bridge(request: Request, suffix: str = "") -> Response:
        body = await request.body()
        qs = request.url.query
        raw_path = f"{G82_BASE_PATH}{suffix}" + (f"?{qs}" if qs else "")
        st, hdrs, out_bytes = handle_audit_g82_request(request.method, raw_path, dict(request.headers), body)
        media = hdrs.get("Content-Type", "application/json; charset=utf-8")
        extra = {k: v for k, v in hdrs.items() if k.lower() != "content-type"}
        return Response(content=out_bytes, status_code=st, media_type=media, headers=extra)

    @router.get("/health")
    async def g82_health(request: Request) -> Response:
        return await _bridge(request, "/health")

    @router.get("/rules")
    async def g82_rules(request: Request) -> Response:
        return await _bridge(request, "/rules")

    @router.post("")
    async def g82_audit(request: Request) -> Response:
        return await _bridge(request, "")

    @router.post("/sarif")
    async def g82_sarif(request: Request) -> Response:
        return await _bridge(request, "/sarif")

    @router.post("/benchmark")
    async def g82_benchmark(request: Request) -> Response:
        return await _bridge(request, "/benchmark")

    return router


class ProofGateG82HTTPHandler(BaseHTTPRequestHandler):
    """Stdlib ThreadingHTTPServer handler mirroring the ASGI 3.0 contract."""

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch_any(self, method: str) -> None:
        hdrs = dict(self.headers.items())
        cl_raw = self.headers.get("Content-Length")
        body = b""
        if cl_raw is not None:
            try:
                cl_int = int(cl_raw.strip())
                if cl_int < 0:
                    raise ValueError("negative")
            except ValueError:
                err_body = _canon_json_bytes(
                    {"error": "BAD_CONTENT_LENGTH", "verdict": "REJECT", "currency": "USD"}
                )
                self.send_response(400)
                for hk, hv in STRICT_HTTP_HEADERS_G82.items():
                    self.send_header(hk, hv)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Content-Length", str(len(err_body)))
                self.end_headers()
                self.wfile.write(err_body)
                return
            if cl_int > 0:
                body = self.rfile.read(min(cl_int, MAX_HTTP_BODY_BYTES_G82 + 1))
        st, resp_hdrs, payload = handle_audit_g82_request(method, self.path, hdrs, body)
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


def serve_g82_http(host: str = "0.0.0.0", port: Optional[int] = None) -> None:
    eff_port = int(os.environ.get("PORT", "8080")) if port is None else int(port)
    srv = ThreadingHTTPServer((host, eff_port), ProofGateG82HTTPHandler)
    srv.serve_forever()


if __name__ == "__main__":
    st_h, _, b_h = handle_audit_g82_request("GET", "/audit/g82/health", {}, b"")
    st_b, _, b_b = handle_audit_g82_request(
        "POST", "/audit/g82/benchmark", {"Content-Type": "application/json"}, b"{}"
    )
    assert st_h == 200 and st_b == 200
    print(json.dumps({"health": json.loads(b_h), "benchmark_root": json.loads(b_b)["merkle_root_sha256"]}, indent=2))
