#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate G91 ASGI 3.0 + FastAPI + OASIS SARIF v2.1.0 Router & CLI.

Package   : KOTA-K4-workerh-202611300450
Work Item : IS-K4-PGLIVE-V270-G91-SARIF-CI-20261130
Topic     : KONU-4-ONCU-ARGE-VITRIN
Compliance: Pure Python 3.11+ stdlib (optional FastAPI hook), zero ASCII-36 bytes (USD only).

Literature Foundations:
  1. Proteus-OT (Rashid, Hira & Rath, 2026, https://arxiv.org/abs/2611.33227v1)
  2. REFORGE 6-Stage Evidence Ledger (Hossain et al., 2026, https://arxiv.org/abs/2611.33748v1)
  3. AdaptR4j Denominator & Unit Guard (Barot & Borkhatariya, 2026, https://arxiv.org/abs/2611.32015v1)
  4. Schur-PSD Vendi Score (Friedman & Dieng, https://arxiv.org/abs/2210.02410)
  5. GitHub Code Scanning SARIF v2.1.0 Support
     (https://docs.github.com/en/code-security/reference/code-scanning/sarif-files/sarif-support)
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import argparse
import dataclasses
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
from pathlib import Path
import sys
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, unquote, urlparse

from proofgate.g91_proteus_reforge_adaptr4j_gate import (
    REFORGE_STAGES,
    g91_pure_ast_6ring_gate,
    run_g91_full_audit,
    verify_pure_ast_zero_call,
)

G91_ROUTER_NAME: str = "ProofGate-G91-Proteus-Reforge-AdaptR4j"
G91_ROUTER_VERSION: str = "1.1.0"
MAX_BODY_BYTES: int = 262_144

G91_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-G91-R001",
        "name": "proteus-ot/target-protocol-binding-mismatch",
        "shortDescription": {"text": "Proteus-OT import-level vendor/protocol binding mismatch"},
        "fullDescription": {
            "text": "Imported industrial/OT client symbol is invoked against an incompatible declared target hardware protocol."
        },
        "defaultConfiguration": {"level": "error"},
        "properties": {
            "tags": ["security", "correctness", "proteus-ot"],
            "precision": "very-high",
            "problem.severity": "error",
            "security-severity": "8.5",
        },
    },
    {
        "id": "PG-G91-R002",
        "name": "reforge/incomplete-or-failed-stage-evidence",
        "shortDescription": {"text": "REFORGE 6-stage verification ledger incomplete or failed"},
        "fullDescription": {
            "text": "One or more of the 6 orthogonal REFORGE verification stages is missing or lacks a passing evidence digest."
        },
        "defaultConfiguration": {"level": "error"},
        "properties": {
            "tags": ["correctness", "verification", "reforge"],
            "precision": "very-high",
            "problem.severity": "error",
        },
    },
    {
        "id": "PG-G91-R003",
        "name": "adaptr4j/invisible-rejection-denominator-illusion",
        "shortDescription": {"text": "AdaptR4j hidden rejection denominator gap exceeds threshold"},
        "fullDescription": {
            "text": "Rejected requests are omitted from error denominator, masking true system failure rate."
        },
        "defaultConfiguration": {"level": "error"},
        "properties": {
            "tags": ["reliability", "telemetry", "adaptr4j"],
            "precision": "high",
            "problem.severity": "error",
        },
    },
    {
        "id": "PG-G91-R004",
        "name": "adaptr4j/unit-factor-or-premature-breaker-slo-violation",
        "shortDescription": {"text": "AdaptR4j time-unit factor mismatch or premature circuit-breaker timeout below SLO"},
        "fullDescription": {
            "text": "Time/rate unit conversion ratio deviates from 1.0 or circuit-breaker timeout is set strictly below declared latency SLO."
        },
        "defaultConfiguration": {"level": "error"},
        "properties": {
            "tags": ["reliability", "configuration", "adaptr4j"],
            "precision": "very-high",
            "problem.severity": "error",
        },
    },
    {
        "id": "PG-G91-R005",
        "name": "vendi/schur-psd-diversity-collapse",
        "shortDescription": {"text": "Schur-PSD Vendi diversity score below 2.50 threshold"},
        "fullDescription": {
            "text": "Candidate portfolio exhibits diversity collapse (VS_2 < 2.50) under the Schur-squared cosine kernel."
        },
        "defaultConfiguration": {"level": "warning"},
        "properties": {
            "tags": ["diversity", "vendi", "portfolio"],
            "precision": "high",
            "problem.severity": "warning",
        },
    },
    {
        "id": "PG-G91-R006",
        "name": "lean4/kernel-integrity-floor-violation",
        "shortDescription": {"text": "Lean 4 formal integrity ring score below 60 floor"},
        "fullDescription": {
            "text": "Lean 4 kernel integrity ring score fell below the non-compensable 60 floor."
        },
        "defaultConfiguration": {"level": "error"},
        "properties": {
            "tags": ["security", "formal-verification", "lean4"],
            "precision": "very-high",
            "problem.severity": "error",
            "security-severity": "9.2",
        },
    },
)

_RULE_INDEX_MAP: Dict[str, int] = {r["id"]: idx for idx, r in enumerate(G91_SARIF_RULES)}


def has_chr36_anywhere(raw: bytes | str) -> bool:
    """Return True if ASCII-36 byte appears directly or after URL percent-decoding."""
    if isinstance(raw, bytes):
        if 36 in raw:
            return True
        text = raw.decode("utf-8", errors="replace")
    else:
        text = raw
    if chr(36) in text:
        return True
    cur = text
    for _ in range(3):
        nxt = unquote(cur)
        if chr(36) in nxt:
            return True
        if nxt == cur:
            break
        cur = nxt
    return False


def to_json_safe(obj: Any) -> Any:
    """Recursively convert frozen dataclasses, tuples, and sets into JSON-native structures."""
    if dataclasses.is_dataclass(obj) and not isinstance(obj, type):
        return {f.name: to_json_safe(getattr(obj, f.name)) for f in dataclasses.fields(obj)}
    if isinstance(obj, Mapping):
        return {str(k): to_json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [to_json_safe(x) for x in obj]
    if isinstance(obj, (set, frozenset)):
        return sorted(to_json_safe(x) for x in obj)
    return obj


def canonical_jcs_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON serialization (0 chr(36) verified)."""
    safe = to_json_safe(obj)
    raw = json.dumps(safe, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    if 36 in raw:
        raise ValueError("KURAL-3 violation: serialized payload contains ASCII-36 byte.")
    return raw


def parse_strict_json_object(raw_bytes: bytes) -> Tuple[Optional[Dict[str, Any]], Optional[Tuple[int, str, str]]]:
    """Parse UTF-8 JSON object while rejecting ASCII-36 and RFC 8259 duplicate keys."""
    if has_chr36_anywhere(raw_bytes):
        return None, (422, "REJECT_KURAL3_CHR36", "Payload contains forbidden ASCII-36 currency symbol.")

    def _no_dup_pairs(pairs: Sequence[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON key: {k}")
            out[k] = v
        return out

    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        return None, (400, "INVALID_UTF8", str(exc))
    try:
        parsed = json.loads(text, object_pairs_hook=_no_dup_pairs)
    except ValueError as exc:
        msg = str(exc)
        if "Duplicate JSON key" in msg:
            return None, (400, "DUPLICATE_JSON_KEY", msg)
        return None, (400, "INVALID_JSON", msg)
    if not isinstance(parsed, dict):
        return None, (400, "JSON_OBJECT_REQUIRED", "Top-level JSON value must be an object.")
    return parsed, None


def _strict_int(val: Any, field: str) -> int:
    if type(val) is not int:
        raise ValueError(f"Field '{field}' must be a strict int (bool/float rejected).")
    return val


def _strict_float(val: Any, field: str) -> float:
    if type(val) not in (int, float):
        raise ValueError(f"Field '{field}' must be a finite number (bool rejected).")
    fv = float(val)
    if not math.isfinite(fv):
        raise ValueError(f"Field '{field}' must be finite (NaN/Inf rejected).")
    return fv


def _normalize_artifact_uri(raw_uri: Optional[str]) -> str:
    if not raw_uri or not isinstance(raw_uri, str):
        return "candidate_source.py"
    cleaned = raw_uri.strip().replace("\\", "/")
    while cleaned.startswith("/"):
        cleaned = cleaned[1:]
    if not cleaned or ".." in cleaned.split("/") or "://" in cleaned:
        return "candidate_source.py"
    return cleaned


def _line_fingerprint(rule_id: str, uri: str, line: int, detail: str) -> str:
    seed = f"{rule_id}|{uri}|{line}|{detail}".encode("utf-8")
    return f"{hashlib.sha256(seed).hexdigest()[:16]}:1"


def evaluate_g91_payload(payload: Mapping[str, Any]) -> Tuple[int, Dict[str, Any]]:
    """Fail-closed validation and execution for ProofGate G91."""
    try:
        source = payload["source"]
        declared_target = payload["declared_target"]
        if not isinstance(source, str) or not source.strip():
            raise ValueError("Field 'source' must be a non-empty string.")
        if not isinstance(declared_target, str) or not declared_target.strip():
            raise ValueError("Field 'declared_target' must be a non-empty string.")
        if has_chr36_anywhere(source) or has_chr36_anywhere(declared_target):
            return 422, {"ok": False, "error": "REJECT_KURAL3_CHR36", "currency": "USD"}

        stage_evidence = payload["stage_evidence"]
        if not isinstance(stage_evidence, Mapping):
            raise ValueError("Field 'stage_evidence' must be a mapping.")

        total_requests = _strict_int(payload["total_requests"], "total_requests")
        admitted_requests = _strict_int(payload["admitted_requests"], "admitted_requests")
        failed_admitted = _strict_int(payload["failed_admitted"], "failed_admitted")
        unit_factor_ratio = _strict_float(payload["unit_factor_ratio"], "unit_factor_ratio")
        slo_latency_ms = _strict_float(payload["slo_latency_ms"], "slo_latency_ms")
        breaker_timeout_ms = _strict_float(payload["breaker_timeout_ms"], "breaker_timeout_ms")
        lean_integrity_score = _strict_int(
            payload.get("lean_integrity_score", 100), "lean_integrity_score"
        )
        if lean_integrity_score < 0 or lean_integrity_score > 100:
            raise ValueError("Field 'lean_integrity_score' must be in [0, 100].")

        candidate_vectors = payload["candidate_vectors"]
        if not isinstance(candidate_vectors, list) or not candidate_vectors:
            raise ValueError("Field 'candidate_vectors' must be a non-empty list.")
        clean_vectors: List[List[float]] = []
        for idx, row in enumerate(candidate_vectors):
            if not isinstance(row, list) or not row:
                raise ValueError(f"candidate_vectors[{idx}] must be a non-empty list.")
            clean_vectors.append([_strict_float(elem, f"candidate_vectors[{idx}]") for elem in row])

        binding_graph_arg: Optional[Dict[str, Set[str]]] = None
        if "binding_graph" in payload and payload["binding_graph"] is not None:
            raw_bg = payload["binding_graph"]
            if not isinstance(raw_bg, Mapping):
                raise ValueError("Field 'binding_graph' must be a mapping when provided.")
            binding_graph_arg = {}
            for pkg, targets in raw_bg.items():
                if not isinstance(pkg, str) or not isinstance(targets, list):
                    raise ValueError("binding_graph entries must map package strings to target lists.")
                binding_graph_arg[pkg] = {str(t).strip().lower() for t in targets}

        raw_result = run_g91_full_audit(
            source=source,
            declared_target=declared_target,
            stage_evidence=stage_evidence,
            total_requests=total_requests,
            admitted_requests=admitted_requests,
            failed_admitted=failed_admitted,
            unit_factor_ratio=unit_factor_ratio,
            slo_latency_ms=slo_latency_ms,
            breaker_timeout_ms=breaker_timeout_ms,
            candidate_vectors=clean_vectors,
            lean_integrity_score=lean_integrity_score,
            binding_graph=binding_graph_arg,
        )
        safe_result: Dict[str, Any] = to_json_safe(raw_result)
        safe_result["artifact_uri"] = _normalize_artifact_uri(payload.get("artifact_uri"))
        safe_result["router_version"] = G91_ROUTER_VERSION
        safe_result["currency"] = "USD"
        safe_result["chr36"] = 0
        jcs_digest = hashlib.sha256(canonical_jcs_bytes(safe_result)).hexdigest()
        safe_result["jcs_receipt_sha256"] = jcs_digest
        return 200, safe_result
    except (KeyError, TypeError, ValueError, SyntaxError) as exc:
        return 422, {"ok": False, "error": "INVALID_G91_PAYLOAD", "detail": str(exc), "currency": "USD"}


def build_g91_sarif_v210(audit_result: Mapping[str, Any], run_id: str = "proofgate-g91/default") -> Dict[str, Any]:
    """Convert a JSON-safe G91 audit result into a GitHub Code Scanning compliant SARIF v2.1.0 log."""
    uri = _normalize_artifact_uri(str(audit_result.get("artifact_uri", "candidate_source.py")))
    results: List[Dict[str, Any]] = []

    def _append_result(rule_id: str, level: str, line: int, msg: str) -> None:
        eff_line = max(1, int(line))
        results.append(
            {
                "ruleId": rule_id,
                "ruleIndex": _RULE_INDEX_MAP[rule_id],
                "level": level,
                "message": {"text": msg},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(uri)},
                            "region": {"startLine": eff_line, "startColumn": 1},
                        }
                    }
                ],
                "partialFingerprints": {
                    "primaryLocationLineHash": _line_fingerprint(rule_id, uri, eff_line, msg)
                },
            }
        )

    proteus = audit_result.get("proteus", {})
    for mm in proteus.get("mismatches", []):
        ln = int(mm.get("line", 1) or 1)
        sym = mm.get("call_symbol", "unknown")
        pkg = mm.get("package", "unknown")
        tgt = mm.get("declared_target", "unknown")
        allowed = ",".join(mm.get("allowed_targets", []))
        _append_result(
            "PG-G91-R001",
            "error",
            ln,
            f"Proteus-OT binding mismatch: call '{sym}' from '{pkg}' is incompatible with target '{tgt}' (allowed: {allowed}).",
        )

    reforge = audit_result.get("reforge", {})
    if not reforge.get("all_stages_verified", False):
        missing = list(reforge.get("missing_stages", []))
        failed = list(reforge.get("failed_stages", []))
        _append_result(
            "PG-G91-R002",
            "error",
            1,
            f"REFORGE 6-stage verification incomplete (missing={missing}, failed={failed}, single_stage_illusion={reforge.get('single_stage_illusion')}).",
        )

    adaptr4j = audit_result.get("adaptr4j", {})
    rings = audit_result.get("rings", {})
    if int(rings.get("r2_adaptr4j_denominator", 0)) < 60:
        _append_result(
            "PG-G91-R003",
            "error",
            1,
            f"AdaptR4j denominator guard triggered: true_failure_rate={adaptr4j.get('true_failure_rate')} vs reported={adaptr4j.get('reported_failure_rate')} (gap={adaptr4j.get('hidden_failure_gap')}).",
        )
    if int(rings.get("r3_adaptr4j_unit_slo", 0)) < 60:
        _append_result(
            "PG-G91-R004",
            "error",
            1,
            f"AdaptR4j unit/SLO guard triggered: unit_mismatch={adaptr4j.get('unit_mismatch_detected')}, slo_breaker_violation={adaptr4j.get('slo_breaker_violation')}.",
        )

    vendi = audit_result.get("vendi", {})
    if int(rings.get("r4_schur_vendi", 0)) < 60:
        _append_result(
            "PG-G91-R005",
            "warning",
            1,
            f"Schur-PSD Vendi score below threshold: vs_2={vendi.get('vs_2')} < 2.50 (vs_1={vendi.get('vs_1')}).",
        )

    if int(rings.get("r5_lean_integrity", 0)) < 60:
        _append_result(
            "PG-G91-R006",
            "error",
            1,
            f"Lean 4 formal integrity score {rings.get('r5_lean_integrity')} fell below 60 floor.",
        )

    accepted = bool(audit_result.get("accepted", False))
    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "automationDetails": {"id": run_id},
                "tool": {
                    "driver": {
                        "name": G91_ROUTER_NAME,
                        "semanticVersion": G91_ROUTER_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": list(G91_SARIF_RULES),
                    }
                },
                "invocations": [
                    {
                        "executionSuccessful": accepted,
                        "exitCode": 0 if accepted else 1,
                        "properties": {
                            "gate": "ProofGate-G91",
                            "accepted": accepted,
                            "gate_bps": int(audit_result.get("gate_bps", -29000)),
                            "rings": dict(rings),
                            "receipt_sha256": str(audit_result.get("receipt_sha256", "")),
                            "jcs_receipt_sha256": str(audit_result.get("jcs_receipt_sha256", "")),
                            "currency": "USD",
                            "chr36": 0,
                        },
                    }
                ],
                "results": results,
                "columnKind": "utf16CodeUnits",
            }
        ],
    }
    canonical_jcs_bytes(sarif_doc)
    return sarif_doc


def _resolve_output_format(query_string: str, body_obj: Mapping[str, Any], forced_sarif: bool = False) -> str:
    if forced_sarif:
        return "sarif"
    qs = parse_qs(query_string, keep_blank_values=True)
    q_fmt: Optional[str] = None
    if "format" in qs:
        vals = qs["format"]
        if len(vals) != 1 or vals[0].strip().lower() not in ("json", "sarif"):
            raise ValueError("Query parameter 'format' must be 'json' or 'sarif'.")
        q_fmt = vals[0].strip().lower()
    b_fmt: Optional[str] = None
    if "format" in body_obj and body_obj["format"] is not None:
        raw_f = body_obj["format"]
        if not isinstance(raw_f, str) or raw_f.strip().lower() not in ("json", "sarif"):
            raise ValueError("Body field 'format' must be 'json' or 'sarif'.")
        b_fmt = raw_f.strip().lower()
    if q_fmt and b_fmt and q_fmt != b_fmt:
        raise ValueError("Conflicting 'format' between query string and body.")
    return q_fmt or b_fmt or "json"


def handle_g91_http_request(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Unified HTTP handler logic shared by ASGI 3.0 and ThreadingHTTPServer."""
    def _resp(status: int, obj: Mapping[str, Any], content_type: str = "application/json; charset=utf-8") -> Tuple[int, Dict[str, str], bytes]:
        raw = canonical_jcs_bytes(obj)
        hdrs = {
            "content-type": content_type,
            "content-length": str(len(raw)),
            "x-proofgate-gate": "G91",
            "x-content-type-options": "nosniff",
        }
        if "receipt_sha256" in obj:
            hdrs["x-proofgate-receipt-sha256"] = str(obj["receipt_sha256"])
        return status, hdrs, raw

    if has_chr36_anywhere(raw_path):
        return _resp(422, {"ok": False, "error": "REJECT_KURAL3_CHR36_URI", "currency": "USD"})
    for hk, hv in headers.items():
        if has_chr36_anywhere(hk) or has_chr36_anywhere(hv):
            return _resp(422, {"ok": False, "error": "REJECT_KURAL3_CHR36_HEADER", "currency": "USD"})

    parsed_url = urlparse(raw_path)
    path = parsed_url.path.rstrip("/") or "/"
    norm_method = method.upper().strip()

    if path in ("/v1/health/g91", "/v1/audit/g91/health"):
        if norm_method != "GET":
            return _resp(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return _resp(
            200,
            {
                "status": "ok",
                "gate": "ProofGate-G91",
                "router_version": G91_ROUTER_VERSION,
                "reforge_stages": list(REFORGE_STAGES),
                "pure_ast_audit": verify_pure_ast_zero_call(g91_pure_ast_6ring_gate),
                "currency": "USD",
                "chr36": 0,
            },
        )

    if path == "/v1/audit/g91/rules":
        if norm_method != "GET":
            return _resp(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return _resp(
            200,
            {
                "ok": True,
                "gate": "ProofGate-G91",
                "sarif_version": "2.1.0",
                "rule_count": len(G91_SARIF_RULES),
                "rules": list(G91_SARIF_RULES),
                "currency": "USD",
                "chr36": 0,
            },
        )

    if path in ("/v1/audit/g91", "/v1/audit/g91/sarif"):
        if norm_method != "POST":
            return _resp(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})
        if len(body_bytes) > MAX_BODY_BYTES:
            return _resp(413, {"ok": False, "error": "PAYLOAD_TOO_LARGE", "max_bytes": MAX_BODY_BYTES})
        lower_hdrs = {k.lower(): v for k, v in headers.items()}
        ctype = lower_hdrs.get("content-type", "").split(";", 1)[0].strip().lower()
        if ctype != "application/json":
            return _resp(415, {"ok": False, "error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json"})
        body_obj, err = parse_strict_json_object(body_bytes)
        if err is not None or body_obj is None:
            code, eid, msg = err if err is not None else (400, "BAD_REQUEST", "Invalid JSON")
            return _resp(code, {"ok": False, "error": eid, "detail": msg, "currency": "USD"})
        try:
            out_fmt = _resolve_output_format(
                parsed_url.query, body_obj, forced_sarif=(path == "/v1/audit/g91/sarif")
            )
        except ValueError as exc:
            return _resp(422, {"ok": False, "error": "INVALID_FORMAT_PARAM", "detail": str(exc)})

        status, data = evaluate_g91_payload(body_obj)
        if status != 200:
            return _resp(status, data)
        if out_fmt == "sarif":
            sarif_doc = build_g91_sarif_v210(data)
            return _resp(200, sarif_doc, content_type="application/sarif+json; charset=utf-8")
        return _resp(200, data)

    return _resp(404, {"ok": False, "error": "NOT_FOUND", "path": path})


async def _read_asgi_body(receive: Callable[[], Awaitable[Dict[str, Any]]]) -> bytes:
    chunks: List[bytes] = []
    total = 0
    while True:
        event = await receive()
        chunk = event.get("body", b"")
        if chunk:
            total += len(chunk)
            if total > MAX_BODY_BYTES:
                raise OverflowError("payload_too_large")
            chunks.append(chunk)
        if not event.get("more_body", False):
            break
    return b"".join(chunks)


async def g91_asgi_app(
    scope: Mapping[str, Any],
    receive: Callable[[], Awaitable[Dict[str, Any]]],
    send: Callable[[Dict[str, Any]], Awaitable[None]],
) -> None:
    """Pure ASGI 3.0 application for ProofGate G91 (HTTP + lifespan)."""
    scope_type = scope.get("type")
    if scope_type == "lifespan":
        while True:
            msg = await receive()
            if msg.get("type") == "lifespan.startup":
                await send({"type": "lifespan.startup.complete"})
            elif msg.get("type") == "lifespan.shutdown":
                await send({"type": "lifespan.shutdown.complete"})
                return
    if scope_type != "http":
        return

    method = str(scope.get("method", "GET")).upper()
    path = str(scope.get("path", "/"))
    qs_bytes = scope.get("query_string", b"")
    qs = qs_bytes.decode("latin-1") if isinstance(qs_bytes, (bytes, bytearray)) else str(qs_bytes)
    raw_path = f"{path}?{qs}" if qs else path

    hdrs: Dict[str, str] = {}
    for raw_k, raw_v in scope.get("headers", []):
        k = raw_k.decode("latin-1") if isinstance(raw_k, (bytes, bytearray)) else str(raw_k)
        v = raw_v.decode("latin-1") if isinstance(raw_v, (bytes, bytearray)) else str(raw_v)
        hdrs[k.lower()] = v

    try:
        body = await _read_asgi_body(receive) if method == "POST" else b""
    except OverflowError:
        raw_err = canonical_jcs_bytes({"ok": False, "error": "PAYLOAD_TOO_LARGE", "max_bytes": MAX_BODY_BYTES})
        await send(
            {
                "type": "http.response.start",
                "status": 413,
                "headers": [
                    (b"content-type", b"application/json; charset=utf-8"),
                    (b"content-length", str(len(raw_err)).encode("ascii")),
                    (b"x-proofgate-gate", b"G91"),
                ],
            }
        )
        await send({"type": "http.response.body", "body": raw_err, "more_body": False})
        return

    status, resp_hdrs, resp_body = handle_g91_http_request(method, raw_path, hdrs, body)
    await send(
        {
            "type": "http.response.start",
            "status": status,
            "headers": [(k.encode("latin-1"), v.encode("latin-1")) for k, v in resp_hdrs.items()],
        }
    )
    await send({"type": "http.response.body", "body": resp_body, "more_body": False})


class ProofGateG91HTTPHandler(BaseHTTPRequestHandler):
    """Stdlib ThreadingHTTPServer handler for ProofGate G91."""

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        hdrs = {k.lower(): v for k, v in self.headers.items()}
        body = b""
        if method == "POST":
            cl = int(hdrs.get("content-length", "0") or "0")
            body = self.rfile.read(min(cl, MAX_BODY_BYTES + 1)) if cl > 0 else b""
        status, resp_hdrs, resp_body = handle_g91_http_request(method, self.path, hdrs, body)
        self.send_response(status)
        for k, v in resp_hdrs.items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(resp_body)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch("POST")


def build_g91_fastapi_router() -> Optional[Any]:
    """Return a FastAPI APIRouter mounting /v1/health/g91, /v1/audit/g91, and /v1/audit/g91/sarif."""
    try:
        from fastapi import APIRouter, HTTPException
    except ImportError:
        return None

    router = APIRouter(prefix="/v1", tags=["proofgate-g91"])

    @router.get("/health/g91")
    def health_g91() -> Dict[str, Any]:
        return {
            "status": "ok",
            "gate": "ProofGate-G91",
            "router_version": G91_ROUTER_VERSION,
            "pure_ast_audit": verify_pure_ast_zero_call(g91_pure_ast_6ring_gate),
            "currency": "USD",
            "chr36": 0,
        }

    @router.get("/audit/g91/rules")
    def rules_g91() -> Dict[str, Any]:
        return {
            "ok": True,
            "gate": "ProofGate-G91",
            "sarif_version": "2.1.0",
            "rule_count": len(G91_SARIF_RULES),
            "rules": list(G91_SARIF_RULES),
        }

    @router.post("/audit/g91")
    def audit_g91(payload: Dict[str, Any]) -> Dict[str, Any]:
        status, data = evaluate_g91_payload(payload)
        if status != 200:
            raise HTTPException(status_code=status, detail=data)
        if str(payload.get("format", "json")).lower() == "sarif":
            return build_g91_sarif_v210(data)
        return data

    @router.post("/audit/g91/sarif")
    def audit_g91_sarif(payload: Dict[str, Any]) -> Dict[str, Any]:
        status, data = evaluate_g91_payload(payload)
        if status != 200:
            raise HTTPException(status_code=status, detail=data)
        return build_g91_sarif_v210(data)

    return router


build_fastapi_router = build_g91_fastapi_router


def run_g91_sarif_cli(argv: Optional[Sequence[str]] = None) -> int:
    """CLI runner for CI pipelines: evaluate G91 JSON bundle and emit SARIF v2.1.0."""
    parser = argparse.ArgumentParser(description="ProofGate G91 SARIF v2.1.0 CLI Runner")
    parser.add_argument("--bundle", required=True, help="Input JSON payload path")
    parser.add_argument("--sarif-out", default="proofgate_g91.sarif", help="Output SARIF v2.1.0 path")
    parser.add_argument("--receipt-out", default="", help="Optional full JSON receipt path")
    parser.add_argument("--no-fail-on-block", action="store_true", help="Return 0 even if gate rejects")
    args = parser.parse_args(argv)

    bundle_path = Path(args.bundle)
    if not bundle_path.is_file():
        print(json.dumps({"ok": False, "error": "BUNDLE_NOT_FOUND", "path": str(bundle_path)}), file=sys.stderr)
        return 2

    raw = bundle_path.read_bytes()
    parsed, err = parse_strict_json_object(raw)
    if err is not None or parsed is None:
        code, eid, msg = err if err is not None else (400, "BAD_JSON", "Invalid JSON")
        print(json.dumps({"ok": False, "status": code, "error": eid, "detail": msg}), file=sys.stderr)
        return 2

    status, data = evaluate_g91_payload(parsed)
    if status != 200:
        print(json.dumps(data), file=sys.stderr)
        return 2

    sarif_doc = build_g91_sarif_v210(data)
    Path(args.sarif_out).write_bytes(canonical_jcs_bytes(sarif_doc))
    if args.receipt_out:
        Path(args.receipt_out).write_bytes(canonical_jcs_bytes(data))

    if (not data.get("accepted", False)) and (not args.no_fail_on_block):
        return 1
    return 0


__all__ = [
    "G91_ROUTER_NAME",
    "G91_ROUTER_VERSION",
    "G91_SARIF_RULES",
    "has_chr36_anywhere",
    "to_json_safe",
    "canonical_jcs_bytes",
    "parse_strict_json_object",
    "evaluate_g91_payload",
    "build_g91_sarif_v210",
    "handle_g91_http_request",
    "g91_asgi_app",
    "ProofGateG91HTTPHandler",
    "build_g91_fastapi_router",
    "build_fastapi_router",
    "run_g91_sarif_cli",
]


if __name__ == "__main__":
    raise SystemExit(run_g91_sarif_cli())
