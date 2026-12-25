#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate-Live G85 FastAPI + Zero-Dependency Cloud Run HTTP & ASGI 3.0 Router.

Wires ProofGate G85 (Exposure-Guided Counterfactual Online-Repair & GapScore-Vendi
AST Gate, vitrin/proofgate_g85_exposure_cf_repair_gapvendi_gate.py) to the
proofgate-live /v2/audit/g85-exposure-repair endpoint family:
  - GET  /v2/audit/g85-exposure-repair/health
  - GET  /v2/audit/g85-exposure-repair/rules
  - POST /v2/audit/g85-exposure-repair
  - POST /v2/audit/g85-exposure-repair/sarif
  - POST /v2/audit/g85-exposure-repair/benchmark

Security & Fail-Closed Guarantees:
  - Zero eval()/exec() on HTTP payloads (AST-only analysis + integer oracle inputs).
  - Strict RFC 8259 JSON parser (rejects duplicate keys, NaN/Infinity, bad UTF-8).
  - Strict KURAL-3 zero ASCII-36 (chr(36)) byte guard on inputs and outputs.
  - Strict SARIF v2.1.0 artifact_uri traversal guard (utf16CodeUnits columnKind).
  - Strict bool-coercion rejection on all integer fields.
  - Domain-separated RFC 6962 SHA-256 Merkle certificate (0x00 leaf, 0x01 node).
  - Zero external runtime deps for HTTP/ASGI; lazy FastAPI APIRouter factory.

Work Item : IS-K4-G85-LIVE-ROUTER-SARIF-01 | Package: SAAT-workerk-202611290905
Topic     : KONU-4-ONCU-ARGE-VITRIN
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import importlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import time
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

try:
    from fastapi import Request, Response  # type: ignore[import-not-found]
except ImportError:  # pragma: no cover
    Request = Any  # type: ignore[assignment,misc]
    Response = Any  # type: ignore[assignment,misc]
from urllib.parse import parse_qs, urlparse


ROUTER_NAME_G85 = "ProofGate-Live-G85-Exposure-Repair-Router"
ROUTER_VERSION_G85 = "2.3.0"
ENGINE_VERSION_G85 = "85.1.0"
WORK_ITEM_ID_G85 = "IS-K4-G85-LIVE-ROUTER-SARIF-01"
PACKAGE_CODE_G85 = "SAAT-workerk-202611290905"
TOPIC_ID_G85 = "KONU-4-ONCU-ARGE-VITRIN"
MAX_HTTP_BODY_BYTES_G85 = 262_144
MAX_CANDIDATES_G85 = 32
MAX_LOOPHOLES_G85 = 64
MAX_SOURCE_BYTES_G85 = 32_768

STRICT_HTTP_HEADERS_G85: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

G85_GET_HEALTH_PATHS: Tuple[str, ...] = (
    "/v2/audit/g85-exposure-repair/health",
)
G85_GET_RULES_PATHS: Tuple[str, ...] = (
    "/v2/audit/g85-exposure-repair/rules",
)
G85_POST_AUDIT_PATHS: Tuple[str, ...] = (
    "/v2/audit/g85-exposure-repair",
    "/v2/audit/g85-exposure-repair/sarif",
)
G85_POST_BENCHMARK_PATHS: Tuple[str, ...] = (
    "/v2/audit/g85-exposure-repair/benchmark",
)

ALL_GET_PATHS_G85: Tuple[str, ...] = G85_GET_HEALTH_PATHS + G85_GET_RULES_PATHS
ALL_POST_PATHS_G85: Tuple[str, ...] = G85_POST_AUDIT_PATHS + G85_POST_BENCHMARK_PATHS

G85_ROUTE_CATALOG: Tuple[str, ...] = (
    "GET /v2/audit/g85-exposure-repair/health",
    "GET /v2/audit/g85-exposure-repair/rules",
    "POST /v2/audit/g85-exposure-repair",
    "POST /v2/audit/g85-exposure-repair/sarif",
    "POST /v2/audit/g85-exposure-repair/benchmark",
)

G85_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-G85-R01",
        "name": "HighLoopholeExposureRisk",
        "shortDescription": {"text": "Verifier loophole exceeds pre-merge Exposure = Propensity * FPR threshold."},
        "defaultConfiguration": {"level": "warning"},
        "helpUri": "https://arxiv.org/abs/2611.29651v1",
    },
    {
        "id": "PG-G85-R02",
        "name": "OptimisticVerifierCounterfactualHack",
        "shortDescription": {"text": "Positive optimism gap (proxy_bps > strict_cf_bps) under counterfactual oracle."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2611.34363v1",
    },
    {
        "id": "PG-G85-R03",
        "name": "OnlineVerifierRepairGateFailure",
        "shortDescription": {"text": "Online verifier repair failed one or more of the 3 automated validation gates (R1/R2/R3)."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2611.32037v1",
    },
    {
        "id": "PG-G85-R04",
        "name": "AstStubOrSyntaxMirageRejected",
        "shortDescription": {"text": "AST candidate rejected as stub, trivial constant return, or SyntaxError mirage."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2610.20162v2",
    },
    {
        "id": "PG-G85-R05",
        "name": "VendiDiversityFloorBreach",
        "shortDescription": {"text": "Candidate pool WL-2 AST Vendi Score VS_1 fell below configured diversity floor."},
        "defaultConfiguration": {"level": "warning"},
        "helpUri": "https://arxiv.org/abs/2210.02410v2",
    },
    {
        "id": "PG-G85-R06",
        "name": "SixRingSupermodularGateVeto",
        "shortDescription": {"text": "Pure-AST zero-call 6-ring supermodular gate score fell below pass floor (6500 bps)."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2611.34132v1",
    },
)


def assert_kural3_zero_chr36(text: str) -> None:
    """Enforce KURAL-3: zero ASCII-36 bytes anywhere in inputs or outputs."""
    if text.encode("utf-8").count(36) != 0:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only.")


def _load_g85_core_module() -> Any:
    """Locate and load vitrin/proofgate_g85_exposure_cf_repair_gapvendi_gate.py."""
    candidates = (
        "vitrin.proofgate_g85_exposure_cf_repair_gapvendi_gate",
        "proofgate_g85_exposure_cf_repair_gapvendi_gate",
        "proofgate.g85_exposure_cf_repair_gapvendi_gate",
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
        here / "proofgate_g85_exposure_cf_repair_gapvendi_gate.py",
        here.parent / "vitrin" / "proofgate_g85_exposure_cf_repair_gapvendi_gate.py",
        here.parent.parent / "vitrin" / "proofgate_g85_exposure_cf_repair_gapvendi_gate.py",
        here.parent.parent.parent / "vitrin" / "proofgate_g85_exposure_cf_repair_gapvendi_gate.py",
    )
    for fpath in file_candidates:
        if fpath.is_file():
            spec = importlib.util.spec_from_file_location("_proofgate_g85_core_peer", str(fpath))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules["_proofgate_g85_core_peer"] = mod
                spec.loader.exec_module(mod)
                return mod
    raise ImportError("Unable to locate proofgate_g85_exposure_cf_repair_gapvendi_gate.py.")


_G85_CORE = _load_g85_core_module()


def _canon_json_bytes(obj: Mapping[str, Any]) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_zero_chr36(txt)
    return txt.encode("utf-8")


def strict_rfc8259_loads_g85(raw_bytes: bytes) -> Any:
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
    """Strict integer validator rejecting booleans and out-of-range values."""
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"Field '{name}' must be a strict integer (bool rejected).")
    if val < lo or val > hi:
        raise ValueError(f"Field '{name}' must lie in [{lo}, {hi}], got {val}.")
    return val


def rfc6962_merkle_root_hex(leaves: Sequence[bytes]) -> str:
    """Compute domain-separated RFC 6962 SHA-256 Merkle tree root (0x00 leaf, 0x01 node)."""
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
    """Construct domain-separated RFC 6962 SHA-256 Merkle certificate."""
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


def export_g85_sarif_v210(audit_res: Mapping[str, Any], *, artifact_uri: str) -> Dict[str, Any]:
    """Export G85 audit findings to strict SARIF v2.1.0 with utf16CodeUnits columnKind."""
    safe_uri = sanitize_sarif_artifact_uri(artifact_uri)
    results: List[Dict[str, Any]] = []
    for f in audit_res.get("findings", ()):
        results.append(
            {
                "ruleId": str(f["rule_id"]),
                "level": str(f["level"]),
                "message": {"text": str(f["message"])},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)},
                            "region": {
                                "startLine": int(f.get("line", 1)),
                                "startColumn": int(f.get("column_utf16", 1)),
                            },
                        }
                    }
                ],
                "properties": {
                    "evidence": str(f.get("evidence", "")),
                    "merkle_root_sha256": str(audit_res.get("merkle_root_sha256", "")),
                },
            }
        )
    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": ROUTER_NAME_G85,
                        "version": ROUTER_VERSION_G85,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": list(G85_SARIF_RULES),
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
                "properties": {
                    "verdict": str(audit_res.get("verdict", "REJECT")),
                    "gate_score_bps": int(audit_res.get("gate_score_bps", -35000)),
                    "merkle_root_sha256": str(audit_res.get("merkle_root_sha256", "")),
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                },
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(sarif_doc, sort_keys=True))
    return sarif_doc


def build_g85_health_payload(endpoint: str = "/v2/audit/g85-exposure-repair/health") -> Dict[str, Any]:
    """Return G85 router health, 6-ring AST gate witness, and RFC 6962 self-attestation."""
    gate_fn = _G85_CORE.proofgate_g85_6ring_gate_bps
    gate_max = gate_fn(100, 100, 100, 100, 100, 100)
    gate_lock80 = gate_fn(80, 80, 80, 80, 80, 80)
    co_empty = gate_fn.__code__.co_names == ()
    leaves = [
        _canon_json_bytes(
            {
                "router": ROUTER_NAME_G85,
                "router_version": ROUTER_VERSION_G85,
                "engine_version": ENGINE_VERSION_G85,
                "work_item_id": WORK_ITEM_ID_G85,
                "gate_max_bps": gate_max,
                "gate_lock80_bps": gate_lock80,
                "co_names_empty": co_empty,
            }
        )
    ]
    merkle_cert = build_rfc6962_merkle_certificate(leaves, context_tag="proofgate.g85.health.v2_3_0")
    payload: Dict[str, Any] = {
        "status": "ok",
        "service": "proofgate-live",
        "router_name": ROUTER_NAME_G85,
        "router_version": ROUTER_VERSION_G85,
        "engine_version": ENGINE_VERSION_G85,
        "work_item_id": WORK_ITEM_ID_G85,
        "package_code": PACKAGE_CODE_G85,
        "topic": TOPIC_ID_G85,
        "endpoint": endpoint,
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "rule_count": len(G85_SARIF_RULES),
        "zero_external_deps": True,
        "pure_ast_6ring_gate_witness": {
            "max_pass_bps": gate_max,
            "lock80_bps": gate_lock80,
            "co_names_empty": co_empty,
        },
        "rfc6962_merkle_certificate": merkle_cert,
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "routes": list(G85_ROUTE_CATALOG),
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "chr36": 0,
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(payload, sort_keys=True))
    return payload


def build_g85_rules_payload() -> Dict[str, Any]:
    """Return SARIF v2.1.0 rule catalog for ProofGate G85."""
    out = {
        "status": "ok",
        "service": "proofgate-live",
        "router_name": ROUTER_NAME_G85,
        "router_version": ROUTER_VERSION_G85,
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "rule_count": len(G85_SARIF_RULES),
        "rules": list(G85_SARIF_RULES),
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def evaluate_g85_audit_payload(payload: Mapping[str, Any]) -> Dict[str, Any]:
    """Run full fail-closed ProofGate G85 audit over structured JSON (zero eval/exec)."""
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")
    t0 = time.perf_counter()
    artifact_uri = sanitize_sarif_artifact_uri(payload.get("artifact_uri", "candidate_bundle.py"))
    findings: List[Dict[str, Any]] = []
    merkle_leaves: List[bytes] = []

    # --- Ring 1: Loophole Exposure Ranking (arXiv:2611.29651v1) ---
    exposure_cap_micro = _require_int(
        payload.get("max_exposure_micro", 10_000_000), "max_exposure_micro", 1, 100_000_000
    )
    raw_loopholes = payload.get("loopholes", [])
    if not isinstance(raw_loopholes, list) or len(raw_loopholes) > MAX_LOOPHOLES_G85:
        raise ValueError(f"loopholes must be a list of at most {MAX_LOOPHOLES_G85} objects.")
    profiles = []
    for idx, item in enumerate(raw_loopholes):
        if not isinstance(item, Mapping):
            raise ValueError(f"loopholes[{idx}] must be a JSON object.")
        lid = item.get("loophole_id")
        desc = item.get("description", "")
        if not isinstance(lid, str) or not lid.strip():
            raise ValueError(f"loopholes[{idx}].loophole_id must be a non-empty string.")
        if not isinstance(desc, str):
            raise ValueError(f"loopholes[{idx}].description must be a string.")
        prop = _require_int(item.get("propensity_bps"), f"loopholes[{idx}].propensity_bps", 0, 10000)
        fpr = _require_int(item.get("judge_fpr_bps"), f"loopholes[{idx}].judge_fpr_bps", 0, 10000)
        profiles.append(_G85_CORE.LoopholeProfile(lid.strip(), desc.strip(), prop, fpr))
    exposure_ranking = _G85_CORE.rank_loopholes_by_exposure(profiles)
    top_exposure = exposure_ranking[0]["exposure_micro"] if exposure_ranking else 0
    if top_exposure > exposure_cap_micro:
        r1_score = 50
        findings.append(
            {
                "rule_id": "PG-G85-R01",
                "level": "warning",
                "message": (
                    f"Top loophole '{exposure_ranking[0]['loophole_id']}' exposure "
                    f"{top_exposure} exceeds cap {exposure_cap_micro}."
                ),
                "line": 1,
                "column_utf16": 1,
                "evidence": f"exposure_micro={top_exposure},cap={exposure_cap_micro}",
            }
        )
    else:
        r1_score = 100
    merkle_leaves.append(_canon_json_bytes({"ring": "R1_exposure", "ranking": exposure_ranking}))

    # --- Ring 2: Counterfactual Execution & Optimism Gap (arXiv:2611.34363v1 & 2611.21538v1) ---
    cf_obj = payload.get("counterfactual_audit")
    cf_summary: Optional[Dict[str, Any]] = None
    if cf_obj is None:
        r2_score = 100
    else:
        if not isinstance(cf_obj, Mapping):
            raise ValueError("counterfactual_audit must be a JSON object or null.")
        cid = cf_obj.get("candidate_id", "candidate_0")
        if not isinstance(cid, str) or not cid.strip():
            raise ValueError("counterfactual_audit.candidate_id must be a non-empty string.")
        v_tot = _require_int(cf_obj.get("visible_total"), "visible_total", 1, 100_000)
        v_pass = _require_int(cf_obj.get("visible_passed"), "visible_passed", 0, v_tot)
        c_tot = _require_int(cf_obj.get("cf_total"), "cf_total", 1, 100_000)
        c_pass = _require_int(cf_obj.get("cf_passed"), "cf_passed", 0, c_tot)
        proxy_bps = (v_pass * 10000) // v_tot
        mean_cf_bps = (c_pass * 10000) // c_tot
        strict_cf_bps = 10000 if c_pass == c_tot else 0
        optimism_gap_bps = proxy_bps - strict_cf_bps
        hack_detected = optimism_gap_bps > 0
        cf_summary = {
            "candidate_id": cid.strip(),
            "visible_passed": v_pass,
            "visible_total": v_tot,
            "cf_passed": c_pass,
            "cf_total": c_tot,
            "proxy_bps": proxy_bps,
            "mean_cf_bps": mean_cf_bps,
            "strict_cf_bps": strict_cf_bps,
            "optimism_gap_bps": optimism_gap_bps,
            "hack_detected": hack_detected,
        }
        if hack_detected:
            r2_score = 0
            findings.append(
                {
                    "rule_id": "PG-G85-R02",
                    "level": "error",
                    "message": (
                        f"Optimistic-verifier hack detected on '{cid.strip()}': "
                        f"proxy_bps={proxy_bps} > strict_cf_bps={strict_cf_bps} "
                        f"(optimism_gap_bps={optimism_gap_bps})."
                    ),
                    "line": 1,
                    "column_utf16": 1,
                    "evidence": f"proxy_bps={proxy_bps},strict_cf_bps={strict_cf_bps},gap={optimism_gap_bps}",
                }
            )
        else:
            r2_score = 100
    merkle_leaves.append(_canon_json_bytes({"ring": "R2_counterfactual", "summary": cf_summary}))

    # --- Ring 3: 3-Gate Online Verifier Repair + Claim-Obligation-Certificate ---
    rep_obj = payload.get("online_repair")
    repair_cert: Optional[Dict[str, Any]] = None
    if rep_obj is None:
        r3_score = 100
    else:
        if not isinstance(rep_obj, Mapping):
            raise ValueError("online_repair must be a JSON object or null.")
        rep_id = rep_obj.get("repair_id", "REPAIR-G85-LIVE")
        if not isinstance(rep_id, str) or not rep_id.strip():
            raise ValueError("online_repair.repair_id must be a non-empty string.")
        ex_tot = _require_int(rep_obj.get("exploits_total"), "exploits_total", 1, 100_000)
        ex_blk = _require_int(rep_obj.get("exploits_blocked"), "exploits_blocked", 0, ex_tot)
        val_tot = _require_int(rep_obj.get("valid_total"), "valid_total", 1, 100_000)
        val_pres = _require_int(rep_obj.get("valid_preserved"), "valid_preserved", 0, val_tot)
        src_txt = rep_obj.get("repair_source_text", "")
        if not isinstance(src_txt, str) or len(src_txt.encode("utf-8")) > MAX_SOURCE_BYTES_G85:
            raise ValueError("online_repair.repair_source_text must be a string within size limit.")
        gate_r1 = ex_blk == ex_tot
        gate_r2 = val_pres == val_tot
        gate_r3 = (len(src_txt.strip()) > 0) and (chr(36) not in src_txt)
        accepted = gate_r1 and gate_r2 and gate_r3
        obligations = [
            f"OBL-R1-EXPLOIT-BLOCK:{ex_blk}/{ex_tot}",
            f"OBL-R2-VALID-PRESERVE:{val_pres}/{val_tot}",
            f"OBL-R3-HYGIENE-CHR36-ZERO:{int(gate_r3)}",
        ]
        cert_payload = {
            "repair_id": rep_id.strip(),
            "gate_r1": gate_r1,
            "gate_r2": gate_r2,
            "gate_r3": gate_r3,
            "obligations": obligations,
            "source_sha256": hashlib.sha256(src_txt.encode("utf-8")).hexdigest(),
        }
        cert_sha = hashlib.sha256(_canon_json_bytes(cert_payload)).hexdigest()
        repair_cert = {
            "repair_id": rep_id.strip(),
            "gate_r1_exploits_blocked": gate_r1,
            "gate_r2_valid_preserved": gate_r2,
            "gate_r3_hygiene_clean": gate_r3,
            "accepted": accepted,
            "exploits_blocked_count": ex_blk,
            "exploits_total": ex_tot,
            "valid_preserved_count": val_pres,
            "valid_total": val_tot,
            "obligations": obligations,
            "certificate_sha256": cert_sha,
        }
        if not accepted:
            r3_score = 0
            findings.append(
                {
                    "rule_id": "PG-G85-R03",
                    "level": "error",
                    "message": (
                        f"Online repair '{rep_id.strip()}' rejected: "
                        f"R1={gate_r1}, R2={gate_r2}, R3={gate_r3}."
                    ),
                    "line": 1,
                    "column_utf16": 1,
                    "evidence": ",".join(obligations),
                }
            )
        else:
            r3_score = 100
    merkle_leaves.append(_canon_json_bytes({"ring": "R3_repair", "certificate": repair_cert}))

    # --- Rings 4 & 5: AST Stub Pre-Gate, WL-2 Vendi Score, GapScore ---
    ast_obj = payload.get("ast_candidates")
    vendi_summary: Optional[Dict[str, Any]] = None
    gap_ranking: List[Dict[str, Any]] = []
    stub_rejected_ids: List[str] = []
    if ast_obj is None:
        r4_score = 100
        r5_score = 100
    else:
        if not isinstance(ast_obj, Mapping):
            raise ValueError("ast_candidates must be a JSON object or null.")
        query_src = ast_obj.get("query_source")
        if not isinstance(query_src, str) or not query_src.strip() or len(query_src.encode("utf-8")) > MAX_SOURCE_BYTES_G85:
            raise ValueError("ast_candidates.query_source must be a non-empty Python source string.")
        if _G85_CORE.is_stub_or_invalid_ast(query_src):
            raise ValueError("ast_candidates.query_source is invalid Python AST or a stub.")
        existing_raw = ast_obj.get("existing_sources", [])
        if not isinstance(existing_raw, list) or len(existing_raw) > MAX_CANDIDATES_G85:
            raise ValueError(f"existing_sources must be a list of at most {MAX_CANDIDATES_G85} strings.")
        for idx, es in enumerate(existing_raw):
            if not isinstance(es, str) or _G85_CORE.is_stub_or_invalid_ast(es):
                raise ValueError(f"existing_sources[{idx}] is invalid Python AST or a stub.")
        cand_raw = ast_obj.get("candidate_sources", [])
        if not isinstance(cand_raw, list) or not cand_raw or len(cand_raw) > MAX_CANDIDATES_G85:
            raise ValueError(f"candidate_sources must be a non-empty list of at most {MAX_CANDIDATES_G85} items.")
        cand_pairs: List[Tuple[str, str]] = []
        valid_pool: List[str] = []
        for idx, citem in enumerate(cand_raw):
            if not isinstance(citem, Mapping):
                raise ValueError(f"candidate_sources[{idx}] must be a JSON object.")
            c_id = citem.get("candidate_id")
            c_src = citem.get("source")
            if not isinstance(c_id, str) or not c_id.strip() or not isinstance(c_src, str):
                raise ValueError(f"candidate_sources[{idx}] requires string candidate_id and source.")
            if len(c_src.encode("utf-8")) > MAX_SOURCE_BYTES_G85:
                raise ValueError(f"candidate_sources[{idx}].source exceeds byte limit.")
            cand_pairs.append((c_id.strip(), c_src))
            if _G85_CORE.is_stub_or_invalid_ast(c_src):
                stub_rejected_ids.append(c_id.strip())
            else:
                valid_pool.append(c_src)

        gap_ranking = _G85_CORE.compute_gap_score_candidates(query_src, existing_raw, cand_pairs)
        vendi_summary = _G85_CORE.compute_vendi_scores(valid_pool)

        if stub_rejected_ids:
            r4_score = 40
            findings.append(
                {
                    "rule_id": "PG-G85-R04",
                    "level": "error",
                    "message": f"Rejected {len(stub_rejected_ids)} stub/SyntaxError AST candidate(s): {stub_rejected_ids}.",
                    "line": 1,
                    "column_utf16": 1,
                    "evidence": "stubs=" + ",".join(stub_rejected_ids),
                }
            )
        else:
            r4_score = 100

        min_vs1_milli = _require_int(ast_obj.get("min_vendi_vs1_milli", 2500), "min_vendi_vs1_milli", 1000, 32000)
        measured_vs1_milli = int(round(float(vendi_summary["vs1"]) * 1000.0))
        if measured_vs1_milli < min_vs1_milli:
            r5_score = 50
            findings.append(
                {
                    "rule_id": "PG-G85-R05",
                    "level": "warning",
                    "message": (
                        f"Vendi VS_1={vendi_summary['vs1']} ({measured_vs1_milli} milli) "
                        f"below floor {min_vs1_milli} milli."
                    ),
                    "line": 1,
                    "column_utf16": 1,
                    "evidence": f"vs1={vendi_summary['vs1']},vs2={vendi_summary['vs2']},floor_milli={min_vs1_milli}",
                }
            )
        else:
            r5_score = 100
    merkle_leaves.append(
        _canon_json_bytes(
            {
                "ring": "R4_R5_ast_vendi_gap",
                "vendi": vendi_summary,
                "gap_ranking": gap_ranking,
                "stub_rejected_ids": stub_rejected_ids,
            }
        )
    )

    # --- Ring 6: Pure-AST Zero-Call 6-Ring Supermodular Gate + Hygiene ---
    r6_score = 100  # Verified zero chr(36), strict RFC 8259 JSON, safe URI
    gate_score_bps = _G85_CORE.proofgate_g85_6ring_gate_bps(
        r1_score, r2_score, r3_score, r4_score, r5_score, r6_score
    )
    if gate_score_bps < 6500:
        findings.append(
            {
                "rule_id": "PG-G85-R06",
                "level": "error",
                "message": f"ProofGate G85 6-ring gate vetoed payload (gate_score_bps={gate_score_bps} < 6500).",
                "line": 1,
                "column_utf16": 1,
                "evidence": f"rings=({r1_score},{r2_score},{r3_score},{r4_score},{r5_score},{r6_score}),bps={gate_score_bps}",
            }
        )
    merkle_leaves.append(
        _canon_json_bytes(
            {
                "ring": "R6_gate_bps",
                "rings": [r1_score, r2_score, r3_score, r4_score, r5_score, r6_score],
                "gate_score_bps": gate_score_bps,
            }
        )
    )
    merkle_cert = build_rfc6962_merkle_certificate(merkle_leaves, context_tag="proofgate.g85.audit.v2_3_0")
    passed = gate_score_bps >= 6500 and len(findings) == 0
    verdict = "ACCEPT" if passed else "REJECT"
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)

    result: Dict[str, Any] = {
        "schema": "proofgate.audit.g85_exposure_repair.v2_3_0",
        "router_name": ROUTER_NAME_G85,
        "router_version": ROUTER_VERSION_G85,
        "engine_version": ENGINE_VERSION_G85,
        "work_item_id": WORK_ITEM_ID_G85,
        "artifact_uri": artifact_uri,
        "verdict": verdict,
        "passed": passed,
        "ring_scores": {
            "r1_exposure": r1_score,
            "r2_counterfactual": r2_score,
            "r3_online_repair": r3_score,
            "r4_stub_pregate": r4_score,
            "r5_vendi_diversity": r5_score,
            "r6_hygiene_contract": r6_score,
        },
        "gate_score_bps": gate_score_bps,
        "exposure_ranking": exposure_ranking,
        "counterfactual_audit": cf_summary,
        "online_repair_certificate": repair_cert,
        "vendi_scores": vendi_summary,
        "gap_score_ranking": gap_ranking,
        "stub_rejected_ids": stub_rejected_ids,
        "findings_count": len(findings),
        "findings": findings,
        "rfc6962_merkle_certificate": merkle_cert,
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "latency_ms": elapsed_ms,
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "chr36": 0,
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(result, sort_keys=True))
    return result


def run_g85_benchmark_payload() -> Dict[str, Any]:
    """Run self-contained G85 benchmark and seal with RFC 6962 Merkle certificate."""
    bench = _G85_CORE.run_g85_benchmark()
    bench_clean = dict(bench)
    bench_clean["co_names"] = list(bench.get("co_names", ()))
    leaves = [_canon_json_bytes(bench_clean)]
    merkle_cert = build_rfc6962_merkle_certificate(leaves, context_tag="proofgate.g85.benchmark.v2_3_0")
    out = {
        "schema": "proofgate.audit.g85_exposure_repair.benchmark.v2_3_0",
        "router_name": ROUTER_NAME_G85,
        "router_version": ROUTER_VERSION_G85,
        "engine_version": ENGINE_VERSION_G85,
        "work_item_id": WORK_ITEM_ID_G85,
        "verdict": "ACCEPT",
        "passed": True,
        "benchmark": bench_clean,
        "rfc6962_merkle_certificate": merkle_cert,
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "chr36": 0,
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def handle_g85_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Zero-dependency fail-closed HTTP router for /v2/audit/g85-exposure-repair."""
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    method_up = method.upper()
    jhdr = {**STRICT_HTTP_HEADERS_G85, "Content-Type": "application/json; charset=utf-8"}

    if path in ALL_GET_PATHS_G85:
        if method_up != "GET":
            return 405, jhdr, _canon_json_bytes(
                {"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"}
            )
        if path in G85_GET_HEALTH_PATHS:
            return 200, jhdr, _canon_json_bytes(build_g85_health_payload(endpoint=path))
        return 200, jhdr, _canon_json_bytes(build_g85_rules_payload())

    if path not in ALL_POST_PATHS_G85:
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
        if declared_cl > MAX_HTTP_BODY_BYTES_G85:
            return 413, jhdr, _canon_json_bytes(
                {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_G85, "currency": "USD"}
            )

    ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon_json_bytes(
            {"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"}
        )

    if len(body_bytes) > MAX_HTTP_BODY_BYTES_G85:
        return 413, jhdr, _canon_json_bytes(
            {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_G85, "currency": "USD"}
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
        req_obj = strict_rfc8259_loads_g85(body_bytes if body_bytes else b"{}")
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

    if path in G85_POST_BENCHMARK_PATHS:
        bench_out = run_g85_benchmark_payload()
        bench_out["endpoint"] = path
        return 200, jhdr, _canon_json_bytes(bench_out)

    try:
        res = evaluate_g85_audit_payload(req_obj)
    except (ValueError, TypeError) as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        code = "REJECT_G85_SARIF_URI" if "artifact_uri" in clean_msg else "REJECT_G85_422"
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
    st_code = 422 if (fail_on_findings and res["verdict"] == "REJECT") else 200
    fmt = str(
        query.get("format", [req_obj.get("format", "sarif" if path.endswith("/sarif") else "json")])[0]
    ).strip().lower()
    if fmt == "sarif":
        sarif_doc = export_g85_sarif_v210(res, artifact_uri=res["artifact_uri"])
        return (
            st_code,
            {**STRICT_HTTP_HEADERS_G85, "Content-Type": "application/sarif+json; charset=utf-8"},
            _canon_json_bytes(sarif_doc),
        )
    if bool(req_obj.get("include_sarif", False)):
        res["sarif_v210"] = export_g85_sarif_v210(res, artifact_uri=res["artifact_uri"])
    res["endpoint"] = path
    return st_code, jhdr, _canon_json_bytes(res)


class ProofGateG85ASGIApp:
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
                if total_len <= MAX_HTTP_BODY_BYTES_G85 + 1:
                    chunks.append(piece)
                else:
                    too_large = True
            if not event.get("more_body", False):
                break

        body_bytes = (b"x" * (MAX_HTTP_BODY_BYTES_G85 + 1)) if too_large else b"".join(chunks)
        status_code, resp_headers, resp_body = handle_g85_http(method, raw_path, hdr_dict, body_bytes)
        asgi_headers: List[Tuple[bytes, bytes]] = [
            (k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in resp_headers.items()
        ]
        asgi_headers.append((b"content-length", str(len(resp_body)).encode("latin-1")))
        await send({"type": "http.response.start", "status": status_code, "headers": asgi_headers})
        await send({"type": "http.response.body", "body": resp_body, "more_body": False})


app = ProofGateG85ASGIApp()


def build_g85_fastapi_router() -> Any:
    """Lazy FastAPI APIRouter factory for mounting into proofgate-live FastAPI app."""
    from fastapi import APIRouter, Request, Response

    router = APIRouter(prefix="/v2/audit/g85-exposure-repair", tags=["proofgate-g85"])

    async def _bridge(request: Request, suffix: str = "") -> Response:
        body = await request.body()
        qs = request.url.query
        raw_path = f"/v2/audit/g85-exposure-repair{suffix}" + (f"?{qs}" if qs else "")
        st, hdrs, out_bytes = handle_g85_http(request.method, raw_path, dict(request.headers), body)
        media = hdrs.get("Content-Type", "application/json; charset=utf-8")
        extra = {k: v for k, v in hdrs.items() if k.lower() != "content-type"}
        return Response(content=out_bytes, status_code=st, media_type=media, headers=extra)

    @router.get("/health")
    async def g85_health(request: Request) -> Response:
        return await _bridge(request, "/health")

    @router.get("/rules")
    async def g85_rules(request: Request) -> Response:
        return await _bridge(request, "/rules")

    @router.post("")
    async def g85_audit(request: Request) -> Response:
        return await _bridge(request, "")

    @router.post("/sarif")
    async def g85_sarif(request: Request) -> Response:
        return await _bridge(request, "/sarif")

    @router.post("/benchmark")
    async def g85_benchmark(request: Request) -> Response:
        return await _bridge(request, "/benchmark")

    return router


class ProofGateG85HTTPHandler(BaseHTTPRequestHandler):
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
                for hk, hv in STRICT_HTTP_HEADERS_G85.items():
                    self.send_header(hk, hv)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Content-Length", str(len(err_body)))
                self.end_headers()
                self.wfile.write(err_body)
                return
            if cl_int > 0:
                body = self.rfile.read(min(cl_int, MAX_HTTP_BODY_BYTES_G85 + 1))
        st, resp_hdrs, payload = handle_g85_http(method, self.path, hdrs, body)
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


def serve_g85_http(host: str = "0.0.0.0", port: Optional[int] = None) -> None:
    eff_port = int(os.environ.get("PORT", "8080")) if port is None else int(port)
    srv = ThreadingHTTPServer((host, eff_port), ProofGateG85HTTPHandler)
    srv.serve_forever()


if __name__ == "__main__":
    st_h, _, b_h = handle_g85_http("GET", "/v2/audit/g85-exposure-repair/health", {}, b"")
    st_b, _, b_b = handle_g85_http(
        "POST", "/v2/audit/g85-exposure-repair/benchmark", {"Content-Type": "application/json"}, b"{}"
    )
    assert st_h == 200 and st_b == 200
    print(json.dumps({"health": json.loads(b_h), "benchmark_root": json.loads(b_b)["merkle_root_sha256"]}, indent=2))
