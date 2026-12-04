# SPDX-License-Identifier: MIT
"""ProofGate G90-G93 Unified ASGI 3.0 /v1/audit/* Registry & PR Quorum Router.

Unifies ProofGate G90, G91, G92, and G93 under a single zero-dependency ASGI 3.0
application (with optional FastAPI APIRouter bridge), adds the missing G91 HTTP/ASGI
adapter (/v1/audit/g91 & /v1/health/g91), and exposes a fail-closed multi-gate PR
integration endpoint (POST /v1/audit/pr) backed by:
  1. Pure-AST zero-call (co_names == ()) 4-gate cyclic supermodular quorum gate
     over [60..100]^4 -> [7000..58200] bps (cliff >= 36000 bps, cyclic Hessian = +3 bps).
  2. Schur-Hadamard PSD Vendi diversity kernel K = ((1 + C) / 2)^2 across gate
     evidence profiles (avoiding non-PSD ReLU-clipped cosine).
  3. Deterministic canonical JSON SHA-256 PR receipt and SARIF v2.1.0 summary.

Literature grounding:
  - G90: VERA-TN (arXiv:2609.27386v1), RefactorPlatform (arXiv:2609.04898v2),
         COI-Reachability (arXiv:2610.17449v1)
  - G91: Proteus-OT (arXiv:2611.33227v1), REFORGE (arXiv:2611.33748v1),
         AdaptR4j (arXiv:2611.32015v1)
  - G92: ReproCue FSM, SmartLens, SkillsBench permutation-null lift
  - G93: GhostAPI-V (arXiv:2611.33396v1), CrossCheck (arXiv:2611.31430v1),
         AX CAFE(S) (arXiv:2611.33480v1), ThmHash (arXiv:2611.29603v1)
  - Diversity: Vendi Score (Friedman & Dieng, arXiv:2210.02410)

Zero currency symbols (chr(36) == 0). Pure standard library.
SPDX-License-Identifier: MIT
"""
from __future__ import annotations

import dataclasses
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
from urllib.parse import urlsplit

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from proofgate.g90_veratn_refactor_coi_router import (
    G90_BASE_PATH,
    G90_ENDPOINTS,
    G90_ROUTER_VERSION,
    handle_g90_http_request,
)
from proofgate.g91_proteus_reforge_adaptr4j_gate import (
    compute_schur_psd_vendi,
    g91_pure_ast_6ring_gate,
    run_g91_full_audit,
    verify_pure_ast_zero_call,
)
from proofgate.g92_reprocue_smartlens_skillslift_gate import (
    g92_pure_ast_6ring_gate,
)
from proofgate.g92_reprocue_smartlens_skillslift_router import (
    evaluate_g92_payload,
)
from proofgate.g93_ghostapi_crosscheck_ax_thmhash_gate import (
    g93_pure_ast_6ring_gate,
)
from proofgate.g93_ghostapi_crosscheck_ax_thmhash_router import (
    evaluate_g93_payload,
)

REGISTRY_VERSION = "1.0.0"
MAX_BODY_BYTES = 524_288  # 512 KiB fail-closed cap
REGISTERED_GATE_IDS: Tuple[str, ...] = ("g90", "g91", "g92", "g93")

BOOL_PENALTY = -36000
NONINT_PENALTY = -32000
FLOOR_PENALTY = -29000
QUORUM_SCORE_MIN = 7000
QUORUM_SCORE_LOCK80 = 27800
QUORUM_SCORE_MAX = 58200

REGISTRY_ENDPOINTS: Tuple[str, ...] = (
    "/v1/registry",
    "/v1/health",
    "/v1/audit/pr",
    *G90_ENDPOINTS,
    "/v1/audit/g91",
    "/v1/health/g91",
    "/v1/audit/g92",
    "/v1/health/g92",
    "/v1/audit/g93",
    "/v1/health/g93",
)

GATE_CATALOG: Dict[str, Dict[str, Any]] = {
    "g90": {
        "gate_id": "g90",
        "name": "ProofGate-G90",
        "router_version": G90_ROUTER_VERSION,
        "audit_path": f"{G90_BASE_PATH}",
        "health_path": f"{G90_BASE_PATH}/health",
        "extra_paths": [f"{G90_BASE_PATH}/sarif", f"{G90_BASE_PATH}/rules", f"{G90_BASE_PATH}/benchmark"],
        "papers": [
            "https://arxiv.org/abs/2609.27386v1",
            "https://arxiv.org/abs/2609.04898v2",
            "https://arxiv.org/abs/2610.17449v1",
        ],
    },
    "g91": {
        "gate_id": "g91",
        "name": "ProofGate-G91",
        "router_version": REGISTRY_VERSION,
        "audit_path": "/v1/audit/g91",
        "health_path": "/v1/health/g91",
        "extra_paths": [],
        "papers": [
            "https://arxiv.org/abs/2611.33227v1",
            "https://arxiv.org/abs/2611.33748v1",
            "https://arxiv.org/abs/2611.32015v1",
        ],
    },
    "g92": {
        "gate_id": "g92",
        "name": "ProofGate-G92",
        "router_version": "1.0.0",
        "audit_path": "/v1/audit/g92",
        "health_path": "/v1/health/g92",
        "extra_paths": [],
        "papers": [
            "https://arxiv.org/abs/2210.02410",
        ],
    },
    "g93": {
        "gate_id": "g93",
        "name": "ProofGate-G93",
        "router_version": "1.0.0",
        "audit_path": "/v1/audit/g93",
        "health_path": "/v1/health/g93",
        "extra_paths": [],
        "papers": [
            "https://arxiv.org/abs/2611.33396v1",
            "https://arxiv.org/abs/2611.31430v1",
            "https://arxiv.org/abs/2611.33480v1",
            "https://arxiv.org/abs/2611.29603v1",
        ],
    },
}


# ---------------------------------------------------------------------------
# 1. Pure-AST Zero-Call (co_names == ()) 4-Gate Cyclic Supermodular PR Quorum
# ---------------------------------------------------------------------------

def unified_pr_quorum_gate(s0, s1, s2, s3):
    """Zero-call (co_names == ()) 4-gate cyclic supermodular PR quorum gate.

    Domain: [60..100]^4 -> [7000..58200] bps.
    Penalties: bool -> -36000, non-int/OOB -> -32000, floor<60 -> -29000.
    Unit step >= +200 bps, cyclic adjacent mixed Hessian = +3 bps, opposite = 0.
    """
    rings = (s0, s1, s2, s3)
    for x in rings:
        if (x is True) or (x is False):
            return -36000
    zero = 0
    for x in rings:
        if x is None:
            return -32000
        if (x * zero) is not zero:
            return -32000
        if (x < 0) or (x > 100):
            return -32000
    for x in rings:
        if x < 60:
            return -29000
    d0 = s0 - 60
    d1 = s1 - 60
    d2 = s2 - 60
    d3 = s3 - 60
    linear = 200 * (d0 + d1 + d2 + d3)
    cyclic = 3 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d0)
    return 7000 + linear + cyclic


# ---------------------------------------------------------------------------
# 2. JSON Hygiene & G91 HTTP Adapter
# ---------------------------------------------------------------------------

def _json_safe(obj: Any) -> Any:
    if dataclasses.is_dataclass(obj):
        return {k: _json_safe(v) for k, v in dataclasses.asdict(obj).items()}
    if isinstance(obj, dict):
        return {str(k): _json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_json_safe(v) for v in obj]
    return obj


def canonical_json_bytes(payload: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON bytes rejecting NaN and Infinity."""
    return json.dumps(
        _json_safe(payload),
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    ).encode("utf-8")


def _parse_strict_json_object(body_bytes: bytes) -> Tuple[Optional[Dict[str, Any]], Optional[Tuple[int, str, str]]]:
    if len(body_bytes) > MAX_BODY_BYTES:
        return None, (413, "PAYLOAD_TOO_LARGE", f"Body {len(body_bytes)} bytes exceeds {MAX_BODY_BYTES} cap.")
    try:
        text = body_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        return None, (400, "INVALID_UTF8", f"Invalid UTF-8: {exc}")

    def _reject_const(tok: str) -> Any:
        raise ValueError(f"NON_FINITE_JSON:{tok}")

    try:
        data = json.loads(text, parse_constant=_reject_const)
    except ValueError as exc:
        msg = str(exc)
        if msg.startswith("NON_FINITE_JSON:"):
            return None, (400, "NON_FINITE_JSON", f"Forbidden JSON constant: {msg.split(':', 1)[1]}")
        return None, (400, "MALFORMED_JSON", f"Malformed JSON: {msg}")
    if not isinstance(data, dict):
        return None, (400, "ROOT_NOT_OBJECT", "JSON payload must be an object.")
    return data, None


def _require_strict_int(val: Any, name: str) -> int:
    if type(val) is not int:
        raise ValueError(f"Field '{name}' must be a strict integer (bool rejected).")
    return val


def _require_strict_float(val: Any, name: str) -> float:
    if type(val) not in (int, float):
        raise ValueError(f"Field '{name}' must be a finite number (bool rejected).")
    fv = float(val)
    if not math.isfinite(fv):
        raise ValueError(f"Field '{name}' must be finite.")
    return fv


def evaluate_g91_payload(payload: Mapping[str, Any]) -> Tuple[int, Dict[str, Any]]:
    """Fail-closed validation and execution for POST /v1/audit/g91."""
    try:
        source = payload["source"]
        declared_target = payload["declared_target"]
        if not isinstance(source, str) or not source.strip():
            raise ValueError("Field 'source' must be a non-empty string.")
        if not isinstance(declared_target, str) or not declared_target.strip():
            raise ValueError("Field 'declared_target' must be a non-empty string.")
        stage_evidence = payload["stage_evidence"]
        if not isinstance(stage_evidence, Mapping):
            raise ValueError("Field 'stage_evidence' must be a mapping.")

        total_requests = _require_strict_int(payload["total_requests"], "total_requests")
        admitted_requests = _require_strict_int(payload["admitted_requests"], "admitted_requests")
        failed_admitted = _require_strict_int(payload["failed_admitted"], "failed_admitted")
        unit_factor_ratio = _require_strict_float(payload["unit_factor_ratio"], "unit_factor_ratio")
        slo_latency_ms = _require_strict_float(payload["slo_latency_ms"], "slo_latency_ms")
        breaker_timeout_ms = _require_strict_float(payload["breaker_timeout_ms"], "breaker_timeout_ms")
        lean_integrity_score = _require_strict_int(
            payload.get("lean_integrity_score", 100), "lean_integrity_score"
        )
        candidate_vectors = payload["candidate_vectors"]
        if not isinstance(candidate_vectors, list) or not candidate_vectors:
            raise ValueError("Field 'candidate_vectors' must be a non-empty list.")
        for idx, row in enumerate(candidate_vectors):
            if not isinstance(row, list) or not row:
                raise ValueError(f"candidate_vectors[{idx}] must be a non-empty list.")
            for elem in row:
                _require_strict_float(elem, f"candidate_vectors[{idx}]")

        result = run_g91_full_audit(
            source=source,
            declared_target=declared_target,
            stage_evidence=stage_evidence,
            total_requests=total_requests,
            admitted_requests=admitted_requests,
            failed_admitted=failed_admitted,
            unit_factor_ratio=unit_factor_ratio,
            slo_latency_ms=slo_latency_ms,
            breaker_timeout_ms=breaker_timeout_ms,
            candidate_vectors=candidate_vectors,
            lean_integrity_score=lean_integrity_score,
        )
        return 200, _json_safe(result)
    except (KeyError, TypeError, ValueError, SyntaxError) as exc:
        return 422, {"ok": False, "error": "INVALID_G91_PAYLOAD", "message": str(exc)}


# ---------------------------------------------------------------------------
# 3. PR Multi-Gate Quorum Evaluator (/v1/audit/pr)
# ---------------------------------------------------------------------------

def normalize_gate_bps_to_ring(accepted: bool, gate_bps: int) -> int:
    """Map a gate's bps score into [60..100] when accepted, else 0 (triggers floor veto)."""
    if (not accepted) or (type(gate_bps) is not int) or gate_bps < QUORUM_SCORE_MIN:
        return 0
    delta = gate_bps - QUORUM_SCORE_MIN
    scaled = (delta * 40) // 62400
    if scaled < 0:
        scaled = 0
    if scaled > 40:
        scaled = 40
    return 60 + scaled


def _extract_gate_ring_vector(gate_id: str, data: Mapping[str, Any]) -> List[float]:
    """Extract a 6-dim numeric profile from a gate's audit response for cross-gate Vendi."""
    rings = data.get("rings")
    if isinstance(rings, list) and len(rings) == 6:
        return [float(x) for x in rings]
    if isinstance(rings, Mapping) and len(rings) == 6:
        return [float(rings[k]) for k in sorted(rings.keys())]
    idx_map = {"g90": 0, "g91": 1, "g92": 2, "g93": 3}
    vec = [0.0] * 6
    vec[idx_map.get(gate_id, 0)] = 100.0
    return vec


def _execute_registered_gate(gate_id: str, gate_payload: Mapping[str, Any]) -> Tuple[int, bool, int, str, Dict[str, Any]]:
    """Run a single registered gate and return (http_status, accepted, gate_bps, receipt_sha, body)."""
    if gate_id == "g90":
        raw_body = canonical_json_bytes(gate_payload)
        status, _, resp_bytes = handle_g90_http_request(
            "POST", G90_BASE_PATH, {"content-type": "application/json"}, raw_body
        )
        body = json.loads(resp_bytes.decode("utf-8"))
        accepted = bool(status == 200 and body.get("certified") is True)
        bps = int(body.get("gate_score_bps", FLOOR_PENALTY)) if status == 200 else FLOOR_PENALTY
        receipt = str(body.get("receipt_sha256", ""))
        return status, accepted, bps, receipt, body
    if gate_id == "g91":
        status, body = evaluate_g91_payload(gate_payload)
        accepted = bool(status == 200 and body.get("accepted") is True)
        bps = int(body.get("gate_bps", FLOOR_PENALTY)) if status == 200 else FLOOR_PENALTY
        receipt = str(body.get("receipt_sha256", ""))
        return status, accepted, bps, receipt, body
    if gate_id == "g92":
        status, body = evaluate_g92_payload(gate_payload)
        accepted = bool(status == 200 and body.get("accepted") is True)
        bps = int(body.get("gate_bps", FLOOR_PENALTY)) if status == 200 else FLOOR_PENALTY
        receipt = str(body.get("receipt_sha256", ""))
        return status, accepted, bps, receipt, body
    if gate_id == "g93":
        status, body = evaluate_g93_payload(gate_payload)
        accepted = bool(status == 200 and (body.get("accepted") is True or body.get("certified") is True))
        bps = int(body.get("gate_bps", FLOOR_PENALTY)) if status == 200 else FLOOR_PENALTY
        receipt = str(body.get("receipt_sha256") or (hashlib.sha256(canonical_json_bytes(body)).hexdigest() if status == 200 else ""))
        return status, accepted, bps, receipt, body
    return 400, False, FLOOR_PENALTY, "", {"error": f"UNKNOWN_GATE:{gate_id}"}


def evaluate_pr_quorum_payload(payload: Mapping[str, Any]) -> Tuple[int, Dict[str, Any]]:
    """Evaluate a multi-gate PR audit bundle over G90-G93 with fail-closed quorum."""
    pr_id = payload.get("pr_id")
    commit_sha = payload.get("commit_sha")
    if not isinstance(pr_id, str) or not pr_id.strip():
        return 400, {"ok": False, "error": "INVALID_PR_ID", "message": "Field 'pr_id' must be a non-empty string."}
    if not isinstance(commit_sha, str) or not commit_sha.strip():
        return 400, {"ok": False, "error": "INVALID_COMMIT_SHA", "message": "Field 'commit_sha' must be a non-empty string."}

    gates_map = payload.get("gates")
    if not isinstance(gates_map, Mapping) or not gates_map:
        return 400, {"ok": False, "error": "EMPTY_GATES", "message": "Field 'gates' must be a non-empty object."}

    unknown = [str(k) for k in gates_map.keys() if k not in REGISTERED_GATE_IDS]
    if unknown:
        return 400, {
            "ok": False,
            "error": "UNKNOWN_GATE",
            "unknown_gates": sorted(unknown),
            "registered_gates": list(REGISTERED_GATE_IDS),
        }

    req_raw = payload.get("required_gates")
    if req_raw is None:
        required_gates = tuple(g for g in REGISTERED_GATE_IDS if g in gates_map)
    else:
        if not isinstance(req_raw, list) or not req_raw:
            return 400, {"ok": False, "error": "INVALID_REQUIRED_GATES", "message": "required_gates must be a non-empty list."}
        unknown_req = [str(k) for k in req_raw if k not in REGISTERED_GATE_IDS]
        if unknown_req:
            return 400, {"ok": False, "error": "UNKNOWN_GATE", "unknown_gates": sorted(unknown_req)}
        required_gates = tuple(dict.fromkeys(str(k) for k in req_raw))

    min_quorum_bps = payload.get("min_quorum_score_bps", QUORUM_SCORE_MIN)
    if type(min_quorum_bps) is not int or min_quorum_bps < QUORUM_SCORE_MIN:
        return 400, {
            "ok": False,
            "error": "INVALID_MIN_QUORUM",
            "message": f"min_quorum_score_bps must be strict int >= {QUORUM_SCORE_MIN}.",
        }

    per_gate_summary: Dict[str, Dict[str, Any]] = {}
    ring_scores: Dict[str, int] = {}
    evidence_vectors: List[List[float]] = []
    sarif_results: List[Dict[str, Any]] = []
    failed_gates: List[str] = []

    for idx, gid in enumerate(REGISTERED_GATE_IDS):
        if gid in gates_map:
            g_payload = gates_map[gid]
            if not isinstance(g_payload, Mapping):
                return 400, {"ok": False, "error": "INVALID_GATE_PAYLOAD", "gate_id": gid}
            http_status, accepted, gate_bps, receipt_sha, body = _execute_registered_gate(gid, g_payload)
            norm_score = normalize_gate_bps_to_ring(accepted, gate_bps)
            ring_scores[gid] = norm_score
            vec = _extract_gate_ring_vector(gid, body)
            # Append 4-dim one-hot gate identity channel for cross-gate orthogonality
            gate_onehot = [100.0 if i == idx else 0.0 for i in range(4)]
            evidence_vectors.append(vec + gate_onehot)
            per_gate_summary[gid] = {
                "status": "PASS" if accepted else "FAIL",
                "http_status": http_status,
                "accepted": accepted,
                "gate_bps": gate_bps,
                "normalized_ring_score": norm_score,
                "receipt_sha256": receipt_sha,
            }
            if not accepted:
                failed_gates.append(gid)
                sarif_results.append(
                    {
                        "ruleId": f"PG-PR-QUORUM-{gid.upper()}-BLOCK",
                        "level": "error",
                        "message": {
                            "text": f"Gate {gid.upper()} blocked PR {pr_id} (http={http_status}, bps={gate_bps})."
                        },
                        "locations": [
                            {
                                "physicalLocation": {
                                    "artifactLocation": {"uri": GATE_CATALOG[gid]["audit_path"]}
                                }
                            }
                        ],
                    }
                )
        elif gid in required_gates:
            ring_scores[gid] = 0
            failed_gates.append(gid)
            per_gate_summary[gid] = {
                "status": "MISSING_REQUIRED",
                "http_status": 0,
                "accepted": False,
                "gate_bps": FLOOR_PENALTY,
                "normalized_ring_score": 0,
                "receipt_sha256": "",
            }
            sarif_results.append(
                {
                    "ruleId": f"PG-PR-QUORUM-{gid.upper()}-MISSING",
                    "level": "error",
                    "message": {"text": f"Required gate {gid.upper()} missing from PR {pr_id} bundle."},
                }
            )
        else:
            ring_scores[gid] = 60
            per_gate_summary[gid] = {
                "status": "SKIPPED",
                "http_status": 0,
                "accepted": None,
                "gate_bps": None,
                "normalized_ring_score": 60,
                "receipt_sha256": "",
            }

    quorum_bps = unified_pr_quorum_gate(
        ring_scores["g90"],
        ring_scores["g91"],
        ring_scores["g92"],
        ring_scores["g93"],
    )
    all_required_passed = all(
        per_gate_summary[g]["accepted"] is True for g in required_gates
    )
    merge_allow = bool(
        all_required_passed
        and (len(failed_gates) == 0)
        and (quorum_bps >= min_quorum_bps)
    )

    cross_vendi = compute_schur_psd_vendi(evidence_vectors) if evidence_vectors else None
    sarif_doc = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-Unified-G90-G93",
                        "version": REGISTRY_VERSION,
                    }
                },
                "results": sarif_results,
            }
        ],
    }
    core_receipt_obj = {
        "pr_id": pr_id,
        "commit_sha": commit_sha,
        "merge_decision": "ALLOW" if merge_allow else "BLOCK",
        "quorum_bps": quorum_bps,
        "ring_scores": ring_scores,
        "per_gate": per_gate_summary,
    }
    pr_receipt_sha256 = hashlib.sha256(canonical_json_bytes(core_receipt_obj)).hexdigest()

    return 200, {
        "ok": True,
        "registry_version": REGISTRY_VERSION,
        "pr_id": pr_id,
        "commit_sha": commit_sha,
        "merge_decision": "ALLOW" if merge_allow else "BLOCK",
        "quorum_bps": quorum_bps,
        "min_quorum_score_bps": min_quorum_bps,
        "required_gates": list(required_gates),
        "failed_gates": failed_gates,
        "ring_scores": ring_scores,
        "per_gate": per_gate_summary,
        "cross_gate_vendi": _json_safe(cross_vendi),
        "pr_receipt_sha256": pr_receipt_sha256,
        "sarif": sarif_doc,
    }


# ---------------------------------------------------------------------------
# 4. Unified HTTP Handler, Pure ASGI 3.0 App & Optional FastAPI Router
# ---------------------------------------------------------------------------

def _make_json_response(
    status_code: int,
    payload: Any,
    *,
    content_type: str = "application/json; charset=utf-8",
    extra_headers: Optional[Mapping[str, str]] = None,
) -> Tuple[int, Dict[str, str], bytes]:
    body = canonical_json_bytes(payload)
    headers: Dict[str, str] = {
        "content-type": content_type,
        "content-length": str(len(body)),
        "x-proofgate-registry": f"G90-G93-v{REGISTRY_VERSION}",
        "cache-control": "no-store",
    }
    if extra_headers:
        for k, v in extra_headers.items():
            headers[k.lower()] = v
    return status_code, headers, body


def _registry_health_payload() -> Dict[str, Any]:
    g90_status, _, g90_body = handle_g90_http_request("GET", f"{G90_BASE_PATH}/health", {}, b"")
    g90_health = json.loads(g90_body.decode("utf-8")) if g90_status == 200 else {"ok": False}
    audits = {
        "g90": {"zero_co_names": g90_health.get("co_names_len") == 0, "ok": g90_status == 200},
        "g91": verify_pure_ast_zero_call(g91_pure_ast_6ring_gate),
        "g92": verify_pure_ast_zero_call(g92_pure_ast_6ring_gate),
        "g93": verify_pure_ast_zero_call(g93_pure_ast_6ring_gate),
        "pr_quorum": verify_pure_ast_zero_call(unified_pr_quorum_gate),
    }
    all_zero = all(bool(v.get("zero_co_names")) for v in audits.values())
    return {
        "ok": all_zero,
        "status": "healthy" if all_zero else "degraded",
        "registry_version": REGISTRY_VERSION,
        "registered_gates": list(REGISTERED_GATE_IDS),
        "pure_ast_audits": audits,
        "endpoints": list(REGISTRY_ENDPOINTS),
    }


def handle_unified_http_request(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Fail-closed synchronous HTTP dispatcher across ProofGate G90-G93 + PR Quorum."""
    norm_method = method.upper().strip()
    path = urlsplit(raw_path).path.rstrip("/") or "/"
    lower_headers = {k.lower(): v for k, v in headers.items()}

    if path in G90_ENDPOINTS:
        return handle_g90_http_request(norm_method, path, lower_headers, body_bytes)

    if path not in REGISTRY_ENDPOINTS:
        return _make_json_response(
            404,
            {
                "ok": False,
                "error": "NOT_FOUND",
                "path": path,
                "endpoints": list(REGISTRY_ENDPOINTS),
            },
        )

    if path == "/v1/registry":
        if norm_method != "GET":
            return _make_json_response(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return _make_json_response(
            200,
            {
                "ok": True,
                "registry_version": REGISTRY_VERSION,
                "gate_count": len(REGISTERED_GATE_IDS),
                "gates": GATE_CATALOG,
                "endpoints": list(REGISTRY_ENDPOINTS),
            },
        )

    if path == "/v1/health":
        if norm_method != "GET":
            return _make_json_response(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return _make_json_response(200, _registry_health_payload())

    if path == "/v1/health/g91":
        if norm_method != "GET":
            return _make_json_response(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return _make_json_response(
            200,
            {
                "status": "ok",
                "gate": "ProofGate-G91",
                "pure_ast_audit": verify_pure_ast_zero_call(g91_pure_ast_6ring_gate),
            },
            extra_headers={"x-proofgate-gate": "G91"},
        )

    if path == "/v1/health/g92":
        if norm_method != "GET":
            return _make_json_response(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return _make_json_response(
            200,
            {
                "status": "ok",
                "gate": "ProofGate-G92",
                "pure_ast_audit": verify_pure_ast_zero_call(g92_pure_ast_6ring_gate),
            },
            extra_headers={"x-proofgate-gate": "G92"},
        )

    if path == "/v1/health/g93":
        if norm_method != "GET":
            return _make_json_response(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return _make_json_response(
            200,
            {
                "status": "ok",
                "gate": "ProofGate-G93",
                "pure_ast_audit": verify_pure_ast_zero_call(g93_pure_ast_6ring_gate),
            },
            extra_headers={"x-proofgate-gate": "G93"},
        )

    # POST-only endpoints: /v1/audit/g91, /v1/audit/g92, /v1/audit/g93, /v1/audit/pr
    if norm_method != "POST":
        return _make_json_response(405, {"ok": False, "error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})

    if len(body_bytes) > MAX_BODY_BYTES:
        return _make_json_response(
            413,
            {"ok": False, "error": "PAYLOAD_TOO_LARGE", "max_bytes": MAX_BODY_BYTES},
        )

    ctype = lower_headers.get("content-type", "").split(";", 1)[0].strip().lower()
    if ctype != "application/json":
        return _make_json_response(
            415,
            {"ok": False, "error": "UNSUPPORTED_MEDIA_TYPE", "message": "Content-Type must be application/json."},
        )

    parsed, err = _parse_strict_json_object(body_bytes)
    if err is not None or parsed is None:
        code, err_id, msg = err if err is not None else (400, "BAD_REQUEST", "Invalid body")
        return _make_json_response(code, {"ok": False, "error": err_id, "message": msg})

    if path == "/v1/audit/g91":
        status, data = evaluate_g91_payload(parsed)
        extra = {"x-proofgate-gate": "G91"}
        if status == 200:
            extra["x-proofgate-receipt-sha256"] = str(data.get("receipt_sha256", ""))
            extra["x-proofgate-accepted"] = "true" if data.get("accepted") else "false"
        return _make_json_response(status, data, extra_headers=extra)

    if path == "/v1/audit/g92":
        status, data = evaluate_g92_payload(parsed)
        extra = {"x-proofgate-gate": "G92"}
        if status == 200:
            extra["x-proofgate-receipt-sha256"] = str(data.get("receipt_sha256", ""))
            extra["x-proofgate-accepted"] = "true" if data.get("accepted") else "false"
        return _make_json_response(status, data, extra_headers=extra)

    if path == "/v1/audit/g93":
        status, data = evaluate_g93_payload(parsed)
        extra = {"x-proofgate-gate": "G93"}
        if status == 200:
            is_ok = bool(data.get("accepted") is True or data.get("certified") is True)
            r_sha = str(data.get("receipt_sha256") or hashlib.sha256(canonical_json_bytes(data)).hexdigest())
            extra["x-proofgate-receipt-sha256"] = r_sha
            extra["x-proofgate-accepted"] = "true" if is_ok else "false"
        return _make_json_response(status, data, extra_headers=extra)

    if path == "/v1/audit/pr":
        status, data = evaluate_pr_quorum_payload(parsed)
        extra = {"x-proofgate-gate": "G90-G93-PR-QUORUM"}
        if status == 200:
            extra["x-proofgate-receipt-sha256"] = str(data.get("pr_receipt_sha256", ""))
            extra["x-proofgate-merge-decision"] = str(data.get("merge_decision", "BLOCK"))
            extra["x-proofgate-quorum-bps"] = str(data.get("quorum_bps", FLOOR_PENALTY))
        return _make_json_response(status, data, extra_headers=extra)

    return _make_json_response(404, {"ok": False, "error": "NOT_FOUND", "path": path})


async def unified_g90_g93_asgi_app(
    scope: Mapping[str, Any],
    receive: Callable[[], Awaitable[Mapping[str, Any]]],
    send: Callable[[Mapping[str, Any]], Awaitable[None]],
) -> None:
    """Pure stdlib ASGI 3.0 application serving ProofGate G90-G93 & /v1/audit/pr."""
    if scope.get("type") != "http":
        return

    method = str(scope.get("method", "GET"))
    raw_path = str(scope.get("path", "/"))
    raw_headers = scope.get("headers", [])
    headers: Dict[str, str] = {}
    for k_b, v_b in raw_headers:
        k = k_b.decode("latin-1") if isinstance(k_b, (bytes, bytearray)) else str(k_b)
        v = v_b.decode("latin-1") if isinstance(v_b, (bytes, bytearray)) else str(v_b)
        headers[k.lower()] = v

    chunks: List[bytes] = []
    total = 0
    oversized = False
    while True:
        event = await receive()
        chunk = event.get("body", b"") or b""
        if isinstance(chunk, str):
            chunk = chunk.encode("utf-8")
        total += len(chunk)
        if total > MAX_BODY_BYTES:
            oversized = True
            break
        chunks.append(chunk)
        if not event.get("more_body", False):
            break

    if oversized:
        status_code, resp_headers, resp_body = _make_json_response(
            413,
            {"ok": False, "error": "PAYLOAD_TOO_LARGE", "max_bytes": MAX_BODY_BYTES},
        )
    else:
        status_code, resp_headers, resp_body = handle_unified_http_request(
            method=method,
            raw_path=raw_path,
            headers=headers,
            body_bytes=b"".join(chunks),
        )

    asgi_headers = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in resp_headers.items()]
    await send({"type": "http.response.start", "status": status_code, "headers": asgi_headers})
    await send({"type": "http.response.body", "body": resp_body, "more_body": False})


def build_unified_fastapi_router() -> Optional[Any]:
    """Return an optional FastAPI APIRouter wrapping all G90-G93 and PR Quorum routes."""
    try:
        from fastapi import APIRouter, Request, Response  # type: ignore[import-not-found]
    except ImportError:
        return None

    router = APIRouter(tags=["proofgate-g90-g93-registry"])

    async def _bridge(request: Request) -> Response:
        body = await request.body()
        status_code, resp_headers, resp_body = handle_unified_http_request(
            method=request.method,
            raw_path=request.url.path,
            headers=dict(request.headers),
            body_bytes=body,
        )
        ctype = resp_headers.pop("content-type", "application/json; charset=utf-8")
        resp_headers.pop("content-length", None)
        return Response(content=resp_body, status_code=status_code, headers=resp_headers, media_type=ctype)

    for ep in REGISTRY_ENDPOINTS:
        methods = ["GET"] if (ep.endswith("/health") or ep.endswith("/rules") or ep.endswith("/benchmark") or "/health/" in ep or ep == "/v1/registry") else ["POST"]
        router.add_api_route(ep, _bridge, methods=methods)
    return router
