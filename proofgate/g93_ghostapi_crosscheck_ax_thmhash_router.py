# SPDX-License-Identifier: MIT
"""ProofGate G93 ASGI 3.0 + FastAPI-Compatible Router (/v1/audit/g93 & /v1/health/g93).

Zero-dependency ASGI 3.0 application and optional FastAPI APIRouter wrapping
proofgate/g93_ghostapi_crosscheck_ax_thmhash_gate.py.
Zero currency symbols (chr(36) == 0).
"""
from __future__ import annotations

import json
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Tuple

from proofgate.g93_ghostapi_crosscheck_ax_thmhash_gate import (
    CrossCheckStep,
    g93_pure_ast_6ring_gate,
    run_g93_full_audit,
    verify_pure_ast_zero_call,
)

MAX_BODY_BYTES = 262144


def evaluate_g93_payload(payload: Mapping[str, Any]) -> Tuple[int, Dict[str, Any]]:
    """Validate and execute a /v1/audit/g93 request payload."""
    try:
        raw_steps = payload.get("crosscheck_steps", [])
        if not isinstance(raw_steps, list):
            return 400, {"error": "crosscheck_steps must be a list"}
        steps: List[CrossCheckStep] = []
        for st in raw_steps:
            steps.append(
                CrossCheckStep(
                    step_id=str(st["step_id"]),
                    potential_before=int(st["potential_before"]),
                    potential_after=int(st["potential_after"]),
                    step_cost=int(st["step_cost"]),
                    farkas_multipliers=tuple(int(m) for m in st.get("farkas_multipliers", [])),
                    allocates_or_throws=bool(st.get("allocates_or_throws", False)),
                )
            )
        result = run_g93_full_audit(
            candidate_source=str(payload["candidate_source"]),
            required_target_symbols=list(payload.get("required_target_symbols", [])),
            forbidden_legacy_symbols=list(payload.get("forbidden_legacy_symbols", [])),
            hidden_tests_passed=int(payload["hidden_tests_passed"]),
            hidden_tests_total=int(payload["hidden_tests_total"]),
            crosscheck_steps=steps,
            crosscheck_branch_costs=[int(x) for x in payload.get("crosscheck_branch_costs", [])],
            crosscheck_budget_limit=int(payload["crosscheck_budget_limit"]),
            ax_clarity=int(payload["ax_clarity"]),
            ax_actionability=int(payload["ax_actionability"]),
            ax_fidelity=int(payload["ax_fidelity"]),
            ax_efficiency=int(payload["ax_efficiency"]),
            ax_security_passed=bool(payload["ax_security_passed"]),
            ax_tokens_used=int(payload["ax_tokens_used"]),
            ax_baseline_tokens=int(payload["ax_baseline_tokens"]),
            theorem_signatures=dict(payload.get("theorem_signatures", {})),
            candidate_vectors=payload["candidate_vectors"],
            lean_integrity_score=int(payload.get("lean_integrity_score", 100)),
        )
        return 200, result
    except (KeyError, TypeError, ValueError, SyntaxError) as exc:
        return 422, {"error": f"invalid_g93_payload: {exc}"}


async def _read_body(receive: Callable[[], Awaitable[Dict[str, Any]]]) -> bytes:
    chunks: List[bytes] = []
    total = 0
    while True:
        event = await receive()
        body = event.get("body", b"")
        if body:
            total += len(body)
            if total > MAX_BODY_BYTES:
                raise OverflowError("payload_too_large")
            chunks.append(body)
        if not event.get("more_body", False):
            break
    return b"".join(chunks)


async def _send_json(
    send: Callable[[Dict[str, Any]], Awaitable[None]],
    status: int,
    data: Mapping[str, Any],
) -> None:
    raw = json.dumps(data, sort_keys=True, separators=(",", ":")).encode("utf-8")
    await send(
        {
            "type": "http.response.start",
            "status": status,
            "headers": [
                (b"content-type", b"application/json; charset=utf-8"),
                (b"content-length", str(len(raw)).encode("ascii")),
                (b"x-proofgate-gate", b"G93"),
            ],
        }
    )
    await send({"type": "http.response.body", "body": raw, "more_body": False})


async def g93_asgi_app(
    scope: Mapping[str, Any],
    receive: Callable[[], Awaitable[Dict[str, Any]]],
    send: Callable[[Dict[str, Any]], Awaitable[None]],
) -> None:
    """Pure ASGI 3.0 endpoint serving GET /v1/health/g93 and POST /v1/audit/g93."""
    if scope.get("type") != "http":
        return
    method = str(scope.get("method", "GET")).upper()
    path = str(scope.get("path", "/"))

    if path == "/v1/health/g93" and method == "GET":
        await _send_json(
            send,
            200,
            {
                "status": "ok",
                "gate": "ProofGate-G93",
                "pure_ast_audit": verify_pure_ast_zero_call(g93_pure_ast_6ring_gate),
            },
        )
        return

    if path == "/v1/audit/g93" and method == "POST":
        try:
            raw = await _read_body(receive)
        except OverflowError:
            await _send_json(send, 413, {"error": "payload_too_large"})
            return
        try:
            payload = json.loads(raw.decode("utf-8"))
        except Exception:
            await _send_json(send, 400, {"error": "invalid_json"})
            return
        if not isinstance(payload, dict):
            await _send_json(send, 400, {"error": "json_object_required"})
            return
        status, data = evaluate_g93_payload(payload)
        await _send_json(send, status, data)
        return

    await _send_json(send, 404, {"error": "not_found", "path": path})


def build_fastapi_router() -> Optional[Any]:
    """Return a FastAPI APIRouter if fastapi is installed, else None."""
    try:
        from fastapi import APIRouter, HTTPException
    except ImportError:
        return None

    router = APIRouter(prefix="/v1", tags=["proofgate-g93"])

    @router.get("/health/g93")
    def health_g93() -> Dict[str, Any]:
        return {
            "status": "ok",
            "gate": "ProofGate-G93",
            "pure_ast_audit": verify_pure_ast_zero_call(g93_pure_ast_6ring_gate),
        }

    @router.post("/audit/g93")
    def audit_g93(payload: Dict[str, Any]) -> Dict[str, Any]:
        status, data = evaluate_g93_payload(payload)
        if status != 200:
            raise HTTPException(status_code=status, detail=data)
        return data

    return router
