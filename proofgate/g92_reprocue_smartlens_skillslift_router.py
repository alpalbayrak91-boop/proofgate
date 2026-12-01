# SPDX-License-Identifier: MIT
"""ProofGate G92 ASGI 3.0 + FastAPI-Compatible Router (/v1/audit/g92 & /v1/health/g92).

Provides a zero-dependency ASGI 3.0 application and an optional FastAPI APIRouter
wrapping proofgate/g92_reprocue_smartlens_skillslift_gate.py.
Zero currency symbols (chr(36) == 0).
"""
from __future__ import annotations

import dataclasses
import json
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Tuple

from proofgate.g92_reprocue_smartlens_skillslift_gate import (
    ReproCueStep,
    g92_pure_ast_6ring_gate,
    run_g92_full_audit,
    select_category_partition_subset,
    verify_pure_ast_zero_call,
)

MAX_BODY_BYTES = 262144


def _json_safe(obj: Any) -> Any:
    if dataclasses.is_dataclass(obj):
        return {k: _json_safe(v) for k, v in dataclasses.asdict(obj).items()}
    if isinstance(obj, dict):
        return {str(k): _json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_json_safe(v) for v in obj]
    return obj


def evaluate_g92_payload(payload: Mapping[str, Any]) -> Tuple[int, Dict[str, Any]]:
    """Validate and execute a /v1/audit/g92 request payload."""
    try:
        raw_steps = payload.get("reprocue_steps", [])
        if not isinstance(raw_steps, list):
            return 400, {"error": "reprocue_steps must be a list"}
        steps: List[ReproCueStep] = []
        for st in raw_steps:
            steps.append(
                ReproCueStep(
                    from_state=str(st["from_state"]),
                    to_state=str(st["to_state"]),
                    action=str(st.get("action", "step")),
                    required_env=tuple(str(x) for x in st.get("required_env", [])),
                    observed_env=tuple(str(x) for x in st.get("observed_env", [])),
                    exit_code=int(st.get("exit_code", 0)),
                )
            )
        result = run_g92_full_audit(
            subsystem=str(payload["subsystem"]),
            initial_state=str(payload["initial_state"]),
            target_trigger_state=str(payload["target_trigger_state"]),
            allowed_edges=payload["allowed_edges"],
            reprocue_steps=steps,
            has_runnable_poc=bool(payload.get("has_runnable_poc", True)),
            observed_lift_pp=float(payload["observed_lift_pp"]),
            perm_null_upper_pp=float(payload["perm_null_upper_pp"]),
            runs_per_cell=int(payload["runs_per_cell"]),
            placeholder_skills_count=int(payload.get("placeholder_skills_count", 0)),
            grader_dependent_tasks=int(payload.get("grader_dependent_tasks", 0)),
            harness_injected_skills=int(payload.get("harness_injected_skills", 0)),
            patch_source=str(payload["patch_source"]),
            developer_known_skills=list(payload.get("developer_known_skills", [])),
            ai_line_share=float(payload["ai_line_share"]),
            file_churn_count=int(payload.get("file_churn_count", 1)),
            base_tests_passed=bool(payload["base_tests_passed"]),
            strengthened_tests_passed=int(payload["strengthened_tests_passed"]),
            strengthened_tests_total=int(payload["strengthened_tests_total"]),
            candidate_vectors=payload["candidate_vectors"],
            lean_integrity_score=int(payload.get("lean_integrity_score", 100)),
        )
        if "category_items" in payload and "category_budget" in payload:
            result["selected_tasks"] = select_category_partition_subset(
                payload["category_items"],
                int(payload["category_budget"]),
            )
        return 200, _json_safe(result)
    except (KeyError, TypeError, ValueError, SyntaxError) as exc:
        return 422, {"error": f"invalid_g92_payload: {exc}"}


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
                (b"x-proofgate-gate", b"G92"),
            ],
        }
    )
    await send({"type": "http.response.body", "body": raw, "more_body": False})


async def g92_asgi_app(
    scope: Mapping[str, Any],
    receive: Callable[[], Awaitable[Dict[str, Any]]],
    send: Callable[[Dict[str, Any]], Awaitable[None]],
) -> None:
    """Pure ASGI 3.0 endpoint serving GET /v1/health/g92 and POST /v1/audit/g92."""
    if scope.get("type") != "http":
        return
    method = str(scope.get("method", "GET")).upper()
    path = str(scope.get("path", "/"))

    if path == "/v1/health/g92" and method == "GET":
        await _send_json(
            send,
            200,
            {
                "status": "ok",
                "gate": "ProofGate-G92",
                "pure_ast_audit": verify_pure_ast_zero_call(g92_pure_ast_6ring_gate),
            },
        )
        return

    if path == "/v1/audit/g92" and method == "POST":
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
        status, data = evaluate_g92_payload(payload)
        await _send_json(send, status, data)
        return

    await _send_json(send, 404, {"error": "not_found", "path": path})


def build_fastapi_router() -> Optional[Any]:
    """Return a FastAPI APIRouter if fastapi is installed, else None."""
    try:
        from fastapi import APIRouter, HTTPException
    except ImportError:
        return None

    router = APIRouter(prefix="/v1", tags=["proofgate-g92"])

    @router.get("/health/g92")
    def health_g92() -> Dict[str, Any]:
        return {
            "status": "ok",
            "gate": "ProofGate-G92",
            "pure_ast_audit": verify_pure_ast_zero_call(g92_pure_ast_6ring_gate),
        }

    @router.post("/audit/g92")
    def audit_g92(payload: Dict[str, Any]) -> Dict[str, Any]:
        status, data = evaluate_g92_payload(payload)
        if status != 200:
            raise HTTPException(status_code=status, detail=data)
        return data

    return router
