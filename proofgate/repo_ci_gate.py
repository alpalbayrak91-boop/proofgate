#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Canonical ProofGate Repository CI Gate facade (2-vCPU safe worker pool & 120.0s Lean timeout).

Caps Lean 4 kernel replay concurrency via max_workers=min(4, os.cpu_count() or 2) and sets
lean_timeout_s=120.0 so ~33.1s Pure-Init proofs never starve on 2-vCPU GitHub Actions runners.
KURAL-3 compliant: zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
import pathlib
from typing import Any, Dict, Optional, Sequence

from proofgate.portfolio_repo_ci_gate import (
    DEFAULT_LEAN_TIMEOUT_S,
    DEFAULT_MAX_LEAN_WORKERS_CAP,
    PORTFOLIO_CI_VERSION,
    PORTFOLIO_OPERATOR_ID,
    PORTFOLIO_SARIF_RULES,
    audit_portfolio_repository_ci,
    audit_python_portfolio_source,
    classify_and_audit_lean_module,
    export_portfolio_ci_sarif_v210,
    proofgate_v272_composite_portfolio_ci_gate_bps,
    resolve_lean_max_workers,
    run_portfolio_repo_ci_selftest,
)
from proofgate.v271_ci_sarif_action_hook import audit_unittest_discover_parity


def default_repo_ci_max_workers() -> int:
    """Return CPU-aware worker ceiling min(4, os.cpu_count() or 2) for CI runners."""
    return max(1, min(DEFAULT_MAX_LEAN_WORKERS_CAP, os.cpu_count() or 2))


def audit_repo_ci_lean_files(
    lean_files: Sequence[pathlib.Path],
    base_dir: pathlib.Path,
    *,
    verify_kernel: bool = False,
    lean_timeout_s: float = DEFAULT_LEAN_TIMEOUT_S,
    lake_cache_present: bool = False,
    max_workers: Optional[int] = None,
    allow_deferred_external: bool = False,
) -> list[Dict[str, Any]]:
    """Replay Lean 4 modules with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 2))."""
    if not lean_files:
        return []
    workers = resolve_lean_max_workers(
        len(lean_files),
        requested_max_workers=max_workers if max_workers is not None else default_repo_ci_max_workers(),
    )
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [
            pool.submit(
                classify_and_audit_lean_module,
                lf,
                str(lf.relative_to(base_dir)),
                verify_kernel=verify_kernel,
                lean_timeout_s=lean_timeout_s,
                lake_cache_present=lake_cache_present,
                allow_deferred_external=allow_deferred_external,
            )
            for lf in lean_files
        ]
        return [f.result() for f in futures]


__all__ = [
    "DEFAULT_LEAN_TIMEOUT_S",
    "DEFAULT_MAX_LEAN_WORKERS_CAP",
    "PORTFOLIO_CI_VERSION",
    "PORTFOLIO_OPERATOR_ID",
    "PORTFOLIO_SARIF_RULES",
    "audit_portfolio_repository_ci",
    "audit_python_portfolio_source",
    "audit_repo_ci_lean_files",
    "audit_unittest_discover_parity",
    "classify_and_audit_lean_module",
    "default_repo_ci_max_workers",
    "export_portfolio_ci_sarif_v210",
    "proofgate_v272_composite_portfolio_ci_gate_bps",
    "resolve_lean_max_workers",
    "run_portfolio_repo_ci_selftest",
]
