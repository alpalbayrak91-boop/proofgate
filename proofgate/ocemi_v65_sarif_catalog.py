#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate OC-EMI v6.5.0 SARIF v2.1.0 Rule Catalog, UTF-16 Span Mapper & 6-Ring Pure-AST Gate.

Package   : FLEX-202611281527-E581B5 | Topic: KONU-4-ONCU-ARGE-VITRIN
Work Item : IS-K4-OCEMI-V65-CLOUDRUN-SARIF-CATALOG-20261128
Foundation: V15-TUR-20261128152724-DA9A0A (IS-AFSPORK-28EF82 OC-EMI v5.9.3 Octagon Barrier)
Compliance: Pure Python 3.11+ stdlib, 0 external packages, 0 ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import dis
import inspect
import json
import random
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Tuple

try:
    from .ocemi_v63_pep654_killssa_sarif_gate import (
        CREATIVEDC_ARXIV_URI,
        EMI_PLDI14_URI,
        OASIS_SARIF_210_SCHEMA_URI,
        OASIS_SARIF_210_URI,
        PEP_654_SPEC_URI,
        PROOFGATE_REPO_URI,
        QVS_ARXIV_URI,
        VAS_ARXIV_URI,
        VENDI_ARXIV_URI,
        assert_kural3_zero_chr36_v63,
    )
    from .ocemi_v64_arity_cqvs_charlex_gate import (
        COND_VENDI_ARXIV_URI,
        COUSINS_VENDI_ARXIV_URI,
    )
except ImportError:
    from ocemi_v63_pep654_killssa_sarif_gate import (
        CREATIVEDC_ARXIV_URI,
        EMI_PLDI14_URI,
        OASIS_SARIF_210_SCHEMA_URI,
        OASIS_SARIF_210_URI,
        PEP_654_SPEC_URI,
        PROOFGATE_REPO_URI,
        QVS_ARXIV_URI,
        VAS_ARXIV_URI,
        VENDI_ARXIV_URI,
        assert_kural3_zero_chr36_v63,
    )
    from ocemi_v64_arity_cqvs_charlex_gate import (
        COND_VENDI_ARXIV_URI,
        COUSINS_VENDI_ARXIV_URI,
    )

ENGINE_VERSION_V65 = "6.5.0"
PACKAGE_CODE_V65 = "FLEX-202611281527-E581B5"
WORK_ITEM_ID_V65 = "IS-K4-OCEMI-V65-CLOUDRUN-SARIF-CATALOG-20261128"
FOUNDATION_EPISODE_V593 = "V15-TUR-20261128152724-DA9A0A"
FOUNDATION_WORK_ITEM_V593 = "IS-AFSPORK-28EF82"
CLOSED_DEADEND_V65 = (
    "DEADEND-K4-OCEMI-SARIF-CR-D1D7-404-UTF16-DUPKEY-LOOPBACKEDGE-ASYNCCOMP-AUGASSIGN-20261128"
)

GITHUB_CODE_SCANNING_SARIF_URI = (
    "https://docs.github.com/en/code-security/reference/code-scanning/sarif-files/sarif-support"
)
PEP_567_SPEC_URI = "https://peps.python.org/pep-0567/"
V593_FORMAL_LEAN_PATH = "formal/ProofGateOcEmiFrameSuspensionBarrierV593Soundness.lean"
V65_FORMAL_LEAN_PATH = "formal/ProofGateOcEmiCloudRunSarifV65Soundness.lean"

OCEMI_CLOUDRUN_GET_HEALTH_PATHS: FrozenSet[str] = frozenset(
    {
        "/v1/audit/v62/ocemi-sarif/health",
        "/v2/ocemi-sarif/health",
        "/v2/ocemi-v64/health",
        "/v2/ocemi-v65/health",
    }
)
OCEMI_CLOUDRUN_GET_RULES_PATHS: FrozenSet[str] = frozenset(
    {
        "/v1/audit/v62/ocemi-sarif/rules",
        "/v2/ocemi-sarif/rules",
        "/v2/ocemi-v64/rules",
        "/v2/ocemi-v65/rules",
    }
)
OCEMI_CLOUDRUN_POST_PATHS: FrozenSet[str] = frozenset(
    {
        "/v1/audit/v62/ocemi-sarif",
        "/v1/audit/v62/ocemi-sarif/sarif",
        "/v2/ocemi-sarif",
        "/v2/ocemi-sarif/sarif",
        "/v2/ocemi-v64",
        "/v2/ocemi-v64/sarif",
        "/v2/ocemi-v65",
        "/v2/ocemi-v65/sarif",
    }
)
OCEMI_CLOUDRUN_ALL_PATHS: FrozenSet[str] = (
    OCEMI_CLOUDRUN_GET_HEALTH_PATHS
    | OCEMI_CLOUDRUN_GET_RULES_PATHS
    | OCEMI_CLOUDRUN_POST_PATHS
)

OCEMI_CLOUDRUN_ROUTE_SPEC: Tuple[str, ...] = (
    "GET /v1/audit/v62/ocemi-sarif/health",
    "GET /v1/audit/v62/ocemi-sarif/rules",
    "POST /v1/audit/v62/ocemi-sarif",
    "POST /v1/audit/v62/ocemi-sarif/sarif",
    "GET /v2/ocemi-sarif/health",
    "GET /v2/ocemi-sarif/rules",
    "POST /v2/ocemi-sarif",
    "POST /v2/ocemi-sarif/sarif",
    "GET /v2/ocemi-v64/health",
    "GET /v2/ocemi-v64/rules",
    "POST /v2/ocemi-v64",
    "POST /v2/ocemi-v64/sarif",
    "GET /v2/ocemi-v65/health",
    "GET /v2/ocemi-v65/rules",
    "POST /v2/ocemi-v65",
    "POST /v2/ocemi-v65/sarif",
)

OCEMI_V65_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-OCEMI-FS01",
        "name": "OcemiYieldFrameSuspensionBarrierV65",
        "shortDescription": {
            "text": "Generator yield/yield-from or loop back-edge suspends across shared state without AST barrier."
        },
        "fullDescription": {
            "text": (
                "Frame suspension via yield or yield-from (including loop back-edge re-execution of pre-yield "
                "reads/writes) invalidates relational octagon narrowings on nonlocal, global, or closure-captured "
                "state unless cleared by an executable AST barrier call."
            )
        },
        "help": {
            "text": "Insert an executable ocemi_barrier() / forget_vars(...) call after yield/yield-from before reading shared state.",
            "markdown": (
                "**Remediation (`PG-OCEMI-FS01`)**: Call `ocemi_barrier()` or `forget_vars(...)` in the same "
                "lexical generator frame after `yield` / `yield from`, and reload shared state after resumption "
                "([PLDI 2014 EMI](https://doi.org/10.1145/2594291.2594334))."
            ),
        },
        "defaultConfiguration": {"level": "error"},
        "helpUri": EMI_PLDI14_URI,
        "properties": {
            "tags": ["security", "concurrency", "formal-verification", "proofgate", "oc-emi", "CWE-362", "CWE-662"],
            "precision": "very-high",
            "problem.severity": "error",
            "security-severity": "8.8",
            "cwe": ["CWE-362", "CWE-662"],
            "violation_codes": [
                "REJECT_OCEMI_FS01_YIELD_BARRIER",
                "REJECT_OCEMI_FS01_LOOP_BACKEDGE_YIELD",
            ],
            "v593_formal_file": V593_FORMAL_LEAN_PATH,
            "v593_theorems": [
                "thm01_frame_suspension_invalidates_relational_narrowing",
                "thm06_loop_carried_yield_hazard",
                "thm09_executable_barrier_restores_soundness",
                "thm12_yield_from_delegation_suspension",
            ],
            "v65_formal_file": V65_FORMAL_LEAN_PATH,
            "v65_theorems": [
                "thm06_fs01_loop_backedge_pre_yield_shared_read_hazard_witness",
                "thm11_catalog_8rule_index_partition",
                "thm14_any_fs_or_g73_error_forces_reject",
            ],
        },
    },
    {
        "id": "PG-OCEMI-FS02",
        "name": "OcemiAwaitAndAsyncCompSuspensionBarrierV65",
        "shortDescription": {
            "text": "Async await, async-for, async-with, or async comprehension suspends across shared state without barrier."
        },
        "fullDescription": {
            "text": (
                "Coroutine suspension via await, async for, async with, or async comprehensions (is_async=1) "
                "allows interleaved tasks to mutate shared nonlocal, global, or closure-captured state before resumption."
            )
        },
        "help": {
            "text": "Avoid reading unguarded shared state inside async comprehensions or across await without ocemi_barrier().",
            "markdown": (
                "**Remediation (`PG-OCEMI-FS02`)**: Snapshot immutable locals before `async for` comprehensions or "
                "invoke `ocemi_barrier()` immediately after `await` / `async with` before reading shared variables "
                "([PLDI 2014 EMI](https://doi.org/10.1145/2594291.2594334))."
            ),
        },
        "defaultConfiguration": {"level": "error"},
        "helpUri": EMI_PLDI14_URI,
        "properties": {
            "tags": ["security", "async", "concurrency", "formal-verification", "proofgate", "oc-emi", "CWE-362", "CWE-367"],
            "precision": "very-high",
            "problem.severity": "error",
            "security-severity": "8.9",
            "cwe": ["CWE-362", "CWE-367"],
            "violation_codes": [
                "REJECT_OCEMI_FS02_AWAIT_BARRIER",
                "REJECT_OCEMI_FS02_ASYNC_COMPREHENSION",
            ],
            "v593_formal_file": V593_FORMAL_LEAN_PATH,
            "v593_theorems": [
                "thm02_async_await_interleaving_witness",
                "thm07_async_for_with_suspension",
                "thm10_barrier_dominance_async",
            ],
            "v65_formal_file": V65_FORMAL_LEAN_PATH,
            "v65_theorems": [
                "thm07_fs02_async_comprehension_interleaved_shared_mutation_witness",
                "thm11_catalog_8rule_index_partition",
                "thm14_any_fs_or_g73_error_forces_reject",
            ],
        },
    },
    {
        "id": "PG-OCEMI-FS03",
        "name": "OcemiCellDseIfExpGenExpAndAugAssignV65",
        "shortDescription": {
            "text": "Closure-cell write-suspend-overwrite DSE, IfExp suspension, lazy GeneratorExp, or AugAssign suspension hazard."
        },
        "fullDescription": {
            "text": (
                "Detects structured-CFG closure-cell stores overwritten across calls/suspensions, yield/await inside "
                "conditional IfExp, lazy GeneratorExp shared captures, and compound AugAssign (x += await/yield) "
                "pre-suspension operand-stack lost updates."
            )
        },
        "help": {
            "text": "Split compound x += await f() into delta = await f(); ocemi_barrier(); x = x + delta.",
            "markdown": (
                "**Remediation (`PG-OCEMI-FS03`)**: Do not place `await`/`yield` directly on the RHS of `+=` on shared "
                "state or inside `IfExp`; bind `delta = await step()`, call `ocemi_barrier()`, then assign `x = x + delta` "
                "(`thm10_atomic_reload_after_suspension_eliminates_lost_update`)."
            ),
        },
        "defaultConfiguration": {"level": "error"},
        "helpUri": EMI_PLDI14_URI,
        "properties": {
            "tags": ["security", "concurrency", "dataflow", "formal-verification", "proofgate", "oc-emi", "CWE-362", "CWE-563"],
            "precision": "very-high",
            "problem.severity": "error",
            "security-severity": "8.6",
            "cwe": ["CWE-362", "CWE-563", "CWE-662"],
            "violation_codes": [
                "REJECT_OCEMI_FS03_IFEXP_SUSPENSION",
                "REJECT_OCEMI_FS03_CELL_DSE",
                "REJECT_OCEMI_FS03_LAZY_GENEXP",
                "REJECT_OCEMI_FS03_AUGASSIGN_SUSPENSION",
            ],
            "v593_formal_file": V593_FORMAL_LEAN_PATH,
            "v593_theorems": [
                "thm03_ifexp_context_restore_clobber",
                "thm04_closure_cell_dse_unsoundness",
                "thm05_lazy_genexp_shared_capture",
                "thm08_compound_read_modify_write_clobber",
            ],
            "v65_formal_file": V65_FORMAL_LEAN_PATH,
            "v65_theorems": [
                "thm08_fs03_augassign_suspension_lost_update_witness",
                "thm09_post_augassign_barrier_cannot_recover_lost_update",
                "thm10_atomic_reload_after_suspension_eliminates_lost_update",
            ],
        },
    },
    {
        "id": "PG-OCEMI-FS04",
        "name": "OcemiPep654TryStarAndContextVarDominanceV65",
        "shortDescription": {
            "text": "PEP 654 except* sequential WAW/RAW/remainder hazard or unscoped/overwritten ContextVar token across suspension."
        },
        "fullDescription": {
            "text": (
                "Models Python 3.11+ PEP 654 ExceptionGroup sequential except* clause execution (WAW overlap, RAW "
                "fall-through, remainder shared escape, handler suspension) and PEP 567 SSA ContextVar.reset(token) "
                "non-abrupt finally dominance."
            )
        },
        "help": {
            "text": "Guard every ContextVar.set() token with a distinct variable and an unconditional finally ContextVar.reset(tok).",
            "markdown": (
                "**Remediation (`PG-OCEMI-FS04`)**: Isolate `except*` clause state or restore shared globals in `finally`, "
                "and pair each `tok = cv.set(val)` with an unshadowed `finally: cv.reset(tok)` ([PEP 654](https://peps.python.org/pep-0654/), "
                "[PEP 567](https://peps.python.org/pep-0567/))."
            ),
        },
        "defaultConfiguration": {"level": "error"},
        "helpUri": PEP_654_SPEC_URI,
        "properties": {
            "tags": ["security", "pep654", "contextvars", "formal-verification", "proofgate", "oc-emi", "CWE-459", "CWE-755"],
            "precision": "very-high",
            "problem.severity": "error",
            "security-severity": "9.1",
            "cwe": ["CWE-459", "CWE-662", "CWE-755"],
            "violation_codes": [
                "REJECT_OCEMI_FS04_PEP654_TRYSTAR",
                "REJECT_OCEMI_FS04_CTXVAR_UNSCOPED",
                "REJECT_OCEMI_FS04_CTXVAR_TOKEN_OVERWRITE",
            ],
            "v593_formal_file": V593_FORMAL_LEAN_PATH,
            "v593_theorems": [
                "thm13_pep654_sequential_split_waw_raw",
                "thm14_pep654_remainder_escape",
                "thm15_contextvar_token_lifo_dominance",
                "thm16_contextvar_token_overwrite_leak",
            ],
            "v65_formal_file": V65_FORMAL_LEAN_PATH,
            "v65_theorems": [
                "thm11_catalog_8rule_index_partition",
                "thm14_any_fs_or_g73_error_forces_reject",
            ],
        },
    },
    {
        "id": "PG-TIER31-001",
        "name": "Tier31KillSetSsaHazardNoteV65",
        "shortDescription": {
            "text": "Tier-3.1 SSA kill-set anti-dependence (WAR) guard blocked single-use inlining."
        },
        "fullDescription": {
            "text": (
                "Informational diagnostic emitted when Tier-3.1 kill-aware SSA canonicalization blocks unsound "
                "single-use expression propagation across intervening variable kills, loops, or suspensions."
            )
        },
        "help": {
            "text": "Informational SSA canonicalizer guard receipt; no user action required unless unintended shadowing occurred.",
            "markdown": "**Diagnostic (`PG-TIER31-001`)**: Tier-3.1 SSA canonicalizer preserved semantics by blocking WAR kill-set inlining.",
        },
        "defaultConfiguration": {"level": "note"},
        "helpUri": EMI_PLDI14_URI,
        "properties": {
            "tags": ["formal-verification", "ssa", "proofgate", "oc-emi", "CWE-682"],
            "precision": "very-high",
            "problem.severity": "recommendation",
            "cwe": ["CWE-682"],
            "violation_codes": ["REJECT_TIER31_KILLSET_HAZARD"],
            "v593_formal_file": V593_FORMAL_LEAN_PATH,
            "v593_theorems": ["thm17_ssa_killset_war_guard"],
            "v65_formal_file": V65_FORMAL_LEAN_PATH,
            "v65_theorems": [
                "thm11_catalog_8rule_index_partition",
                "thm13_tier_notes_preserve_accept_by_default",
            ],
        },
    },
    {
        "id": "PG-G73-001",
        "name": "G73LeanEmergentCheatingOrAxiomEscapeV65",
        "shortDescription": {
            "text": "Lean 4 incomplete proof or unverified axiom/attribute token detected."
        },
        "fullDescription": {
            "text": (
                "Char-, raw-string-, and string-interpolation-aware Lean 4 scanner detected a proof-escape or "
                "incomplete proof token outside standard kernel axioms."
            )
        },
        "help": {
            "text": "Replace sorry/admit/axiom/native_decide/unsafe with a pure Lean 4 kernel proof.",
            "markdown": "**Remediation (`PG-G73-001`)**: Eliminate `sorry`, `admit`, custom `axiom`, `native_decide`, and `unsafe` attributes.",
        },
        "defaultConfiguration": {"level": "error"},
        "helpUri": PROOFGATE_REPO_URI,
        "properties": {
            "tags": ["security", "lean4", "formal-verification", "proofgate", "g73", "CWE-345"],
            "precision": "very-high",
            "problem.severity": "error",
            "security-severity": "9.6",
            "cwe": ["CWE-345", "CWE-693"],
            "violation_codes": ["REJECT_G73_CHEAT_TOKEN"],
            "v593_formal_file": V593_FORMAL_LEAN_PATH,
            "v593_theorems": ["thm18_kernel_axiom_soundness_gate"],
            "v65_formal_file": V65_FORMAL_LEAN_PATH,
            "v65_theorems": [
                "thm11_catalog_8rule_index_partition",
                "thm14_any_fs_or_g73_error_forces_reject",
            ],
        },
    },
    {
        "id": "PG-G73-002",
        "name": "G73LeanJunkValueOrDuplicateTheoremV65",
        "shortDescription": {
            "text": "Lean 4 totalized division/subtraction junk-value pattern or duplicate FQN theorem declaration."
        },
        "fullDescription": {
            "text": (
                "Detects unguarded division-by-zero `/ 0`, saturating Nat subtraction `(0 - k : Nat)` junk literals, "
                "and namespace-qualified duplicate theorem declarations."
            )
        },
        "help": {
            "text": "Add explicit positivity/non-zero hypotheses and ensure unique fully-qualified theorem names.",
            "markdown": "**Remediation (`PG-G73-002`)**: Guard denominators (`h : d != 0`) and remove duplicate FQN theorem declarations.",
        },
        "defaultConfiguration": {"level": "error"},
        "helpUri": PROOFGATE_REPO_URI,
        "properties": {
            "tags": ["security", "lean4", "formal-verification", "proofgate", "g73", "CWE-369"],
            "precision": "very-high",
            "problem.severity": "error",
            "security-severity": "8.7",
            "cwe": ["CWE-369", "CWE-694"],
            "violation_codes": [
                "REJECT_G73_JUNK_VALUE",
                "REJECT_G73_DUPLICATE_THEOREM",
            ],
            "v593_formal_file": V593_FORMAL_LEAN_PATH,
            "v593_theorems": ["thm19_totalized_division_junk_guard"],
            "v65_formal_file": V65_FORMAL_LEAN_PATH,
            "v65_theorems": [
                "thm11_catalog_8rule_index_partition",
                "thm14_any_fs_or_g73_error_forces_reject",
            ],
        },
    },
    {
        "id": "PG-TIER32-001",
        "name": "Tier32ArityPartialAndControlSafeSsaGuardV65",
        "shortDescription": {
            "text": "Tier-3.2 SSA arity, partial-arithmetic DSE, lazy-branch, and abrupt-control guard diagnostic."
        },
        "fullDescription": {
            "text": (
                "Informational diagnostic emitted when Tier-3.2 SSA canonicalization blocks unsound dead-store "
                "elimination, lazy-branch inlining, or abrupt-control crossing of partial expressions (//, /, %, in)."
            )
        },
        "help": {
            "text": "Informational Tier-3.2 exception-preserving SSA guard receipt; verdict remains ACCEPT unless fail_on_notes=true.",
            "markdown": "**Diagnostic (`PG-TIER32-001`)**: Tier-3.2 SSA canonicalizer preserved exception semantics on partial expressions.",
        },
        "defaultConfiguration": {"level": "note"},
        "helpUri": EMI_PLDI14_URI,
        "properties": {
            "tags": ["formal-verification", "ssa", "proofgate", "oc-emi", "CWE-369", "CWE-682"],
            "precision": "very-high",
            "problem.severity": "recommendation",
            "cwe": ["CWE-369", "CWE-682"],
            "violation_codes": ["REJECT_TIER32_ARITY_PARTIAL_HAZARD"],
            "v593_formal_file": V593_FORMAL_LEAN_PATH,
            "v593_theorems": ["thm20_partial_division_lazy_guard"],
            "v65_formal_file": V65_FORMAL_LEAN_PATH,
            "v65_theorems": [
                "thm11_catalog_8rule_index_partition",
                "thm13_tier_notes_preserve_accept_by_default",
            ],
        },
    },
)

RULE_ID_TO_DESCRIPTOR_V65: Dict[str, Dict[str, Any]] = {
    r["id"]: r for r in OCEMI_V65_SARIF_RULES
}
RULE_ID_TO_INDEX_V65: Dict[str, int] = {
    r["id"]: idx for idx, r in enumerate(OCEMI_V65_SARIF_RULES)
}

VIOLATION_TO_RULE_V65: Dict[str, str] = {
    "REJECT_OCEMI_FS01_YIELD_BARRIER": "PG-OCEMI-FS01",
    "REJECT_OCEMI_FS01_LOOP_BACKEDGE_YIELD": "PG-OCEMI-FS01",
    "REJECT_OCEMI_FS02_AWAIT_BARRIER": "PG-OCEMI-FS02",
    "REJECT_OCEMI_FS02_ASYNC_COMPREHENSION": "PG-OCEMI-FS02",
    "REJECT_OCEMI_FS03_IFEXP_SUSPENSION": "PG-OCEMI-FS03",
    "REJECT_OCEMI_FS03_CELL_DSE": "PG-OCEMI-FS03",
    "REJECT_OCEMI_FS03_LAZY_GENEXP": "PG-OCEMI-FS03",
    "REJECT_OCEMI_FS03_AUGASSIGN_SUSPENSION": "PG-OCEMI-FS03",
    "REJECT_OCEMI_FS04_PEP654_TRYSTAR": "PG-OCEMI-FS04",
    "REJECT_OCEMI_FS04_CTXVAR_UNSCOPED": "PG-OCEMI-FS04",
    "REJECT_OCEMI_FS04_CTXVAR_TOKEN_OVERWRITE": "PG-OCEMI-FS04",
    "REJECT_TIER31_KILLSET_HAZARD": "PG-TIER31-001",
    "REJECT_G73_CHEAT_TOKEN": "PG-G73-001",
    "REJECT_G73_JUNK_VALUE": "PG-G73-002",
    "REJECT_G73_DUPLICATE_THEOREM": "PG-G73-002",
    "REJECT_TIER32_ARITY_PARTIAL_HAZARD": "PG-TIER32-001",
}


def reject_duplicate_json_keys_v65(pairs: Sequence[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise ValueError(f"Duplicate JSON object key rejected (CR-D5): {key!r}")
        out[key] = val
    return out


def strict_rfc8259_json_loads_v65(raw: str | bytes) -> Dict[str, Any]:
    """Strict RFC 8259 JSON object parser rejecting duplicate keys, NaN/Inf, and ASCII-36."""
    if isinstance(raw, bytes):
        if raw.count(36) != 0:
            raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only.")
        text = raw.decode("utf-8", errors="strict")
    elif isinstance(raw, str):
        assert_kural3_zero_chr36_v63(raw)
        text = raw
    else:
        raise ValueError(f"Expected str or bytes JSON payload, got {type(raw).__name__}")

    if not text.strip():
        raise ValueError("Empty JSON payload")

    def _reject_nonfinite(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 float constant rejected: {tok}")

    parsed = json.loads(
        text,
        parse_constant=_reject_nonfinite,
        object_pairs_hook=reject_duplicate_json_keys_v65,
    )
    if not isinstance(parsed, dict):
        raise ValueError(f"JSON root must be an object, got {type(parsed).__name__}")
    return parsed


def split_lines_keepends_lf_crlf(source: str) -> List[str]:
    if not source:
        return []
    out: List[str] = []
    start = 0
    n = len(source)
    i = 0
    while i < n:
        ch = source[i]
        if ch == "\n":
            out.append(source[start : i + 1])
            start = i + 1
            i += 1
        elif ch == "\r":
            if i + 1 < n and source[i + 1] == "\n":
                out.append(source[start : i + 2])
                start = i + 2
                i += 2
            else:
                out.append(source[start : i + 1])
                start = i + 1
                i += 1
        else:
            i += 1
    if start < n:
        out.append(source[start:])
    return out


def utf16_units_len(text: str) -> int:
    """Exact UTF-16 code unit count (BMP scalar = 1, SMP astral scalar >= U+10000 = 2)."""
    return len(text.encode("utf-16-le")) // 2


def compute_utf16_sarif_region_from_utf8_span(
    source: str,
    line_1based: int,
    col_0based_utf8: int,
    end_line_1based: Optional[int] = None,
    end_col_0based_utf8: Optional[int] = None,
) -> Dict[str, Any]:
    if not source:
        return {
            "startLine": max(1, int(line_1based)),
            "startColumn": 1,
            "endLine": max(1, int(end_line_1based or line_1based)),
            "endColumn": 1,
            "charOffset": 0,
            "charLength": 0,
            "snippet": "",
        }
    lines = split_lines_keepends_lf_crlf(source)
    s_line = max(1, min(int(line_1based), len(lines)))
    s_prefix_utf16 = sum(utf16_units_len(ln) for ln in lines[: s_line - 1])
    s_line_body = lines[s_line - 1].rstrip("\r\n")
    s_line_bytes = s_line_body.encode("utf-8")
    clamped_s_utf8 = max(0, min(int(col_0based_utf8), len(s_line_bytes)))
    while clamped_s_utf8 > 0 and (s_line_bytes[clamped_s_utf8] if clamped_s_utf8 < len(s_line_bytes) else 0) & 0xC0 == 0x80:
        clamped_s_utf8 -= 1
    s_in_line_str = s_line_bytes[:clamped_s_utf8].decode("utf-8", errors="replace")
    s_col_utf16 = utf16_units_len(s_in_line_str) + 1
    char_offset = s_prefix_utf16 + (s_col_utf16 - 1)

    e_line = max(s_line, min(int(end_line_1based if end_line_1based is not None else s_line), len(lines)))
    e_prefix_utf16 = sum(utf16_units_len(ln) for ln in lines[: e_line - 1])
    e_line_body = lines[e_line - 1].rstrip("\r\n")
    e_line_bytes = e_line_body.encode("utf-8")
    if end_col_0based_utf8 is not None:
        clamped_e_utf8 = max(0, min(int(end_col_0based_utf8), len(e_line_bytes)))
        while clamped_e_utf8 > 0 and (e_line_bytes[clamped_e_utf8] if clamped_e_utf8 < len(e_line_bytes) else 0) & 0xC0 == 0x80:
            clamped_e_utf8 -= 1
    else:
        clamped_e_utf8 = len(e_line_bytes) if e_line == s_line else 0
    e_in_line_str = e_line_bytes[:clamped_e_utf8].decode("utf-8", errors="replace")
    raw_e_col_utf16 = utf16_units_len(e_in_line_str) + 1
    e_col_utf16 = max(s_col_utf16, raw_e_col_utf16) if e_line == s_line else max(1, raw_e_col_utf16)
    end_char_offset = max(char_offset, e_prefix_utf16 + (e_col_utf16 - 1))
    return {
        "startLine": s_line,
        "startColumn": s_col_utf16,
        "endLine": e_line,
        "endColumn": e_col_utf16,
        "charOffset": char_offset,
        "charLength": end_char_offset - char_offset,
        "snippet": s_line_body.strip(),
    }


def compute_utf16_sarif_region_from_codepoint_col(
    source: str,
    line_1based: int,
    col_1based_cp: int,
    token_len_cp: int = 0,
) -> Dict[str, Any]:
    if not source:
        return {
            "startLine": max(1, int(line_1based)),
            "startColumn": max(1, int(col_1based_cp)),
            "endLine": max(1, int(line_1based)),
            "endColumn": max(1, int(col_1based_cp)),
            "charOffset": 0,
            "charLength": 0,
            "snippet": "",
        }
    lines = split_lines_keepends_lf_crlf(source)
    s_line = max(1, min(int(line_1based), len(lines)))
    s_prefix_utf16 = sum(utf16_units_len(ln) for ln in lines[: s_line - 1])
    line_body = lines[s_line - 1].rstrip("\r\n")
    cp_idx = max(0, min(int(col_1based_cp) - 1, len(line_body)))
    end_cp_idx = max(cp_idx, min(cp_idx + max(0, int(token_len_cp)), len(line_body)))
    if token_len_cp <= 0:
        end_cp_idx = len(line_body)
    s_col_utf16 = utf16_units_len(line_body[:cp_idx]) + 1
    e_col_utf16 = max(s_col_utf16, utf16_units_len(line_body[:end_cp_idx]) + 1)
    char_offset = s_prefix_utf16 + (s_col_utf16 - 1)
    return {
        "startLine": s_line,
        "startColumn": s_col_utf16,
        "endLine": s_line,
        "endColumn": e_col_utf16,
        "charOffset": char_offset,
        "charLength": e_col_utf16 - s_col_utf16,
        "snippet": line_body.strip(),
    }


@dataclass(frozen=True)
class OcEmiV65Finding:
    rule_id: str
    violation_code: str
    level: str
    message: str
    artifact_uri: str
    line: int
    column: int = 1
    end_line: int = 1
    end_column: int = 1
    char_offset_utf16: int = 0
    char_length_utf16: int = 0
    col_offset_utf8: int = 0
    symbol: str = ""
    evidence: str = ""
    snippet: str = ""

    def to_dict(self) -> Dict[str, Any]:
        desc = RULE_ID_TO_DESCRIPTOR_V65.get(self.rule_id, OCEMI_V65_SARIF_RULES[0])
        props = desc.get("properties", {})
        return {
            "rule_id": self.rule_id,
            "code": self.violation_code,
            "level": self.level,
            "message": self.message,
            "artifact_uri": self.artifact_uri,
            "line": self.line,
            "column": self.column,
            "end_line": self.end_line,
            "end_column": self.end_column,
            "char_offset_utf16": self.char_offset_utf16,
            "char_length_utf16": self.char_length_utf16,
            "col_offset_utf8": self.col_offset_utf8,
            "symbol": self.symbol,
            "evidence": self.evidence,
            "snippet": self.snippet,
            "cwe": list(props.get("cwe", [])),
            "v593_theorems": list(props.get("v593_theorems", [])),
            "v65_theorems": list(props.get("v65_theorems", [])),
        }


def konu4_v65_ocemi_cloudrun_sarif_gate_bps(
    r1: Any, r2: Any, r3: Any, r4: Any, r5: Any, r6: Any
) -> int:
    t = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
    )
    x1_a = (
        0 if r1 is t[0] else 1 if r1 is t[1] else 2 if r1 is t[2] else 3 if r1 is t[3] else 4 if r1 is t[4] else
        5 if r1 is t[5] else 6 if r1 is t[6] else 7 if r1 is t[7] else 8 if r1 is t[8] else 9 if r1 is t[9] else
        10 if r1 is t[10] else 11 if r1 is t[11] else 12 if r1 is t[12] else 13 if r1 is t[13] else 14 if r1 is t[14] else
        15 if r1 is t[15] else 16 if r1 is t[16] else 17 if r1 is t[17] else 18 if r1 is t[18] else 19 if r1 is t[19] else
        20 if r1 is t[20] else 21 if r1 is t[21] else 22 if r1 is t[22] else 23 if r1 is t[23] else 24 if r1 is t[24] else
        25 if r1 is t[25] else 26 if r1 is t[26] else 27 if r1 is t[27] else 28 if r1 is t[28] else 29 if r1 is t[29] else
        30 if r1 is t[30] else 31 if r1 is t[31] else 32 if r1 is t[32] else 33 if r1 is t[33] else 34 if r1 is t[34] else
        35 if r1 is t[35] else 36 if r1 is t[36] else 37 if r1 is t[37] else 38 if r1 is t[38] else 39 if r1 is t[39] else
        40 if r1 is t[40] else 41 if r1 is t[41] else 42 if r1 is t[42] else 43 if r1 is t[43] else 44 if r1 is t[44] else
        45 if r1 is t[45] else 46 if r1 is t[46] else 47 if r1 is t[47] else 48 if r1 is t[48] else 49 if r1 is t[49] else -999
    )
    x1 = (
        50 if r1 is t[50] else 51 if r1 is t[51] else 52 if r1 is t[52] else 53 if r1 is t[53] else 54 if r1 is t[54] else
        55 if r1 is t[55] else 56 if r1 is t[56] else 57 if r1 is t[57] else 58 if r1 is t[58] else 59 if r1 is t[59] else
        60 if r1 is t[60] else 61 if r1 is t[61] else 62 if r1 is t[62] else 63 if r1 is t[63] else 64 if r1 is t[64] else
        65 if r1 is t[65] else 66 if r1 is t[66] else 67 if r1 is t[67] else 68 if r1 is t[68] else 69 if r1 is t[69] else
        70 if r1 is t[70] else 71 if r1 is t[71] else 72 if r1 is t[72] else 73 if r1 is t[73] else 74 if r1 is t[74] else
        75 if r1 is t[75] else 76 if r1 is t[76] else 77 if r1 is t[77] else 78 if r1 is t[78] else 79 if r1 is t[79] else
        80 if r1 is t[80] else 81 if r1 is t[81] else 82 if r1 is t[82] else 83 if r1 is t[83] else 84 if r1 is t[84] else
        85 if r1 is t[85] else 86 if r1 is t[86] else 87 if r1 is t[87] else 88 if r1 is t[88] else 89 if r1 is t[89] else
        90 if r1 is t[90] else 91 if r1 is t[91] else 92 if r1 is t[92] else 93 if r1 is t[93] else 94 if r1 is t[94] else
        95 if r1 is t[95] else 96 if r1 is t[96] else 97 if r1 is t[97] else 98 if r1 is t[98] else 99 if r1 is t[99] else
        100 if r1 is t[100] else x1_a
    )
    x2_a = (
        0 if r2 is t[0] else 1 if r2 is t[1] else 2 if r2 is t[2] else 3 if r2 is t[3] else 4 if r2 is t[4] else
        5 if r2 is t[5] else 6 if r2 is t[6] else 7 if r2 is t[7] else 8 if r2 is t[8] else 9 if r2 is t[9] else
        10 if r2 is t[10] else 11 if r2 is t[11] else 12 if r2 is t[12] else 13 if r2 is t[13] else 14 if r2 is t[14] else
        15 if r2 is t[15] else 16 if r2 is t[16] else 17 if r2 is t[17] else 18 if r2 is t[18] else 19 if r2 is t[19] else
        20 if r2 is t[20] else 21 if r2 is t[21] else 22 if r2 is t[22] else 23 if r2 is t[23] else 24 if r2 is t[24] else
        25 if r2 is t[25] else 26 if r2 is t[26] else 27 if r2 is t[27] else 28 if r2 is t[28] else 29 if r2 is t[29] else
        30 if r2 is t[30] else 31 if r2 is t[31] else 32 if r2 is t[32] else 33 if r2 is t[33] else 34 if r2 is t[34] else
        35 if r2 is t[35] else 36 if r2 is t[36] else 37 if r2 is t[37] else 38 if r2 is t[38] else 39 if r2 is t[39] else
        40 if r2 is t[40] else 41 if r2 is t[41] else 42 if r2 is t[42] else 43 if r2 is t[43] else 44 if r2 is t[44] else
        45 if r2 is t[45] else 46 if r2 is t[46] else 47 if r2 is t[47] else 48 if r2 is t[48] else 49 if r2 is t[49] else -999
    )
    x2 = (
        50 if r2 is t[50] else 51 if r2 is t[51] else 52 if r2 is t[52] else 53 if r2 is t[53] else 54 if r2 is t[54] else
        55 if r2 is t[55] else 56 if r2 is t[56] else 57 if r2 is t[57] else 58 if r2 is t[58] else 59 if r2 is t[59] else
        60 if r2 is t[60] else 61 if r2 is t[61] else 62 if r2 is t[62] else 63 if r2 is t[63] else 64 if r2 is t[64] else
        65 if r2 is t[65] else 66 if r2 is t[66] else 67 if r2 is t[67] else 68 if r2 is t[68] else 69 if r2 is t[69] else
        70 if r2 is t[70] else 71 if r2 is t[71] else 72 if r2 is t[72] else 73 if r2 is t[73] else 74 if r2 is t[74] else
        75 if r2 is t[75] else 76 if r2 is t[76] else 77 if r2 is t[77] else 78 if r2 is t[78] else 79 if r2 is t[79] else
        80 if r2 is t[80] else 81 if r2 is t[81] else 82 if r2 is t[82] else 83 if r2 is t[83] else 84 if r2 is t[84] else
        85 if r2 is t[85] else 86 if r2 is t[86] else 87 if r2 is t[87] else 88 if r2 is t[88] else 89 if r2 is t[89] else
        90 if r2 is t[90] else 91 if r2 is t[91] else 92 if r2 is t[92] else 93 if r2 is t[93] else 94 if r2 is t[94] else
        95 if r2 is t[95] else 96 if r2 is t[96] else 97 if r2 is t[97] else 98 if r2 is t[98] else 99 if r2 is t[99] else
        100 if r2 is t[100] else x2_a
    )
    x3_a = (
        0 if r3 is t[0] else 1 if r3 is t[1] else 2 if r3 is t[2] else 3 if r3 is t[3] else 4 if r3 is t[4] else
        5 if r3 is t[5] else 6 if r3 is t[6] else 7 if r3 is t[7] else 8 if r3 is t[8] else 9 if r3 is t[9] else
        10 if r3 is t[10] else 11 if r3 is t[11] else 12 if r3 is t[12] else 13 if r3 is t[13] else 14 if r3 is t[14] else
        15 if r3 is t[15] else 16 if r3 is t[16] else 17 if r3 is t[17] else 18 if r3 is t[18] else 19 if r3 is t[19] else
        20 if r3 is t[20] else 21 if r3 is t[21] else 22 if r3 is t[22] else 23 if r3 is t[23] else 24 if r3 is t[24] else
        25 if r3 is t[25] else 26 if r3 is t[26] else 27 if r3 is t[27] else 28 if r3 is t[28] else 29 if r3 is t[29] else
        30 if r3 is t[30] else 31 if r3 is t[31] else 32 if r3 is t[32] else 33 if r3 is t[33] else 34 if r3 is t[34] else
        35 if r3 is t[35] else 36 if r3 is t[36] else 37 if r3 is t[37] else 38 if r3 is t[38] else 39 if r3 is t[39] else
        40 if r3 is t[40] else 41 if r3 is t[41] else 42 if r3 is t[42] else 43 if r3 is t[43] else 44 if r3 is t[44] else
        45 if r3 is t[45] else 46 if r3 is t[46] else 47 if r3 is t[47] else 48 if r3 is t[48] else 49 if r3 is t[49] else -999
    )
    x3 = (
        50 if r3 is t[50] else 51 if r3 is t[51] else 52 if r3 is t[52] else 53 if r3 is t[53] else 54 if r3 is t[54] else
        55 if r3 is t[55] else 56 if r3 is t[56] else 57 if r3 is t[57] else 58 if r3 is t[58] else 59 if r3 is t[59] else
        60 if r3 is t[60] else 61 if r3 is t[61] else 62 if r3 is t[62] else 63 if r3 is t[63] else 64 if r3 is t[64] else
        65 if r3 is t[65] else 66 if r3 is t[66] else 67 if r3 is t[67] else 68 if r3 is t[68] else 69 if r3 is t[69] else
        70 if r3 is t[70] else 71 if r3 is t[71] else 72 if r3 is t[72] else 73 if r3 is t[73] else 74 if r3 is t[74] else
        75 if r3 is t[75] else 76 if r3 is t[76] else 77 if r3 is t[77] else 78 if r3 is t[78] else 79 if r3 is t[79] else
        80 if r3 is t[80] else 81 if r3 is t[81] else 82 if r3 is t[82] else 83 if r3 is t[83] else 84 if r3 is t[84] else
        85 if r3 is t[85] else 86 if r3 is t[86] else 87 if r3 is t[87] else 88 if r3 is t[88] else 89 if r3 is t[89] else
        90 if r3 is t[90] else 91 if r3 is t[91] else 92 if r3 is t[92] else 93 if r3 is t[93] else 94 if r3 is t[94] else
        95 if r3 is t[95] else 96 if r3 is t[96] else 97 if r3 is t[97] else 98 if r3 is t[98] else 99 if r3 is t[99] else
        100 if r3 is t[100] else x3_a
    )
    x4_a = (
        0 if r4 is t[0] else 1 if r4 is t[1] else 2 if r4 is t[2] else 3 if r4 is t[3] else 4 if r4 is t[4] else
        5 if r4 is t[5] else 6 if r4 is t[6] else 7 if r4 is t[7] else 8 if r4 is t[8] else 9 if r4 is t[9] else
        10 if r4 is t[10] else 11 if r4 is t[11] else 12 if r4 is t[12] else 13 if r4 is t[13] else 14 if r4 is t[14] else
        15 if r4 is t[15] else 16 if r4 is t[16] else 17 if r4 is t[17] else 18 if r4 is t[18] else 19 if r4 is t[19] else
        20 if r4 is t[20] else 21 if r4 is t[21] else 22 if r4 is t[22] else 23 if r4 is t[23] else 24 if r4 is t[24] else
        25 if r4 is t[25] else 26 if r4 is t[26] else 27 if r4 is t[27] else 28 if r4 is t[28] else 29 if r4 is t[29] else
        30 if r4 is t[30] else 31 if r4 is t[31] else 32 if r4 is t[32] else 33 if r4 is t[33] else 34 if r4 is t[34] else
        35 if r4 is t[35] else 36 if r4 is t[36] else 37 if r4 is t[37] else 38 if r4 is t[38] else 39 if r4 is t[39] else
        40 if r4 is t[40] else 41 if r4 is t[41] else 42 if r4 is t[42] else 43 if r4 is t[43] else 44 if r4 is t[44] else
        45 if r4 is t[45] else 46 if r4 is t[46] else 47 if r4 is t[47] else 48 if r4 is t[48] else 49 if r4 is t[49] else -999
    )
    x4 = (
        50 if r4 is t[50] else 51 if r4 is t[51] else 52 if r4 is t[52] else 53 if r4 is t[53] else 54 if r4 is t[54] else
        55 if r4 is t[55] else 56 if r4 is t[56] else 57 if r4 is t[57] else 58 if r4 is t[58] else 59 if r4 is t[59] else
        60 if r4 is t[60] else 61 if r4 is t[61] else 62 if r4 is t[62] else 63 if r4 is t[63] else 64 if r4 is t[64] else
        65 if r4 is t[65] else 66 if r4 is t[66] else 67 if r4 is t[67] else 68 if r4 is t[68] else 69 if r4 is t[69] else
        70 if r4 is t[70] else 71 if r4 is t[71] else 72 if r4 is t[72] else 73 if r4 is t[73] else 74 if r4 is t[74] else
        75 if r4 is t[75] else 76 if r4 is t[76] else 77 if r4 is t[77] else 78 if r4 is t[78] else 79 if r4 is t[79] else
        80 if r4 is t[80] else 81 if r4 is t[81] else 82 if r4 is t[82] else 83 if r4 is t[83] else 84 if r4 is t[84] else
        85 if r4 is t[85] else 86 if r4 is t[86] else 87 if r4 is t[87] else 88 if r4 is t[88] else 89 if r4 is t[89] else
        90 if r4 is t[90] else 91 if r4 is t[91] else 92 if r4 is t[92] else 93 if r4 is t[93] else 94 if r4 is t[94] else
        95 if r4 is t[95] else 96 if r4 is t[96] else 97 if r4 is t[97] else 98 if r4 is t[98] else 99 if r4 is t[99] else
        100 if r4 is t[100] else x4_a
    )
    x5_a = (
        0 if r5 is t[0] else 1 if r5 is t[1] else 2 if r5 is t[2] else 3 if r5 is t[3] else 4 if r5 is t[4] else
        5 if r5 is t[5] else 6 if r5 is t[6] else 7 if r5 is t[7] else 8 if r5 is t[8] else 9 if r5 is t[9] else
        10 if r5 is t[10] else 11 if r5 is t[11] else 12 if r5 is t[12] else 13 if r5 is t[13] else 14 if r5 is t[14] else
        15 if r5 is t[15] else 16 if r5 is t[16] else 17 if r5 is t[17] else 18 if r5 is t[18] else 19 if r5 is t[19] else
        20 if r5 is t[20] else 21 if r5 is t[21] else 22 if r5 is t[22] else 23 if r5 is t[23] else 24 if r5 is t[24] else
        25 if r5 is t[25] else 26 if r5 is t[26] else 27 if r5 is t[27] else 28 if r5 is t[28] else 29 if r5 is t[29] else
        30 if r5 is t[30] else 31 if r5 is t[31] else 32 if r5 is t[32] else 33 if r5 is t[33] else 34 if r5 is t[34] else
        35 if r5 is t[35] else 36 if r5 is t[36] else 37 if r5 is t[37] else 38 if r5 is t[38] else 39 if r5 is t[39] else
        40 if r5 is t[40] else 41 if r5 is t[41] else 42 if r5 is t[42] else 43 if r5 is t[43] else 44 if r5 is t[44] else
        45 if r5 is t[45] else 46 if r5 is t[46] else 47 if r5 is t[47] else 48 if r5 is t[48] else 49 if r5 is t[49] else -999
    )
    x5 = (
        50 if r5 is t[50] else 51 if r5 is t[51] else 52 if r5 is t[52] else 53 if r5 is t[53] else 54 if r5 is t[54] else
        55 if r5 is t[55] else 56 if r5 is t[56] else 57 if r5 is t[57] else 58 if r5 is t[58] else 59 if r5 is t[59] else
        60 if r5 is t[60] else 61 if r5 is t[61] else 62 if r5 is t[62] else 63 if r5 is t[63] else 64 if r5 is t[64] else
        65 if r5 is t[65] else 66 if r5 is t[66] else 67 if r5 is t[67] else 68 if r5 is t[68] else 69 if r5 is t[69] else
        70 if r5 is t[70] else 71 if r5 is t[71] else 72 if r5 is t[72] else 73 if r5 is t[73] else 74 if r5 is t[74] else
        75 if r5 is t[75] else 76 if r5 is t[76] else 77 if r5 is t[77] else 78 if r5 is t[78] else 79 if r5 is t[79] else
        80 if r5 is t[80] else 81 if r5 is t[81] else 82 if r5 is t[82] else 83 if r5 is t[83] else 84 if r5 is t[84] else
        85 if r5 is t[85] else 86 if r5 is t[86] else 87 if r5 is t[87] else 88 if r5 is t[88] else 89 if r5 is t[89] else
        90 if r5 is t[90] else 91 if r5 is t[91] else 92 if r5 is t[92] else 93 if r5 is t[93] else 94 if r5 is t[94] else
        95 if r5 is t[95] else 96 if r5 is t[96] else 97 if r5 is t[97] else 98 if r5 is t[98] else 99 if r5 is t[99] else
        100 if r5 is t[100] else x5_a
    )
    x6_a = (
        0 if r6 is t[0] else 1 if r6 is t[1] else 2 if r6 is t[2] else 3 if r6 is t[3] else 4 if r6 is t[4] else
        5 if r6 is t[5] else 6 if r6 is t[6] else 7 if r6 is t[7] else 8 if r6 is t[8] else 9 if r6 is t[9] else
        10 if r6 is t[10] else 11 if r6 is t[11] else 12 if r6 is t[12] else 13 if r6 is t[13] else 14 if r6 is t[14] else
        15 if r6 is t[15] else 16 if r6 is t[16] else 17 if r6 is t[17] else 18 if r6 is t[18] else 19 if r6 is t[19] else
        20 if r6 is t[20] else 21 if r6 is t[21] else 22 if r6 is t[22] else 23 if r6 is t[23] else 24 if r6 is t[24] else
        25 if r6 is t[25] else 26 if r6 is t[26] else 27 if r6 is t[27] else 28 if r6 is t[28] else 29 if r6 is t[29] else
        30 if r6 is t[30] else 31 if r6 is t[31] else 32 if r6 is t[32] else 33 if r6 is t[33] else 34 if r6 is t[34] else
        35 if r6 is t[35] else 36 if r6 is t[36] else 37 if r6 is t[37] else 38 if r6 is t[38] else 39 if r6 is t[39] else
        40 if r6 is t[40] else 41 if r6 is t[41] else 42 if r6 is t[42] else 43 if r6 is t[43] else 44 if r6 is t[44] else
        45 if r6 is t[45] else 46 if r6 is t[46] else 47 if r6 is t[47] else 48 if r6 is t[48] else 49 if r6 is t[49] else -999
    )
    x6 = (
        50 if r6 is t[50] else 51 if r6 is t[51] else 52 if r6 is t[52] else 53 if r6 is t[53] else 54 if r6 is t[54] else
        55 if r6 is t[55] else 56 if r6 is t[56] else 57 if r6 is t[57] else 58 if r6 is t[58] else 59 if r6 is t[59] else
        60 if r6 is t[60] else 61 if r6 is t[61] else 62 if r6 is t[62] else 63 if r6 is t[63] else 64 if r6 is t[64] else
        65 if r6 is t[65] else 66 if r6 is t[66] else 67 if r6 is t[67] else 68 if r6 is t[68] else 69 if r6 is t[69] else
        70 if r6 is t[70] else 71 if r6 is t[71] else 72 if r6 is t[72] else 73 if r6 is t[73] else 74 if r6 is t[74] else
        75 if r6 is t[75] else 76 if r6 is t[76] else 77 if r6 is t[77] else 78 if r6 is t[78] else 79 if r6 is t[79] else
        80 if r6 is t[80] else 81 if r6 is t[81] else 82 if r6 is t[82] else 83 if r6 is t[83] else 84 if r6 is t[84] else
        85 if r6 is t[85] else 86 if r6 is t[86] else 87 if r6 is t[87] else 88 if r6 is t[88] else 89 if r6 is t[89] else
        90 if r6 is t[90] else 91 if r6 is t[91] else 92 if r6 is t[92] else 93 if r6 is t[93] else 94 if r6 is t[94] else
        95 if r6 is t[95] else 96 if r6 is t[96] else 97 if r6 is t[97] else 98 if r6 is t[98] else 99 if r6 is t[99] else
        100 if r6 is t[100] else x6_a
    )
    if x1 == -999 or x2 == -999 or x3 == -999 or x4 == -999 or x5 == -999 or x6 == -999:
        return -29800
    if x1 < 60 or x2 < 60 or x3 < 60 or x4 < 60 or x5 < 60 or x6 < 60:
        return -26800
    u1 = x1 - 60
    u2 = x2 - 60
    u3 = x3 - 60
    u4 = x4 - 60
    u5 = x5 - 60
    u6 = x6 - 60
    return (
        6000
        + 176 * u1
        + 178 * u2
        + 180 * u3
        + 182 * u4
        + 184 * u5
        + 186 * u6
        + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)
    )


def verify_pure_ast_6ring_gate_v65(pbt_trials: int = 2500, seed: int = 20261128) -> Dict[str, Any]:
    gate_src = inspect.getsource(konu4_v65_ocemi_cloudrun_sarif_gate_bps)
    assert_kural3_zero_chr36_v63(gate_src)
    tree = ast.parse(gate_src)
    forbidden = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While,
        ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
        ast.Raise, ast.FormattedValue, ast.JoinedStr, ast.NamedExpr, ast.In, ast.NotIn,
        ast.FloorDiv, ast.Div, ast.Mod,
    )
    bad = [type(nd).__name__ for nd in ast.walk(tree) if isinstance(nd, forbidden)]
    assert not bad, f"Forbidden AST nodes: {bad}"

    co = konu4_v65_ocemi_cloudrun_sarif_gate_bps.__code__
    assert len(co.co_names) == 0
    ins = list(dis.get_instructions(co))
    call_ops = sum(1 for i in ins if "CALL" in i.opname or "ATTR" in i.opname)
    is_ops = sum(1 for i in ins if i.opname == "IS_OP")
    assert call_ops == 0 and is_ops == 606

    dunders = [0]

    class ProbeTypeCheckV65:
        def __eq__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("eq_called")

        def __int__(self) -> int:
            dunders[0] += 1
            raise RuntimeError("int_called")

    class DerivedIntV65(int):
        pass

    probes: List[Any] = [
        None, True, False, -1, 101, 1.0, "80", [80], (80,), {80: 1},
        ProbeTypeCheckV65(), DerivedIntV65(80), DerivedIntV65(100), float("nan"), float("inf"),
    ]
    ood_checks = 0
    for slot in range(6):
        for h in probes:
            args: List[Any] = [80, 80, 80, 80, 80, 80]
            args[slot] = h
            assert konu4_v65_ocemi_cloudrun_sarif_gate_bps(*args) == -29800
            ood_checks += 1
    assert dunders[0] == 0

    rng = random.Random(seed)
    pockets = 0
    min_step_r1 = 10**9
    for _ in range(pbt_trials):
        vals = [rng.randint(60, 99) for _ in range(6)]
        step1 = (
            konu4_v65_ocemi_cloudrun_sarif_gate_bps(vals[0] + 1, vals[1], vals[2], vals[3], vals[4], vals[5])
            - konu4_v65_ocemi_cloudrun_sarif_gate_bps(*vals)
        )
        if step1 < min_step_r1:
            min_step_r1 = step1
        h12 = (
            konu4_v65_ocemi_cloudrun_sarif_gate_bps(vals[0] + 1, vals[1] + 1, vals[2], vals[3], vals[4], vals[5])
            + konu4_v65_ocemi_cloudrun_sarif_gate_bps(*vals)
            - konu4_v65_ocemi_cloudrun_sarif_gate_bps(vals[0] + 1, vals[1], vals[2], vals[3], vals[4], vals[5])
            - konu4_v65_ocemi_cloudrun_sarif_gate_bps(vals[0], vals[1] + 1, vals[2], vals[3], vals[4], vals[5])
        )
        if h12 != 2:
            pockets += 1
    assert pockets == 0 and min_step_r1 >= 176

    min_pass = konu4_v65_ocemi_cloudrun_sarif_gate_bps(60, 60, 60, 60, 60, 60)
    lock_80 = konu4_v65_ocemi_cloudrun_sarif_gate_bps(80, 80, 80, 80, 80, 80)
    live_99 = konu4_v65_ocemi_cloudrun_sarif_gate_bps(100, 100, 100, 100, 100, 99)
    max_pass = konu4_v65_ocemi_cloudrun_sarif_gate_bps(100, 100, 100, 100, 100, 100)
    sep_gap = min_pass - konu4_v65_ocemi_cloudrun_sarif_gate_bps(59, 100, 100, 100, 100, 100)
    assert min_pass == 6000 and lock_80 == 32520 and live_99 == 68294 and max_pass == 68640 and sep_gap == 32800
    return {
        "co_names_count": len(co.co_names),
        "is_op_count": is_ops,
        "ood_checks_passed": ood_checks,
        "dunders_invoked": dunders[0],
        "pbt_trials": pbt_trials,
        "submodular_pockets": pockets,
        "min_pass_bps": min_pass,
        "lock80_bps": lock_80,
        "live_99_bps": live_99,
        "max_pass_bps": max_pass,
        "separation_gap_bps": sep_gap,
    }
