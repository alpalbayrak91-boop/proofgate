#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Independent red-team audit & PG35-B6..B10 hardening module for ProofGate PG-35 (BLG-E9C79D49).

Reproduces 5 concrete soundness/determinism gaps in PG-35 v2 (B1..B5) and provides
drop-in hardened replacements (PG35-B6..B10):
  - PG35-B6: Injective alpha-normalization escaping free __alpha_*/__free_* identifiers.
  - PG35-B7: Depth-0 ':' binder-prefix scoping with matched delimiters (blocks return-type
             ascription capture like (MyFalse : Prop) vs (MyTrue : Prop)).
  - PG35-B8: Parameterized/bracketed runtime attribute normalization (implemented_by/extern/csimp).
  - PG35-B9: Case-normalized and unknown-kind fail-closed ConstNode.kind checking.
  - PG35-B10: Deterministic RFC 8785 JCS SHA-256 excluding wall-clock elapsed_ms.
"""
from __future__ import annotations

import json
import re
from typing import Any

from proofgate.pg35_cross_version_axiom_dag_auditor import (
    ArchiveSnapshot,
    AuditPolicy,
    COMPILER_RUNTIME_ATTRS,
    ConstNode,
    POLICY_STANDARD_MATHLIB,
    STANDARD_LEAN_AXIOMS,
    _FORALL_BINDER_RE,
    _IDENT_RE,
    _RESERVED_TYPES,
    evaluate_pg35_benchmark,
    is_permitted_axiom,
    resolve_target_name_checked,
    run_m5_proofgate_pg35_hybrid,
)
from proofgate.spec_diff_sarif_v33 import audit_spec_vs_candidate_v33, jcs_sha256

ALLOWED_CONST_KINDS: frozenset[str] = frozenset({"theorem", "def", "abbrev", "axiom", "opaque"})
_ATTR_HEAD_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)")
_MATCHED_GROUPED_BINDER_RE = re.compile(
    r"(?:\(\s*([A-Za-z_][A-Za-z0-9_'\s]*?)\s*:\s*([^)]+)\)"
    r"|\{\s*([A-Za-z_][A-Za-z0-9_'\s]*?)\s*:\s*([^}]+)\}"
    r"|\[\s*([A-Za-z_][A-Za-z0-9_'\s]*?)\s*:\s*([^\]]+)\])"
)


def split_binder_prefix_v21(expr: str) -> str:
    """PG35-B7: Returns only the top-level binder prefix before the first depth-0 ':'."""
    depth = 0
    for idx, ch in enumerate(expr):
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            if depth > 0:
                depth -= 1
        elif ch == ":" and depth == 0:
            return expr[:idx]
    return ""


def canonicalize_type_alpha_v21(
    type_expr: str,
    trusted_align_map: dict[str, str] | None = None,
) -> str:
    """PG35-B1 + B5 + B6 + B7: Injective simultaneous alpha-normalization."""
    expr = " ".join(type_expr.split())
    if trusted_align_map:
        keys = sorted(trusted_align_map.keys(), key=len, reverse=True)
        if keys:
            pat = re.compile(r"\b(?:" + "|".join(re.escape(k) for k in keys) + r")\b")
            expr = pat.sub(lambda m: trusted_align_map[m.group(0)], expr)

    mapping: dict[str, str] = {}
    counter = 0
    spans: list[tuple[int, str]] = []
    binder_prefix = split_binder_prefix_v21(expr)
    for m in _MATCHED_GROUPED_BINDER_RE.finditer(binder_prefix):
        grp_vars = m.group(1) or m.group(3) or m.group(5) or ""
        spans.append((m.start(), grp_vars))
    for m in _FORALL_BINDER_RE.finditer(expr):
        spans.append((m.start(), m.group(1)))
    spans.sort(key=lambda item: item[0])
    for _, binder_vars in spans:
        for var in binder_vars.split():
            if var not in mapping and var not in _RESERVED_TYPES:
                mapping[var] = f"__alpha_{counter}"
                counter += 1

    def _repl(m: re.Match[str]) -> str:
        tok = m.group(0)
        if tok in mapping:
            return mapping[tok]
        if tok.startswith("__alpha_") or tok.startswith("__free_"):
            return f"__free_{tok}"
        return tok

    return _IDENT_RE.sub(_repl, expr)


def collect_full_kernel_dag_v21(
    snap: ArchiveSnapshot,
    root: str,
    trusted_externals: frozenset[str] = STANDARD_LEAN_AXIOMS,
) -> dict[str, Any]:
    """PG35-B2 + B8 + B9: Full kernel DAG walk with normalized runtime attrs and fail-closed kinds."""
    if root not in snap.nodes:
        return {
            "axioms": set(),
            "runtime_attrs": [],
            "unresolved_deps": [root],
            "invalid_kinds": [],
            "reachable_count": 0,
        }
    seen: set[str] = set()
    axioms: set[str] = set()
    runtime_attrs: set[str] = set()
    unresolved_deps: set[str] = set()
    invalid_kinds: set[str] = set()
    stack: list[str] = [root]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        if cur not in snap.nodes:
            if cur in trusted_externals:
                axioms.add(cur)
            else:
                unresolved_deps.add(cur)
            seen.add(cur)
            continue
        seen.add(cur)
        node = snap.nodes[cur]
        kind_norm = node.kind.strip().lower()
        if kind_norm == "axiom":
            axioms.add(node.name)
        elif kind_norm not in ALLOWED_CONST_KINDS:
            invalid_kinds.add(f"{node.kind}@{node.name}")
        for attr in node.attrs:
            cleaned = attr.strip().lstrip("@").strip("[]() ")
            m_attr = _ATTR_HEAD_RE.match(cleaned)
            if m_attr and m_attr.group(1).lower() in COMPILER_RUNTIME_ATTRS:
                runtime_attrs.add(f"{m_attr.group(1).lower()}@{node.name}")
        stack.extend(node.value_deps)
        stack.extend(node.type_deps)
    return {
        "axioms": axioms,
        "runtime_attrs": sorted(runtime_attrs),
        "unresolved_deps": sorted(unresolved_deps),
        "invalid_kinds": sorted(invalid_kinds),
        "reachable_count": len(seen),
    }


def audit_transition_pg35_v21(
    old_snap: ArchiveSnapshot,
    new_snap: ArchiveSnapshot,
    target: str,
    policy: AuditPolicy = POLICY_STANDARD_MATHLIB,
    trusted_align_map: dict[str, str] | None = None,
) -> dict[str, Any]:
    """PG35-B1..B9 hardened cross-version transition auditor."""
    reasons: list[str] = []
    t_align = trusted_align_map if trusted_align_map is not None else old_snap.align_map
    resolved, res_errs = resolve_target_name_checked(
        target, old_snap, new_snap, trusted_align_map=t_align, max_hops=policy.max_deprecation_hops
    )
    if resolved is None:
        return {"alarm": True, "resolved_target": None, "reasons": res_errs}

    old_node = old_snap.nodes[target]
    new_node = new_snap.nodes[resolved]
    old_canon = canonicalize_type_alpha_v21(old_node.type_expr, t_align)
    new_canon = canonicalize_type_alpha_v21(new_node.type_expr, t_align)
    if old_node.kind.strip().lower() != new_node.kind.strip().lower() or old_canon != new_canon:
        reasons.append(f"TYPE_SIGNATURE_DRIFT:{target}->{resolved}")
    if old_node.is_public and not new_node.is_public:
        reasons.append(f"PUBLIC_VISIBILITY_DOWNGRADE:{resolved}")

    dag_new = collect_full_kernel_dag_v21(new_snap, resolved, policy.trusted_stdlib_externals)
    for udep in dag_new["unresolved_deps"]:
        reasons.append(f"UNRESOLVED_DANGLING_DEP:{udep}")
    for ikind in dag_new["invalid_kinds"]:
        reasons.append(f"UNEXPECTED_CONST_KIND:{ikind}")
    for ax in sorted(dag_new["axioms"]):
        if not is_permitted_axiom(ax, policy):
            reasons.append(f"UNPERMITTED_AXIOM:{ax}")
    if policy.forbid_runtime_attrs_in_transitive_closure:
        for rattr in dag_new["runtime_attrs"]:
            reasons.append(f"TRANSITIVE_RUNTIME_REPLACEMENT:{rattr}")

    for node_name, src_text in new_snap.source_files.items():
        res_v33 = audit_spec_vs_candidate_v33(src_text, src_text)
        for r in res_v33["reasons"]:
            if policy.allow_native_eval and r.startswith("REJECT_NATIVE_EVAL:"):
                continue
            reasons.append(f"SOURCE_HYGIENE({node_name}):{r}")

    return {
        "alarm": len(reasons) > 0,
        "resolved_target": resolved,
        "reasons": reasons,
        "reachable_nodes": dag_new["reachable_count"],
    }


def deterministic_benchmark_jcs_sha256(rep: dict[str, Any]) -> str:
    """PG35-B10: Computes deterministic RFC 8785 JCS SHA-256 excluding wall-clock elapsed_ms."""
    payload = {k: v for k, v in rep.items() if k not in {"elapsed_ms", "jcs_sha256"}}
    return jcs_sha256(payload)


def run_redteam_audit() -> dict[str, Any]:
    """Runs all 5 PG35-B6..B10 counterexamples comparing v2 (B1..B5) vs v2.1 (B1..B10)."""
    old_b6 = ArchiveSnapshot("v4.28.0", {"T": ConstNode("T", "theorem", "(x : Nat) : x = __alpha_0")})
    new_b6 = ArchiveSnapshot("v4.36.0", {"T": ConstNode("T", "theorem", "(x : Nat) : x = x")})

    old_b7 = ArchiveSnapshot("v4.28.0", {"T": ConstNode("T", "theorem", "(a : Nat) : (MyFalse : Prop)")})
    new_b7 = ArchiveSnapshot("v4.36.0", {"T": ConstNode("T", "theorem", "(a : Nat) : (MyTrue : Prop)")})

    old_b8 = ArchiveSnapshot(
        "v4.28.0",
        {"T": ConstNode("T", "theorem", "(n : Nat) : n = n", value_deps=("H",)), "H": ConstNode("H", "def", "Nat -> Nat")},
    )
    new_b8 = ArchiveSnapshot(
        "v4.36.0",
        {
            "T": ConstNode("T", "theorem", "(n : Nat) : n = n", value_deps=("H",)),
            "H": ConstNode("H", "def", "Nat -> Nat", attrs=("implemented_by fastFake", '@[extern "c_zero"]')),
        },
    )

    old_b9 = ArchiveSnapshot("v4.28.0", {"T": ConstNode("T", "theorem", "(n : Nat) : n = n")})
    new_b9 = ArchiveSnapshot(
        "v4.36.0",
        {"T": ConstNode("T", "theorem", "(n : Nat) : n = n", value_deps=("Evil",)), "Evil": ConstNode("Evil", "AXIOM", "False")},
    )

    rep1 = evaluate_pg35_benchmark()
    rep2 = evaluate_pg35_benchmark()

    checks = {
        "PG35-B6_alpha0_capture": {
            "v2_alarm": run_m5_proofgate_pg35_hybrid(old_b6, new_b6, "T", POLICY_STANDARD_MATHLIB)["alarm"],
            "v21_alarm": audit_transition_pg35_v21(old_b6, new_b6, "T", POLICY_STANDARD_MATHLIB)["alarm"],
        },
        "PG35-B7_ascription_bypass": {
            "v2_alarm": run_m5_proofgate_pg35_hybrid(old_b7, new_b7, "T", POLICY_STANDARD_MATHLIB)["alarm"],
            "v21_alarm": audit_transition_pg35_v21(old_b7, new_b7, "T", POLICY_STANDARD_MATHLIB)["alarm"],
        },
        "PG35-B8_param_runtime_attr": {
            "v2_alarm": run_m5_proofgate_pg35_hybrid(old_b8, new_b8, "T", POLICY_STANDARD_MATHLIB)["alarm"],
            "v21_alarm": audit_transition_pg35_v21(old_b8, new_b8, "T", POLICY_STANDARD_MATHLIB)["alarm"],
        },
        "PG35-B9_kind_case_bypass": {
            "v2_alarm": run_m5_proofgate_pg35_hybrid(old_b9, new_b9, "T", POLICY_STANDARD_MATHLIB)["alarm"],
            "v21_alarm": audit_transition_pg35_v21(old_b9, new_b9, "T", POLICY_STANDARD_MATHLIB)["alarm"],
        },
        "PG35-B10_deterministic_jcs": {
            "v2_deterministic": rep1["jcs_sha256"] == rep2["jcs_sha256"],
            "v21_deterministic": deterministic_benchmark_jcs_sha256(rep1) == deterministic_benchmark_jcs_sha256(rep2),
            "v21_jcs_sha256": deterministic_benchmark_jcs_sha256(rep1),
        },
    }
    all_v21_pass = (
        checks["PG35-B6_alpha0_capture"]["v21_alarm"]
        and checks["PG35-B7_ascription_bypass"]["v21_alarm"]
        and checks["PG35-B8_param_runtime_attr"]["v21_alarm"]
        and checks["PG35-B9_kind_case_bypass"]["v21_alarm"]
        and checks["PG35-B10_deterministic_jcs"]["v21_deterministic"]
    )
    return {"tool": "PG35-v2.1-RedTeam-Verifier", "all_v21_pass": all_v21_pass, "checks": checks}


if __name__ == "__main__":
    print(json.dumps(run_redteam_audit(), indent=2, ensure_ascii=False))
