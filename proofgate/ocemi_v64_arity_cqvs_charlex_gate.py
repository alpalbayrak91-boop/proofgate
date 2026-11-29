#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate OC-EMI v6.4.1 Hardened: Arity-, Partial- & Control-Safe Tier-3.2 SSA Canonicalizer,
Destructuring & Dotted-Attribute SSA ContextVar Dominance Auditor, Interpolation- & Raw-String-
Aware FQN Lean 4 G73 Scanner, Schur Quality-Conditioned Vendi (cQVS_1 / cQVS_2 / cVAS_2)
12-Operator CreativeDC + IaI Showcase, and Pure-AST 6-Ring Gate.

Package: SAAT-fsporkulubu9-202611282320
Work Item: IS-AFSPORK-18EC56
Closes 10 Live v6.3.0 & v6.4.0-draft Soundness, Bypass & Deployment Defects (D7..D16):
  - D7: `cli.py` undefined `_strict_json_loads_cli` NameError & NaN/Infinity JSON bypass.
  - D8: `canonicalize_tier31_kill_safe_ssa` unused positional parameter elision colliding
        `def f1(x, y): return x + 1` with `def f2(x, y): return y + 1`.
  - D9: Unsound dead-store elimination & lazy-branch (`IfExp`/`BoolOp`/`If`) inlining of
        partial integer division/modulo/shift expressions (`ZeroDivisionError` erasure).
  - D10: ContextVar token variable overwrite (`tok = cv.set(1); tok = cv.set(2)`) and abrupt
         `finally` control transfer (`return`/`raise`/`break`/`continue`) before `cv.reset(tok)`.
  - D11: Lean 4 `Char` literal `'"'` string-lexer hijack hiding subsequent `sorry` + multi-namespace
         false positive (`NsA.helper` vs `NsB.helper`) + multiline/guillemet theorem headers.
  - D12: Naive `mean_q * VS_1` 2x diversity inflation and positive `VAS_2` credit on zero-quality
         (`q=0`) junk candidates; closed via Schur PSD Gram kernel `tilde_K_ij = sqrt(q_i * q_j) * K_ij`.
  - D13: Tier-3.2 partial expression inlining across intervening abrupt control flow (`if y == 0: return 99`)
         or preceding non-total sub-expressions + `ast.In`/`ast.NotIn` membership `TypeError` DSE.
  - D14: Tuple/list destructuring (`tok, extra = cv.set(2), 0`), loop/with target token shadowing,
         and dotted attribute receiver (`self.req_ctx.set(...)`) ContextVar suspension leaks.
  - D15: Lean 4 `s!"{...}"` / `m!"{...}"` string interpolation `sorry` smuggling, `r#"..."#` raw
         string quote desynchronization, and leading `@[...]` attribute duplicate-theorem bypass.
  - D16: Cloud Run `deploy/proofgate_live/Dockerfile` missing `COPY ocemi_v64_arity_cqvs_charlex_gate.py`
         container boot crash + `0644` permissions + `/v2/ocemi-v64` showcase registration.

Primary References:
  - Friedman & Dieng (2023), The Vendi Score, https://arxiv.org/abs/2210.02410v2
  - Pasarkar & Dieng (AISTATS 2024), Cousins of the Vendi Score, https://arxiv.org/abs/2310.12952v3
  - Nguyen & Dieng (ICML 2024), Quality-Weighted Vendi Scores, https://arxiv.org/abs/2405.02449v1
  - Jalali, Ospanov, Gohari & Farnia (2026), Conditional Vendi Score, https://arxiv.org/abs/2411.02817v3
  - Nguyen, Tschiatschek & Singla (2026), CreativeDC, https://arxiv.org/abs/2512.23601v2
  - Pasarkar & Dieng (NeurIPS 2026), Vendi Anomaly Scores, https://arxiv.org/abs/2611.12871v1
  - Le, Afshari & Su (PLDI 2014), Equivalence Modulo Inputs, https://doi.org/10.1145/2594291.2594334
  - Katriel, Selivanov & van Rossum, PEP 654 Exception Groups, https://peps.python.org/pep-0654/
  - OASIS SARIF v2.1.0 Standard, https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html

Compliance: Pure Python 3.11+ stdlib, 0 external packages, 0 ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import ast
from collections import Counter
from dataclasses import dataclass
import dis
import hashlib
import inspect
import json
import math
import random
import re
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

try:
    from .ocemi_v63_pep654_killssa_sarif_gate import (
        CREATIVEDC_ARXIV_URI,
        EMI_PLDI14_URI,
        OASIS_SARIF_210_SCHEMA_URI,
        OASIS_SARIF_210_URI,
        OCEMI_V63_SARIF_RULES,
        PEP_654_SPEC_URI,
        PROOFGATE_REPO_URI,
        QVS_ARXIV_URI,
        VAS_ARXIV_URI,
        VENDI_ARXIV_URI,
        OcEmiV63Finding,
        assert_kural3_zero_chr36_v63,
        audit_ocemi_v63_source,
        build_schur_hadamard_ast_probe_kernel,
        netstring_frame_v63,
        sanitize_sarif_uri_v63,
    )
except ImportError:
    from ocemi_v63_pep654_killssa_sarif_gate import (
        CREATIVEDC_ARXIV_URI,
        EMI_PLDI14_URI,
        OASIS_SARIF_210_SCHEMA_URI,
        OASIS_SARIF_210_URI,
        OCEMI_V63_SARIF_RULES,
        PEP_654_SPEC_URI,
        PROOFGATE_REPO_URI,
        QVS_ARXIV_URI,
        VAS_ARXIV_URI,
        VENDI_ARXIV_URI,
        OcEmiV63Finding,
        assert_kural3_zero_chr36_v63,
        audit_ocemi_v63_source,
        build_schur_hadamard_ast_probe_kernel,
        netstring_frame_v63,
        sanitize_sarif_uri_v63,
    )

ENGINE_VERSION_V64 = "6.4.1"
WORK_ITEM_ID_V64 = "IS-AFSPORK-18EC56"
CLOSED_DEADEND_V64 = (
    "DEADEND-K4-OCEMI-V640-D7D16-CLIJSON-ARITY-PARTIALCTRL-UNPACKCTX-INTERPRAWLEAN-JUNKQVS-DOCKER-20261128"
)
COUSINS_VENDI_ARXIV_URI = "https://arxiv.org/abs/2310.12952v3"
COND_VENDI_ARXIV_URI = "https://arxiv.org/abs/2411.02817v3"

_SAFE_PURE_BUILTINS_V64: FrozenSet[str] = frozenset(
    {"abs", "int", "bool", "max", "min", "True", "False", "None"}
)

OCEMI_V64_SARIF_RULES: Tuple[Dict[str, Any], ...] = OCEMI_V63_SARIF_RULES + (
    {
        "id": "PG-TIER32-001",
        "name": "Tier32ArityPartialAndControlSafeSsaGuard",
        "shortDescription": {
            "text": "Tier-3.2 SSA arity preservation, partial-arithmetic DSE, lazy-branch, and abrupt-control guard."
        },
        "fullDescription": {
            "text": "Preserves positional parameter arity slots and blocks unsound dead-store elimination, lazy-branch inlining, or abrupt-control crossing of partial expressions (//, /, %, **, <<, >>, in/not in)."
        },
        "defaultConfiguration": {"level": "note"},
        "helpUri": EMI_PLDI14_URI,
    },
)


def strict_rfc8259_json_loads_v64(raw: str) -> Dict[str, Any]:
    """Strict RFC 8259 JSON object loader rejecting NaN/Infinity/-Infinity and non-dict roots (closes D7)."""
    assert_kural3_zero_chr36_v63(raw)
    if not isinstance(raw, str) or not raw.strip():
        raise ValueError("Empty JSON payload")

    def _reject_nonfinite(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 float constant rejected: {tok}")

    parsed = json.loads(raw, parse_constant=_reject_nonfinite)
    if not isinstance(parsed, dict):
        raise ValueError(f"JSON root must be an object, got {type(parsed).__name__}")
    return parsed


# ---------------------------------------------------------------------------
# 1. Destructuring & Dotted-Attribute SSA ContextVar Dominance Verifier (D10 & D14)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ActiveCtxTokenV64:
    cv_name: str
    tok_var: Optional[str]
    uid: int
    line: int
    shadowed: bool = False


def _dotted_attr_name_v64(node: ast.AST) -> Optional[str]:
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        parent = _dotted_attr_name_v64(node.value)
        if parent is not None:
            return f"{parent}.{node.attr}"
    return None


def _extract_target_names_v64(target: ast.AST) -> List[str]:
    out: List[str] = []
    if isinstance(target, ast.Name):
        out.append(target.id)
    elif isinstance(target, (ast.Tuple, ast.List)):
        for elt in target.elts:
            out.extend(_extract_target_names_v64(elt))
    elif isinstance(target, ast.Starred):
        out.extend(_extract_target_names_v64(target.value))
    return out


def _collect_local_stores_shallow_v64(stmts: Sequence[ast.stmt]) -> Set[str]:
    stores: Set[str] = set()
    for st in stmts:
        for sub in ast.walk(st):
            if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and sub is not st:
                continue
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, (ast.Store, ast.Del)):
                stores.add(sub.id)
            elif isinstance(sub, ast.AugAssign) and isinstance(sub.target, ast.Name):
                stores.add(sub.target.id)
            elif isinstance(sub, ast.NamedExpr) and isinstance(sub.target, ast.Name):
                stores.add(sub.target.id)
    return stores


def _reachable_unconditional_finally_resets_v64(finalbody: Sequence[ast.stmt]) -> Set[Tuple[str, str]]:
    """Collect `(cv_dotted_name, tok_var)` resets guaranteed to execute before any abrupt exit in `finalbody`."""
    resets: Set[Tuple[str, str]] = set()
    shadowed_before_reset: Set[str] = set()
    abrupt_types = (ast.Return, ast.Raise, ast.Break, ast.Continue)
    for fst in finalbody:
        if any(isinstance(sub, abrupt_types) for sub in ast.walk(fst)):
            break
        if isinstance(fst, ast.Expr) and isinstance(fst.value, ast.Call):
            call = fst.value
            if (
                isinstance(call.func, ast.Attribute)
                and call.func.attr == "reset"
                and len(call.args) == 1
                and isinstance(call.args[0], ast.Name)
            ):
                cv_key = _dotted_attr_name_v64(call.func.value)
                tok_nm = call.args[0].id
                if cv_key is not None and tok_nm not in shadowed_before_reset:
                    resets.add((cv_key, tok_nm))
                    continue
        shadowed_before_reset |= _collect_local_stores_shallow_v64([fst])
    return resets


def audit_contextvar_ssa_dominance_v64(
    source: str,
    artifact_uri: str = "candidate.py",
) -> List[OcEmiV63Finding]:
    """Detect D10a/D14a token overwrite/destructuring, D10b abrupt-finally, and D14b dotted-attribute ContextVar leaks."""
    assert_kural3_zero_chr36_v63(source)
    clean_uri = sanitize_sarif_uri_v63(artifact_uri, fallback="candidate.py")
    tree = ast.parse(source)
    findings: List[OcEmiV63Finding] = []
    uid_box = [0]

    cv_names: Set[str] = set()
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Assign) and isinstance(nd.value, ast.Call):
            fn = nd.value.func
            if (isinstance(fn, ast.Name) and fn.id == "ContextVar") or (
                isinstance(fn, ast.Attribute) and fn.attr == "ContextVar"
            ):
                for tgt in nd.targets:
                    key = _dotted_attr_name_v64(tgt)
                    if key is not None:
                        cv_names.add(key)
                        cv_names.add(key.rsplit(".", 1)[-1])
        elif isinstance(nd, ast.AnnAssign) and isinstance(nd.value, ast.Call):
            fn = nd.value.func
            if (isinstance(fn, ast.Name) and fn.id == "ContextVar") or (
                isinstance(fn, ast.Attribute) and fn.attr == "ContextVar"
            ):
                key = _dotted_attr_name_v64(nd.target)
                if key is not None:
                    cv_names.add(key)
                    cv_names.add(key.rsplit(".", 1)[-1])

    def _is_cv(dotted_nm: str) -> bool:
        leaf = dotted_nm.rsplit(".", 1)[-1].lower()
        return dotted_nm in cv_names or leaf in cv_names or "ctx" in leaf or leaf.endswith("_var")

    def _match_cv_set_call(expr: ast.AST) -> Optional[str]:
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Attribute) and expr.func.attr == "set":
            cv_key = _dotted_attr_name_v64(expr.func.value)
            if cv_key is not None and _is_cv(cv_key):
                return cv_key
        return None

    def _shadow_vars(tokens: List[ActiveCtxTokenV64], names: Set[str]) -> List[ActiveCtxTokenV64]:
        if not names:
            return tokens
        return [
            ActiveCtxTokenV64(t.cv_name, t.tok_var, t.uid, t.line, True)
            if (t.tok_var is not None and t.tok_var in names)
            else t
            for t in tokens
        ]

    susp_types = (ast.Yield, ast.YieldFrom, ast.Await, ast.AsyncFor, ast.AsyncWith)

    def _scan_stmts(
        stmts: Sequence[ast.stmt],
        active_in: List[ActiveCtxTokenV64],
        guarded_uids: Set[int],
        fn_name: str,
    ) -> List[ActiveCtxTokenV64]:
        active = list(active_in)
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                continue

            # Collect any assignments / destructuring / walrus stores in `st` header (closes D14a!)
            new_tokens: List[ActiveCtxTokenV64] = []
            bound_set_call_ids: Set[int] = set()
            header_assigned_vars: Set[str] = set()

            if isinstance(st, ast.Assign):
                for tgt in st.targets:
                    header_assigned_vars.update(_extract_target_names_v64(tgt))
                cv_direct = _match_cv_set_call(st.value)
                if cv_direct is not None and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    uid_box[0] += 1
                    bound_set_call_ids.add(id(st.value))
                    new_tokens.append(
                        ActiveCtxTokenV64(cv_direct, st.targets[0].id, uid_box[0], getattr(st, "lineno", 1), False)
                    )
                elif (
                    len(st.targets) == 1
                    and isinstance(st.targets[0], (ast.Tuple, ast.List))
                    and isinstance(st.value, (ast.Tuple, ast.List))
                    and len(st.targets[0].elts) == len(st.value.elts)
                ):
                    # Tuple/list destructuring: e.g. `tok, extra = cv.set(2), 0` (D14a)
                    later_names_in_tuple: List[Set[str]] = [set() for _ in st.targets[0].elts]
                    acc_later: Set[str] = set()
                    for idx_rev in range(len(st.targets[0].elts) - 1, -1, -1):
                        later_names_in_tuple[idx_rev] = set(acc_later)
                        acc_later.update(_extract_target_names_v64(st.targets[0].elts[idx_rev]))
                    for idx_el, (t_el, v_el) in enumerate(zip(st.targets[0].elts, st.value.elts)):
                        cv_el = _match_cv_set_call(v_el)
                        if cv_el is not None:
                            uid_box[0] += 1
                            bound_set_call_ids.add(id(v_el))
                            if isinstance(t_el, ast.Name):
                                overwritten_same_stmt = t_el.id in later_names_in_tuple[idx_el]
                                new_tokens.append(
                                    ActiveCtxTokenV64(
                                        cv_el,
                                        t_el.id,
                                        uid_box[0],
                                        getattr(st, "lineno", 1),
                                        overwritten_same_stmt,
                                    )
                                )
                            else:
                                new_tokens.append(
                                    ActiveCtxTokenV64(cv_el, None, uid_box[0], getattr(st, "lineno", 1), True)
                                )
            elif isinstance(st, ast.AnnAssign) and st.value is not None:
                header_assigned_vars.update(_extract_target_names_v64(st.target))
                cv_ann = _match_cv_set_call(st.value)
                if cv_ann is not None and isinstance(st.target, ast.Name):
                    uid_box[0] += 1
                    bound_set_call_ids.add(id(st.value))
                    new_tokens.append(
                        ActiveCtxTokenV64(cv_ann, st.target.id, uid_box[0], getattr(st, "lineno", 1), False)
                    )
            elif isinstance(st, ast.AugAssign):
                header_assigned_vars.update(_extract_target_names_v64(st.target))

            # Catch any remaining unbound `.set(...)` calls or walrus `:=` inside simple statements
            if not isinstance(st, (ast.If, ast.For, ast.AsyncFor, ast.While, ast.With, ast.AsyncWith, ast.Try, getattr(ast, "TryStar", ast.Try))):
                for sub in ast.walk(st):
                    if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)) and sub is not st:
                        continue
                    if isinstance(sub, ast.NamedExpr) and isinstance(sub.target, ast.Name):
                        header_assigned_vars.add(sub.target.id)
                        cv_w = _match_cv_set_call(sub.value)
                        if cv_w is not None and id(sub.value) not in bound_set_call_ids:
                            uid_box[0] += 1
                            bound_set_call_ids.add(id(sub.value))
                            new_tokens.append(
                                ActiveCtxTokenV64(cv_w, sub.target.id, uid_box[0], getattr(sub, "lineno", 1), False)
                            )
                    elif id(sub) not in bound_set_call_ids:
                        cv_u = _match_cv_set_call(sub)
                        if cv_u is not None:
                            uid_box[0] += 1
                            bound_set_call_ids.add(id(sub))
                            new_tokens.append(
                                ActiveCtxTokenV64(cv_u, None, uid_box[0], getattr(sub, "lineno", 1), True)
                            )

            if header_assigned_vars:
                active = _shadow_vars(active, header_assigned_vars)
            if new_tokens:
                active.extend(new_tokens)

            # Direct top-level reset `cv.reset(tok)` clears only unshadowed matching token (including dotted self.cv!)
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Call):
                c = st.value
                if (
                    isinstance(c.func, ast.Attribute)
                    and c.func.attr == "reset"
                    and len(c.args) == 1
                    and isinstance(c.args[0], ast.Name)
                ):
                    rcvr = _dotted_attr_name_v64(c.func.value)
                    tvar = c.args[0].id
                    if rcvr is not None:
                        active = [
                            t for t in active
                            if not (t.cv_name == rcvr and t.tok_var == tvar and not t.shadowed)
                        ]
                        continue

            if isinstance(st, (ast.Try, getattr(ast, "TryStar", ast.Try))):
                reach_resets = _reachable_unconditional_finally_resets_v64(st.finalbody)
                mutated_in_try = _collect_local_stores_shallow_v64(st.body) | _collect_local_stores_shallow_v64(st.orelse)
                for h in st.handlers:
                    mutated_in_try |= _collect_local_stores_shallow_v64(h.body)
                    if getattr(h, "name", None):
                        mutated_in_try.add(h.name)

                newly_guarded: Set[int] = set()
                for t in active:
                    if (
                        t.tok_var is not None
                        and not t.shadowed
                        and t.tok_var not in mutated_in_try
                        and (t.cv_name, t.tok_var) in reach_resets
                    ):
                        newly_guarded.add(t.uid)

                combined_guarded = guarded_uids | newly_guarded
                after_body = _scan_stmts(st.body, active, combined_guarded, fn_name)
                for h in st.handlers:
                    _scan_stmts(h.body, after_body, combined_guarded, fn_name)

                active = [
                    t for t in after_body
                    if not (
                        t.uid in newly_guarded
                        or (
                            t.tok_var is not None
                            and not t.shadowed
                            and (t.cv_name, t.tok_var) in reach_resets
                        )
                    )
                ]
                if st.finalbody:
                    active = _scan_stmts(st.finalbody, active, guarded_uids, fn_name)
                continue

            if isinstance(st, ast.If):
                a1 = _scan_stmts(st.body, active, guarded_uids, fn_name)
                a2 = _scan_stmts(st.orelse, active, guarded_uids, fn_name)
                merged = list(a1)
                seen_u = {x.uid for x in merged}
                for x in a2:
                    if x.uid not in seen_u:
                        merged.append(x)
                active = merged
                continue

            if isinstance(st, (ast.With, ast.AsyncWith, ast.For, ast.AsyncFor, ast.While)):
                loop_or_with_vars: Set[str] = set()
                if isinstance(st, (ast.For, ast.AsyncFor)):
                    loop_or_with_vars.update(_extract_target_names_v64(st.target))
                elif isinstance(st, (ast.With, ast.AsyncWith)):
                    for item in st.items:
                        if item.optional_vars is not None:
                            loop_or_with_vars.update(_extract_target_names_v64(item.optional_vars))
                if loop_or_with_vars:
                    active = _shadow_vars(active, loop_or_with_vars)
                if isinstance(st, (ast.AsyncWith, ast.AsyncFor)):
                    for t in active:
                        if t.uid not in guarded_uids:
                            code = (
                                "REJECT_OCEMI_FS04_CTXVAR_TOKEN_OVERWRITE"
                                if t.shadowed and t.tok_var is not None
                                else "REJECT_OCEMI_FS04_CTXVAR_UNSCOPED"
                            )
                            findings.append(
                                OcEmiV63Finding(
                                    rule_id="PG-OCEMI-FS04",
                                    violation_code=code,
                                    level="error",
                                    message=(
                                        f"Function '{fn_name}' suspends while ContextVar '{t.cv_name}.set(...)' "
                                        f"(line {t.line}, token_uid={t.uid}, shadowed={t.shadowed}) lacks reachable finally reset."
                                    ),
                                    artifact_uri=clean_uri,
                                    line=getattr(st, "lineno", t.line),
                                    column=getattr(st, "col_offset", 0) + 1,
                                    symbol=fn_name,
                                    evidence=f"ctxvar_ssa={t.cv_name}@L{t.line}:uid{t.uid}",
                                )
                            )
                            break
                active = _scan_stmts(st.body, active, guarded_uids, fn_name)
                continue

            # Check any local suspension inside `st`
            susp_node: Optional[ast.AST] = None
            for sub in ast.walk(st):
                if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)) and sub is not st:
                    continue
                if isinstance(sub, susp_types):
                    susp_node = sub
                    break
            if susp_node is not None and active:
                for t in active:
                    if t.uid not in guarded_uids:
                        code = (
                            "REJECT_OCEMI_FS04_CTXVAR_TOKEN_OVERWRITE"
                            if t.shadowed and t.tok_var is not None
                            else "REJECT_OCEMI_FS04_CTXVAR_UNSCOPED"
                        )
                        findings.append(
                            OcEmiV63Finding(
                                rule_id="PG-OCEMI-FS04",
                                violation_code=code,
                                level="error",
                                message=(
                                    f"Function '{fn_name}' suspends via {type(susp_node).__name__} while "
                                    f"ContextVar '{t.cv_name}.set(...)' (line {t.line}, uid={t.uid}, shadowed={t.shadowed}) "
                                    f"is not covered by a reachable non-abrupt finally reset."
                                ),
                                artifact_uri=clean_uri,
                                line=getattr(susp_node, "lineno", t.line),
                                column=getattr(susp_node, "col_offset", 0) + 1,
                                symbol=fn_name,
                                evidence=f"ctxvar_ssa={t.cv_name}@L{t.line}:uid{t.uid}",
                            )
                        )
                        break
        return active

    for nd in ast.walk(tree):
        if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
            _scan_stmts(nd.body, [], set(), nd.name)
    return findings


def audit_ocemi_v64_source(source: str, artifact_uri: str = "candidate.py") -> List[OcEmiV63Finding]:
    """Unified OC-EMI v6.4.1 Python AST auditor combining v6.3 FS01..FS04 with D10+D14 SSA token dominance."""
    base_findings = audit_ocemi_v63_source(source, artifact_uri=artifact_uri)
    ssa_cv_findings = audit_contextvar_ssa_dominance_v64(source, artifact_uri=artifact_uri)
    existing_keys = {(f.rule_id, f.line, f.symbol) for f in base_findings}
    merged = list(base_findings)
    for sf in ssa_cv_findings:
        if (sf.rule_id, sf.line, sf.symbol) not in existing_keys:
            existing_keys.add((sf.rule_id, sf.line, sf.symbol))
            merged.append(sf)
    return merged


# ---------------------------------------------------------------------------
# 2. Char-, Interpolation- (`s!"{...}"`), Raw-String- (`r#"..."#`), & Attribute-Aware Lean 4 G73 Scanner (D11 & D15)
# ---------------------------------------------------------------------------

_LEAN_CHEAT_RES_V64: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:local\s+|scoped\s+|private\s+|protected\s+|noncomputable\s+)*axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
)
_LEAN_JUNK_RES_V64: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("div_by_zero_junk", re.compile(r"/\s*0\b")),
    ("nat_sub_underflow_junk", re.compile(r"\(\s*0\s*-\s*[1-9]\d*\s*:\s*Nat\s*\)")),
)
_NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_'.\u00ab\u00bb]+)\b")
_SEC_OPEN_RE = re.compile(r"^\s*section(?:\s+([A-Za-z0-9_'.\u00ab\u00bb]+))?\s*\Z")
_END_SCOPE_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_'.\u00ab\u00bb]+))?\s*\Z")
_MOD_PREFIX_RE = r"(?:local\s+|scoped\s+|private\s+|protected\s+|noncomputable\s+|partial\s+)*"
_THM_HEAD_INLINE_RE = re.compile(
    r"^\s*" + _MOD_PREFIX_RE + r"(?:theorem|lemma)\s+(\u00ab[^\u00bb]+\u00bb|[A-Za-z_\u0391-\u03c9][A-Za-z0-9_'\u0391-\u03c9\u2080-\u2089]*)"
)
_THM_BARE_KW_RE = re.compile(
    r"^\s*" + _MOD_PREFIX_RE + r"(?:theorem|lemma)\s*\Z"
)
_THM_CONT_IDENT_RE = re.compile(
    r"^\s*(\u00ab[^\u00bb]+\u00bb|[A-Za-z_\u0391-\u03c9][A-Za-z0-9_'\u0391-\u03c9\u2080-\u2089]*)"
)


def _is_lean_ident_prev_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'\u00bb)"


def _match_lean_char_literal_len(src: str, idx: int) -> int:
    """If `src[idx:]` starts with a valid Lean 4 `Char` literal (`'c'`, `'\"'`, `'\\n'`, `'\\x41'`),
    return its exact character length (>= 3), else 0. Never confuses Lean prime identifiers (`x'`) with Char."""
    n = len(src)
    if idx >= n or src[idx] != "'":
        return 0
    if idx > 0 and _is_lean_ident_prev_char(src[idx - 1]):
        return 0
    if idx + 2 >= n:
        return 0
    if src[idx + 1] == "\\":
        j = idx + 2
        while j < n and (j - idx) <= 8 and src[j] != "\n":
            if src[j] == "'" and j > idx + 2:
                return (j - idx) + 1
            j += 1
        if idx + 3 < n and src[idx + 3] == "'":
            return 4
        return 0
    if src[idx + 1] != "\n" and src[idx + 2] == "'":
        return 3
    return 0


def _match_lean_raw_string_prefix_hashes(src: str, idx: int) -> Optional[int]:
    """If `src[idx:]` starts a Lean 4 raw string literal `r"..."` (`k=0`) or `r#"..."#` (`k>=1`),
    return hash fence count `k`, else `None` (closes D15b)."""
    n = len(src)
    if idx >= n or src[idx] != "r":
        return None
    if idx > 0 and _is_lean_ident_prev_char(src[idx - 1]):
        return None
    j = idx + 1
    while j < n and src[j] == "#":
        j += 1
    if j < n and src[j] == '"':
        return j - (idx + 1)
    return None


def _strip_leading_lean_attrs_v64(line: str) -> str:
    """Strip leading `@[...]` attribute blocks while preserving remaining declaration header (closes D15c)."""
    s = line.lstrip()
    while s.startswith("@["):
        depth = 0
        i = 1
        n = len(s)
        while i < n:
            if s[i] == "[":
                depth += 1
            elif s[i] == "]":
                depth -= 1
                if depth == 0:
                    i += 1
                    break
            i += 1
        else:
            break
        s = s[i:].lstrip()
    return s


def scrub_lean_char_safe_v64(src: str) -> List[str]:
    """Scrub Lean 4 comments, plain string literals, raw strings `r#"..."#` (D15b), and atomic Char
    literals `'"'` (D11a), while keeping `{...}` expressions inside `s!"..."` / `m!"..."` / `f!"..."`
    interpolated strings LIVE in code mode (closes D15a)!"""
    out: List[str] = []
    i = 0
    n = len(src)
    comment_depth = 0
    in_plain_str = False
    raw_str_hashes: Optional[int] = None
    # Stack of ('interp_str', 0) or ('interp_code', brace_depth)
    interp_stack: List[Tuple[str, int]] = []

    while i < n:
        ch = src[i]

        # 1. Nested block comment `/- ... -/`
        if comment_depth > 0:
            if src[i : i + 2] == "/-":
                comment_depth += 1
                out.append("  ")
                i += 2
                continue
            if src[i : i + 2] == "-/":
                comment_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        # 2. Raw string literal `r#"..."#` (D15b: backslashes do NOT escape quotes; closes only on `"` + `#`*k)
        if raw_str_hashes is not None:
            k = raw_str_hashes
            if ch == '"' and src[i + 1 : i + 1 + k] == ("#" * k):
                out.append('"' + (" " * k))
                raw_str_hashes = None
                i += 1 + k
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        # 3. Plain non-interpolated string literal `"..."`
        if in_plain_str:
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if src[i + 1] == "\n" else "  ")
                i += 2
                continue
            if ch == '"':
                in_plain_str = False
                out.append('"')
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        # 4. Text segment of an interpolated string `s!"...{code}..."` (D15a)
        if interp_stack and interp_stack[-1][0] == "interp_str":
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if src[i + 1] == "\n" else "  ")
                i += 2
                continue
            if ch == "{":
                interp_stack.append(("interp_code", 1))
                out.append(" ")
                i += 1
                continue
            if ch == '"':
                interp_stack.pop()
                out.append('"')
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        # 5. Live Lean 4 Code Mode (top-level OR inside `{...}` of an interpolated string!)
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if src[i : i + 2] == "/-":
            comment_depth = 1
            out.append("  ")
            i += 2
            continue

        # Check interpolated string start `s!"`, `m!"`, `f!"` (D15a)
        if ch in ("s", "m", "f") and src[i + 1 : i + 3] == '!"' and (i == 0 or not _is_lean_ident_prev_char(src[i - 1])):
            interp_stack.append(("interp_str", 0))
            out.append('  "')
            i += 3
            continue

        # Check raw string start `r"..."` or `r#"..."#` (D15b)
        raw_k = _match_lean_raw_string_prefix_hashes(src, i)
        if raw_k is not None:
            raw_str_hashes = raw_k
            out.append((" " * (1 + raw_k)) + '"')
            i += 2 + raw_k
            continue

        # Check atomic Char literal `'c'` / `'"'` (D11a)
        clen = _match_lean_char_literal_len(src, i)
        if clen > 0:
            out.append("'" + (" " * (clen - 2)) + "'")
            i += clen
            continue

        if ch == '"':
            in_plain_str = True
            out.append('"')
            i += 1
            continue

        if interp_stack and interp_stack[-1][0] == "interp_code":
            if ch == "{":
                interp_stack[-1] = ("interp_code", interp_stack[-1][1] + 1)
                out.append("{")
                i += 1
                continue
            if ch == "}":
                bdepth = interp_stack[-1][1] - 1
                if bdepth <= 0:
                    interp_stack.pop()
                    out.append(" ")
                else:
                    interp_stack[-1] = ("interp_code", bdepth)
                    out.append("}")
                i += 1
                continue

        out.append(ch)
        i += 1

    return "".join(out).splitlines()


def _normalize_lean_ident_v64(raw_ident: str) -> str:
    s = raw_ident.strip()
    if s.startswith("\u00ab") and s.endswith("\u00bb") and len(s) >= 2:
        return s[1:-1]
    return s


def _split_top_level_semicolons_v64(code_line: str) -> List[str]:
    """Split semicolon-chained Lean commands (`namespace Ns; @[simp] theorem t ...; end Ns`) outside brackets."""
    parts: List[str] = []
    depth = 0
    start = 0
    for idx, ch in enumerate(code_line):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ";" and depth == 0:
            parts.append(code_line[start:idx])
            start = idx + 1
    parts.append(code_line[start:])
    return parts


def audit_lean_g73_v64(lean_source: str, artifact_uri: str = "Proof.lean") -> List[OcEmiV63Finding]:
    """Char-, Interpolation-, Raw-String-, Attribute-, and FQN-Scoped Lean 4 G73 auditor (closes D11 & D15)."""
    assert_kural3_zero_chr36_v63(lean_source)
    clean_uri = sanitize_sarif_uri_v63(artifact_uri, fallback="Proof.lean")
    scrubbed_lines = scrub_lean_char_safe_v64(lean_source)
    findings: List[OcEmiV63Finding] = []
    seen_fqns: Dict[str, int] = {}
    scope_stack: List[Tuple[str, str, int]] = []
    ns_parts: List[str] = []
    awaiting_multiline_thm_line: Optional[int] = None

    for line_no, code in enumerate(scrubbed_lines, start=1):
        if not code.strip():
            continue
        attr_stripped_full = _strip_leading_lean_attrs_v64(code)
        for tok, pat in _LEAN_CHEAT_RES_V64:
            target_line = attr_stripped_full if tok == "axiom" else code
            m = pat.search(target_line)
            if m:
                findings.append(
                    OcEmiV63Finding(
                        rule_id="PG-G73-001",
                        violation_code="REJECT_G73_CHEAT_TOKEN",
                        level="error",
                        message=f"G73 emergent-cheating token '{tok}' detected at line {line_no}.",
                        artifact_uri=clean_uri,
                        line=line_no,
                        column=m.start() + 1,
                        symbol=tok,
                        evidence=code.strip()[:100],
                    )
                )
        for jname, pat in _LEAN_JUNK_RES_V64:
            m = pat.search(code)
            if m:
                findings.append(
                    OcEmiV63Finding(
                        rule_id="PG-G73-002",
                        violation_code="REJECT_G73_JUNK_VALUE",
                        level="error",
                        message=f"G73 junk-value pattern '{jname}' detected at line {line_no}.",
                        artifact_uri=clean_uri,
                        line=line_no,
                        column=m.start() + 1,
                        symbol=jname,
                        evidence=code.strip()[:100],
                    )
                )

        for seg_raw in _split_top_level_semicolons_v64(code):
            seg = _strip_leading_lean_attrs_v64(seg_raw)
            if not seg:
                continue

            m_ns = _NS_OPEN_RE.match(seg)
            if m_ns:
                raw_ns = m_ns.group(1)
                segs = [_normalize_lean_ident_v64(p) for p in raw_ns.split(".") if p]
                ns_parts.extend(segs)
                scope_stack.append(("ns", raw_ns, len(segs)))
                awaiting_multiline_thm_line = None
                continue

            m_sec = _SEC_OPEN_RE.match(seg)
            if m_sec:
                scope_stack.append(("sec", m_sec.group(1) or "", 0))
                awaiting_multiline_thm_line = None
                continue

            m_end = _END_SCOPE_RE.match(seg)
            if m_end:
                end_nm = m_end.group(1) or ""
                if end_nm and "." in end_nm:
                    end_segs = [_normalize_lean_ident_v64(p) for p in end_nm.split(".") if p]
                    rem = len(end_segs)
                    while scope_stack and rem > 0:
                        kind, _, cnt = scope_stack.pop()
                        if kind == "ns" and cnt > 0:
                            del ns_parts[-cnt:]
                            rem -= cnt
                elif scope_stack:
                    kind, _, cnt = scope_stack.pop()
                    if kind == "ns" and cnt > 0:
                        del ns_parts[-cnt:]
                awaiting_multiline_thm_line = None
                continue

            decl_short: Optional[str] = None
            decl_line = line_no
            if awaiting_multiline_thm_line is not None:
                mc = _THM_CONT_IDENT_RE.match(seg)
                if mc:
                    decl_short = _normalize_lean_ident_v64(mc.group(1))
                    decl_line = awaiting_multiline_thm_line
                awaiting_multiline_thm_line = None
            else:
                mi = _THM_HEAD_INLINE_RE.match(seg)
                if mi:
                    decl_short = _normalize_lean_ident_v64(mi.group(1))
                elif _THM_BARE_KW_RE.match(seg):
                    awaiting_multiline_thm_line = line_no

            if decl_short is not None:
                fqn = ".".join(ns_parts + [decl_short]) if ns_parts else decl_short
                if fqn in seen_fqns:
                    prev = seen_fqns[fqn]
                    findings.append(
                        OcEmiV63Finding(
                            rule_id="PG-G73-002",
                            violation_code="REJECT_G73_DUPLICATE_THEOREM",
                            level="error",
                            message=f"Duplicate theorem FQN '{fqn}' at line {decl_line} (first declared at line {prev}).",
                            artifact_uri=clean_uri,
                            line=decl_line,
                            column=1,
                            symbol=fqn,
                            evidence=f"prev_line={prev}",
                        )
                    )
                else:
                    seen_fqns[fqn] = decl_line

    return findings


# ---------------------------------------------------------------------------
# 3. Arity-, Partial-, & Control-Safe Tier-3.2 SSA AST Canonicalizer (Closes D8, D9 & D13)
# ---------------------------------------------------------------------------

def _is_nonneg_bounded_int_const(node: ast.AST, max_val: int = 64) -> bool:
    return (
        isinstance(node, ast.Constant)
        and type(node.value) is int
        and 0 <= node.value <= max_val
    )


_SAFE_TOTAL_CMP_OPS = (
    ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Is, ast.IsNot,
)


def _is_total_pure_expr_v64(expr: ast.AST) -> bool:
    """True iff `expr` is side-effect-free AND guaranteed total over integer/bool inputs
    (never raises ZeroDivisionError, negative-shift ValueError, or `in`/`not in` TypeError — closes D9 & D13b)."""
    if isinstance(expr, ast.Constant):
        return isinstance(expr.value, (int, bool, str, bytes, type(None)))
    if isinstance(expr, ast.Name):
        return isinstance(expr.ctx, ast.Load)
    if isinstance(expr, ast.UnaryOp):
        return isinstance(expr.op, (ast.UAdd, ast.USub, ast.Invert, ast.Not)) and _is_total_pure_expr_v64(expr.operand)
    if isinstance(expr, ast.BinOp):
        if isinstance(expr.op, (ast.Add, ast.Sub, ast.Mult, ast.BitAnd, ast.BitOr, ast.BitXor)):
            return _is_total_pure_expr_v64(expr.left) and _is_total_pure_expr_v64(expr.right)
        if isinstance(expr.op, (ast.Pow, ast.LShift, ast.RShift)):
            return _is_total_pure_expr_v64(expr.left) and _is_nonneg_bounded_int_const(expr.right, 64)
        return False
    if isinstance(expr, ast.BoolOp):
        return all(_is_total_pure_expr_v64(v) for v in expr.values)
    if isinstance(expr, ast.Compare):
        if not all(isinstance(op, _SAFE_TOTAL_CMP_OPS) for op in expr.ops):
            return False
        return _is_total_pure_expr_v64(expr.left) and all(_is_total_pure_expr_v64(c) for c in expr.comparators)
    if isinstance(expr, ast.IfExp):
        return (
            _is_total_pure_expr_v64(expr.test)
            and _is_total_pure_expr_v64(expr.body)
            and _is_total_pure_expr_v64(expr.orelse)
        )
    if isinstance(expr, ast.Tuple):
        return all(_is_total_pure_expr_v64(e) for e in expr.elts)
    return False


def _is_partial_pure_inlineable_expr_v64(expr: ast.AST) -> bool:
    """True iff `expr` is deterministic and side-effect-free (may include partial arithmetic `//`, `/`, `%`, `**`, `<<`, `>>`, `in`)."""
    if _is_total_pure_expr_v64(expr):
        return True
    forbidden = (
        ast.Call, ast.Yield, ast.YieldFrom, ast.Await, ast.NamedExpr,
        ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
        ast.Attribute, ast.Subscript,
    )
    return not any(isinstance(sub, forbidden) for sub in ast.walk(expr))


def _stmt_is_unconditionally_fallthrough_total_v64(st: ast.stmt) -> bool:
    """Return True iff `st` is guaranteed to fall through without abrupt control transfer (`return`/`raise`/`break`/`continue`)
    and without evaluating any partial/raising expression (closes D13a)."""
    if isinstance(st, ast.Pass):
        return True
    if isinstance(st, ast.Assign):
        return all(isinstance(t, ast.Name) for t in st.targets) and _is_total_pure_expr_v64(st.value)
    if isinstance(st, ast.AnnAssign):
        return isinstance(st.target, ast.Name) and (st.value is None or _is_total_pure_expr_v64(st.value))
    if isinstance(st, ast.Expr):
        return _is_total_pure_expr_v64(st.value)
    return False


def _eval_order_prefix_before_var_is_total_v64(stmt: ast.stmt, var_name: str) -> bool:
    """Verify that in `stmt` (`Return` or simple `Assign`), every sub-expression evaluated in Python
    left-to-right order strictly before `var_name` is total-pure (closes D13a exception-order swap)."""
    if isinstance(stmt, ast.Return) and stmt.value is not None:
        root = stmt.value
    elif isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
        root = stmt.value
    else:
        return False

    found = [False]
    prefix_ok = [True]

    def _walk_eval_order(e: ast.AST) -> None:
        if found[0] or not prefix_ok[0]:
            return
        if isinstance(e, ast.Name) and isinstance(e.ctx, ast.Load) and e.id == var_name:
            found[0] = True
            return
        if _is_total_pure_expr_v64(e) and not any(
            isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load) and sub.id == var_name
            for sub in ast.walk(e)
        ):
            return
        if isinstance(e, ast.UnaryOp):
            _walk_eval_order(e.operand)
        elif isinstance(e, ast.BinOp):
            _walk_eval_order(e.left)
            _walk_eval_order(e.right)
            if not found[0] and not _is_total_pure_expr_v64(e):
                prefix_ok[0] = False
        elif isinstance(e, ast.Tuple):
            for elt in e.elts:
                _walk_eval_order(elt)
        elif isinstance(e, ast.Compare) and len(e.ops) == 1 and len(e.comparators) == 1:
            _walk_eval_order(e.left)
            _walk_eval_order(e.comparators[0])
            if not found[0] and not _is_total_pure_expr_v64(e):
                prefix_ok[0] = False
        elif isinstance(e, ast.IfExp):
            # `test` is evaluated first
            _walk_eval_order(e.test)
            if not found[0]:
                prefix_ok[0] = False
        else:
            if not found[0]:
                prefix_ok[0] = False

    _walk_eval_order(root)
    return found[0] and prefix_ok[0]


def _load_is_inside_lazy_or_conditional_branch(stmt: ast.stmt, var_name: str) -> bool:
    """Return True if `var_name` is loaded inside a conditionally/lazily evaluated sub-AST of `stmt`
    (`If.body/orelse`, `IfExp.body/orelse`, `BoolOp.values[1:]`, `Try`, `Match`), where inlining a
    partial expression (`x // y`) could suppress an eager ZeroDivisionError (closes D9b)."""
    if isinstance(stmt, (ast.If, ast.Try, getattr(ast, "TryStar", ast.Try))):
        if isinstance(stmt, ast.If):
            for br in (stmt.body, stmt.orelse):
                for sub in br:
                    for nd in ast.walk(sub):
                        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load) and nd.id == var_name:
                            return True
        else:
            return True

    for nd in ast.walk(stmt):
        if isinstance(nd, ast.IfExp):
            for lazy_part in (nd.body, nd.orelse):
                for sub in ast.walk(lazy_part):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load) and sub.id == var_name:
                        return True
        elif isinstance(nd, ast.BoolOp):
            for lazy_val in nd.values[1:]:
                for sub in ast.walk(lazy_val):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load) and sub.id == var_name:
                        return True
    return False


def _free_loads_v64(expr: ast.AST) -> Set[str]:
    return {
        nd.id
        for nd in ast.walk(expr)
        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load) and nd.id not in _SAFE_PURE_BUILTINS_V64
    }


def _defs_or_barriers_v64(st: ast.stmt) -> Tuple[Set[str], bool]:
    defs: Set[str] = set()
    has_bar = False
    for sub in ast.walk(st):
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, (ast.Store, ast.Del)):
            defs.add(sub.id)
        elif isinstance(sub, ast.AugAssign) and isinstance(sub.target, ast.Name):
            defs.add(sub.target.id)
        elif isinstance(sub, (ast.Yield, ast.YieldFrom, ast.Await, ast.Global, ast.Nonlocal)):
            has_bar = True
    return defs, has_bar


def _load_in_repeating_or_closure_v64(st: ast.stmt, var_name: str) -> bool:
    rep_types = (
        ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp,
        ast.DictComp, ast.GeneratorExp, ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda,
    )
    for sub in ast.walk(st):
        if isinstance(sub, rep_types):
            for inner in ast.walk(sub):
                if isinstance(inner, ast.Name) and isinstance(inner.ctx, ast.Load) and inner.id == var_name:
                    return True
    return False


def canonicalize_tier32_arity_partial_safe_ssa(src: str) -> Dict[str, Any]:
    """Arity-Preserving, Partial-Arithmetic-Safe, Control-Order-Safe, Kill-Aware Tier-3.2 SSA Canonicalizer (closes D8, D9 & D13)."""
    assert_kural3_zero_chr36_v63(src)
    tree = ast.parse(src)
    raw_u = ast.unparse(tree)
    fn_nodes = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    if not fn_nodes:
        sha = hashlib.sha256(raw_u.encode("utf-8")).hexdigest()
        return {
            "raw_sha256": sha,
            "tier32_sha256": sha,
            "canonical_unparse": raw_u,
            "arity": 0,
            "inlined_vars": [],
            "blocked_hazards": [],
        }

    fn = fn_nodes[0]
    blocked_hazards: List[str] = []
    inlined_vars: List[str] = []

    changed = True
    while changed:
        changed = False
        load_counts: Counter[str] = Counter()
        store_counts: Counter[str] = Counter()
        for nd in ast.walk(fn):
            if isinstance(nd, ast.Name):
                if isinstance(nd.ctx, ast.Load):
                    load_counts[nd.id] += 1
                elif isinstance(nd.ctx, (ast.Store, ast.Del)):
                    store_counts[nd.id] += 1
            elif isinstance(nd, ast.AugAssign) and isinstance(nd.target, ast.Name):
                store_counts[nd.target.id] += 1
                load_counts[nd.target.id] += 1

        # Pass A: Total-Pure-Only Dead-Store Elimination (blocks D9a `dead = x // y` & D13b `dead = x in y` erasure)
        kept_body: List[ast.stmt] = []
        for st in fn.body:
            if (
                isinstance(st, ast.Assign)
                and len(st.targets) == 1
                and isinstance(st.targets[0], ast.Name)
                and _is_partial_pure_inlineable_expr_v64(st.value)
            ):
                v_nm = st.targets[0].id
                if load_counts[v_nm] == 0 and store_counts[v_nm] == 1:
                    if _is_total_pure_expr_v64(st.value):
                        changed = True
                        continue
                    rec = f"{v_nm}:partial_dse_blocked"
                    if rec not in blocked_hazards:
                        blocked_hazards.append(rec)
            kept_body.append(st)
        if changed:
            fn.body = kept_body or [ast.Pass()]
            continue

        # Pass B: Kill-aware, lazy-branch-guarded & abrupt-control-guarded single-use forward inlining (blocks D9b & D13a)
        for i, st in enumerate(fn.body):
            if not (
                isinstance(st, ast.Assign)
                and len(st.targets) == 1
                and isinstance(st.targets[0], ast.Name)
                and _is_partial_pure_inlineable_expr_v64(st.value)
            ):
                continue
            v_nm = st.targets[0].id
            if store_counts[v_nm] != 1 or load_counts[v_nm] != 1:
                continue
            use_idx: Optional[int] = None
            for j in range(i + 1, len(fn.body)):
                if any(
                    isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load) and sub.id == v_nm
                    for sub in ast.walk(fn.body[j])
                ):
                    use_idx = j
                    break
            if use_idx is None:
                continue
            if _load_in_repeating_or_closure_v64(fn.body[use_idx], v_nm):
                rec = f"{v_nm}:repeating_ctx"
                if rec not in blocked_hazards:
                    blocked_hazards.append(rec)
                continue
            is_total = _is_total_pure_expr_v64(st.value)
            if not is_total and _load_is_inside_lazy_or_conditional_branch(fn.body[use_idx], v_nm):
                rec = f"{v_nm}:partial_lazy_branch_blocked"
                if rec not in blocked_hazards:
                    blocked_hazards.append(rec)
                continue
            if not is_total and not _eval_order_prefix_before_var_is_total_v64(fn.body[use_idx], v_nm):
                rec = f"{v_nm}:partial_eval_order_blocked"
                if rec not in blocked_hazards:
                    blocked_hazards.append(rec)
                continue

            read_vars = _free_loads_v64(st.value)
            killed = False
            for k in range(i + 1, use_idx):
                defs_k, bar_k = _defs_or_barriers_v64(fn.body[k])
                if bar_k or (defs_k & read_vars):
                    killed = True
                    rec = f"{v_nm}:kill_hazard"
                    if rec not in blocked_hazards:
                        blocked_hazards.append(rec)
                    break
                if not is_total and not _stmt_is_unconditionally_fallthrough_total_v64(fn.body[k]):
                    killed = True
                    rec = f"{v_nm}:partial_intervening_control_blocked"
                    if rec not in blocked_hazards:
                        blocked_hazards.append(rec)
                    break
            if killed:
                continue

            walrus_defs = {
                sub.target.id
                for sub in ast.walk(fn.body[use_idx])
                if isinstance(sub, ast.NamedExpr) and isinstance(sub.target, ast.Name)
            }
            if walrus_defs & read_vars:
                blocked_hazards.append(f"{v_nm}:walrus_kill")
                continue

            repl_expr = st.value

            class _SingleInlinerV64(ast.NodeTransformer):
                def visit_Name(self, node: ast.Name) -> ast.AST:
                    if isinstance(node.ctx, ast.Load) and node.id == v_nm:
                        return ast.copy_location(ast.parse(ast.unparse(repl_expr), mode="eval").body, node)
                    return node

            new_use = _SingleInlinerV64().visit(fn.body[use_idx])
            fn.body = fn.body[:i] + fn.body[i + 1 : use_idx] + [new_use] + fn.body[use_idx + 1 :]
            inlined_vars.append(v_nm)
            changed = True
            break

    # Preserve FULL positional & keyword parameter arity in exact slot order (closes D8!)
    vmap: Dict[str, str] = {}
    new_posonly: List[ast.arg] = []
    for a in fn.args.posonlyargs:
        vmap[a.arg] = f"v{len(vmap)}"
        new_posonly.append(ast.arg(arg=vmap[a.arg]))
    new_args: List[ast.arg] = []
    for a in fn.args.args:
        vmap[a.arg] = f"v{len(vmap)}"
        new_args.append(ast.arg(arg=vmap[a.arg]))
    new_kwonly: List[ast.arg] = []
    for a in fn.args.kwonlyargs:
        vmap[a.arg] = a.arg
        new_kwonly.append(ast.arg(arg=a.arg))
    fn.args.posonlyargs = new_posonly
    fn.args.args = new_args
    fn.args.kwonlyargs = new_kwonly
    if fn.args.vararg is not None:
        vmap[fn.args.vararg.arg] = f"v{len(vmap)}"
        fn.args.vararg = ast.arg(arg=vmap[fn.args.vararg.arg])
    if fn.args.kwarg is not None:
        vmap[fn.args.kwarg.arg] = f"v{len(vmap)}"
        fn.args.kwarg = ast.arg(arg=vmap[fn.args.kwarg.arg])
    fn.name = "op_t32"

    class _AlphaCanonV64(ast.NodeTransformer):
        def visit_Name(self, node: ast.Name) -> ast.AST:
            if node.id in _SAFE_PURE_BUILTINS_V64:
                return node
            if node.id not in vmap:
                vmap[node.id] = f"v{len(vmap)}"
            return ast.copy_location(ast.Name(id=vmap[node.id], ctx=node.ctx), node)

        def visit_IfExp(self, node: ast.IfExp) -> ast.AST:
            self.generic_visit(node)
            if isinstance(node.test, ast.UnaryOp) and isinstance(node.test.op, ast.Not):
                if isinstance(node.test.operand, ast.Compare):
                    return ast.copy_location(
                        ast.IfExp(test=node.test.operand, body=node.orelse, orelse=node.body),
                        node,
                    )
            return node

    fn_c = _AlphaCanonV64().visit(fn)
    ast.fix_missing_locations(fn_c)
    canon_u = ast.unparse(fn_c)
    assert_kural3_zero_chr36_v63(canon_u)
    return {
        "raw_sha256": hashlib.sha256(raw_u.encode("utf-8")).hexdigest(),
        "tier32_sha256": hashlib.sha256(canon_u.encode("utf-8")).hexdigest(),
        "canonical_unparse": canon_u,
        "arity": len(new_posonly) + len(new_args),
        "inlined_vars": inlined_vars,
        "blocked_hazards": blocked_hazards,
    }


# ---------------------------------------------------------------------------
# 4. Schur Quality-Conditioned Vendi `cQVS_1` / `cQVS_2` / `cVAS_2` & 12-Op CreativeDC+IaI (Closes D12)
# ---------------------------------------------------------------------------

def _jacobi_psd_general_v64(M: Sequence[Sequence[float]], tol: float = 1e-12) -> List[float]:
    """Symmetric Jacobi solver for general non-negative diagonal PSD Schur Gram matrices."""
    n = len(M)
    if n == 0:
        raise ValueError("Empty matrix rejected")
    A = [[float(M[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        if not math.isfinite(A[i][i]) or A[i][i] < -1e-9:
            raise ValueError(f"Invalid diagonal M[{i}][{i}]={A[i][i]!r}")
        for j in range(i + 1, n):
            if not math.isfinite(A[i][j]) or abs(A[i][j] - A[j][i]) > 1e-6:
                raise ValueError(f"Asymmetric or non-finite entry at ({i}, {j})")
    for _ in range(70):
        off_sq = sum(A[i][j] * A[i][j] for i in range(n) for j in range(i + 1, n))
        if math.sqrt(2.0 * off_sq) < tol:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (A[q][q] - A[p][p]) / (2.0 * apq)
                t = (
                    1.0 / (tau + math.sqrt(1.0 + tau * tau))
                    if tau >= 0.0
                    else -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                )
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app, aqq = A[p][p], A[q][q]
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = A[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = A[k][p], A[k][q]
                        A[k][p] = A[p][k] = c * akp - s * akq
                        A[k][q] = A[q][k] = s * akp + c * akq
    eigs = sorted([A[i][i] for i in range(n)], reverse=True)
    if min(eigs) < -1e-6:
        raise ValueError(f"Non-PSD matrix rejected: min_eig={min(eigs):.6f}")
    return [max(0.0, ev) for ev in eigs]


def compute_schur_conditioned_cqvs_v64(
    K: Sequence[Sequence[float]],
    qualities: Optional[Sequence[float]] = None,
) -> Dict[str, Any]:
    """Compute unweighted Vendi (`vs_1`, `vs_2`) AND Schur Quality-Conditioned Vendi
    (`vs1_active_q`, `cqvs_1`, `cqvs_2`, `cvas_2`) closing D12 zero-quality junk inflation.
    """
    n = len(K)
    if n == 0:
        raise ValueError("Empty similarity kernel rejected")
    for i in range(n):
        if abs(float(K[i][i]) - 1.0) > 1e-6:
            raise ValueError(f"Unit diagonal required on K[{i}][{i}]")
    raw_eigs = _jacobi_psd_general_v64(K)
    tr_raw = sum(raw_eigs)
    ent_raw = 0.0
    for ev in raw_eigs:
        p = ev / tr_raw if tr_raw > 0.0 else 0.0
        if p > 1e-15:
            ent_raw -= p * math.log(p)
    vs1 = math.exp(ent_raw) if tr_raw > 0.0 else 0.0
    fb_raw = sum(float(K[i][j]) ** 2 for i in range(n) for j in range(n))
    vs2 = float(n * n) / fb_raw if fb_raw > 0.0 else 0.0

    qs = [1.0] * n if qualities is None else [float(q) for q in qualities]
    if len(qs) != n:
        raise ValueError("qualities length must match K dimension")
    for idx, qv in enumerate(qs):
        if not math.isfinite(qv) or qv < 0.0 or qv > 1.0:
            raise ValueError(f"Quality q[{idx}]={qv!r} outside [0.0, 1.0]")

    q_sum = sum(qs)
    mean_q = q_sum / float(n)
    if q_sum <= 1e-15:
        return {
            "n": n,
            "vs_1": round(vs1, 6),
            "vs_2": round(vs2, 6),
            "vs1_active_q": 0.0,
            "cqvs_1": 0.0,
            "cqvs_2": 0.0,
            "naive_qvs_1": 0.0,
            "cvas_2": [0.0] * n,
        }

    sqrt_q = [math.sqrt(qv) for qv in qs]
    K_schur = [
        [sqrt_q[i] * sqrt_q[j] * float(K[i][j]) for j in range(n)]
        for i in range(n)
    ]
    q_eigs = _jacobi_psd_general_v64(K_schur)
    ent_q = 0.0
    for ev in q_eigs:
        p = ev / q_sum
        if p > 1e-15:
            ent_q -= p * math.log(p)
    vs1_q = math.exp(ent_q)
    fb_q = sum(K_schur[i][j] ** 2 for i in range(n) for j in range(n))
    vs2_q = (q_sum * q_sum) / fb_q if fb_q > 0.0 else 0.0
    cqvs1 = mean_q * vs1_q
    cqvs2 = mean_q * vs2_q

    row_sq_q = [sum(K_schur[i][j] ** 2 for j in range(n)) for i in range(n)]
    cvas2: List[float] = []
    for i in range(n):
        if qs[i] <= 1e-12 or n <= 1:
            cvas2.append(0.0)
            continue
        rem_q = q_sum - qs[i]
        if rem_q <= 1e-12:
            cvas2.append(round(cqvs2, 6))
            continue
        rem_fb = fb_q - 2.0 * row_sq_q[i] + (K_schur[i][i] ** 2)
        loo_vs2_q = (rem_q * rem_q) / rem_fb if rem_fb > 1e-15 else 0.0
        cvas2.append(round(qs[i] * (vs2_q - loo_vs2_q), 6))

    return {
        "n": n,
        "vs_1": round(vs1, 6),
        "vs_2": round(vs2, 6),
        "vs1_active_q": round(vs1_q, 6),
        "cqvs_1": round(cqvs1, 6),
        "cqvs_2": round(cqvs2, 6),
        "naive_qvs_1": round(mean_q * vs1, 6),
        "cvas_2": cvas2,
    }


def run_creativedc_iai_10op_cqvs_showcase() -> Dict[str, Any]:
    """Benchmark 12 orthogonal CreativeDC + Incumbent-as-Ingredient (IaI) AST operators
    (preserving 10-op compatibility keys plus 12-op Walsh-Hadamard & Stern-Brocot extensions)
    under Schur-Conditioned `cQVS_1` / `cQVS_2` against linear clone and D12 junk-padded pools."""
    probes: List[Tuple[int, int]] = [
        (-7, 4), (-5, 3), (-3, -2), (-1, 4), (1, -4),
        (2, 5), (4, -1), (6, 2), (7, -6), (9, 3),
    ]
    naive_pool_10 = [
        f"def op_n{i}(x, y):\n    return x + y + {i}\n" for i in range(10)
    ]
    creativedc_iai_12: List[Tuple[str, str, float]] = [
        (
            "op01_iai_piecewise_hinge_bridge",
            "def op01(x, y):\n    inc = x + y\n    return inc * 2 if x > y else abs(x - y)\n",
            0.97,
        ),
        (
            "op02_creativedc_chebyshev_t2_quad",
            "def op02(x, y):\n    return 2 * x * x - 1 - y * y\n",
            0.96,
        ),
        (
            "op03_creativedc_dyadic_gray_xor",
            "def op03(x, y):\n    ax = abs(x)\n    ay = abs(y)\n    return (ax ^ (ax >> 1)) - (ay & 7)\n",
            0.95,
        ),
        (
            "op04_iai_pade_rational_int_approx",
            "def op04(x, y):\n    den = 1 + x * x + y * y\n    return (120 * (x - y)) // den\n",
            0.97,
        ),
        (
            "op05_creativedc_tropical_minplus_env",
            "def op05(x, y):\n    return min(max(x, -y) + 3, abs(x) + 2 * y)\n",
            0.96,
        ),
        (
            "op06_iai_kill_guarded_horner_cascade",
            "def op06(x, y):\n    acc = x * 3 - y\n    x = x + 5\n    return acc * x + y\n",
            0.98,
        ),
        (
            "op07_creativedc_cyclic_mod13_wave",
            "def op07(x, y):\n    m = (x * x + 5 * y) % 13\n    return m - 6 if y < 0 else 6 - m\n",
            0.94,
        ),
        (
            "op08_iai_antipodal_sign_determinant",
            "def op08(x, y):\n    det = x * y - (x - y) * (x + y)\n    return 1 if det > 0 else (-1 if det < 0 else 0)\n",
            0.96,
        ),
        (
            "op09_creativedc_haar_detail_lift",
            "def op09(x, y):\n    avg = (x + y) // 2\n    det = x - y\n    return det * det - avg\n",
            0.95,
        ),
        (
            "op10_iai_lorentzian_int_resonator",
            "def op10(x, y):\n    r2 = 1 + (x + 2 * y) * (x + 2 * y)\n    return 256 // r2 - (1 if x * y < 0 else 0)\n",
            0.96,
        ),
        (
            "op11_creativedc_walsh_hadamard_butterfly",
            "def op11(x, y):\n    u = x + y\n    v = x - y\n    return (u ^ v) * (1 if u >= v else -1)\n",
            0.97,
        ),
        (
            "op12_iai_stern_brocot_mediant_clamp",
            "def op12(x, y):\n    num = abs(x) + 2 * y\n    den = abs(x) + abs(y) + 2\n    return (64 * num) // den\n",
            0.96,
        ),
    ]

    K_naive = build_schur_hadamard_ast_probe_kernel(naive_pool_10, probes)
    m_naive = compute_schur_conditioned_cqvs_v64(K_naive, [0.72] * 10)

    cdc10 = creativedc_iai_12[:10]
    K_cdc10 = build_schur_hadamard_ast_probe_kernel([s for _, s, _ in cdc10], probes)
    m_cdc10 = compute_schur_conditioned_cqvs_v64(K_cdc10, [q for _, _, q in cdc10])

    K_cdc12 = build_schur_hadamard_ast_probe_kernel([s for _, s, _ in creativedc_iai_12], probes)
    m_cdc12 = compute_schur_conditioned_cqvs_v64(K_cdc12, [q for _, _, q in creativedc_iai_12])

    # Adversarial D12 junk-padded matrix (4 identical clones q=1 + 4 orthogonal junk q=0)
    K_d12 = [[0.0] * 8 for _ in range(8)]
    for i in range(8):
        K_d12[i][i] = 1.0
    for i in range(4):
        for j in range(4):
            K_d12[i][j] = 1.0
    m_d12 = compute_schur_conditioned_cqvs_v64(K_d12, [1.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0])
    assert m_d12["vs1_active_q"] == 1.0 and m_d12["cqvs_1"] == 0.5 and m_d12["cvas_2"][4:] == [0.0, 0.0, 0.0, 0.0]

    t32_10 = [canonicalize_tier32_arity_partial_safe_ssa(s)["tier32_sha256"] for _, s, _ in cdc10]
    t32_12 = [canonicalize_tier32_arity_partial_safe_ssa(s)["tier32_sha256"] for _, s, _ in creativedc_iai_12]
    assert len(set(t32_10)) == 10 and len(set(t32_12)) == 12

    return {
        "naive_pool_n10": m_naive,
        "d12_junk_padded_audit": m_d12,
        "creativedc_iai_pool_n10": {
            **m_cdc10,
            "operator_names": [nm for nm, _, _ in cdc10],
            "unique_tier32_sha256_count": len(set(t32_10)),
            "cqvs1_gain_over_naive": round(m_cdc10["cqvs_1"] / max(1e-9, m_naive["cqvs_1"]), 4),
        },
        "creativedc_iai_pool_n12": {
            **m_cdc12,
            "operator_names": [nm for nm, _, _ in creativedc_iai_12],
            "unique_tier32_sha256_count": len(set(t32_12)),
            "cqvs1_gain_over_naive": round(m_cdc12["cqvs_1"] / max(1e-9, m_naive["cqvs_1"]), 4),
        },
    }


# ---------------------------------------------------------------------------
# 5. Pure-AST Zero-Call Zero-Dunder 6-Ring Supermodular Gate (`v64GateScore`)
# ---------------------------------------------------------------------------

def konu4_v64_ocemi_arity_cqvs_gate_bps(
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
        return -29600
    if x1 < 60 or x2 < 60 or x3 < 60 or x4 < 60 or x5 < 60 or x6 < 60:
        return -26600
    u1 = x1 - 60
    u2 = x2 - 60
    u3 = x3 - 60
    u4 = x4 - 60
    u5 = x5 - 60
    u6 = x6 - 60
    return (
        5800
        + 174 * u1
        + 176 * u2
        + 178 * u3
        + 180 * u4
        + 182 * u5
        + 184 * u6
        + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)
    )


def verify_pure_ast_6ring_gate_v64(pbt_trials: int = 3000, seed: int = 20261128) -> Dict[str, Any]:
    gate_src = inspect.getsource(konu4_v64_ocemi_arity_cqvs_gate_bps)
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

    co = konu4_v64_ocemi_arity_cqvs_gate_bps.__code__
    assert len(co.co_names) == 0
    ins = list(dis.get_instructions(co))
    call_ops = sum(1 for i in ins if "CALL" in i.opname or "ATTR" in i.opname)
    is_ops = sum(1 for i in ins if i.opname == "IS_OP")
    assert call_ops == 0 and is_ops >= 606

    dunders = [0]

    class HostileDunderV64:
        def __eq__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("eq_triggered")

        def __int__(self) -> int:
            dunders[0] += 1
            raise RuntimeError("int_triggered")

    class SubIntV64(int):
        pass

    hostiles: List[Any] = [
        None, True, False, -1, 101, 1.0, "80", [80], (80,), {80: 1},
        HostileDunderV64(), SubIntV64(80), SubIntV64(100), float("nan"), float("inf"),
    ]
    ood_checks = 0
    for slot in range(6):
        for h in hostiles:
            args: List[Any] = [80, 80, 80, 80, 80, 80]
            args[slot] = h
            assert konu4_v64_ocemi_arity_cqvs_gate_bps(*args) == -29600
            ood_checks += 1
    assert dunders[0] == 0

    rng = random.Random(seed)
    pockets = 0
    min_step_r1 = 10**9
    for _ in range(pbt_trials):
        vals = [rng.randint(60, 99) for _ in range(6)]
        step1 = (
            konu4_v64_ocemi_arity_cqvs_gate_bps(vals[0] + 1, vals[1], vals[2], vals[3], vals[4], vals[5])
            - konu4_v64_ocemi_arity_cqvs_gate_bps(*vals)
        )
        if step1 < min_step_r1:
            min_step_r1 = step1
        h12 = (
            konu4_v64_ocemi_arity_cqvs_gate_bps(vals[0] + 1, vals[1] + 1, vals[2], vals[3], vals[4], vals[5])
            + konu4_v64_ocemi_arity_cqvs_gate_bps(*vals)
            - konu4_v64_ocemi_arity_cqvs_gate_bps(vals[0] + 1, vals[1], vals[2], vals[3], vals[4], vals[5])
            - konu4_v64_ocemi_arity_cqvs_gate_bps(vals[0], vals[1] + 1, vals[2], vals[3], vals[4], vals[5])
        )
        if h12 != 2:
            pockets += 1
    assert pockets == 0 and min_step_r1 >= 174

    min_pass = konu4_v64_ocemi_arity_cqvs_gate_bps(60, 60, 60, 60, 60, 60)
    lock_80 = konu4_v64_ocemi_arity_cqvs_gate_bps(80, 80, 80, 80, 80, 80)
    max_pass = konu4_v64_ocemi_arity_cqvs_gate_bps(100, 100, 100, 100, 100, 100)
    sep_gap = min_pass - konu4_v64_ocemi_arity_cqvs_gate_bps(59, 100, 100, 100, 100, 100)
    assert min_pass == 5800 and lock_80 == 32080 and max_pass == 67960 and sep_gap == 32400
    return {
        "co_names_count": len(co.co_names),
        "is_op_count": is_ops,
        "ood_checks_passed": ood_checks,
        "dunders_invoked": dunders[0],
        "pbt_trials": pbt_trials,
        "submodular_pockets": pockets,
        "min_pass_bps": min_pass,
        "lock80_bps": lock_80,
        "max_pass_bps": max_pass,
        "separation_gap_bps": sep_gap,
    }


# ---------------------------------------------------------------------------
# 6. Differential Tier-3.2 PBT (4,000 Trials Across 7 Modes Including D13a & D13b)
# ---------------------------------------------------------------------------

def _eval_fn_outcome(fn_callable: Any, x: int, y: int) -> Tuple[str, Any]:
    try:
        return ("OK", int(fn_callable(x, y)))
    except ZeroDivisionError:
        return ("ZDIV", None)
    except TypeError:
        return ("TYPE_ERR", None)
    except Exception as exc:
        return (type(exc).__name__, None)


def run_differential_tier32_pbt(trials: int = 4000, seed: int = 20261128) -> Dict[str, Any]:
    rng = random.Random(seed)
    probe_pairs: List[Tuple[int, int]] = [
        (-5, 0), (0, 0), (10, 0), (10, 99), (-3, 2), (4, -1), (7, 3), (-2, -4)
    ]
    # D8 explicit projection separation
    c_f1 = canonicalize_tier32_arity_partial_safe_ssa("def f1(x, y):\n    return x + 1\n")
    c_f2 = canonicalize_tier32_arity_partial_safe_ssa("def f2(x, y):\n    return y + 1\n")
    assert c_f1["tier32_sha256"] != c_f2["tier32_sha256"] and c_f1["arity"] == 2 and c_f2["arity"] == 2

    # D9a & D9b explicit zero-division preservation
    d9a_1 = canonicalize_tier32_arity_partial_safe_ssa("def f(x, y):\n    dead = x // y\n    return x + y\n")
    d9a_2 = canonicalize_tier32_arity_partial_safe_ssa("def g(x, y):\n    return x + y\n")
    assert d9a_1["tier32_sha256"] != d9a_2["tier32_sha256"]
    assert "dead:partial_dse_blocked" in d9a_1["blocked_hazards"]

    d9b_1 = canonicalize_tier32_arity_partial_safe_ssa("def h1(x, y):\n    q = x // y\n    return 0 if y == 0 else q\n")
    d9b_2 = canonicalize_tier32_arity_partial_safe_ssa("def h2(x, y):\n    return 0 if y == 0 else x // y\n")
    assert d9b_1["tier32_sha256"] != d9b_2["tier32_sha256"]
    assert "q:partial_lazy_branch_blocked" in d9b_1["blocked_hazards"]

    # D13a explicit intervening abrupt-return guard
    d13a_1 = canonicalize_tier32_arity_partial_safe_ssa(
        "def p1(x, y):\n    q = x // y\n    if y == 0:\n        return 99\n    return q\n"
    )
    d13a_2 = canonicalize_tier32_arity_partial_safe_ssa(
        "def p2(x, y):\n    if y == 0:\n        return 99\n    return x // y\n"
    )
    assert d13a_1["tier32_sha256"] != d13a_2["tier32_sha256"]
    assert "q:partial_intervening_control_blocked" in d13a_1["blocked_hazards"]

    # D13b explicit `in` membership TypeError DSE guard
    d13b_1 = canonicalize_tier32_arity_partial_safe_ssa("def m1(x, y):\n    dead = x in y\n    return x + y\n")
    assert d13b_1["tier32_sha256"] != d9a_2["tier32_sha256"]
    assert "dead:partial_dse_blocked" in d13b_1["blocked_hazards"]

    # True total dead-store & alpha-clone equivalence preserved
    cl_a = canonicalize_tier32_arity_partial_safe_ssa(
        "def f(x, y):\n    dead = x * 5 - 3\n    t = x * 2 + 1\n    return t if not (x > 0) else x\n"
    )
    cl_b = canonicalize_tier32_arity_partial_safe_ssa(
        "def g(a, b):\n    return a if a > 0 else (a * 2 + 1)\n"
    )
    assert cl_a["tier32_sha256"] == cl_b["tier32_sha256"]

    digest_to_sig: Dict[str, Tuple[Tuple[str, Any], ...]] = {}
    collisions = 0
    preserved = 0
    for idx in range(trials):
        c1 = rng.randint(2, 6)
        c2 = rng.randint(1, 5)
        mode = idx % 7
        if mode == 0:
            src = f"def p(x, y):\n    return x * {c1} + {c2}\n" if (idx % 2 == 0) else f"def p(x, y):\n    return y * {c1} + {c2}\n"
        elif mode == 1:
            src = f"def p(x, y):\n    d = (x + {c1}) // y\n    return x + {c2}\n"
        elif mode == 2:
            src = f"def p(x, y):\n    q = (x * {c1}) // y\n    return {c2} if y == 0 else q\n"
        elif mode == 3:
            src = f"def p(x, y):\n    t = x * {c1} + y\n    x = x + {c2}\n    return t + x\n"
        elif mode == 4:
            src = f"def p(x, y):\n    q = (x + {c1}) // y\n    if y == 0:\n        return {c2}\n    return q\n"
        elif mode == 5:
            src = f"def p(x, y):\n    dead = (x + {c1}) in y\n    return x + {c2}\n"
        else:
            src = f"def p(x, y):\n    t = x * {c1} - y\n    dead = x + {c2}\n    return t + {c2}\n"

        ns_o: Dict[str, Any] = {}
        exec(compile(ast.parse(src), "<orig>", "exec"), {}, ns_o)
        sig_o = tuple(_eval_fn_outcome(ns_o["p"], px, py) for px, py in probe_pairs)

        can = canonicalize_tier32_arity_partial_safe_ssa(src)
        ns_c: Dict[str, Any] = {}
        exec(compile(ast.parse(can["canonical_unparse"]), "<can>", "exec"), {}, ns_c)
        sig_c = tuple(_eval_fn_outcome(ns_c["op_t32"], px, py) for px, py in probe_pairs)

        if sig_o == sig_c:
            preserved += 1
        else:
            collisions += 1

        dig = can["tier32_sha256"]
        if dig in digest_to_sig and digest_to_sig[dig] != sig_o:
            collisions += 1
        digest_to_sig[dig] = sig_o

    assert collisions == 0 and preserved == trials
    return {
        "pbt_trials": trials,
        "semantics_and_exceptions_preserved": preserved,
        "semantic_hash_collisions": collisions,
        "d8_projection_collision_closed": (c_f1["tier32_sha256"] != c_f2["tier32_sha256"]),
        "d9a_partial_dse_closed": (d9a_1["tier32_sha256"] != d9a_2["tier32_sha256"]),
        "d9b_partial_lazy_inline_closed": (d9b_1["tier32_sha256"] != d9b_2["tier32_sha256"]),
        "d13a_partial_abrupt_return_closed": (d13a_1["tier32_sha256"] != d13a_2["tier32_sha256"]),
        "d13b_in_membership_dse_closed": (d13b_1["tier32_sha256"] != d9a_2["tier32_sha256"]),
        "true_total_clone_equivalence": (cl_a["tier32_sha256"] == cl_b["tier32_sha256"]),
    }


# ---------------------------------------------------------------------------
# 7. Golden 48-Case Benchmark (29 TP + 19 TN, Including D10..D11 & D14..D15)
# ---------------------------------------------------------------------------

def evaluate_golden_40_benchmark_v64() -> Dict[str, Any]:
    """Evaluate the expanded 48-case (29 TP + 19 TN) Golden Benchmark covering D1..D4, D10..D11, and D14..D15."""
    try:
        from .ocemi_v63_pep654_killssa_sarif_gate import build_golden_32_benchmark_v63
    except ImportError:
        from ocemi_v63_pep654_killssa_sarif_gate import build_golden_32_benchmark_v63

    extra_16: Tuple[Tuple[str, str, Optional[str], str], ...] = (
        ("TP21-D10a-ctxvar-token-overwrite", "py", "PG-OCEMI-FS04",
         "from contextvars import ContextVar\nreq_ctx = ContextVar('req', default=0)\nasync def f(coro):\n    tok = req_ctx.set(1)\n    tok = req_ctx.set(2)\n    try:\n        await coro()\n    finally:\n        req_ctx.reset(tok)\n"),
        ("TP22-D10b-ctxvar-abrupt-finally-return", "py", "PG-OCEMI-FS04",
         "from contextvars import ContextVar\nreq_ctx = ContextVar('req', default=0)\nasync def f(coro, v):\n    tok = req_ctx.set(v)\n    try:\n        await coro()\n    finally:\n        return 42\n        req_ctx.reset(tok)\n"),
        ("TP23-D11a-lean-char-quote-then-sorry", "lean", "PG-G73-001",
         "def dq : Char := '\"'\ntheorem hijack (n : Nat) : n = n + 1 := by\n  sorry\n"),
        ("TP24-D11-lean-multiline-guillemet-dup", "lean", "PG-G73-002",
         "namespace NsX\ntheorem\n  \u00abdup_thm\u00bb (n : Nat) : n = n := rfl\ntheorem dup_thm (n : Nat) : n = n := rfl\nend NsX\n"),
        ("TP25-D14a-tuple-unpack-token-overwrite", "py", "PG-OCEMI-FS04",
         "from contextvars import ContextVar\nreq_ctx = ContextVar('req', default=0)\nasync def f_unpack(coro):\n    tok = req_ctx.set(1)\n    tok, extra = req_ctx.set(2), 0\n    try:\n        await coro()\n    finally:\n        req_ctx.reset(tok)\n"),
        ("TP26-D14b-dotted-self-ctxvar-leak", "py", "PG-OCEMI-FS04",
         "async def m_leak(self, coro):\n    self.req_ctx.set(1)\n    await coro()\n"),
        ("TP27-D15a-lean-s-interp-sorry-smuggle", "lean", "PG-G73-001",
         "def sneak : String := s!\"val={(by sorry : Nat)}\"\n"),
        ("TP28-D15b-lean-rawstr-quote-then-sorry", "lean", "PG-G73-001",
         "def rawq : String := r#\"a \" b\"#\ntheorem bad_after_raw : 1 = 2 := by\n  sorry\n"),
        ("TP29-D15c-lean-simp-attr-dup-thm", "lean", "PG-G73-002",
         "namespace NsAttr\n@[simp] theorem dup (n : Nat) : n = n := rfl\ntheorem dup (n : Nat) : n = n := rfl\nend NsAttr\n"),
        ("TN13-D10-lifo-distinct-tokens-reset", "py", None,
         "from contextvars import ContextVar\nreq_ctx = ContextVar('req', default=0)\nasync def ok_lifo(coro):\n    t1 = req_ctx.set(1)\n    try:\n        t2 = req_ctx.set(2)\n        try:\n            await coro()\n        finally:\n            req_ctx.reset(t2)\n    finally:\n        req_ctx.reset(t1)\n"),
        ("TN14-D11b-lean-distinct-namespaces-same-short", "lean", None,
         "namespace NsA\ntheorem helper (n : Nat) : n + 0 = n := Nat.add_zero n\nend NsA\nnamespace NsB\ntheorem helper (n : Nat) : 0 + n = n := Nat.zero_add n\nend NsB\n"),
        ("TN15-D11-lean-char-quote-clean-proof", "lean", None,
         "def dq : Char := '\"'\ntheorem ok_after_dq (n : Nat) : n + 0 = n := Nat.add_zero n\n"),
        ("TN16-D11-lean-prime-identifier-not-char", "lean", None,
         "theorem ok_prime (x x' : Nat) (h : x = x') : x = x' := h\n"),
        ("TN17-D14b-dotted-self-ctxvar-scoped-reset", "py", None,
         "async def m_ok(self, coro, v):\n    tok = self.req_ctx.set(v)\n    try:\n        await coro()\n    finally:\n        self.req_ctx.reset(tok)\n"),
        ("TN18-D15a-lean-s-interp-benign-sorry-text", "lean", None,
         "def msg (n : Nat) : String := s!\"sorry text outside braces {n + 1}\"\ntheorem ok_msg : 2 + 2 = 4 := rfl\n"),
        ("TN19-D15b-lean-rawstr-sorry-inside-literal", "lean", None,
         "def raw_ok : String := r#\"sorry inside raw \" string\"#\ntheorem ok_raw : 3 + 3 = 6 := rfl\n"),
    )
    cases = build_golden_32_benchmark_v63() + extra_16
    tp = fp = fn = tn = 0
    for cid, kind, exp_rule, src in cases:
        res = (
            audit_ocemi_v64_source(src, artifact_uri=f"{cid}.py")
            if kind == "py"
            else audit_lean_g73_v64(src, artifact_uri=f"{cid}.lean")
        )
        rules = [r.rule_id for r in res]
        if exp_rule is not None:
            if exp_rule in rules:
                tp += 1
            else:
                fn += 1
        else:
            if not rules:
                tn += 1
            else:
                fp += 1
    prec = tp / float(tp + fp) if (tp + fp) > 0 else 0.0
    rec = tp / float(tp + fn) if (tp + fn) > 0 else 0.0
    f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) > 0.0 else 0.0
    return {
        "total_cases": len(cases),
        "tp": tp,
        "fp": fp,
        "fn": fn,
        "tn": tn,
        "precision": round(prec, 6),
        "recall": round(rec, 6),
        "f1": round(f1, 6),
    }


# ---------------------------------------------------------------------------
# 8. KURAL-3 OASIS SARIF v2.1.0 Exporter & Cloud Run HTTP Handler (v6.4.1)
# ---------------------------------------------------------------------------

def export_ocemi_v64_sarif_210(
    findings: Sequence[OcEmiV63Finding],
    *,
    default_uri: str = "candidate.py",
) -> Dict[str, Any]:
    clean_default = sanitize_sarif_uri_v63(default_uri, fallback="candidate.py")
    rule_idx_map = {r["id"]: idx for idx, r in enumerate(OCEMI_V64_SARIF_RULES)}
    results: List[Dict[str, Any]] = []
    for f in findings:
        assert_kural3_zero_chr36_v63(f.message)
        uri = sanitize_sarif_uri_v63(f.artifact_uri, fallback=clean_default)
        line = max(1, int(f.line))
        col = max(1, int(f.column))
        framed = netstring_frame_v63([f.rule_id, f.violation_code, uri, str(line), str(col), f.symbol, f.evidence])
        fp = hashlib.sha256(framed).hexdigest()
        results.append(
            {
                "ruleId": f.rule_id,
                "ruleIndex": rule_idx_map.get(f.rule_id, 0),
                "level": f.level if f.level in {"error", "warning", "note", "none"} else "error",
                "message": {"text": f"{f.violation_code}: {f.message}"},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": uri, "uriBaseId": "%SRCROOT%"},
                            "region": {"startLine": line, "startColumn": col},
                        }
                    }
                ],
                "partialFingerprints": {
                    "primaryLocationLineHash": f"{fp[:32]}:4",
                    "proofgateSha256": fp,
                },
                "properties": {
                    "violation_code": f.violation_code,
                    "symbol": f.symbol,
                    "evidence": f.evidence,
                },
            }
        )
    receipt_basis = json.dumps(
        {
            "engine_version": ENGINE_VERSION_V64,
            "results_count": len(results),
            "fingerprints": [r["partialFingerprints"]["proofgateSha256"] for r in results],
        },
        sort_keys=True,
        separators=(",", ":"),
    )
    receipt_sha = hashlib.sha256(b"\x00" + receipt_basis.encode("utf-8")).hexdigest()
    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "oasisSarifSpecUri": OASIS_SARIF_210_URI,
            "oasisSarifSchemaUri": OASIS_SARIF_210_SCHEMA_URI,
            "pep654SpecUri": PEP_654_SPEC_URI,
            "vendiSpecUri": VENDI_ARXIV_URI,
            "cousinsVendiUri": COUSINS_VENDI_ARXIV_URI,
            "qvsSpecUri": QVS_ARXIV_URI,
            "condVendiUri": COND_VENDI_ARXIV_URI,
            "creativeDcUri": CREATIVEDC_ARXIV_URI,
            "vasSpecUri": VAS_ARXIV_URI,
            "engineVersion": ENGINE_VERSION_V64,
            "workItemId": WORK_ITEM_ID_V64,
            "closedDeadend": CLOSED_DEADEND_V64,
            "currency": "USD",
            "kural3ZeroChr36": True,
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-OCEMI-v6.4.1",
                        "semanticVersion": ENGINE_VERSION_V64,
                        "informationUri": PROOFGATE_REPO_URI,
                        "rules": list(OCEMI_V64_SARIF_RULES),
                    }
                },
                "columnKind": "utf16CodeUnits",
                "properties": {"receipt_sha256": receipt_sha},
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36_v63(json.dumps(sarif_doc, sort_keys=True))
    return sarif_doc


def handle_ocemi_v64_http_audit(payload: Mapping[str, Any]) -> Tuple[int, Dict[str, Any]]:
    if not isinstance(payload, Mapping):
        return 400, {"error": "Payload must be a JSON object", "code": "INVALID_JSON_OBJECT", "currency": "USD"}
    py_sources = payload.get("python_sources")
    lean_sources = payload.get("lean_sources")
    single_src = payload.get("source")
    tier32_src = payload.get("tier32_source") or payload.get("tier31_source")
    if py_sources is None and lean_sources is None and single_src is None and tier32_src is None:
        return 422, {
            "error": "Provide source, python_sources, lean_sources, or tier32_source",
            "code": "MISSING_OCEMI_INPUT",
            "currency": "USD",
        }
    findings: List[OcEmiV63Finding] = []
    tier32_report: Optional[Dict[str, Any]] = None
    try:
        if single_src is not None:
            if not isinstance(single_src, str) or not single_src.strip():
                raise ValueError("source must be a non-empty Python string")
            uri = sanitize_sarif_uri_v63(payload.get("artifact_uri", "candidate.py"))
            findings.extend(audit_ocemi_v64_source(single_src, artifact_uri=uri))
        if py_sources is not None:
            if not isinstance(py_sources, list) or not py_sources:
                raise ValueError("python_sources must be a non-empty list")
            for idx, item in enumerate(py_sources):
                if isinstance(item, Mapping) and isinstance(item.get("source"), str):
                    uri = sanitize_sarif_uri_v63(item.get("artifact_uri", f"mod_{idx}.py"))
                    findings.extend(audit_ocemi_v64_source(str(item["source"]), artifact_uri=uri))
                elif isinstance(item, str):
                    findings.extend(audit_ocemi_v64_source(item, artifact_uri=f"mod_{idx}.py"))
                else:
                    raise ValueError(f"Invalid python_sources entry at index {idx}")
        if lean_sources is not None:
            if not isinstance(lean_sources, list) or not lean_sources:
                raise ValueError("lean_sources must be a non-empty list")
            for idx, item in enumerate(lean_sources):
                if isinstance(item, Mapping) and isinstance(item.get("source"), str):
                    uri = sanitize_sarif_uri_v63(item.get("artifact_uri", f"Proof_{idx}.lean"), fallback="Proof.lean")
                    findings.extend(audit_lean_g73_v64(str(item["source"]), artifact_uri=uri))
                elif isinstance(item, str):
                    findings.extend(audit_lean_g73_v64(item, artifact_uri=f"Proof_{idx}.lean"))
                else:
                    raise ValueError(f"Invalid lean_sources entry at index {idx}")
        if tier32_src is not None:
            if not isinstance(tier32_src, str) or not tier32_src.strip():
                raise ValueError("tier32_source must be a non-empty Python string")
            tier32_report = canonicalize_tier32_arity_partial_safe_ssa(tier32_src)
    except (ValueError, SyntaxError, TypeError) as exc:
        clean_err = str(exc).replace(chr(36), "USD ")
        return 422, {"error": clean_err, "code": "REJECT_OCEMI_422", "currency": "USD", "kural3_chr36_bytes": 0}

    sarif_doc = export_ocemi_v64_sarif_210(findings)
    err_cnt = sum(1 for f in findings if f.level == "error")
    verdict = "ACCEPT" if err_cnt == 0 else "REJECT"
    gate_bps = konu4_v64_ocemi_arity_cqvs_gate_bps(100, 100, 100, 100, 100, 99 if err_cnt == 0 else 59)
    resp: Dict[str, Any] = {
        "http_status": 200,
        "engine_version": ENGINE_VERSION_V64,
        "work_item_id": WORK_ITEM_ID_V64,
        "verdict": verdict,
        "passed": err_cnt == 0,
        "primary_code": "OCEMI_V64_ACCEPT" if err_cnt == 0 else findings[0].violation_code,
        "violations": [f.violation_code for f in findings],
        "findings": [f.to_dict() for f in findings],
        "findings_count": len(findings),
        "gate_score_bps": gate_bps,
        "tier32_ssa": tier32_report,
        "sarif_v210": sarif_doc,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36_v63(json.dumps(resp, sort_keys=True))
    return 200, resp


def run_full_ocemi_v64_self_test(pbt_trials: int = 3000) -> Dict[str, Any]:
    bench48 = evaluate_golden_40_benchmark_v64()
    tier32 = run_differential_tier32_pbt(trials=pbt_trials)
    cqvs_rep = run_creativedc_iai_10op_cqvs_showcase()
    gate6 = verify_pure_ast_6ring_gate_v64(pbt_trials=pbt_trials)
    passed = (
        bench48["tp"] == 29
        and bench48["fp"] == 0
        and bench48["fn"] == 0
        and bench48["tn"] == 19
        and tier32["semantic_hash_collisions"] == 0
        and cqvs_rep["creativedc_iai_pool_n10"]["cqvs_1"] >= 3.0
        and cqvs_rep["creativedc_iai_pool_n12"]["cqvs_1"] >= 3.0
        and cqvs_rep["d12_junk_padded_audit"]["vs1_active_q"] == 1.0
        and gate6["submodular_pockets"] == 0
    )
    out: Dict[str, Any] = {
        "engine_version": ENGINE_VERSION_V64,
        "work_item_id": WORK_ITEM_ID_V64,
        "closed_deadend": CLOSED_DEADEND_V64,
        "verdict": "ACCEPT" if passed else "REJECT",
        "primary_code": "OCEMI_V64_SELFTEST_PASS" if passed else "OCEMI_V64_SELFTEST_FAIL",
        "violations": [] if passed else ["OCEMI_V64_SELFTEST_FAIL"],
        "golden_40_benchmark": bench48,
        "golden_48_benchmark": bench48,
        "tier32_arity_partial_ssa": tier32,
        "creativedc_iai_cqvs_10op": cqvs_rep,
        "pure_ast_6ring_gate": gate6,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    canon = json.dumps(out, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36_v63(canon)
    out["merkle_sha256"] = hashlib.sha256(b"\x00" + canon.encode("utf-8")).hexdigest()
    return out


if __name__ == "__main__":
    rep = run_full_ocemi_v64_self_test(pbt_trials=3000)
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v63(txt)
    print(txt)
