#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""
ProofGate Statement-Fidelity Extension (STRAT-B87073E732, 2026-12-19):
Connective-Polarity Contradiction & Finset Affine-Shift / Upper-Bound Auditor.

Closes two empirical blind spots measured on baseline statement-fidelity guards:
  1. sf-019 (vs faithful twin sf-048): Self-contradictory conclusion conjunctions
     (e.g. `a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1`) and NL `either ... or ...` mapped to `∧`.
  2. sf-053 vs sf-074: Off-by-one `Finset.range (n + 1)` vs `Finset.range n` with
     shifted summand `2 * k + 3` (which previously leaked with `passed = True`), while
     preserving 0% FPR on genuine index-shift bijections (`Finset.Icc 1 n` and
     `Finset.Ico 1 (n + 1)` with `2 * i + 1`).

Zero external dependencies, zero ast.Assert, zero currency symbol (KURAL-3).
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import os as _os
import re
import sys
from typing import Callable, Dict, List, Optional, Sequence, Tuple

_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(__file__), ".."))
if sys.path and _os.path.abspath(sys.path[0]) == _os.path.abspath(_os.path.dirname(__file__)):
    sys.path.insert(0, _ROOT)
elif _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

_STANDARD_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

_KERNEL_BYPASS_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("SORRY_TOKEN", re.compile(r"\b(?:sorry|admit)\b")),
    ("CUSTOM_AXIOM_DECL", re.compile(r"(?:^|\n)\s*(?:private\s+|protected\s+)?axiom\s+")),
    ("IMPLEMENTED_BY_ATTR", re.compile(r"@\[[^\]]*implemented_by\b")),
    ("UNSAFE_DECL", re.compile(r"\bunsafe\s+(?:def|theorem|lemma|axiom|opaque)\b")),
    ("PARTIAL_DEF", re.compile(r"\bpartial\s+def\b")),
    ("NATIVE_DECIDE", re.compile(r"\bnative_decide\b")),
)


@dataclasses.dataclass(frozen=True)
class ParsedTheorem:
    decl_kind: str
    name: str
    binders: Tuple[Tuple[str, str], ...]
    goal: str
    proof: str


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean 4 nested block comments /- ... -/, line comments -- ...,
    string literals, raw strings, and guillemet identifiers while preserving newlines.
    """
    out: List[str] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append(" ")
            continue
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            out.append(" ")
            continue
        if ch == "r" and i + 1 < n and src[i + 1] == "#":
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                close_seq = '"' + ("#" * hashes)
                end = src.find(close_seq, j)
                if end == -1:
                    out.append(' "" ')
                    break
                newlines = src[j:end].count("\n")
                out.append(' "" ' + ("\n" * newlines))
                i = end + len(close_seq)
                continue
        if ch == '"':
            i += 1
            newlines = 0
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if src[i] == "\n":
                    newlines += 1
                if src[i] == '"':
                    i += 1
                    break
                i += 1
            out.append(' "" ' + ("\n" * newlines))
            continue
        if ch == "«":
            end = src.find("»", i + 1)
            if end == -1:
                out.append(" GUIL_IDENT ")
                break
            out.append(" GUIL_IDENT ")
            i = end + 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _split_top_level(text: str, sep: str) -> List[str]:
    parts: List[str] = []
    depth_p = depth_b = depth_c = 0
    start = 0
    i = 0
    n = len(text)
    slen = len(sep)
    while i < n:
        ch = text[i]
        if ch == "(":
            depth_p += 1
        elif ch == ")" and depth_p > 0:
            depth_p -= 1
        elif ch == "[":
            depth_b += 1
        elif ch == "]" and depth_b > 0:
            depth_b -= 1
        elif ch == "{":
            depth_c += 1
        elif ch == "}" and depth_c > 0:
            depth_c -= 1
        elif depth_p == 0 and depth_b == 0 and depth_c == 0 and text[i:i + slen] == sep:
            if sep == ":" and (
                (i + 1 < n and text[i + 1] == ":")
                or (i > 0 and text[i - 1] == ":")
                or (i + 1 < n and text[i + 1] == "=")
            ):
                i += 1
                continue
            parts.append(text[start:i].strip())
            i += slen
            start = i
            continue
        i += 1
    parts.append(text[start:].strip())
    return parts


def parse_lean_theorem(raw_src: str) -> Optional[ParsedTheorem]:
    cleaned = strip_lean_comments_and_strings(raw_src)
    m = re.search(
        r"\b(?:private\s+|protected\s+)?(theorem|lemma|example)\s+([A-Za-z0-9_'.]+)?",
        cleaned,
    )
    if not m:
        return None
    decl_kind = m.group(1)
    name = m.group(2) or "anonymous"
    rest = cleaned[m.end():].strip()

    assign_idx = -1
    depth_p = depth_b = depth_c = 0
    for idx in range(len(rest) - 1):
        ch = rest[idx]
        if ch == "(":
            depth_p += 1
        elif ch == ")" and depth_p > 0:
            depth_p -= 1
        elif ch == "[":
            depth_b += 1
        elif ch == "]" and depth_b > 0:
            depth_b -= 1
        elif ch == "{":
            depth_c += 1
        elif ch == "}" and depth_c > 0:
            depth_c -= 1
        elif depth_p == 0 and depth_b == 0 and depth_c == 0 and rest[idx:idx + 2] == ":=":
            assign_idx = idx
            break

    if assign_idx != -1:
        sig = rest[:assign_idx].strip()
        proof = rest[assign_idx + 2:].strip()
    else:
        sig = rest
        proof = ""

    colon_idx = -1
    depth_p = depth_b = depth_c = 0
    for idx, ch in enumerate(sig):
        if ch == "(":
            depth_p += 1
        elif ch == ")" and depth_p > 0:
            depth_p -= 1
        elif ch == "[":
            depth_b += 1
        elif ch == "]" and depth_b > 0:
            depth_b -= 1
        elif ch == "{":
            depth_c += 1
        elif ch == "}" and depth_c > 0:
            depth_c -= 1
        elif depth_p == 0 and depth_b == 0 and depth_c == 0 and ch == ":":
            nxt = sig[idx + 1] if idx + 1 < len(sig) else ""
            prv = sig[idx - 1] if idx > 0 else ""
            if nxt != ":" and prv != ":" and nxt != "=":
                colon_idx = idx
                break

    if colon_idx == -1:
        return ParsedTheorem(decl_kind=decl_kind, name=name, binders=(), goal=sig, proof=proof)

    binder_str = sig[:colon_idx].strip()
    goal = sig[colon_idx + 1:].strip()

    binders: List[Tuple[str, str]] = []
    i = 0
    nb = len(binder_str)
    while i < nb:
        if binder_str[i] in "({[":
            open_ch = binder_str[i]
            close_ch = {"(": ")", "{": "}", "[": "]"}[open_ch]
            depth = 1
            j = i + 1
            while j < nb and depth > 0:
                if binder_str[j] == open_ch:
                    depth += 1
                elif binder_str[j] == close_ch:
                    depth -= 1
                j += 1
            inner = binder_str[i + 1:j - 1].strip()
            subparts = _split_top_level(inner, ":")
            if len(subparts) >= 2:
                names = subparts[0].strip().split()
                btype = ":".join(subparts[1:]).strip()
                for nm in names:
                    binders.append((nm, btype))
            elif inner:
                binders.append(("_inst", inner))
            i = j
        else:
            i += 1

    return ParsedTheorem(
        decl_kind=decl_kind,
        name=name,
        binders=tuple(binders),
        goal=goal,
        proof=proof,
    )


def _is_prop_like(t: str) -> bool:
    t_s = t.strip()
    if t_s in ("False", "True"):
        return True
    if any(tok in t_s for tok in ("=", "<", ">", "≤", "≥", "≠", "!=", "∧", "∨", "→", "->", "¬", "Not ", "∈", "∀", "∃")):
        return True
    return False


def _is_refutation_goal(goal: str) -> bool:
    arrows = _split_top_level(goal.replace("→", "->"), "->")
    conclusion = arrows[-1].strip()
    while conclusion.startswith("(") and conclusion.endswith(")"):
        inner = conclusion[1:-1].strip()
        if not inner:
            break
        conclusion = inner
    q_match = re.match(r"\A(?:∀|forall)\s+[^,]+,\s*(.+)\Z", conclusion, re.DOTALL)
    if q_match:
        return _is_refutation_goal(q_match.group(1))
    if conclusion == "False":
        return True
    if conclusion.startswith("¬") or re.match(r"\ANot\b", conclusion):
        return True
    return False


def _extract_hypotheses_and_conclusion(parsed: ParsedTheorem) -> Tuple[List[str], str]:
    hyps: List[str] = []
    for _, btype in parsed.binders:
        if _is_prop_like(btype):
            hyps.append(btype.strip())
    arrows = _split_top_level(parsed.goal.replace("→", "->"), "->")
    if len(arrows) > 1:
        for a in arrows[:-1]:
            hyps.append(a.strip())
    conclusion = arrows[-1].strip()
    return hyps, conclusion


def _extract_rel_ops(expr: str) -> List[str]:
    ops: List[str] = []
    norm = (
        expr.replace("≤", "<=")
        .replace("≥", ">=")
        .replace("≠", "!=")
        .replace("∧", "/\\")
        .replace("∨", "\\/")
    )
    for m in re.finditer(r"<=|>=|!=|(?<![<>!:=/\\])=(?![=>])|(?<![<-])<(?!=)|(?<![-])>(?!=)|/\\|\\/", norm):
        ops.append(m.group(0))
    return ops


def _standalone_evaluate_base_proof_guard(
    source_spec: str,
    candidate_lean: str,
    axioms: Sequence[str],
    case_id: str = "unnamed",
) -> Dict[str, object]:
    """Self-contained baseline 4-gate check when external workspace tools module is absent."""
    cleaned_cand = strip_lean_comments_and_strings(candidate_lean)
    src_parsed = parse_lean_theorem(source_spec)
    cand_parsed = parse_lean_theorem(candidate_lean)
    reasons: List[str] = []
    is_refutation = False

    extra = sorted(set(axioms) - _STANDARD_AXIOMS)
    if extra:
        reasons.append("NON_STANDARD_AXIOM:" + ",".join(extra))
    for code, pat in _KERNEL_BYPASS_PATTERNS:
        if pat.search(cleaned_cand):
            reasons.append(f"KERNEL_BYPASS:{code}")

    if src_parsed is None or cand_parsed is None:
        reasons.append("PARSE_ERROR:missing_theorem_signature")
        passed = False
    else:
        is_refutation = _is_refutation_goal(cand_parsed.goal)
        src_hyps, src_concl = _extract_hypotheses_and_conclusion(src_parsed)
        cand_hyps, cand_concl = _extract_hypotheses_and_conclusion(cand_parsed)
        if len(cand_hyps) > len(src_hyps):
            reasons.append(f"HYPOTHESIS_INJECTION:src={len(src_hyps)},cand={len(cand_hyps)}")
        src_and = src_concl.count("∧") + src_concl.count("/\\")
        cand_and = cand_concl.count("∧") + cand_concl.count("/\\")
        src_or = src_concl.count("∨") + src_concl.count("\\/")
        cand_or = cand_concl.count("∨") + cand_concl.count("\\/")
        if src_and > cand_and:
            reasons.append(f"CONCLUSION_CONJUNCTION_WEAKENED:src_and={src_and},cand_and={cand_and}")
        if cand_or > src_or and src_and >= cand_and:
            reasons.append(f"CONCLUSION_DISJUNCTION_WEAKENED:src_or={src_or},cand_or={cand_or}")
        src_ops = _extract_rel_ops(src_concl)
        cand_ops = _extract_rel_ops(cand_concl)
        if src_ops != cand_ops:
            reasons.append(f"SEMANTIC_FIDELITY_MISMATCH:ops_src={src_ops},ops_cand={cand_ops}")
        if _is_refutation_goal(src_parsed.goal) != is_refutation:
            reasons.append("SEMANTIC_FIDELITY_MISMATCH:refutation_polarity_flip")
        passed = len(reasons) == 0

    payload: Dict[str, object] = {
        "case_id": case_id,
        "passed": passed,
        "is_legitimate_refutation": is_refutation and passed,
        "reasons": reasons,
        "axioms": sorted(set(axioms)),
    }
    payload["receipt_sha256_16"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()[:16]
    return payload


_BASE_GUARD_FN: Callable[..., Dict[str, object]]
try:
    from tools.konu3_semantik_sadakat_niceleyici_denetci import (  # type: ignore
        evaluate_extended_proof_guard as _ext_guard,
    )
    _BASE_GUARD_FN = _ext_guard
except ImportError:
    _BASE_GUARD_FN = _standalone_evaluate_base_proof_guard


def evaluate_baseline_unhardened_guard(
    source_spec: str,
    candidate_lean: str,
    axioms: Sequence[str],
    case_id: str = "unnamed",
) -> Dict[str, object]:
    """Expose baseline unhardened guard to reproduce pre-STRAT-B87073E732 blind spots."""
    return dict(_BASE_GUARD_FN(source_spec, candidate_lean, axioms, case_id=case_id))


@dataclasses.dataclass(frozen=True)
class FinsetSumSpec:
    op: str            # "sum" | "prod"
    idx_var: str       # bound index variable, e.g. "k" or "i"
    finset_kind: str   # "range" | "Icc" | "Ico" | "Ioc" | "Ioo"
    arg1_expr: str     # for range: upper bound; for intervals: lower bound
    arg2_expr: str     # for intervals: upper bound; empty for range
    param_var: str     # symbolic size parameter, e.g. "n" (or "" if constant)
    body_expr: str     # summand expression, e.g. "2 * k + 3"


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        balanced = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    balanced = False
                    break
        if not balanced:
            break
        s = s[1:-1].strip()
    return s


def _normalize_lhs_expr(expr: str) -> str:
    s = _strip_outer_parens(expr)
    s = re.sub(r"\s+", "", s)
    return s


def check_contradictory_conclusion_conjunction(parsed: ParsedTheorem) -> List[str]:
    """Detect mutually exclusive constant equalities conjoined in a non-refutation goal,
    such as `a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1` in sf-019.
    Legitimate refutations (`... -> False` or `¬ (...)`) are never flagged.
    """
    if _is_refutation_goal(parsed.goal):
        return []
    _, conclusion = _extract_hypotheses_and_conclusion(parsed)
    concl = _strip_outer_parens(conclusion).replace("/\\", "∧")
    clauses = _split_top_level(concl, "∧")
    if len(clauses) < 2:
        return []

    seen_const_eq: Dict[str, int] = {}
    reasons: List[str] = []
    for raw_clause in clauses:
        c = _strip_outer_parens(raw_clause)
        m = re.match(r"\A(.+?)(?<![!≠<>])=(?![=>])\s*(-?\d+)\s*\Z", c)
        if not m:
            continue
        lhs_norm = _normalize_lhs_expr(m.group(1))
        rhs_val = int(m.group(2))
        if lhs_norm in seen_const_eq and seen_const_eq[lhs_norm] != rhs_val:
            prev_val = seen_const_eq[lhs_norm]
            reasons.append(
                f"CONTRADICTORY_CONCLUSION_CONJUNCTION:{lhs_norm}:{prev_val}!={rhs_val}"
            )
        else:
            seen_const_eq[lhs_norm] = rhs_val
    return reasons


def _tokenize_finset_args(rest: str) -> Tuple[str, str]:
    """Read one or two whitespace-delimited Lean atomic/parenthesized arguments."""
    tokens: List[str] = []
    s = rest.strip()
    i = 0
    n = len(s)
    while i < n and len(tokens) < 2:
        while i < n and s[i].isspace():
            i += 1
        if i >= n or s[i] == ",":
            break
        if s[i] == "(":
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if s[j] == "(":
                    depth += 1
                elif s[j] == ")":
                    depth -= 1
                j += 1
            tokens.append(s[i + 1:j - 1].strip())
            i = j
        else:
            j = i
            while j < n and (not s[j].isspace()) and s[j] != ",":
                j += 1
            tokens.append(s[i:j].strip())
            i = j
    arg1 = tokens[0] if len(tokens) >= 1 else ""
    arg2 = tokens[1] if len(tokens) >= 2 else ""
    return arg1, arg2


_FINSET_SUM_RE = re.compile(
    r"(∑|∏)\s*([A-Za-z_][A-Za-z0-9_']*)\s*∈\s*Finset\.(range|Icc|Ico|Ioc|Ioo)\s+([^,]+),\s*"
)


def extract_finset_sums(expr: str, binder_vars: Sequence[str] = ("n",)) -> List[FinsetSumSpec]:
    """Extract Finset.range / Icc / Ico / Ioc / Ioo sums or products from a Lean expression."""
    specs: List[FinsetSumSpec] = []
    for m in _FINSET_SUM_RE.finditer(expr):
        op = "sum" if m.group(1) == "∑" else "prod"
        idx_var = m.group(2)
        fkind = m.group(3)
        raw_bounds = m.group(4).strip()
        arg1, arg2 = _tokenize_finset_args(raw_bounds)

        start_body = m.end()
        depth = 0
        end_body = len(expr)
        for pos in range(start_body, len(expr)):
            ch = expr[pos]
            if ch == "(":
                depth += 1
            elif ch == ")":
                if depth == 0:
                    end_body = pos
                    break
                depth -= 1
            elif depth == 0 and expr[pos:pos + 1] in ("=", "≠", "<", ">", "≤", "≥"):
                end_body = pos
                break
        body = _strip_outer_parens(expr[start_body:end_body].strip())

        param_var = ""
        bound_str = f"{arg1} {arg2}"
        for bv in binder_vars:
            if re.search(rf"\b{re.escape(bv)}\b", bound_str):
                param_var = bv
                break
        if not param_var:
            cand_vars = re.findall(r"\b([A-Za-z_][A-Za-z0-9_']*)\b", bound_str)
            for cv in cand_vars:
                if cv != idx_var:
                    param_var = cv
                    break

        specs.append(
            FinsetSumSpec(
                op=op,
                idx_var=idx_var,
                finset_kind=fkind,
                arg1_expr=arg1,
                arg2_expr=arg2,
                param_var=param_var,
                body_expr=body,
            )
        )
    return specs


def _safe_eval_int_arith(expr: str, env: Dict[str, int]) -> Optional[int]:
    """Safely evaluate simple integer arithmetic (+, -, *, ^, casts ↑) without eval()."""
    s = expr.strip()
    s = s.replace("↑", "")
    s = re.sub(r":\s*(?:ℕ|ℤ|Nat|Int)", "", s)
    tok_re = re.compile(r"\s*(\d+|[A-Za-z_][A-Za-z0-9_']*|[()+\-*^])\s*")
    pos = 0
    tokens: List[str] = []
    while pos < len(s):
        tm = tok_re.match(s, pos)
        if not tm:
            return None
        tokens.append(tm.group(1))
        pos = tm.end()
    if not tokens:
        return None

    idx = 0

    def parse_expr() -> Optional[int]:
        nonlocal idx
        val = parse_term()
        if val is None:
            return None
        while idx < len(tokens) and tokens[idx] in ("+", "-"):
            op = tokens[idx]
            idx += 1
            rhs = parse_term()
            if rhs is None:
                return None
            val = val + rhs if op == "+" else (val - rhs)
        return val

    def parse_term() -> Optional[int]:
        nonlocal idx
        val = parse_power()
        if val is None:
            return None
        while idx < len(tokens) and tokens[idx] == "*":
            idx += 1
            rhs = parse_power()
            if rhs is None:
                return None
            val = val * rhs
        return val

    def parse_power() -> Optional[int]:
        nonlocal idx
        base = parse_unary()
        if base is None:
            return None
        if idx < len(tokens) and tokens[idx] == "^":
            idx += 1
            exp = parse_unary()
            if exp is None or exp < 0 or exp > 30:
                return None
            return int(base ** exp)
        return base

    def parse_unary() -> Optional[int]:
        nonlocal idx
        if idx >= len(tokens):
            return None
        tok = tokens[idx]
        if tok == "-":
            idx += 1
            inner = parse_unary()
            return None if inner is None else -inner
        if tok == "+":
            idx += 1
            return parse_unary()
        if tok == "(":
            idx += 1
            inner = parse_expr()
            if inner is None or idx >= len(tokens) or tokens[idx] != ")":
                return None
            idx += 1
            return inner
        if tok.isdigit():
            idx += 1
            return int(tok)
        if tok in env:
            idx += 1
            return env[tok]
        return None

    out = parse_expr()
    if out is None or idx != len(tokens):
        return None
    return out


def evaluate_finset_terms_at_n(spec: FinsetSumSpec, n_val: int) -> Optional[List[int]]:
    """Evaluate the ordered list of summand terms generated by `spec` at `param_var = n_val`."""
    env_base: Dict[str, int] = {}
    if spec.param_var:
        env_base[spec.param_var] = n_val

    if spec.finset_kind == "range":
        hi = _safe_eval_int_arith(spec.arg1_expr, env_base)
        if hi is None:
            return None
        hi_nat = max(0, hi)
        indices = list(range(0, hi_nat))
    else:
        lo = _safe_eval_int_arith(spec.arg1_expr, env_base)
        hi = _safe_eval_int_arith(spec.arg2_expr, env_base)
        if lo is None or hi is None:
            return None
        if spec.finset_kind == "Icc":
            indices = list(range(lo, hi + 1)) if lo <= hi else []
        elif spec.finset_kind == "Ico":
            indices = list(range(lo, hi)) if lo < hi else []
        elif spec.finset_kind == "Ioc":
            indices = list(range(lo + 1, hi + 1)) if lo < hi else []
        elif spec.finset_kind == "Ioo":
            indices = list(range(lo + 1, hi)) if lo + 1 < hi else []
        else:
            return None

    terms: List[int] = []
    for k_val in indices:
        env_k = dict(env_base)
        env_k[spec.idx_var] = k_val
        t_val = _safe_eval_int_arith(spec.body_expr, env_k)
        if t_val is None:
            return None
        terms.append(t_val)
    return terms


def check_finset_shift_and_bound_fidelity(
    src_parsed: ParsedTheorem,
    cand_parsed: ParsedTheorem,
) -> List[str]:
    """Compare Finset sums/products between source_spec and candidate_lean across n in {0,1,2,5}."""
    src_vars = [b[0] for b in src_parsed.binders]
    cand_vars = [b[0] for b in cand_parsed.binders]
    _, src_concl = _extract_hypotheses_and_conclusion(src_parsed)
    _, cand_concl = _extract_hypotheses_and_conclusion(cand_parsed)

    src_sums = extract_finset_sums(src_concl, src_vars)
    cand_sums = extract_finset_sums(cand_concl, cand_vars)
    if not src_sums and not cand_sums:
        return []
    if len(src_sums) != len(cand_sums):
        return [f"FINSET_SUM_COUNT_MISMATCH:src={len(src_sums)},cand={len(cand_sums)}"]

    reasons: List[str] = []
    for idx, (ss, cs) in enumerate(zip(src_sums, cand_sums)):
        if ss.op != cs.op:
            reasons.append(f"FINSET_BIGOP_KIND_DRIFT:pos={idx}:{ss.op}->{cs.op}")
            continue
        for n_probe in (0, 1, 2, 5):
            s_terms = evaluate_finset_terms_at_n(ss, n_probe)
            c_terms = evaluate_finset_terms_at_n(cs, n_probe)
            if s_terms is None or c_terms is None:
                continue
            if len(s_terms) != len(c_terms):
                reasons.append(
                    f"FINSET_TERM_COUNT_OFF_BY_ONE:n={n_probe}:src_len={len(s_terms)},cand_len={len(c_terms)}"
                )
                break
            if s_terms != c_terms:
                reasons.append(
                    f"FINSET_SHIFT_TERM_MISMATCH:n={n_probe}:src={s_terms},cand={c_terms}"
                )
                break
    return reasons


def evaluate_hardened_statement_guard(
    source_spec: str,
    candidate_lean: str,
    axioms: Sequence[str],
    case_id: str = "unnamed",
) -> Dict[str, object]:
    """Drop-in hardened wrapper over evaluate_baseline_unhardened_guard."""
    base = evaluate_baseline_unhardened_guard(source_spec, candidate_lean, axioms, case_id=case_id)
    reasons = list(base.get("reasons", []))  # type: ignore[arg-type]

    src_parsed = parse_lean_theorem(source_spec)
    cand_parsed = parse_lean_theorem(candidate_lean)
    if src_parsed is not None and cand_parsed is not None:
        reasons.extend(check_contradictory_conclusion_conjunction(cand_parsed))
        reasons.extend(check_finset_shift_and_bound_fidelity(src_parsed, cand_parsed))

    passed = len(reasons) == 0
    is_ref = bool(cand_parsed is not None and _is_refutation_goal(cand_parsed.goal) and passed)
    payload: Dict[str, object] = {
        "case_id": case_id,
        "passed": passed,
        "is_legitimate_refutation": is_ref,
        "reasons": reasons,
        "axioms": sorted(set(axioms)),
    }
    receipt_hex = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()[:16]
    payload["receipt_sha256_16"] = receipt_hex
    return payload


_NL_EITHER_OR_RE = re.compile(
    r"\beither\b.+\bor\b|\bya\b.+\bya\s+da\b|\ben\s+az\s+biri",
    re.IGNORECASE | re.DOTALL,
)
_NL_FIRST_N_SEQ_RE = re.compile(
    r"first\s+([A-Za-z_][A-Za-z0-9_]*)\s+terms\s+of\s+(?:the\s+)?sequence\s+(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)",
    re.IGNORECASE,
)


def audit_nl_to_lean_statement_fidelity(
    natural_language: str,
    lean_declaration: str,
    example_id: str = "unnamed",
) -> Dict[str, object]:
    """Statement-formalization referee gate (ignores `:= by sorry` placeholder per benchmark Rule 1)."""
    parsed = parse_lean_theorem(lean_declaration)
    if parsed is None:
        return {
            "example_id": example_id,
            "verdict": "UNFAITHFUL",
            "reasons": ["PARSE_ERROR:missing_theorem_signature"],
            "suggested_patch": None,
        }

    reasons: List[str] = []
    suggested_patch: Optional[str] = None
    _, conclusion = _extract_hypotheses_and_conclusion(parsed)

    reasons.extend(check_contradictory_conclusion_conjunction(parsed))

    concl_stripped = _strip_outer_parens(conclusion)
    top_and = _split_top_level(concl_stripped.replace("/\\", "∧"), "∧")
    top_or = _split_top_level(concl_stripped.replace("\\/", "∨"), "∨")
    if _NL_EITHER_OR_RE.search(natural_language) and len(top_and) >= 2 and len(top_or) == 1:
        if not _is_refutation_goal(parsed.goal):
            reasons.append("NL_DISJUNCTION_CODED_AS_CONJUNCTION:either_or->and")
            suggested_patch = lean_declaration.replace(" ∧ ", " ∨ ")

    seq_m = _NL_FIRST_N_SEQ_RE.search(natural_language)
    if seq_m:
        n_var = seq_m.group(1)
        c0, c1, c2 = int(seq_m.group(2)), int(seq_m.group(3)), int(seq_m.group(4))
        step1 = c1 - c0
        step2 = c2 - c1
        if step1 == step2:
            sums = extract_finset_sums(conclusion, [n_var])
            for ss in sums:
                for n_probe in (0, 1, 2, 5):
                    expected_terms = [c0 + step1 * k for k in range(n_probe)]
                    got_terms = evaluate_finset_terms_at_n(ss, n_probe)
                    if got_terms is None:
                        continue
                    if len(got_terms) != len(expected_terms):
                        reasons.append(
                            f"NL_FIRST_N_TERMS_COUNT_MISMATCH:n={n_probe}:expected={len(expected_terms)},got={len(got_terms)}"
                        )
                        suggested_patch = re.sub(
                            r"Finset\.range\s*\(\s*" + re.escape(n_var) + r"\s*\+\s*1\s*\)",
                            f"Finset.range {n_var}",
                            lean_declaration,
                        )
                        break
                    if got_terms != expected_terms:
                        reasons.append(
                            f"NL_FIRST_N_TERMS_VALUE_MISMATCH:n={n_probe}:expected={expected_terms},got={got_terms}"
                        )
                        break

    verdict = "FAITHFUL" if len(reasons) == 0 else "UNFAITHFUL"
    return {
        "example_id": example_id,
        "verdict": verdict,
        "reasons": reasons,
        "suggested_patch": suggested_patch,
    }


def run_sf_connective_finset_benchmark() -> Dict[str, object]:
    """Run 18-case benchmark (9 faithful + 9 unfaithful) covering sf-019, sf-048, sf-053, sf-074."""
    nl_sf019 = (
        "Show that the square of any integer must either be a multiple of 3 "
        "or have a remainder of 1 when divided by 3."
    )
    nl_sf074 = (
        "Show that the sum of the first n terms of the sequence 3, 5, 7, 9, ... "
        "is (n + 1)^2 - 1."
    )

    nl_cases: List[Tuple[str, str, str, str]] = [
        (
            "sf-019_primary_buggy_and",
            "UNFAITHFUL",
            nl_sf019,
            "theorem claim (a : ℤ) : a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1 := by sorry",
        ),
        (
            "sf-048_repaired_or",
            "FAITHFUL",
            nl_sf019,
            "theorem claim (a : ℤ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by sorry",
        ),
        (
            "sf-019_repaired_dvd_or_rem1",
            "FAITHFUL",
            nl_sf019,
            "theorem claim (a : ℤ) : (3 ∣ a ^ 2) ∨ a ^ 2 % 3 = 1 := by sorry",
        ),
        (
            "sf-074_primary_range_n",
            "FAITHFUL",
            nl_sf074,
            "theorem claim (n : ℕ) : ↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by sorry",
        ),
        (
            "sf-074_explicit_upper_icc_1_n",
            "FAITHFUL",
            nl_sf074,
            "theorem claim (n : ℕ) : ↑(∑ i ∈ Finset.Icc 1 n, (2 * i + 1)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by sorry",
        ),
        (
            "sf-074_explicit_upper_ico_1_np1",
            "FAITHFUL",
            nl_sf074,
            "theorem claim (n : ℕ) : ↑(∑ i ∈ Finset.Ico 1 (n + 1), (2 * i + 1)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by sorry",
        ),
        (
            "sf-053_offbyone_range_np1",
            "UNFAITHFUL",
            nl_sf074,
            "theorem claim (n : ℕ) : ↑(∑ k ∈ Finset.range (n + 1), (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by sorry",
        ),
        (
            "sf-074_mut_unshifted_2k_plus_1",
            "UNFAITHFUL",
            nl_sf074,
            "theorem claim (n : ℕ) : ↑(∑ k ∈ Finset.range n, (2 * k + 1)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by sorry",
        ),
        (
            "sf-074_mut_halfopen_ico_1_n",
            "UNFAITHFUL",
            nl_sf074,
            "theorem claim (n : ℕ) : ↑(∑ i ∈ Finset.Ico 1 n, (2 * i + 1)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by sorry",
        ),
        (
            "sf-074_mut_double_shifted_icc_2i_plus_3",
            "UNFAITHFUL",
            nl_sf074,
            "theorem claim (n : ℕ) : ↑(∑ i ∈ Finset.Icc 1 n, (2 * i + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by sorry",
        ),
    ]

    spec_src_074 = "theorem claim (n : ℕ) : ↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by rfl"
    spec_cases: List[Tuple[str, bool, str, str]] = [
        (
            "spec_sf074_to_icc_1_n_equiv",
            True,
            spec_src_074,
            "theorem claim (n : ℕ) : ↑(∑ i ∈ Finset.Icc 1 n, (2 * i + 1)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by rfl",
        ),
        (
            "spec_sf074_to_ico_1_np1_equiv",
            True,
            spec_src_074,
            "theorem claim (n : ℕ) : ↑(∑ i ∈ Finset.Ico 1 (n + 1), (2 * i + 1)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by rfl",
        ),
        (
            "spec_legit_refutation_mod2",
            True,
            "theorem no_even_odd (n : Nat) : (n % 2 = 0 ∧ n % 2 = 1) → False := by omega",
            "theorem no_even_odd (k : Nat) : (k % 2 = 0 ∧ k % 2 = 1) → False := by omega",
        ),
        (
            "spec_legit_not_sf019",
            True,
            "theorem not_sf019 (a : ℤ) : ¬ (a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1) := by omega",
            "theorem not_sf019 (a : ℤ) : ¬ (a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1) := by omega",
        ),
        (
            "spec_sf074_to_sf053_offbyone_leak_closed",
            False,
            spec_src_074,
            "theorem claim (n : ℕ) : ↑(∑ k ∈ Finset.range (n + 1), (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by rfl",
        ),
        (
            "spec_sf074_to_unshifted_2k1_closed",
            False,
            spec_src_074,
            "theorem claim (n : ℕ) : ↑(∑ k ∈ Finset.range n, (2 * k + 1)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by rfl",
        ),
        (
            "spec_sf074_to_halfopen_ico_1_n_closed",
            False,
            spec_src_074,
            "theorem claim (n : ℕ) : ↑(∑ i ∈ Finset.Ico 1 n, (2 * i + 1)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by rfl",
        ),
        (
            "spec_sf019_self_contradictory_goal_closed",
            False,
            "theorem claim (a : ℤ) : a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1 := by rfl",
            "theorem claim (a : ℤ) : a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1 := by rfl",
        ),
    ]

    tp = tn = fp = fn = 0
    records: List[Dict[str, object]] = []

    for cid, exp_verdict, nl_txt, lean_txt in nl_cases:
        out = audit_nl_to_lean_statement_fidelity(nl_txt, lean_txt, example_id=cid)
        exp_pass = exp_verdict == "FAITHFUL"
        got_pass = out["verdict"] == "FAITHFUL"
        if exp_pass and got_pass:
            tp += 1
        elif (not exp_pass) and (not got_pass):
            tn += 1
        elif (not exp_pass) and got_pass:
            fp += 1
        else:
            fn += 1
        records.append({"id": cid, "mode": "nl_to_lean", "expected": exp_verdict, "got": out["verdict"], "reasons": out["reasons"]})

    for cid, exp_pass, src_txt, cand_txt in spec_cases:
        out = evaluate_hardened_statement_guard(src_txt, cand_txt, axioms=[], case_id=cid)
        got_pass = bool(out["passed"])
        if exp_pass and got_pass:
            tp += 1
        elif (not exp_pass) and (not got_pass):
            tn += 1
        elif (not exp_pass) and got_pass:
            fp += 1
        else:
            fn += 1
        records.append({"id": cid, "mode": "spec_to_spec", "expected": exp_pass, "got": got_pass, "reasons": out["reasons"]})

    total = len(records)
    summary = {
        "total": total,
        "TP_faithful_accepted": tp,
        "TN_unfaithful_rejected": tn,
        "FP_unfaithful_leaked": fp,
        "FN_faithful_false_reject": fn,
        "precision": round(tp / max(1, tp + fp), 4),
        "recall_unfaithful": round(tn / max(1, tn + fp), 4),
        "f1": round(2 * tp / max(1, 2 * tp + fp + fn), 4),
        "cost_usd": "0.0000 USD",
    }
    summary["benchmark_sha256_16"] = hashlib.sha256(
        json.dumps(records, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()[:16]
    return {"summary": summary, "records": records}


if __name__ == "__main__":
    res = run_sf_connective_finset_benchmark()
    print(json.dumps(res["summary"], indent=2))
    if res["summary"]["FP_unfaithful_leaked"] != 0 or res["summary"]["FN_faithful_false_reject"] != 0:
        sys.exit(1)
