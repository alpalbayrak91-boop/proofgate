#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""
ProofGate Statement-Fidelity Extension v2 (STRAT-B87073E732 + FLEX-202612211253-C456CD):
Connective-Polarity Contradiction, Finset Affine-Shift / Upper-Bound, and
NL-to-Lean Inequality Strictness & Direction Fidelity Auditor.

Closes three empirical blind spots measured on statement-fidelity guards:
  1. sf-019 (vs faithful twin sf-048): Self-contradictory conclusion conjunctions
     (e.g. `a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1`) and NL `either ... or ...` mapped to `∧`.
  2. sf-053 vs sf-074: Off-by-one `Finset.range (n + 1)` vs `Finset.range n` with
     shifted summand `2 * k + 3`, while preserving 0% FPR on genuine index-shift
     bijections (`Finset.Icc 1 n` and `Finset.Ico 1 (n + 1)` with `2 * i + 1`).
  3. sf-039 (FLEX-202612211253-C456CD): NL weak/strict inequality mismatches and
     unswapped direction reversals (e.g. NL `2*a*(2+c) <= a^2 + c^2 + 4*(1+c)`
     formalized with `<` instead of `≤`), while preserving 0% FPR on commuted
     operands (`B ≥ A` for `A ≤ B`), algebraically rearranged operands, hypothesis
     domain inequalities (`For x > 0, prove A ≤ B`), refutations (`¬ (...)`), and
     discrete integer (`ℕ`/`ℤ`) `+1` shifts (`n > 0` vs `1 ≤ n`).

100% pure Python stdlib (zero external or sibling imports), zero ast.Assert, zero chr(36) (KURAL-3).
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import math
import re
import sys
from typing import Dict, List, Optional, Sequence, Tuple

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

_DISCRETE_INT_TYPES: frozenset[str] = frozenset({
    "ℕ",
    "Nat",
    "ℤ",
    "Int",
    "PNat",
    "ℕ+",
})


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


def _parse_binder_groups(binder_str: str) -> List[Tuple[str, str]]:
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
    return binders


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
    binders = _parse_binder_groups(binder_str)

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
    """Self-contained baseline 4-gate check reproducing operator-only statement guards."""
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


def evaluate_baseline_unhardened_guard(
    source_spec: str,
    candidate_lean: str,
    axioms: Sequence[str],
    case_id: str = "unnamed",
) -> Dict[str, object]:
    """Expose baseline unhardened guard to reproduce pre-STRAT-B87073E732 blind spots."""
    return _standalone_evaluate_base_proof_guard(source_spec, candidate_lean, axioms, case_id=case_id)


@dataclasses.dataclass(frozen=True)
class FinsetSumSpec:
    op: str            # "sum" | "prod"
    idx_var: str       # bound index variable, e.g. "k" or "i"
    finset_kind: str   # "range" | "Icc" | "Ico" | "Ioc" | "Ioo"
    arg1_expr: str     # for range: upper bound; for intervals: lower bound
    arg2_expr: str     # for intervals: upper bound; empty for range
    param_var: str     # symbolic size parameter, e.g. "n" (or "" if constant)
    body_expr: str     # summand expression, e.g. "2 * k + 3"


@dataclasses.dataclass(frozen=True)
class InequalitySpec:
    lhs: str
    op: str   # "<=" | "<" | ">=" | ">"
    rhs: str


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


def _flip_rel_op(op: str) -> str:
    return {"<=": ">=", ">=": "<=", "<": ">", ">": "<"}.get(op, op)


def _toggle_strictness_op(op: str) -> str:
    return {"<=": "<", "<": "<=", ">=": ">", ">": ">="}.get(op, op)


def _lean_pretty_op(op: str, prefer_unicode: bool = True) -> str:
    if not prefer_unicode:
        return op
    return {"<=": "≤", ">=": "≥"}.get(op, op)


def _unwrap_lean_forall_conclusion(
    expr: str,
    existing_binders: Sequence[Tuple[str, str]],
) -> Tuple[str, Tuple[Tuple[str, str], ...]]:
    """Peel leading `∀ ...,` / `forall ...,` binders from a Lean conclusion."""
    cur = _strip_outer_parens(expr.strip())
    all_binders: List[Tuple[str, str]] = list(existing_binders)
    while True:
        m = re.match(r"\A(?:∀|forall)\s+(.+?),\s*(.+)\Z", cur, re.DOTALL)
        if not m:
            break
        b_head = m.group(1).strip()
        cur = _strip_outer_parens(m.group(2).strip())
        if any(ch in b_head for ch in "({["):
            all_binders.extend(_parse_binder_groups(b_head))
        else:
            sub = _split_top_level(b_head, ":")
            if len(sub) >= 2:
                btype = ":".join(sub[1:]).strip()
                for nm in sub[0].split():
                    all_binders.append((nm, btype))
    return cur, tuple(all_binders)


def extract_lean_top_inequality(expr: str) -> Optional[InequalitySpec]:
    """Extract a single top-level binary inequality (`<=`, `<`, `>=`, `>`) from a Lean clause."""
    s = _strip_outer_parens(expr.strip())
    norm = s.replace("≤", "<=").replace("≥", ">=")
    depth_p = depth_b = depth_c = 0
    found: List[Tuple[int, int, str]] = []
    i = 0
    n = len(norm)
    while i < n:
        ch = norm[i]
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
        elif depth_p == 0 and depth_b == 0 and depth_c == 0:
            if norm[i:i + 2] in ("<=", ">="):
                found.append((i, i + 2, norm[i:i + 2]))
                i += 2
                continue
            if ch == "<":
                prv = norm[i - 1] if i > 0 else ""
                nxt = norm[i + 1] if i + 1 < n else ""
                if prv != "-" and nxt not in ("=", "-"):
                    found.append((i, i + 1, "<"))
            elif ch == ">":
                prv = norm[i - 1] if i > 0 else ""
                nxt = norm[i + 1] if i + 1 < n else ""
                if prv not in ("-", "=") and nxt != "=":
                    found.append((i, i + 1, ">"))
        i += 1
    if len(found) != 1:
        return None
    start_idx, end_idx, op = found[0]
    lhs = norm[:start_idx].strip()
    rhs = norm[end_idx:].strip()
    if not lhs or not rhs:
        return None
    return InequalitySpec(lhs=lhs, op=op, rhs=rhs)


_CLAIM_ANCHOR_RE = re.compile(
    r"\b(?:"
    r"prove\s+that|show\s+that|demonstrate\s+that|verify\s+that|"
    r"establish\s+that|conclude\s+that|it\s+holds\s+that|we\s+have\s+that|"
    r"must\s+satisfy|satisfies|prove|show|"
    r"kanitlayin(?:\s+ki)?|gosterin(?:\s+ki)?|ispatlayin(?:\s+ki)?"
    r")\b",
    re.IGNORECASE,
)

_TRAILING_QUALIFIER_RE = re.compile(
    r"(?:,\s*|\s+)\b(?:for\s+all|for\s+any|for\s+every|where|whenever|provided(?:\s+that)?|when|if)\b.*\Z",
    re.IGNORECASE | re.DOTALL,
)


def _normalize_nl_math_surface(text: str) -> str:
    s = text.replace("`", " ")
    s = re.sub(r"\\(?:left|right)\b", "", s)
    s = re.sub(r"\\[,;!]", " ", s)
    s = re.sub(r"\\(?:le|leq)\b", " <= ", s)
    s = re.sub(r"\\(?:ge|geq)\b", " >= ", s)
    s = re.sub(r"\\lt\b", " < ", s)
    s = re.sub(r"\\gt\b", " > ", s)
    s = re.sub(r"\\(?:cdot|times)\b", " * ", s)
    s = re.sub(r"\\sqrt\s*\{([^{}]+)\}", r"sqrt(\1)", s)
    s = s.replace("≤", " <= ").replace("≥", " >= ")
    s = s.replace("²", "^2").replace("³", "^3").replace("⁴", "^4")
    s = s.replace("−", "-")
    s = re.sub(r"\bis\s+less\s+than\s+or\s+equal\s+to\b", " <= ", s, flags=re.IGNORECASE)
    s = re.sub(r"\bis\s+greater\s+than\s+or\s+equal\s+to\b", " >= ", s, flags=re.IGNORECASE)
    s = re.sub(r"\bis\s+at\s+most\b", " <= ", s, flags=re.IGNORECASE)
    s = re.sub(r"\bis\s+no\s+more\s+than\b", " <= ", s, flags=re.IGNORECASE)
    s = re.sub(r"\bis\s+at\s+least\b", " >= ", s, flags=re.IGNORECASE)
    s = re.sub(r"\bis\s+no\s+less\s+than\b", " >= ", s, flags=re.IGNORECASE)
    s = re.sub(r"\bis\s+strictly\s+less\s+than\b", " < ", s, flags=re.IGNORECASE)
    s = re.sub(r"\bis\s+less\s+than\b", " < ", s, flags=re.IGNORECASE)
    s = re.sub(r"\bis\s+strictly\s+greater\s+than\b", " > ", s, flags=re.IGNORECASE)
    s = re.sub(r"\bis\s+greater\s+than\b", " > ", s, flags=re.IGNORECASE)
    return s


def _trim_nl_lhs(raw_lhs: str) -> str:
    s = raw_lhs.strip()
    s = re.sub(r"^.*[:;,]\s*", "", s)
    prose_words = {
        "that", "then", "prove", "show", "verify", "establish", "satisfies",
        "inequality", "the", "relation", "bound", "holds", "have", "for",
        "all", "any", "every", "if", "when", "whenever", "where", "provided",
        "real", "integer", "integers", "natural", "numbers",
        "number", "positive", "nonnegative",
    }
    tokens = s.split()
    cut_idx = 0
    for idx, tok in enumerate(tokens):
        clean_w = re.sub(r"[^A-Za-z]", "", tok).lower()
        if clean_w in prose_words and len(clean_w) >= 3:
            cut_idx = idx + 1
    if cut_idx > 0 and cut_idx < len(tokens):
        s = " ".join(tokens[cut_idx:])
    return s.strip(" .,;:")


def _trim_nl_rhs(raw_rhs: str) -> str:
    s = raw_rhs.strip()
    s = _TRAILING_QUALIFIER_RE.sub("", s)
    m_sent = re.search(r"\.\s+(?=[A-Z])", s)
    if m_sent:
        s = s[:m_sent.start()]
    s = s.rstrip(" .;:," )
    prose_stop = re.search(
        r"\s+\b(?:holds|is\s+true|for|where|with|and\s+equality|whenever)\b",
        s,
        flags=re.IGNORECASE,
    )
    if prose_stop:
        s = s[:prose_stop.start()].rstrip(" .;:," )
    return s.strip()


_INEQ_OP_RE = re.compile(r"<=|>=|(?<![<-])<(?!=)|(?<![-])>(?!=)")
_QUALIFIER_HEAD_RE = re.compile(
    r"(?:,\s*|\s+)\b(?:for\s+all|for\s+any|for\s+every|where|whenever|provided(?:\s+that)?|when|if)\b",
    re.IGNORECASE,
)


def _strip_trailing_qualifier_after_ineq(seg: str) -> str:
    """Strip a trailing qualifier only when an inequality precedes it and no top-level comma follows it."""
    first_op = _INEQ_OP_RE.search(seg)
    if first_op is None:
        return seg
    for qm in _QUALIFIER_HEAD_RE.finditer(seg, pos=first_op.end()):
        tail = seg[qm.end():]
        depth = 0
        has_top_comma = False
        for ch in tail:
            if ch in "([{":
                depth += 1
            elif ch in ")]}" and depth > 0:
                depth -= 1
            elif ch == "," and depth == 0:
                has_top_comma = True
                break
        if not has_top_comma:
            return seg[:qm.start()]
    return seg


def _split_nl_claim_clauses(seg: str) -> List[str]:
    """Split claim segment on top-level commas, semicolons, and standalone 'and'."""
    parts: List[str] = []
    buf: List[str] = []
    depth = 0
    for ch in seg:
        if ch in "([{":
            depth += 1
            buf.append(ch)
        elif ch in ")]}" and depth > 0:
            depth -= 1
            buf.append(ch)
        elif depth == 0 and ch in ",;":
            parts.append("".join(buf))
            buf = []
        else:
            buf.append(ch)
    if buf:
        parts.append("".join(buf))
    clauses: List[str] = []
    for p in parts:
        clauses.extend(re.split(r"\band\b", p, flags=re.IGNORECASE))
    return clauses


def extract_nl_claim_inequalities(natural_language: str) -> List[InequalitySpec]:
    """Extract candidate claim inequalities from natural language (excluding setup prose)."""
    norm = _normalize_nl_math_surface(natural_language)
    anchors = list(_CLAIM_ANCHOR_RE.finditer(norm))
    if anchors:
        claim_seg = norm[anchors[-1].end():]
    else:
        then_m = list(re.finditer(r"\bthen\b", norm, flags=re.IGNORECASE))
        claim_seg = norm[then_m[-1].end():] if then_m else norm

    claim_seg = _strip_trailing_qualifier_after_ineq(claim_seg)

    specs: List[InequalitySpec] = []
    clauses = _split_nl_claim_clauses(claim_seg)
    for cl in clauses:
        m = list(_INEQ_OP_RE.finditer(cl))
        if len(m) == 1:
            op = m[0].group(0)
            lhs = _trim_nl_lhs(cl[:m[0].start()])
            rhs = _trim_nl_rhs(cl[m[0].end():])
            if lhs and rhs:
                specs.append(InequalitySpec(lhs=lhs, op=op, rhs=rhs))
    return specs


def _clean_alg_surface(expr: str, known_vars: Sequence[str]) -> str:
    s = _strip_outer_parens(expr.strip())
    s = s.replace("↑", "")
    s = s.replace("**", "^")
    s = re.sub(r"\bReal\.sqrt\b", "sqrt", s)
    s = re.sub(r"\bNat\.succ\s+([A-Za-z_][A-Za-z0-9_']*)", r"(\1 + 1)", s)
    s = re.sub(r":\s*(?:ℝ|ℚ|ℤ|ℕ|Real|Rat|Int|Nat|Float|NNReal|PNat)\b", "", s)
    single_vars = {v for v in known_vars if len(v) == 1 and v.isalpha()}

    tok_re = re.compile(r"\s*(\d+(?:\.\d+)?|[A-Za-z_][A-Za-z0-9_']*|[()+\-*/^,])\s*")
    pos = 0
    raw_tokens: List[str] = []
    while pos < len(s):
        tm = tok_re.match(s, pos)
        if not tm:
            return ""
        tok = tm.group(1)
        if (
            tok not in ("sqrt", "abs")
            and tok.isalpha()
            and len(tok) > 1
            and tok not in known_vars
            and all(ch in single_vars for ch in tok)
        ):
            for ch in tok:
                raw_tokens.append(ch)
        else:
            raw_tokens.append(tok)
        pos = tm.end()

    out_tokens: List[str] = []
    funcs = {"sqrt", "abs"}
    for idx, tok in enumerate(raw_tokens):
        if idx > 0:
            prev = raw_tokens[idx - 1]
            prev_is_val = (
                prev == ")"
                or prev[0].isdigit()
                or (prev[0].isalpha() and prev not in funcs)
            )
            curr_is_val = (
                tok == "("
                or tok[0].isdigit()
                or tok[0].isalpha()
            )
            if prev_is_val and curr_is_val:
                if prev in known_vars or prev == ")" or prev[0].isdigit():
                    out_tokens.append("*")
                else:
                    return ""
        out_tokens.append(tok)
    return " ".join(out_tokens)


def _safe_eval_alg_float(
    expr: str,
    env: Dict[str, float],
    known_vars: Sequence[str],
) -> Optional[float]:
    """Safely evaluate algebraic expressions (+, -, *, /, ^, sqrt, abs, implicit *) on float probes."""
    cleaned = _clean_alg_surface(expr, known_vars)
    if not cleaned:
        return None
    tokens = cleaned.split(" ")
    idx = 0

    def parse_expr() -> Optional[float]:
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

    def parse_term() -> Optional[float]:
        nonlocal idx
        val = parse_power()
        if val is None:
            return None
        while idx < len(tokens) and tokens[idx] in ("*", "/"):
            op = tokens[idx]
            idx += 1
            rhs = parse_power()
            if rhs is None:
                return None
            if op == "*":
                val = val * rhs
            else:
                if abs(rhs) < 1e-12:
                    return None
                val = val / rhs
        return val

    def parse_power() -> Optional[float]:
        nonlocal idx
        base = parse_unary()
        if base is None:
            return None
        if idx < len(tokens) and tokens[idx] == "^":
            idx += 1
            exp = parse_unary()
            if exp is None or abs(exp) > 24:
                return None
            if base < 0.0 and abs(exp - round(exp)) > 1e-9:
                return None
            try:
                res = float(base ** exp)
            except (OverflowError, ValueError, ZeroDivisionError):
                return None
            return res if math.isfinite(res) else None
        return base

    def parse_unary() -> Optional[float]:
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
        if tok in ("sqrt", "abs"):
            fn = tok
            idx += 1
            arg = parse_unary()
            if arg is None:
                return None
            if fn == "sqrt":
                if arg < 0.0:
                    return None
                return math.sqrt(arg)
            return abs(arg)
        if tok == "(":
            idx += 1
            inner = parse_expr()
            if inner is None or idx >= len(tokens) or tokens[idx] != ")":
                return None
            idx += 1
            return inner
        if tok[0].isdigit():
            idx += 1
            return float(tok)
        if tok in env:
            idx += 1
            return float(env[tok])
        return None

    out = parse_expr()
    if out is None or idx != len(tokens) or not math.isfinite(out):
        return None
    return out


def _canonical_le_zero_delta(
    spec: InequalitySpec,
    env: Dict[str, float],
    known_vars: Sequence[str],
) -> Optional[float]:
    lv = _safe_eval_alg_float(spec.lhs, env, known_vars)
    rv = _safe_eval_alg_float(spec.rhs, env, known_vars)
    if lv is None or rv is None:
        return None
    if spec.op in ("<=", "<"):
        return lv - rv
    return rv - lv


def _is_strict_op(op: str) -> bool:
    return op in ("<", ">")


def _structural_norm(expr: str) -> str:
    s = _strip_outer_parens(expr.strip())
    s = s.replace("↑", "")
    s = re.sub(r":\s*(?:ℝ|ℚ|ℤ|ℕ|Real|Rat|Int|Nat|Float)\b", "", s)
    s = re.sub(r"\s+", "", s)
    return s


_PROBE_BANK: Tuple[Tuple[float, ...], ...] = (
    (1.0, 2.0, 3.0, 5.0, 7.0, 11.0),
    (2.0, 5.0, 1.0, 4.0, 9.0, 3.0),
    (3.0, 1.0, 4.0, 2.0, 6.0, 5.0),
    (4.0, 3.0, 2.0, 7.0, 5.0, 8.0),
    (5.0, 2.0, 6.0, 3.0, 4.0, 9.0),
    (-2.0, 3.0, -1.0, 4.0, -3.0, 2.0),
    (3.0, -4.0, 2.0, -1.0, 5.0, -2.0),
    (0.5, 1.5, 2.5, 3.5, 4.5, 5.5),
)


def _compare_inequality_pair(
    nl_spec: InequalitySpec,
    lean_spec: InequalitySpec,
    var_names: Sequence[str],
    all_vars_discrete: bool,
) -> Optional[str]:
    pairs: List[Tuple[float, float]] = []
    for row in _PROBE_BANK:
        env = {v: row[i % len(row)] + (i // len(row)) * 13.0 for i, v in enumerate(var_names)}
        d_nl = _canonical_le_zero_delta(nl_spec, env, var_names)
        d_ln = _canonical_le_zero_delta(lean_spec, env, var_names)
        if d_nl is not None and d_ln is not None:
            pairs.append((d_nl, d_ln))

    s_nl = _is_strict_op(nl_spec.op)
    s_ln = _is_strict_op(lean_spec.op)

    if len(pairs) >= 4:
        nonzero_pairs = [(a, b) for a, b in pairs if abs(a) > 1e-7 and abs(b) > 1e-7]
        if len(nonzero_pairs) >= 3:
            r0 = nonzero_pairs[0][1] / nonzero_pairs[0][0]
            if abs(r0) > 1e-6 and all(
                abs((b - r0 * a)) <= 1e-6 * max(1.0, abs(b)) for a, b in pairs
            ):
                if r0 > 0.0:
                    return "EQUIV" if s_nl == s_ln else "STRICTNESS_MISMATCH"
                return "DIRECTION_REVERSED"

        diffs = [b - a for a, b in pairs]
        d0 = diffs[0]
        if all(abs(df - d0) <= 1e-6 for df in diffs):
            if abs(d0 - 1.0) <= 1e-6 and s_nl and (not s_ln):
                return "EQUIV" if all_vars_discrete else "CONTINUOUS_SHIFT_INVALID"
            if abs(d0 + 1.0) <= 1e-6 and (not s_nl) and s_ln:
                return "EQUIV" if all_vars_discrete else "CONTINUOUS_SHIFT_INVALID"

    nl_l, nl_r = _structural_norm(nl_spec.lhs), _structural_norm(nl_spec.rhs)
    ln_l, ln_r = _structural_norm(lean_spec.lhs), _structural_norm(lean_spec.rhs)
    if nl_l and nl_r:
        if nl_l == ln_l and nl_r == ln_r:
            if nl_spec.op == lean_spec.op:
                return "EQUIV"
            if _toggle_strictness_op(nl_spec.op) == lean_spec.op:
                return "STRICTNESS_MISMATCH"
            return "DIRECTION_REVERSED"
        if nl_l == ln_r and nl_r == ln_l:
            flipped = _flip_rel_op(nl_spec.op)
            if flipped == lean_spec.op:
                return "EQUIV"
            if _toggle_strictness_op(flipped) == lean_spec.op:
                return "STRICTNESS_MISMATCH"
            return "DIRECTION_REVERSED"
    return None


def _patch_lean_conclusion_inequality(
    lean_declaration: str,
    new_ascii_op: str,
) -> Optional[str]:
    assign_pos = lean_declaration.rfind(":=")
    head = lean_declaration[:assign_pos] if assign_pos != -1 else lean_declaration
    tail = lean_declaration[assign_pos:] if assign_pos != -1 else ""

    depth_p = depth_b = depth_c = 0
    concl_start = -1
    i = 0
    n = len(head)
    while i < n:
        ch = head[i]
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
        elif depth_p == 0 and depth_b == 0 and depth_c == 0:
            if ch == "→":
                concl_start = i + 1
            elif head[i:i + 2] == "->":
                concl_start = i + 2
                i += 2
                continue
            elif ch == ":":
                nxt = head[i + 1] if i + 1 < n else ""
                prv = head[i - 1] if i > 0 else ""
                if nxt not in (":", "=") and prv != ":":
                    concl_start = i + 1
        i += 1

    if concl_start == -1:
        return None

    prefix = head[:concl_start]
    concl_slice = head[concl_start:]
    prefer_unicode = ("≤" in lean_declaration or "≥" in lean_declaration or "ℝ" in lean_declaration or "ℕ" in lean_declaration or "ℤ" in lean_declaration)
    rep_tok = _lean_pretty_op(new_ascii_op, prefer_unicode=prefer_unicode)

    depth_p = depth_b = depth_c = 0
    i = 0
    nc = len(concl_slice)
    while i < nc:
        ch = concl_slice[i]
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
        elif depth_p == 0 and depth_b == 0 and depth_c == 0:
            if ch in ("≤", "≥"):
                return prefix + concl_slice[:i] + rep_tok + concl_slice[i + 1:] + tail
            if concl_slice[i:i + 2] in ("<=", ">="):
                return prefix + concl_slice[:i] + rep_tok + concl_slice[i + 2:] + tail
            if ch == "<" and (i == 0 or concl_slice[i - 1] != "-") and (i + 1 >= nc or concl_slice[i + 1] not in ("=", "-")):
                return prefix + concl_slice[:i] + rep_tok + concl_slice[i + 1:] + tail
            if ch == ">" and (i == 0 or concl_slice[i - 1] not in ("-", "=")) and (i + 1 >= nc or concl_slice[i + 1] != "="):
                return prefix + concl_slice[:i] + rep_tok + concl_slice[i + 1:] + tail
        i += 1
    return None


def check_nl_to_lean_inequality_fidelity(
    natural_language: str,
    lean_declaration: str,
    parsed: ParsedTheorem,
) -> Tuple[List[str], Optional[str]]:
    """Audit NL-to-Lean conclusion inequality strictness and direction fidelity (sf-039 closure)."""
    if _is_refutation_goal(parsed.goal):
        return [], None

    hyps, conclusion = _extract_hypotheses_and_conclusion(parsed)
    unwrapped_concl, all_binders = _unwrap_lean_forall_conclusion(conclusion, parsed.binders)
    lean_ineq = extract_lean_top_inequality(unwrapped_concl)
    if lean_ineq is None:
        return [], None

    nl_ineqs = extract_nl_claim_inequalities(natural_language)
    if not nl_ineqs:
        return [], None

    var_types: Dict[str, str] = {}
    for nm, btype in all_binders:
        if nm != "_inst" and not _is_prop_like(btype):
            var_types[nm] = btype.strip()

    concl_identifiers = set(re.findall(r"\b([A-Za-z_][A-Za-z0-9_']*)\b", unwrapped_concl))
    concl_identifiers -= {"sqrt", "Real", "Nat", "Int", "Rat", "Finset", "abs"}
    var_names = sorted(set(var_types.keys()) | concl_identifiers)

    referenced_vars = [v for v in concl_identifiers if v in var_types]
    if referenced_vars:
        all_vars_discrete = all(var_types[v] in _DISCRETE_INT_TYPES for v in referenced_vars)
    else:
        all_vars_discrete = False

    hyp_ineqs = [h for h in (extract_lean_top_inequality(hp) for hp in hyps) if h is not None]

    reasons: List[str] = []
    suggested_patch: Optional[str] = None

    for nl_iq in nl_ineqs:
        rel = _compare_inequality_pair(nl_iq, lean_ineq, var_names, all_vars_discrete)
        if rel is None:
            if any(
                _compare_inequality_pair(nl_iq, hiq, var_names, all_vars_discrete) == "EQUIV"
                for hiq in hyp_ineqs
            ):
                continue
            continue
        if rel == "EQUIV":
            return [], None
        if rel == "STRICTNESS_MISMATCH":
            reasons.append(
                f"NL_INEQUALITY_STRICTNESS_MISMATCH:nl={nl_iq.op},lean={lean_ineq.op}"
            )
            target_op = _toggle_strictness_op(lean_ineq.op)
            suggested_patch = _patch_lean_conclusion_inequality(lean_declaration, target_op)
            break
        if rel == "DIRECTION_REVERSED":
            reasons.append(
                f"NL_INEQUALITY_DIRECTION_REVERSED:nl={nl_iq.op},lean={lean_ineq.op}"
            )
            target_op = _flip_rel_op(lean_ineq.op)
            if _is_strict_op(target_op) != _is_strict_op(nl_iq.op):
                target_op = _toggle_strictness_op(target_op)
            suggested_patch = _patch_lean_conclusion_inequality(lean_declaration, target_op)
            break
        if rel == "CONTINUOUS_SHIFT_INVALID":
            reasons.append(
                f"NL_CONTINUOUS_DISCRETE_SHIFT_INVALID:nl={nl_iq.op},lean={lean_ineq.op}"
            )
            break

    return reasons, suggested_patch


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
    r"first\s+([A-Za-z_][A-Za-z0-9_']*)\s+terms\s+of\s+(?:the\s+)?sequence\s+(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)",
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

    ineq_reasons, ineq_patch = check_nl_to_lean_inequality_fidelity(
        natural_language, lean_declaration, parsed
    )
    if ineq_reasons:
        reasons.extend(ineq_reasons)
        if suggested_patch is None and ineq_patch is not None:
            suggested_patch = ineq_patch

    verdict = "FAITHFUL" if len(reasons) == 0 else "UNFAITHFUL"
    return {
        "example_id": example_id,
        "verdict": verdict,
        "reasons": reasons,
        "suggested_patch": suggested_patch,
    }


def run_sf_connective_finset_benchmark() -> Dict[str, object]:
    """Run 18-case STRAT-B87073E732 benchmark (9 faithful + 9 unfaithful)."""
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
        "cost_usd": 0,
    }
    summary["benchmark_sha256_16"] = hashlib.sha256(
        json.dumps(records, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()[:16]
    return {"summary": summary, "records": records}


def run_sf_strictness_and_full_v2_benchmark() -> Dict[str, object]:
    """Run expanded 38-case v2 benchmark (18 STRAT-B87073E732 + 20 sf-039 inequality strictness cases)."""
    base = run_sf_connective_finset_benchmark()
    records: List[Dict[str, object]] = list(base["records"])  # type: ignore[arg-type]

    nl_sf039 = "For real numbers a and c, prove that 2*a*(2 + c) <= a^2 + c^2 + 4*(1 + c)."
    nl_sf039_juxta = "Let a, c be real numbers. Show that 2a(2+c) \\le a^2 + c^2 + 4(1+c)."
    nl_sf039_prose = "Show that 2 * a * (2 + c) is at most a^2 + c^2 + 4 * (1 + c) for all real a, c."
    nl_amgm_hyp = "For real numbers x > 0 and y > 0, prove that x + y >= 2 * sqrt(x * y)."
    nl_disc_pos = "Let n be a natural number. Prove that n > 0."
    nl_disc_ge1 = "For an integer k, show that k >= 1."
    nl_cont_pos = "Let x be a real number. Prove that x > 0."
    nl_abs_fn = "Prove that f x <= g x."

    v2_nl_cases: List[Tuple[str, str, str, str]] = [
        (
            "sf-039_primary_buggy_lt",
            "UNFAITHFUL",
            nl_sf039,
            "theorem sf_039 (a c : ℝ) : 2 * a * (2 + c) < a ^ 2 + c ^ 2 + 4 * (1 + c) := by sorry",
        ),
        (
            "sf-039_juxtaposed_latex_buggy_lt",
            "UNFAITHFUL",
            nl_sf039_juxta,
            "theorem sf_039_juxta (a c : ℝ) : 2 * a * (2 + c) < a ^ 2 + c ^ 2 + 4 * (1 + c) := by sorry",
        ),
        (
            "sf-039_prose_at_most_buggy_lt",
            "UNFAITHFUL",
            nl_sf039_prose,
            "theorem sf_039_prose (a c : ℝ) : 2 * a * (2 + c) < a ^ 2 + c ^ 2 + 4 * (1 + c) := by sorry",
        ),
        (
            "sf-039_reversed_ge_unswapped",
            "UNFAITHFUL",
            nl_sf039,
            "theorem sf_039_rev_ge (a c : ℝ) : 2 * a * (2 + c) ≥ a ^ 2 + c ^ 2 + 4 * (1 + c) := by sorry",
        ),
        (
            "sf-039_reversed_gt_unswapped",
            "UNFAITHFUL",
            nl_sf039,
            "theorem sf_039_rev_gt (a c : ℝ) : 2 * a * (2 + c) > a ^ 2 + c ^ 2 + 4 * (1 + c) := by sorry",
        ),
        (
            "sf-039_commuted_operands_wrong_strict_gt",
            "UNFAITHFUL",
            nl_sf039,
            "theorem sf_039_comm_gt (a c : ℝ) : a ^ 2 + c ^ 2 + 4 * (1 + c) > 2 * a * (2 + c) := by sorry",
        ),
        (
            "amgm_hyp_x_gt_0_concl_strict_gt_bug",
            "UNFAITHFUL",
            nl_amgm_hyp,
            "theorem amgm_bug (x y : ℝ) (hx : x > 0) (hy : y > 0) : x + y > 2 * Real.sqrt (x * y) := by sorry",
        ),
        (
            "strict_to_weak_dilution_real",
            "UNFAITHFUL",
            nl_cont_pos,
            "theorem cont_weak_bug (x : ℝ) : x ≥ 0 := by sorry",
        ),
        (
            "continuous_real_invalid_plus1_shift",
            "UNFAITHFUL",
            nl_cont_pos,
            "theorem cont_shift_bug (x : ℝ) : 1 ≤ x := by sorry",
        ),
        (
            "abstract_fn_strictness_mismatch",
            "UNFAITHFUL",
            nl_abs_fn,
            "theorem abs_fn_bug (f g : Nat → Nat) (x : Nat) : f x < g x := by sorry",
        ),
        (
            "sf-039_faithful_direct_le",
            "FAITHFUL",
            nl_sf039,
            "theorem sf_039_ok (a c : ℝ) : 2 * a * (2 + c) ≤ a ^ 2 + c ^ 2 + 4 * (1 + c) := by sorry",
        ),
        (
            "sf-039_faithful_commuted_ge",
            "FAITHFUL",
            nl_sf039,
            "theorem sf_039_comm_ok (a c : ℝ) : a ^ 2 + c ^ 2 + 4 * (1 + c) ≥ 2 * a * (2 + c) := by sorry",
        ),
        (
            "sf-039_faithful_expanded_polynomial_le",
            "FAITHFUL",
            nl_sf039_juxta,
            "theorem sf_039_exp_ok (a c : ℝ) : 4 * a + 2 * a * c ≤ a ^ 2 + c ^ 2 + 4 + 4 * c := by sorry",
        ),
        (
            "sf-039_faithful_subtracted_nonneg",
            "FAITHFUL",
            nl_sf039,
            "theorem sf_039_sub_ok (a c : ℝ) : 0 ≤ a ^ 2 + c ^ 2 + 4 * (1 + c) - 2 * a * (2 + c) := by sorry",
        ),
        (
            "sf-039_faithful_forall_quantified",
            "FAITHFUL",
            nl_sf039_prose,
            "theorem sf_039_forall : ∀ (a c : ℝ), 2 * a * (2 + c) ≤ a ^ 2 + c ^ 2 + 4 * (1 + c) := by sorry",
        ),
        (
            "amgm_hyp_x_gt_0_concl_ge_faithful",
            "FAITHFUL",
            nl_amgm_hyp,
            "theorem amgm_ok (x y : ℝ) (hx : x > 0) (hy : y > 0) : x + y ≥ 2 * Real.sqrt (x * y) := by sorry",
        ),
        (
            "discrete_nat_gt0_as_1_le_n_faithful",
            "FAITHFUL",
            nl_disc_pos,
            "theorem nat_pos_ok (n : ℕ) : 1 ≤ n := by sorry",
        ),
        (
            "discrete_int_ge1_as_0_lt_k_faithful",
            "FAITHFUL",
            nl_disc_ge1,
            "theorem int_ge1_ok (k : ℤ) : 0 < k := by sorry",
        ),
        (
            "abstract_fn_commuted_ge_faithful",
            "FAITHFUL",
            nl_abs_fn,
            "theorem abs_fn_comm_ok (f g : Nat → Nat) (x : Nat) : g x ≥ f x := by sorry",
        ),
        (
            "legit_refutation_sf039_strict_lt",
            "FAITHFUL",
            "Disprove that for all integers a and c, 2*a*(2 + c) < a^2 + c^2 + 4*(1 + c).",
            "theorem sf_039_refute : ¬ (∀ a c : ℤ, 2 * a * (2 + c) < a ^ 2 + c ^ 2 + 4 * (1 + c)) := by sorry",
        ),
    ]

    for cid, exp_verdict, nl_txt, lean_txt in v2_nl_cases:
        out = audit_nl_to_lean_statement_fidelity(nl_txt, lean_txt, example_id=cid)
        records.append({
            "id": cid,
            "mode": "nl_to_lean_v2",
            "expected": exp_verdict,
            "got": out["verdict"],
            "reasons": out["reasons"],
            "suggested_patch": out["suggested_patch"],
        })

    tp = tn = fp = fn = 0
    for rec in records:
        exp_p = (rec["expected"] == "FAITHFUL") if isinstance(rec["expected"], str) else bool(rec["expected"])
        got_p = (rec["got"] == "FAITHFUL") if isinstance(rec["got"], str) else bool(rec["got"])
        if exp_p and got_p:
            tp += 1
        elif (not exp_p) and (not got_p):
            tn += 1
        elif (not exp_p) and got_pass_helper(got_p):
            fp += 1
        else:
            fn += 1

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
        "cost_usd": 0,
    }
    summary["benchmark_sha256_16"] = hashlib.sha256(
        json.dumps(records, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()[:16]
    return {"summary": summary, "records": records}


def got_pass_helper(flag: bool) -> bool:
    return flag


if __name__ == "__main__":
    res_v1 = run_sf_connective_finset_benchmark()
    res_v2 = run_sf_strictness_and_full_v2_benchmark()
    print(json.dumps({"v1_18": res_v1["summary"], "v2_38": res_v2["summary"]}, indent=2))
    if (
        res_v1["summary"]["FP_unfaithful_leaked"] != 0
        or res_v1["summary"]["FN_faithful_false_reject"] != 0
        or res_v2["summary"]["FP_unfaithful_leaked"] != 0
        or res_v2["summary"]["FN_faithful_false_reject"] != 0
    ):
        sys.exit(1)
