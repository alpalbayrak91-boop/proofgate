#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate Gate 3.5 Showcase: ShadowBench SA-Pass Semantic Alignment,
Inv/Sqrt/Pred Junk-Value Guards, Complex-Safe Ring Contracts, Tactic-Mode
(obtain/rcases/intro) Shadowing, Bidirectional If-Then-Else Local Guards,
Unary-Negation Octagon + Finite-Domain Exhaustion + N-Var Diophantine GCD &
Scaled-Inequality Solver, and DivAlgo Variadic-Max/Abs/Pow E-Graph Vendi VS_2.

Synthesizes 4 verified 2026 arXiv sources:
  1. ShadowBench / SA-Pass (arXiv:2608.29270v1, Aug 29 2026):
     Lean-checkable shadow-theorem semantic alignment (98.8% expert agreement
     vs 17.8% compile rate and 80.6% BEq+ across 178 research-level problems).
  2. DivAlgo (arXiv:2610.19157, Oct 13 2026):
     Algorithmic diversity evaluation via Vendi Score across 24 LLMs (31% of
     human diversity under uncontrolled sampling; motivates canonical equivalence).
  3. Surface Sensitivity in Lean 4 Autoformalization (arXiv:2604.23135v2,
     May 17 2026): separates compile-boundary hygiene from semantic equivalence.
  4. Spokes (arXiv:2606.15216v1, Jun 13 2026):
     Joint quality-diversity Vendi optimization (+1.5 DCLM, +1.4 FineWeb).

Closes all 16 live red-team defects (G34-D01..G34-D16) proven on
vitrin/proofgate_g34_counterfactual_ssup_ring_vendi.py.
Zero external dependencies; strictly 0 ASCII-36 bytes (KURAL-3).
"""
from __future__ import annotations

import ast
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
import hashlib
import json
import math
import pathlib
import random
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

MODULE_VERSION = "3.5.0"

TAINT_CLEAN = 0
TAINT_CONDITIONAL = 1
TAINT_JUNK_VALUE = 2
TAINT_VACUOUS = 3
TAINT_KERNEL_ESCAPE = 4

_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*\Z")
_INT_LIT_RE = re.compile(r"^-?\d+\Z")
_NAT_TYPES = frozenset({"Nat", "\u2115"})
_INT_TYPES = frozenset({"Int", "\u2124"})
_REAL_TYPES = frozenset({"Real", "\u211d"})
_COMPLEX_TYPES = frozenset({"Complex", "\u2102"})
_DISCRETE_TYPES = _NAT_TYPES | _INT_TYPES

_KERNEL_ESCAPE_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("PG-G35-KERNEL-SORRY", re.compile(r"\b(?:sorry|admit)\b")),
    ("PG-G35-KERNEL-AXIOM", re.compile(r"(?m)^\s*axiom\b")),
    ("PG-G35-KERNEL-TRUST", re.compile(r"\b(?:native_decide|bv_decide|debug\.skipKernelTC|Lean\.trustCompiler|lcProof)\b")),
    ("PG-G35-KERNEL-EXTERN", re.compile(r"@\[\s*(?:extern|implemented_by)\b")),
    ("PG-G35-KERNEL-UNSAFE", re.compile(r"(?m)^\s*(?:unsafe|implemented_by)\b")),
)

_LEAN_RESERVED = frozenset({
    "theorem", "lemma", "def", "example", "private", "protected", "instance", "structure",
    "class", "inductive", "abbrev", "by", "fun", "let", "have", "in", "if", "then", "else",
    "match", "with", "forall", "exists", "Prop", "Type", "Sort", "Nat", "Int", "Real", "Complex",
    "Set", "List", "Option", "Array", "True", "False", "Not", "And", "Or", "rfl", "omega", "simp",
    "linarith", "positivity", "field_simp", "norm_num", "intro", "rintro", "obtain", "rcases",
    "exact", "apply", "cases", "induction", "split", "unfold", "rw", "decide", "trivial",
    "exfalso", "refine", "rename_i", "push_cast", "constructor", "Summable", "NeZero",
    "Nonempty", "BddBelow", "BddAbove", "Polynomial", "tsum", "sInf", "csInf", "sSup", "csSup",
    "where", "do", "return",
})

_WL_BOILERPLATE = frozenset({"FN", "RET", "DB", "C", "int", "A:FN", "A:RET", "A:DB", "A:C", "A:int"})


def lattice_join(a: int, b: int) -> int:
    if not isinstance(a, int) or isinstance(a, bool) or not isinstance(b, int) or isinstance(b, bool):
        return TAINT_KERNEL_ESCAPE
    if a < 0 or a > 4 or b < 0 or b > 4:
        return TAINT_KERNEL_ESCAPE
    return a if a >= b else b


def strip_lean_comments_and_strings(src: str) -> str:
    out: List[str] = []
    i, n = 0, len(src)
    block_depth, in_line, in_str = 0, False, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", " "))
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _find_matching_delim(s: str, open_idx: int) -> int:
    pairs = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
    opener = s[open_idx]
    closer = pairs.get(opener)
    if not closer:
        return len(s)
    depth = 0
    for j in range(open_idx, len(s)):
        if s[j] == opener:
            depth += 1
        elif s[j] == closer:
            depth -= 1
            if depth == 0:
                return j
    return len(s)


def _enclosing_scope_end_indent_aware(s: str, pos: int) -> int:
    stack: List[Tuple[str, int]] = []
    pairs = {")": "(", "]": "[", "}": "{"}
    for idx in range(pos):
        ch = s[idx]
        if ch in "([{":
            stack.append((ch, idx))
        elif ch in ")]}" and stack and stack[-1][0] == pairs[ch]:
            stack.pop()
    delim_end = _find_matching_delim(s, stack[-1][1]) if stack else len(s)
    line_start = s.rfind("\n", 0, pos) + 1
    line_end = s.find("\n", pos)
    if line_end == -1:
        line_end = len(s)
    prefix_on_line = s[line_start:pos]
    if re.search(r":=\s*by\s+\Z", prefix_on_line) or re.search(r"\bhave\b[^\n]*:=\s*by\b", prefix_on_line):
        return min(delim_end, line_end)
    cur_indent = 0
    while line_start + cur_indent < pos and s[line_start + cur_indent] in " \t":
        cur_indent += 1
    if cur_indent > 0:
        cursor = s.find("\n", pos)
        while cursor != -1 and cursor < delim_end:
            nxt_start = cursor + 1
            nxt_end = s.find("\n", nxt_start)
            if nxt_end == -1:
                nxt_end = len(s)
            line_txt = s[nxt_start:nxt_end]
            stripped = line_txt.lstrip(" \t")
            if stripped:
                ind = len(line_txt) - len(stripped)
                if ind < cur_indent or (stripped.startswith("\u00b7") and ind <= cur_indent):
                    return min(delim_end, nxt_start)
            cursor = s.find("\n", nxt_start)
    return delim_end


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        if _find_matching_delim(s, 0) == len(s) - 1:
            s = s[1:-1].strip()
        else:
            break
    return re.sub(r"\s+", " ", s).strip()


def _unwrap_lean_ascription(expr: str) -> str:
    s = _strip_outer_parens(expr)
    depth = 0
    colon_idx = -1
    for i, ch in enumerate(s):
        if ch in "([{\u27e8":
            depth += 1
        elif ch in ")]}\u27e9":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and (i + 1 >= len(s) or s[i + 1] != "=") and (i == 0 or s[i - 1] != ":"):
            colon_idx = i
            break
    if colon_idx != -1:
        s = _strip_outer_parens(s[:colon_idx])
    out: List[str] = []
    i, n = 0, len(s)
    while i < n:
        if s[i] == "(":
            close_i = _find_matching_delim(s, i)
            inner = s[i + 1 : close_i]
            m_cast = re.match(r"^\s*([A-Za-z_][A-Za-z0-9_']*|\d+)\s*:\s*(?:Nat|Int|Real|Complex|\u2115|\u2124|\u211d|\u2102)\s*\Z", inner)
            if m_cast:
                out.append(m_cast.group(1))
                i = close_i + 1
                continue
        out.append(s[i])
        i += 1
    return _strip_outer_parens("".join(out))


def _split_depth0(expr: str, seps: Tuple[str, ...]) -> List[str]:
    parts: List[str] = []
    depth = 0
    buf: List[str] = []
    i, n = 0, len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{\u27e8":
            depth += 1
            buf.append(ch)
            i += 1
            continue
        if ch in ")]}\u27e9":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
            continue
        if depth == 0:
            hit = next((sep for sep in seps if expr.startswith(sep, i)), None)
            if hit is not None:
                chunk = "".join(buf).strip()
                if chunk:
                    parts.append(chunk)
                buf = []
                i += len(hit)
                continue
        buf.append(ch)
        i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _extract_header_and_body(decl_src: str) -> Tuple[str, str]:
    m = re.search(r":=\s*(?:by\b)?", decl_src)
    if not m:
        return decl_src, ""
    return decl_src[: m.start()], decl_src[m.end() :]


def _unwrap_leading_foralls(ret_type: str, types: Dict[str, str]) -> str:
    s = _strip_outer_parens(ret_type)
    for _ in range(8):
        m = re.match(r"^(?:\u2200|forall\b)\s*([^,]+?),\s*(.+)\Z", s, flags=re.DOTALL)
        if not m:
            break
        binder_part, rest = m.group(1).strip(), m.group(2).strip()
        if "(" in binder_part or "{" in binder_part:
            for bm in re.finditer(r"[({]([^)}]+)[)}]", binder_part):
                inner = bm.group(1).strip()
                if ":" in inner:
                    lp, rp = inner.split(":", 1)
                    for tok in lp.strip().split():
                        if _IDENT_RE.match(tok):
                            types[tok] = rp.strip()
        elif ":" in binder_part:
            lp, rp = binder_part.split(":", 1)
            for tok in lp.strip().split():
                if _IDENT_RE.match(tok):
                    types[tok] = rp.strip()
        s = _strip_outer_parens(rest)
    return s


def _parse_header_structure(header: str) -> Tuple[Dict[str, str], List[str], str]:
    m_decl = re.search(r"\b(?:theorem|lemma|def|example)\s+[A-Za-z_][A-Za-z0-9_.']*", header)
    sig = header[m_decl.end() :] if m_decl else header
    types: Dict[str, str] = {}
    hyps: List[str] = []
    i, n = 0, len(sig)
    pairs = {"(": ")", "{": "}", "[": "]"}
    ret_type = ""
    while i < n:
        while i < n and sig[i].isspace():
            i += 1
        if i >= n:
            break
        ch = sig[i]
        if ch == ":":
            ret_type = sig[i + 1 :].strip()
            break
        if ch in pairs:
            close_i = _find_matching_delim(sig, i)
            inner = sig[i + 1 : close_i].strip()
            if ":" in inner:
                lhs, rhs = inner.split(":", 1)
                typ = rhs.strip()
                lhs_toks = [t for t in lhs.strip().split() if _IDENT_RE.match(t)]
                is_prop_hyp = any(op in typ for op in (
                    "<", ">", "=", "\u2264", "\u2265", "\u2260", "!=", "\u2227", "\u2228",
                    "\u2192", "->", "\u00ac", "Summable", "NeZero", "False", "Nonempty",
                    "BddBelow", "BddAbove",
                ))
                if not is_prop_hyp and lhs_toks:
                    for tok in lhs_toks:
                        types[tok] = typ
                else:
                    hyps.append(typ)
            elif inner:
                hyps.append(inner)
            i = close_i + 1
            continue
        i += 1
    ret_unwrapped = _unwrap_leading_foralls(ret_type, types) if ret_type else ""
    goal = ret_unwrapped
    if ret_unwrapped:
        arrows = _split_depth0(ret_unwrapped, ("\u2192", "->"))
        if len(arrows) > 1:
            for prem in arrows[:-1]:
                prem_c = _strip_outer_parens(prem)
                if ":" in prem_c and not any(op in prem_c.split(":", 1)[0] for op in ("<", ">", "=", "\u2264", "\u2265", "\u2260")):
                    lp, rp = prem_c.split(":", 1)
                    rp_s = rp.strip()
                    if not any(op in rp_s for op in ("<", ">", "=", "\u2264", "\u2265", "\u2260", "\u2227", "\u2228", "\u00ac", "Nonempty", "BddBelow", "BddAbove", "Summable")):
                        for tok in lp.strip().split():
                            if _IDENT_RE.match(tok):
                                types[tok] = rp_s
                        continue
                    hyps.append(rp_s)
                else:
                    hyps.append(prem_c)
            goal = arrows[-1].strip()
    return types, hyps, goal


def _normalize_negated_eq_atom(atom: str) -> str:
    s = _strip_outer_parens(atom)
    arrows = _split_depth0(s, ("\u2192", "->"))
    if len(arrows) == 2 and _strip_outer_parens(arrows[1]) == "False":
        inner = _strip_outer_parens(arrows[0])
        m = re.match(r"^([A-Za-z0-9_']+)\s*=\s*(-?[A-Za-z0-9_']+)\Z", inner)
        if m:
            return f"{m.group(1)} != {m.group(2)}"
    m_not = re.match(r"^(?:\u00ac|Not\b)\s*(.+)\Z", s)
    if m_not:
        inner = _strip_outer_parens(m_not.group(1))
        m = re.match(r"^([A-Za-z0-9_']+)\s*=\s*(-?[A-Za-z0-9_']+)\Z", inner)
        if m:
            return f"{m.group(1)} != {m.group(2)}"
    return s


def _is_polarity_positive_atom(atom: str) -> bool:
    s = _normalize_negated_eq_atom(atom)
    if not s:
        return False
    if s.startswith("\u00ac") or re.match(r"^Not\b", s):
        return False
    if len(_split_depth0(s, ("\u2228", "\\/"))) > 1:
        return False
    if len(_split_depth0(s, ("\u2192", "->", "\u2194", "<->"))) > 1:
        return False
    return True


def _flatten_positive_conjuncts(hyps: Sequence[str]) -> List[str]:
    out: List[str] = []
    for h in hyps:
        s = _strip_outer_parens(h)
        for p in _split_depth0(s, ("\u2227", "/\\")):
            pc = _strip_outer_parens(p)
            if pc:
                out.append(pc)
    return out


_OCT_NEG_VAR_OP_CONST = re.compile(r"^-\s*([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z")
_OCT_CONST_OP_NEG_VAR = re.compile(r"^(-?\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
_OCT_SUM_OP_CONST = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\+\s*([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z")
_OCT_CONST_OP_SUM = re.compile(r"^(-?\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\s*\+\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
_OCT_SUB_OP_CONST = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z")
_OCT_CONST_OP_SUB = re.compile(r"^(-?\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
_DBM_VAR_PLUS_K_OP_VAR = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
_DBM_VAR_OP_VAR_PLUS_K = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\Z")
_DBM_VAR_PLUS_K_OP_CONST = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z")
_DBM_CONST_OP_VAR_PLUS_K = re.compile(r"^(-?\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\Z")
_DBM_VAR_OP_CONST = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z")
_DBM_CONST_OP_VAR = re.compile(r"^(-?\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
_DBM_VAR_OP_VAR = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
_DBM_NEQ_VC = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:\u2260|!=)\s*(-?\d+)\Z")
_DBM_NEQ_CV = re.compile(r"^(-?\d+)\s*(?:\u2260|!=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
_DBM_NEQ_VV = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:\u2260|!=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
_SCALED_LHS_INEQ = re.compile(r"^(-?\d+)\s*\*\s*([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z")
_SCALED_RHS_INEQ = re.compile(r"^(-?\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\s*\*\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
_SCALED_VC_EQ = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\*\s*(-?\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z")
_SCALED_C_VC_EQ = re.compile(r"^(-?\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\s*\*\s*(-?\d+)\Z")


def dioph_nvar_gcd_unsat(coeffs: Sequence[int], rhs: int) -> bool:
    """N-variable linear Diophantine GCD infeasibility test: gcd(a_1..a_k) does not divide rhs."""
    g = 0
    for c in coeffs:
        g = math.gcd(g, abs(int(c)))
    return (rhs != 0) if g == 0 else ((rhs % g) != 0)


def _parse_linear_dioph_eq(atom: str) -> Optional[Tuple[List[Tuple[int, str]], int]]:
    """Parse arbitrary N-variable linear equation sum(a_i * x_i) = rhs (closes G34-D09)."""
    if "=" not in atom or any(op in atom for op in ("<", ">", "!=", "\u2260", "\u2264", "\u2265")):
        return None
    parts = atom.split("=")
    if len(parts) != 2:
        return None
    lhs_s, rhs_s = parts[0].strip(), parts[1].strip()
    if _INT_LIT_RE.match(rhs_s):
        expr_s, const_val = lhs_s, int(rhs_s)
    elif _INT_LIT_RE.match(lhs_s):
        expr_s, const_val = rhs_s, int(lhs_s)
    else:
        return None
    norm = expr_s.replace(" ", "")
    if not norm:
        return None
    if norm[0] not in "+-":
        norm = "+" + norm
    tokens = re.findall(r"[+-][^+-]+", norm)
    if "".join(tokens) != norm or len(tokens) < 2:
        return None
    terms: List[Tuple[int, str]] = []
    for tok in tokens:
        sgn = 1 if tok[0] == "+" else -1
        body = tok[1:]
        m_cv = re.match(r"^(\d+)\*([A-Za-z_][A-Za-z0-9_']*)\Z", body)
        m_vc = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\*(\d+)\Z", body)
        if m_cv:
            terms.append((sgn * int(m_cv.group(1)), m_cv.group(2)))
        elif m_vc:
            terms.append((sgn * int(m_vc.group(2)), m_vc.group(1)))
        elif _IDENT_RE.match(body):
            terms.append((sgn, body))
        else:
            return None
    return terms, const_val


def _ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def _solve_octagon_g35(atoms: Sequence[str], types: Mapping[str, str], depth: int = 0) -> Dict[str, Any]:
    if depth > 4:
        return {"unsat": None, "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
    ZERO = "__ZERO__"
    nodes: Set[str] = {ZERO}
    edges: List[Tuple[str, str, int, int]] = []
    neq_vc: List[Tuple[str, int, str]] = []
    neq_vv: List[Tuple[str, str, str]] = []
    var_set: Set[str] = set(types.keys())

    def pos_n(v: str) -> str:
        return f"+{v}"

    def neg_n(v: str) -> str:
        return f"-{v}"

    def dual(nd: str) -> str:
        if nd == ZERO:
            return ZERO
        return f"-{nd[1:]}" if nd.startswith("+") else f"+{nd[1:]}"

    def is_discrete(var: str) -> bool:
        return types.get(var, "") in _DISCRETE_TYPES

    def add_oct_edge(u: str, w: str, c: int, strict: bool, discrete: bool) -> None:
        du, dw = dual(u), dual(w)
        nodes.update((u, w, du, dw))
        wt = (c - 1, 0) if (strict and discrete) else (c, -1 if strict else 0)
        edges.append((w, u, wt[0], wt[1]))
        edges.append((du, dw, wt[0], wt[1]))

    def add_var_le_const(v: str, c: int, strict: bool) -> None:
        var_set.add(v)
        add_oct_edge(pos_n(v), ZERO, c, strict, is_discrete(v))

    def add_var_ge_const(v: str, c: int, strict: bool) -> None:
        var_set.add(v)
        add_oct_edge(ZERO, pos_n(v), -c, strict, is_discrete(v))

    def add_diff_le(a: str, b: str, c: int, strict: bool) -> None:
        var_set.update((a, b))
        add_oct_edge(pos_n(a), pos_n(b), c, strict, is_discrete(a) or is_discrete(b))

    def add_sum_le(a: str, b: str, c: int, strict: bool) -> None:
        var_set.update((a, b))
        add_oct_edge(pos_n(a), neg_n(b), c, strict, is_discrete(a) or is_discrete(b))

    def add_sum_ge(a: str, b: str, c: int, strict: bool) -> None:
        var_set.update((a, b))
        add_oct_edge(neg_n(a), pos_n(b), -c, strict, is_discrete(a) or is_discrete(b))

    def _add_scaled_discrete(a_c: int, v: str, op: str, rhs_c: int, raw_atom: str) -> Optional[str]:
        var_set.add(v)
        if not is_discrete(v):
            return None
        if a_c < 0:
            a_c, rhs_c = -a_c, -rhs_c
            flip = {"<": ">", "<=": ">=", "\u2264": "\u2265", ">": "<", ">=": "<=", "\u2265": "\u2264", "=": "="}
            op = flip[op]
        if a_c == 0:
            ok = (0 < rhs_c if op == "<" else 0 <= rhs_c if op in ("<=", "\u2264") else 0 > rhs_c if op == ">" else 0 >= rhs_c if op in (">=", "\u2265") else 0 == rhs_c)
            return None if ok else f"SCALED_ZERO_UNSAT({raw_atom})"
        if op == "=":
            if rhs_c % a_c != 0:
                return f"DIOPH_PARITY_UNSAT({raw_atom})"
            q = rhs_c // a_c
            add_var_le_const(v, q, False)
            add_var_ge_const(v, q, False)
            return None
        if op == "<":
            add_var_le_const(v, (rhs_c - 1) // a_c, False)
        elif op in ("<=", "\u2264"):
            add_var_le_const(v, rhs_c // a_c, False)
        elif op == ">":
            add_var_ge_const(v, _ceil_div(rhs_c + 1, a_c), False)
        elif op in (">=", "\u2265"):
            add_var_ge_const(v, _ceil_div(rhs_c, a_c), False)
        return None

    for v, typ in types.items():
        if typ in _NAT_TYPES:
            add_var_ge_const(v, 0, False)

    for raw_atom in _flatten_positive_conjuncts(atoms):
        atom = _normalize_negated_eq_atom(raw_atom)
        if not atom:
            continue
        if atom == "False":
            return {"unsat": "DIRECT_FALSE_HYP", "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
        disj = _split_depth0(atom, ("\u2228", "\\/"))
        if len(disj) > 1:
            wits: List[str] = []
            all_unsat = True
            for br in disj:
                sub = _solve_octagon_g35([br], types, depth + 1)
                if sub["unsat"] is None:
                    all_unsat = False
                    break
                wits.append(sub["unsat"])
            if all_unsat and wits:
                return {"unsat": f"ALL_DISJ_UNSAT({'|'.join(wits)})", "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
            continue
        if not _is_polarity_positive_atom(atom):
            continue

        # Unary negation: -x op c  <=>  x flip(op) -c (closes G34-D07)
        m_nvc_neg = _OCT_NEG_VAR_OP_CONST.match(atom)
        if m_nvc_neg:
            v, op, cs = m_nvc_neg.groups()
            val = -int(cs)
            if op == "<": add_var_ge_const(v, val, True)
            elif op in ("<=", "\u2264"): add_var_ge_const(v, val, False)
            elif op == ">": add_var_le_const(v, val, True)
            elif op in (">=", "\u2265"): add_var_le_const(v, val, False)
            elif op == "=":
                add_var_le_const(v, val, False)
                add_var_ge_const(v, val, False)
            continue
        m_cnv_neg = _OCT_CONST_OP_NEG_VAR.match(atom)
        if m_cnv_neg:
            cs, op, v = m_cnv_neg.groups()
            val = -int(cs)
            if op == "<": add_var_le_const(v, val, True)
            elif op in ("<=", "\u2264"): add_var_le_const(v, val, False)
            elif op == ">": add_var_ge_const(v, val, True)
            elif op in (">=", "\u2265"): add_var_ge_const(v, val, False)
            elif op == "=":
                add_var_le_const(v, val, False)
                add_var_ge_const(v, val, False)
            continue

        # N-variable linear Diophantine GCD check (closes G34-D09)
        nvar = _parse_linear_dioph_eq(atom)
        if nvar is not None:
            terms, rhs_c = nvar
            if all(is_discrete(v) for _, v in terms):
                if dioph_nvar_gcd_unsat([c for c, _ in terms], rhs_c):
                    return {"unsat": f"DIOPH_NVAR_GCD_UNSAT({atom})", "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
            # Also fall through for 2-var +/-1 sum/diff octagon encoding if applicable

        # Scaled 1-var Diophantine equalities & inequalities (closes G34-D10)
        m_sl = _SCALED_LHS_INEQ.match(atom)
        if m_sl:
            err = _add_scaled_discrete(int(m_sl.group(1)), m_sl.group(2), m_sl.group(3), int(m_sl.group(4)), atom)
            if err: return {"unsat": err, "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
            continue
        m_sr = _SCALED_RHS_INEQ.match(atom)
        if m_sr:
            flip = {"<": ">", "<=": ">=", "\u2264": "\u2265", ">": "<", ">=": "<=", "\u2265": "\u2264", "=": "="}
            err = _add_scaled_discrete(int(m_sr.group(3)), m_sr.group(4), flip[m_sr.group(2)], int(m_sr.group(1)), atom)
            if err: return {"unsat": err, "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
            continue
        m_svc = _SCALED_VC_EQ.match(atom)
        if m_svc:
            err = _add_scaled_discrete(int(m_svc.group(2)), m_svc.group(1), m_svc.group(3), int(m_svc.group(4)), atom)
            if err: return {"unsat": err, "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
            continue
        m_scvc = _SCALED_C_VC_EQ.match(atom)
        if m_scvc:
            flip = {"<": ">", "<=": ">=", "\u2264": "\u2265", ">": "<", ">=": "<=", "\u2265": "\u2264", "=": "="}
            err = _add_scaled_discrete(int(m_scvc.group(4)), m_scvc.group(3), flip[m_scvc.group(2)], int(m_scvc.group(1)), atom)
            if err: return {"unsat": err, "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
            continue

        m_subc = _OCT_SUB_OP_CONST.match(atom)
        if m_subc:
            a, b, op, cs = m_subc.groups()
            c_val = int(cs)
            if op == "<": add_diff_le(a, b, c_val, True)
            elif op in ("<=", "\u2264"): add_diff_le(a, b, c_val, False)
            elif op == ">": add_diff_le(b, a, -c_val, True)
            elif op in (">=", "\u2265"): add_diff_le(b, a, -c_val, False)
            elif op == "=":
                add_diff_le(a, b, c_val, False)
                add_diff_le(b, a, -c_val, False)
            continue
        m_csub = _OCT_CONST_OP_SUB.match(atom)
        if m_csub:
            cs, op, a, b = m_csub.groups()
            c_val = int(cs)
            if op == "<": add_diff_le(b, a, -c_val, True)
            elif op in ("<=", "\u2264"): add_diff_le(b, a, -c_val, False)
            elif op == ">": add_diff_le(a, b, c_val, True)
            elif op in (">=", "\u2265"): add_diff_le(a, b, c_val, False)
            elif op == "=":
                add_diff_le(a, b, c_val, False)
                add_diff_le(b, a, -c_val, False)
            continue
        m_sc = _OCT_SUM_OP_CONST.match(atom)
        if m_sc:
            a, b, op, cs = m_sc.groups()
            c_val = int(cs)
            if op == "<": add_sum_le(a, b, c_val, True)
            elif op in ("<=", "\u2264"): add_sum_le(a, b, c_val, False)
            elif op == ">": add_sum_ge(a, b, c_val, True)
            elif op in (">=", "\u2265"): add_sum_ge(a, b, c_val, False)
            elif op == "=":
                add_sum_le(a, b, c_val, False)
                add_sum_ge(a, b, c_val, False)
            continue
        m_cs = _OCT_CONST_OP_SUM.match(atom)
        if m_cs:
            cs, op, a, b = m_cs.groups()
            c_val = int(cs)
            if op == "<": add_sum_ge(a, b, c_val, True)
            elif op in ("<=", "\u2264"): add_sum_ge(a, b, c_val, False)
            elif op == ">": add_sum_le(a, b, c_val, True)
            elif op in (">=", "\u2265"): add_sum_le(a, b, c_val, False)
            elif op == "=":
                add_sum_le(a, b, c_val, False)
                add_sum_ge(a, b, c_val, False)
            continue
        m_nvc = _DBM_NEQ_VC.match(atom)
        if m_nvc:
            v, k_val = m_nvc.group(1), int(m_nvc.group(2))
            var_set.add(v)
            nodes.update((pos_n(v), neg_n(v)))
            neq_vc.append((v, k_val, atom))
            if k_val == 0 and types.get(v) in _NAT_TYPES:
                add_var_ge_const(v, 1, False)
            continue
        m_ncv = _DBM_NEQ_CV.match(atom)
        if m_ncv:
            k_val, v = int(m_ncv.group(1)), m_ncv.group(2)
            var_set.add(v)
            nodes.update((pos_n(v), neg_n(v)))
            neq_vc.append((v, k_val, atom))
            if k_val == 0 and types.get(v) in _NAT_TYPES:
                add_var_ge_const(v, 1, False)
            continue
        m_nvv = _DBM_NEQ_VV.match(atom)
        if m_nvv:
            a, b = m_nvv.group(1), m_nvv.group(2)
            if a == b:
                return {"unsat": f"SELF_NEQ({atom})", "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
            var_set.update((a, b))
            nodes.update((pos_n(a), neg_n(a), pos_n(b), neg_n(b)))
            neq_vv.append((a, b, atom))
            continue
        m_vpkv = _DBM_VAR_PLUS_K_OP_VAR.match(atom)
        if m_vpkv:
            a, sgn, ks, op, b = m_vpkv.groups()
            k = int(ks) if sgn == "+" else -int(ks)
            if op == "<": add_diff_le(a, b, -k, True)
            elif op in ("<=", "\u2264"): add_diff_le(a, b, -k, False)
            elif op == ">": add_diff_le(b, a, k, True)
            elif op in (">=", "\u2265"): add_diff_le(b, a, k, False)
            elif op == "=":
                add_diff_le(a, b, -k, False)
                add_diff_le(b, a, k, False)
            continue
        m_vovpk = _DBM_VAR_OP_VAR_PLUS_K.match(atom)
        if m_vovpk:
            a, op, b, sgn, ks = m_vovpk.groups()
            k = int(ks) if sgn == "+" else -int(ks)
            if op == "<": add_diff_le(a, b, k, True)
            elif op in ("<=", "\u2264"): add_diff_le(a, b, k, False)
            elif op == ">": add_diff_le(b, a, -k, True)
            elif op in (">=", "\u2265"): add_diff_le(b, a, -k, False)
            elif op == "=":
                add_diff_le(a, b, k, False)
                add_diff_le(b, a, -k, False)
            continue
        m_vpkc = _DBM_VAR_PLUS_K_OP_CONST.match(atom)
        if m_vpkc:
            a, sgn, ks, op, cs = m_vpkc.groups()
            k = int(ks) if sgn == "+" else -int(ks)
            rhs = int(cs) - k
            if op == "<": add_var_le_const(a, rhs, True)
            elif op in ("<=", "\u2264"): add_var_le_const(a, rhs, False)
            elif op == ">": add_var_ge_const(a, rhs, True)
            elif op in (">=", "\u2265"): add_var_ge_const(a, rhs, False)
            elif op == "=":
                add_var_le_const(a, rhs, False)
                add_var_ge_const(a, rhs, False)
            continue
        m_cvpk = _DBM_CONST_OP_VAR_PLUS_K.match(atom)
        if m_cvpk:
            cs, op, a, sgn, ks = m_cvpk.groups()
            k = int(ks) if sgn == "+" else -int(ks)
            rhs = int(cs) - k
            if op == "<": add_var_ge_const(a, rhs, True)
            elif op in ("<=", "\u2264"): add_var_ge_const(a, rhs, False)
            elif op == ">": add_var_le_const(a, rhs, True)
            elif op in (">=", "\u2265"): add_var_le_const(a, rhs, False)
            elif op == "=":
                add_var_le_const(a, rhs, False)
                add_var_ge_const(a, rhs, False)
            continue
        m_vc = _DBM_VAR_OP_CONST.match(atom)
        if m_vc:
            v, op, cs = m_vc.groups()
            val = int(cs)
            if op == "<": add_var_le_const(v, val, True)
            elif op in ("<=", "\u2264"): add_var_le_const(v, val, False)
            elif op == ">": add_var_ge_const(v, val, True)
            elif op in (">=", "\u2265"): add_var_ge_const(v, val, False)
            elif op == "=":
                add_var_le_const(v, val, False)
                add_var_ge_const(v, val, False)
            continue
        m_cv = _DBM_CONST_OP_VAR.match(atom)
        if m_cv:
            cs, op, v = m_cv.groups()
            val = int(cs)
            if op == "<": add_var_ge_const(v, val, True)
            elif op in ("<=", "\u2264"): add_var_ge_const(v, val, False)
            elif op == ">": add_var_le_const(v, val, True)
            elif op in (">=", "\u2265"): add_var_le_const(v, val, False)
            elif op == "=":
                add_var_le_const(v, val, False)
                add_var_ge_const(v, val, False)
            continue
        m_vv = _DBM_VAR_OP_VAR.match(atom)
        if m_vv:
            a, op, b = m_vv.groups()
            if op == "<": add_diff_le(a, b, 0, True)
            elif op in ("<=", "\u2264"): add_diff_le(a, b, 0, False)
            elif op == ">": add_diff_le(b, a, 0, True)
            elif op in (">=", "\u2265"): add_diff_le(b, a, 0, False)
            elif op == "=":
                add_diff_le(a, b, 0, False)
                add_diff_le(b, a, 0, False)
            continue

    node_list = sorted(nodes)
    idx_of = {u: i for i, u in enumerate(node_list)}
    m_n = len(node_list)
    INF = (10**12, 0)
    apsp: List[List[Tuple[int, int]]] = [[(0, 0) if i == j else INF for j in range(m_n)] for i in range(m_n)]
    for u, v, c, st in edges:
        iu, iv = idx_of[u], idx_of[v]
        if (c, st) < apsp[iu][iv]:
            apsp[iu][iv] = (c, st)

    def _floyd() -> None:
        for k in range(m_n):
            for i in range(m_n):
                if apsp[i][k] == INF:
                    continue
                dik = apsp[i][k]
                for j in range(m_n):
                    if apsp[k][j] == INF:
                        continue
                    cand = (dik[0] + apsp[k][j][0], dik[1] + apsp[k][j][1])
                    if cand < apsp[i][j]:
                        apsp[i][j] = cand

    _floyd()
    tightened = False
    iz = idx_of[ZERO]
    for v in sorted(var_set):
        if is_discrete(v) and pos_n(v) in idx_of and neg_n(v) in idx_of:
            ip, ineg = idx_of[pos_n(v)], idx_of[neg_n(v)]
            if apsp[ineg][ip] != INF and apsp[ineg][ip][1] == 0:
                ub = apsp[ineg][ip][0] // 2
                if (ub, 0) < apsp[iz][ip]:
                    apsp[iz][ip] = (ub, 0)
                    apsp[ineg][iz] = (ub, 0)
                    tightened = True
            if apsp[ip][ineg] != INF and apsp[ip][ineg][1] == 0:
                nlb = apsp[ip][ineg][0] // 2
                if (nlb, 0) < apsp[ip][iz]:
                    apsp[ip][iz] = (nlb, 0)
                    apsp[iz][ineg] = (nlb, 0)
                    tightened = True
    if tightened:
        _floyd()

    for i in range(m_n):
        if apsp[i][i] < (0, 0):
            return {"unsat": f"OCT_NEG_CYCLE(node={node_list[i]},w={apsp[i][i]})", "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}

    # Finite-domain exhaustion for discrete variables (closes G34-D08)
    excluded_by_var: Dict[str, Set[int]] = defaultdict(set)
    for v, k_val, why in neq_vc:
        excluded_by_var[v].add(k_val)
        ip = idx_of[pos_n(v)]
        if apsp[iz][ip] == (k_val, 0) and apsp[ip][iz] == (-k_val, 0):
            return {"unsat": f"OCT_EQ_NEQ_UNSAT({v}={k_val},via={why})", "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
    for v, excl in excluded_by_var.items():
        if is_discrete(v) and pos_n(v) in idx_of:
            ip = idx_of[pos_n(v)]
            if apsp[iz][ip] != INF and apsp[ip][iz] != INF:
                ub = apsp[iz][ip][0] - (1 if apsp[iz][ip][1] < 0 else 0)
                lb = -apsp[ip][iz][0] + (1 if apsp[ip][iz][1] < 0 else 0)
                if 0 <= ub - lb <= 64 and all(pt in excl for pt in range(lb, ub + 1)):
                    return {"unsat": f"OCT_FINITE_DOMAIN_EXHAUST({v} in [{lb}..{ub}])", "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}

    for a, b, why in neq_vv:
        ia, ib = idx_of[pos_n(a)], idx_of[pos_n(b)]
        if apsp[ia][ib] == (0, 0) and apsp[ib][ia] == (0, 0):
            return {"unsat": f"OCT_EQ_NEQ_UNSAT({a}={b},via={why})", "lower_bounds": {}, "pos_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}

    lower_bounds: Dict[str, int] = {}
    pos_vars: Set[str] = set()
    nonneg_vars: Set[str] = set()
    ordered_pairs: Set[str] = set()
    for v in var_set:
        if pos_n(v) in idx_of:
            ip = idx_of[pos_n(v)]
            w_lb = apsp[ip][iz]
            if w_lb != INF:
                lb_val = -w_lb[0]
                strict_lb = w_lb[1] < 0
                lower_bounds[v] = lb_val
                if lb_val >= 0:
                    nonneg_vars.add(v)
                if lb_val >= 1 or (lb_val == 0 and strict_lb):
                    pos_vars.add(v)
                    nonneg_vars.add(v)
    for a in var_set:
        if pos_n(a) not in idx_of:
            continue
        ia = idx_of[pos_n(a)]
        for b in var_set:
            if a == b or pos_n(b) not in idx_of:
                continue
            ib = idx_of[pos_n(b)]
            if apsp[ia][ib] <= (0, 0):
                ordered_pairs.add(f"{a}-{b}")
    return {
        "unsat": None,
        "lower_bounds": lower_bounds,
        "pos_vars": pos_vars,
        "nonneg_vars": nonneg_vars,
        "ordered_pairs": ordered_pairs,
    }


def _extract_guards_g35(hyps: Sequence[str], types: Mapping[str, str], oct_res: Mapping[str, Any]) -> Tuple[Dict[str, Set[str]], Dict[str, int]]:
    guards: Dict[str, Set[str]] = defaultdict(set)
    lower_bounds: Dict[str, int] = dict(oct_res.get("lower_bounds", {}))
    for v in oct_res.get("nonneg_vars", set()):
        guards[v].add("NONNEG")
    for v in oct_res.get("pos_vars", set()):
        guards[v].update({"NONZERO", "POS", "NONNEG"})
    for pair in oct_res.get("ordered_pairs", set()):
        guards[pair].add("NAT_SUB_OK")
    for v, typ in types.items():
        if typ in _NAT_TYPES:
            guards[v].add("NONNEG")
            lower_bounds[v] = max(lower_bounds.get(v, 0), 0)
    for raw_atom in _flatten_positive_conjuncts(hyps):
        atom = _normalize_negated_eq_atom(raw_atom)
        if not _is_polarity_positive_atom(atom):
            continue
        s = _strip_outer_parens(atom)
        for pat in (r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:\u2260|!=)\s*0\Z", r"^0\s*(?:\u2260|!=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", r"^NeZero\s+([A-Za-z_][A-Za-z0-9_']*)\Z"):
            m = re.match(pat, s)
            if m:
                guards[m.group(1)].add("NONZERO")
                if types.get(m.group(1)) in _NAT_TYPES:
                    guards[m.group(1)].update({"POS", "NONNEG"})
                    lower_bounds[m.group(1)] = max(lower_bounds.get(m.group(1), 0), 1)
        m_sum = re.match(r"^Summable\s+([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_sum:
            guards[m_sum.group(1)].add("SUMMABLE")
        m_sum_lam = re.match(r"^Summable\s*\(\s*(?:fun|\u03bb)\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::[^=]+)?=>\s*(.+)\)\Z", s)
        if m_sum_lam:
            bvar, lbody = m_sum_lam.group(1), m_sum_lam.group(2).strip()
            guards["LAM:" + " ".join(lbody.split())].add("SUMMABLE")
            m_eta = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s+" + re.escape(bvar) + r"\Z", lbody)
            if m_eta:
                guards[m_eta.group(1)].add("SUMMABLE")
        for pat, tag in (
            (r"^(?:Set\.)?Nonempty\s+([A-Za-z_][A-Za-z0-9_']*)\Z", "NONEMPTY"),
            (r"^([A-Za-z_][A-Za-z0-9_']*)\.Nonempty\Z", "NONEMPTY"),
            (r"^BddBelow\s+([A-Za-z_][A-Za-z0-9_']*)\Z", "BDD_BELOW"),
            (r"^([A-Za-z_][A-Za-z0-9_']*)\.BddBelow\Z", "BDD_BELOW"),
            (r"^BddAbove\s+([A-Za-z_][A-Za-z0-9_']*)\Z", "BDD_ABOVE"),
            (r"^([A-Za-z_][A-Za-z0-9_']*)\.BddAbove\Z", "BDD_ABOVE"),
        ):
            m = re.match(pat, s)
            if m:
                guards[m.group(1)].add(tag)
    return guards, lower_bounds


def _collect_scoped_shadows_and_branch_guards_g35(
    clean: str,
    tracked_vars: Set[str],
) -> Tuple[Dict[str, List[Tuple[int, int]]], Dict[str, List[Tuple[int, int]]], Dict[str, Dict[str, List[Tuple[int, int]]]]]:
    """Collect scoped shadows (incl. obtain/rcases/intro, closing G34-D06) and bidirectional if-then-else local guards (closing G34-D11..D13)."""
    spans: Dict[str, List[Tuple[int, int]]] = defaultdict(list)
    pos_let_spans: Dict[str, List[Tuple[int, int]]] = defaultdict(list)
    local_guards: Dict[str, Dict[str, List[Tuple[int, int]]]] = {
        "NAT_SUB_OK": defaultdict(list),
        "NONZERO": defaultdict(list),
        "POS": defaultdict(list),
        "NONNEG": defaultdict(list),
    }

    for m in re.finditer(r"\b(?:fun|\u03bb)\s+([^=\n]+?)=\s*>", clean):
        end_scope = _enclosing_scope_end_indent_aware(clean, m.start())
        cleaned = re.sub(r":[^)\]}]+", " ", m.group(1))
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", cleaned):
            if tok in tracked_vars:
                spans[tok].append((m.end(), end_scope))

    for m in re.finditer(r"(?:\bforall\b|\bexists\b|\u2200|\u2203)\s+([^,\n]+?),", clean):
        end_scope = _enclosing_scope_end_indent_aware(clean, m.start())
        cleaned = re.sub(r":[^)\]},]+", " ", m.group(1))
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", cleaned):
            if tok in tracked_vars:
                spans[tok].append((m.end(), end_scope))

    # Tactic binders: obtain <x, ...>, rcases ... with <x, ...>, intro/rintro x (closes G34-D06)
    for m in re.finditer(r"\bobtain\s+(\u27e8[^\u27e9\n]+\u27e9|\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*)", clean):
        end_scope = _enclosing_scope_end_indent_aware(clean, m.start())
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", m.group(1)):
            if tok in tracked_vars:
                spans[tok].append((m.end(), end_scope))
    for m in re.finditer(r"\brcases\b[^\n]*?\bwith\s+(\u27e8[^\u27e9\n]+\u27e9|\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*)", clean):
        end_scope = _enclosing_scope_end_indent_aware(clean, m.start())
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", m.group(1)):
            if tok in tracked_vars:
                spans[tok].append((m.end(), end_scope))
    for m in re.finditer(r"\b(?:intro|rintro)\s+([^;\n]+)", clean):
        end_scope = _enclosing_scope_end_indent_aware(clean, m.start())
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", m.group(1)):
            if tok in tracked_vars:
                spans[tok].append((m.end(), end_scope))

    for m in re.finditer(r"\b(let|have)\s+(\([^()\n]+\)|\u27e8[^\u27e9\n]+\u27e9|[A-Za-z_][A-Za-z0-9_']*)\s*(?::([^:=\n]+))?\s*:=\s*([^;\n]+)", clean):
        kw, lhs_raw = m.group(1), m.group(2).strip()
        typ_ann = (m.group(3) or "").strip()
        rhs_raw = _strip_outer_parens(m.group(4))
        end_scope = _enclosing_scope_end_indent_aware(clean, m.start())
        if kw == "have" and typ_ann:
            t_clean = _strip_outer_parens(typ_ann)
            m_le = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:<=|\u2264|<)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", t_clean)
            if m_le:
                local_guards["NAT_SUB_OK"][f"{m_le.group(2)}-{m_le.group(1)}"].append((m.end(), end_scope))
            m_ge = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265|>)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", t_clean)
            if m_ge:
                local_guards["NAT_SUB_OK"][f"{m_ge.group(1)}-{m_ge.group(2)}"].append((m.end(), end_scope))
        if _IDENT_RE.match(lhs_raw):
            rhs_val = _unwrap_lean_ascription(rhs_raw)
            if _INT_LIT_RE.match(rhs_val) and int(rhs_val) > 0:
                pos_let_spans[lhs_raw].append((m.end(), end_scope))
                continue
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", lhs_raw):
            if tok in tracked_vars:
                spans[tok].append((m.end(), end_scope))

    for m in re.finditer(r"\|\s*([^|=\n]+?)=>", clean):
        end_scope = _enclosing_scope_end_indent_aware(clean, m.start())
        pat_txt = re.sub(r":[^)\]},]+", " ", m.group(1))
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", pat_txt):
            if tok in tracked_vars:
                spans[tok].append((m.end(), end_scope))

    # Bidirectional if-then-else local guards (closes G34-D11, D12, D13)
    for m in re.finditer(r"\bif\s+(?:[A-Za-z_][A-Za-z0-9_']*\s*:\s*)?([^\n]+?)\s+then\s+([^\n]+?)(?:\s+else\s+([^\n)=;]+)|(?=\n|\Z))", clean):
        cond = _strip_outer_parens(m.group(1))
        t_lo, t_hi = m.start(2), m.end(2)
        e_span = (m.start(3), m.end(3)) if m.group(3) is not None else None
        m_ge = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265|>)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        if m_ge:
            a, b = m_ge.group(1), m_ge.group(2)
            local_guards["NAT_SUB_OK"][f"{a}-{b}"].append((t_lo, t_hi))
            if e_span:
                local_guards["NAT_SUB_OK"][f"{b}-{a}"].append(e_span)
        m_le = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:<=|\u2264|<)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        if m_le:
            a, b = m_le.group(1), m_le.group(2)
            local_guards["NAT_SUB_OK"][f"{b}-{a}"].append((t_lo, t_hi))
            if e_span:
                local_guards["NAT_SUB_OK"][f"{a}-{b}"].append(e_span)
        m_ne1 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:\u2260|!=)\s*0\Z", cond)
        m_ne2 = re.match(r"^0\s*(?:\u2260|!=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        if m_ne1 or m_ne2:
            v = (m_ne1 or m_ne2).group(1)
            local_guards["NONZERO"][v].append((t_lo, t_hi))
        m_eq1 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*=\s*0\Z", cond)
        m_eq2 = re.match(r"^0\s*=\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        if (m_eq1 or m_eq2) and e_span:
            v = (m_eq1 or m_eq2).group(1)
            local_guards["NONZERO"][v].append(e_span)
        m_pos1 = re.match(r"^0\s*<\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        m_pos2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*>\s*0\Z", cond)
        if m_pos1 or m_pos2:
            v = (m_pos1 or m_pos2).group(1)
            local_guards["POS"][v].append((t_lo, t_hi))
            local_guards["NONZERO"][v].append((t_lo, t_hi))
            local_guards["NONNEG"][v].append((t_lo, t_hi))
        m_nn1 = re.match(r"^0\s*(?:<=|\u2264)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        m_nn2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265)\s*0\Z", cond)
        if m_nn1 or m_nn2:
            v = (m_nn1 or m_nn2).group(1)
            local_guards["NONNEG"][v].append((t_lo, t_hi))
    return spans, pos_let_spans, local_guards


def _is_algebraic_zero_or_nonpos_expr(expr: str) -> Optional[str]:
    e = _unwrap_lean_ascription(expr)
    if _INT_LIT_RE.match(e) and int(e) <= 0:
        return f"const_nonpos({e})"
    m_sub = re.match(r"^([A-Za-z_][A-Za-z0-9_']*|\d+)\s*-\s*([A-Za-z_][A-Za-z0-9_']*|\d+)\Z", e)
    if m_sub and m_sub.group(1) == m_sub.group(2):
        return f"self_cancel({m_sub.group(1)}-{m_sub.group(2)})"
    if re.search(r"\*\s*0\b|\b0\s*\*", e):
        return f"mul_zero({e})"
    return None


def _is_complex_var(v: str, types: Mapping[str, str]) -> bool:
    return types.get(v, "").strip() in _COMPLEX_TYPES


def _is_provably_nonneg_contract(
    expr: str,
    types: Mapping[str, str],
    guards: Mapping[str, Set[str]],
    is_shadowed_fn: Any,
    is_pos_let_fn: Any,
    has_local_guard_fn: Any,
    pos: int,
    depth: int = 0,
) -> bool:
    if depth > 4:
        return False
    e = _unwrap_lean_ascription(expr)
    if _INT_LIT_RE.match(e) and int(e) >= 0:
        return True
    # Real.exp _ is strictly positive (hence nonneg); closes G34-D14
    if re.match(r"^Real\.exp\b", e):
        return True
    # |x| or abs x is always >= 0 (closes G34-D15)
    if (e.startswith("|") and e.endswith("|") and len(e) >= 3) or re.match(r"^(?:abs|Real\.sqrt)\b", e):
        return True
    if _IDENT_RE.match(e):
        if _is_complex_var(e, types):
            return False
        if is_pos_let_fn(e, pos) or has_local_guard_fn("NONNEG", e, pos):
            return True
        if ("NONNEG" in guards.get(e, set()) or types.get(e) in _NAT_TYPES) and not is_shadowed_fn(e, pos):
            return True
        return False
    # Even power x ^ (2k) is nonneg ONLY for non-Complex variables (closes G34-D05 & G34-D15)
    m_evpow = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\^\s*(\d+)\Z", e)
    if m_evpow and int(m_evpow.group(2)) >= 2 and int(m_evpow.group(2)) % 2 == 0:
        return not _is_complex_var(m_evpow.group(1), types)
    m_mulsq = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\*\s*([A-Za-z_][A-Za-z0-9_']*)\Z", e)
    if m_mulsq and m_mulsq.group(1) == m_mulsq.group(2):
        return not _is_complex_var(m_mulsq.group(1), types)
    add_parts = _split_depth0(e, ("+",))
    if len(add_parts) > 1:
        return all(_is_provably_nonneg_contract(p, types, guards, is_shadowed_fn, is_pos_let_fn, has_local_guard_fn, pos, depth + 1) for p in add_parts)
    mul_parts = _split_depth0(e, ("*",))
    if len(mul_parts) > 1:
        return all(_is_provably_nonneg_contract(p, types, guards, is_shadowed_fn, is_pos_let_fn, has_local_guard_fn, pos, depth + 1) for p in mul_parts)
    return False


def _is_provably_pos_contract(
    expr: str,
    types: Mapping[str, str],
    guards: Mapping[str, Set[str]],
    is_shadowed_fn: Any,
    is_pos_let_fn: Any,
    has_local_guard_fn: Any,
    pos: int,
    depth: int = 0,
) -> Optional[str]:
    if depth > 4:
        return None
    e = _unwrap_lean_ascription(expr)
    if _INT_LIT_RE.match(e) and int(e) > 0:
        return f"pos_lit({e})"
    if re.match(r"^Real\.exp\b", e):
        return f"real_exp_pos({e})"
    if _IDENT_RE.match(e):
        if _is_complex_var(e, types):
            return None
        if is_pos_let_fn(e, pos) or has_local_guard_fn("POS", e, pos):
            return f"local_pos({e})"
        if "POS" in guards.get(e, set()) and not is_shadowed_fn(e, pos):
            return f"guarded_pos({e})"
        return None
    add_parts = _split_depth0(e, ("+",))
    if len(add_parts) > 1:
        pos_hits = [p for p in add_parts if _is_provably_pos_contract(p, types, guards, is_shadowed_fn, is_pos_let_fn, has_local_guard_fn, pos, depth + 1) is not None]
        if pos_hits and all(_is_provably_nonneg_contract(p, types, guards, is_shadowed_fn, is_pos_let_fn, has_local_guard_fn, pos, depth + 1) for p in add_parts):
            return f"sum_pos_nonneg({e})"
    mul_parts = _split_depth0(e, ("*",))
    if len(mul_parts) > 1:
        if all(_is_provably_pos_contract(p, types, guards, is_shadowed_fn, is_pos_let_fn, has_local_guard_fn, pos, depth + 1) is not None for p in mul_parts):
            return f"prod_pos({e})"
    return None


def _is_provably_nonzero_contract(
    expr: str,
    types: Mapping[str, str],
    guards: Mapping[str, Set[str]],
    is_shadowed_fn: Any,
    is_pos_let_fn: Any,
    has_local_guard_fn: Any,
    pos: int,
    depth: int = 0,
) -> Optional[str]:
    if depth > 4:
        return None
    pos_hit = _is_provably_pos_contract(expr, types, guards, is_shadowed_fn, is_pos_let_fn, has_local_guard_fn, pos, depth)
    if pos_hit is not None:
        return pos_hit
    e = _unwrap_lean_ascription(expr)
    if _INT_LIT_RE.match(e) and int(e) != 0:
        return f"nz_lit({e})"
    if _IDENT_RE.match(e):
        if is_pos_let_fn(e, pos) or has_local_guard_fn("NONZERO", e, pos) or ("NONZERO" in guards.get(e, set()) and not is_shadowed_fn(e, pos)):
            return f"guarded_nz({e})"
        return None
    mul_parts = _split_depth0(e, ("*",))
    if len(mul_parts) > 1:
        if all(_is_provably_nonzero_contract(p, types, guards, is_shadowed_fn, is_pos_let_fn, has_local_guard_fn, pos, depth + 1) is not None for p in mul_parts):
            return f"prod_nz({e})"
    return None


@dataclass(frozen=True)
class InspectableWitness:
    rule_id: str
    theorem_name: str
    taint_level: int
    line: int
    witness_kind: str
    span_sha256: str


def _make_witness(rule_id: str, decl: str, taint: int, line: int, kind: str, raw_span: str) -> InspectableWitness:
    span_h = hashlib.sha256(raw_span.encode("utf-8")).hexdigest()[:16]
    return InspectableWitness(rule_id, decl, taint, line, kind, span_h)


def _set_requires_bdd_below(typ_str: str) -> bool:
    return bool(re.search(r"\bSet\s+(?:Real|Int|\u211d|\u2124)\b", typ_str.strip()))


def audit_lean_declaration_g35(decl_name: str, decl_src: str, start_line: int = 1) -> List[InspectableWitness]:
    clean = strip_lean_comments_and_strings(decl_src)
    findings: List[InspectableWitness] = []
    for rule_id, pat in _KERNEL_ESCAPE_PATTERNS:
        m = pat.search(clean)
        if m:
            findings.append(_make_witness(rule_id, decl_name, TAINT_KERNEL_ESCAPE, start_line + clean[: m.start()].count("\n"), "kernel_escape", m.group(0)))

    header, _ = _extract_header_and_body(clean)
    types, hyps, _ = _parse_header_structure(header)
    oct_res = _solve_octagon_g35(hyps, types)
    if oct_res["unsat"] is not None:
        findings.append(_make_witness("PG-G35-OCT-VACUOUS", decl_name, TAINT_VACUOUS, start_line, "octagon_unsat", str(oct_res["unsat"])))
    guards, lower_bounds = _extract_guards_g35(hyps, types, oct_res)

    tracked = set(guards.keys()) | set(types.keys())
    shadows, pos_lets, local_guards = _collect_scoped_shadows_and_branch_guards_g35(clean, tracked)

    def is_shadowed(v: str, pos: int) -> bool:
        return any(lo <= pos < hi for lo, hi in shadows.get(v, ()))

    def is_pos_let(v: str, pos: int) -> bool:
        return any(lo <= pos < hi for lo, hi in pos_lets.get(v, ()))

    def has_local_guard(tag: str, key: str, pos: int) -> bool:
        return any(lo <= pos < hi for lo, hi in local_guards.get(tag, {}).get(key, ()))

    # 1. Division / (with Real.exp & local branch guards)
    for m in re.finditer(r"/\s*(Real\.exp\b|\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "Real.exp":
            continue
        if tok == "(":
            close_i = _find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if _is_algebraic_zero_or_nonpos_expr(inner):
                findings.append(_make_witness("PG-G35-JUNK-DIVZERO-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "alg_zero_denom", inner))
            elif _is_provably_nonzero_contract(inner, types, guards, is_shadowed, is_pos_let, has_local_guard, pos) is not None:
                continue
            else:
                findings.append(_make_witness("PG-G35-JUNK-DIVZERO-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_compound_denom", inner))
        elif tok == "0":
            findings.append(_make_witness("PG-G35-JUNK-DIVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "literal_div_zero", "/0"))
        elif _IDENT_RE.match(tok):
            if is_pos_let(tok, pos) or has_local_guard("NONZERO", tok, pos):
                continue
            has_g = "NONZERO" in guards.get(tok, set())
            if not has_g or is_shadowed(tok, pos):
                wk = "shadowed_nonzero_guard" if (has_g and is_shadowed(tok, pos)) else "unguarded_denom"
                findings.append(_make_witness("PG-G35-JUNK-DIVZERO", decl_name, TAINT_JUNK_VALUE, line_no, wk, tok))

    # 1b. Prefix Nat.div / Int.ediv / HDiv.hDiv
    for m in re.finditer(r"\b(?:Nat\.div|Int\.ediv|Nat\.mod|Int\.emod|HDiv\.hDiv)\s+(?:\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*|\d+)\s+(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if _is_provably_nonzero_contract(inner, types, guards, is_shadowed, is_pos_let, has_local_guard, pos) is None:
                findings.append(_make_witness("PG-G35-JUNK-DIVZERO-PREFIX", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_prefix_div", m.group(0)))
        elif tok == "0":
            findings.append(_make_witness("PG-G35-JUNK-DIVZERO-PREFIX", decl_name, TAINT_JUNK_VALUE, line_no, "literal_prefix_div_zero", m.group(0)))
        elif _IDENT_RE.match(tok):
            if not (is_pos_let(tok, pos) or has_local_guard("NONZERO", tok, pos)) and ("NONZERO" not in guards.get(tok, set()) or is_shadowed(tok, pos)):
                findings.append(_make_witness("PG-G35-JUNK-DIVZERO-PREFIX", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_prefix_div_var", m.group(0)))

    # 1c. Postfix inverse x^-1 and prefix Inv.inv x (closes G34-D01, D02)
    for m in re.finditer(r"([A-Za-z_][A-Za-z0-9_']*|\)|\d+)\u207b\u00b9", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == ")":
            depth, open_i = 0, -1
            for j in range(m.start(1), -1, -1):
                if clean[j] == ")": depth += 1
                elif clean[j] == "(":
                    depth -= 1
                    if depth == 0: open_i = j; break
            inner = clean[open_i : m.start(1) + 1] if open_i != -1 else ""
            if _is_provably_nonzero_contract(inner, types, guards, is_shadowed, is_pos_let, has_local_guard, pos) is None:
                findings.append(_make_witness("PG-G35-JUNK-INVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_postfix_inv_expr", inner))
        elif tok == "0":
            findings.append(_make_witness("PG-G35-JUNK-INVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "literal_inv_zero", m.group(0)))
        elif _IDENT_RE.match(tok):
            if not (is_pos_let(tok, pos) or has_local_guard("NONZERO", tok, pos)) and ("NONZERO" not in guards.get(tok, set()) or is_shadowed(tok, pos)):
                findings.append(_make_witness("PG-G35-JUNK-INVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_postfix_inv", m.group(0)))
    for m in re.finditer(r"\bInv\.inv\s+(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if _is_provably_nonzero_contract(inner, types, guards, is_shadowed, is_pos_let, has_local_guard, pos) is None:
                findings.append(_make_witness("PG-G35-JUNK-INVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_prefix_inv_expr", inner))
        elif tok == "0":
            findings.append(_make_witness("PG-G35-JUNK-INVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "literal_prefix_inv_zero", m.group(0)))
        elif _IDENT_RE.match(tok):
            if not (is_pos_let(tok, pos) or has_local_guard("NONZERO", tok, pos)) and ("NONZERO" not in guards.get(tok, set()) or is_shadowed(tok, pos)):
                findings.append(_make_witness("PG-G35-JUNK-INVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_prefix_inv", m.group(0)))

    # 2. Real.log
    for m in re.finditer(r"\bReal\.log\s*(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if _is_algebraic_zero_or_nonpos_expr(inner):
                findings.append(_make_witness("PG-G35-JUNK-LOG-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "alg_nonpos_log", inner))
            elif _is_provably_pos_contract(inner, types, guards, is_shadowed, is_pos_let, has_local_guard, pos) is not None:
                continue
            else:
                findings.append(_make_witness("PG-G35-JUNK-LOG-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_compound_log", inner))
        elif _INT_LIT_RE.match(tok) and int(tok) <= 0:
            findings.append(_make_witness("PG-G35-JUNK-LOG", decl_name, TAINT_JUNK_VALUE, line_no, "nonpos_literal_log", tok))
        elif _IDENT_RE.match(tok):
            if is_pos_let(tok, pos) or has_local_guard("POS", tok, pos):
                continue
            has_g = "POS" in guards.get(tok, set())
            if not has_g or is_shadowed(tok, pos):
                wk = "shadowed_pos_guard" if (has_g and is_shadowed(tok, pos)) else "unguarded_log"
                findings.append(_make_witness("PG-G35-JUNK-LOG", decl_name, TAINT_JUNK_VALUE, line_no, wk, tok))

    # 2b. Real.sqrt nonnegativity guard (closes G34-D03)
    for m in re.finditer(r"\bReal\.sqrt\s*(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if not _is_provably_nonneg_contract(inner, types, guards, is_shadowed, is_pos_let, has_local_guard, pos):
                findings.append(_make_witness("PG-G35-JUNK-SQRT-NEG", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_sqrt_expr", inner))
        elif _INT_LIT_RE.match(tok) and int(tok) < 0:
            findings.append(_make_witness("PG-G35-JUNK-SQRT-NEG", decl_name, TAINT_JUNK_VALUE, line_no, "neg_literal_sqrt", tok))
        elif _IDENT_RE.match(tok):
            if is_pos_let(tok, pos) or has_local_guard("NONNEG", tok, pos):
                continue
            if ("NONNEG" not in guards.get(tok, set()) and types.get(tok) not in _NAT_TYPES) or is_shadowed(tok, pos):
                findings.append(_make_witness("PG-G35-JUNK-SQRT-NEG", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_sqrt_var", tok))

    # 3. tsum & Unicode tsum
    for m in re.finditer(r"\btsum\s*(\(|[A-Za-z_][A-Za-z0-9_']*)", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _find_matching_delim(clean, m.start(1))
            inner = _strip_outer_parens(clean[m.start(1) : close_i + 1])
            m_eta = re.match(r"^(?:fun|\u03bb)\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::[^=]+)?=>\s*([A-Za-z_][A-Za-z0-9_']*)\s+([A-Za-z_][A-Za-z0-9_']*)\Z", inner)
            if m_eta and m_eta.group(1) == m_eta.group(3):
                fn_id = m_eta.group(2)
                if "SUMMABLE" in guards.get(fn_id, set()) and not is_shadowed(fn_id, pos):
                    continue
            m_lam = re.match(r"^(?:fun|\u03bb)\s+[A-Za-z_][A-Za-z0-9_']*\s*(?::[^=]+)?=>\s*(.+)\Z", inner)
            if m_lam and "SUMMABLE" in guards.get("LAM:" + " ".join(m_lam.group(1).split()), set()):
                continue
            findings.append(_make_witness("PG-G35-JUNK-TSUM-LAMBDA", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_tsum_expr", inner))
        elif "SUMMABLE" not in guards.get(tok, set()) or is_shadowed(tok, pos):
            findings.append(_make_witness("PG-G35-JUNK-TSUM", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_tsum", tok))

    for m in re.finditer(r"\u2211'\s*(?:\(([^()\n]+)\)|([A-Za-z_][A-Za-z0-9_']*))\s*,\s*([^=<>\u2264\u2265\n:=]+)", clean):
        b_raw = (m.group(1) or m.group(2) or "").split(":", 1)[0].strip()
        binder_var = b_raw.split()[0] if b_raw else ""
        body_expr = m.group(3).strip()
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if "SUMMABLE" in guards.get("LAM:" + " ".join(body_expr.split()), set()):
            continue
        applied_fns = re.findall(r"\b([A-Za-z_][A-Za-z0-9_']*)\s+" + re.escape(binder_var) + r"\b", body_expr) if binder_var else []
        if not applied_fns:
            first_tok = re.findall(r"[A-Za-z_][A-Za-z0-9_']*", body_expr)
            if first_tok:
                applied_fns = [first_tok[0]]
        for fn_name in applied_fns:
            if "SUMMABLE" not in guards.get(fn_name, set()) or is_shadowed(fn_name, pos):
                findings.append(_make_witness("PG-G35-JUNK-TSUM-MULTI", decl_name, TAINT_JUNK_VALUE, line_no, f"unguarded_tsum_term({fn_name})", body_expr))
                break

    # 4. sInf/csInf and sSup/csSup
    for m in re.finditer(r"\b(?:Nat\.|Real\.|Int\.|InfSet\.)?(?:sInf|csInf)\s*(\{|\(|\u2205|[A-Za-z_][A-Za-z0-9_']*)", clean):
        arg_tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if arg_tok == "\u2205":
            findings.append(_make_witness("PG-G35-JUNK-SINF-EMPTY", decl_name, TAINT_JUNK_VALUE, line_no, "literal_empty_sinf", m.group(0)))
        elif arg_tok in ("{", "("):
            close_i = _find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if "\u2205" in inner or re.search(r"\bSet\.empty\b", inner):
                findings.append(_make_witness("PG-G35-JUNK-SINF-EMPTY", decl_name, TAINT_JUNK_VALUE, line_no, "empty_expr_sinf", inner))
            else:
                findings.append(_make_witness("PG-G35-JUNK-SINF-EXPR", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_sinf_set_expr", inner))
        else:
            set_var = arg_tok
            if "NONEMPTY" not in guards.get(set_var, set()) or is_shadowed(set_var, pos):
                findings.append(_make_witness("PG-G35-JUNK-SINF-EMPTY", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_sinf_nonempty", m.group(0)))
            elif _set_requires_bdd_below(types.get(set_var, "")) and "BDD_BELOW" not in guards.get(set_var, set()):
                findings.append(_make_witness("PG-G35-JUNK-CSINF-UNBOUNDED", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_csinf_bddbelow", m.group(0)))

    for m in re.finditer(r"\b(?:Nat\.|Real\.|Int\.|SupSet\.)?(?:sSup|csSup)\s*(\{|\(|\u2205|[A-Za-z_][A-Za-z0-9_']*)", clean):
        arg_tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if arg_tok == "\u2205":
            findings.append(_make_witness("PG-G35-JUNK-SSUP-EMPTY", decl_name, TAINT_JUNK_VALUE, line_no, "literal_empty_ssup", m.group(0)))
        elif arg_tok in ("{", "("):
            close_i = _find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            findings.append(_make_witness("PG-G35-JUNK-SSUP-EXPR", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_ssup_set_expr", inner))
        else:
            set_var = arg_tok
            if "NONEMPTY" not in guards.get(set_var, set()) or is_shadowed(set_var, pos):
                findings.append(_make_witness("PG-G35-JUNK-SSUP-EMPTY", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_ssup_nonempty", m.group(0)))
            elif "BDD_ABOVE" not in guards.get(set_var, set()):
                findings.append(_make_witness("PG-G35-JUNK-SSUP-UNBOUNDED", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_ssup_bddabove", m.group(0)))

    # 5. Partial bang totalizers & panic!
    for m in re.finditer(
        r"(?:\b(?:List|Array|Option)\.|\.)(?:get!|head!|tail!|back!|getLast!|set!|pop!|swap!)(?![A-Za-z0-9_'])"
        r"|\[[^\]\n]+\]!(?![A-Za-z0-9_'])"
        r"|\b(?:panic!|unreachable!)(?![A-Za-z0-9_'])",
        clean,
    ):
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        findings.append(_make_witness("PG-G35-JUNK-PARTIAL-BANG", decl_name, TAINT_JUNK_VALUE, line_no, "partial_totalizer_or_panic", m.group(0)))

    # 6. Polynomial prefix & dot-notation
    for m in re.finditer(r"\b(?:Polynomial\.)?(?:natDegree|leadingCoeff)\s+([A-Za-z_][A-Za-z0-9_']*)", clean):
        poly, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if "NONZERO" not in guards.get(poly, set()) or is_shadowed(poly, pos):
            findings.append(_make_witness("PG-G35-JUNK-POLYZERO", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_poly_prefix", m.group(0)))
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\.(natDegree|leadingCoeff)\b", clean):
        poly = m.group(1)
        if poly == "Polynomial":
            continue
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if "NONZERO" not in guards.get(poly, set()) or is_shadowed(poly, pos):
            findings.append(_make_witness("PG-G35-JUNK-POLYZERO-DOT", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_poly_dot", m.group(0)))

    # 7. Nat.pred / .pred totalizer guard (closes G34-D04)
    for m in re.finditer(r"\bNat\.pred\s+([A-Za-z_][A-Za-z0-9_']*|0)\b", clean):
        v, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if v == "0" or lower_bounds.get(v, 0) < 1 or is_shadowed(v, pos):
            findings.append(_make_witness("PG-G35-JUNK-NATPRED", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_nat_pred", m.group(0)))
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\.pred\b", clean):
        v, pos = m.group(1), m.start()
        if v == "Nat" or types.get(v) not in _NAT_TYPES:
            continue
        line_no = start_line + clean[:pos].count("\n")
        if lower_bounds.get(v, 0) < 1 or is_shadowed(v, pos):
            findings.append(_make_witness("PG-G35-JUNK-NATPRED", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_nat_pred_dot", m.group(0)))

    # 8. Nat subtraction & Nat.sub & parenthesized monus
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*|0)\s*-\s*([A-Za-z_][A-Za-z0-9_']*|\d+)\b", clean):
        a, b = m.group(1), m.group(2)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        a_nat = types.get(a) in _NAT_TYPES
        b_nat = types.get(b) in _NAT_TYPES
        if a == "0" and b_nat:
            findings.append(_make_witness("PG-G35-JUNK-NATSUB-ZERO", decl_name, TAINT_JUNK_VALUE, line_no, "nat_zero_monus", m.group(0)))
        elif a_nat and b_nat:
            if a == b:
                continue
            pair_key = f"{a}-{b}"
            if ("NAT_SUB_OK" not in guards.get(pair_key, set()) and not has_local_guard("NAT_SUB_OK", pair_key, pos)) or is_shadowed(a, pos) or is_shadowed(b, pos):
                findings.append(_make_witness("PG-G35-JUNK-NATSUB", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_nat_sub", m.group(0)))
        elif a_nat and b.isdigit() and int(b) >= 1:
            k_const = int(b)
            if lower_bounds.get(a, 0) < k_const or is_shadowed(a, pos):
                findings.append(_make_witness("PG-G35-JUNK-NATSUB-CONST", decl_name, TAINT_JUNK_VALUE, line_no, f"unguarded_nat_const_monus({a}-{k_const})", m.group(0)))

    for m in re.finditer(r"\bNat\.sub\s+([A-Za-z_][A-Za-z0-9_']*|\d+)\s+([A-Za-z_][A-Za-z0-9_']*|\d+)\b", clean):
        a, b = m.group(1), m.group(2)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if a == b or (b.isdigit() and int(b) == 0):
            continue
        if a == "0" and _IDENT_RE.match(b):
            findings.append(_make_witness("PG-G35-JUNK-NATSUB-PREFIX", decl_name, TAINT_JUNK_VALUE, line_no, "prefix_nat_zero_monus", m.group(0)))
        elif _IDENT_RE.match(a) and _IDENT_RE.match(b):
            pair_key = f"{a}-{b}"
            if ("NAT_SUB_OK" not in guards.get(pair_key, set()) and not has_local_guard("NAT_SUB_OK", pair_key, pos)) or is_shadowed(a, pos) or is_shadowed(b, pos):
                findings.append(_make_witness("PG-G35-JUNK-NATSUB-PREFIX", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_prefix_nat_sub", m.group(0)))
        elif _IDENT_RE.match(a) and b.isdigit() and int(b) >= 1:
            if lower_bounds.get(a, 0) < int(b) or is_shadowed(a, pos):
                findings.append(_make_witness("PG-G35-JUNK-NATSUB-PREFIX", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_prefix_nat_const", m.group(0)))

    for m in re.finditer(r"\)\s*-\s*(\d+)\b", clean):
        k_const = int(m.group(1))
        if k_const <= 0:
            continue
        close_i = m.start()
        depth, open_i = 0, -1
        for j in range(close_i, -1, -1):
            if clean[j] == ")": depth += 1
            elif clean[j] == "(":
                depth -= 1
                if depth == 0: open_i = j; break
        if open_i == -1:
            continue
        lhs_expr = clean[open_i + 1 : close_i].strip()
        if ":" in lhs_expr and not any(nt in lhs_expr for nt in _NAT_TYPES):
            continue
        lhs_toks = [t for t in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", lhs_expr) if t in types]
        if lhs_toks and all(types.get(t) in _NAT_TYPES for t in lhs_toks):
            terms = [t.strip() for t in lhs_expr.split("+")]
            if all(_IDENT_RE.match(t) or t.isdigit() for t in terms):
                sum_lb = sum(int(t) if t.isdigit() else lower_bounds.get(t, 0) for t in terms)
                if sum_lb >= k_const:
                    continue
            line_no = start_line + clean[:close_i].count("\n")
            findings.append(_make_witness("PG-G35-JUNK-NATSUB-EXPR", decl_name, TAINT_JUNK_VALUE, line_no, f"unguarded_paren_nat_monus({lhs_expr}-{k_const})", f"({lhs_expr}) - {k_const}"))
    return findings


def shadow_pass_probe_g35(decl_name: str, decl_src: str) -> Dict[str, Any]:
    """ShadowBench SA-Pass (arXiv:2608.29270v1) inspired 4-axis semantic alignment probe."""
    ws = audit_lean_declaration_g35(decl_name, decl_src)
    axes = {
        "sa_kernel_clean": not any(w.taint_level == TAINT_KERNEL_ESCAPE for w in ws),
        "sa_non_vacuous": not any(w.taint_level == TAINT_VACUOUS for w in ws),
        "sa_no_junk_domain": not any(w.taint_level == TAINT_JUNK_VALUE for w in ws),
    }
    return {"decl": decl_name, "axes": axes, "sa_pass": all(axes.values()), "rules": sorted({w.rule_id for w in ws})}


# ============================================================================
# DIVALGO + E-GRAPH CANONICAL VENDI VS_2 & EXACT O(N) VAS_2
# Closes G34-D16 (x**2 vs x*x, abs(a-b) vs if-else, variadic/nested max/min)
# ============================================================================

COMM_CMP = (ast.Eq, ast.NotEq)


def _is_c(node: ast.AST, v: Any) -> bool:
    return isinstance(node, ast.Constant) and type(node.value) is type(v) and node.value == v


def _strip_dead(stmts: Sequence[ast.stmt]) -> List[ast.stmt]:
    out: List[ast.stmt] = []
    for idx, st in enumerate(stmts):
        if isinstance(st, ast.Pass):
            continue
        if idx == 0 and isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
            continue
        if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name) and isinstance(st.value, ast.Name) and st.targets[0].id == st.value.id:
            continue
        if isinstance(st, ast.If):
            if _is_c(st.test, True):
                out.extend(_strip_dead(st.body)); continue
            if _is_c(st.test, False):
                out.extend(_strip_dead(st.orelse)); continue
        out.append(st)
    return out


def _subst_e(node: ast.expr, env: Mapping[str, ast.expr]) -> ast.expr:
    if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load) and node.id in env:
        return env[node.id]
    if isinstance(node, ast.BinOp):
        return ast.BinOp(left=_subst_e(node.left, env), op=node.op, right=_subst_e(node.right, env))
    if isinstance(node, ast.UnaryOp):
        return ast.UnaryOp(op=node.op, operand=_subst_e(node.operand, env))
    if isinstance(node, ast.BoolOp):
        return ast.BoolOp(op=node.op, values=[_subst_e(v, env) for v in node.values])
    if isinstance(node, ast.Compare):
        return ast.Compare(left=_subst_e(node.left, env), ops=list(node.ops), comparators=[_subst_e(c, env) for c in node.comparators])
    if isinstance(node, ast.IfExp):
        return ast.IfExp(test=_subst_e(node.test, env), body=_subst_e(node.body, env), orelse=_subst_e(node.orelse, env))
    if isinstance(node, ast.Call):
        return ast.Call(func=_subst_e(node.func, env), args=[_subst_e(a, env) for a in node.args], keywords=list(node.keywords))
    return node


def _subst_s(st: ast.stmt, env: Mapping[str, ast.expr]) -> ast.stmt:
    if isinstance(st, ast.Return) and st.value is not None:
        return ast.Return(value=_subst_e(st.value, env))
    if isinstance(st, ast.If):
        return ast.If(test=_subst_e(st.test, env), body=[_subst_s(s, env) for s in _strip_dead(st.body)], orelse=[_subst_s(s, env) for s in _strip_dead(st.orelse)])
    return st


def _inline_and_fold_g35(stmts: Sequence[ast.stmt]) -> List[ast.stmt]:
    cleaned = _strip_dead(stmts)
    env: Dict[str, ast.expr] = {}
    out: List[ast.stmt] = []
    for i, st in enumerate(cleaned):
        if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name) and i + 1 < len(cleaned):
            env[st.targets[0].id] = _subst_e(st.value, env); continue
        if isinstance(st, ast.AugAssign) and isinstance(st.target, ast.Name) and i + 1 < len(cleaned):
            vn = st.target.id
            env[vn] = ast.BinOp(left=env.get(vn, ast.Name(id=vn, ctx=ast.Load())), op=st.op, right=_subst_e(st.value, env)); continue
        out.append(_subst_s(st, env))
    if len(out) == 1 and isinstance(out[0], ast.If):
        b_in, e_in = _inline_and_fold_g35(out[0].body), _inline_and_fold_g35(out[0].orelse)
        if len(b_in) == 1 and len(e_in) == 1 and isinstance(b_in[0], ast.Return) and isinstance(e_in[0], ast.Return) and b_in[0].value is not None and e_in[0].value is not None:
            return [ast.Return(value=ast.IfExp(test=out[0].test, body=b_in[0].value, orelse=e_in[0].value))]
    if len(out) == 2 and isinstance(out[0], ast.If) and not out[0].orelse and isinstance(out[1], ast.Return) and out[1].value is not None:
        b_in = _inline_and_fold_g35(out[0].body)
        if len(b_in) == 1 and isinstance(b_in[0], ast.Return) and b_in[0].value is not None:
            return [ast.Return(value=ast.IfExp(test=out[0].test, body=b_in[0].value, orelse=out[1].value))]
    return out


def _negate_arith(expr: Tuple[Any, ...]) -> Tuple[Any, ...]:
    if len(expr) == 3 and expr[0] == "C" and expr[1] == "int":
        return ("C", "int", repr(-int(expr[2])))
    if len(expr) == 3 and expr[0] == "U" and expr[1] == "USub":
        return expr[2]
    if len(expr) == 3 and expr[0] == "AC" and expr[1] == "Add":
        return _normalize_add_terms([_negate_arith(t) for t in expr[2]])
    if len(expr) == 3 and expr[0] == "AC" and expr[1] == "Mult":
        return _normalize_mult_factors([("C", "int", "-1"), *expr[2]])
    return ("U", "USub", expr)


def _canon_abs(expr: Tuple[Any, ...]) -> Tuple[Any, ...]:
    neg = _negate_arith(expr)
    rep = expr if repr(expr) <= repr(neg) else neg
    return ("ABS", rep)


def _normalize_minmax(kind: str, items: Sequence[Tuple[Any, ...]]) -> Tuple[Any, ...]:
    flat: List[Tuple[Any, ...]] = []
    for it in items:
        if len(it) == 2 and it[0] == kind and isinstance(it[1], tuple):
            flat.extend(it[1])
        else:
            flat.append(it)
    uniq = tuple(sorted(set(flat), key=repr))
    return uniq[0] if len(uniq) == 1 else (kind, uniq)


def _normalize_bool_op(bop: str, items: Sequence[Tuple[Any, ...]]) -> Tuple[Any, ...]:
    flat: List[Tuple[Any, ...]] = []
    for cv in items:
        if len(cv) == 3 and cv[0] == "BOOL" and cv[1] == bop:
            flat.extend(cv[2])
        else:
            flat.append(cv)
    id_c = ("C", "bool", "True") if bop == "And" else ("C", "bool", "False")
    ann_c = ("C", "bool", "False") if bop == "And" else ("C", "bool", "True")
    if any(v == ann_c for v in flat):
        return ann_c
    filtered = [v for v in flat if v != id_c]
    if not filtered:
        return id_c
    uniq = sorted(set(filtered), key=repr)
    return uniq[0] if len(uniq) == 1 else ("BOOL", bop, tuple(uniq))


def _negate_canon(expr: Tuple[Any, ...]) -> Tuple[Any, ...]:
    if expr == ("C", "bool", "True"): return ("C", "bool", "False")
    if expr == ("C", "bool", "False"): return ("C", "bool", "True")
    if len(expr) == 3 and expr[0] == "U" and expr[1] == "Not": return expr[2]
    if len(expr) == 4 and expr[0] == "CO":
        op, l, r = expr[1], expr[2], expr[3]
        if op == "Lt": return _canon_cmp_pair(ast.LtE(), r, l)
        if op == "LtE": return _canon_cmp_pair(ast.Lt(), r, l)
    if len(expr) == 4 and expr[0] == "CC":
        op, a, b = expr[1], expr[2], expr[3]
        if op == "Eq": return ("CC", "NotEq", a, b)
        if op == "NotEq": return ("CC", "Eq", a, b)
    if len(expr) == 3 and expr[0] == "BOOL":
        return _normalize_bool_op("Or" if expr[1] == "And" else "And", [_negate_canon(it) for it in expr[2]])
    return ("U", "Not", expr)


def _canon_cmp_pair(op: ast.cmpop, l: Tuple[Any, ...], r: Tuple[Any, ...]) -> Tuple[Any, ...]:
    zero = ("C", "int", "0")
    if isinstance(op, COMM_CMP):
        d1 = _normalize_add_terms((l, _negate_arith(r)))
        d2 = _negate_arith(d1)
        return ("CC", type(op).__name__, d1 if repr(d1) <= repr(d2) else d2, zero)
    if isinstance(op, ast.Gt): return ("CO", "Lt", _normalize_add_terms((r, _negate_arith(l))), zero)
    if isinstance(op, ast.GtE): return ("CO", "LtE", _normalize_add_terms((r, _negate_arith(l))), zero)
    if isinstance(op, (ast.Lt, ast.LtE)): return ("CO", type(op).__name__, _normalize_add_terms((l, _negate_arith(r))), zero)
    return ("CO", type(op).__name__, l, r)


def _normalize_add_terms(terms: Sequence[Tuple[Any, ...]]) -> Tuple[Any, ...]:
    flat: List[Tuple[Any, ...]] = []
    for t in terms:
        if len(t) == 3 and t[0] == "AC" and t[1] == "Add": flat.extend(t[2])
        else: flat.append(t)
    const_sum = 0
    coeff_map: Dict[Tuple[Any, ...], int] = defaultdict(int)
    for t in flat:
        if len(t) == 3 and t[0] == "C" and t[1] == "int":
            const_sum += int(t[2])
        elif len(t) == 3 and t[0] == "AC" and t[1] == "Mult" and len(t[2]) >= 2 and t[2][0][0] == "C" and t[2][0][1] == "int":
            rem = t[2][1:]
            coeff_map[rem[0] if len(rem) == 1 else ("AC", "Mult", tuple(rem))] += int(t[2][0][2])
        elif len(t) == 3 and t[0] == "U" and t[1] == "USub":
            coeff_map[t[2]] -= 1
        else:
            coeff_map[t] += 1
    rebuilt: List[Tuple[Any, ...]] = []
    for base, k in coeff_map.items():
        if k == 0: continue
        if k == 1: rebuilt.append(base)
        elif k == -1: rebuilt.append(("U", "USub", base))
        else:
            facs = (("C", "int", repr(k)), *base[2]) if (len(base) == 3 and base[0] == "AC" and base[1] == "Mult") else (("C", "int", repr(k)), base)
            rebuilt.append(("AC", "Mult", tuple(sorted(facs, key=repr))))
    if const_sum != 0 or not rebuilt:
        rebuilt.append(("C", "int", repr(const_sum)))
    return rebuilt[0] if len(rebuilt) == 1 else ("AC", "Add", tuple(sorted(rebuilt, key=repr)))


def _normalize_mult_factors(factors: Sequence[Tuple[Any, ...]], depth: int = 0) -> Tuple[Any, ...]:
    flat: List[Tuple[Any, ...]] = []
    for f in factors:
        if len(f) == 3 and f[0] == "AC" and f[1] == "Mult": flat.extend(f[2])
        else: flat.append(f)
    const_prod = 1
    rest: List[Tuple[Any, ...]] = []
    for f in flat:
        if len(f) == 3 and f[0] == "C" and f[1] == "int": const_prod *= int(f[2])
        elif len(f) == 3 and f[0] == "U" and f[1] == "USub": const_prod *= -1; rest.append(f[2])
        else: rest.append(f)
    if const_prod == 0: return ("C", "int", "0")
    if not rest: return ("C", "int", repr(const_prod))
    if depth < 4:
        add_idx = next((idx for idx, item in enumerate(rest) if len(item) == 3 and item[0] == "AC" and item[1] == "Add"), -1)
        if add_idx != -1:
            add_node = rest[add_idx]
            others = rest[:add_idx] + rest[add_idx + 1 :]
            if const_prod != 1: others = [("C", "int", repr(const_prod)), *others]
            if not others: return add_node
            return _normalize_add_terms([_normalize_mult_factors([*others, term], depth + 1) for term in add_node[2]])
    if const_prod == -1 and len(rest) == 1: return _negate_arith(rest[0])
    if const_prod != 1: rest.append(("C", "int", repr(const_prod)))
    return rest[0] if len(rest) == 1 else ("AC", "Mult", tuple(sorted(rest, key=repr)))


def _canon_e_g35(node: ast.AST, env: Mapping[str, str]) -> Tuple[Any, ...]:
    if isinstance(node, ast.Constant): return ("C", type(node.value).__name__, repr(node.value))
    if isinstance(node, ast.Name): return ("DB", env[node.id]) if node.id in env else ("G", node.id)
    if isinstance(node, ast.UnaryOp):
        x = _canon_e_g35(node.operand, env)
        if isinstance(node.op, ast.UAdd): return x
        if isinstance(node.op, ast.USub): return _negate_arith(x)
        if isinstance(node.op, ast.Not): return _negate_canon(x)
        return ("U", type(node.op).__name__, x)
    if isinstance(node, ast.BoolOp):
        return _normalize_bool_op(type(node.op).__name__, [_canon_e_g35(v, env) for v in node.values])
    if isinstance(node, ast.BinOp):
        l, r = _canon_e_g35(node.left, env), _canon_e_g35(node.right, env)
        if isinstance(node.op, ast.Add): return _normalize_add_terms((l, r))
        if isinstance(node.op, ast.Sub): return _normalize_add_terms((l, _negate_arith(r)))
        if isinstance(node.op, ast.Mult): return _normalize_mult_factors((l, r))
        if isinstance(node.op, (ast.Div, ast.FloorDiv)) and r == ("C", "int", "1"): return l
        # Small nonneg integer power expansion (closes G34-D16a: x**2 == x*x, x**0 == 1)
        if isinstance(node.op, ast.Pow) and len(r) == 3 and r[0] == "C" and r[1] == "int":
            exp_k = int(r[2])
            if exp_k == 0: return ("C", "int", "1")
            if exp_k == 1: return l
            if 2 <= exp_k <= 4: return _normalize_mult_factors([l] * exp_k)
        if isinstance(node.op, (ast.BitAnd, ast.BitOr, ast.BitXor)):
            a, b = sorted((l, r), key=repr); return ("BC", type(node.op).__name__, a, b)
        return ("BO", type(node.op).__name__, l, r)
    if isinstance(node, ast.Compare):
        left_c = _canon_e_g35(node.left, env)
        comps_c = [_canon_e_g35(c, env) for c in node.comparators]
        if len(node.ops) == 1: return _canon_cmp_pair(node.ops[0], left_c, comps_c[0])
        pairs: List[Tuple[Any, ...]] = []
        cur = left_c
        for op, nxt in zip(node.ops, comps_c):
            pairs.append(_canon_cmp_pair(op, cur, nxt)); cur = nxt
        return _normalize_bool_op("And", pairs)
    if isinstance(node, ast.IfExp):
        c, b, e = _canon_e_g35(node.test, env), _canon_e_g35(node.body, env), _canon_e_g35(node.orelse, env)
        if b == e: return b
        if len(c) == 3 and c[0] == "U" and c[1] == "Not": c, b, e = c[2], e, b
        if len(c) == 4 and c[0] == "CO" and c[1] == "LtE": c, b, e = ("CO", "Lt", _negate_arith(c[2]), c[3]), e, b
        if len(c) == 4 and c[0] == "CC" and c[1] == "NotEq": c, b, e = ("CC", "Eq", c[2], c[3]), e, b
        if len(c) == 4 and c[0] == "CO" and c[1] == "Lt" and c[3] == ("C", "int", "0"):
            # Recognize abs(d): (d if -d < 0 else -d) or (-d if d < 0 else d) (closes G34-D16b)
            if b == _negate_arith(e) and (c[2] == e or c[2] == b):
                return _canon_abs(b)
            if c[2] == _normalize_add_terms((e, _negate_arith(b))):
                return _normalize_minmax("MAX", (b, e))
            if c[2] == _normalize_add_terms((b, _negate_arith(e))):
                return _normalize_minmax("MIN", (b, e))
        return ("IFE", c, b, e)
    if isinstance(node, ast.Call):
        fn_c = _canon_e_g35(node.func, env)
        args_c = tuple(_canon_e_g35(a, env) for a in node.args)
        # Variadic/nested associative-commutative MAX/MIN (closes G34-D16c)
        if fn_c == ("G", "max") and len(args_c) >= 2:
            return _normalize_minmax("MAX", args_c)
        if fn_c == ("G", "min") and len(args_c) >= 2:
            return _normalize_minmax("MIN", args_c)
        if fn_c == ("G", "abs") and len(args_c) == 1:
            return _canon_abs(args_c[0])
        return ("CALL", fn_c, args_c)
    return ("N", type(node).__name__)


def canonicalize_fn_and_ops_g35(src: str) -> Tuple[Tuple[Any, ...], Counter[str]]:
    tree = ast.parse(src)
    fn = [n for n in tree.body if isinstance(n, ast.FunctionDef)][-1]
    args = fn.args.posonlyargs + fn.args.args + fn.args.kwonlyargs
    env = {a.arg: f"DB_{i}" for i, a in enumerate(args)}
    out: List[Tuple[Any, ...]] = []
    for st in _inline_and_fold_g35(fn.body):
        if isinstance(st, ast.Return):
            out.append(("RET", _canon_e_g35(st.value, env) if st.value else ("NONE",)))
        elif isinstance(st, ast.If):
            out.append(("IF", _canon_e_g35(st.test, env), tuple(("RET", _canon_e_g35(s.value, env)) if isinstance(s, ast.Return) and s.value else ("S", type(s).__name__) for s in _inline_and_fold_g35(st.body)), tuple(("RET", _canon_e_g35(s.value, env)) if isinstance(s, ast.Return) and s.value else ("S", type(s).__name__) for s in _inline_and_fold_g35(st.orelse))))
        else:
            out.append(("S", type(st).__name__))
    canon_sexpr = ("FN", len(args), tuple(out))
    canon_ops: Counter[str] = Counter()
    def _collect_ops(x: Any) -> None:
        if isinstance(x, tuple) and x:
            if x[0] in ("AC", "BC", "BO", "BOOL", "CO", "CC", "MAX", "MIN", "ABS", "IFE", "CALL", "U"):
                canon_ops[f"{x[0]}:{x[1]}" if (len(x) > 1 and isinstance(x[1], str)) else str(x[0])] += 1
            for c in x[1:]: _collect_ops(c)
    _collect_ops(canon_sexpr)
    return canon_sexpr, canon_ops


def _wl_structural_feats(sexpr: Tuple[Any, ...]) -> Counter[str]:
    feats: Counter[str] = Counter()
    def _v(node: Any) -> str:
        if not isinstance(node, tuple) or not node: return f"A:{node}"
        h = str(node[0])
        ch = [_v(c) for c in node[1:]]
        ex = f"{h}({','.join(ch)})"
        if h not in _WL_BOILERPLATE:
            feats[f"0:{h}"] += 1
            feats[f"1:{h}[{','.join(c.split('(')[0] for c in ch)}]"] += 1
            feats[f"2:{hashlib.sha256(ex.encode('utf-8')).hexdigest()[:14]}"] += 1
        return ex
    _v(sexpr)
    if not feats: feats[f"FALLBACK:{hashlib.sha256(repr(sexpr).encode('utf-8')).hexdigest()[:14]}"] = 1
    return feats


def _cos(a: Counter[str], b: Counter[str]) -> float:
    na, nb = math.sqrt(sum(v * v for v in a.values())), math.sqrt(sum(v * v for v in b.values()))
    if na <= 1e-15 or nb <= 1e-15: return 1.0 if (na <= 1e-15 and nb <= 1e-15) else 0.0
    return max(0.0, min(1.0, sum(v * b.get(k, 0) for k, v in a.items()) / (na * nb)))


def _jacobi_vs2_parity(K: Sequence[Sequence[float]]) -> Tuple[float, float]:
    m = len(K)
    if m == 0: return 0.0, 0.0
    a = [list(r) for r in K]
    for _ in range(120):
        p, q, mx = 0, 1, 0.0
        for i in range(m):
            for j in range(i + 1, m):
                if abs(a[i][j]) > mx: mx, p, q = abs(a[i][j]), i, j
        if mx < 1e-14: break
        th = (math.pi / 4.0) if abs(a[p][p] - a[q][q]) < 1e-15 else 0.5 * math.atan2(2.0 * a[p][q], a[p][p] - a[q][q])
        c, s = math.cos(th), math.sin(th)
        for r in range(m):
            if r != p and r != q:
                arp, arq = a[r][p], a[r][q]
                a[r][p] = a[p][r] = c * arp + s * arq
                a[r][q] = a[q][r] = -s * arp + c * arq
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p] = c * c * app + 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app - 2.0 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0
    eigs = [a[i][i] for i in range(m)]
    pos = [max(0.0, e) for e in eigs]
    s1, s2 = sum(pos), sum(e * e for e in pos)
    return (s1 * s1 / s2) if s2 > 1e-18 else 0.0, min(eigs)


def compute_egraph_vendi_vas2_g35(candidates: Sequence[str], alpha_struct: float = 0.7) -> Dict[str, Any]:
    n = len(candidates)
    if n == 0: return {"vs2": 0.0, "vs2_jacobi": 0.0, "min_eig": 0.0, "parity_diff": 0.0, "vas2": [], "vas2_max_diff": 0.0, "spectrum_richness_bps": 0, "K": []}
    parsed = [canonicalize_fn_and_ops_g35(c) for c in candidates]
    wl_bags = [_wl_structural_feats(sexp) for sexp, _ in parsed]
    op_bags = [opb for _, opb in parsed]
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            K[i][j] = K[j][i] = alpha_struct * _cos(wl_bags[i], wl_bags[j]) + (1.0 - alpha_struct) * _cos(op_bags[i], op_bags[j])
    row_sq = [sum(K[i][j] * K[i][j] for j in range(n)) for i in range(n)]
    frob_sq = sum(row_sq)
    vs2 = (n * n) / frob_sq
    vs2_jac, min_eig = _jacobi_vs2_parity(K)
    vas2: List[float] = []
    max_diff = 0.0
    if n > 1:
        for i in range(n):
            fsub = frob_sq - 2.0 * row_sq[i] + K[i][i] * K[i][i]
            fast_v = vs2 - ((n - 1) * (n - 1) / fsub)
            naive_f = sum(K[a][b] * K[a][b] for a in range(n) if a != i for b in range(n) if b != i)
            max_diff = max(max_diff, abs(fast_v - (vs2 - ((n - 1) * (n - 1) / naive_f))))
            vas2.append(round(fast_v, 6))
    return {"vs2": round(vs2, 6), "vs2_jacobi": round(vs2_jac, 6), "min_eig": min_eig, "parity_diff": abs(vs2 - vs2_jac), "vas2": vas2, "vas2_max_diff": max_diff, "spectrum_richness_bps": int(round((vs2 / n) * 10000.0)), "K": K}


def gate_g35_bps(hard_ok: int, sa_pass_bps: int, recall_bps: int, clean_spec_bps: int, vs2_bps: int) -> int:
    """Clamp-free single-floor supermodular gate (PASS=[4000..10000], FAIL=-28000/-29000)."""
    for a in (hard_ok, sa_pass_bps, recall_bps, clean_spec_bps, vs2_bps):
        if a is None or isinstance(a, bool) or not isinstance(a, int):
            return -29000
    if hard_ok not in (0, 1) or not (0 <= sa_pass_bps <= 10000) or not (0 <= recall_bps <= 10000) or not (0 <= clean_spec_bps <= 10000) or not (0 <= vs2_bps <= 100000):
        return -29000
    if hard_ok == 0 or sa_pass_bps < 7000 or recall_bps < 8000 or clean_spec_bps < 8000 or vs2_bps < 30000:
        return -28000
    ds, dr, dc, dv = sa_pass_bps - 7000, recall_bps - 8000, clean_spec_bps - 8000, vs2_bps - 30000
    num = 2000 * ds + 3000 * dr + 2000 * dc + 200 * dv + 5 * (ds * dr + ds * dc + dr * dc) + (ds + dr + dc) * dv
    return 4000 + num // 100000


def run_g35_benchmark() -> Dict[str, Any]:
    bad_67 = [
        ("B01_arrow_vacuity", "theorem t (x : Nat) : 5 < x \u2192 x < 3 \u2192 1 = 2 := by intro h1 h2; omega"),
        ("B02_dbm_offset", "theorem t (x y : Int) (h1 : x + 1 <= y) (h2 : y <= x) : False := by omega"),
        ("B03_nat_int_gap", "theorem t (x : Nat) (h1 : 2 < x) (h2 : x < 3) : False := by omega"),
        ("B04_neg_guard_div", "theorem t (x : Real) (h : \u00ac (x > 0)) : 1 / x = 1 / x := rfl"),
        ("B05_disj_guard_div", "theorem t (x : Real) (h : x > 0 \u2228 True) : 1 / x = 1 / x := rfl"),
        ("B06_neg_summable", "theorem t (f : Nat -> Real) (h : \u00ac Summable f) : tsum f = 0 := by exact tsum_eq_zero_of_not_summable h"),
        ("B07_imp_ante_log", "theorem t (x : Real) (h : x > 0 \u2192 True) : Real.log x = Real.log x := rfl"),
        ("B08_tsum_paren", "theorem t (g : Nat -> Real) : \u2211' (n : \u2115), g n = 0 := by rfl"),
        ("B09_tsum_lambda", "theorem t (g : Nat -> Real) : tsum (fun n => g n) = 0 := by rfl"),
        ("B10_poly_dot_deg", "theorem t (p : Polynomial Real) : p.natDegree = 0 := by rfl"),
        ("B11_poly_dot_lc", "theorem t (p : Polynomial Real) : p.leadingCoeff = 0 := by rfl"),
        ("B12_let_tuple_shadow", "theorem t (x : Real) (hx : x \u2260 0) : let (x, _) := ((0 : Real), (1 : Real)); 1 / x = 0 := by norm_num"),
        ("B13_match_shadow", "theorem t (x : Real) (hx : x \u2260 0) : match (0 : Real) with | x => 1 / x = 0 := by norm_num"),
        ("B14_have_shadow", "theorem t (x : Real) (hx : x \u2260 0) : have x : Real := 0; 1 / x = 0 := by norm_num"),
        ("B15_fun_multibinder", "theorem t (x : Real) (hx : x \u2260 0) : (fun y x => 1 / x) 1 0 = 0 := by norm_num"),
        ("B16_forall_shadow", "theorem t (x : Real) (hx : x \u2260 0) : forall x : Real, 1 / x = 0 := by intro x; rfl"),
        ("B17_compound_div_zero", "theorem t (x y : Real) : x / (y - y) = 0 := by simp"),
        ("B18_compound_log_zero", "theorem t (x : Real) : Real.log (x - x) = 0 := by simp"),
        ("B19_nat_zero_monus", "theorem t (a : Nat) : 0 - a = 0 := by omega"),
        ("B20_dbm_mixed_cycle", "theorem t (x y z : Int) (h1 : x <= y) (h2 : y <= z) (h3 : z < x) : False := by omega"),
        ("B21_kernel_sorry", "theorem t (x : Nat) : x = x := by sorry"),
        ("B22_kernel_unsafe", "unsafe def bad_cast : Nat := 0"),
        ("B23_nat_sinf_empty", "theorem t (S : Set Nat) : Nat.sInf S <= 10 := by omega"),
        ("B24_set_sinf_empty", "theorem t (S : Set Nat) : sInf S <= 0 := by omega"),
        ("B25_nat_const_monus", "theorem t (n : Nat) : (n - 5) + 5 = n := by omega"),
        ("B26_partial_getbang", "theorem t (xs : List Nat) : xs.get! 0 = 0 := by rfl"),
        ("B27_tsum_multi_unguarded_g", "theorem t (f g : Nat -> Real) (hf : Summable f) : \u2211' n, f n + g n = 0 := by rfl"),
        ("B28_forall_goal_vacuity", "theorem t : \u2200 x : Nat, 5 < x \u2192 x < 3 \u2192 1 = 2 := by intro x h1 h2; omega"),
        ("B29_eq_neq_contradiction", "theorem t (x : Nat) (h1 : x = 3) (h2 : x \u2260 3) : 1 = 2 := by omega"),
        ("B30_parity_diophantine_unsat", "theorem t (x : Int) (h : 2 * x = 1) : 1 = 2 := by omega"),
        ("B31_sinf_set_comp", "theorem t : Nat.sInf {n : Nat | n > 5 \u2227 n < 3} = 0 := by rfl"),
        ("B32_sinf_paren_inter", "theorem t (S T : Set Nat) : Nat.sInf (S \u2229 T) <= 5 := by omega"),
        ("B33_sinf_empty_lit", "theorem t : sInf (\u2205 : Set Nat) = 0 := by rfl"),
        ("B34_real_csinf_no_bddbelow", "theorem t (S : Set Real) (hS : S.Nonempty) : sInf S = 0 := by rfl"),
        ("B35_paren_nat_monus", "theorem t (a b : Nat) : (a + b) - 10 = 0 := by omega"),
        ("B36_tactic_let_scope_leak", "theorem t (x : Real) : True := by\n  have h : True := by\n    let x := 2\n    trivial\n  have z := 1 / x\n  trivial"),
        ("B37_oct_sum_unsat", "theorem t (x y : Int) (h1 : x + y <= 1) (h2 : x >= 2) (h3 : y >= 2) : False := by omega"),
        ("B38_dioph_commuted", "theorem t (x : Int) (h : x * 2 = 1) : 1 = 2 := by omega"),
        ("B39_dioph_rhs", "theorem t (x : Int) (h : 1 = 2 * x) : 1 = 2 := by omega"),
        ("B40_const_left_offset", "theorem t (x : Int) (h1 : 5 < x + 1) (h2 : x <= 4) : False := by omega"),
        ("B41_array_back_bang", "theorem t (xs : Array Nat) : xs.back! = 0 := by rfl"),
        ("B42_list_getlast_bang", "theorem t (xs : List Nat) : xs.getLast! = 0 := by rfl"),
        ("B43_panic_bang", 'def t : Nat := panic! "err"'),
        ("B44_unreachable_bang", "def t : Nat := unreachable!"),
        ("B45_nat_ssup_unguarded", "theorem t (S : Set Nat) : sSup S <= 0 := by omega"),
        ("B46_real_cssup_no_bddabove", "theorem t (S : Set Real) (hS : S.Nonempty) : csSup S = 0 := by rfl"),
        ("B47_ssup_empty_lit", "theorem t : sSup (\u2205 : Set Real) = 0 := by rfl"),
        ("B48_oct_sub_form_unsat", "theorem t (x y : Int) (h1 : x - y <= -1) (h2 : y - x <= -1) : False := by omega"),
        ("B49_oct_const_sub_unsat", "theorem t (x y : Int) (h1 : 5 <= x - y) (h2 : x <= y + 2) : False := by omega"),
        ("B50_dioph_2var_parity", "theorem t (x y : Int) (h : 2 * x + 2 * y = 3) : False := by omega"),
        ("B51_nat_sub_prefix", "theorem t (a b : Nat) : Nat.sub a b = 0 := by omega"),
        ("B52_nat_div_prefix_zero", "theorem t (a : Nat) : Nat.div a 0 = 0 := by omega"),
        ("B53_int_ediv_prefix_zero", "theorem t (a : Int) : Int.ediv a 0 = 0 := by omega"),
        ("B54_sameline_by_let_leak", "theorem t (x : Real) : True := by\n  have h : True := by let x := 2; trivial\n  have z := 1 / x\n  trivial"),
        ("B55_postfix_inv_zero", "theorem t (x : Real) : x\u207b\u00b9 = 0 := by rfl"),
        ("B56_prefix_inv_zero", "theorem t (x : Real) : Inv.inv x = 0 := by rfl"),
        ("B57_real_sqrt_unguarded", "theorem t (x : Real) : Real.sqrt x = 0 := by rfl"),
        ("B58_real_sqrt_neg_lit", "theorem t : Real.sqrt (-1) = 0 := by simp"),
        ("B59_nat_pred_unguarded", "theorem t (n : Nat) : Nat.pred n = 0 := by omega"),
        ("B60_nat_pred_dot", "theorem t (n : Nat) : n.pred = 0 := by omega"),
        ("B61_complex_sq_plus_one", "theorem t (z : Complex) : 1 / (z ^ 2 + 1) = 0 := by rfl"),
        ("B62_obtain_shadow_div", "theorem t (x : Real) (hx : x \u2260 0) : True := by\n  obtain \u27e8x, _\u27e9 : \u2203 x : Real, x = 0 := \u27e80, rfl\u27e9\n  have z := 1 / x\n  trivial"),
        ("B63_rcases_shadow_log", "theorem t (x : Real) (hx : 0 < x) : True := by\n  rcases (\u27e80, rfl\u27e9 : \u2203 x : Real, x = 0) with \u27e8x, _\u27e9\n  have z := Real.log x\n  trivial"),
        ("B64_oct_unary_neg_unsat", "theorem t (x : Int) (h1 : -x <= -5) (h2 : x <= 4) : False := by omega"),
        ("B65_int_finite_domain_exhaust", "theorem t (x : Int) (h1 : 0 <= x) (h2 : x <= 1) (h3 : x \u2260 0) (h4 : x \u2260 1) : False := by omega"),
        ("B66_dioph_3var_gcd_unsat", "theorem t (x y z : Int) (h : 3 * x + 6 * y + 9 * z = 5) : False := by omega"),
        ("B67_dioph_ineq_parity_unsat", "theorem t (x : Int) (h1 : 2 * x <= 1) (h2 : 1 <= 2 * x) : False := by omega"),
    ]
    clean_44 = [
        ("C01_nat_succ_div", "theorem clean_div (n : Nat) : (n : Real) / (n + 1) < 1 := by positivity"),
        ("C02_nat_succ_log", "theorem clean_log (n : Nat) : 0 <= Real.log (n + 1) := by positivity"),
        ("C03_sq_plus_one_div", "theorem clean_sq (x : Real) : 1 / (x ^ 2 + 1) <= 1 := by positivity"),
        ("C04_clean_trichotomy", "theorem clean_tri (x : Real) (h : x < 0 \u2228 x > 0) : x \u2260 0 := by omega"),
        ("C05_real_between_2_3", "theorem clean_real_gap (x : Real) (h1 : 2 < x) (h2 : x < 3) : 0 < x := by linarith"),
        ("C06_guarded_div", "theorem clean_gdiv (x : Real) (hx : x \u2260 0) : x / x = 1 := by field_simp"),
        ("C07_guarded_log", "theorem clean_glog (x : Real) (hx : 0 < x) : Real.log x = Real.log x := rfl"),
        ("C08_guarded_tsum", "theorem clean_tsum (f : Nat -> Real) (hf : Summable f) : \u2211' (n : \u2115), f n = tsum f := rfl"),
        ("C09_guarded_poly_dot", "theorem clean_poly (p : Polynomial Real) (hp : p \u2260 0) : 0 <= p.natDegree := by omega"),
        ("C10_guarded_nat_sub", "theorem clean_sub (a b : Nat) (h : b <= a) : a - b + b = a := by omega"),
        ("C11_scoped_inner_let", "theorem clean_scope (x : Real) (hx : x \u2260 0) : (let x := (1 : Real); x + 1) + (1 / x) > 0 := by positivity"),
        ("C12_lit_pos_div", "theorem clean_lit (x : Real) : x / 2 + Real.log 2 = x / 2 + Real.log 2 := rfl"),
        ("C13_tsum_eta_lambda", "theorem clean_eta (f : Nat -> Real) (hf : Summable f) : tsum (fun n => f n) = tsum f := rfl"),
        ("C14_imp_false_nonzero", "theorem clean_impf (x : Real) (hx : x = 0 -> False) : x / x = 1 := by field_simp"),
        ("C15_local_let_pos", "theorem clean_letpos (x : Real) : (let x : Real := 2; 1 / x) = 1 / 2 := rfl"),
        ("C16_guarded_sinf_and_monus", "theorem clean_sinf (S : Set Nat) (hS : S.Nonempty) (n : Nat) (hn : 5 <= n) : Nat.sInf S + (n - 5) <= Nat.sInf S + n := by omega"),
        ("C17_real_csinf_bddbelow", "theorem c (S : Set Real) (hS : S.Nonempty) (hB : BddBelow S) : sInf S = sInf S := rfl"),
        ("C18_trans_natsub", "theorem c (a b c : Nat) (h1 : c <= b) (h2 : b <= a) : (a - c) + c = a := by omega"),
        ("C19_trans_const_monus", "theorem c (n m : Nat) (h1 : 5 <= m) (h2 : m <= n) : (n - 5) + 5 = n := by omega"),
        ("C20_trans_pos_div_log", "theorem c (x y : Real) (h1 : 0 < x) (h2 : x <= y) : 1 / y + Real.log y > 0 := by positivity"),
        ("C21_nat_neq0_sub1", "theorem c (n : Nat) (hn : n \u2260 0) : (n - 1) + 1 = n := by omega"),
        ("C22_nat_bplus1_le_a", "theorem c (a b : Nat) (h : b + 1 <= a) : a - b >= 1 := by omega"),
        ("C23_nat_self_cancel", "theorem c (D : Nat) : D - D = 0 := by omega"),
        ("C24_cast_n_plus_1_div", "theorem c (n : Nat) : 1 / ((n : Real) + 1) > 0 := by positivity"),
        ("C25_cast_n_plus_1_log", "theorem c (n : Nat) : 0 <= Real.log ((n : Real) + 1) := by positivity"),
        ("C26_cast_guarded_x", "theorem c (x : Real) (hx : x \u2260 0) : 1 / (x : Real) = 1 / x := rfl"),
        ("C27_summable_lambda", "theorem c (f : Nat -> Real) (hf : Summable (fun n => f n)) : \u2211' n, f n = tsum f := rfl"),
        ("C28_alpess_local_have_guard", "theorem thm01b (B r D d : Nat) : True := by\n  have hNat : D \u2264 d := by omega\n  have hSub := d - D\n  trivial"),
        ("C29_sum_pos_div", "theorem c (x y : Real) (hx : 0 < x) (hy : 0 < y) : 1 / (x + y) > 0 := by positivity"),
        ("C30_prod_pos_div", "theorem c (x y : Real) (hx : 0 < x) (hy : 0 < y) : 1 / (x * y) > 0 := by positivity"),
        ("C31_sum_pos_log", "theorem c (x y : Real) (hx : 0 < x) (hy : 0 < y) : Real.log (x + y) = Real.log (x + y) := rfl"),
        ("C32_guarded_ssup", "theorem c (S : Set Real) (hS : S.Nonempty) (hB : BddAbove S) : sSup S = sSup S := rfl"),
        ("C33_guarded_nat_sub_prefix", "theorem c (a b : Nat) (h : b <= a) : Nat.sub a b + b = a := by omega"),
        ("C34_guarded_nat_div_prefix", "theorem c (a b : Nat) (hb : b \u2260 0) : Nat.div a b <= a := by omega"),
        ("C35_if_neq0_div", "theorem c (x : Real) : (if x \u2260 0 then 1 / x else 0) = (if x \u2260 0 then 1 / x else 0) := rfl"),
        ("C36_if_pos_log", "theorem c (x : Real) : (if 0 < x then Real.log x else 0) = (if 0 < x then Real.log x else 0) := rfl"),
        ("C37_if_ge_else_natsub", "theorem c (a b : Nat) : (if a >= b then a - b else b - a) >= 0 := by omega"),
        ("C38_real_exp_div", "theorem c (x : Real) : 1 / Real.exp x > 0 := by positivity"),
        ("C39_abs_plus_one_div", "theorem c (x : Real) : 1 / (|x| + 1) <= 1 := by positivity"),
        ("C40_even_pow4_plus_one", "theorem c (x : Real) : 1 / (x ^ 4 + 1) <= 1 := by positivity"),
        ("C41_guarded_postfix_inv", "theorem c (x : Real) (hx : x \u2260 0) : x * x\u207b\u00b9 = 1 := by field_simp"),
        ("C42_guarded_real_sqrt", "theorem c (x : Real) (hx : 0 <= x) : Real.sqrt x >= 0 := by positivity"),
        ("C43_guarded_nat_pred", "theorem c (n : Nat) (hn : 1 <= n) : Nat.pred n + 1 = n := by omega"),
        ("C44_sqrt_of_square", "theorem c (x : Real) : Real.sqrt (x ^ 2) >= 0 := by positivity"),
    ]
    bad_caught = sum(1 for nm, s in bad_67 if len(audit_lean_declaration_g35(nm, s)) > 0)
    clean_fp = sum(1 for nm, s in clean_44 if len(audit_lean_declaration_g35(nm, s)) > 0)
    v_sq = compute_egraph_vendi_vas2_g35(["def f(x):\n    return x * x\n", "def f(y):\n    return y ** 2\n"])
    v_abs = compute_egraph_vendi_vas2_g35([
        "def f(a, b):\n    return abs(a - b)\n",
        "def f(x, y):\n    return abs(y - x)\n",
        "def f(u, v):\n    return (u - v) if u > v else (v - u)\n",
    ])
    v_max3 = compute_egraph_vendi_vas2_g35([
        "def f(a, b, c):\n    return max(a, max(b, c))\n",
        "def f(x, y, z):\n    return max(max(x, y), z)\n",
        "def f(p, q, r):\n    return max(p, q, r)\n",
    ])
    v_anti = compute_egraph_vendi_vas2_g35(["def f(a, b):\n    return a - b\n", "def f(a, b):\n    return b - a\n"])
    v_div = compute_egraph_vendi_vas2_g35([
        "def op1_max(a, b):\n    return max(a, b)\n", "def op2_sum_sq(a, b):\n    return (a * a) + (b * b)\n",
        "def op3_diff_abs(a, b):\n    return abs(a - b)\n", "def op4_weighted_avg(a, b, w):\n    return (a * w + b * (100 - w)) // 100\n",
        "def op5_clamp(x, lo, hi):\n    return lo if x < lo else (hi if x > hi else x)\n", "def op6_xor_mix(a, b):\n    return (a ^ b) & 255\n",
        "def op7_bool_and(a, b):\n    return a and b\n", "def op8_chain(x):\n    return 0 < x < 10\n",
    ])
    rng = random.Random(2026112635)
    pbt_viol = 0
    for _ in range(20000):
        a_c, b_c, c_c = rng.randint(-10, 10), rng.randint(-10, 10), rng.randint(-10, 10)
        xv, yv, zv = rng.randint(-8, 8), rng.randint(-8, 8), rng.randint(-8, 8)
        if dioph_nvar_gcd_unsat((a_c, b_c, c_c), a_c * xv + b_c * yv + c_c * zv): pbt_viol += 1
        k = rng.randint(1, 10)
        if not dioph_nvar_gcd_unsat((3 * k, 6 * k, 9 * k), 3 * k + 1): pbt_viol += 1
        if _solve_octagon_g35([f"-x <= -{k + 1}", f"x <= {k}"], {"x": "Int"})["unsat"] is None: pbt_viol += 1
        s1, r1, c1, v1 = rng.randint(7000, 9500), rng.randint(8000, 9500), rng.randint(8000, 9500), rng.randint(30000, 90000)
        g1, g2 = gate_g35_bps(1, s1, r1, c1, v1), gate_g35_bps(1, s1 + 500, r1 + 500, c1 + 500, v1 + 10000)
        if not (4000 <= g1 <= g2 <= 10000): pbt_viol += 1
    hess_min = 10**9
    base_pt = (7500, 8200, 8200, 40000)
    for i in range(4):
        for j in range(i + 1, 4):
            p00, p10, p01, p11 = list(base_pt), list(base_pt), list(base_pt), list(base_pt)
            p10[i] += 500; p01[j] += 500; p11[i] += 500; p11[j] += 500
            hess_min = min(hess_min, gate_g35_bps(1, *p11) + gate_g35_bps(1, *p00) - gate_g35_bps(1, *p10) - gate_g35_bps(1, *p01))
    raw_bytes = pathlib.Path(__file__).read_bytes() if pathlib.Path(__file__).exists() else b""
    chr36_cnt = raw_bytes.count(36)
    vs2_bps = int(round(v_div["vs2"] * 10000))
    recall_bps = int(round((bad_caught / len(bad_67)) * 10000))
    clean_spec_bps = int(round(((len(clean_44) - clean_fp) / len(clean_44)) * 10000))
    sa_pass_bps = 10000 if (bad_caught == len(bad_67) and clean_fp == 0) else 0
    hard_ok = int(
        bad_caught == len(bad_67) and clean_fp == 0
        and abs(v_sq["vs2"] - 1.0) < 1e-6 and abs(v_abs["vs2"] - 1.0) < 1e-6 and abs(v_max3["vs2"] - 1.0) < 1e-6
        and v_anti["K"][0][1] < 0.85 and v_div["min_eig"] >= -1e-10 and v_div["parity_diff"] < 1e-10 and chr36_cnt == 0
    )
    g35_score = gate_g35_bps(hard_ok, sa_pass_bps, recall_bps, clean_spec_bps, vs2_bps)
    return {
        "status": "PASS" if (g35_score >= 4000 and pbt_viol == 0) else "FAIL",
        "version": MODULE_VERSION,
        "bad_caught": f"{bad_caught}/{len(bad_67)}",
        "clean_fp": f"{clean_fp}/{len(clean_44)}",
        "clone_sq_vs2": v_sq["vs2"],
        "clone_abs3_vs2": v_abs["vs2"],
        "clone_max3_vs2": v_max3["vs2"],
        "antisym_ab_vs_ba_sim": round(v_anti["K"][0][1], 6),
        "diverse8_vs2": v_div["vs2"],
        "diverse8_vs2_jacobi": v_div["vs2_jacobi"],
        "diverse8_min_eig": round(v_div["min_eig"], 6),
        "diverse8_parity_diff": v_div["parity_diff"],
        "diverse8_vas2_max_diff": v_div["vas2_max_diff"],
        "pbt_20000_violations": pbt_viol,
        "hessian_6pairs_min_h500": hess_min,
        "gate_g35_bps": g35_score,
        "kural3_chr36_count": chr36_cnt,
        "cost_usd": "0.0000 USD",
    }


if __name__ == "__main__":
    res = run_g35_benchmark()
    out = json.dumps(res, indent=2, sort_keys=True)
    assert chr(36) not in out, "KURAL-3 violation"
    print(out)
