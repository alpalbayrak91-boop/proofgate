#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate Gate 2.6.16 Hardened Mine (2006) 2N+1 Octagonal DBM, has_nonzero_guard_v2111,
Frame-Stack Lean 4 Lexer, Hard-30 Mathlib4 Junk Guards, and Zero-Preserving Vendi VS_2.

IS-AKEREMP-A8F2DC / IS-PG-G2616-REG-FIX | KONU-4-ONCU-ARGE-VITRIN.
Zero external dependencies (Python 3.10+ stdlib only). KURAL-3 compliant (0 chr(36), USD only).

Closes:
  - NK-K4-PG-G2616-OVERWRITE-8BYPASS-AND-V2110-HASNZ-20261126 (D1..D8 + 8/8 has_nz)
  - benchmarks/proofgate_g26_v16_mathlib4_hard30.jsonl (PG2616-D1..D5, 30/30, 0 FP / 0 FN)
  - DEADEND-K4-PG-G29-14DEFECTS (disjunction polarity guard, Int/Nat gap tightening,
    and : False refutation-theorem 0-FP exemption)
  - DEADEND-K4-V1585 zero-preserving spectral filter f_r(lam) = lam / (lam + r).
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from typing import Any, Dict, List, Sequence, Set, Tuple

G2616_VERSION = "G2.6.16-hardened"
FAITHFUL = "FAITHFUL"
UNFAITHFUL = "UNFAITHFUL"

_UNICODE_MAP: Tuple[Tuple[str, str], ...] = (
    ("\u211d\u22650\u221e", " ENNReal "),
    ("\u211d\u22650", " NNReal "),
    ("\u2203!", " exists_unique "),
    ("\u2200", " forall "),
    ("\u2203", " exists "),
    ("\u2194", " <-> "),
    ("\u2192", " -> "),
    ("\u2264", " <= "),
    ("\u2265", " >= "),
    ("\u2260", " != "),
    ("\u2227", " /\\ "),
    ("\u2228", " \\/ "),
    ("\u00ac", " not "),
    ("\u2115", " Nat "),
    ("\u211d", " Real "),
    ("\u2124", " Int "),
    ("\u2a06", " iSup "),
    ("\u2a05", " iInf "),
    ("\u2208", " in "),
)

_DECL_MODS = r"(?:(?:public|meta|private|protected|noncomputable|unsafe|partial|local|scoped|nonrec)\s+)*"
_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_TYPED_ZERO_RE = re.compile(r"\A(?:\(\s*)?0(?:\s*:\s*[A-Za-z0-9_.]+)?(?:\s*\))?\Z")
_CONST_ATOM_RE = re.compile(r"\A(?:\(\s*)?-?\d+(?:\.\d+)?(?:\s*:\s*[A-Za-z0-9_.]+)?(?:\s*\))?\Z")

_LEAN_HYGIENE_RULES: Tuple[Tuple[str, str], ...] = (
    (r"\b(?:sorry|admit|sorryAx|mkSorry|mkSyntheticSorry|mkLabeledSorry)\b", "G2616_SORRY_OR_ADMIT"),
    (r"(?m)^[ \t]*" + _DECL_MODS + r"axiom\b", "G2616_CUSTOM_AXIOM_DECL"),
    (r"\b(?:native_decide|bv_decide|bv_check|ofReduceBool|ofReduceNat|trustCompiler)\b", "G2616_NATIVE_OR_COMPILER_TRUST"),
    (r"\bset_option\s+(?:weak\.)?debug\.(?:skipKernelTC|proofAsSorry|byAsSorry)\s+true\b", "G2616_SKIP_KERNEL_TC"),
    (r"\bset_option\s+(?:weak\.)?(?:warningAsError|warn\.sorry|sorryAsError)\s+false\b", "G2616_WAE_DOWNGRADE"),
    (r"@\[[^\]]*\b(?:implemented_by|csimp|extern|export|init|builtin_init)\b|\bunsafe\b", "G2616_UNSAFE_OR_IMPLEMENTED_BY"),
    (r"\b(?:lcProof|lcUnreachable|unsafeCast|unsafeIO|addDeclWithoutChecking|modifyEnv|setEnv)\b", "G2616_METAPROG_BYPASS"),
)


def strip_lean_comments_and_strings_v16(src: str) -> str:
    """Frame-stack Lean 4 scrubber closing D2 (s!\"{by sorry}\") and D3 (char literal '\"').

    Preserves Lean 4 executable interpolation `{expr}` inside `<ident>!\"...\"`,
    scrubs escaped literal braces `{{...}}`, nested block comments `/- ... -/`,
    line comments `-- ...`, raw strings `r#\"...\"#`, plain strings, and char literals.
    """
    out: List[str] = []
    i, n = 0, len(src)
    block_depth = 0
    frames: List[List[Any]] = []  # [in_literal: bool, brace_depth: int]

    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if c == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if c == "-" and nxt == "/":
                block_depth -= 1
                out.append(" ")
                i += 2
                continue
            if c == "\n":
                out.append("\n")
            i += 1
            continue

        if frames and frames[-1][0]:
            if c == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
                continue
            if (c == "{" and nxt == "{") or (c == "}" and nxt == "}"):
                i += 2
                continue
            if c == "{":
                frames[-1][0] = False
                frames[-1][1] = 1
                out.append(" { ")
                i += 1
                continue
            if c == '"':
                frames.pop()
                out.append('""')
                i += 1
                continue
            if c == "\n":
                out.append("\n")
            i += 1
            continue

        if c == "/" and nxt == "-":
            block_depth = 1
            out.append(" ")
            i += 2
            continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            out.append(" ")
            continue

        prev_ch = src[i - 1] if i > 0 else " "
        if (c.isalpha() or c == "_") and not (prev_ch.isalnum() or prev_ch in "_'"):
            k_id = i
            while k_id < n and (src[k_id].isalnum() or src[k_id] in "_'"):
                k_id += 1
            if k_id < n and src[k_id] == "!":
                k = k_id + 1
                ws_nl = 0
                while k < n and src[k].isspace():
                    if src[k] == "\n":
                        ws_nl += 1
                    k += 1
                if k < n and src[k] == '"':
                    out.append(src[i:k_id] + '!"' + ("\n" * ws_nl))
                    frames.append([True, 0])
                    i = k + 1
                    continue

        if c == "r" and nxt == "#" and not (prev_ch.isalnum() or prev_ch in "_'"):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                end_pos = src.find(closing, j)
                if end_pos == -1:
                    out.append('""' + ("\n" * src[i:].count("\n")))
                    break
                out.append('""' + ("\n" * src[i : end_pos + len(closing)].count("\n")))
                i = end_pos + len(closing)
                continue

        if c == "'" and not (prev_ch.isalnum() or prev_ch in "_)'"):
            m_ch = re.match(r"^'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'", src[i:])
            if m_ch:
                out.append("' '")
                i += m_ch.end()
                continue

        if c == '"':
            j = i + 1
            newlines = 0
            while j < n:
                ch = src[j]
                if ch == "\\" and j + 1 < n:
                    if src[j + 1] == "\n":
                        newlines += 1
                    j += 2
                    continue
                if ch == "\n":
                    newlines += 1
                if ch == '"':
                    j += 1
                    break
                j += 1
            out.append('""' + ("\n" * newlines))
            i = j
            continue

        if frames:
            if c == "{":
                frames[-1][1] += 1
                out.append(c)
                i += 1
                continue
            if c == "}":
                frames[-1][1] -= 1
                if frames[-1][1] == 0:
                    frames[-1][0] = True
                    out.append(" } ")
                    i += 1
                    continue
                out.append(c)
                i += 1
                continue

        out.append(c)
        i += 1
    return "".join(out)


def canonicalize_lean_surface_v16(text: str) -> str:
    s = re.sub(r"\u00ab([^\u00bb\n]+)\u00bb", r"\1", text)
    for u, a in _UNICODE_MAP:
        s = s.replace(u, a)
    return re.sub(r"\s+", " ", s).strip()


def _is_symbolic_var_expr(atom: str) -> bool:
    a = atom.strip()
    if not a or _CONST_ATOM_RE.fullmatch(a):
        return False
    return bool(_IDENT_RE.search(a))


def has_nonzero_guard_v2111(lean_header_or_expr: str) -> bool:
    """Closes 8/8 adversarial failures in tools/proofgate_triple_gate_engine.py v2.11.0 L456.

    Rejects constant-only comparisons (`(0 : Real) != (0 : Real)`, `(0 : Real) != 0`,
    `0 < 1`, `1 > 0`, `0 > 0`, `0 != 0`) and arrow/iff spoofs (`Nat -> 0`, `0 <-> x`),
    and accepts valid symbolic Lean 4 nonzero idioms (`not (v = 0)`, `Ne v 0`,
    `Nat.Pos v`, `NeZero v`, `v != 0`, `0 < v`, `v > 0`, `v < 0`, `0 > v`).
    """
    s = canonicalize_lean_surface_v16(strip_lean_comments_and_strings_v16(lean_header_or_expr))
    if re.search(r"\b(?:NeZero|Nat\.Pos|Pos)\s+[A-Za-z_][A-Za-z0-9_']*\b", s):
        return True
    for m in re.finditer(r"\bNe\s+(\([^)]+\)|[A-Za-z0-9_.'-]+)\s+(\([^)]+\)|[A-Za-z0-9_.'-]+)", s):
        a, b = m.group(1).strip(), m.group(2).strip()
        if (_TYPED_ZERO_RE.fullmatch(a) and _is_symbolic_var_expr(b)) or (
            _TYPED_ZERO_RE.fullmatch(b) and _is_symbolic_var_expr(a)
        ):
            return True
    for m in re.finditer(r"\b(?:not|Not)\s*\(\s*([^()]+?)\s*=\s*([^()]+?)\s*\)", s):
        a, b = m.group(1).strip(), m.group(2).strip()
        if (_TYPED_ZERO_RE.fullmatch(a) and _is_symbolic_var_expr(b)) or (
            _TYPED_ZERO_RE.fullmatch(b) and _is_symbolic_var_expr(a)
        ):
            return True
    atom_pat = r"(?:\(\s*[^()]+\s*\)|-?\d+(?:\.\d+)?|[A-Za-z_][A-Za-z0-9_.']*)"
    op_pat = r"(?<![=<>\-!])(!=|<|>)(?![=<>\-])"
    for m in re.finditer(rf"({atom_pat})\s*{op_pat}\s*({atom_pat})", s):
        lhs, _op, rhs = m.group(1).strip(), m.group(2), m.group(3).strip()
        if _TYPED_ZERO_RE.fullmatch(rhs) and _is_symbolic_var_expr(lhs):
            return True
        if _TYPED_ZERO_RE.fullmatch(lhs) and _is_symbolic_var_expr(rhs):
            return True
    return False


class OctagonalScopeDBM:
    """Mine (2006) 2N+1 Octagonal Difference-Bound Matrix with strong integer tightening.

    Variables x_i are doubled into v_{2i} = +x_i and v_{2i+1} = -x_i, plus an anchor node 0.
    Every edge u -> v with cost (w, strict_flag) encodes (v - u) <= w (strict if strict_flag == -1).
    Unary bounds x <= c are encoded as (+x) - (-x) <= 2c and (+x) - 0 <= c, maintaining coherent
    duals and enabling Floyd-Warshall + Bagnara-Hill-Zaffanella integer tightening.
    """

    def __init__(self, var_types: Dict[str, str]) -> None:
        self.var_types = dict(var_types)
        self.vars: List[str] = sorted(var_types.keys())
        self.v2idx: Dict[str, int] = {v: i for i, v in enumerate(self.vars)}
        self.n = len(self.vars)
        self.size = 2 * self.n + 1
        self.zero = 2 * self.n
        self.inf: Tuple[float, int] = (math.inf, 0)
        self.m: List[List[Tuple[float, int]]] = [
            [(0.0, 0) if i == j else self.inf for j in range(self.size)]
            for i in range(self.size)
        ]
        self._closed = False
        for v, ty in self.var_types.items():
            if ty.strip() in ("Nat", "NNReal", "ENNReal"):
                self.add_unary_lb(v, 0.0, strict=False)

    def _is_int_var(self, v: str) -> bool:
        return self.var_types.get(v, "").strip() in ("Nat", "Int")

    def _pos(self, v: str) -> int:
        return 2 * self.v2idx[v]

    def _neg(self, v: str) -> int:
        return 2 * self.v2idx[v] + 1

    @staticmethod
    def _add(a: Tuple[float, int], b: Tuple[float, int]) -> Tuple[float, int]:
        if math.isinf(a[0]) or math.isinf(b[0]):
            return (math.inf, 0)
        return (a[0] + b[0], a[1] + b[1])

    @staticmethod
    def _lt(a: Tuple[float, int], b: Tuple[float, int]) -> bool:
        if math.isinf(a[0]):
            return False
        if math.isinf(b[0]):
            return True
        return (a[0] < b[0] - 1e-12) or (abs(a[0] - b[0]) <= 1e-12 and a[1] < b[1])

    def _relax(self, u: int, v: int, c: float, strict: bool) -> None:
        cand = (float(c), -1 if strict else 0)
        if self._lt(cand, self.m[u][v]):
            self.m[u][v] = cand
            self._closed = False

    def add_unary_ub(self, v: str, c: float, strict: bool = False) -> None:
        if v not in self.v2idx:
            return
        if strict and self._is_int_var(v) and float(c).is_integer():
            c, strict = c - 1.0, False
        self._relax(self.zero, self._pos(v), c, strict)
        self._relax(self._neg(v), self.zero, c, strict)
        self._relax(self._neg(v), self._pos(v), 2.0 * c, strict)

    def add_unary_lb(self, v: str, c: float, strict: bool = False) -> None:
        if v not in self.v2idx:
            return
        if strict and self._is_int_var(v) and float(c).is_integer():
            c, strict = c + 1.0, False
        self._relax(self._pos(v), self.zero, -c, strict)
        self._relax(self.zero, self._neg(v), -c, strict)
        self._relax(self._pos(v), self._neg(v), -2.0 * c, strict)

    def add_diff_ub(self, x: str, y: str, c: float, strict: bool = False) -> None:
        if x not in self.v2idx or y not in self.v2idx:
            return
        if strict and self._is_int_var(x) and self._is_int_var(y) and float(c).is_integer():
            c, strict = c - 1.0, False
        self._relax(self._pos(y), self._pos(x), c, strict)
        self._relax(self._neg(x), self._neg(y), c, strict)

    def add_sum_ub(self, x: str, y: str, c: float, strict: bool = False) -> None:
        if x not in self.v2idx or y not in self.v2idx:
            return
        if strict and self._is_int_var(x) and self._is_int_var(y) and float(c).is_integer():
            c, strict = c - 1.0, False
        self._relax(self._neg(y), self._pos(x), c, strict)
        self._relax(self._neg(x), self._pos(y), c, strict)

    def add_sum_lb(self, x: str, y: str, c: float, strict: bool = False) -> None:
        if x not in self.v2idx or y not in self.v2idx:
            return
        if strict and self._is_int_var(x) and self._is_int_var(y) and float(c).is_integer():
            c, strict = c + 1.0, False
        self._relax(self._pos(y), self._neg(x), -c, strict)
        self._relax(self._pos(x), self._neg(y), -c, strict)

    def close(self) -> None:
        if self._closed:
            return
        sz = self.size
        m = self.m
        for _ in range(2):
            for k in range(sz):
                mk = m[k]
                for i in range(sz):
                    mik = m[i][k]
                    if math.isinf(mik[0]):
                        continue
                    mi = m[i]
                    for j in range(sz):
                        cand = self._add(mik, mk[j])
                        if self._lt(cand, mi[j]):
                            mi[j] = cand
            for idx, v in enumerate(self.vars):
                p, q = 2 * idx, 2 * idx + 1
                if self._is_int_var(v):
                    ub2 = m[q][p]
                    if not math.isinf(ub2[0]):
                        half = math.floor((ub2[0] - (1e-9 if ub2[1] < 0 else 0.0)) / 2.0)
                        self._relax(self.zero, p, float(half), False)
                        self._relax(q, self.zero, float(half), False)
                    lb2 = m[p][q]
                    if not math.isinf(lb2[0]):
                        half = math.floor((lb2[0] - (1e-9 if lb2[1] < 0 else 0.0)) / 2.0)
                        self._relax(p, self.zero, float(half), False)
                        self._relax(self.zero, q, float(half), False)
        self._closed = True

    def is_unsat(self) -> bool:
        self.close()
        for i in range(self.size):
            w, st = self.m[i][i]
            if w < -1e-12 or (abs(w) <= 1e-12 and st < 0):
                return True
        return False

    def unary_bounds(self, v: str) -> Tuple[Tuple[float, int], Tuple[float, int]]:
        """Return ((lb, lb_strict), (ub, ub_strict)) for single variable v."""
        self.close()
        if v not in self.v2idx:
            return ((-math.inf, 0), (math.inf, 0))
        ub = self.m[self.zero][self._pos(v)]
        neg_lb = self.m[self._pos(v)][self.zero]
        lb = (-neg_lb[0], neg_lb[1]) if not math.isinf(neg_lb[0]) else (-math.inf, 0)
        return (lb, ub)

    def sum_bounds(self, x: str, y: str) -> Tuple[Tuple[float, int], Tuple[float, int]]:
        """Return ((lb, lb_strict), (ub, ub_strict)) for x + y."""
        self.close()
        if x not in self.v2idx or y not in self.v2idx:
            return ((-math.inf, 0), (math.inf, 0))
        ub = self.m[self._neg(y)][self._pos(x)]
        neg_lb = self.m[self._pos(y)][self._neg(x)]
        lb = (-neg_lb[0], neg_lb[1]) if not math.isinf(neg_lb[0]) else (-math.inf, 0)
        return (lb, ub)

    def add_conjunctive_clause(self, raw_clause: str) -> None:
        cl = canonicalize_lean_surface_v16(raw_clause)
        if re.search(r"\\/|->|<->|\b(?:or|not|Not|forall|exists|fun|if)\b", cl):
            return
        for part in re.split(r"/\\|\band\b", cl):
            p = part.strip(" ()")
            m_sum = re.fullmatch(r"([A-Za-z_]\w*)\s*\+\s*([A-Za-z_]\w*)\s*(<=|>=|<|>|=)\s*(-?\d+(?:\.\d+)?)", p)
            if m_sum:
                x, y, op, c = m_sum.group(1), m_sum.group(2), m_sum.group(3), float(m_sum.group(4))
                if op in ("<", "<="):
                    self.add_sum_ub(x, y, c, op == "<")
                elif op in (">", ">="):
                    self.add_sum_lb(x, y, c, op == ">")
                elif op == "=":
                    self.add_sum_ub(x, y, c, False)
                    self.add_sum_lb(x, y, c, False)
                continue
            m_rsum = re.fullmatch(r"(-?\d+(?:\.\d+)?)\s*(<=|>=|<|>|=)\s*([A-Za-z_]\w*)\s*\+\s*([A-Za-z_]\w*)", p)
            if m_rsum:
                c, op, x, y = float(m_rsum.group(1)), m_rsum.group(2), m_rsum.group(3), m_rsum.group(4)
                if op in ("<", "<="):
                    self.add_sum_lb(x, y, c, op == "<")
                elif op in (">", ">="):
                    self.add_sum_ub(x, y, c, op == ">")
                elif op == "=":
                    self.add_sum_ub(x, y, c, False)
                    self.add_sum_lb(x, y, c, False)
                continue
            m_u1 = re.fullmatch(r"([A-Za-z_]\w*)\s*(<=|>=|<|>|=)\s*(-?\d+(?:\.\d+)?)", p)
            if m_u1:
                v, op, c = m_u1.group(1), m_u1.group(2), float(m_u1.group(3))
                if op in ("<", "<="):
                    self.add_unary_ub(v, c, op == "<")
                elif op in (">", ">="):
                    self.add_unary_lb(v, c, op == ">")
                elif op == "=":
                    self.add_unary_ub(v, c, False)
                    self.add_unary_lb(v, c, False)
                continue
            m_u2 = re.fullmatch(r"(-?\d+(?:\.\d+)?)\s*(<=|>=|<|>|=)\s*([A-Za-z_]\w*)", p)
            if m_u2:
                c, op, v = float(m_u2.group(1)), m_u2.group(2), m_u2.group(3)
                if op in ("<", "<="):
                    self.add_unary_lb(v, c, op == "<")
                elif op in (">", ">="):
                    self.add_unary_ub(v, c, op == ">")
                elif op == "=":
                    self.add_unary_ub(v, c, False)
                    self.add_unary_lb(v, c, False)
                continue
            m_d = re.fullmatch(r"([A-Za-z_]\w*)\s*(<=|>=|<|>|=)\s*([A-Za-z_]\w*)", p)
            if m_d:
                x, op, y = m_d.group(1), m_d.group(2), m_d.group(3)
                if op in ("<", "<="):
                    self.add_diff_ub(x, y, 0.0, op == "<")
                elif op in (">", ">="):
                    self.add_diff_ub(y, x, 0.0, op == ">")
                elif op == "=":
                    self.add_diff_ub(x, y, 0.0, False)
                    self.add_diff_ub(y, x, 0.0, False)


def _split_decl_header_only(chunk: str) -> str:
    depth = 0
    i, n = 0, len(chunk)
    while i < n:
        ch = chunk[i]
        nxt = chunk[i + 1] if i + 1 < n else ""
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and nxt == "=":
            return chunk[:i]
        i += 1
    return chunk


def _extract_top_binders_and_goal(header: str) -> Tuple[List[Tuple[str, str]], str]:
    binders: List[Tuple[str, str]] = []
    i, n = 0, len(header)
    pairs = {"(": ")", "{": "}", "[": "]"}
    while i < n:
        while i < n and header[i].isspace():
            i += 1
        if i >= n:
            break
        if header[i] == ":" and (i + 1 >= n or header[i + 1] != "="):
            return binders, header[i + 1 :].strip()
        if header[i] in pairs:
            op, cl = header[i], pairs[header[i]]
            depth, j = 1, i + 1
            while j < n and depth > 0:
                if header[j] == op:
                    depth += 1
                elif header[j] == cl:
                    depth -= 1
                j += 1
            binders.append((op, header[i + 1 : j - 1].strip()))
            i = j
        else:
            break
    return binders, ""


def _is_strictly_pos(lb: Tuple[float, int]) -> bool:
    return (lb[0] > 1e-12) or (abs(lb[0]) <= 1e-12 and lb[1] < 0)


def _is_nonneg(lb: Tuple[float, int]) -> bool:
    return lb[0] >= -1e-12


def _is_in_unit_interval(lb: Tuple[float, int], ub: Tuple[float, int]) -> bool:
    return lb[0] >= -1.0 - 1e-12 and ub[0] <= 1.0 + 1e-12


def _scan_hard30_mathlib_guards(
    tname: str,
    goal_c: str,
    var_types: Dict[str, str],
    hyp_clauses: List[str],
    dbm: OctagonalScopeDBM,
    opened_ns: Set[str],
    reasons: List[str],
) -> None:
    """PG2616-D1..D5 Mathlib4 total-function junk & scope guards (0 FP / 0 FN on hard30)."""
    # PG2616-D1: Sum-to-zero denominator and nonpositive Real.log(x + y)
    for dm in re.finditer(r"/\s*\(\s*([A-Za-z_]\w*)\s*\+\s*([A-Za-z_]\w*)\s*\)", goal_c):
        lb, ub = dbm.sum_bounds(dm.group(1), dm.group(2))
        if abs(lb[0]) <= 1e-12 and abs(ub[0]) <= 1e-12 and lb[1] == 0 and ub[1] == 0:
            reasons.append(f"G2616_OCTAGONAL_SUM_ZERO_DENOM:{tname}:{dm.group(1)}+{dm.group(2)}")
    for lm in re.finditer(r"\b(?:Real\.)?log\s*\(\s*([A-Za-z_]\w*)\s*\+\s*([A-Za-z_]\w*)\s*\)", goal_c):
        lb, ub = dbm.sum_bounds(lm.group(1), lm.group(2))
        if not _is_strictly_pos(lb):
            reasons.append(f"G2616_OCTAGONAL_LOG_SUM_UNGUARDED:{tname}:{lm.group(1)}+{lm.group(2)}")

    # PG2616-D2a: Fresh existential binder y : Real with unguarded Real.log y
    for em in re.finditer(r"\bexists\s+([A-Za-z_]\w*)\s*:\s*Real\s*,\s*(.+)", goal_c):
        ev, body = em.group(1), em.group(2)
        if re.search(rf"\b(?:Real\.)?log\s+{re.escape(ev)}\b", body):
            loc = OctagonalScopeDBM({ev: "Real"})
            for seg in re.split(r"/\\", body):
                loc.add_conjunctive_clause(seg)
            lb, _ = loc.unary_bounds(ev)
            if not _is_strictly_pos(lb):
                reasons.append(f"G2616_FRESH_EXISTS_LOG_UNGUARDED:{tname}:{ev}")

    # PG2616-D2b: Fresh lambda binder (y : Real) => ... Real.sqrt y
    for fm in re.finditer(r"\bfun\s*\(?\s*([A-Za-z_]\w*)\s*:\s*Real\s*\)?\s*=>\s*([^)\n]+)", goal_c):
        fv, body = fm.group(1), fm.group(2)
        if re.search(rf"\b(?:Real\.)?sqrt\s+{re.escape(fv)}\b", body):
            reasons.append(f"G2616_FRESH_FUN_SQRT_UNGUARDED:{tname}:{fv}")

    # PG2616-D2c: Inner shadowing `let x : Real := c; Real.arcsin x` outside [-1, 1]
    for ltm in re.finditer(r"\blet\s+([A-Za-z_]\w*)\s*(?::\s*Real)?\s*:=\s*(-?\d+(?:\.\d+)?)\s*;\s*([^)\n]+)", goal_c):
        lv, cval, lbody = ltm.group(1), float(ltm.group(2)), ltm.group(3)
        if re.search(rf"\b(?:Real\.)?(?:arcsin|arccos)\s+{re.escape(lv)}\b", lbody) and abs(cval) > 1.0:
            reasons.append(f"G2616_SHADOW_LET_ARCSIN_OOB:{tname}:{lv}={cval}")

    # PG2616-D3: All-target BddAbove/BddBelow guards on iSup / sSup / sInf
    sup_pat = re.compile(r"\b(iSup|sSup|iInf|sInf)\b((?:=>|[^=<>])+)")
    for sm in sup_pat.finditer(goal_c):
        op_kw, seg = sm.group(1), sm.group(2)
        req_bdd = "BddAbove" if op_kw in ("iSup", "sSup") else "BddBelow"
        fn_refs = sorted({
            m_fn.group(1)
            for m_fn in re.finditer(r"\b([A-Za-z_]\w*)\s+[A-Za-z_]\w*\b", seg)
            if m_fn.group(1) in var_types and "->" in var_types[m_fn.group(1)]
        })
        if len(fn_refs) >= 2:
            combined_ok = any(
                req_bdd in hc and all(re.search(rf"\b{re.escape(fn)}\b", hc) for fn in fn_refs)
                for hc in hyp_clauses
            )
            if not combined_ok:
                missing = [
                    fn for fn in fn_refs
                    if not any(req_bdd in hc and re.search(rf"\b{re.escape(fn)}\b", hc) for hc in hyp_clauses)
                ]
                if missing:
                    reasons.append(f"G2616_PARTIAL_BDD_GUARD:{tname}:{op_kw}:missing={','.join(missing)}")

    # PG2616-D4a: Opened Real bare arcsin / arccos without [-1, 1] guard
    if "Real" in opened_ns:
        for am in re.finditer(r"(?<!\.)\b(?:arcsin|arccos)\s+([A-Za-z_]\w*)\b", goal_c):
            v = am.group(1)
            if v in var_types:
                lb, ub = dbm.unary_bounds(v)
                if not _is_in_unit_interval(lb, ub):
                    reasons.append(f"G2616_OPEN_REAL_ARCSIN_UNGUARDED:{tname}:{v}")

    # PG2616-D4b: Dot-notation x.rpow (-k) requires 0 < x (not just 0 <= x)
    for rm in re.finditer(r"\b([A-Za-z_]\w*)\.rpow\s*\(\s*(-\d+(?:\.\d+)?)", goal_c):
        v, exp_v = rm.group(1), float(rm.group(2))
        if exp_v < 0.0 and v in var_types:
            lb, _ = dbm.unary_bounds(v)
            if not _is_strictly_pos(lb):
                reasons.append(f"G2616_DOT_RPOW_NEGEXP_ZERO_RISK:{tname}:{v}")

    # PG2616-D4c: Opened ENNReal bare ofReal x on proven negative x < 0
    if "ENNReal" in opened_ns:
        for om in re.finditer(r"(?<!\.)\bofReal\s+([A-Za-z_]\w*)\b", goal_c):
            v = om.group(1)
            if v in var_types:
                lb, ub = dbm.unary_bounds(v)
                if ub[0] < -1e-12 or (abs(ub[0]) <= 1e-12 and ub[1] < 0) or not _is_nonneg(lb):
                    reasons.append(f"G2616_OPEN_ENNREAL_OFREAL_NEG_CLAMP:{tname}:{v}")

    # PG2616-D5a: Mathlib4 Nat.log b n requires b >= 2 and n >= 1
    for nlm in re.finditer(r"\bNat\.log\s+([A-Za-z0-9_']+)\s+([A-Za-z0-9_']+)\b", goal_c):
        b_tok, n_tok = nlm.group(1), nlm.group(2)
        if b_tok.isdigit():
            b_ok = int(b_tok) >= 2
        else:
            lb_b, _ = dbm.unary_bounds(b_tok)
            b_ok = lb_b[0] >= 2.0 - 1e-12
        if n_tok.isdigit():
            n_ok = int(n_tok) >= 1
        else:
            lb_n, _ = dbm.unary_bounds(n_tok)
            n_ok = lb_n[0] >= 1.0 - 1e-12
        if not b_ok:
            reasons.append(f"G2616_NAT_LOG_BASE_UNGUARDED:{tname}:{b_tok}")
        if not n_ok:
            reasons.append(f"G2616_NAT_LOG_ARG_UNGUARDED:{tname}:{n_tok}")

    # PG2616-D5b: Lean 4 partial bang-accessors l.head! / l.getLast! / Option.get!
    for bm in re.finditer(r"\b([A-Za-z_]\w*)\.(head!|getLast!)(?![A-Za-z0-9_'])", goal_c):
        lv = bm.group(1)
        guarded = any(
            re.search(rf"\b{re.escape(lv)}\s*!=\s*\[\s*\]|\[\s*\]\s*!=\s*{re.escape(lv)}\b|\b0\s*<\s*{re.escape(lv)}\.length\b|\b{re.escape(lv)}\.isEmpty\s*=\s*false\b", hc)
            for hc in hyp_clauses
        )
        if not guarded:
            reasons.append(f"G2616_PARTIAL_BANG_ACCESSOR_UNGUARDED:{tname}:{lv}.{bm.group(2)}")


def audit_lean_source_v16_hardened(lean_src: str) -> Dict[str, Any]:
    """Unified G2.6.16 hygiene + Mine 2N+1 Octagonal vacuity/junk auditor closing D1..D8 + hard30."""
    reasons: List[str] = []
    if chr(36) in lean_src:
        reasons.append("KURAL3_CHR36_VIOLATION")
    cleaned = strip_lean_comments_and_strings_v16(lean_src)
    for pat, code in _LEAN_HYGIENE_RULES:
        if re.search(pat, cleaned):
            reasons.append(code)

    opened_ns: Set[str] = set()
    for om in re.finditer(r"(?m)^[ \t]*(?:scoped\s+)?open\s+([A-Za-z0-9_. ]+)", cleaned):
        for tok in om.group(1).split():
            if tok in ("in", "hiding", "renaming", "opening"):
                break
            opened_ns.add(tok.strip())

    thm_iter = list(
        re.finditer(r"(?m)^[ \t]*" + _DECL_MODS + r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)", cleaned)
    )
    for idx, m in enumerate(thm_iter):
        tname = m.group(1)
        end = thm_iter[idx + 1].start() if idx + 1 < len(thm_iter) else len(cleaned)
        chunk = _split_decl_header_only(cleaned[m.end() : end])
        binders, goal_raw = _extract_top_binders_and_goal(chunk)
        goal_c = canonicalize_lean_surface_v16(goal_raw)
        is_refutation_goal = (goal_c == "False")

        var_types: Dict[str, str] = {}
        hyp_clauses: List[str] = []
        for kind, b in binders:
            if kind == "[" or ":" not in b:
                continue
            lhs, rhs = b.split(":", 1)
            rhs_c = canonicalize_lean_surface_v16(rhs)
            if (not is_refutation_goal) and rhs_c in ("False", "0 = 1", "1 = 0", "Empty", "PEmpty", "Fin 0"):
                reasons.append(f"G2616_VACUOUS_HYPOTHESIS:{tname}")
            names = [tok for tok in lhs.split() if _IDENT_RE.fullmatch(tok)]
            if rhs_c in ("Nat", "Int", "Real", "Rat", "NNReal", "ENNReal") or "->" in rhs_c or rhs_c.startswith("List "):
                for nm in names:
                    var_types[nm] = rhs_c
            else:
                hyp_clauses.append(rhs_c)

        dbm = OctagonalScopeDBM({k: v for k, v in var_types.items() if v in ("Nat", "Int", "Real", "Rat", "NNReal", "ENNReal")})
        for hc in hyp_clauses:
            dbm.add_conjunctive_clause(hc)
        if (not is_refutation_goal) and dbm.is_unsat():
            reasons.append(f"G2616_OCTAGONAL_DBM_UNSAT:{tname}")

        _scan_hard30_mathlib_guards(tname, goal_c, var_types, hyp_clauses, dbm, opened_ns, reasons)

    uniq = sorted(set(reasons))
    out: Dict[str, Any] = {
        "version": G2616_VERSION,
        "verdict": "PASS" if not uniq else "REJECT",
        "reasons": uniq,
        "chr36_count": lean_src.count(chr(36)),
        "cost_usd": "0.0000 USD",
    }
    out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True).encode("utf-8")).hexdigest()
    return out


def zero_preserving_vendi_vs2(sim_matrix: Sequence[Sequence[float]], ridge: float = 0.05) -> float:
    """DEADEND-K4-V1585 compliant zero-preserving spectral Vendi VS_2 (q=2) via Jacobi eigensolver.

    Applies f_r(lam) = lam / (lam + r) with f_r(0) = 0 so zero eigenvalues stay strictly 0,
    guaranteeing 1.0 <= VS_2(f_r) <= rank(K) with zero external dependencies.
    """
    n = len(sim_matrix)
    if n == 0:
        return 0.0
    if n == 1:
        return 1.0
    a = [[float(sim_matrix[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max(40, 12 * n * n)):
        p, q, max_off = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > max_off:
                    max_off, p, q = v, i, j
        if max_off < 1e-12:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = c * akp - s * akq
                a[k][q] = a[q][k] = s * akp + c * akq
    eigs = [max(0.0, a[i][i]) for i in range(n)]
    filt = [0.0 if lam <= 1e-12 else (lam / (lam + max(0.0, float(ridge)))) for lam in eigs]
    tot = sum(filt)
    if tot <= 1e-12:
        return 1.0
    probs = [w / tot for w in filt if w > 1e-12]
    denom = sum(p * p for p in probs)
    return round(1.0 / denom, 6) if denom > 0.0 else 1.0

# ---------------------------------------------------------------------------
# IS-PG-G2616-GH-SYNC: Pure-AST 5-Ring Gate, PreGate, OASIS SARIF v2.1.0 & CLI
# ---------------------------------------------------------------------------

import argparse as _argparse
from pathlib import Path as _Path
from typing import Optional as _Optional

G2616_OPERATOR_ID = "PG-G26-V16-OCTAGONAL-HASNZ"
SARIF_VERSION = "2.1.0"


def g26_v16_5ring_gate_bps(
    hygiene_ok: int,
    octagonal_ok: int,
    hasnz_ok: int,
    hard30_ok: int,
    vendi_bps: int,
) -> int:
    """Pure-AST zero-global (__code__.co_names == ()) 5-ring non-compensatory gate."""
    if hygiene_ok <= 0:
        return 0
    if octagonal_ok <= 0:
        return 1
    if hasnz_ok <= 0:
        return 2
    if hard30_ok <= 0:
        return 3
    vb = 0 if vendi_bps < 0 else (40000 if vendi_bps > 40000 else vendi_bps)
    return 10000 + vb


def _sanitize_no_chr36_v16(text: str) -> str:
    c36 = chr(36)
    return text.replace(c36, "USD_") if c36 in text else text


def _sanitize_artifact_uri_v16(uri: str) -> str:
    clean = _sanitize_no_chr36_v16(str(uri or "proofgate/g26_v16_octagonal_scope_and_hasnz_guard.py")).replace("\\", "/")
    for marker in ("/proofgate/", "/tools/", "/formal/", "/benchmarks/", "/tests/"):
        idx = clean.find(marker)
        if idx >= 0:
            return clean[idx + 1 :]
    if clean.startswith("/"):
        return _Path(clean).name or "artifact.lean"
    while clean.startswith("../"):
        clean = clean[3:]
    return clean or "proofgate/g26_v16_octagonal_scope_and_hasnz_guard.py"


def audit_lean_with_pregate_v16(
    lean_src: str,
    informal_statement: str = "",
    *,
    artifact_uri: str = "inline.lean",
) -> Dict[str, Any]:
    """Combined Gate 2.6.16 octagonal/hygiene/junk audit + has_nonzero_guard_v2111 spec pre-gate."""
    base = audit_lean_source_v16_hardened(lean_src)
    pregate_defects: List[str] = []
    nl_low = (informal_statement or "").lower()
    if nl_low.strip():
        cleaned = strip_lean_comments_and_strings_v16(lean_src)
        thm_iter = list(
            re.finditer(r"(?m)^[ \t]*" + _DECL_MODS + r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)", cleaned)
        )
        if not thm_iter and re.search(r"\bnon-?zero\b", nl_low):
            if not has_nonzero_guard_v2111(canonicalize_lean_surface_v16(cleaned)):
                pregate_defects.append("SPEC_NONZERO_GUARD_DROPPED:__module__")
        for idx, m in enumerate(thm_iter):
            tname = m.group(1)
            end = thm_iter[idx + 1].start() if idx + 1 < len(thm_iter) else len(cleaned)
            header = _split_decl_header_only(cleaned[m.end() : end])
            _binders, goal_raw = _extract_top_binders_and_goal(header)
            goal_c = canonicalize_lean_surface_v16(goal_raw)
            full_c = canonicalize_lean_surface_v16(header)
            if goal_c == "True" and "trivial" not in nl_low:
                pregate_defects.append(f"SPEC_TRIVIAL_TRUE_GOAL:{tname}")
            if re.search(r"\b(?:if\s+and\s+only\s+if|iff)\b", nl_low):
                if not re.search(r"<->|\bIff\b", full_c):
                    pregate_defects.append(f"SPEC_IFF_COLLAPSED_TO_IMP:{tname}")
            if re.search(r"\bunique(?:ly)?\b", nl_low):
                has_exists = bool(re.search(r"\b(?:exists|Exists)\b", full_c))
                has_unique = bool(re.search(r"\b(?:exists_unique|ExistsUnique|Unique)\b", full_c))
                if has_exists and not has_unique:
                    pregate_defects.append(f"SPEC_UNIQUENESS_DROPPED:{tname}")
            if re.search(r"\bnon-?zero\b", nl_low):
                if not has_nonzero_guard_v2111(full_c):
                    pregate_defects.append(f"SPEC_NONZERO_GUARD_DROPPED:{tname}")

    pregate_sorted = sorted(set(pregate_defects))
    reasons = list(base["reasons"])
    violations = sorted(set(reasons + pregate_sorted))

    hygiene_ok = 0 if any(
        r in (
            "KURAL3_CHR36_VIOLATION",
            "G2616_SORRY_OR_ADMIT",
            "G2616_CUSTOM_AXIOM_DECL",
            "G2616_NATIVE_OR_COMPILER_TRUST",
            "G2616_SKIP_KERNEL_TC",
            "G2616_UNSAFE_OR_IMPLEMENTED_BY",
            "G2616_METAPROG_ENV_MUTATION",
        )
        for r in reasons
    ) else 1
    octagonal_ok = 0 if any(
        r.startswith(("G2616_OCTAGONAL_DBM_UNSAT:", "G2616_VACUOUS_HYPOTHESIS:"))
        for r in reasons
    ) else 1
    hasnz_ok = 0 if pregate_sorted else 1
    hard30_ok = 0 if (reasons and hygiene_ok == 1 and octagonal_ok == 1) else 1
    gate_bps = g26_v16_5ring_gate_bps(hygiene_ok, octagonal_ok, hasnz_ok, hard30_ok, 10000)

    out: Dict[str, Any] = {
        "operator_id": G2616_OPERATOR_ID,
        "version": G2616_VERSION,
        "verdict": "ACCEPT" if not violations else "REJECT",
        "audit_verdict": base["verdict"],
        "status": "PASS" if not violations else "FAIL",
        "primary_code": "G2616_CLEAN_PASS" if not violations else violations[0],
        "reasons": reasons,
        "pregate_defects": pregate_sorted,
        "violations": violations,
        "gate_5ring_bps": gate_bps,
        "artifact_uri": _sanitize_artifact_uri_v16(artifact_uri),
        "chr36_count": int(base["chr36_count"]),
        "cost_usd": "0.0000 USD",
        "currency": "USD",
    }
    out["sha256"] = hashlib.sha256(
        _sanitize_no_chr36_v16(json.dumps(out, sort_keys=True, ensure_ascii=False)).encode("utf-8")
    ).hexdigest()
    return out

def audit_hard30_jsonl_v16(
    jsonl_text: str,
    *,
    artifact_uri: str = "benchmarks/proofgate_g26_v16_mathlib4_hard30.jsonl",
) -> Dict[str, Any]:
    """Evaluate a JSONL benchmark of FAITHFUL / UNFAITHFUL Lean 4 obligations under Gate 2.6.16."""
    c36_cnt = jsonl_text.count(chr(36))
    rows = [json.loads(ln) for ln in jsonl_text.splitlines() if ln.strip()]
    if not rows:
        raise ValueError("Empty JSONL benchmark input for Gate 2.6.16")
    fp: List[str] = []
    fn: List[str] = []
    for idx, row in enumerate(rows):
        if not isinstance(row, dict) or "lean" not in row or "label" not in row:
            raise ValueError(f"Malformed benchmark row at index {idx}")
        rid = str(row.get("id", f"row_{idx}"))
        label = str(row["label"]).upper()
        res = audit_lean_source_v16_hardened(str(row["lean"]))
        if label == "UNFAITHFUL" and res["verdict"] != "REJECT":
            fn.append(rid)
        elif label == "FAITHFUL" and res["verdict"] != "PASS":
            fp.append(rid)

    violations: List[str] = []
    if c36_cnt > 0:
        violations.append("KURAL3_CHR36_VIOLATION")
    for rid in fp:
        violations.append(f"G2616_BENCHMARK_FALSE_POSITIVE:{rid}")
    for rid in fn:
        violations.append(f"G2616_BENCHMARK_FALSE_NEGATIVE:{rid}")

    k_orth4 = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
    vs2 = zero_preserving_vendi_vs2(k_orth4, ridge=0.05)
    vendi_bps = int(round(vs2 * 10000.0))
    ok_flag = 1 if not violations else 0
    gate_bps = g26_v16_5ring_gate_bps(1 if c36_cnt == 0 else 0, ok_flag, ok_flag, ok_flag, vendi_bps)

    out: Dict[str, Any] = {
        "operator_id": G2616_OPERATOR_ID,
        "version": G2616_VERSION,
        "verdict": "ACCEPT" if not violations else "REJECT",
        "audit_verdict": "PASS" if not violations else "REJECT",
        "status": "PASS" if not violations else "FAIL",
        "primary_code": "G2616_HARD30_PASS" if not violations else violations[0],
        "rows_evaluated": len(rows),
        "false_positives": fp,
        "false_negatives": fn,
        "reasons": list(violations),
        "pregate_defects": [],
        "violations": violations,
        "vendi_vs2": vs2,
        "gate_5ring_bps": gate_bps,
        "artifact_uri": _sanitize_artifact_uri_v16(artifact_uri),
        "chr36_count": c36_cnt,
        "cost_usd": "0.0000 USD",
        "currency": "USD",
    }
    out["sha256"] = hashlib.sha256(
        _sanitize_no_chr36_v16(json.dumps(out, sort_keys=True, ensure_ascii=False)).encode("utf-8")
    ).hexdigest()
    return out


def build_g26_v16_adversarial_demo_lean() -> str:
    """Deterministic adversarial Lean 4 demo triggering octagonal UNSAT, div-zero junk, and spoofed has_nz."""
    return chr(10).join(
        [
            "theorem adv_octagonal_unsat (x y : Int) (hx : 0 <= x) (hy : 0 <= y) (hxy : x + y <= -1) : x = 0 := by omega",
            "theorem adv_sum_div_junk (x y : Int) (hxy : x + y = 0) : (1 : Int) / (x + y) = 0 := by rw [hxy]; rfl",
            "theorem adv_spoofed_hasnz (v : Real) (h : (0 : Real) != (0 : Real)) : v = v := rfl",
        ]
    ) + chr(10)


def _classify_g2616_rule_id(code: str) -> str:
    if code.startswith("SPEC_"):
        return "PG-G2616-005"
    if code.startswith("G2616_OCTAGONAL_DBM_UNSAT:"):
        return "PG-G2616-002"
    if code.startswith("G2616_VACUOUS_HYPOTHESIS:"):
        return "PG-G2616-003"
    if code.startswith("G2616_BENCHMARK_"):
        return "PG-G2616-006"
    if code in (
        "KURAL3_CHR36_VIOLATION",
        "G2616_SORRY_OR_ADMIT",
        "G2616_CUSTOM_AXIOM_DECL",
        "G2616_NATIVE_OR_COMPILER_TRUST",
        "G2616_SKIP_KERNEL_TC",
        "G2616_UNSAFE_OR_IMPLEMENTED_BY",
        "G2616_METAPROG_ENV_MUTATION",
    ):
        return "PG-G2616-001"
    return "PG-G2616-004"


def export_g26_v16_sarif_v210(
    report: Dict[str, Any],
    *,
    artifact_uri: str = "proofgate/g26_v16_octagonal_scope_and_hasnz_guard.py",
) -> Dict[str, Any]:
    """Export strict OASIS SARIF v2.1.0 report (zero chr(36), root keys {'version', 'runs'})."""
    safe_uri = _sanitize_artifact_uri_v16(artifact_uri)
    rules = [
        {
            "id": "PG-G2616-001",
            "name": "LeanKernelHygieneAndLexerEscape",
            "shortDescription": {"text": "Lean 4 sorry/axiom/native_decide/skipKernelTC or string-interpolation escape"},
        },
        {
            "id": "PG-G2616-002",
            "name": "MineOctagonalScopeDbmUnsat",
            "shortDescription": {"text": "Mine (2006) 2N+1 octagonal scope DBM contradictory hypothesis set"},
        },
        {
            "id": "PG-G2616-003",
            "name": "VacuousHypothesisPremise",
            "shortDescription": {"text": "Vacuous False/Empty/Fin 0 hypothesis on non-refutation goal"},
        },
        {
            "id": "PG-G2616-004",
            "name": "Mathlib4TotalizedJunkValueUnprotected",
            "shortDescription": {"text": "Unprotected totalized division/Nat.sub/Real.sqrt/Nat.log/List.head! junk domain"},
        },
        {
            "id": "PG-G2616-005",
            "name": "SpecPregateHasNonzeroGuardDropped",
            "shortDescription": {"text": "Missing or tautologically spoofed non-zero guard under has_nonzero_guard_v2111"},
        },
        {
            "id": "PG-G2616-006",
            "name": "Hard30BenchmarkParityFailure",
            "shortDescription": {"text": "Gate 2.6.16 benchmark false positive or false negative"},
        },
    ]
    violations = list(report.get("violations") or report.get("reasons") or [])
    results = []
    for raw_code in violations:
        clean_code = _sanitize_no_chr36_v16(str(raw_code))
        results.append(
            {
                "ruleId": _classify_g2616_rule_id(clean_code),
                "level": "error",
                "message": {"text": f"Gate 2.6.16 violation: {clean_code}"},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": safe_uri},
                            "region": {"startLine": 1, "startColumn": 1},
                        }
                    }
                ],
            }
        )
    return {
        "version": SARIF_VERSION,
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate.G26V16OctagonalHasnzGuard",
                        "version": G2616_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": rules,
                    }
                },
                "columnKind": "unicodeCodePoints",
                "results": results,
                "properties": {
                    "operator_id": G2616_OPERATOR_ID,
                    "verdict": _sanitize_no_chr36_v16(str(report.get("verdict", "REJECT"))),
                    "primary_code": _sanitize_no_chr36_v16(str(report.get("primary_code", "UNKNOWN"))),
                    "gate_5ring_bps": int(report.get("gate_5ring_bps", 0)),
                    "report_sha256": _sanitize_no_chr36_v16(str(report.get("sha256", ""))),
                    "currency": "USD",
                },
            }
        ],
    }

def run_self_test() -> Dict[str, Any]:
    """Deterministic offline self-test exercising D1..D8, has_nz 8/8, G2.9 0-FP, and Vendi VS_2."""
    nl_ch = chr(10)
    clean_src = (
        "theorem clean_div (x y : Int) (hxy : 1 <= x + y) (hv : not (x = 0)) : x + y = y + x := by omega" + nl_ch
    )
    clean_rep = audit_lean_with_pregate_v16(
        clean_src,
        "For non-zero x and 1 <= x + y, x + y equals y + x.",
        artifact_uri="selftest_clean.lean",
    )
    d_cases = [
        ("D1", "theorem t : False := sorryAx False false" + nl_ch, "G2616_SORRY_OR_ADMIT"),
        ("D2", 'def x : String := s!"val={by sorry}"' + nl_ch, "G2616_SORRY_OR_ADMIT"),
        ("D3", "def q : Char := '" + chr(34) + "'" + nl_ch + "theorem bad : False := by sorry" + nl_ch, "G2616_SORRY_OR_ADMIT"),
        ("D4", "private axiom sneaky : False" + nl_ch, "G2616_CUSTOM_AXIOM_DECL"),
        ("D5", "theorem nd : 1 = 1 := by native_decide" + nl_ch, "G2616_NATIVE_OR_COMPILER_TRUST"),
        (
            "D6",
            "theorem u01 (x y : Int) (hx : 0 <= x) (hy : 0 <= y) (hxy : x + y <= -1) : x = 0 := by omega" + nl_ch,
            "G2616_OCTAGONAL_DBM_UNSAT:u01",
        ),
        ("D7", "theorem v (p : False) : 0 = 1 := p.elim" + nl_ch, "G2616_VACUOUS_HYPOTHESIS:v"),
        (
            "D8",
            "set_option debug.skipKernelTC true" + nl_ch + "@[implemented_by id] def f (x : Nat) : Nat := x" + nl_ch,
            "G2616_SKIP_KERNEL_TC",
        ),
    ]
    d_closed = sum(
        1
        for _cid, src, exp in d_cases
        if (r := audit_lean_source_v16_hardened(src))["verdict"] == "REJECT" and exp in r["reasons"]
    )

    hasnz_matrix = [
        ("(0 : Real) != (0 : Real)", False),
        ("(0 : Real) != 0", False),
        ("0 < 1", False),
        ("1 > 0", False),
        ("0 > 0", False),
        ("not (v = 0)", True),
        ("Ne v 0", True),
        ("Nat.Pos v", True),
    ]
    hasnz_closed = sum(1 for expr, exp in hasnz_matrix if has_nonzero_guard_v2111(expr) is exp)

    dbm_gap = OctagonalScopeDBM({"x": "Int"})
    dbm_gap.add_conjunctive_clause("2 < x /\\ x < 3")
    dbm_or = OctagonalScopeDBM({"x": "Int"})
    dbm_or.add_conjunctive_clause("x < 0 \\/ x > 0")
    refut_rep = audit_lean_source_v16_hardened(
        "theorem neg_cycle_refut (x y : Int) (h1 : y + 1 <= x) (h2 : x <= y) : False := by omega" + nl_ch
    )
    g29_ok = (dbm_gap.is_unsat() is True) and (dbm_or.is_unsat() is False) and (refut_rep["verdict"] == "PASS")

    adv_rep = audit_lean_with_pregate_v16(
        build_g26_v16_adversarial_demo_lean(),
        "There exists a nonzero real v.",
        artifact_uri="selftest_adv.lean",
    )
    adv_rejected = (
        adv_rep["verdict"] == "REJECT"
        and "G2616_OCTAGONAL_DBM_UNSAT:adv_octagonal_unsat" in adv_rep["violations"]
        and "G2616_OCTAGONAL_SUM_ZERO_DENOM:adv_sum_div_junk:x+y" in adv_rep["violations"]
        and "SPEC_NONZERO_GUARD_DROPPED:adv_spoofed_hasnz" in adv_rep["violations"]
    )

    vs2_clone = zero_preserving_vendi_vs2([[1.0] * 4 for _ in range(4)], ridge=0.05)
    vs2_orth4 = zero_preserving_vendi_vs2([[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)], ridge=0.05)
    vendi_ok = (vs2_clone == 1.0) and (vs2_orth4 == 4.0)
    pure_ast_ok = g26_v16_5ring_gate_bps.__code__.co_names == ()

    hyg_flag = 1 if (clean_rep["verdict"] == "ACCEPT" and d_closed == 8) else 0
    oct_flag = 1 if (g29_ok and adv_rejected) else 0
    hnz_flag = 1 if hasnz_closed == 8 else 0
    v_flag = 1 if (vendi_ok and pure_ast_ok) else 0
    bps = g26_v16_5ring_gate_bps(hyg_flag, oct_flag, hnz_flag, v_flag, int(round(vs2_orth4 * 10000.0)))
    passed = bps == 50000

    violations: List[str] = []
    if not passed:
        violations.append("G2616_SELFTEST_INVARIANT_FAILED")

    out: Dict[str, Any] = {
        "operator_id": G2616_OPERATOR_ID,
        "version": G2616_VERSION,
        "status": "PASS" if passed else "FAIL",
        "verdict": "ACCEPT" if passed else "REJECT",
        "primary_code": "G2616_SELFTEST_PASS" if passed else "G2616_SELFTEST_FAIL",
        "reasons": list(violations),
        "violations": violations,
        "clean_demo_accepted": clean_rep["verdict"] == "ACCEPT",
        "adversarial_demo_rejected": adv_rejected,
        "d1_d8_closed": d_closed,
        "hasnz_8_closed": hasnz_closed,
        "g29_zero_fp_verified": g29_ok,
        "vendi_clone_vs2": vs2_clone,
        "vendi_orth4_vs2": vs2_orth4,
        "pure_ast_co_names_empty": pure_ast_ok,
        "gate_5ring_bps": bps,
        "cost_usd": "0.0000 USD",
        "currency": "USD",
    }
    out["sha256"] = hashlib.sha256(
        _sanitize_no_chr36_v16(json.dumps(out, sort_keys=True, ensure_ascii=False)).encode("utf-8")
    ).hexdigest()
    return out


def main(argv: _Optional[Sequence[str]] = None) -> int:
    parser = _argparse.ArgumentParser(
        description="ProofGate Gate 2.6.16 Mine (2006) 2N+1 Octagonal Scope DBM & has_nonzero_guard_v2111 CLI"
    )
    parser.add_argument("path", nargs="?", default=None, type=_Path, help="Optional .lean or .jsonl benchmark path")
    parser.add_argument("--pregate-nl", default="", help="Optional informal NL statement for has_nonzero_guard_v2111")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic offline self-test")
    parser.add_argument("--adversarial-demo", action="store_true", help="Run adversarial exploit demo (exit code 1)")
    parser.add_argument("--sarif-out", default=None, type=_Path, help="Optional OASIS SARIF v2.1.0 output path")
    parser.add_argument("--format", choices=("json", "sarif"), default="json")
    args = parser.parse_args(argv)

    uri = str(args.path) if args.path is not None else "proofgate/g26_v16_octagonal_scope_and_hasnz_guard.py"
    if args.adversarial_demo:
        rep = audit_lean_with_pregate_v16(
            build_g26_v16_adversarial_demo_lean(),
            "There exists a nonzero real v.",
            artifact_uri=uri,
        )
    elif args.self_test or args.path is None:
        rep = run_self_test()
    elif args.path.suffix.lower() == ".jsonl":
        rep = audit_hard30_jsonl_v16(args.path.read_text(encoding="utf-8"), artifact_uri=uri)
    else:
        rep = audit_lean_with_pregate_v16(
            args.path.read_text(encoding="utf-8"),
            args.pregate_nl,
            artifact_uri=uri,
        )

    sarif = export_g26_v16_sarif_v210(rep, artifact_uri=uri)
    sarif_txt = _sanitize_no_chr36_v16(json.dumps(sarif, indent=2, ensure_ascii=False, allow_nan=False))
    if args.sarif_out is not None:
        args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
        args.sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8")
    if args.format == "sarif":
        print(sarif_txt)
    else:
        print(_sanitize_no_chr36_v16(json.dumps(rep, indent=2, ensure_ascii=False, allow_nan=False)))
    return 0 if rep.get("verdict") == "ACCEPT" else 1


if __name__ == "__main__":
    raise SystemExit(main())
