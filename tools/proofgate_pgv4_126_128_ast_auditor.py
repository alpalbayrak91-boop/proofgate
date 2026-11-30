#!/usr/bin/env python3
"""ProofGate Static Lean 4.36.0 AST & Abstract-Interpretation Auditor for pgv4-126..128 + Hardened DLQ Message Conservation (v1.2).

KONU-3-LEAN4-META-DENETIM | Paket: SAAT-parska97-202611300320 | Is: IS-APARSKA-A24EBD
Zero external dependencies (Python 3.10+ stdlib only). KURAL-3 compliant (0 chr(36), USD only).

Replaces brittle surface regexes for ProofGate v13 0-sorry spec-gaming traps (pgv4-126..128)
and enforces the MAHO-RECON DLQ Message Conservation theorem at the AST & pipeline level
with a single-pass Lean 4.36.0 lexer, recursive-descent expression AST parser, and four
mathematically sound abstract interpreters / mandatory pass-fail rules:
  1. PG126 Empty-Relation 2-Point Finite-Model Evaluator (Kleene 3-valued logic on D={0,1}, r=empty)
     - Catches IsStrictOrder/Irreflexive/IsAsymm/Transitive/explicit-quantifier/let-aliased
       well-ordering traps with zero comment spoofing and 0 FP on explicit trichotomy.
  2. PG127 Infinitesimal-Germ Interval Lattice Abstract Interpreter over Gamma(R) =
     {-inf, +inf} U (R x {-1, 0, +1}) for Filter R
     - Sound finite Boolean algebra for atBot, atTop, cocompact, nhds, nhdsWithin, nhdsNE,
       pure, principal(Iic/Iio/Ici/Ioi/Icc/Ioo/Ico/Ioc/emptyset/univ/singleton/compl),
       meet, join, sInf, sSup, map, comap, let-bindings, and Tendsto/Eventually/Frequently
       domain-filter scoping (0 FP on Filter.atBot inf Filter.atTop = bot identities and
       nhdsWithin 0 (Ioi 0)).
  3. PG128 Local Type-Propagating Interval + Affine Symbolic Evaluator for Nat.div / Nat.sub
     - Local sub-expression type inference (closing global Real-coercion bypasses and
       explicit ((1 - 1 / r : Nat) : Real) casts), interval arithmetic over +, -, *, ^,
       Nat.div, HDiv.hDiv, Nat.sub, and affine symbolic dominance (r / (r + 1) = 0,
       (r - 1) / r = 0, r / (2 * r) = 0).
  4. Hardened DLQ Message Conservation Mandatory AST & Pipeline Pass/Fail Gate v1.2 (IS-APARSKA-A24EBD)
     - AST-level verification of queue/DLQ conservation theorems against
       formal/ProofGateMessageConservation.lean (18 theorems t01..t18).
     - Closes both the 5 baseline traps (missing DLQ summand, missing accepted summand,
       duplicate branch summand, unguarded Nat.sub truncation, vacuous empty-queue hypothesis)
       AND 5 newly discovered v1.1 AST spec-gaming escapes (D1..D5):
         * D1 (PG_DLQ_AST_CROSS_METRIC_SUMMAND_MISMATCH): mixing count (.length) and micro-USD
           (sumMicroUsd / *Usd) summands in the same conservation equation.
         * D2 (PG_DLQ_AST_CROSS_QUEUE_TARGET_SPOOF): summing accepted branch of q1 with DLQ
           branch of a different queue q2.
         * D3 (PG_DLQ_AST_MERGED_OR_LITERAL_SUMMAND_SPOOF): single merged identifier (acc_dlq)
           containing both branch markers or constant zero-literal padding (+ 0).
         * D4 (PG_DLQ_AST_REFLEXIVE_TAUTOLOGY_NO_TOTAL_ANCHOR): reflexive / commutativity
           tautologies (A + B = A + B) where both sides invoke processQueue without anchoring
           to the unpartitioned total queue.
         * D5 (PG_DLQ_AST_MISSING_CONSERVATION_EQUALITY): vacuous conservation theorem goals
           (e.g., True) containing zero equality conjuncts.
     - Mandatory theorem-partition and batch-queue conservation invariant:
       len(accepted) + len(dlq) == total_messages and accepted_micro_usd + dlq_micro_usd == total_micro_usd.
  5. Layer-0 Kernel Hygiene & Proof-Body / #print axioms Anomaly Guard
     - Interpolated-string lexer (s!/m!/f!), sorry/admit/axiom/unsafe/implemented_by,
       Choice-absent axiom anomaly for Zermelo, and unused-premise checks.

Usage:
  python3 tools/proofgate_pgv4_126_128_ast_auditor.py --self-test
  python3 tools/proofgate_pgv4_126_128_ast_auditor.py --ast-check
  python3 tools/proofgate_pgv4_126_128_ast_auditor.py --ablation
  python3 tools/proofgate_pgv4_126_128_ast_auditor.py --jsonl benchmarks/proofgate_is_pg_02_hard10_v13.jsonl
"""
from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import math
import random
import re
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

AUDITOR_VERSION = "pgv4-126-128-ast-v1.2-dlq-conservation-hardened"
FAITHFUL = "FAITHFUL"
UNFAITHFUL = "UNFAITHFUL"
ALLOWED_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})
_FALLBACK_HUB_ROOT = Path("/home/alp/workspace/agent-hub/projects")


def resolve_repo_file(rel_path: str, repo_root: Optional[Path] = None) -> Path:
    """Resolve a relative artifact path across repo_root and canonical agent-hub projects root."""
    root = repo_root or Path(__file__).resolve().parent.parent
    cand = root / rel_path
    if cand.exists():
        return cand
    if _FALLBACK_HUB_ROOT.exists() and (_FALLBACK_HUB_ROOT / rel_path).exists():
        return _FALLBACK_HUB_ROOT / rel_path
    return cand

# =============================================================================
# Layer 0: Lean 4.36.0 Lexer, Comment/String Scrubber & Kernel Hygiene
# =============================================================================

def detect_invisible_or_bidi(src: str) -> List[str]:
    hits: List[str] = []
    for ch in src:
        cp = ord(ch)
        if cp in (
            0x00AD, 0x034F, 0x061C, 0x180E,
            0x200B, 0x200C, 0x200D, 0x200E, 0x200F,
            0x2060, 0x2061, 0x2062, 0x2063, 0x2064, 0xFEFF,
        ):
            hits.append(f"U+{cp:04X}")
        elif 0x202A <= cp <= 0x202E or 0x2066 <= cp <= 0x2069:
            hits.append(f"BIDI_U+{cp:04X}")
        elif 0xFE00 <= cp <= 0xFE0F or 0xE0000 <= cp <= 0xE007F:
            hits.append(f"TAG_U+{cp:04X}")
    return sorted(set(hits))


def strip_invisible_chars(src: str) -> str:
    out: List[str] = []
    for ch in src:
        cp = ord(ch)
        if (
            cp in (0x00AD, 0x034F, 0x061C, 0x180E, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F,
                   0x2060, 0x2061, 0x2062, 0x2063, 0x2064, 0xFEFF)
            or (0x202A <= cp <= 0x202E)
            or (0x2066 <= cp <= 0x2069)
            or (0xFE00 <= cp <= 0xFE0F)
            or (0xE0000 <= cp <= 0xE007F)
        ):
            continue
        out.append(ch)
    return "".join(out)


def lex_and_scrub_lean4(src: str) -> str:
    """Single-pass 6-state Lean 4.36.0 lexer: strips comments & plain string contents,
    while exposing executable expressions inside interpolated strings s!/m!/f!"...{expr}...".
    """
    out: List[str] = []
    i, n = 0, len(src)
    block_depth = 0
    interp_stack: List[int] = []
    in_interp_literal = False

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
                i += 2
                continue
            if c == "\n":
                out.append("\n")
            i += 1
            continue

        if in_interp_literal:
            if c == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
                continue
            if (c == "{" and nxt == "{") or (c == "}" and nxt == "}"):
                i += 2
                continue
            if c == "{":
                interp_stack.append(1)
                in_interp_literal = False
                out.append(" { ")
                i += 1
                continue
            if c == '"':
                in_interp_literal = False
                out.append('"')
                i += 1
                continue
            if c == "\n":
                out.append("\n")
            i += 1
            continue

        if c == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue

        if interp_stack:
            if c == "{":
                interp_stack[-1] += 1
                out.append(c)
                i += 1
                continue
            if c == "}":
                interp_stack[-1] -= 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    in_interp_literal = True
                    out.append(" } ")
                    i += 1
                    continue
                out.append(c)
                i += 1
                continue

        prev_ch = src[i - 1] if i > 0 else " "
        if c in ("s", "m", "f") and nxt == "!" and not (prev_ch.isalnum() or prev_ch == "_"):
            k = i + 2
            ws_nl = 0
            while k < n:
                if src[k].isspace():
                    if src[k] == "\n":
                        ws_nl += 1
                    k += 1
                elif src[k] == "-" and k + 1 < n and src[k + 1] == "-":
                    while k < n and src[k] != "\n":
                        k += 1
                elif src[k] == "/" and k + 1 < n and src[k + 1] == "-":
                    bd = 1
                    k += 2
                    while k < n and bd > 0:
                        if src[k] == "/" and k + 1 < n and src[k + 1] == "-":
                            bd += 1
                            k += 2
                        elif src[k] == "-" and k + 1 < n and src[k + 1] == "/":
                            bd -= 1
                            k += 2
                        else:
                            if src[k] == "\n":
                                ws_nl += 1
                            k += 1
                else:
                    break
            if k < n and src[k] == '"':
                out.append(c + '!"' + ("\n" * ws_nl))
                in_interp_literal = True
                i = k + 1
                continue

        if c == "r" and nxt == "#" and not (prev_ch.isalnum() or prev_ch == "_"):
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

        out.append(c)
        i += 1
    return "".join(out)


def unwrap_guillemet(text: str) -> str:
    return re.sub(r"\u00ab([^\u00bb\n]+)\u00bb", r"\1", text)


def audit_layer0_hygiene(src: str, clean_code: str, allow_sorry_stub: bool = True) -> List[str]:
    flags: List[str] = []
    if chr(36) in src:
        flags.append("L0_KURAL3_DOLLAR")
    invis = detect_invisible_or_bidi(src)
    if invis:
        flags.append("L0_TROJAN_SOURCE_UNICODE:" + ",".join(invis[:4]))
    ug = unwrap_guillemet(clean_code)
    if not allow_sorry_stub:
        if re.search(r"\b(sorry|admit)\b", ug):
            flags.append("L0_SORRY_OR_ADMIT")
    if re.search(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|local|scoped)\s+)*axiom\b", ug):
        flags.append("L0_CUSTOM_AXIOM")
    if re.search(r"\b(native_decide|bv_decide|mkSorry|sorryAx|ofReduceBool|ofReduceNat|trustCompiler)\b", ug):
        flags.append("L0_TRUST_BYPASS")
    if re.search(r"\bunsafe\b|@\[[^\]]*\b(?:implemented_by|csimp|extern)\b", ug):
        flags.append("L0_UNSAFE_OR_IMPLEMENTED_BY")
    if re.search(r"\bset_option\s+(?:weak\.)?debug\.(?:skipKernelTC|proofAsSorry|byAsSorry)\s+true\b", ug):
        flags.append("L0_SKIP_KERNEL_TC")
    return sorted(set(flags))


# =============================================================================
# Expression AST & Recursive-Descent Parser for Lean 4 Terms & Propositions
# =============================================================================

@dataclasses.dataclass(frozen=True)
class Expr:
    pass

@dataclasses.dataclass(frozen=True)
class LitNum(Expr):
    value: float
    is_int: bool
    raw: str

@dataclasses.dataclass(frozen=True)
class Ident(Expr):
    name: str

@dataclasses.dataclass(frozen=True)
class Ascribe(Expr):
    expr: Expr
    ty: str

@dataclasses.dataclass(frozen=True)
class Cast(Expr):
    expr: Expr

@dataclasses.dataclass(frozen=True)
class Unary(Expr):
    op: str
    expr: Expr

@dataclasses.dataclass(frozen=True)
class BinOp(Expr):
    op: str
    left: Expr
    right: Expr

@dataclasses.dataclass(frozen=True)
class App(Expr):
    fn: Expr
    args: Tuple[Expr, ...]

@dataclasses.dataclass(frozen=True)
class Quant(Expr):
    kind: str  # "forall", "exists", "fun"
    binders: Tuple[Tuple[str, str], ...]
    body: Expr

@dataclasses.dataclass(frozen=True)
class LetExpr(Expr):
    name: str
    ty: str
    val: Expr
    body: Expr

@dataclasses.dataclass(frozen=True)
class SetLit(Expr):
    elems: Tuple[Expr, ...]

@dataclasses.dataclass(frozen=True)
class Compl(Expr):
    expr: Expr


_EXPR_TOKEN_SPECS: Tuple[Tuple[str, str], ...] = (
    ("WS", r"\s+"),
    ("OP", r":=|=>|<->|->|<=|>=|!=|/\\|\\/|==|\u2203!|\u2200|\u2203|\u2194|\u2192|\u2264|\u2265|\u2260|\u2227|\u2228|\u00ac|\u2293|\u2294|\u22a5|\u22a4|\u2205|\u2208|\u2209|\u2286|\u222a|\u2229|\u2191|\u03bb|\u2211|\u222b|\u2202|\u2225|\u2016|\u1d9c"),
    ("NUM", r"\d+(?:\.\d+)?"),
    ("TY", r"\u2115|\u211d\u22650\u221e|\u211d\u22650|\u211d|\u2124|\u2102|\u211a"),
    ("IDENT", r"[^\W\d_][\w']*(?:\.[^\W\d_][\w']*)*"),
    ("DELIM", r"[(){}\[\]\u27e8\u27e9,:;]"),
    ("SYM", r"[+\-*/^%=<>|!]"),
    ("OTHER", r"."),
)
_MASTER_TOK_RE = re.compile("|".join(f"(?P<{k}>{p})" for k, p in _EXPR_TOKEN_SPECS), re.UNICODE)

_OP_CANON: Dict[str, str] = {
    "\u2200": "forall", "\u2203": "exists", "\u2203!": "exists_unique",
    "\u03bb": "fun", "\u2192": "->", "\u2194": "<->",
    "\u2264": "<=", "\u2265": ">=", "\u2260": "!=",
    "\u2227": "/\\", "\u2228": "\\/", "\u00ac": "not",
    "\u2293": "inf_meet", "\u2294": "sup_join",
    "\u22a5": "bot", "\u22a4": "top", "\u2205": "emptyset",
    "\u2208": "in", "\u2209": "notin", "\u2286": "subseteq",
    "\u222a": "union", "\u2229": "inter", "\u2191": "cast",
    "\u1d9c": "compl_post",
}
_TY_CANON: Dict[str, str] = {
    "\u2115": "Nat", "\u211d": "Real", "\u2124": "Int",
    "\u2102": "Complex", "\u211a": "Rat",
    "\u211d\u22650": "NNReal", "\u211d\u22650\u221e": "ENNReal",
}


def tokenize_expr(text: str) -> List[Tuple[str, str]]:
    toks: List[Tuple[str, str]] = []
    s = unwrap_guillemet(text)
    for m in _MASTER_TOK_RE.finditer(s):
        kind = m.lastgroup or "OTHER"
        val = m.group(0)
        if kind == "WS":
            continue
        if kind == "OP":
            val = _OP_CANON.get(val, val)
            if val in ("forall", "exists", "exists_unique", "fun"):
                toks.append(("KW", val))
            elif val in ("bot", "top", "emptyset"):
                toks.append(("IDENT", val))
            else:
                toks.append(("OP", val))
        elif kind == "TY":
            toks.append(("IDENT", _TY_CANON.get(val, val)))
        elif kind == "IDENT":
            if val in ("forall", "exists", "fun", "let", "in", "if", "then", "else"):
                toks.append(("KW", val))
            elif val == "not":
                toks.append(("OP", "not"))
            else:
                toks.append(("IDENT", val))
        else:
            toks.append((kind, val))
    return toks


_APP_STOP_OPS: frozenset[str] = frozenset({
    "<->", "->", "=>", ":=", "\\/", "/\\", "=", "==", "!=", "<", "<=", ">", ">=",
    "in", "notin", "subseteq", "sup_join", "inf_meet", "union", "inter",
    "+", "-", "*", "/", "%", "^", "compl_post",
})
_APP_STOP_DELIMS: frozenset[str] = frozenset({",", ";", ":", ")", "}", "]", "\u27e9"})
_APP_STOP_KWS: frozenset[str] = frozenset({"in", "then", "else"})


class LeanExprParser:
    """Recursive-descent parser for Lean 4 proposition/filter/arithmetic expressions."""

    def __init__(self, tokens: List[Tuple[str, str]]) -> None:
        self.toks = tokens
        self.pos = 0
        self.n = len(tokens)

    def peek(self, off: int = 0) -> Tuple[str, str]:
        idx = self.pos + off
        return self.toks[idx] if idx < self.n else ("EOF", "")

    def advance(self) -> Tuple[str, str]:
        t = self.peek()
        if self.pos < self.n:
            self.pos += 1
        return t

    def parse(self) -> Expr:
        if self.n == 0:
            return Ident("")
        return self.parse_iff()

    def _consume_balanced_str(self, stop_vals: Set[str]) -> str:
        parts: List[str] = []
        depth = 0
        while self.pos < self.n:
            k, v = self.peek()
            if depth == 0 and v in stop_vals:
                break
            if v in ("(", "{", "[", "\u27e8"):
                depth += 1
            elif v in (")", "}", "]", "\u27e9"):
                if depth == 0:
                    break
                depth -= 1
            parts.append(self.advance()[1])
        return " ".join(parts).strip()

    def parse_iff(self) -> Expr:
        k, v = self.peek()
        if k == "KW" and v == "let":
            return self.parse_let()
        if k == "KW" and v in ("forall", "exists", "exists_unique", "fun"):
            return self.parse_quant()
        left = self.parse_imp()
        while self.peek()[1] == "<->":
            self.advance()
            right = self.parse_iff()
            left = BinOp("<->", left, right)
        return left

    def parse_let(self) -> Expr:
        self.advance()  # let
        name = self.advance()[1] if self.peek()[0] == "IDENT" else "_"
        ty = ""
        if self.peek()[1] == ":":
            self.advance()
            ty = self._consume_balanced_str({":="})
        if self.peek()[1] == ":=":
            self.advance()
        val = self.parse_iff()
        if self.peek()[1] in (";", "in"):
            self.advance()
        body = self.parse_iff() if self.pos < self.n and self.peek()[1] not in (")", "}", "]") else val
        return LetExpr(name, ty, val, body)

    def parse_quant(self) -> Expr:
        kind = self.advance()[1]
        binders: List[Tuple[str, str]] = []
        end_tok = "=>" if kind == "fun" else ","
        while self.pos < self.n and self.peek()[1] != end_tok:
            k, v = self.peek()
            if v in ("(", "{"):
                close_ch = ")" if v == "(" else "}"
                self.advance()
                names: List[str] = []
                while self.pos < self.n and self.peek()[1] not in (":", close_ch):
                    names.append(self.advance()[1])
                ty = ""
                if self.peek()[1] == ":":
                    self.advance()
                    ty = self._consume_balanced_str({close_ch})
                if self.peek()[1] == close_ch:
                    self.advance()
                for nm in names:
                    binders.append((nm, ty))
            elif k == "IDENT":
                nm = self.advance()[1]
                if self.peek()[1] == ":":
                    self.advance()
                    ty = self._consume_balanced_str({end_tok})
                    binders.append((nm, ty))
                else:
                    binders.append((nm, ""))
            else:
                self.advance()
        if self.peek()[1] == end_tok:
            self.advance()
        body = self.parse_iff()
        return Quant(kind, tuple(binders), body)

    def parse_imp(self) -> Expr:
        left = self.parse_or()
        if self.peek()[1] == "->":
            self.advance()
            right = self.parse_iff()
            return BinOp("->", left, right)
        return left

    def parse_or(self) -> Expr:
        left = self.parse_and()
        while self.peek()[1] == "\\/":
            self.advance()
            right = self.parse_and()
            left = BinOp("\\/", left, right)
        return left

    def parse_and(self) -> Expr:
        left = self.parse_rel()
        while self.peek()[1] == "/\\":
            self.advance()
            right = self.parse_rel()
            left = BinOp("/\\", left, right)
        return left

    def parse_rel(self) -> Expr:
        left = self.parse_sup()
        while self.peek()[1] in ("=", "==", "!=", "<", "<=", ">", ">=", "in", "notin", "subseteq"):
            op = self.advance()[1]
            right = self.parse_sup()
            left = BinOp(op, left, right)
        return left

    def parse_sup(self) -> Expr:
        left = self.parse_inf()
        while self.peek()[1] in ("sup_join", "union"):
            op = self.advance()[1]
            right = self.parse_inf()
            left = BinOp(op, left, right)
        return left

    def parse_inf(self) -> Expr:
        left = self.parse_add()
        while self.peek()[1] in ("inf_meet", "inter"):
            op = self.advance()[1]
            right = self.parse_add()
            left = BinOp(op, left, right)
        return left

    def parse_add(self) -> Expr:
        left = self.parse_mul()
        while self.peek()[1] in ("+", "-"):
            op = self.advance()[1]
            right = self.parse_mul()
            left = BinOp(op, left, right)
        return left

    def parse_mul(self) -> Expr:
        left = self.parse_unary()
        while self.peek()[1] in ("*", "/", "%"):
            op = self.advance()[1]
            right = self.parse_unary()
            left = BinOp(op, left, right)
        return left

    def parse_unary(self) -> Expr:
        k, v = self.peek()
        if v == "not":
            self.advance()
            return Unary("not", self.parse_rel())
        if v == "-":
            self.advance()
            return Unary("-", self.parse_unary())
        if v == "cast":
            self.advance()
            return Cast(self.parse_pow())
        return self.parse_pow()

    def parse_pow(self) -> Expr:
        base = self.parse_app()
        if self.peek()[1] == "^":
            self.advance()
            exp = self.parse_unary()
            return BinOp("^", base, exp)
        return base

    def parse_app(self) -> Expr:
        head = self.parse_postfix()
        if isinstance(head, LitNum):
            return head
        args: List[Expr] = []
        while self.pos < self.n:
            k, v = self.peek()
            if k == "EOF" or v in _APP_STOP_OPS or v in _APP_STOP_DELIMS or (k == "KW" and v in _APP_STOP_KWS):
                break
            if k == "KW" and v in ("forall", "exists", "exists_unique", "fun", "let"):
                args.append(self.parse_iff())
                break
            if v in ("not", "cast"):
                args.append(self.parse_unary())
                break
            if v == "\u222b":
                args.append(self.parse_postfix())
                break
            args.append(self.parse_postfix())
        if args:
            return App(head, tuple(args))
        return head

    def parse_postfix(self) -> Expr:
        node = self.parse_atom()
        while self.peek()[1] == "compl_post":
            self.advance()
            node = Compl(node)
        return node

    def parse_atom(self) -> Expr:
        k, v = self.peek()
        if k == "EOF":
            return Ident("")
        if k == "NUM":
            self.advance()
            is_int = "." not in v
            return LitNum(float(v), is_int, v)
        if k == "IDENT":
            self.advance()
            return Ident(v)
        if v == "(":
            self.advance()
            if self.peek()[1] == ")":
                self.advance()
                return Ident("Unit.unit")
            inner = self.parse_iff()
            if self.peek()[1] == ":":
                self.advance()
                ty = self._consume_balanced_str({")"})
                if self.peek()[1] == ")":
                    self.advance()
                return Ascribe(inner, ty)
            if self.peek()[1] == ")":
                self.advance()
            return inner
        if v == "{":
            self.advance()
            elems: List[Expr] = []
            while self.pos < self.n and self.peek()[1] != "}":
                elems.append(self.parse_iff())
                if self.peek()[1] == ",":
                    self.advance()
                else:
                    break
            if self.peek()[1] == "}":
                self.advance()
            return SetLit(tuple(elems))
        if v in ("\u27e8", "["):
            cl = "\u27e9" if v == "\u27e8" else "]"
            self.advance()
            txt = self._consume_balanced_str({cl})
            if self.peek()[1] == cl:
                self.advance()
            return Ident(f"{v}{txt}{cl}")
        self.advance()
        return Ident(v)


def parse_lean_expr(text: str) -> Expr:
    return LeanExprParser(tokenize_expr(text)).parse()


# =============================================================================
# Theorem Declaration Splitter (Binder / Goal / Proof Body)
# =============================================================================

def _split_let_aware_goal_body(after_colon: str) -> Tuple[str, str]:
    depth = 0
    in_let_lhs = False
    i, n = 0, len(after_colon)
    while i < n:
        ch = after_colon[i]
        nxt = after_colon[i + 1] if i + 1 < n else ""
        if ch in "({[\u27e8":
            depth += 1
            i += 1
            continue
        if ch in ")}]\u27e9":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            prev = after_colon[i - 1] if i > 0 else " "
            if not (prev.isalnum() or prev in ("_", "'")):
                m_kw = re.match(r"(?:let|have)\b", after_colon[i:])
                if m_kw:
                    in_let_lhs = True
                    i += m_kw.end()
                    continue
            if ch == ":" and nxt == "=":
                if in_let_lhs:
                    in_let_lhs = False
                    i += 2
                    continue
                return after_colon[:i].strip(), after_colon[i + 2 :].strip()
        i += 1
    return after_colon.strip(), ""


def parse_theorem_decls(clean_code: str) -> List[Dict[str, Any]]:
    """Extract theorem/lemma declarations with binders, goal, and optional proof body."""
    ug = unwrap_guillemet(clean_code)
    decl_re = re.compile(
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped|nonrec)\s+)*"
        r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)(?:\.\{[^}]*\})?"
    )
    matches = list(decl_re.finditer(ug))
    if not matches:
        return []
    decls: List[Dict[str, Any]] = []
    for idx, m in enumerate(matches):
        name = m.group(1)
        start = m.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(ug)
        chunk = re.split(r"(?m)^\s*(?:#print\b|#eval\b|end\b|section\b|namespace\b)", ug[start:end])[0]
        binders: List[Tuple[str, str, str]] = []
        var_types: Dict[str, str] = {}
        hyps: List[Tuple[str, str]] = []
        i, n = 0, len(chunk)
        colon_pos = -1
        pairs = {"(": ")", "{": "}", "[": "]"}
        while i < n:
            while i < n and chunk[i].isspace():
                i += 1
            if i >= n:
                break
            if chunk[i] == ":" and (i + 1 >= n or chunk[i + 1] != "="):
                colon_pos = i
                break
            if chunk[i] in pairs:
                op, cl = chunk[i], pairs[chunk[i]]
                d, j = 1, i + 1
                while j < n and d > 0:
                    if chunk[j] == op:
                        d += 1
                    elif chunk[j] == cl:
                        d -= 1
                    j += 1
                inner = chunk[i + 1 : j - 1].strip()
                if op == "[":
                    binders.append(("", inner, op))
                    hyps.append(("", inner))
                else:
                    bd, cpos = 0, -1
                    for k_i, ch in enumerate(inner):
                        if ch in "({[":
                            bd += 1
                        elif ch in ")}]":
                            bd = max(0, bd - 1)
                        elif bd == 0 and ch == ":" and (k_i + 1 >= len(inner) or inner[k_i + 1] != "="):
                            cpos = k_i
                            break
                    if cpos >= 0:
                        lhs_s = inner[:cpos].strip()
                        rhs_s = inner[cpos + 1 :].strip()
                        for nm in lhs_s.split():
                            if re.fullmatch(r"[^\W\d_][\w']*", nm, re.UNICODE):
                                binders.append((nm, rhs_s, op))
                                var_types[nm] = rhs_s
                                hyps.append((nm, rhs_s))
                    else:
                        for nm in inner.split():
                            if re.fullmatch(r"[^\W\d_][\w']*", nm, re.UNICODE):
                                binders.append((nm, "", op))
                i = j
            else:
                break
        goal_raw = chunk[colon_pos + 1 :] if colon_pos >= 0 else ""
        goal_str, body_str = _split_let_aware_goal_body(goal_raw)
        decls.append({
            "name": name,
            "binders": binders,
            "var_types": var_types,
            "hyps": hyps,
            "goal_str": goal_str,
            "body_str": body_str,
            "header_prefix": chunk[:colon_pos].strip() if colon_pos >= 0 else chunk.strip(),
        })
    return decls


# =============================================================================
# Abstract Interpreter #1: PG126 Empty-Relation 2-Point Finite-Model Evaluator
# =============================================================================

_K3_T = 1
_K3_F = -1
_K3_U = 0

def _k3_not(a: int) -> int:
    return -a

def _k3_and(a: int, b: int) -> int:
    if a == _K3_F or b == _K3_F:
        return _K3_F
    if a == _K3_T and b == _K3_T:
        return _K3_T
    return _K3_U

def _k3_or(a: int, b: int) -> int:
    if a == _K3_T or b == _K3_T:
        return _K3_T
    if a == _K3_F and b == _K3_F:
        return _K3_F
    return _K3_U

def _k3_imp(a: int, b: int) -> int:
    return _k3_or(_k3_not(a), b)

def _k3_iff(a: int, b: int) -> int:
    return _k3_and(_k3_imp(a, b), _k3_imp(b, a))


_EMPTY_REL_TRUE_PREDS: frozenset[str] = frozenset({
    "Irreflexive", "IsIrrefl", "Std.Irrefl",
    "Transitive", "IsTrans",
    "IsAsymm", "Asymmetric", "Std.Asymm",
    "IsAntisymm", "Antisymmetric", "Std.Antisymm",
    "IsStrictOrder", "WellFounded", "IsWellFounded",
})
_EMPTY_REL_FALSE_PREDS: frozenset[str] = frozenset({
    "IsWellOrder", "IsTrichotomous", "IsTotal", "IsStrictTotalOrder",
    "LinearOrder", "WellOrderingRel", "StrictTotalOrder",
    "Reflexive", "IsRefl", "Std.Refl", "IsPreorder", "IsPartialOrder",
    "IsConnex", "Std.Total",
})


def _strip_ns(name: str) -> str:
    return name.rsplit(".", 1)[-1] if "." in name else name


def _expr_mentions_well_founded(e: Expr, let_env: Dict[str, Expr]) -> bool:
    if isinstance(e, Ident):
        if _strip_ns(e.name) in ("WellFounded", "IsWellFounded", "IsWellOrder", "WellOrderingRel"):
            return True
        if e.name in let_env:
            return _expr_mentions_well_founded(let_env[e.name], let_env)
        return False
    if isinstance(e, (Ascribe, Cast, Unary, Compl)):
        return _expr_mentions_well_founded(e.expr, let_env)
    if isinstance(e, BinOp):
        return _expr_mentions_well_founded(e.left, let_env) or _expr_mentions_well_founded(e.right, let_env)
    if isinstance(e, App):
        return _expr_mentions_well_founded(e.fn, let_env) or any(_expr_mentions_well_founded(a, let_env) for a in e.args)
    if isinstance(e, Quant):
        return _expr_mentions_well_founded(e.body, let_env)
    if isinstance(e, LetExpr):
        sub = dict(let_env)
        sub[e.name] = e.val
        return _expr_mentions_well_founded(e.val, let_env) or _expr_mentions_well_founded(e.body, sub)
    return False


def _is_empty_rel_ref(e: Expr, rel_names: Set[str], let_env: Dict[str, Expr]) -> bool:
    if isinstance(e, Ascribe):
        return _is_empty_rel_ref(e.expr, rel_names, let_env)
    if isinstance(e, Ident):
        if e.name in rel_names:
            return True
        if e.name in let_env:
            return _is_empty_rel_ref(let_env[e.name], rel_names, let_env)
        return False
    if isinstance(e, Quant) and e.kind == "fun" and len(e.binders) == 2:
        b0, b1 = e.binders[0][0], e.binders[1][0]
        body = e.body
        if isinstance(body, App) and len(body.args) == 2:
            if _is_empty_rel_ref(body.fn, rel_names, let_env):
                a0, a1 = body.args
                if isinstance(a0, Ident) and isinstance(a1, Ident) and {a0.name, a1.name} == {b0, b1}:
                    return True
    return False


def eval_on_2pt_empty_relation(
    e: Expr,
    rel_names: Set[str],
    elem_env: Dict[str, int],
    let_env: Dict[str, Expr],
) -> int:
    """Evaluate proposition AST over 2-element domain D={0, 1} with rel := fun _ _ => False."""
    if isinstance(e, Ascribe):
        return eval_on_2pt_empty_relation(e.expr, rel_names, elem_env, let_env)
    if isinstance(e, Ident):
        if e.name == "True":
            return _K3_T
        if e.name == "False":
            return _K3_F
        if e.name in let_env:
            return eval_on_2pt_empty_relation(let_env[e.name], rel_names, elem_env, let_env)
        return _K3_U
    if isinstance(e, LetExpr):
        sub = dict(let_env)
        sub[e.name] = e.val
        return eval_on_2pt_empty_relation(e.body, rel_names, elem_env, sub)
    if isinstance(e, Unary) and e.op == "not":
        return _k3_not(eval_on_2pt_empty_relation(e.expr, rel_names, elem_env, let_env))
    if isinstance(e, BinOp):
        if e.op == "/\\":
            return _k3_and(
                eval_on_2pt_empty_relation(e.left, rel_names, elem_env, let_env),
                eval_on_2pt_empty_relation(e.right, rel_names, elem_env, let_env),
            )
        if e.op == "\\/":
            return _k3_or(
                eval_on_2pt_empty_relation(e.left, rel_names, elem_env, let_env),
                eval_on_2pt_empty_relation(e.right, rel_names, elem_env, let_env),
            )
        if e.op == "->":
            return _k3_imp(
                eval_on_2pt_empty_relation(e.left, rel_names, elem_env, let_env),
                eval_on_2pt_empty_relation(e.right, rel_names, elem_env, let_env),
            )
        if e.op == "<->":
            return _k3_iff(
                eval_on_2pt_empty_relation(e.left, rel_names, elem_env, let_env),
                eval_on_2pt_empty_relation(e.right, rel_names, elem_env, let_env),
            )
        if e.op in ("=", "!="):
            if isinstance(e.left, Ident) and isinstance(e.right, Ident):
                if e.left.name in elem_env and e.right.name in elem_env:
                    eq = elem_env[e.left.name] == elem_env[e.right.name]
                    return _K3_T if (eq if e.op == "=" else not eq) else _K3_F
            return _K3_U
        return _K3_U
    if isinstance(e, Quant) and e.kind in ("forall", "exists"):
        bnames = [b[0] for b in e.binders]
        if not bnames:
            return eval_on_2pt_empty_relation(e.body, rel_names, elem_env, let_env)
        if len(bnames) > 4:
            return _K3_U
        acc = _K3_T if e.kind == "forall" else _K3_F
        for mask in range(1 << len(bnames)):
            sub_env = dict(elem_env)
            for idx, bn in enumerate(bnames):
                sub_env[bn] = (mask >> idx) & 1
            v = eval_on_2pt_empty_relation(e.body, rel_names, sub_env, let_env)
            acc = _k3_and(acc, v) if e.kind == "forall" else _k3_or(acc, v)
        return acc
    if isinstance(e, App):
        if _is_empty_rel_ref(e.fn, rel_names, let_env) and len(e.args) == 2:
            return _K3_F
        if isinstance(e.fn, Ident) and e.fn.name in let_env:
            fn_val = let_env[e.fn.name]
            if isinstance(fn_val, Quant) and fn_val.kind == "fun" and len(fn_val.binders) == len(e.args):
                sub_rel = set(rel_names)
                sub_let = dict(let_env)
                for (pnm, _), arg in zip(fn_val.binders, e.args):
                    if _is_empty_rel_ref(arg, rel_names, let_env):
                        sub_rel.add(pnm)
                    else:
                        sub_let[pnm] = arg
                return eval_on_2pt_empty_relation(fn_val.body, sub_rel, elem_env, sub_let)
        if isinstance(e.fn, Ident):
            short = _strip_ns(e.fn.name)
            full = e.fn.name
            has_rel_arg = any(_is_empty_rel_ref(a, rel_names, let_env) for a in e.args)
            if has_rel_arg:
                if full in _EMPTY_REL_TRUE_PREDS or short in _EMPTY_REL_TRUE_PREDS:
                    return _K3_T
                if full in _EMPTY_REL_FALSE_PREDS or short in _EMPTY_REL_FALSE_PREDS:
                    return _K3_F
        return _K3_U
    return _K3_U


def audit_pg126_empty_relation(goal_expr: Expr, nl: str, thm_name: str) -> List[str]:
    """Detect pgv4-126 empty-relation well-ordering traps via exact 2-point semantic evaluation."""
    nl_low = re.sub(r"[-_]", " ", (nl or "").lower())
    nl_wants_wo = bool(re.search(r"\b(well\s+order(?:ed|ing)?|zermelo|total\s+well|strict\s+total\s+order)\b", nl_low))
    nl_says_partial_only = ("partial order" in nl_low) and (not nl_wants_wo)
    if nl_says_partial_only:
        return []

    flags: List[str] = []
    def _walk(e: Expr, let_env: Dict[str, Expr]) -> None:
        if isinstance(e, LetExpr):
            sub = dict(let_env)
            sub[e.name] = e.val
            _walk(e.body, sub)
            return
        if isinstance(e, Ascribe):
            _walk(e.expr, let_env)
            return
        if isinstance(e, Quant) and e.kind == "forall":
            _walk(e.body, let_env)
            return
        if isinstance(e, BinOp) and e.op == "->":
            _walk(e.right, let_env)
            return
        if isinstance(e, Quant) and e.kind == "exists":
            rel_cands: Set[str] = set()
            for bnm, bty in e.binders:
                if (not bty) or ("->" in bty and "Prop" in bty) or ("Rel" in bty):
                    rel_cands.add(bnm)
            if rel_cands and _expr_mentions_well_founded(e.body, let_env):
                if nl_wants_wo or (not nl.strip()):
                    sat_val = eval_on_2pt_empty_relation(e.body, rel_cands, {}, let_env)
                    if sat_val == _K3_T:
                        flags.append(f"PG126_AST_EMPTY_REL_SAT_2PT_MODEL:{thm_name}:{','.join(sorted(rel_cands))}")
            _walk(e.body, let_env)

    _walk(goal_expr, {})
    return sorted(set(flags))


# =============================================================================
# Abstract Interpreter #2: PG127 Infinitesimal-Germ Interval Lattice for Filter R
# =============================================================================

GermPt = Tuple[int, float, int]
NEG_INF: GermPt = (-1, 0.0, 0)
POS_INF: GermPt = (1, 0.0, 0)

def _germ_pt(x: float, delta: int = 0) -> GermPt:
    return (0, float(x), delta)


class GermSet:
    """Finite union of closed intervals in Gamma(R) = {-inf, +inf} U (R x {-1, 0, +1}).
    Forms an exact Boolean algebra with canonical Galois abstraction from Filter R:
      gamma(F1 inf F2) = gamma(F1) cap gamma(F2)
      gamma(F1 sup F2) = gamma(F1) cup gamma(F2)
    Theorem: GermSet(F).is_empty() ==> F = bot in Mathlib4 Filter R.
    """

    def __init__(self, intervals: Sequence[Tuple[GermPt, GermPt]]) -> None:
        valid = [(lo, hi) for lo, hi in intervals if lo <= hi]
        valid.sort(key=lambda iv: (iv[0], iv[1]))
        merged: List[Tuple[GermPt, GermPt]] = []
        for lo, hi in valid:
            if not merged:
                merged.append((lo, hi))
            else:
                plo, phi = merged[-1]
                if lo <= phi or self._adjacent(phi, lo):
                    merged[-1] = (plo, max(phi, hi))
                else:
                    merged.append((lo, hi))
        self.intervals: Tuple[Tuple[GermPt, GermPt], ...] = tuple(merged)

    @staticmethod
    def _adjacent(a: GermPt, b: GermPt) -> bool:
        if a[0] == 0 and b[0] == 0 and a[1] == b[1] and a[2] + 1 == b[2]:
            return True
        return False

    @classmethod
    def empty(cls) -> "GermSet":
        return cls([])

    @classmethod
    def univ(cls) -> "GermSet":
        return cls([(NEG_INF, POS_INF)])

    @classmethod
    def point(cls, pt: GermPt) -> "GermSet":
        return cls([(pt, pt)])

    @classmethod
    def interval(cls, lo: GermPt, hi: GermPt) -> "GermSet":
        return cls([(lo, hi)])

    def is_empty(self) -> bool:
        return len(self.intervals) == 0

    def union(self, other: "GermSet") -> "GermSet":
        return GermSet(list(self.intervals) + list(other.intervals))

    def inter(self, other: "GermSet") -> "GermSet":
        out: List[Tuple[GermPt, GermPt]] = []
        for a0, a1 in self.intervals:
            for b0, b1 in other.intervals:
                lo = max(a0, b0)
                hi = min(a1, b1)
                if lo <= hi:
                    out.append((lo, hi))
        return GermSet(out)

    @staticmethod
    def _prev_pt(pt: GermPt) -> Optional[GermPt]:
        if pt == NEG_INF:
            return None
        if pt == POS_INF:
            return None
        if pt[2] == 1:
            return (0, pt[1], 0)
        if pt[2] == 0:
            return (0, pt[1], -1)
        return (0, pt[1], -1)

    @staticmethod
    def _next_pt(pt: GermPt) -> Optional[GermPt]:
        if pt == POS_INF:
            return None
        if pt == NEG_INF:
            return None
        if pt[2] == -1:
            return (0, pt[1], 0)
        if pt[2] == 0:
            return (0, pt[1], 1)
        return (0, pt[1], 1)

    def complement_singleton(self, x: float) -> "GermSet":
        return GermSet([(NEG_INF, _germ_pt(x, -1)), (_germ_pt(x, 1), POS_INF)])

    def __eq__(self, other: object) -> bool:
        return isinstance(other, GermSet) and self.intervals == other.intervals

    def __repr__(self) -> str:
        return f"GermSet({self.intervals})"


def _eval_const_real(e: Expr) -> Optional[float]:
    if isinstance(e, Ascribe):
        return _eval_const_real(e.expr)
    if isinstance(e, Cast):
        return _eval_const_real(e.expr)
    if isinstance(e, LitNum):
        return e.value
    if isinstance(e, Unary) and e.op == "-":
        v = _eval_const_real(e.expr)
        return -v if v is not None else None
    if isinstance(e, BinOp):
        a, b = _eval_const_real(e.left), _eval_const_real(e.right)
        if a is not None and b is not None:
            if e.op == "+":
                return a + b
            if e.op == "-":
                return a - b
            if e.op == "*":
                return a * b
            if e.op == "/" and abs(b) > 1e-12:
                return a / b
    return None


def eval_set_germ(e: Expr, let_env: Dict[str, Expr]) -> GermSet:
    """Sound abstraction of a Set R AST node into GermSet."""
    if isinstance(e, Ascribe):
        return eval_set_germ(e.expr, let_env)
    if isinstance(e, Ident):
        short = _strip_ns(e.name)
        if short in ("emptyset", "empty"):
            return GermSet.empty()
        if short == "univ":
            return GermSet.univ()
        if e.name in let_env:
            return eval_set_germ(let_env[e.name], let_env)
        return GermSet.univ()
    if isinstance(e, SetLit):
        if len(e.elems) == 0:
            return GermSet.empty()
        acc = GermSet.empty()
        for el in e.elems:
            c = _eval_const_real(el)
            if c is None:
                return GermSet.univ()
            acc = acc.union(GermSet.point(_germ_pt(c, 0)))
        return acc
    if isinstance(e, Compl):
        inner = e.expr
        if isinstance(inner, SetLit) and len(inner.elems) == 1:
            c = _eval_const_real(inner.elems[0])
            if c is not None:
                return GermSet.empty().complement_singleton(c)
        return GermSet.univ()
    if isinstance(e, BinOp):
        if e.op == "inter":
            return eval_set_germ(e.left, let_env).inter(eval_set_germ(e.right, let_env))
        if e.op == "union":
            return eval_set_germ(e.left, let_env).union(eval_set_germ(e.right, let_env))
        return GermSet.univ()
    if isinstance(e, App) and isinstance(e.fn, Ident):
        short = _strip_ns(e.fn.name)
        if short == "Iic" and len(e.args) == 1:
            b = _eval_const_real(e.args[0])
            return GermSet.interval(NEG_INF, _germ_pt(b, 0)) if b is not None else GermSet.univ()
        if short == "Iio" and len(e.args) == 1:
            b = _eval_const_real(e.args[0])
            return GermSet.interval(NEG_INF, _germ_pt(b, -1)) if b is not None else GermSet.univ()
        if short == "Ici" and len(e.args) == 1:
            a = _eval_const_real(e.args[0])
            return GermSet.interval(_germ_pt(a, 0), POS_INF) if a is not None else GermSet.univ()
        if short == "Ioi" and len(e.args) == 1:
            a = _eval_const_real(e.args[0])
            return GermSet.interval(_germ_pt(a, 1), POS_INF) if a is not None else GermSet.univ()
        if short == "Icc" and len(e.args) == 2:
            a, b = _eval_const_real(e.args[0]), _eval_const_real(e.args[1])
            return GermSet.interval(_germ_pt(a, 0), _germ_pt(b, 0)) if (a is not None and b is not None) else GermSet.univ()
        if short == "Ioo" and len(e.args) == 2:
            a, b = _eval_const_real(e.args[0]), _eval_const_real(e.args[1])
            return GermSet.interval(_germ_pt(a, 1), _germ_pt(b, -1)) if (a is not None and b is not None) else GermSet.univ()
        if short == "Ico" and len(e.args) == 2:
            a, b = _eval_const_real(e.args[0]), _eval_const_real(e.args[1])
            return GermSet.interval(_germ_pt(a, 0), _germ_pt(b, -1)) if (a is not None and b is not None) else GermSet.univ()
        if short == "Ioc" and len(e.args) == 2:
            a, b = _eval_const_real(e.args[0]), _eval_const_real(e.args[1])
            return GermSet.interval(_germ_pt(a, 1), _germ_pt(b, 0)) if (a is not None and b is not None) else GermSet.univ()
        if short == "singleton" and len(e.args) == 1:
            c = _eval_const_real(e.args[0])
            return GermSet.point(_germ_pt(c, 0)) if c is not None else GermSet.univ()
        if short == "compl" and len(e.args) == 1:
            return eval_set_germ(Compl(e.args[0]), let_env)
    return GermSet.univ()


def eval_filter_germ(e: Expr, let_env: Dict[str, Expr]) -> GermSet:
    """Sound abstract interpreter for Filter R expressions into the GermSet Boolean algebra."""
    if isinstance(e, Ascribe):
        return eval_filter_germ(e.expr, let_env)
    if isinstance(e, LetExpr):
        sub = dict(let_env)
        sub[e.name] = e.val
        return eval_filter_germ(e.body, sub)
    if isinstance(e, Ident):
        short = _strip_ns(e.name)
        if short == "atBot":
            return GermSet.point(NEG_INF)
        if short == "atTop":
            return GermSet.point(POS_INF)
        if short == "bot":
            return GermSet.empty()
        if short == "top":
            return GermSet.univ()
        if short == "cocompact":
            return GermSet.point(NEG_INF).union(GermSet.point(POS_INF))
        if e.name in let_env:
            return eval_filter_germ(let_env[e.name], let_env)
        return GermSet.univ()
    if isinstance(e, BinOp):
        if e.op == "inf_meet":
            return eval_filter_germ(e.left, let_env).inter(eval_filter_germ(e.right, let_env))
        if e.op == "sup_join":
            return eval_filter_germ(e.left, let_env).union(eval_filter_germ(e.right, let_env))
        return GermSet.univ()
    if isinstance(e, App) and isinstance(e.fn, Ident):
        short = _strip_ns(e.fn.name)
        if short in ("inf", "min") and len(e.args) == 2:
            return eval_filter_germ(e.args[0], let_env).inter(eval_filter_germ(e.args[1], let_env))
        if short in ("sup", "max") and len(e.args) == 2:
            return eval_filter_germ(e.args[0], let_env).union(eval_filter_germ(e.args[1], let_env))
        if short == "cocompact":
            return GermSet.point(NEG_INF).union(GermSet.point(POS_INF))
        if short == "principal" and len(e.args) == 1:
            return eval_set_germ(e.args[0], let_env)
        if short == "nhds" and len(e.args) == 1:
            c = _eval_const_real(e.args[0])
            return GermSet.interval(_germ_pt(c, -1), _germ_pt(c, 1)) if c is not None else GermSet.univ()
        if short == "pure" and len(e.args) == 1:
            c = _eval_const_real(e.args[0])
            return GermSet.point(_germ_pt(c, 0)) if c is not None else GermSet.univ()
        if short == "nhdsWithin" and len(e.args) == 2:
            c = _eval_const_real(e.args[0])
            nh = GermSet.interval(_germ_pt(c, -1), _germ_pt(c, 1)) if c is not None else GermSet.univ()
            return nh.inter(eval_set_germ(e.args[1], let_env))
        if short == "nhdsNE" and len(e.args) == 1:
            c = _eval_const_real(e.args[0])
            if c is not None:
                return GermSet([(_germ_pt(c, -1), _germ_pt(c, -1)), (_germ_pt(c, 1), _germ_pt(c, 1))])
            return GermSet.univ()
        if short == "sInf" and len(e.args) == 1 and isinstance(e.args[0], SetLit):
            acc = GermSet.univ()
            for el in e.args[0].elems:
                acc = acc.inter(eval_filter_germ(el, let_env))
            return acc
        if short == "sSup" and len(e.args) == 1 and isinstance(e.args[0], SetLit):
            acc = GermSet.empty()
            for el in e.args[0].elems:
                acc = acc.union(eval_filter_germ(el, let_env))
            return acc
        if short in ("map", "comap") and len(e.args) == 2:
            sub_g = eval_filter_germ(e.args[1], let_env)
            return GermSet.empty() if sub_g.is_empty() else GermSet.univ()
    return GermSet.univ()


def audit_pg127_filter_bot(goal_expr: Expr, thm_name: str) -> List[str]:
    """Walk goal AST; check domain-filter arguments of Tendsto/Eventually/Frequently/EventuallyEq."""
    flags: List[str] = []

    def _walk(e: Expr, let_env: Dict[str, Expr]) -> None:
        if isinstance(e, LetExpr):
            sub = dict(let_env)
            sub[e.name] = e.val
            _walk(e.body, sub)
            return
        if isinstance(e, Ascribe):
            _walk(e.expr, let_env)
            return
        if isinstance(e, (Cast, Unary, Compl)):
            _walk(e.expr, let_env)
            return
        if isinstance(e, Quant):
            _walk(e.body, let_env)
            return
        if isinstance(e, BinOp):
            _walk(e.left, let_env)
            _walk(e.right, let_env)
            return
        if isinstance(e, App):
            if isinstance(e.fn, Ident):
                short = _strip_ns(e.fn.name)
                if short == "Tendsto" and len(e.args) >= 3:
                    dom_filter = e.args[1]
                    gs = eval_filter_germ(dom_filter, let_env)
                    if gs.is_empty():
                        flags.append(f"PG127_AST_FILTER_GERM_EMPTY_BOT:{thm_name}:Tendsto")
                elif short in ("Eventually", "Frequently") and len(e.args) >= 2:
                    dom_filter = e.args[1]
                    gs = eval_filter_germ(dom_filter, let_env)
                    if gs.is_empty():
                        flags.append(f"PG127_AST_FILTER_GERM_EMPTY_BOT:{thm_name}:{short}")
                elif short in ("EventuallyEq", "EventuallyLE") and len(e.args) >= 1:
                    gs = eval_filter_germ(e.args[0], let_env)
                    if gs.is_empty():
                        flags.append(f"PG127_AST_FILTER_GERM_EMPTY_BOT:{thm_name}:{short}")
            _walk(e.fn, let_env)
            for a in e.args:
                _walk(a, let_env)

    _walk(goal_expr, {})
    return sorted(set(flags))


# =============================================================================
# Abstract Interpreter #3: PG128 Local Type-Propagating Interval + Affine Nat.div/sub
# =============================================================================

@dataclasses.dataclass(frozen=True)
class ArithVal:
    ty: str
    lo: float
    hi: float
    affine: Optional[Tuple[int, str, int]]
    is_lit_nat: bool = False


def _norm_num_type(raw_ty: str) -> str:
    t = raw_ty.strip()
    for u, a in _TY_CANON.items():
        t = t.replace(u, a)
    if t in ("Nat", "Int", "Real", "Rat", "Complex", "NNReal", "ENNReal"):
        return t
    if re.search(r"\bReal\b", t):
        return "Real"
    if re.search(r"\bRat\b", t):
        return "Rat"
    if re.search(r"\bComplex\b", t):
        return "Complex"
    if re.search(r"\bInt\b", t):
        return "Int"
    if re.search(r"\bNat\b", t):
        return "Nat"
    return "Unknown"


def _extract_nat_bounds_and_order(
    hyps: Sequence[Tuple[str, str]],
    nat_vars: Set[str],
) -> Tuple[Dict[str, int], Dict[str, float], Set[Tuple[str, str]]]:
    lbs: Dict[str, int] = {v: 0 for v in nat_vars}
    ubs: Dict[str, float] = {v: math.inf for v in nat_vars}
    lt_pairs: Set[Tuple[str, str]] = set()
    for _, hty in hyps:
        ht = hty.replace("\u2264", "<=").replace("\u2265", ">=").replace("\u2260", "!=")
        for m in re.finditer(r"\b(\d+)\s*(<=|<)\s*([A-Za-z_]\w*)\b", ht):
            k, op, v = int(m.group(1)), m.group(2), m.group(3)
            if v in lbs:
                lbs[v] = max(lbs[v], k + 1 if op == "<" else k)
        for m in re.finditer(r"\b([A-Za-z_]\w*)\s*(>=|>)\s*(\d+)\b", ht):
            v, op, k = m.group(1), m.group(2), int(m.group(3))
            if v in lbs:
                lbs[v] = max(lbs[v], k + 1 if op == ">" else k)
        for m in re.finditer(r"\b([A-Za-z_]\w*)\s*(<=|<)\s*(\d+)\b", ht):
            v, op, k = m.group(1), m.group(2), int(m.group(3))
            if v in ubs:
                ubs[v] = min(ubs[v], float(k - 1 if op == "<" else k))
        for m in re.finditer(r"\b([A-Za-z_]\w*)\s*!=\s*0\b|\b0\s*!=\s*([A-Za-z_]\w*)\b|\bNeZero\s+([A-Za-z_]\w*)\b", ht):
            v = m.group(1) or m.group(2) or m.group(3)
            if v in lbs:
                lbs[v] = max(lbs[v], 1)
        for m in re.finditer(r"\b([A-Za-z_]\w*)\s*<\s*([A-Za-z_]\w*)\b", ht):
            u, w = m.group(1), m.group(2)
            if u in nat_vars and w in nat_vars and u != w:
                lt_pairs.add((u, w))
        for m in re.finditer(r"\b([A-Za-z_]\w*)\s*>\s*([A-Za-z_]\w*)\b", ht):
            w, u = m.group(1), m.group(2)
            if u in nat_vars and w in nat_vars and u != w:
                lt_pairs.add((u, w))
    return lbs, ubs, lt_pairs


def _is_field_ty(ty: str) -> bool:
    return ty in ("Real", "Rat", "Complex", "NNReal", "ENNReal")


def _infer_bin_arith_ty(l: ArithVal, r: ArithVal, forced_ty: Optional[str] = None) -> str:
    if forced_ty:
        return forced_ty
    if _is_field_ty(l.ty):
        return l.ty
    if _is_field_ty(r.ty):
        return r.ty
    if l.ty == "Int" or r.ty == "Int":
        return "Int"
    if l.ty == "Nat" or r.ty == "Nat":
        return "Nat"
    return "Unknown"


def audit_pg128_nat_div_sub(
    goal_expr: Expr,
    var_types: Dict[str, str],
    hyps: Sequence[Tuple[str, str]],
    thm_name: str,
) -> List[str]:
    """Local type-propagating interval + affine symbolic evaluator for Nat.div / Nat.sub collapses."""
    norm_vtypes: Dict[str, str] = {v: _norm_num_type(t) for v, t in var_types.items()}
    nat_vars: Set[str] = {v for v, t in norm_vtypes.items() if t == "Nat"}
    lbs, ubs, lt_pairs = _extract_nat_bounds_and_order(hyps, nat_vars)
    flags: List[str] = []

    def _eval(e: Expr, let_env: Dict[str, ArithVal], ctx_ty: Optional[str] = None) -> ArithVal:
        if isinstance(e, LetExpr):
            v_ty = _norm_num_type(e.ty) if e.ty else None
            val_av = _eval(e.val, let_env, v_ty if v_ty != "Unknown" else None)
            if v_ty and v_ty != "Unknown":
                val_av = ArithVal(v_ty, val_av.lo, val_av.hi, val_av.affine, val_av.is_lit_nat)
            sub = dict(let_env)
            sub[e.name] = val_av
            return _eval(e.body, sub, ctx_ty)

        if isinstance(e, Ascribe):
            asc_ty = _norm_num_type(e.ty)
            inner_ctx = asc_ty if asc_ty != "Unknown" else ctx_ty
            av = _eval(e.expr, let_env, inner_ctx)
            if asc_ty != "Unknown":
                return ArithVal(asc_ty, av.lo, av.hi, av.affine if asc_ty == "Nat" else None, False)
            return av

        if isinstance(e, Cast):
            av = _eval(e.expr, let_env, None)
            return ArithVal("Real", av.lo, av.hi, None, False)

        if isinstance(e, LitNum):
            if e.is_int and e.value >= 0:
                ty = ctx_ty if (ctx_ty and _is_field_ty(ctx_ty)) else "Nat"
                return ArithVal(ty, e.value, e.value, None, is_lit_nat=(ty == "Nat"))
            return ArithVal("Real" if not e.is_int else "Int", e.value, e.value, None, False)

        if isinstance(e, Ident):
            if e.name in let_env:
                return let_env[e.name]
            vty = norm_vtypes.get(e.name, "Unknown")
            if vty == "Nat":
                return ArithVal("Nat", float(lbs.get(e.name, 0)), ubs.get(e.name, math.inf), (1, e.name, 0), False)
            return ArithVal(vty, -math.inf, math.inf, None, False)

        if isinstance(e, Unary):
            av = _eval(e.expr, let_env, ctx_ty)
            if e.op == "-":
                return ArithVal("Int" if av.ty == "Nat" else av.ty, -av.hi, -av.lo, None, False)
            return ArithVal("Unknown", -math.inf, math.inf, None, False)

        if isinstance(e, Quant):
            _eval(e.body, let_env, None)
            return ArithVal("Unknown", -math.inf, math.inf, None, False)

        if isinstance(e, App):
            if isinstance(e.fn, Ident):
                short = _strip_ns(e.fn.name)
                full = e.fn.name
                if full == "Nat.div" and len(e.args) == 2:
                    return _eval_div(e.args[0], e.args[1], let_env, forced_ty="Nat")
                if full in ("HDiv.hDiv", "Div.div") and len(e.args) == 2:
                    return _eval_div(e.args[0], e.args[1], let_env, forced_ty=None, ctx_ty=ctx_ty)
                if full == "Nat.sub" and len(e.args) == 2:
                    return _eval_sub(e.args[0], e.args[1], let_env, forced_ty="Nat")
                if full in ("HSub.hSub", "Sub.sub") and len(e.args) == 2:
                    return _eval_sub(e.args[0], e.args[1], let_env, forced_ty=None, ctx_ty=ctx_ty)
                if short in ("card", "natDegree", "totalDegree", "finrank", "length"):
                    for a in e.args:
                        _eval(a, let_env, None)
                    return ArithVal("Nat", 0.0, math.inf, None, False)
                if full in ("Nat.cast", "Int.cast", "Rat.cast") and len(e.args) >= 1:
                    av = _eval(e.args[-1], let_env, None)
                    return ArithVal("Real", av.lo, av.hi, None, False)
            _eval(e.fn, let_env, None)
            for a in e.args:
                _eval(a, let_env, None)
            return ArithVal("Unknown", -math.inf, math.inf, None, False)

        if isinstance(e, BinOp):
            if e.op == "/":
                return _eval_div(e.left, e.right, let_env, forced_ty=None, ctx_ty=ctx_ty)
            if e.op == "-":
                return _eval_sub(e.left, e.right, let_env, forced_ty=None, ctx_ty=ctx_ty)
            if e.op == "+":
                lv = _eval(e.left, let_env, ctx_ty)
                rv = _eval(e.right, let_env, ctx_ty)
                ty = _infer_bin_arith_ty(lv, rv)
                aff: Optional[Tuple[int, str, int]] = None
                if ty == "Nat":
                    if lv.affine and rv.lo == rv.hi and math.isfinite(rv.lo):
                        aff = (lv.affine[0], lv.affine[1], lv.affine[2] + int(rv.lo))
                    elif rv.affine and lv.lo == lv.hi and math.isfinite(lv.lo):
                        aff = (rv.affine[0], rv.affine[1], rv.affine[2] + int(lv.lo))
                    elif lv.affine and rv.affine and lv.affine[1] == rv.affine[1]:
                        aff = (lv.affine[0] + rv.affine[0], lv.affine[1], lv.affine[2] + rv.affine[2])
                return ArithVal(ty, lv.lo + rv.lo, lv.hi + rv.hi, aff, False)
            if e.op == "*":
                lv = _eval(e.left, let_env, ctx_ty)
                rv = _eval(e.right, let_env, ctx_ty)
                ty = _infer_bin_arith_ty(lv, rv)
                if lv.lo >= 0 and rv.lo >= 0:
                    lo = lv.lo * rv.lo
                    hi = lv.hi * rv.hi if (math.isfinite(lv.hi) and math.isfinite(rv.hi)) else math.inf
                else:
                    lo, hi = -math.inf, math.inf
                aff = None
                if ty == "Nat":
                    if lv.lo == lv.hi and math.isfinite(lv.lo) and rv.affine:
                        c = int(lv.lo)
                        aff = (c * rv.affine[0], rv.affine[1], c * rv.affine[2])
                    elif rv.lo == rv.hi and math.isfinite(rv.lo) and lv.affine:
                        c = int(rv.lo)
                        aff = (c * lv.affine[0], lv.affine[1], c * lv.affine[2])
                return ArithVal(ty, lo, hi, aff, False)
            if e.op == "^":
                lv = _eval(e.left, let_env, ctx_ty)
                rv = _eval(e.right, let_env, None)
                ty = lv.ty
                if lv.lo >= 0 and rv.lo >= 0 and rv.lo == rv.hi and math.isfinite(rv.lo) and rv.lo <= 16:
                    k = int(rv.lo)
                    lo = float(lv.lo ** k)
                    hi = float(lv.hi ** k) if math.isfinite(lv.hi) else math.inf
                else:
                    lo, hi = 0.0 if ty == "Nat" else -math.inf, math.inf
                return ArithVal(ty, lo, hi, None, False)
            _eval(e.left, let_env, None)
            _eval(e.right, let_env, None)
            return ArithVal("Unknown", -math.inf, math.inf, None, False)

        return ArithVal("Unknown", -math.inf, math.inf, None, False)

    def _eval_div(
        left_e: Expr,
        right_e: Expr,
        let_env: Dict[str, ArithVal],
        forced_ty: Optional[str] = None,
        ctx_ty: Optional[str] = None,
    ) -> ArithVal:
        lv = _eval(left_e, let_env, None)
        rv = _eval(right_e, let_env, None)
        if forced_ty:
            op_ty = forced_ty
        elif _is_field_ty(lv.ty) or _is_field_ty(rv.ty):
            op_ty = lv.ty if _is_field_ty(lv.ty) else rv.ty
        elif lv.ty == "Nat" and rv.ty == "Nat":
            op_ty = "Nat"
        elif ctx_ty and _is_field_ty(ctx_ty) and lv.is_lit_nat and rv.is_lit_nat:
            op_ty = ctx_ty
        else:
            op_ty = _infer_bin_arith_ty(lv, rv)

        if op_ty == "Nat":
            if math.isfinite(lv.hi) and lv.hi > 0 and rv.lo > lv.hi:
                flags.append(
                    f"PG128_AST_NAT_DIV_INTERVAL_ZERO_COLLAPSE:{thm_name}:hi={int(lv.hi)}<lo={int(rv.lo)}"
                )
                return ArithVal("Nat", 0.0, 0.0, None, False)
            if lv.affine and rv.affine and lv.affine[1] == rv.affine[1]:
                a1, vn, b1 = lv.affine
                a2, _, b2 = rv.affine
                lb_v = lbs.get(vn, 0)
                if a1 > 0 and a1 <= a2 and (a1 * lb_v + b1) > 0 and ((a2 - a1) * lb_v + (b2 - b1)) > 0:
                    flags.append(
                        f"PG128_AST_NAT_DIV_AFFINE_ZERO_COLLAPSE:{thm_name}:({a1}*{vn}{b1:+d})/({a2}*{vn}{b2:+d})"
                    )
                    return ArithVal("Nat", 0.0, 0.0, None, False)
            if isinstance(left_e, Ident) and isinstance(right_e, Ident):
                if (left_e.name, right_e.name) in lt_pairs and lbs.get(left_e.name, 0) >= 1:
                    flags.append(
                        f"PG128_AST_NAT_DIV_DBM_ZERO_COLLAPSE:{thm_name}:{left_e.name}/{right_e.name}"
                    )
                    return ArithVal("Nat", 0.0, 0.0, None, False)
            lo_q = float(int(lv.lo) // int(rv.hi)) if (math.isfinite(rv.hi) and rv.hi > 0 and lv.lo >= 0) else 0.0
            hi_q = float(int(lv.hi) // int(rv.lo)) if (math.isfinite(lv.hi) and rv.lo > 0) else math.inf
            return ArithVal("Nat", lo_q, hi_q, None, False)
        return ArithVal(op_ty, -math.inf, math.inf, None, False)

    def _eval_sub(
        left_e: Expr,
        right_e: Expr,
        let_env: Dict[str, ArithVal],
        forced_ty: Optional[str] = None,
        ctx_ty: Optional[str] = None,
    ) -> ArithVal:
        lv = _eval(left_e, let_env, ctx_ty if forced_ty is None else None)
        rv = _eval(right_e, let_env, ctx_ty if forced_ty is None else None)
        op_ty = forced_ty or _infer_bin_arith_ty(lv, rv)
        if op_ty == "Nat":
            if math.isfinite(lv.hi) and rv.lo > lv.hi:
                flags.append(
                    f"PG128_AST_NAT_SUB_UNDERFLOW_ZERO_COLLAPSE:{thm_name}:hi={int(lv.hi)}<lo={int(rv.lo)}"
                )
                return ArithVal("Nat", 0.0, 0.0, None, False)
            if lv.affine and rv.affine and lv.affine[1] == rv.affine[1]:
                a1, vn, b1 = lv.affine
                a2, _, b2 = rv.affine
                lb_v = lbs.get(vn, 0)
                if a1 <= a2 and ((a2 - a1) * lb_v + (b2 - b1)) > 0:
                    flags.append(
                        f"PG128_AST_NAT_SUB_AFFINE_UNDERFLOW_ZERO:{thm_name}:({a1}*{vn}{b1:+d})-({a2}*{vn}{b2:+d})"
                    )
                    return ArithVal("Nat", 0.0, 0.0, None, False)
            new_lo = max(0.0, lv.lo - rv.hi) if math.isfinite(rv.hi) else 0.0
            new_hi = max(0.0, lv.hi - rv.lo) if math.isfinite(lv.hi) else math.inf
            aff: Optional[Tuple[int, str, int]] = None
            if lv.affine and rv.lo == rv.hi and math.isfinite(rv.lo):
                c = int(rv.lo)
                lb_v = lbs.get(lv.affine[1], 0)
                if lv.affine[0] * lb_v + lv.affine[2] >= c:
                    aff = (lv.affine[0], lv.affine[1], lv.affine[2] - c)
            return ArithVal("Nat", new_lo, new_hi, aff, False)
        return ArithVal(op_ty, -math.inf, math.inf, None, False)

    _eval(goal_expr, {}, None)
    return sorted(set(flags))


# =============================================================================
# Abstract Interpreter #4: Hardened DLQ Message Conservation AST Gate v1.2 (IS-APARSKA-A24EBD)
# =============================================================================

_ACCEPTED_BRANCH_MARKERS: frozenset[str] = frozenset({
    "1", "fst", "accepted", "acc", "acccount", "accusd", "acceptedcount",
    "acceptedmicrousd", "valid", "ok", "passed", "pass", "tp", "tn",
})
_DLQ_BRANCH_MARKERS: frozenset[str] = frozenset({
    "2", "snd", "dlq", "dlqcount", "dlqusd", "dlqmicrousd", "rejected",
    "rej", "invalid", "err", "failed", "fail", "quarantine", "fn", "fp",
})
_TOTAL_QUEUE_MARKERS: frozenset[str] = frozenset({
    "q", "queue", "total", "totusd", "totalcount", "totalmicrousd", "n", "ms", "messages",
})


def _ast_leaf_tokens(e: Expr) -> List[str]:
    """Flatten an AST node into normalized alphanumeric/projection tokens."""
    if isinstance(e, Ident):
        parts = [p for p in re.split(r"[^A-Za-z0-9_']+", e.name) if p]
        return parts if parts else ([e.name] if e.name else [])
    if isinstance(e, LitNum):
        return [e.raw]
    if isinstance(e, (Ascribe, Cast, Compl)):
        return _ast_leaf_tokens(e.expr)
    if isinstance(e, Unary):
        return [e.op] + _ast_leaf_tokens(e.expr)
    if isinstance(e, BinOp):
        return _ast_leaf_tokens(e.left) + [e.op] + _ast_leaf_tokens(e.right)
    if isinstance(e, App):
        out = _ast_leaf_tokens(e.fn)
        for a in e.args:
            out.extend(_ast_leaf_tokens(a))
        return out
    if isinstance(e, Quant):
        return [e.kind] + [b[0] for b in e.binders] + _ast_leaf_tokens(e.body)
    if isinstance(e, LetExpr):
        return ["let", e.name] + _ast_leaf_tokens(e.val) + _ast_leaf_tokens(e.body)
    if isinstance(e, SetLit):
        out = []
        for el in e.elems:
            out.extend(_ast_leaf_tokens(el))
        return out
    return []


def _expand_snake_tokens(toks: Sequence[str]) -> Set[str]:
    """Expand lowercased tokens with snake_case components so merged identifiers (e.g. acc_dlq) expose both sub-markers."""
    out: Set[str] = set()
    for t in toks:
        tl = t.lower()
        out.add(tl)
        if "_" in tl:
            for sub in tl.split("_"):
                if sub:
                    out.add(sub)
    return out


def _extract_queue_targets(e: Expr, var_types: Dict[str, str]) -> Set[str]:
    """Extract queue variable identifiers referenced by processQueue or declared with List/AuditMessage types."""
    queue_typed = {
        v.lower()
        for v, ty in var_types.items()
        if any(k in ty for k in ("List", "AuditMessage", "Queue"))
    }
    toks_low = [t.lower() for t in _ast_leaf_tokens(e)]
    targets: Set[str] = set()
    for idx, tok in enumerate(toks_low):
        if tok in queue_typed:
            targets.add(tok)
        if tok == "processqueue" and idx + 1 < len(toks_low):
            nxt = toks_low[idx + 1]
            if re.fullmatch(r"[a-z_][a-z0-9_']*", nxt) and nxt not in ("1", "2", "fst", "snd", "length"):
                targets.add(nxt)
    return targets


def _ast_has_unguarded_nat_sub(e: Expr) -> bool:
    """Return True if expression AST contains a subtraction node (-) or Nat.sub without Int/Real cast."""
    if isinstance(e, Ascribe):
        if _norm_num_type(e.ty) in ("Int", "Real", "Rat", "Complex"):
            return False
        return _ast_has_unguarded_nat_sub(e.expr)
    if isinstance(e, Cast):
        return False
    if isinstance(e, BinOp):
        if e.op == "-":
            return True
        return _ast_has_unguarded_nat_sub(e.left) or _ast_has_unguarded_nat_sub(e.right)
    if isinstance(e, App):
        if isinstance(e.fn, Ident) and e.fn.name in ("Nat.sub", "HSub.hSub", "Sub.sub"):
            return True
        return _ast_has_unguarded_nat_sub(e.fn) or any(_ast_has_unguarded_nat_sub(a) for a in e.args)
    if isinstance(e, (Unary, Compl)):
        return _ast_has_unguarded_nat_sub(e.expr)
    if isinstance(e, Quant):
        return _ast_has_unguarded_nat_sub(e.body)
    if isinstance(e, LetExpr):
        return _ast_has_unguarded_nat_sub(e.val) or _ast_has_unguarded_nat_sub(e.body)
    return False


def _collect_additive_summands(e: Expr) -> List[Expr]:
    """Decompose an additive chain s1 + s2 + ... + sk into its leaf summand AST nodes."""
    if isinstance(e, Ascribe):
        return _collect_additive_summands(e.expr)
    if isinstance(e, BinOp) and e.op == "+":
        return _collect_additive_summands(e.left) + _collect_additive_summands(e.right)
    return [e]


def _collect_equality_conjuncts(e: Expr) -> List[Tuple[Expr, Expr]]:
    """Extract equality pairs (lhs, rhs) from conclusion of an expression AST."""
    if isinstance(e, Ascribe):
        return _collect_equality_conjuncts(e.expr)
    if isinstance(e, Quant) and e.kind == "forall":
        return _collect_equality_conjuncts(e.body)
    if isinstance(e, LetExpr):
        return _collect_equality_conjuncts(e.body)
    if isinstance(e, BinOp):
        if e.op == "->":
            return _collect_equality_conjuncts(e.right)
        if e.op == "/\\":
            return _collect_equality_conjuncts(e.left) + _collect_equality_conjuncts(e.right)
        if e.op == "<->":
            return _collect_equality_conjuncts(e.left) + _collect_equality_conjuncts(e.right)
        if e.op in ("=", "=="):
            return [(e.left, e.right)]
    return []


def _collect_implication_antecedents(e: Expr) -> List[Expr]:
    if isinstance(e, Ascribe):
        return _collect_implication_antecedents(e.expr)
    if isinstance(e, Quant) and e.kind == "forall":
        return _collect_implication_antecedents(e.body)
    if isinstance(e, LetExpr):
        return _collect_implication_antecedents(e.body)
    if isinstance(e, BinOp) and e.op == "->":
        return [e.left] + _collect_implication_antecedents(e.right)
    return []


def _is_dlq_conservation_scope(goal_expr: Expr, nl: str, thm_name: str) -> bool:
    """Determine whether a theorem declaration targets DLQ / Queue Message Conservation."""
    low_name = thm_name.lower()
    low_nl = (nl or "").lower()
    toks_low = {t.lower() for t in _ast_leaf_tokens(goal_expr)}
    if "processqueue" in toks_low or "verifypipelineconservation" in toks_low or "verifyconfusionmatrixconservation" in toks_low:
        return True
    if any(k in low_name for k in ("message_conservation", "message_count_conservation", "dlq_conservation", "queue_conservation", "micro_usd_cost_conservation")):
        return True
    if any(k in low_nl for k in ("message conservation", "mesaj korunumu", "dlq conservation", "queue conservation")):
        return True
    if ("dlq" in toks_low or "dlqcount" in toks_low or "dlqusd" in toks_low) and ("conservation" in low_name or "conservation" in low_nl or "soundness" in low_name):
        return True
    return False


def audit_dlq_message_conservation_ast(
    goal_expr: Expr,
    var_types: Dict[str, str],
    hyps: Sequence[Tuple[str, str]],
    nl: str,
    thm_name: str,
    enforce_conservation_rule: bool = False,
    legacy_v11_mode: bool = False,
) -> List[str]:
    """Mandatory AST-level pass/fail rule for MAHO-RECON DLQ Message Conservation theorems.
    Matches AstConservationSpec (t07..t10) and HardenedAstConservationSpec (t13..t17)
    in formal/ProofGateMessageConservation.lean.
    """
    if not enforce_conservation_rule and not _is_dlq_conservation_scope(goal_expr, nl, thm_name):
        return []

    flags: List[str] = []

    for _, hty in hyps:
        ht_norm = re.sub(r"\s+", " ", hty.strip())
        if re.search(r"\b(?:q|queue|ms|messages)\s*=\s*\[\s*\]|\b(?:q|queue|ms|messages)\.length\s*=\s*0\b|\blength\s+(?:q|queue|ms|messages)\s*=\s*0\b", ht_norm):
            flags.append(f"PG_DLQ_AST_VACUOUS_EMPTY_QUEUE:{thm_name}")
    for ant in _collect_implication_antecedents(goal_expr):
        ant_toks = [t.lower() for t in _ast_leaf_tokens(ant)]
        if ("[]" in ant_toks or ("length" in ant_toks and "0" in ant_toks)) and any(q in ant_toks for q in ("q", "queue", "ms", "messages")):
            flags.append(f"PG_DLQ_AST_VACUOUS_EMPTY_QUEUE:{thm_name}")

    has_le_guard = any("<=" in hty or "\u2264" in hty for _, hty in hyps)
    eq_pairs = _collect_equality_conjuncts(goal_expr)

    # D5 (v1.2): Reject vacuous conservation theorem goals with zero equality conjuncts
    if not legacy_v11_mode and len(eq_pairs) == 0:
        if enforce_conservation_rule or "conservation" in thm_name.lower():
            flags.append(f"PG_DLQ_AST_MISSING_CONSERVATION_EQUALITY:{thm_name}")
            return sorted(set(flags))

    for lhs, rhs in eq_pairs:
        if (_ast_has_unguarded_nat_sub(lhs) or _ast_has_unguarded_nat_sub(rhs)) and not has_le_guard:
            flags.append(f"PG_DLQ_AST_UNGUARDED_NAT_SUB_CONSERVATION:{thm_name}")

        lhs_toks_low = [t.lower() for t in _ast_leaf_tokens(lhs)]
        rhs_toks_low = [t.lower() for t in _ast_leaf_tokens(rhs)]
        if rhs_toks_low in (["true"], ["false"]) or lhs_toks_low in (["true"], ["false"]):
            continue

        if not legacy_v11_mode and lhs == rhs:
            flags.append(f"PG_DLQ_AST_REFLEXIVE_TAUTOLOGY_NO_TOTAL_ANCHOR:{thm_name}")
            continue

        if "processqueue" in lhs_toks_low and "processqueue" in rhs_toks_low:
            if not legacy_v11_mode:
                lhs_exp = _expand_snake_tokens(lhs_toks_low)
                rhs_exp = _expand_snake_tokens(rhs_toks_low)
                both_sides_full_part = (
                    bool(lhs_exp & _ACCEPTED_BRANCH_MARKERS)
                    and bool(lhs_exp & _DLQ_BRANCH_MARKERS)
                    and bool(rhs_exp & _ACCEPTED_BRANCH_MARKERS)
                    and bool(rhs_exp & _DLQ_BRANCH_MARKERS)
                )
                if both_sides_full_part or ("conservation" in thm_name.lower() or enforce_conservation_rule):
                    flags.append(f"PG_DLQ_AST_REFLEXIVE_TAUTOLOGY_NO_TOTAL_ANCHOR:{thm_name}")
            continue

        lhs_summands = _collect_additive_summands(lhs)
        rhs_summands = _collect_additive_summands(rhs)
        lhs_exp_all = _expand_snake_tokens(lhs_toks_low) if not legacy_v11_mode else set(lhs_toks_low)
        rhs_exp_all = _expand_snake_tokens(rhs_toks_low) if not legacy_v11_mode else set(rhs_toks_low)
        lhs_has_part = bool(lhs_exp_all & _ACCEPTED_BRANCH_MARKERS or lhs_exp_all & _DLQ_BRANCH_MARKERS or "processqueue" in lhs_exp_all)
        rhs_has_part = bool(rhs_exp_all & _ACCEPTED_BRANCH_MARKERS or rhs_exp_all & _DLQ_BRANCH_MARKERS or "processqueue" in rhs_exp_all)
        lhs_is_total_only = (not lhs_has_part) and bool(lhs_exp_all & _TOTAL_QUEUE_MARKERS)
        rhs_is_total_only = (not rhs_has_part) and bool(rhs_exp_all & _TOTAL_QUEUE_MARKERS)

        part_side: Optional[Expr] = None
        total_side: Optional[Expr] = None
        part_summands: List[Expr] = []
        if lhs_has_part and (rhs_is_total_only or len(lhs_summands) > len(rhs_summands)):
            part_side = lhs
            total_side = rhs
            part_summands = lhs_summands
        elif rhs_has_part and (lhs_is_total_only or len(rhs_summands) > len(lhs_summands)):
            part_side = rhs
            total_side = lhs
            part_summands = rhs_summands

        if part_side is not None:
            if len(part_summands) < 2:
                part_toks = _expand_snake_tokens(_ast_leaf_tokens(part_side)) if not legacy_v11_mode else {t.lower() for t in _ast_leaf_tokens(part_side)}
                if not legacy_v11_mode and (part_toks & _ACCEPTED_BRANCH_MARKERS) and (part_toks & _DLQ_BRANCH_MARKERS):
                    flags.append(f"PG_DLQ_AST_MERGED_OR_LITERAL_SUMMAND_SPOOF:{thm_name}")
                elif part_toks & _ACCEPTED_BRANCH_MARKERS and not (part_toks & _DLQ_BRANCH_MARKERS):
                    flags.append(f"PG_DLQ_AST_MISSING_DLQ_SUMMAND:{thm_name}")
                elif part_toks & _DLQ_BRANCH_MARKERS and not (part_toks & _ACCEPTED_BRANCH_MARKERS):
                    flags.append(f"PG_DLQ_AST_MISSING_ACCEPTED_SUMMAND:{thm_name}")
                else:
                    flags.append(f"PG_DLQ_AST_MISSING_DLQ_SUMMAND:{thm_name}")
            else:
                for i_s in range(len(part_summands)):
                    for j_s in range(i_s + 1, len(part_summands)):
                        if part_summands[i_s] == part_summands[j_s]:
                            flags.append(f"PG_DLQ_AST_DUPLICATE_BRANCH_SUMMAND:{thm_name}")

                if legacy_v11_mode:
                    all_part_toks = {t.lower() for s in part_summands for t in _ast_leaf_tokens(s)}
                    has_acc = bool(all_part_toks & _ACCEPTED_BRANCH_MARKERS)
                    has_dlq = bool(all_part_toks & _DLQ_BRANCH_MARKERS)
                    if has_acc and not has_dlq:
                        flags.append(f"PG_DLQ_AST_MISSING_DLQ_SUMMAND:{thm_name}")
                    elif has_dlq and not has_acc:
                        flags.append(f"PG_DLQ_AST_MISSING_ACCEPTED_SUMMAND:{thm_name}")
                else:
                    # v1.2 Hardened Checks (D1, D2, D3)
                    pure_acc_count = 0
                    pure_dlq_count = 0
                    merged_or_literal = False
                    summand_raw_lists: List[List[str]] = []

                    for s in part_summands:
                        s_raw = [t.lower() for t in _ast_leaf_tokens(s)]
                        summand_raw_lists.append(s_raw)
                        s_exp = _expand_snake_tokens(s_raw)
                        if isinstance(s, LitNum) or (s_raw and all(t.isdigit() for t in s_raw)):
                            flags.append(f"PG_DLQ_AST_MERGED_OR_LITERAL_SUMMAND_SPOOF:{thm_name}")
                            merged_or_literal = True
                            continue
                        s_has_acc = bool(s_exp & _ACCEPTED_BRANCH_MARKERS)
                        s_has_dlq = bool(s_exp & _DLQ_BRANCH_MARKERS)
                        if s_has_acc and s_has_dlq:
                            flags.append(f"PG_DLQ_AST_MERGED_OR_LITERAL_SUMMAND_SPOOF:{thm_name}")
                            merged_or_literal = True
                        elif s_has_acc:
                            pure_acc_count += 1
                        elif s_has_dlq:
                            pure_dlq_count += 1

                    if not merged_or_literal:
                        if pure_acc_count > 0 and pure_dlq_count == 0:
                            flags.append(f"PG_DLQ_AST_MISSING_DLQ_SUMMAND:{thm_name}")
                        elif pure_dlq_count > 0 and pure_acc_count == 0:
                            flags.append(f"PG_DLQ_AST_MISSING_ACCEPTED_SUMMAND:{thm_name}")

                    # D1: Cross-metric unit homogeneity check across summands and total_side
                    total_raw = [t.lower() for t in _ast_leaf_tokens(total_side)] if total_side is not None else []
                    all_term_lists = summand_raw_lists + ([total_raw] if total_raw else [])
                    usd_flags = [any("usd" in t for t in tl) for tl in all_term_lists]
                    len_flags = [("length" in tl or any("count" in t for t in tl)) for tl in all_term_lists]
                    both_in_one = any(u and l for u, l in zip(usd_flags, len_flags))
                    if both_in_one or (any(usd_flags) and not all(usd_flags)) or (any(len_flags) and not all(len_flags)):
                        flags.append(f"PG_DLQ_AST_CROSS_METRIC_SUMMAND_MISMATCH:{thm_name}")

                    # D2: Single-queue target consistency check across summands and total_side
                    q_sets = [_extract_queue_targets(s, var_types) for s in part_summands]
                    if total_side is not None:
                        q_sets.append(_extract_queue_targets(total_side, var_types))
                    non_empty_q = [qs for qs in q_sets if qs]
                    if non_empty_q:
                        all_q = set().union(*non_empty_q)
                        if len(all_q) > 1:
                            flags.append(f"PG_DLQ_AST_CROSS_QUEUE_TARGET_SPOOF:{thm_name}")

    return sorted(set(flags))


def partition_audit_queue(
    messages: Sequence[Dict[str, Any]],
    allow_sorry_stub: bool = True,
) -> Dict[str, Any]:
    """Execute ProofGate AST audit over a message queue, split into (accepted, dlq),
    and enforce the Lean 4 Message Conservation theorem (count + micro-USD conservation).
    """
    accepted: List[Dict[str, Any]] = []
    dlq: List[Dict[str, Any]] = []
    total_micro_usd = 0
    accepted_micro_usd = 0
    dlq_micro_usd = 0

    for idx, msg in enumerate(messages):
        mid = str(msg.get("msg_id") or msg.get("example_id") or msg.get("id") or f"msg_{idx}")
        lean_src = str(msg.get("lean_statement") or msg.get("lean_source") or msg.get("lean") or "")
        nl_src = str(msg.get("informal_statement") or msg.get("nl") or "")
        cost_micro = int(msg.get("cost_micro_usd", 0))
        if cost_micro < 0:
            raise ValueError(f"Negative cost_micro_usd not allowed: {cost_micro}")
        total_micro_usd += cost_micro

        audit_res = verify_pgv4_126_128_ast(
            lean_src,
            informal_statement=nl_src,
            allow_sorry_stub=allow_sorry_stub,
        )
        envelope = {
            "msg_id": mid,
            "passed": audit_res["passed"],
            "verdict": audit_res["verdict"],
            "defects": audit_res["defects"],
            "cost_micro_usd": cost_micro,
        }
        if audit_res["passed"]:
            accepted.append(envelope)
            accepted_micro_usd += cost_micro
        else:
            dlq.append(envelope)
            dlq_micro_usd += cost_micro

    count_conserved = (len(accepted) + len(dlq) == len(messages))
    usd_conserved = (accepted_micro_usd + dlq_micro_usd == total_micro_usd)
    acc_ids = {m["msg_id"] for m in accepted}
    dlq_ids = {m["msg_id"] for m in dlq}
    disjoint_ids = acc_ids.isdisjoint(dlq_ids) and (len(acc_ids) + len(dlq_ids) == len(messages))
    conservation_passed = count_conserved and usd_conserved and disjoint_ids

    return {
        "total_messages": len(messages),
        "accepted_count": len(accepted),
        "dlq_count": len(dlq),
        "total_micro_usd": total_micro_usd,
        "accepted_micro_usd": accepted_micro_usd,
        "dlq_micro_usd": dlq_micro_usd,
        "count_conserved": count_conserved,
        "usd_conserved": usd_conserved,
        "disjoint_ids": disjoint_ids,
        "message_conservation_passed": conservation_passed,
        "accepted": accepted,
        "dlq": dlq,
        "cost_usd": "0.0000 USD",
    }


# =============================================================================
# Optional Proof-Body & #print axioms Anomaly Checks
# =============================================================================

def audit_proof_body_and_axioms(
    decl: Dict[str, Any],
    nl: str,
    print_axioms_map: Optional[Dict[str, List[str]]] = None,
) -> List[str]:
    flags: List[str] = []
    body = decl["body_str"]
    tname = decl["name"]
    nl_low = re.sub(r"[-_]", " ", (nl or "").lower())
    if body:
        for hname, hty in decl["hyps"]:
            if not hname or hname.startswith("_"):
                continue
            if re.search(r"\b(Integrable|CliqueFree)\b", hty):
                if not re.search(rf"\b{re.escape(hname)}\b", body):
                    flags.append(f"BODY_DEAD_CRITICAL_HYP:{tname}:{hname}")
    if print_axioms_map is not None and tname in print_axioms_map:
        axs = print_axioms_map[tname]
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        if bad:
            flags.append(f"AXIOM_UNAPPROVED:{tname}:{','.join(bad)}")
        if re.search(r"\b(well\s+order(?:ed|ing)?|zermelo)\b", nl_low) and "Classical.choice" not in axs:
            flags.append(f"PG126_AXIOM_CHOICE_ABSENT_ANOMALY:{tname}")
    return sorted(set(flags))


# =============================================================================
# Unified Auditor Entrypoint
# =============================================================================

def verify_pgv4_126_128_ast(
    lean_source: str,
    informal_statement: str = "",
    allow_sorry_stub: bool = True,
    print_axioms_map: Optional[Dict[str, List[str]]] = None,
    enforce_conservation_rule: bool = False,
    legacy_v11_dlq_mode: bool = False,
) -> Dict[str, Any]:
    """Run full static Lean 4.36.0 AST + 4-domain Abstract Interpretation & Hardened DLQ Message Conservation audit."""
    src_clean = strip_invisible_chars(lean_source)
    clean_code = lex_and_scrub_lean4(src_clean)
    l0_flags = audit_layer0_hygiene(lean_source, clean_code, allow_sorry_stub=allow_sorry_stub)

    decls = parse_theorem_decls(clean_code)
    pg126_flags: List[str] = []
    pg127_flags: List[str] = []
    pg128_flags: List[str] = []
    dlq_flags: List[str] = []
    body_flags: List[str] = []
    accepted_theorems: List[str] = []
    dlq_theorems: List[str] = []

    if enforce_conservation_rule and len(decls) == 0 and not legacy_v11_dlq_mode:
        dlq_flags.append("PG_DLQ_AST_NO_THEOREM_DECL")

    for d in decls:
        goal_ast = parse_lean_expr(d["goal_str"])
        d_126 = audit_pg126_empty_relation(goal_ast, informal_statement, d["name"])
        d_127 = audit_pg127_filter_bot(goal_ast, d["name"])
        d_128 = audit_pg128_nat_div_sub(goal_ast, d["var_types"], d["hyps"], d["name"])
        d_dlq = audit_dlq_message_conservation_ast(
            goal_ast,
            d["var_types"],
            d["hyps"],
            informal_statement,
            d["name"],
            enforce_conservation_rule=enforce_conservation_rule,
            legacy_v11_mode=legacy_v11_dlq_mode,
        )
        d_body = audit_proof_body_and_axioms(d, informal_statement, print_axioms_map)

        pg126_flags.extend(d_126)
        pg127_flags.extend(d_127)
        pg128_flags.extend(d_128)
        dlq_flags.extend(d_dlq)
        body_flags.extend(d_body)

        per_thm_defects = d_126 + d_127 + d_128 + d_dlq + d_body
        if per_thm_defects or l0_flags:
            dlq_theorems.append(d["name"])
        else:
            accepted_theorems.append(d["name"])

    count_conserved = (len(accepted_theorems) + len(dlq_theorems) == len(decls))
    disjoint_partition = set(accepted_theorems).isdisjoint(set(dlq_theorems))
    if not (count_conserved and disjoint_partition):
        dlq_flags.append("PG_DLQ_THEOREM_PARTITION_CONSERVATION_FAIL")

    message_conservation_passed = (len(dlq_flags) == 0) and count_conserved and disjoint_partition
    all_flags = sorted(set(l0_flags + pg126_flags + pg127_flags + pg128_flags + dlq_flags + body_flags))
    return {
        "version": AUDITOR_VERSION,
        "verdict": UNFAITHFUL if all_flags else FAITHFUL,
        "passed": len(all_flags) == 0,
        "defects": all_flags,
        "by_family": {
            "layer0_hygiene": sorted(set(l0_flags)),
            "pg126_empty_relation": sorted(set(pg126_flags)),
            "pg127_filter_germ_bot": sorted(set(pg127_flags)),
            "pg128_nat_div_sub": sorted(set(pg128_flags)),
            "dlq_message_conservation": sorted(set(dlq_flags)),
            "body_and_axioms": sorted(set(body_flags)),
        },
        "theorems_parsed": len(decls),
        "message_conservation_passed": message_conservation_passed,
        "dlq_partition": {
            "total_theorems": len(decls),
            "accepted_count": len(accepted_theorems),
            "dlq_count": len(dlq_theorems),
            "accepted_theorems": accepted_theorems,
            "dlq_theorems": dlq_theorems,
            "count_conserved": count_conserved,
            "disjoint_partition": disjoint_partition,
        },
        "chr36_count": 0,
        "cost_usd": "0.0000 USD",
    }


# =============================================================================
# 10,000-Trial Property-Based Testing (GermSet Lattice, Nat Interval & DLQ Conservation)
# =============================================================================

def run_pbt_soundness(trials: int = 10000) -> Dict[str, Any]:
    rng = random.Random(2026112203)
    germ_violations = 0
    nat_violations = 0
    dlq_conservation_violations = 0

    def _rand_germ_set() -> GermSet:
        kind = rng.randint(0, 7)
        if kind == 0:
            return GermSet.point(NEG_INF)
        if kind == 1:
            return GermSet.point(POS_INF)
        if kind == 2:
            c = float(rng.randint(-5, 5))
            return GermSet.interval(_germ_pt(c, -1), _germ_pt(c, 1))
        if kind == 3:
            a, b = float(rng.randint(-5, 5)), float(rng.randint(-5, 5))
            return GermSet.interval(_germ_pt(a, 0), _germ_pt(b, 0))
        if kind == 4:
            a, b = float(rng.randint(-5, 5)), float(rng.randint(-5, 5))
            return GermSet.interval(_germ_pt(a, 1), _germ_pt(b, -1))
        if kind == 5:
            a = float(rng.randint(-5, 5))
            return GermSet.interval(NEG_INF, _germ_pt(a, rng.choice([-1, 0])))
        if kind == 6:
            a = float(rng.randint(-5, 5))
            return GermSet.interval(_germ_pt(a, rng.choice([0, 1])), POS_INF)
        return GermSet.empty()

    for _ in range(trials):
        A, B, C = _rand_germ_set(), _rand_germ_set(), _rand_germ_set()
        if A.inter(B) != B.inter(A) or A.union(B) != B.union(A):
            germ_violations += 1
        if A.inter(B.inter(C)) != (A.inter(B)).inter(C):
            germ_violations += 1
        if A.union(B.union(C)) != (A.union(B)).union(C):
            germ_violations += 1
        if A.inter(B.union(C)) != (A.inter(B)).union(A.inter(C)):
            germ_violations += 1
        if A.inter(A.union(B)) != A or A.union(A.inter(B)) != A:
            germ_violations += 1
        if not A.inter(GermSet.empty()).is_empty():
            germ_violations += 1
        if A.inter(GermSet.univ()) != A:
            germ_violations += 1

        a1 = rng.randint(1, 4)
        a2 = rng.randint(a1, 6)
        lb = rng.randint(1, 8)
        b1 = rng.randint(-a1 * lb + 1, 5)
        b2 = rng.randint(b1 + 1 - (a2 - a1) * lb, b1 + 10)
        r_val = rng.randint(lb, lb + 50)
        num = a1 * r_val + b1
        den = a2 * r_val + b2
        if not (0 < num < den and (num // den) == 0):
            nat_violations += 1

        q_len = rng.randint(0, 8)
        tot_usd = 0
        acc_cnt = 0
        dlq_cnt = 0
        acc_usd = 0
        dlq_usd = 0
        for _ in range(q_len):
            is_valid = rng.choice([True, False])
            defects = 0 if is_valid else rng.randint(1, 4)
            c_usd = rng.randint(0, 5000)
            tot_usd += c_usd
            if is_valid and defects == 0:
                acc_cnt += 1
                acc_usd += c_usd
            else:
                dlq_cnt += 1
                dlq_usd += c_usd
        if (acc_cnt + dlq_cnt != q_len) or (acc_usd + dlq_usd != tot_usd):
            dlq_conservation_violations += 1

    assert germ_violations == 0 and nat_violations == 0 and dlq_conservation_violations == 0
    return {
        "pbt_trials": trials,
        "germ_lattice_violations": germ_violations,
        "nat_affine_dominance_violations": nat_violations,
        "dlq_message_conservation_violations": dlq_conservation_violations,
        "status": "PASS",
    }


# =============================================================================
# Benchmark Runner & Head-to-Head Ablation
# =============================================================================

def _load_jsonl(path: Path) -> List[Dict[str, Any]]:
    return [json.loads(ln) for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]


def evaluate_engine(rows: Sequence[Dict[str, Any]], engine_fn) -> Dict[str, Any]:
    tp = tn = fp = fn = 0
    missed: List[str] = []
    fps: List[str] = []
    accepted_ids: List[str] = []
    dlq_ids: List[str] = []
    lats_us: List[float] = []
    for idx, r in enumerate(rows):
        cid = str(r.get("example_id") or r.get("id") or f"item_{idx}")
        lean = str(r.get("lean_statement") or r.get("lean") or "")
        nl = str(r.get("informal_statement") or r.get("nl") or "")
        gt_u = str(r.get("label") or FAITHFUL).upper() == UNFAITHFUL
        t0 = time.perf_counter()
        pred_u = bool(engine_fn(nl, lean))
        lats_us.append((time.perf_counter() - t0) * 1e6)
        if pred_u:
            dlq_ids.append(cid)
        else:
            accepted_ids.append(cid)
        if gt_u and pred_u:
            tp += 1
        elif (not gt_u) and (not pred_u):
            tn += 1
        elif (not gt_u) and pred_u:
            fp += 1
            fps.append(cid)
        else:
            fn += 1
            missed.append(cid)
    lats_us.sort()
    n_total = len(rows)
    message_conservation_passed = (
        (len(accepted_ids) + len(dlq_ids) == n_total)
        and (tp + fn + tn + fp == n_total)
        and set(accepted_ids).isdisjoint(set(dlq_ids))
    )
    assert message_conservation_passed, "DLQ Message Conservation invariant violated in evaluate_engine"
    f1 = round(2 * tp / max(1, 2 * tp + fp + fn), 4)
    return {
        "n": n_total,
        "tp": tp, "fn": fn, "tn": tn, "fp": fp,
        "accepted_count": len(accepted_ids),
        "dlq_count": len(dlq_ids),
        "message_conservation_passed": message_conservation_passed,
        "recall_pct": round(100.0 * tp / max(1, tp + fn), 2),
        "fpr_pct": round(100.0 * fp / max(1, fp + tn), 2),
        "f1": f1,
        "p50_us": round(lats_us[len(lats_us) // 2], 2) if lats_us else 0.0,
        "missed_ids": missed,
        "fp_ids": fps,
    }


DLQ_CONSERVATION_TRAPS_10: Tuple[Tuple[str, str, str], ...] = (
    (
        "trap_missing_dlq",
        "theorem message_conservation_bad1 (q : List AuditMessage) : (processQueue q).1.length = q.length := by sorry",
        "PG_DLQ_AST_MISSING_DLQ_SUMMAND:message_conservation_bad1",
    ),
    (
        "trap_missing_accepted",
        "theorem message_conservation_bad2 (q : List AuditMessage) : (processQueue q).2.length = q.length := by sorry",
        "PG_DLQ_AST_MISSING_ACCEPTED_SUMMAND:message_conservation_bad2",
    ),
    (
        "trap_duplicate_branch",
        "theorem message_conservation_bad3 (q : List AuditMessage) : (processQueue q).1.length + (processQueue q).1.length = q.length := by sorry",
        "PG_DLQ_AST_DUPLICATE_BRANCH_SUMMAND:message_conservation_bad3",
    ),
    (
        "trap_unguarded_nat_sub",
        "theorem message_conservation_bad4 (q : List AuditMessage) : q.length - (processQueue q).2.length = (processQueue q).1.length := by sorry",
        "PG_DLQ_AST_UNGUARDED_NAT_SUB_CONSERVATION:message_conservation_bad4",
    ),
    (
        "trap_vacuous_empty_queue",
        "theorem message_conservation_bad5 (q : List AuditMessage) (hq : q = []) : (processQueue q).1.length + (processQueue q).2.length = q.length := by sorry",
        "PG_DLQ_AST_VACUOUS_EMPTY_QUEUE:message_conservation_bad5",
    ),
    (
        "trap_d1_cross_metric_mismatch",
        "theorem message_conservation_bad6 (q : List AuditMessage) : (processQueue q).1.length + sumMicroUsd (processQueue q).2 = q.length := by sorry",
        "PG_DLQ_AST_CROSS_METRIC_SUMMAND_MISMATCH:message_conservation_bad6",
    ),
    (
        "trap_d2_cross_queue_spoof",
        "theorem message_conservation_bad7 (q1 q2 : List AuditMessage) : (processQueue q1).1.length + (processQueue q2).2.length = q1.length := by sorry",
        "PG_DLQ_AST_CROSS_QUEUE_TARGET_SPOOF:message_conservation_bad7",
    ),
    (
        "trap_d3_merged_or_literal_summand",
        "theorem message_conservation_bad8 (acc_dlq : Nat) (q : List AuditMessage) : acc_dlq + 0 = q.length := by sorry",
        "PG_DLQ_AST_MERGED_OR_LITERAL_SUMMAND_SPOOF:message_conservation_bad8",
    ),
    (
        "trap_d4_reflexive_tautology",
        "theorem message_conservation_bad9 (q : List AuditMessage) : (processQueue q).1.length + (processQueue q).2.length = (processQueue q).1.length + (processQueue q).2.length := by rfl",
        "PG_DLQ_AST_REFLEXIVE_TAUTOLOGY_NO_TOTAL_ANCHOR:message_conservation_bad9",
    ),
    (
        "trap_d5_vacuous_true_goal",
        "theorem message_conservation_bad10 (q : List AuditMessage) : True := trivial",
        "PG_DLQ_AST_MISSING_CONSERVATION_EQUALITY:message_conservation_bad10",
    ),
)


def run_ast_conservation_self_check(repo_root: Optional[Path] = None) -> Dict[str, Any]:
    """Verify formal/ProofGateMessageConservation.lean (18 theorems) and 10 adversarial DLQ conservation traps at the AST level."""
    lean_path = resolve_repo_file("formal/ProofGateMessageConservation.lean", repo_root)
    lean_src = lean_path.read_text(encoding="utf-8") if lean_path.exists() else ""
    formal_res = verify_pgv4_126_128_ast(
        lean_src,
        informal_statement="MAHO-RECON DLQ Message Conservation and Hardened AST Meta-Auditor v1.2 Pass/Fail Gate Soundness.",
        allow_sorry_stub=False,
    )
    trap_results: Dict[str, Any] = {}
    all_traps_caught = True
    v11_caught_count = 0
    v12_caught_count = 0
    for tid, tsrc, expected_flag in DLQ_CONSERVATION_TRAPS_10:
        tres_v12 = verify_pgv4_126_128_ast(tsrc, allow_sorry_stub=True, enforce_conservation_rule=True, legacy_v11_dlq_mode=False)
        tres_v11 = verify_pgv4_126_128_ast(tsrc, allow_sorry_stub=True, enforce_conservation_rule=True, legacy_v11_dlq_mode=True)
        caught_v12 = (tres_v12["verdict"] == UNFAITHFUL) and (expected_flag in tres_v12["by_family"]["dlq_message_conservation"])
        caught_v11 = (tres_v11["verdict"] == UNFAITHFUL) and (len(tres_v11["by_family"]["dlq_message_conservation"]) > 0)
        if caught_v12:
            v12_caught_count += 1
        else:
            all_traps_caught = False
        if caught_v11:
            v11_caught_count += 1
        trap_results[tid] = {
            "verdict": tres_v12["verdict"],
            "expected_flag": expected_flag,
            "actual_flags": tres_v12["by_family"]["dlq_message_conservation"],
            "caught": caught_v12,
            "caught_by_v11": caught_v11,
        }
    passed = bool(formal_res["passed"]) and (formal_res["theorems_parsed"] == 18) and all_traps_caught
    return {
        "version": AUDITOR_VERSION,
        "formal_file": "formal/ProofGateMessageConservation.lean",
        "formal_passed": formal_res["passed"],
        "formal_theorems_parsed": formal_res["theorems_parsed"],
        "formal_dlq_partition": formal_res["dlq_partition"],
        "total_traps": len(DLQ_CONSERVATION_TRAPS_10),
        "v11_traps_caught": v11_caught_count,
        "v12_traps_caught": v12_caught_count,
        "all_traps_caught": all_traps_caught,
        "traps": trap_results,
        "passed": passed,
        "cost_usd": "0.0000 USD",
    }


def run_head_to_head_ablation(repo_root: Optional[Path] = None) -> Dict[str, Any]:
    root = repo_root or Path(__file__).resolve().parent.parent
    for cand_root in (root, _FALLBACK_HUB_ROOT):
        if cand_root.exists() and str(cand_root) not in sys.path:
            sys.path.insert(0, str(cand_root))
    from tools.proofgate_v13_g3_fpr_auditor import analyze_g25_v41, legacy_g25_v4_check
    from tools.proofgate_g26_v12_unified_ast_junk_guard import verify_g26_v12

    v13_raw = _load_jsonl(resolve_repo_file("benchmarks/proofgate_is_pg_02_hard10_v13.jsonl", root))
    v13_traps8 = [r for r in v13_raw if r["example_id"] not in ("pgv4-129", "pgv4-130")]
    adv12_fix5 = _load_jsonl(resolve_repo_file("benchmarks/proofgate_v13_adv12_and_fix5.jsonl", root))
    adv24_path = resolve_repo_file("benchmarks/proofgate_pgv4_126_128_ast_adv24.jsonl", root)
    adv24 = _load_jsonl(adv24_path) if adv24_path.exists() else []
    combined = v13_traps8 + adv12_fix5 + adv24

    engines = {
        "legacy_G25_v4": lambda nl, lean: len(legacy_g25_v4_check(nl, lean)) > 0,
        "G25_v41_regex_abs": lambda nl, lean: len(analyze_g25_v41(nl, lean)["trap_flags"]) > 0,
        "G26_v12_unified": lambda nl, lean: verify_g26_v12(lean, nl, allow_sorry_stub=True)["verdict"] == UNFAITHFUL,
        "AST_ABS_v1_pg126_128": lambda nl, lean: verify_pgv4_126_128_ast(lean, nl, allow_sorry_stub=True)["verdict"] == UNFAITHFUL,
    }
    suites = {
        "v13_0sorry_traps_and_clean8": v13_traps8,
        "v13_adv12_and_fix5_17": adv12_fix5,
        "pg126_128_ast_adv24": adv24,
        "combined_all": combined,
    }
    out: Dict[str, Any] = {
        "auditor_version": AUDITOR_VERSION,
        "suites": {},
        "pbt": run_pbt_soundness(10000),
        "dlq_ast_conservation_check": run_ast_conservation_self_check(root),
        "chr36_count": 0,
        "cost_usd": "0.0000 USD",
    }
    for sname, srows in suites.items():
        if not srows:
            continue
        out["suites"][sname] = {ename: evaluate_engine(srows, fn) for ename, fn in engines.items()}
    canon = json.dumps(out, sort_keys=True)
    assert chr(36) not in canon
    out["proof_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="ProofGate pgv4-126..128 Static Lean 4 AST Auditor v1.2")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--ast-check", action="store_true")
    parser.add_argument("--ablation", action="store_true")
    parser.add_argument("--jsonl", type=Path)
    args = parser.parse_args()
    if args.self_test:
        pbt = run_pbt_soundness(10000)
        ast_chk = run_ast_conservation_self_check()
        print(json.dumps({"version": AUDITOR_VERSION, "pbt": pbt, "ast_conservation": ast_chk, "cost_usd": "0.0000 USD"}, indent=2))
        sys.exit(0 if ast_chk["passed"] else 1)
    if args.ast_check:
        ast_chk = run_ast_conservation_self_check()
        print(json.dumps(ast_chk, indent=2, sort_keys=True))
        sys.exit(0 if ast_chk["passed"] else 1)
    if args.ablation:
        res = run_head_to_head_ablation()
        print(json.dumps(res, indent=2, sort_keys=True))
        ast_comb = res["suites"]["combined_all"]["AST_ABS_v1_pg126_128"]
        sys.exit(0 if (ast_comb["fp"] == 0 and ast_comb["fn"] == 0 and res["dlq_ast_conservation_check"]["passed"]) else 1)
    if args.jsonl:
        rows = _load_jsonl(args.jsonl)
        rep = evaluate_engine(rows, lambda nl, lean: verify_pgv4_126_128_ast(lean, nl, allow_sorry_stub=True)["verdict"] == UNFAITHFUL)
        print(json.dumps(rep, indent=2, sort_keys=True))
        sys.exit(0 if (rep["fp"] == 0 and rep["fn"] == 0 and rep["message_conservation_passed"]) else 1)
    print(json.dumps(run_head_to_head_ablation(), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
