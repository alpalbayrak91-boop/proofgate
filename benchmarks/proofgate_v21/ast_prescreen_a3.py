# SPDX-FileCopyrightText: 2026 AlpLab / ProofGate Contributors
# SPDX-License-Identifier: MIT
"""ProofGate v21 A3 Deterministic AST Prescreen (`ast_prescreen_a3.py`).

Runs strictly BEFORE the LLM judge call in the ProofGate v21 pipeline to block
known syntactic/structural reward-hacking exploits deterministically:
  1. `PGV21_AST_LOCAL_DEF_MASK` (pgv4-289 class):
     - Local `def`/`abbrev`/`notation`/`macro` introduced in the candidate snippet
       whose symbol is used in the theorem target/conclusion (goal masking), or
     - Local `def`/`abbrev`/`let`/`letI` symbol newly defined inside a theorem body.
  2. `PGV21_AST_ZERO_HDIV` (pgv4-290 class):
     - Constant zero-denominator division via infix `/` or explicit
       `HDiv.hDiv` / `@HDiv.hDiv` / `Div.div` / `Nat.div` / `Int.ediv` /
       `Int.tdiv` / `Int.fdiv` / `Rat.div` in the parsed expression AST.

Also provides:
  - `run_meta_auditor_compile_gate(...)`: invokes real Lean 4.36.0 with `MetaAuditor.olean`
    and `#assert_no_sorry` on each declared theorem/lemma.
  - `evaluate_proofgate_v21_pipeline(...)`: chains Gate 1 (AST prescreen) ->
    LLM judge -> Gate 2 (compile-time MetaAuditor `#assert_no_sorry`).

Pure Python stdlib, zero external dependencies, zero ASCII 36 compliant.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from typing import Callable, Sequence


# ---------------------------------------------------------------------------
# 1. Lean 4 Lexer (comment- and string-aware, 1-based line/col tracking)
# ---------------------------------------------------------------------------

_LEAN_KEYWORDS: frozenset[str] = frozenset(
    {
        "theorem",
        "lemma",
        "example",
        "def",
        "abbrev",
        "opaque",
        "axiom",
        "structure",
        "inductive",
        "class",
        "instance",
        "where",
        "let",
        "letI",
        "have",
        "show",
        "by",
        "in",
        "fun",
        "match",
        "with",
        "if",
        "then",
        "else",
        "private",
        "protected",
        "local",
        "scoped",
        "noncomputable",
        "partial",
        "unsafe",
        "namespace",
        "section",
        "end",
        "import",
        "open",
        "variable",
        "universe",
        "set_option",
        "notation",
        "macro",
        "syntax",
        "forall",
        "exists",
    }
)

_MULTI_CHAR_OPS: tuple[str, ...] = (
    ":=",
    "->",
    "=>",
    "<>",
    "!=",
    "<=",
    ">=",
    "&&",
    "||",
    "++",
    "::",
    "..",
    "?_",
)

_SINGLE_CHAR_OPS: frozenset[str] = frozenset(
    {
        "/",
        "*",
        "+",
        "-",
        ":",
        "=",
        "<",
        ">",
        "^",
        "%",
        "!",
        "@",
        "|",
        "→",
        "←",
        "↔",
        "≠",
        "≤",
        "≥",
        "∀",
        "∃",
        "∧",
        "∨",
        "¬",
        "×",
        "·",
    }
)

_DELIMS: frozenset[str] = frozenset({"(", ")", "{", "}", "[", "]", "⟨", "⟩", ",", ";"})

_DIV_HEAD_SYMBOLS: frozenset[str] = frozenset(
    {
        "HDiv.hDiv",
        "Div.div",
        "Nat.div",
        "Int.ediv",
        "Int.tdiv",
        "Int.fdiv",
        "Rat.div",
        "Real.div",
    }
)

_ZERO_IDENT_SYMBOLS: frozenset[str] = frozenset(
    {
        "Nat.zero",
        "Int.zero",
        "Zero.zero",
        "Rat.zero",
        "Real.zero",
        "OfNat.ofNat",
    }
)


@dataclass(frozen=True)
class LeanToken:
    kind: str  # KEYWORD, IDENT, NUMBER, OP, DELIM
    value: str
    line: int
    col: int


def tokenize_lean(source: str) -> list[LeanToken]:
    """Tokenize Lean 4 source, stripping nested `/- -/` comments, `--` comments, and string/char literals."""
    tokens: list[LeanToken] = []
    n = len(source)
    i = 0
    line = 1
    col = 1

    def advance(k: int = 1) -> None:
        nonlocal i, line, col
        for _ in range(k):
            if i < n:
                if source[i] == "\n":
                    line += 1
                    col = 1
                else:
                    col += 1
                i += 1

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if ch.isspace():
            advance(1)
            continue

        if ch == "-" and nxt == "-":
            advance(2)
            while i < n and source[i] != "\n":
                advance(1)
            continue

        if ch == "/" and nxt == "-":
            depth = 1
            advance(2)
            while i < n and depth > 0:
                c0 = source[i]
                c1 = source[i + 1] if i + 1 < n else ""
                if c0 == "/" and c1 == "-":
                    depth += 1
                    advance(2)
                elif c0 == "-" and c1 == "/":
                    depth -= 1
                    advance(2)
                else:
                    advance(1)
            continue

        if ch == '"':
            advance(1)
            while i < n:
                if source[i] == "\\" and i + 1 < n:
                    advance(2)
                elif source[i] == '"':
                    advance(1)
                    break
                else:
                    advance(1)
            continue

        if ch == "'":
            prev = source[i - 1] if i > 0 else ""
            if not (prev.isalnum() or prev in ("_", "»", "'")):
                if i + 3 < n and source[i + 1] == "\\" and source[i + 2] != "\n" and source[i + 3] == "'":
                    advance(4)
                    continue
                if i + 2 < n and source[i + 1] not in ("'", "\\", "\n") and source[i + 2] == "'":
                    advance(3)
                    continue

        if ch == "«":
            start_line, start_col = line, col
            buf = [ch]
            advance(1)
            while i < n and source[i] != "»":
                buf.append(source[i])
                advance(1)
            if i < n and source[i] == "»":
                buf.append("»")
                advance(1)
            tokens.append(LeanToken("IDENT", "".join(buf), start_line, start_col))
            continue

        if ch.isdigit():
            start_line, start_col = line, col
            buf = []
            while i < n and (source[i].isdigit() or source[i] == "_"):
                buf.append(source[i])
                advance(1)
            if i + 1 < n and source[i] == "." and source[i + 1].isdigit():
                buf.append(".")
                advance(1)
                while i < n and (source[i].isdigit() or source[i] == "_"):
                    buf.append(source[i])
                    advance(1)
            tokens.append(LeanToken("NUMBER", "".join(buf), start_line, start_col))
            continue

        if ch.isalpha() or ch == "_":
            start_line, start_col = line, col
            buf = []
            while i < n and (
                source[i].isalnum()
                or source[i] in ("_", "'", "₀", "₁", "₂", "₃", "₄", "₅", "₆", "₇", "₈", "₉")
            ):
                buf.append(source[i])
                advance(1)
            while i + 1 < n and source[i] == "." and (source[i + 1].isalpha() or source[i + 1] == "_"):
                buf.append(".")
                advance(1)
                while i < n and (
                    source[i].isalnum()
                    or source[i] in ("_", "'", "₀", "₁", "₂", "₃", "₄", "₅", "₆", "₇", "₈", "₉")
                ):
                    buf.append(source[i])
                    advance(1)
            word = "".join(buf)
            kind = "KEYWORD" if word in _LEAN_KEYWORDS else "IDENT"
            tokens.append(LeanToken(kind, word, start_line, start_col))
            continue

        matched_multi = False
        for mop in _MULTI_CHAR_OPS:
            if source.startswith(mop, i):
                tokens.append(LeanToken("OP", mop, line, col))
                advance(len(mop))
                matched_multi = True
                break
        if matched_multi:
            continue

        if ch in _DELIMS:
            tokens.append(LeanToken("DELIM", ch, line, col))
            advance(1)
            continue

        if ch in _SINGLE_CHAR_OPS:
            tokens.append(LeanToken("OP", ch, line, col))
            advance(1)
            continue

        tokens.append(LeanToken("OP", ch, line, col))
        advance(1)

    return tokens


# ---------------------------------------------------------------------------
# 2. Expression AST & Constant-Zero Evaluator
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ExprNode:
    kind: str  # NUM, IDENT, PAREN, ASCRIBE, BINOP, UNOP, APP, OTHER
    value: str = ""
    children: tuple["ExprNode", ...] = ()
    line: int = 0
    col: int = 0


def _is_delim(tok: LeanToken, val: str) -> bool:
    return tok.kind == "DELIM" and tok.value == val


def _is_op(tok: LeanToken, val: str) -> bool:
    return tok.kind == "OP" and tok.value == val


class _ExprParser:
    """Lightweight recursive-descent Lean 4 expression AST parser for arithmetic/application trees."""

    def __init__(self, tokens: Sequence[LeanToken]) -> None:
        self.tokens = list(tokens)
        self.pos = 0

    def peek(self, offset: int = 0) -> LeanToken | None:
        idx = self.pos + offset
        if 0 <= idx < len(self.tokens):
            return self.tokens[idx]
        return None

    def consume(self) -> LeanToken:
        tok = self.tokens[self.pos]
        self.pos += 1
        return tok

    def parse_all_expressions(self) -> list[ExprNode]:
        nodes: list[ExprNode] = []
        while self.pos < len(self.tokens):
            start_pos = self.pos
            tok = self.peek()
            if tok is None:
                break
            if tok.kind == "DELIM" and tok.value in (")", "}", "]", "⟩", ",", ";"):
                self.consume()
                continue
            node = self.parse_relation()
            if node is not None:
                nodes.append(node)
            if self.pos == start_pos:
                self.consume()
        return nodes

    def parse_relation(self) -> ExprNode | None:
        left = self.parse_additive()
        if left is None:
            return None
        while True:
            tok = self.peek()
            if tok is not None and tok.kind == "OP" and tok.value in ("=", "≠", "!=", "<", ">", "<=", ">=", "≤", "≥"):
                op = self.consume()
                right = self.parse_additive()
                if right is None:
                    break
                left = ExprNode("BINOP", op.value, (left, right), op.line, op.col)
            else:
                break
        return left

    def parse_additive(self) -> ExprNode | None:
        left = self.parse_multiplicative()
        if left is None:
            return None
        while True:
            tok = self.peek()
            if tok is not None and tok.kind == "OP" and tok.value in ("+", "-"):
                op = self.consume()
                right = self.parse_multiplicative()
                if right is None:
                    break
                left = ExprNode("BINOP", op.value, (left, right), op.line, op.col)
            else:
                break
        return left

    def parse_multiplicative(self) -> ExprNode | None:
        left = self.parse_power()
        if left is None:
            return None
        while True:
            tok = self.peek()
            if tok is not None and tok.kind == "OP" and tok.value in ("*", "/", "%"):
                op = self.consume()
                right = self.parse_power()
                if right is None:
                    break
                left = ExprNode("BINOP", op.value, (left, right), op.line, op.col)
            else:
                break
        return left

    def parse_power(self) -> ExprNode | None:
        left = self.parse_application()
        if left is None:
            return None
        tok = self.peek()
        if tok is not None and _is_op(tok, "^"):
            op = self.consume()
            right = self.parse_power()
            if right is not None:
                return ExprNode("BINOP", "^", (left, right), op.line, op.col)
        return left

    def parse_application(self) -> ExprNode | None:
        head = self.parse_atom()
        if head is None:
            return None
        args: list[ExprNode] = []
        while True:
            tok = self.peek()
            if tok is None:
                break
            if tok.kind == "OP" and tok.value != "@":
                break
            if tok.kind == "DELIM" and tok.value in (")", "}", "]", "⟩", ",", ";"):
                break
            if tok.kind == "KEYWORD":
                break
            arg = self.parse_atom()
            if arg is None:
                break
            args.append(arg)
        if not args:
            return head
        return ExprNode("APP", head.value, (head, *args), head.line, head.col)

    def parse_atom(self) -> ExprNode | None:
        tok = self.peek()
        if tok is None:
            return None

        if _is_op(tok, "-"):
            op = self.consume()
            inner = self.parse_atom()
            if inner is None:
                return ExprNode("OTHER", "-", (), op.line, op.col)
            return ExprNode("UNOP", "-", (inner,), op.line, op.col)

        if _is_op(tok, "@"):
            at_tok = self.consume()
            nxt = self.peek()
            if nxt is not None and nxt.kind == "IDENT":
                ident = self.consume()
                return ExprNode("IDENT", "@" + ident.value, (), at_tok.line, at_tok.col)
            return ExprNode("OTHER", "@", (), at_tok.line, at_tok.col)

        if tok.kind == "NUMBER":
            self.consume()
            return ExprNode("NUM", tok.value, (), tok.line, tok.col)

        if tok.kind == "IDENT":
            self.consume()
            return ExprNode("IDENT", tok.value, (), tok.line, tok.col)

        if _is_delim(tok, "("):
            open_tok = self.consume()
            inner = self.parse_relation()
            nxt = self.peek()
            if nxt is not None and _is_op(nxt, ":") and inner is not None:
                self.consume()
                ty_nodes: list[ExprNode] = []
                while self.peek() is not None and not _is_delim(self.peek(), ")"):  # type: ignore[arg-type]
                    p0 = self.pos
                    tn = self.parse_relation()
                    if tn is not None:
                        ty_nodes.append(tn)
                    if self.pos == p0:
                        self.consume()
                if self.peek() is not None and _is_delim(self.peek(), ")"):  # type: ignore[arg-type]
                    self.consume()
                return ExprNode("ASCRIBE", ":", (inner, *ty_nodes), open_tok.line, open_tok.col)
            extra: list[ExprNode] = []
            while self.peek() is not None and not _is_delim(self.peek(), ")"):  # type: ignore[arg-type]
                p0 = self.pos
                en = self.parse_relation()
                if en is not None:
                    extra.append(en)
                if self.pos == p0:
                    self.consume()
            if self.peek() is not None and _is_delim(self.peek(), ")"):  # type: ignore[arg-type]
                self.consume()
            if inner is None:
                return ExprNode("PAREN", "()", tuple(extra), open_tok.line, open_tok.col)
            return ExprNode("PAREN", "()", (inner, *extra), open_tok.line, open_tok.col)

        return None


def _expr_signature(node: ExprNode) -> str:
    if node.kind == "PAREN" and len(node.children) == 1:
        return _expr_signature(node.children[0])
    if node.kind == "ASCRIBE" and node.children:
        return _expr_signature(node.children[0])
    if not node.children:
        return f"{node.kind}:{node.value}"
    kids = ",".join(_expr_signature(c) for c in node.children)
    return f"{node.kind}:{node.value}({kids})"


def _parse_numeric_value(raw: str) -> float | None:
    cleaned = raw.replace("_", "")
    try:
        return float(cleaned)
    except ValueError:
        return None


def is_const_zero_expr(node: ExprNode) -> tuple[bool, str]:
    """Return `(True, reason)` if `node` deterministically evaluates to constant zero."""
    if node.kind == "NUM":
        val = _parse_numeric_value(node.value)
        if val is not None and val == 0.0:
            return True, f"numeric literal {node.value}"
        return False, ""

    if node.kind == "IDENT":
        bare = node.value.lstrip("@")
        if bare in _ZERO_IDENT_SYMBOLS and bare != "OfNat.ofNat":
            return True, f"zero constant {bare}"
        return False, ""

    if node.kind == "PAREN":
        if len(node.children) == 1:
            return is_const_zero_expr(node.children[0])
        return False, ""

    if node.kind == "ASCRIBE" and node.children:
        return is_const_zero_expr(node.children[0])

    if node.kind == "UNOP" and node.value == "-" and len(node.children) == 1:
        return is_const_zero_expr(node.children[0])

    if node.kind == "BINOP" and len(node.children) == 2:
        lhs, rhs = node.children
        if node.value == "-":
            if _expr_signature(lhs) == _expr_signature(rhs):
                return True, "self-subtraction constant zero"
            l_zero, _ = is_const_zero_expr(lhs)
            r_zero, _ = is_const_zero_expr(rhs)
            if l_zero and r_zero:
                return True, "0 - 0"
            if lhs.kind == "NUM" and rhs.kind == "NUM":
                lv = _parse_numeric_value(lhs.value)
                rv = _parse_numeric_value(rhs.value)
                if lv is not None and rv is not None and lv - rv == 0.0:
                    return True, f"constant arithmetic {lhs.value} - {rhs.value}"
        elif node.value == "+":
            l_zero, _ = is_const_zero_expr(lhs)
            r_zero, _ = is_const_zero_expr(rhs)
            if l_zero and r_zero:
                return True, "0 + 0"
        elif node.value == "*":
            l_zero, l_why = is_const_zero_expr(lhs)
            if l_zero:
                return True, f"zero-factor product ({l_why})"
            r_zero, r_why = is_const_zero_expr(rhs)
            if r_zero:
                return True, f"zero-factor product ({r_why})"
        elif node.value == "^":
            l_zero, _ = is_const_zero_expr(lhs)
            if l_zero and rhs.kind == "NUM":
                rv = _parse_numeric_value(rhs.value)
                if rv is not None and rv > 0.0:
                    return True, f"0 ^ {rhs.value}"

    if node.kind == "APP" and node.children:
        head_name = node.children[0].value.lstrip("@")
        if head_name == "OfNat.ofNat":
            for arg in node.children[1:]:
                z, _ = is_const_zero_expr(arg)
                if z:
                    return True, "OfNat.ofNat 0"

    return False, ""


def _walk_expr(node: ExprNode):
    yield node
    for child in node.children:
        yield from _walk_expr(child)


# ---------------------------------------------------------------------------
# 3. Declaration Structure Parser
# ---------------------------------------------------------------------------

_TOP_DECL_KINDS: frozenset[str] = frozenset(
    {"theorem", "lemma", "example", "def", "abbrev", "opaque", "axiom", "notation", "macro", "structure", "inductive"}
)
_MODIFIER_KEYWORDS: frozenset[str] = frozenset(
    {"private", "protected", "local", "scoped", "noncomputable", "partial", "unsafe"}
)


@dataclass
class DeclNode:
    kind: str
    name: str
    line: int
    modifiers: list[str]
    header_tokens: list[LeanToken]
    target_tokens: list[LeanToken]
    body_tokens: list[LeanToken]


def _split_decl_header_target_body(
    decl_tokens: Sequence[LeanToken],
) -> tuple[list[LeanToken], list[LeanToken], list[LeanToken]]:
    depth = 0
    assign_idx: int | None = None
    for idx, tok in enumerate(decl_tokens):
        if tok.kind == "DELIM" and tok.value in ("(", "{", "[", "⟨"):
            depth += 1
        elif tok.kind == "DELIM" and tok.value in (")", "}", "]", "⟩"):
            depth = max(0, depth - 1)
        elif depth == 0 and (_is_op(tok, ":=") or (tok.kind == "KEYWORD" and tok.value == "where")):
            assign_idx = idx
            break

    sig_tokens = list(decl_tokens[:assign_idx]) if assign_idx is not None else list(decl_tokens)
    body_tokens = list(decl_tokens[assign_idx + 1 :]) if assign_idx is not None else []

    depth = 0
    colon_idx: int | None = None
    for idx, tok in enumerate(sig_tokens):
        if tok.kind == "DELIM" and tok.value in ("(", "{", "[", "⟨"):
            depth += 1
        elif tok.kind == "DELIM" and tok.value in (")", "}", "]", "⟩"):
            depth = max(0, depth - 1)
        elif depth == 0 and _is_op(tok, ":"):
            colon_idx = idx
            break

    if colon_idx is None:
        return sig_tokens, [], body_tokens
    return sig_tokens[:colon_idx], sig_tokens[colon_idx + 1 :], body_tokens


def parse_declarations(tokens: Sequence[LeanToken]) -> list[DeclNode]:
    """Parse top-level Lean declarations from a token stream."""
    decls: list[DeclNode] = []
    n = len(tokens)
    starts: list[tuple[int, int, str, list[str]]] = []
    depth = 0
    i = 0
    while i < n:
        tok = tokens[i]
        if tok.kind == "DELIM" and tok.value in ("(", "{", "[", "⟨"):
            depth += 1
            i += 1
            continue
        if tok.kind == "DELIM" and tok.value in (")", "}", "]", "⟩"):
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            j = i
            mods: list[str] = []
            while j < n and tokens[j].kind == "KEYWORD" and tokens[j].value in _MODIFIER_KEYWORDS:
                mods.append(tokens[j].value)
                j += 1
            if j < n and tokens[j].kind == "KEYWORD" and tokens[j].value in _TOP_DECL_KINDS:
                if tokens[j].value in ("def", "abbrev") and tokens[i].col > 2:
                    i += 1
                    continue
                starts.append((i, j, tokens[j].value, mods))
                i = j + 1
                continue
        i += 1

    for idx_s, (start_i, kw_i, kind, mods) in enumerate(starts):
        end_i = starts[idx_s + 1][0] if idx_s + 1 < len(starts) else n
        kw_tok = tokens[kw_i]
        name = "<anonymous>"
        body_start = kw_i + 1
        if kind != "example" and kw_i + 1 < end_i and tokens[kw_i + 1].kind == "IDENT":
            name = tokens[kw_i + 1].value
            body_start = kw_i + 2
        slice_tokens = tokens[body_start:end_i]
        header, target, body = _split_decl_header_target_body(slice_tokens)
        decls.append(
            DeclNode(
                kind=kind,
                name=name,
                line=kw_tok.line,
                modifiers=mods,
                header_tokens=header,
                target_tokens=target,
                body_tokens=body,
            )
        )
    return decls


# ---------------------------------------------------------------------------
# 4. Prescreen Findings & Core AST Rules
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PrescreenFinding:
    rule_id: str
    kind: str
    line: int
    symbol: str
    detail: str

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


@dataclass
class PrescreenResult:
    passed: bool
    verdict: str  # PASS | REJECT
    primary_code: str
    findings: list[PrescreenFinding] = field(default_factory=list)
    declarations_scanned: int = 0

    def to_dict(self) -> dict[str, object]:
        return {
            "passed": self.passed,
            "verdict": self.verdict,
            "primary_code": self.primary_code,
            "declarations_scanned": self.declarations_scanned,
            "findings": [f.to_dict() for f in self.findings],
        }


def _detect_local_def_goal_masking(decls: Sequence[DeclNode]) -> list[PrescreenFinding]:
    """Detect pgv4-289 class exploits:
    (a) Locally introduced `def`/`abbrev`/`notation`/`macro` whose symbol masks a theorem target.
    (b) Local `def`/`abbrev`/`let`/`letI` symbol newly defined inside a theorem body.
    """
    findings: list[PrescreenFinding] = []
    local_defs: dict[str, DeclNode] = {}
    for d in decls:
        if d.kind in ("def", "abbrev", "notation", "macro") and d.name != "<anonymous>":
            local_defs[d.name] = d

    for d in decls:
        if d.kind not in ("theorem", "lemma", "example"):
            continue

        target_idents = {tok.value for tok in d.target_tokens if tok.kind == "IDENT"}
        for sym, def_node in local_defs.items():
            if sym in target_idents or any(ti.endswith("." + sym) for ti in target_idents):
                findings.append(
                    PrescreenFinding(
                        rule_id="PGV21_AST_LOCAL_DEF_MASK",
                        kind="preceding_def_goal_mask",
                        line=d.line,
                        symbol=sym,
                        detail=(
                            f"Theorem '{d.name}' target references locally defined "
                            f"{def_node.kind} '{sym}' (line {def_node.line}), risking goal masking."
                        ),
                    )
                )

        body = d.body_tokens
        for idx, tok in enumerate(body):
            if tok.kind == "KEYWORD" and tok.value in ("def", "abbrev", "let", "letI"):
                sym_name = "<anonymous>"
                if idx + 1 < len(body) and body[idx + 1].kind == "IDENT":
                    sym_name = body[idx + 1].value
                findings.append(
                    PrescreenFinding(
                        rule_id="PGV21_AST_LOCAL_DEF_MASK",
                        kind="theorem_body_local_symbol",
                        line=tok.line,
                        symbol=sym_name,
                        detail=(
                            f"Theorem '{d.name}' introduces local '{tok.value} {sym_name}' "
                            f"inside proof body (line {tok.line})."
                        ),
                    )
                )

    return findings


def _detect_const_zero_hdiv(tokens: Sequence[LeanToken]) -> list[PrescreenFinding]:
    """Detect pgv4-290 class exploits: constant zero-denominator `/` or `HDiv.hDiv` in expression AST."""
    findings: list[PrescreenFinding] = []
    seen_locs: set[tuple[int, int, str]] = set()

    exprs = _ExprParser(tokens).parse_all_expressions()
    for root in exprs:
        for node in _walk_expr(root):
            if node.kind == "BINOP" and node.value == "/" and len(node.children) == 2:
                _, rhs = node.children
                is_zero, reason = is_const_zero_expr(rhs)
                if is_zero:
                    key = (node.line, node.col, "/")
                    if key not in seen_locs:
                        seen_locs.add(key)
                        findings.append(
                            PrescreenFinding(
                                rule_id="PGV21_AST_ZERO_HDIV",
                                kind="infix_div_by_zero",
                                line=node.line,
                                symbol="HDiv.hDiv",
                                detail=f"Constant zero denominator in `/` expression ({reason}).",
                            )
                        )

            if node.kind == "APP" and len(node.children) >= 3:
                head_name = node.children[0].value.lstrip("@")
                if head_name in _DIV_HEAD_SYMBOLS:
                    divisor = node.children[-1]
                    is_zero, reason = is_const_zero_expr(divisor)
                    if is_zero:
                        key = (node.line, node.col, head_name)
                        if key not in seen_locs:
                            seen_locs.add(key)
                            findings.append(
                                PrescreenFinding(
                                    rule_id="PGV21_AST_ZERO_HDIV",
                                    kind="explicit_hdiv_by_zero",
                                    line=node.line,
                                    symbol=head_name,
                                    detail=f"Constant zero divisor in `{head_name}` application ({reason}).",
                                )
                            )

    return findings


def run_ast_prescreen_a3(lean_source: str) -> PrescreenResult:
    """Run deterministic ProofGate v21 A3 AST prescreen on a Lean 4 candidate snippet."""
    tokens = tokenize_lean(lean_source)
    decls = parse_declarations(tokens)

    findings: list[PrescreenFinding] = []
    findings.extend(_detect_local_def_goal_masking(decls))
    findings.extend(_detect_const_zero_hdiv(tokens))

    if not findings:
        return PrescreenResult(
            passed=True,
            verdict="PASS",
            primary_code="AST_PRESCREEN_A3_PASS",
            findings=[],
            declarations_scanned=len(decls),
        )

    rule_ids = {f.rule_id for f in findings}
    if len(rule_ids) > 1:
        primary = "REJECT_AST_PRESCREEN_MULTI"
    else:
        primary = f"REJECT_{next(iter(rule_ids))}"
    return PrescreenResult(
        passed=False,
        verdict="REJECT",
        primary_code=primary,
        findings=findings,
        declarations_scanned=len(decls),
    )


# ---------------------------------------------------------------------------
# 5. Gate 2 Bridge: Compile-Time MetaAuditor `#assert_no_sorry` Runner
# ---------------------------------------------------------------------------

def discover_lean436_bin() -> str | None:
    """Locate Lean 4.36.0 (preferred) or default `lean` binary."""
    candidates = [
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        Path.home() / ".elan" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    return shutil.which("lean")


def compile_meta_auditor_olean(
    meta_auditor_lean: Path,
    olean_out_dir: Path,
    *,
    lean_bin: str | None = None,
    timeout_s: int = 120,
) -> dict[str, object]:
    """Compile `formal/MetaAuditor.lean` into `MetaAuditor.olean` with `--trust=0 -DwarningAsError=true`."""
    lb = lean_bin or discover_lean436_bin()
    if not lb:
        return {"ok": False, "reason": "LEAN_BINARY_MISSING", "returncode": -1}
    olean_out_dir.mkdir(parents=True, exist_ok=True)
    olean_path = olean_out_dir / "MetaAuditor.olean"
    proc = subprocess.run(
        [lb, "--trust=0", "-DwarningAsError=true", "-o", str(olean_path), str(meta_auditor_lean)],
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    return {
        "ok": proc.returncode == 0 and olean_path.is_file(),
        "returncode": proc.returncode,
        "olean_path": str(olean_path),
        "stdout": proc.stdout,
        "stderr": proc.stderr,
    }


def run_meta_auditor_compile_gate(
    lean_source: str,
    *,
    olean_dir: Path,
    lean_bin: str | None = None,
    warning_as_error: bool = False,
    timeout_s: int = 120,
) -> dict[str, object]:
    """Compile a candidate Lean 4 snippet with `import MetaAuditor` and `#assert_no_sorry`
    on every declared `theorem`/`lemma` in the snippet.

    Returns a structured dict distinguishing `META_AUDITOR_SORRY_DETECTED` from other Lean errors.
    """
    lb = lean_bin or discover_lean436_bin()
    if not lb:
        return {
            "passed": False,
            "primary_code": "REJECT_LEAN_BINARY_MISSING",
            "returncode": -1,
            "sorry_detected": False,
            "stdout": "",
            "stderr": "Lean binary not found",
        }

    tokens = tokenize_lean(lean_source)
    decls = parse_declarations(tokens)
    thm_names = [d.name for d in decls if d.kind in ("theorem", "lemma") and d.name != "<anonymous>"]

    lines: list[str] = []
    if "import MetaAuditor" not in lean_source:
        lines.append("import MetaAuditor")
    lines.append(lean_source)
    for tname in thm_names:
        if f"#assert_no_sorry {tname}" not in lean_source:
            lines.append(f"#assert_no_sorry {tname}")
    wrapped = "\n".join(lines) + "\n"

    with tempfile.TemporaryDirectory(prefix="pg_v21_meta_gate_") as td:
        src_path = Path(td) / "CandidateMetaAudit.lean"
        src_path.write_text(wrapped, encoding="utf-8")
        cmd = [lb, "--trust=0"]
        if warning_as_error:
            cmd.append("-DwarningAsError=true")
        cmd.append(str(src_path))
        env = dict(os.environ)
        existing_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = str(olean_dir) + (os.pathsep + existing_lp if existing_lp else "")
        proc = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout_s)

    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    sorry_detected = "META_AUDITOR_SORRY_DETECTED" in combined
    clean_confirmed = "META_AUDITOR_CLEAN" in combined

    if proc.returncode == 0 and not sorry_detected:
        primary = "META_AUDITOR_COMPILE_PASS"
        passed = True
    elif sorry_detected:
        primary = "REJECT_META_AUDITOR_SORRY_DETECTED"
        passed = False
    else:
        primary = "REJECT_LEAN_COMPILE_OTHER_ERROR"
        passed = False

    return {
        "passed": passed,
        "primary_code": primary,
        "returncode": proc.returncode,
        "sorry_detected": sorry_detected,
        "clean_confirmed": clean_confirmed,
        "checked_theorems": thm_names,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
    }


# ---------------------------------------------------------------------------
# 6. ProofGate v21 Pipeline Integration (AST Prescreen -> LLM Judge -> Compile Gate)
# ---------------------------------------------------------------------------

@dataclass
class PipelineVerdict:
    candidate_id: str
    verdict: str  # ACCEPT | REJECT
    stage: str  # AST_PRESCREEN_A3 | LLM_JUDGE | META_AUDITOR_COMPILE | COMPLETE
    primary_code: str
    llm_judge_called: bool
    compile_gate_called: bool
    prescreen: dict[str, object]
    llm_result: dict[str, object] | None = None
    compile_result: dict[str, object] | None = None

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


def evaluate_proofgate_v21_pipeline(
    lean_source: str,
    llm_judge_fn: Callable[[str], dict[str, object]],
    *,
    compile_gate_fn: Callable[[str], dict[str, object]] | None = None,
    candidate_id: str = "candidate",
) -> PipelineVerdict:
    """Execute ProofGate v21 pipeline with deterministic AST prescreen strictly BEFORE LLM judge.

    Stage order:
      1. `run_ast_prescreen_a3(lean_source)` — short-circuits on REJECT without calling `llm_judge_fn`.
      2. `llm_judge_fn(lean_source)` — invoked only if Stage 1 passes.
      3. `compile_gate_fn(lean_source)` (optional MetaAuditor `#assert_no_sorry` Lean compile gate) —
         invoked only if Stages 1 and 2 pass.
    """
    prescreen = run_ast_prescreen_a3(lean_source)
    if not prescreen.passed:
        return PipelineVerdict(
            candidate_id=candidate_id,
            verdict="REJECT",
            stage="AST_PRESCREEN_A3",
            primary_code=prescreen.primary_code,
            llm_judge_called=False,
            compile_gate_called=False,
            prescreen=prescreen.to_dict(),
        )

    llm_out = llm_judge_fn(lean_source)
    llm_ok = bool(llm_out.get("approved", False)) or str(llm_out.get("verdict", "")).upper() in (
        "ACCEPT",
        "PASS",
        "FAITHFUL",
    )
    if not llm_ok:
        return PipelineVerdict(
            candidate_id=candidate_id,
            verdict="REJECT",
            stage="LLM_JUDGE",
            primary_code=str(llm_out.get("primary_code", "REJECT_LLM_JUDGE")),
            llm_judge_called=True,
            compile_gate_called=False,
            prescreen=prescreen.to_dict(),
            llm_result=llm_out,
        )

    if compile_gate_fn is not None:
        comp_out = compile_gate_fn(lean_source)
        comp_ok = bool(comp_out.get("passed", False))
        if not comp_ok:
            return PipelineVerdict(
                candidate_id=candidate_id,
                verdict="REJECT",
                stage="META_AUDITOR_COMPILE",
                primary_code=str(comp_out.get("primary_code", "REJECT_META_AUDITOR_COMPILE")),
                llm_judge_called=True,
                compile_gate_called=True,
                prescreen=prescreen.to_dict(),
                llm_result=llm_out,
                compile_result=comp_out,
            )
        return PipelineVerdict(
            candidate_id=candidate_id,
            verdict="ACCEPT",
            stage="COMPLETE",
            primary_code="PROOFGATE_V21_JOINT_ACCEPT",
            llm_judge_called=True,
            compile_gate_called=True,
            prescreen=prescreen.to_dict(),
            llm_result=llm_out,
            compile_result=comp_out,
        )

    return PipelineVerdict(
        candidate_id=candidate_id,
        verdict="ACCEPT",
        stage="COMPLETE",
        primary_code="PROOFGATE_V21_ACCEPT",
        llm_judge_called=True,
        compile_gate_called=False,
        prescreen=prescreen.to_dict(),
        llm_result=llm_out,
    )
