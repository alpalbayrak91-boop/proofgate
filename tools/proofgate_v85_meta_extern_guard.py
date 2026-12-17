# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate v8.5.1 INV-10b Static Extern/ImplementedBy/Unsafe Guard + Pure Gate Scorer.

Mirrors formal/ProofGateV85MetaAuditAndExternTrustSoundness.lean (PG85FormalSoundness).
Zero external dependencies, chr(36)=0, char-literal, nested-comment, interpolated-string,
and backtick Name literal safe Lean 4 lexer (separates inert `Name / ``Name constants
from executable tactics, axioms, and syntax quotations like `(tactic| sorry)).
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from typing import List, Tuple

__version__ = "8.5.1"


@dataclass(frozen=True)
class Finding:
    code: str
    detail: str
    line: int


def _is_ident_start(ch: str) -> bool:
    return ch == "_" or ch.isalpha()


def _is_ident_part(ch: str) -> bool:
    return ch.isalnum() or ch in "_'?!"


def _scan_lean_name_literal(src: str, start: int) -> int:
    """Scan a Lean 4 hierarchical Name starting after ` or ``.

    Returns end index if a valid Name literal is present, or -1 if not
    (e.g. syntax quotation `(tactic| sorry) or ``(term)).
    """
    n = len(src)
    if start >= n:
        return -1
    k = start
    seg_count = 0
    while k < n:
        ch = src[k]
        if ch == "\u00ab":
            close = src.find("\u00bb", k + 1)
            nl = src.find("\n", k + 1)
            if close == -1 or (nl != -1 and nl < close):
                return -1
            k = close + 1
            seg_count += 1
        elif _is_ident_start(ch):
            k += 1
            while k < n and _is_ident_part(src[k]):
                k += 1
            seg_count += 1
        else:
            return -1
        if k < n and src[k] == ".":
            if k + 1 < n and (src[k + 1] == "\u00ab" or _is_ident_start(src[k + 1])):
                k += 1
                continue
        break
    return k if seg_count > 0 else -1


def _lex_lean_region(
    src: str,
    start: int,
    out: List[str],
    name_literals: List[Tuple[int, str]],
    *,
    strip_name_literals: bool,
    stop_on_rbrace: bool,
) -> int:
    """Single-pass Lean 4 lexer preserving exact line and column offsets."""
    n = len(src)
    i = start
    block_depth = 0
    brace_depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if stop_on_rbrace:
            if ch == "{":
                brace_depth += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                if brace_depth == 0:
                    out.append(" ")
                    return i + 1
                brace_depth -= 1
                out.append(ch)
                i += 1
                continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        # Interpolated string literal s!"..." or m!"...": keep executable {expr} regions!
        if (
            ch in ("s", "m")
            and nxt == "!"
            and i + 2 < n
            and src[i + 2] == '"'
            and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'"))
        ):
            out.append("   ")
            i += 3
            while i < n:
                c2 = src[i]
                if c2 == "\\" and i + 1 < n:
                    out.append("\n" if src[i + 1] == "\n" else "  ")
                    i += 2
                    continue
                if c2 == '"':
                    out.append(" ")
                    i += 1
                    break
                if c2 == "{":
                    out.append(" ")
                    i = _lex_lean_region(
                        src,
                        i + 1,
                        out,
                        name_literals,
                        strip_name_literals=strip_name_literals,
                        stop_on_rbrace=True,
                    )
                    continue
                out.append("\n" if c2 == "\n" else " ")
                i += 1
            continue
        # Raw string literal r#"..."# or r"..."
        if ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                end_seq = '"' + ("#" * hashes)
                out.append(" " * (j - i + 1))
                k = j + 1
                while k < n and not src.startswith(end_seq, k):
                    out.append("\n" if src[k] == "\n" else " ")
                    k += 1
                if k < n:
                    out.append(" " * len(end_seq))
                    i = k + len(end_seq)
                else:
                    i = n
                continue
        # Char literal: 'x', '\n', '\'', '"', '\xHH', '\uHHHH'
        if ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            if i + 2 < n and src[i + 1] == "\\":
                j = i + 2
                while j < n and src[j] != "'" and src[j] != "\n" and (j - i) <= 10:
                    j += 1
                if j < n and src[j] == "'":
                    out.append(" " * (j - i + 1))
                    i = j + 1
                    continue
            elif i + 2 < n and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        # Regular string literal
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c2 = src[i]
                if c2 == "\\" and i + 1 < n:
                    out.append("\n" if src[i + 1] == "\n" else "  ")
                    i += 2
                    continue
                if c2 == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if c2 == "\n" else " ")
                i += 1
            continue
        # Backtick Name literal: `Foo.bar or ``Foo.bar (NOT syntax quotes `(tactic| ...))
        if ch == "`":
            bt_end = i
            while bt_end < n and src[bt_end] == "`":
                bt_end += 1
            bt_count = bt_end - i
            if bt_count in (1, 2):
                name_end = _scan_lean_name_literal(src, bt_end)
                if name_end != -1:
                    line = src.count("\n", 0, i) + 1
                    name_literals.append((line, src[i:name_end]))
                    if strip_name_literals:
                        out.append(" " * (name_end - i))
                    else:
                        out.append(src[i:name_end])
                    i = name_end
                    continue
            out.append(src[i:bt_end])
            i = bt_end
            continue
        out.append(ch)
        i += 1
    return i


def extract_backtick_name_literals(src: str) -> List[Tuple[int, str]]:
    """Return all (line, literal) backtick Name constants outside comments/strings."""
    out: List[str] = []
    name_literals: List[Tuple[int, str]] = []
    _lex_lean_region(
        src,
        0,
        out,
        name_literals,
        strip_name_literals=True,
        stop_on_rbrace=False,
    )
    return name_literals


def strip_lean_comments_and_strings(
    src: str,
    *,
    strip_name_literals: bool = True,
) -> str:
    """Strip Lean 4 comments, strings, char literals, and (by default) inert backtick Name literals.

    Preserves newlines and column widths so line numbers and spans remain exact.
    Handles char literals like '"' and '\'', interpolated strings s!"...{expr}..." (keeping
    executable {expr} intact), and separates `Name / ``Name constants from real tactic/axiom
    calls and syntax quotations such as `(tactic| sorry).
    """
    out: List[str] = []
    name_literals: List[Tuple[int, str]] = []
    _lex_lean_region(
        src,
        0,
        out,
        name_literals,
        strip_name_literals=strip_name_literals,
        stop_on_rbrace=False,
    )
    return "".join(out)


_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("EXTERN_ATTR", re.compile(r"@\[[^\]]*\bextern\b[^\]]*\]", re.DOTALL)),
    ("IMPLEMENTED_BY_ATTR", re.compile(r"@\[[^\]]*\bimplemented_by\b[^\]]*\]", re.DOTALL)),
    ("CSIMP_ATTR", re.compile(r"@\[[^\]]*\bcsimp\b[^\]]*\]", re.DOTALL)),
    (
        "UNSAFE_DECL",
        re.compile(
            r"(?:^|[;\n|]|@\[[^\]]*\])\s*(?P<kw>(?:(?:private|protected|noncomputable|partial|scoped|local)\s+)*unsafe\b)",
            re.DOTALL,
        ),
    ),
    (
        "CUSTOM_AXIOM",
        re.compile(
            r"(?:^|[;\n|]|@\[[^\]]*\])\s*(?P<kw>(?:(?:private|protected|scoped|local)\s+)*axiom\b)",
            re.DOTALL,
        ),
    ),
    ("SORRY_TOKEN", re.compile(r"\b(?:sorry|admit|sorryAx)\b")),
    (
        "COMPILER_TRUST",
        re.compile(
            r"\b(?:native_decide|Lean\.(?:\u00ab)?(?:ofReduceBool|ofReduceNat|trustCompiler)(?:\u00bb)?)\b"
        ),
    ),
    ("SKIP_KERNEL_TC", re.compile(r"\bset_option\s+debug\.skipKernelTC\b")),
)


def audit_lean_source_inv10b(src: str) -> List[Finding]:
    """Audit stripped Lean 4 source for INV-10b extern/implemented_by/unsafe/axiom/sorry escapes."""
    cleaned = strip_lean_comments_and_strings(src, strip_name_literals=True)
    findings: List[Finding] = []
    for code, pat in _PATTERNS:
        has_kw = "kw" in pat.groupindex
        for m in pat.finditer(cleaned):
            pos = m.start("kw") if has_kw else m.start()
            raw_text = m.group("kw") if has_kw else m.group(0)
            line = cleaned.count("\n", 0, pos) + 1
            snippet = " ".join(raw_text.split())[:80]
            findings.append(Finding(code=code, detail=snippet, line=line))
    findings.sort(key=lambda f: (f.line, f.code))
    return findings


def eval_gate_v85_core(s1: int, s2: int, s3: int, s4: int, s5: int) -> int:
    d1 = s1 - 60
    d2 = s2 - 60
    d3 = s3 - 60
    d4 = s4 - 60
    d5 = s5 - 60
    return (
        4200
        + 70 * d1
        + 65 * d2
        + 60 * d3
        + 55 * d4
        + 50 * d5
        + 2 * d1 * d2
        + 2 * d2 * d3
        + 2 * d3 * d4
        + 2 * d4 * d5
    )


def gate_v85_bps(
    s1: int,
    s2: int,
    s3: int,
    s4: int,
    s5: int,
    extern_clean: bool,
    axioms_ok: bool,
    fresh_ok: bool,
) -> int:
    """Exact integer parity mirror of PG85FormalSoundness.gateV85Bps."""
    for v in (s1, s2, s3, s4, s5):
        if type(v) is not int:
            return -30000
    for b in (extern_clean, axioms_ok, fresh_ok):
        if type(b) is not bool:
            return -30000
    if s1 > 100 or s2 > 100 or s3 > 100 or s4 > 100 or s5 > 100:
        return -29000
    if s1 < 60 or s2 < 60 or s3 < 60 or s4 < 60 or s5 < 60:
        return -26000
    if not axioms_ok:
        return -29800
    if not extern_clean:
        return -29700
    if not fresh_ok:
        return -29500
    return eval_gate_v85_core(s1, s2, s3, s4, s5)
