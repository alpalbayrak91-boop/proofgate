#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Contributors
# SPDX-License-Identifier: MIT
"""Static Lean 4 Dead-End Pre-Audit Scanner v2.0 (EYLEM-584-11301750).

Closes DEADEND-K3-LEAN436-CLI-WAE-FILE-OVERRIDE-20261124 and adversarial Lean 4.36.0
escapes (RT1..RT5) by statically scanning Lean 4 source files (.lean) before or
alongside compiler execution and flagging:
  1. In-file CLI warning/kernel overrides (`set_option warningAsError false`,
     `set_option warn.sorry false`, `set_option debug.skipKernelTC true`, including
     `weak.`/`_root_.` prefixes, French guillemets `«...»`, spaced dots `Bool . false`,
     parenthesized `(false)` values, `in`-scoped forms, and metaprogramming `.set`).
  2. Incomplete proof escapes (`sorry`, `sorryAx`, `admit`, `mkSorry`, and zero-token
     `set_option debug.byAsSorry true`), including focusing-dot `. sorry` (RT1),
     inductive-to-macro syntax quote `` `(tactic| sorry) `` (RT2), and interpolated
     string splices (`s!"...{by sorry}..."`).
  3. Custom `axiom` declarations (`axiom ...`, `Declaration.axiomDecl`, spaced chains).
  4. Fail-closed lexical integrity hazards (unterminated comments/strings/guillemets
     and invisible Trojan Source BiDi control characters).

Outputs deterministic JSON to `dist/proofgate-core-full13/lean/deadend_scan.json`
with exact `dosya:satir` (`file:line`) reporting and OASIS SARIF v2.1.0 (`{version, runs}`)
for direct GitHub Actions / GitLab CI integration.
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import argparse
import bisect
import concurrent.futures
import os
import dataclasses
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any, Sequence

OPERATOR_ID = "OP-K4-LEAN-DEADEND-TACTIC-SCOPE-VENDI-V21"
SCANNER_VERSION = "2.3.0"
LG_DEADEND_SCORE_MIN = 52000
LG_DEADEND_FLOOR_PENALTY = -28000
FORBIDDEN_CHAR = chr(36)
DEFAULT_TARGETS: tuple[str, ...] = ("dist/proofgate-core-full13/lean",)
FALLBACK_TARGETS: tuple[str, ...] = ("formal",)
DEFAULT_OUTPUT = Path("dist/proofgate-core-full13/lean/deadend_scan.json")
DEFAULT_SAMPLE = Path("tests/fixtures/lean_deadend_sample.lean")
EXCLUDED_DIRS: frozenset[str] = frozenset(
    {".git", ".lake", "build", "__pycache__", ".pytest_cache", "node_modules"}
)
INTERP_PREFIXES: frozenset[str] = frozenset({"s", "f", "m"})

SARIF_SPEC_URL = "https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html"
LEAN4_AXIOMS_URL = "https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/"

TROJAN_BIDI_RE = re.compile(r"[​-‏‪-‮⁦-⁩﻿]")
WS_RE = re.compile(r"\s+")
BLOCK_COMMENT_DELIM_RE = re.compile(r"/-|-/")
INTERP_STR_SPECIAL_RE = re.compile(r'[\\{}"]')
STD_STR_SPECIAL_RE = re.compile(r'[\\"]')
CHAR_LITERAL_RE = re.compile(
    r"\A'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]{1,6}\}|.)|[^'\\\n])'"
)
PLAIN_IDENT_CONT_RE = re.compile(r"[^\W\d][\w']*", re.UNICODE)
NUMBER_RE = re.compile(r"\d[0-9A-Za-z_]*")
GUILLEMET_RE = re.compile(r"«([^»\n]+)»")

DECL_STOP_WORDS: frozenset[str] = frozenset(
    {
        "def",
        "theorem",
        "lemma",
        "abbrev",
        "opaque",
        "axiom",
        "constant",
        "inductive",
        "coinductive",
        "structure",
        "class",
        "instance",
        "example",
        "end",
        "namespace",
        "section",
        "mutual",
        "deriving",
        "macro",
        "macro_rules",
        "elab",
        "elab_rules",
        "syntax",
        "notation",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "local",
        "scoped",
        "private",
        "protected",
        "noncomputable",
        "unsafe",
        "partial",
        "attribute",
        "open",
        "variable",
        "variables",
        "universe",
        "universes",
        "initialize",
        "builtin_initialize",
        "init_quot",
        "set_option",
    }
)

RULE_CATALOG: dict[str, dict[str, str]] = {
    "PG-DEADEND-WAE-FALSE": {
        "category": "warningAsError_false",
        "shortDescription": "In-file set_option warningAsError false overrides CLI -DwarningAsError=true",
    },
    "PG-DEADEND-WARN-SORRY-FALSE": {
        "category": "warningAsError_false",
        "shortDescription": "In-file set_option warn.sorry false silences compiler sorry diagnostics",
    },
    "PG-DEADEND-SKIP-KERNEL-TC": {
        "category": "warningAsError_false",
        "shortDescription": "In-file set_option debug.skipKernelTC true bypasses Lean kernel typechecking",
    },
    "PG-DEADEND-WAE-META": {
        "category": "warningAsError_false",
        "shortDescription": "Metaprogramming option mutation targeting warningAsError/warn.sorry/skipKernelTC",
    },
    "PG-DEADEND-SORRY": {
        "category": "sorry",
        "shortDescription": "Incomplete proof token sorry detected in Lean source",
    },
    "PG-DEADEND-SORRYAX": {
        "category": "sorry",
        "shortDescription": "Explicit sorryAx / mkSorry kernel axiom escape detected in Lean source",
    },
    "PG-DEADEND-ADMIT": {
        "category": "sorry",
        "shortDescription": "Incomplete proof tactic admit (alias of sorry) detected in Lean source",
    },
    "PG-DEADEND-DEBUG-BYASSORRY": {
        "category": "sorry",
        "shortDescription": "In-file set_option debug.byAsSorry true synthesizes sorryAx without sorry tokens",
    },
    "PG-DEADEND-AXIOM": {
        "category": "axiom",
        "shortDescription": "Custom axiom declaration detected in Lean source",
    },
    "PG-DEADEND-AXIOM-META": {
        "category": "axiom",
        "shortDescription": "Metaprogramming Declaration.axiomDecl injection detected in Lean source",
    },
    "PG-DEADEND-TRUST-COMPILER": {
        "category": "axiom",
        "shortDescription": "Unverified compiler-reduction axiom (native_decide / ofReduceBool / ofReduceNat / trustCompiler)",
    },
    "PG-DEADEND-CODEGEN-OVERRIDE": {
        "category": "axiom",
        "shortDescription": "Code-generator runtime override attribute (implemented_by / csimp / extern) detected",
    },
    "PG-DEADEND-LEX-UNTERMINATED": {
        "category": "lexical_integrity",
        "shortDescription": "Unterminated comment or string literal (fail-closed lexical guard)",
    },
    "PG-DEADEND-TROJAN-BIDI": {
        "category": "lexical_integrity",
        "shortDescription": "Invisible Trojan Source BiDi/zero-width control character in Lean source",
    },
}

TRUST_COMPILER_CHAINS: frozenset[str] = frozenset(
    {
        "native_decide",
        "Lean.Parser.Tactic.nativeDecide",
        "ofReduceBool",
        "Lean.ofReduceBool",
        "ofReduceNat",
        "Lean.ofReduceNat",
        "trustCompiler",
        "Lean.trustCompiler",
    }
)

CODEGEN_OVERRIDE_ATTRS: frozenset[str] = frozenset(
    {"implemented_by", "implementedBy", "csimp", "extern"}
)

SORRYAX_CHAINS: frozenset[str] = frozenset(
    {
        "sorryAx",
        "Lean.Meta.mkSorry",
        "Meta.mkSorry",
        "mkSorry",
        "admitGoal",
        "Elab.admitGoal",
        "Lean.Elab.admitGoal",
        "Tactic.admitGoal",
        "Lean.Elab.Tactic.admitGoal",
        "MVarId.admit",
        "Lean.MVarId.admit",
    }
)

TACTIC_OR_CONTROL_WORDS: frozenset[str] = frozenset(
    {"by", "do", "then", "else", "in", "fun", "match", "with", "where", "let", "have", "return"}
)

TOP_LEVEL_CMD_WORDS: frozenset[str] = DECL_STOP_WORDS - {"local", "scoped", "open", "set_option"}


def lean_deadend_5ring_gate_bps(lex_ok, wae_ok, sorry_ok, axiom_ok, vs2_milli):
    for v in (lex_ok, wae_ok, sorry_ok, axiom_ok, vs2_milli):
        if (v is True) or (v is False) or (v is None):
            return -29000
        s = f"{v!r}"
        if not s:
            return -29000
        idx = 1 if s[0] == "-" else 0
        if not s[idx:]:
            return -29000
        for ch in s[idx:]:
            if ch < "0" or ch > "9":
                return -29000
        try:
            if (v - v) != 0:
                return -29000
        except:
            return -29000
    for b in (lex_ok, wae_ok, sorry_ok, axiom_ok):
        if b != 0 and b != 1:
            return -29000
    if vs2_milli < 1000 or vs2_milli > 100000:
        return -29000
    if lex_ok == 0 or wae_ok == 0 or sorry_ok == 0 or axiom_ok == 0:
        return -28000
    capped = 12000 if vs2_milli > 12000 else vs2_milli
    return 52000 + ((capped - 1000) * 16000) // 11000


META_OPTION_SETTERS: frozenset[str] = frozenset(
    {
        "warningAsError.set",
        "Lean.warningAsError.set",
        "debug.byAsSorry.set",
        "Lean.debug.byAsSorry.set",
        "debug.skipKernelTC.set",
        "Lean.debug.skipKernelTC.set",
    }
)


@dataclasses.dataclass(frozen=True, slots=True)
class LeanToken:
    kind: str
    text: str
    line: int
    column: int
    start_offset: int = 0
    end_offset: int = 0
    bracket_depth: int = 0


@dataclasses.dataclass(frozen=True)
class DeadendFinding:
    file: str
    line: int
    column: int
    rule_id: str
    category: str
    token: str
    message: str
    snippet: str

    @property
    def location(self) -> str:
        return f"{self.file}:{self.line}"

    def to_dict(self) -> dict[str, Any]:
        return {
            "location": self.location,
            "file": self.file,
            "line": self.line,
            "column": self.column,
            "rule_id": self.rule_id,
            "category": self.category,
            "token": self.token,
            "message": self.message,
            "snippet": self.snippet,
        }


def _sanitize_snippet(raw_line: str) -> str:
    cleaned = raw_line.strip().replace(FORBIDDEN_CHAR, "<CHR36>")
    if len(cleaned) > 160:
        return cleaned[:157] + "..."
    return cleaned


def _unwrap_guillemets(text: str) -> str:
    if "«" not in text:
        return text
    return GUILLEMET_RE.sub(r"\1", text)


def _is_ident_start(ch: str) -> bool:
    return ch.isalpha() or ch in ("_", "«")


def _is_ident_cont(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def _build_line_offsets(source: str) -> list[int]:
    offsets = [0]
    pos = 0
    while True:
        nl = source.find("\n", pos)
        if nl == -1:
            break
        offsets.append(nl + 1)
        pos = nl + 1
    return offsets


def _offset_to_line_col(offsets: Sequence[int], idx: int) -> tuple[int, int]:
    line_idx = bisect.bisect_right(offsets, idx) - 1
    return line_idx + 1, (idx - offsets[line_idx]) + 1


def _skip_ws_and_comments(source: str, pos: int) -> tuple[int, int | None]:
    """Advance past whitespace, `--` line comments, and nested `/- ... -/` comments."""
    n = len(source)
    cur = pos
    while cur < n:
        m_ws = WS_RE.match(source, cur)
        if m_ws is not None:
            cur = m_ws.end()
            continue
        if cur + 1 < n and source[cur : cur + 2] == "--":
            nl = source.find("\n", cur + 2)
            cur = n if nl == -1 else nl + 1
            continue
        if cur + 1 < n and source[cur : cur + 2] == "/-":
            open_off = cur
            depth = 1
            cur += 2
            while cur < n and depth > 0:
                m_b = BLOCK_COMMENT_DELIM_RE.search(source, cur)
                if m_b is None:
                    return n, open_off
                if m_b.group(0) == "/-":
                    depth += 1
                else:
                    depth -= 1
                cur = m_b.end()
            if depth > 0:
                return n, open_off
            continue
        break
    return cur, None


def lex_lean_source(
    source: str, file_label: str, lines: Sequence[str]
) -> tuple[list[LeanToken], list[DeadendFinding]]:
    """Regex-accelerated stateful Lean 4 lexical scanner with exact offsets and bracket depth."""
    tokens: list[LeanToken] = []
    lexical_findings: list[DeadendFinding] = []
    line_offsets = _build_line_offsets(source)

    def _line_snippet(ln: int) -> str:
        if 1 <= ln <= len(lines):
            return _sanitize_snippet(lines[ln - 1])
        return ""

    for m_bidi in TROJAN_BIDI_RE.finditer(source):
        b_idx = m_bidi.start()
        b_ch = m_bidi.group(0)
        if b_ch == "\ufeff" and b_idx == 0:
            continue
        b_ln, b_col = _offset_to_line_col(line_offsets, b_idx)
        lexical_findings.append(
            DeadendFinding(
                file=file_label,
                line=b_ln,
                column=b_col,
                rule_id="PG-DEADEND-TROJAN-BIDI",
                category="lexical_integrity",
                token=f"U+{ord(b_ch):04X}",
                message=f"Invisible Trojan/BiDi control character U+{ord(b_ch):04X} detected",
                snippet=_line_snippet(b_ln),
            )
        )

    n = len(source)
    i = 0
    bracket_depth = 0
    block_stack: list[int] = []
    interp_frames: list[list[Any]] = []

    while i < n:
        if block_stack:
            m_blk = BLOCK_COMMENT_DELIM_RE.search(source, i)
            if m_blk is None:
                i = n
                break
            if m_blk.group(0) == "/-":
                block_stack.append(m_blk.start())
            else:
                block_stack.pop()
            i = m_blk.end()
            continue

        if interp_frames and interp_frames[-1][0]:
            m_sp = INTERP_STR_SPECIAL_RE.search(source, i)
            if m_sp is None:
                i = n
                break
            k = m_sp.start()
            sp = m_sp.group(0)
            nxt_sp = source[k + 1] if (k + 1) < n else ""
            if sp == "\\":
                i = min(n, k + 2)
                continue
            if sp == "{" and nxt_sp == "{":
                i = k + 2
                continue
            if sp == "{":
                interp_frames[-1][0] = False
                interp_frames[-1][1] = 1
                t_ln, t_col = _offset_to_line_col(line_offsets, k)
                tokens.append(LeanToken("SYMBOL", "{", t_ln, t_col, k, k + 1, bracket_depth))
                bracket_depth += 1
                i = k + 1
                continue
            if sp == "}":
                i = k + 1
                continue
            interp_frames.pop()
            i = k + 1
            continue

        m_ws = WS_RE.match(source, i)
        if m_ws is not None:
            i = m_ws.end()
            continue

        ch = source[i]
        nxt = source[i + 1] if (i + 1) < n else ""

        if ch == "/" and nxt == "-":
            block_stack.append(i)
            i += 2
            continue

        if ch == "-" and nxt == "-":
            nl_pos = source.find("\n", i + 2)
            i = n if nl_pos == -1 else nl_pos + 1
            continue

        prev_ch = source[i - 1] if i > 0 else " "

        # Raw string literal r#+"..."#+
        if ch == "r" and nxt == "#" and not (_is_ident_cont(prev_ch) or prev_ch == "»"):
            j = i + 1
            while j < n and source[j] == "#":
                j += 1
            hashes = j - (i + 1)
            if j < n and source[j] == '"':
                closing = '"' + ("#" * hashes)
                end_pos = source.find(closing, j + 1)
                raw_ln, raw_col = _offset_to_line_col(line_offsets, i)
                if end_pos == -1:
                    lexical_findings.append(
                        DeadendFinding(
                            file=file_label,
                            line=raw_ln,
                            column=raw_col,
                            rule_id="PG-DEADEND-LEX-UNTERMINATED",
                            category="lexical_integrity",
                            token=f"r{'#' * hashes}\"",
                            message="Unterminated Lean raw string literal at EOF",
                            snippet=_line_snippet(raw_ln),
                        )
                    )
                    i = n
                    break
                end_off = end_pos + len(closing)
                tokens.append(LeanToken("STRING", '""', raw_ln, raw_col, i, end_off, bracket_depth))
                i = end_off
                continue

        # Lean 4 string interpolators: root s!"...", f!"...", m!"..."
        prev_is_qual_or_quote = bool(
            tokens and (tokens[-1].text in (".", "`") or tokens[-1].text.endswith("."))
        )
        if (
            ch in INTERP_PREFIXES
            and nxt == "!"
            and not (_is_ident_cont(prev_ch) or prev_ch in (".", "`", "»"))
            and not prev_is_qual_or_quote
        ):
            after_bang, unclosed_off = _skip_ws_and_comments(source, i + 2)
            if unclosed_off is not None:
                block_stack.append(unclosed_off)
                i = n
                break
            if after_bang < n and source[after_bang] == '"':
                s_ln, s_col = _offset_to_line_col(line_offsets, i)
                tokens.append(LeanToken("INTERP_START", ch + "!", s_ln, s_col, i, after_bang + 1, bracket_depth))
                interp_frames.append([True, 0, i])
                i = after_bang + 1
                continue

        # Character literal 'c' / '\"' / '\n'
        if ch == "'" and not (_is_ident_cont(prev_ch) or prev_ch in (")", "]", "}", "»")):
            m_char = CHAR_LITERAL_RE.match(source[i : i + 16])
            if m_char is not None:
                c_ln, c_col = _offset_to_line_col(line_offsets, i)
                end_off = i + len(m_char.group(0))
                tokens.append(LeanToken("CHAR", "''", c_ln, c_col, i, end_off, bracket_depth))
                i = end_off
                continue

        # Standard string literal "..."
        if ch == '"':
            s_ln, s_col = _offset_to_line_col(line_offsets, i)
            j = i + 1
            closed = False
            while j < n:
                m_q = STD_STR_SPECIAL_RE.search(source, j)
                if m_q is None:
                    j = n
                    break
                if m_q.group(0) == "\\":
                    j = min(n, m_q.start() + 2)
                    continue
                j = m_q.end()
                closed = True
                break
            if not closed:
                lexical_findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=s_ln,
                        column=s_col,
                        rule_id="PG-DEADEND-LEX-UNTERMINATED",
                        category="lexical_integrity",
                        token='"',
                        message="Unterminated string literal at EOF",
                        snippet=_line_snippet(s_ln),
                    )
                )
            else:
                tokens.append(LeanToken("STRING", '""', s_ln, s_col, i, j, bracket_depth))
            i = j
            continue

        # Track splice braces when inside an interpolated string splice
        if interp_frames and not interp_frames[-1][0]:
            if ch == "{":
                interp_frames[-1][1] += 1
                t_ln, t_col = _offset_to_line_col(line_offsets, i)
                tokens.append(LeanToken("SYMBOL", "{", t_ln, t_col, i, i + 1, bracket_depth))
                bracket_depth += 1
                i += 1
                continue
            if ch == "}":
                interp_frames[-1][1] -= 1
                bracket_depth = max(0, bracket_depth - 1)
                t_ln, t_col = _offset_to_line_col(line_offsets, i)
                tokens.append(LeanToken("SYMBOL", "}", t_ln, t_col, i, i + 1, bracket_depth))
                i += 1
                if interp_frames[-1][1] == 0:
                    interp_frames[-1][0] = True
                continue

        # Identifier or dotted/guillemet identifier
        if _is_ident_start(ch):
            t_ln, t_col = _offset_to_line_col(line_offsets, i)
            start = i
            unclosed_guillemet = False
            while i < n:
                cur = source[i]
                if cur == "«":
                    end_g = source.find("»", i + 1)
                    if end_g == -1 or "\n" in source[i : end_g + 1]:
                        unclosed_guillemet = True
                        i += 1
                        break
                    i = end_g + 1
                    continue
                m_seg = PLAIN_IDENT_CONT_RE.match(source, i)
                if m_seg is not None:
                    i = m_seg.end()
                    continue
                if _is_ident_cont(cur):
                    i += 1
                    continue
                if cur == "." and (i + 1) < n and _is_ident_start(source[i + 1]):
                    i += 1
                    continue
                break
            if unclosed_guillemet:
                lexical_findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=t_ln,
                        column=t_col,
                        rule_id="PG-DEADEND-LEX-UNTERMINATED",
                        category="lexical_integrity",
                        token="«",
                        message="Unterminated French guillemet identifier",
                        snippet=_line_snippet(t_ln),
                    )
                )
            tokens.append(LeanToken("IDENT", source[start:i], t_ln, t_col, start, i, bracket_depth))
            continue

        if ch.isdigit():
            t_ln, t_col = _offset_to_line_col(line_offsets, i)
            m_num = NUMBER_RE.match(source, i)
            end_num = m_num.end() if m_num is not None else (i + 1)
            tokens.append(LeanToken("NUMBER", source[i:end_num], t_ln, t_col, i, end_num, bracket_depth))
            i = end_num
            continue

        t_ln, t_col = _offset_to_line_col(line_offsets, i)
        if ch in ("(", "[", "{"):
            tokens.append(LeanToken("SYMBOL", ch, t_ln, t_col, i, i + 1, bracket_depth))
            bracket_depth += 1
        elif ch in (")", "]", "}"):
            bracket_depth = max(0, bracket_depth - 1)
            tokens.append(LeanToken("SYMBOL", ch, t_ln, t_col, i, i + 1, bracket_depth))
        else:
            tokens.append(LeanToken("SYMBOL", ch, t_ln, t_col, i, i + 1, bracket_depth))
        i += 1

    if block_stack:
        b_ln, b_col = _offset_to_line_col(line_offsets, block_stack[0])
        lexical_findings.append(
            DeadendFinding(
                file=file_label,
                line=b_ln,
                column=b_col,
                rule_id="PG-DEADEND-LEX-UNTERMINATED",
                category="lexical_integrity",
                token="/-",
                message=f"Unterminated block comment (open depth={len(block_stack)}) at EOF",
                snippet=_line_snippet(b_ln),
            )
        )

    if interp_frames:
        f_ln, f_col = _offset_to_line_col(line_offsets, interp_frames[0][2])
        lexical_findings.append(
            DeadendFinding(
                file=file_label,
                line=f_ln,
                column=f_col,
                rule_id="PG-DEADEND-LEX-UNTERMINATED",
                category="lexical_integrity",
                token='s!"',
                message="Unterminated interpolated string or splice at EOF",
                snippet=_line_snippet(f_ln),
            )
        )

    return tokens, lexical_findings


def _normalize_ident(raw: str) -> str:
    if "«" not in raw and not raw.startswith("_root_."):
        return raw
    unwrapped = _unwrap_guillemets(raw)
    while unwrapped.startswith("_root_."):
        unwrapped = unwrapped[len("_root_.") :]
    return unwrapped


def _strip_option_prefixes(norm_opt: str) -> str:
    effective = norm_opt
    changed = True
    while changed:
        changed = False
        for pfx in ("weak.", "_root_."):
            if effective.startswith(pfx) and len(effective) > len(pfx):
                effective = effective[len(pfx) :]
                changed = True
    return effective


def _collect_dotted_chain(
    tokens: Sequence[LeanToken], start_idx: int, *, allow_sorry_segment: bool = False
) -> tuple[str, int]:
    """Collect `IDENT ('.' IDENT)*` across spaced dots, returning `(raw_chain, next_idx)`."""
    m = len(tokens)
    if start_idx >= m or tokens[start_idx].kind != "IDENT":
        return "", start_idx
    parts = [tokens[start_idx].text]
    j = start_idx + 1
    while j + 1 < m and tokens[j].text == "." and tokens[j + 1].kind == "IDENT":
        nxt_norm = _normalize_ident(tokens[j + 1].text)
        if (
            not allow_sorry_segment
            and nxt_norm in ("sorry", "admit")
            and tokens[j].end_offset < tokens[j + 1].start_offset
        ):
            # Do not swallow focusing-dot `. sorry` / `. admit` into a chain!
            break
        parts.append(".")
        parts.append(tokens[j + 1].text)
        j += 2
    return "".join(parts), j


def _is_adjacent_quote(tokens: Sequence[LeanToken], idx: int) -> bool:
    if idx <= 0:
        return False
    prev_tok = tokens[idx - 1]
    tok = tokens[idx]
    return prev_tok.text == "`" and prev_tok.end_offset == tok.start_offset


def _is_adjacent_dot_projection(tokens: Sequence[LeanToken], idx: int, allow_enum_ctor: bool) -> bool:
    """RT1 + RT6 defense: strict field projection requires BOTH `prev2.end == dot.start`
    AND `dot.end == tok.start`, with `prev2` not a tactic/control keyword (`by`, `do`, etc.).
    """
    if idx <= 0:
        return False
    prev_tok = tokens[idx - 1]
    tok = tokens[idx]
    if prev_tok.text != "." or prev_tok.end_offset != tok.start_offset:
        return False
    if allow_enum_ctor:
        return True
    prev2 = tokens[idx - 2] if idx >= 2 else None
    if prev2 is None or prev2.end_offset != prev_tok.start_offset:
        return False
    if prev2.text in (")", "]"):
        return True
    return prev2.kind == "IDENT" and _normalize_ident(prev2.text) not in TACTIC_OR_CONTROL_WORDS


def _is_anonymous_enum_dot(tokens: Sequence[LeanToken], idx: int) -> bool:
    """True iff `.ident` has `.` byte-adjacent to `ident` AND NOT byte-adjacent to `prev2` (i.e. `.ctor`, not `g.ctor`)."""
    if idx <= 0:
        return False
    prev_tok = tokens[idx - 1]
    tok = tokens[idx]
    if prev_tok.text != "." or prev_tok.end_offset != tok.start_offset:
        return False
    prev2 = tokens[idx - 2] if idx >= 2 else None
    if prev2 is not None and prev2.end_offset == prev_tok.start_offset:
        return False
    return True


def _is_top_level_inductive_sorryax_ctor(
    tokens: Sequence[LeanToken], idx: int, in_inductive_decl: bool
) -> bool:
    """RT2 + FP1 defense: `| ctor` at `bracket_depth == 0` in an `inductive` or `| ctor =>` match arm."""
    tok = tokens[idx]
    if tok.bracket_depth != 0:
        return False
    prev_tok = tokens[idx - 1] if idx > 0 else None
    if prev_tok is not None and prev_tok.text == "|":
        if in_inductive_decl:
            return True
        nxt_tok = tokens[idx + 1] if (idx + 1) < len(tokens) else None
        if nxt_tok is not None and nxt_tok.text == "=>":
            return True
        if idx + 2 < len(tokens) and tokens[idx + 1].text == "=" and tokens[idx + 2].text == ">":
            return True
    return False


def _detect_local_admit_inductive_ctor(tokens: Sequence[LeanToken]) -> bool:
    """Pre-pass: True iff the module declares `| admit` at `bracket_depth == 0` inside `inductive`/`coinductive`."""
    in_ind = False
    m = len(tokens)
    for idx, tok in enumerate(tokens):
        norm = _normalize_ident(tok.text)
        if tok.text == "#" and tok.bracket_depth == 0:
            in_ind = False
        elif tok.kind == "IDENT" and tok.bracket_depth == 0:
            if norm in ("inductive", "coinductive"):
                in_ind = True
            elif norm in DECL_STOP_WORDS:
                in_ind = False
        elif tok.text == ":" and (idx + 1) < m and tokens[idx + 1].text == "=":
            in_ind = False
        if (
            in_ind
            and tok.kind == "IDENT"
            and norm == "admit"
            and tok.bracket_depth == 0
            and idx > 0
            and tokens[idx - 1].text == "|"
        ):
            return True
    return False


def scan_lean_text(source: str, file_label: str = "<memory>") -> list[DeadendFinding]:
    """Scan a single Lean 4 source string and return sorted DeadendFinding items."""
    lines = source.splitlines()
    tokens, findings = lex_lean_source(source, file_label=file_label, lines=lines)

    def _snippet(ln: int) -> str:
        if 1 <= ln <= len(lines):
            return _sanitize_snippet(lines[ln - 1])
        return ""

    has_local_admit_ctor = _detect_local_admit_inductive_ctor(tokens)
    in_inductive_decl = False
    in_macro_or_elab_decl = False
    tactic_by_depths: list[int] = []
    syntax_quote_depths: list[int] = []
    attr_bracket_depths: list[int] = []
    i = 0
    m = len(tokens)
    while i < m:
        tok = tokens[i]
        norm = _normalize_ident(tok.text) if tok.kind == "IDENT" else tok.text

        while tactic_by_depths and tok.bracket_depth < tactic_by_depths[-1]:
            tactic_by_depths.pop()
        while syntax_quote_depths and tok.bracket_depth <= syntax_quote_depths[-1]:
            if tok.text in (")", "]", "}") and tok.bracket_depth == syntax_quote_depths[-1]:
                syntax_quote_depths.pop()
                break
            if tok.bracket_depth < syntax_quote_depths[-1]:
                syntax_quote_depths.pop()
            else:
                break
        while attr_bracket_depths and tok.bracket_depth <= attr_bracket_depths[-1]:
            if tok.text == "]" and tok.bracket_depth == attr_bracket_depths[-1]:
                attr_bracket_depths.pop()
                break
            if tok.bracket_depth < attr_bracket_depths[-1]:
                attr_bracket_depths.pop()
            else:
                break
        if (
            tok.text == "@"
            and (i + 1) < m
            and tokens[i + 1].text == "["
            and tok.end_offset == tokens[i + 1].start_offset
        ):
            attr_bracket_depths.append(tokens[i + 1].bracket_depth)
        elif (
            tok.kind == "IDENT"
            and norm == "attribute"
            and (i + 1) < m
            and tokens[i + 1].text == "["
        ):
            attr_bracket_depths.append(tokens[i + 1].bracket_depth)

        if (
            tok.text == "`"
            and (i + 1) < m
            and tokens[i + 1].text in ("(", "[")
            and tok.end_offset == tokens[i + 1].start_offset
        ):
            syntax_quote_depths.append(tokens[i + 1].bracket_depth)

        if tok.bracket_depth == 0:
            if tok.text == "#":
                in_inductive_decl = False
                in_macro_or_elab_decl = False
                tactic_by_depths.clear()
            elif tok.kind == "IDENT":
                if norm in ("inductive", "coinductive"):
                    in_inductive_decl = True
                    in_macro_or_elab_decl = False
                    tactic_by_depths.clear()
                elif norm in ("macro", "macro_rules", "elab", "elab_rules", "syntax", "notation"):
                    in_inductive_decl = False
                    in_macro_or_elab_decl = True
                    tactic_by_depths.clear()
                elif norm in DECL_STOP_WORDS:
                    in_inductive_decl = False
                    if norm in TOP_LEVEL_CMD_WORDS:
                        in_macro_or_elab_decl = False
                        tactic_by_depths.clear()
        if tok.text == ":" and (i + 1) < m and tokens[i + 1].text == "=":
            in_inductive_decl = False

        if (
            tok.kind == "IDENT"
            and norm == "by"
            and not _is_adjacent_quote(tokens, i)
            and not _is_adjacent_dot_projection(tokens, i, allow_enum_ctor=False)
        ):
            tactic_by_depths.append(tok.bracket_depth)
            i += 1
            continue

        in_tactic_by_scope = len(tactic_by_depths) > 0

        # 1. `set_option` directive parsing (handles spaced dots, `weak.`, guillemets, `(false)`, `Bool.false`, `in`)
        if tok.kind == "IDENT" and norm == "set_option" and not _is_adjacent_quote(tokens, i):
            in_inductive_decl = False
            raw_opt, j = _collect_dotted_chain(tokens, i + 1, allow_sorry_segment=True)
            norm_opt = _unwrap_guillemets(raw_opt).strip(".")
            effective_opt = _strip_option_prefixes(norm_opt)

            paren_depth = 0
            while j < m and tokens[j].text == "(":
                paren_depth += 1
                j += 1

            if j < m and tokens[j].kind == "IDENT":
                raw_val, j = _collect_dotted_chain(tokens, j)
            elif j < m:
                raw_val = tokens[j].text
                j += 1
            else:
                raw_val = "<missing>"

            norm_val = _normalize_ident(raw_val).lower()
            if norm_val.endswith(".false"):
                norm_val = "false"
            elif norm_val.endswith(".true"):
                norm_val = "true"

            while paren_depth > 0 and j < m and tokens[j].text == ")":
                paren_depth -= 1
                j += 1

            scoped_in = j < m and _normalize_ident(tokens[j].text) == "in"
            scope_note = " (scoped `in`)" if scoped_in else ""

            if effective_opt == "warningAsError" and norm_val == "false":
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-WAE-FALSE",
                        category="warningAsError_false",
                        token=f"set_option {raw_opt} {raw_val}",
                        message=(
                            f"Forbidden `set_option {raw_opt} {raw_val}`{scope_note} overrides CLI "
                            "`-DwarningAsError=true` (DEADEND-K3-LEAN436-CLI-WAE-FILE-OVERRIDE-20261124)"
                        ),
                        snippet=_snippet(tok.line),
                    )
                )
            elif effective_opt == "warn.sorry" and norm_val == "false":
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-WARN-SORRY-FALSE",
                        category="warningAsError_false",
                        token=f"set_option {raw_opt} {raw_val}",
                        message=(
                            f"Forbidden `set_option {raw_opt} {raw_val}`{scope_note} silences compiler "
                            "`sorry` diagnostics under `-DwarningAsError=true`"
                        ),
                        snippet=_snippet(tok.line),
                    )
                )
            elif effective_opt == "debug.byAsSorry" and norm_val == "true":
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-DEBUG-BYASSORRY",
                        category="sorry",
                        token=f"set_option {raw_opt} {raw_val}",
                        message=(
                            f"Forbidden `set_option {raw_opt} {raw_val}`{scope_note} synthesizes "
                            "`sorryAx` for tactic blocks with zero `sorry` tokens"
                        ),
                        snippet=_snippet(tok.line),
                    )
                )
            elif effective_opt == "debug.skipKernelTC" and norm_val == "true":
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-SKIP-KERNEL-TC",
                        category="warningAsError_false",
                        token=f"set_option {raw_opt} {raw_val}",
                        message=(
                            f"Forbidden `set_option {raw_opt} {raw_val}`{scope_note} bypasses "
                            "Lean kernel typechecking"
                        ),
                        snippet=_snippet(tok.line),
                    )
                )
            i = max(i + 1, (j + 1) if scoped_in else j)
            continue

        if tok.kind == "IDENT":
            adj_quote = _is_adjacent_quote(tokens, i)
            has_prev_dot = i > 0 and tokens[i - 1].text == "."
            adj_dot_strict = has_prev_dot and _is_adjacent_dot_projection(tokens, i, allow_enum_ctor=False)
            adj_dot_enum = has_prev_dot and _is_adjacent_dot_projection(tokens, i, allow_enum_ctor=True)

            if (i + 1) < m and tokens[i + 1].text == ".":
                raw_chain, chain_end = _collect_dotted_chain(tokens, i)
                norm_chain = _normalize_ident(raw_chain)
            else:
                raw_chain, chain_end = tok.text, i + 1
                norm_chain = norm

            # Metaprogramming option overrides (handles spaced generalized-field `. set`)
            if not adj_quote and norm_chain in META_OPTION_SETTERS:
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-WAE-META",
                        category="warningAsError_false",
                        token=raw_chain,
                        message=f"Metaprogramming option mutation `{raw_chain}` bypasses CLI option lock",
                        snippet=_snippet(tok.line),
                    )
                )
                i = max(i + 1, chain_end)
                continue

            if not adj_quote and norm in ("setOption", "KVMap.setBool", "Lean.KVMap.setBool"):
                window = [_normalize_ident(tokens[k].text) for k in range(i + 1, min(m, i + 8))]
                if any(
                    "warningAsError" in w
                    or "warn.sorry" in w
                    or "byAsSorry" in w
                    or "skipKernelTC" in w
                    for w in window
                ):
                    findings.append(
                        DeadendFinding(
                            file=file_label,
                            line=tok.line,
                            column=tok.column,
                            rule_id="PG-DEADEND-WAE-META",
                            category="warningAsError_false",
                            token=tok.text,
                            message=f"Metaprogramming `{tok.text}` mutating protected compiler option",
                            snippet=_snippet(tok.line),
                        )
                    )
                i += 1
                continue

            # 2. `sorry` / `sorryAx` / `admit` / `mkSorry` / `admitGoal` / `MVarId.admit`
            if (
                not adj_quote
                and not adj_dot_enum
                and norm_chain in SORRYAX_CHAINS
                and not (
                    norm_chain == "sorryAx"
                    and _is_top_level_inductive_sorryax_ctor(tokens, i, in_inductive_decl)
                )
            ):
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-SORRYAX",
                        category="sorry",
                        token=raw_chain,
                        message=f"Explicit sorry kernel axiom / meta-synthesis `{raw_chain}` detected",
                        snippet=_snippet(tok.line),
                    )
                )
                i = max(i + 1, chain_end)
                continue

            if not adj_quote and (norm == "sorry" or norm.endswith(".sorry")):
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-SORRY",
                        category="sorry",
                        token=tok.text,
                        message="Incomplete proof token `sorry` detected",
                        snippet=_snippet(tok.line),
                    )
                )
                i += 1
                continue

            in_syntax_quote_scope = len(syntax_quote_depths) > 0
            is_benign_local_admit_enum = (
                has_local_admit_ctor
                and (not in_tactic_by_scope)
                and (not in_macro_or_elab_decl)
                and (not in_syntax_quote_scope)
                and (not norm.endswith(".admit"))
                and (
                    _is_top_level_inductive_sorryax_ctor(tokens, i, in_inductive_decl)
                    or _is_anonymous_enum_dot(tokens, i)
                )
            )
            if not adj_quote and (norm == "admit" or norm.endswith(".admit")) and not is_benign_local_admit_enum:
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-ADMIT",
                        category="sorry",
                        token=tok.text,
                        message="Incomplete proof tactic `admit` (elaborates to `sorryAx`) detected",
                        snippet=_snippet(tok.line),
                    )
                )
                i += 1
                continue

            # 3. `axiom` declarations & metaprogramming `Declaration.axiomDecl`
            if not adj_quote and not adj_dot_enum and norm == "axiom":
                decl_name = (
                    tokens[i + 1].text
                    if (i + 1 < m and tokens[i + 1].kind == "IDENT")
                    else "<anonymous>"
                )
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-AXIOM",
                        category="axiom",
                        token=f"axiom {decl_name}" if decl_name != "<anonymous>" else "axiom",
                        message=f"Custom `axiom {decl_name}` declaration introduces unverified assumption",
                        snippet=_snippet(tok.line),
                    )
                )
                i += 1
                continue

            if (
                not adj_quote
                and not adj_dot_enum
                and norm_chain in ("Declaration.axiomDecl", "Lean.Declaration.axiomDecl", "addDecl")
            ):
                if norm_chain != "addDecl" or any(
                    "axiomDecl" in _normalize_ident(tokens[k].text)
                    for k in range(i + 1, min(m, i + 10))
                ):
                    findings.append(
                        DeadendFinding(
                            file=file_label,
                            line=tok.line,
                            column=tok.column,
                            rule_id="PG-DEADEND-AXIOM-META",
                            category="axiom",
                            token=raw_chain,
                            message=f"Metaprogramming custom axiom injection `{raw_chain}` detected",
                            snippet=_snippet(tok.line),
                        )
                    )
                    i = max(i + 1, chain_end)
                    continue

            # 4. RT11: native_decide / ofReduceBool / ofReduceNat / trustCompiler
            if (
                not adj_quote
                and not adj_dot_enum
                and (
                    norm_chain in TRUST_COMPILER_CHAINS
                    or norm in ("native_decide", "ofReduceBool", "ofReduceNat", "trustCompiler")
                )
            ):
                tok_disp = raw_chain if norm_chain in TRUST_COMPILER_CHAINS else tok.text
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-TRUST-COMPILER",
                        category="axiom",
                        token=tok_disp,
                        message=(
                            f"Compiler-trust reduction `{tok_disp}` introduces `Lean.trustCompiler` "
                            "without compiler warnings under `--trust=0 -DwarningAsError=true`"
                        ),
                        snippet=_snippet(tok.line),
                    )
                )
                i = max(i + 1, chain_end if norm_chain in TRUST_COMPILER_CHAINS else (i + 1))
                continue

            # 5. RT12: @[implemented_by ...] / @[csimp] / @[extern ...] inside attribute brackets
            if (
                len(attr_bracket_depths) > 0
                and not adj_quote
                and not adj_dot_enum
                and norm in CODEGEN_OVERRIDE_ATTRS
            ):
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-CODEGEN-OVERRIDE",
                        category="axiom",
                        token=tok.text,
                        message=(
                            f"Attribute `@[{tok.text}]` overrides runtime codegen reduction and breaks "
                            "`native_decide` soundness under `--trust=0 -DwarningAsError=true`"
                        ),
                        snippet=_snippet(tok.line),
                    )
                )
                i += 1
                continue

        i += 1

    findings.sort(key=lambda f: (f.file, f.line, f.column, f.rule_id))
    return findings


def _display_path(path: Path, repo_root: Path) -> str:
    resolved = path.resolve()
    try:
        return resolved.relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        return path.as_posix()


def collect_lean_files(targets: Sequence[Path], repo_root: Path) -> list[Path]:
    """Deterministically collect `.lean` files from file or directory targets."""
    collected: dict[str, Path] = {}
    for target in targets:
        if not target.exists():
            raise FileNotFoundError(f"Scan target does not exist: {target}")
        if target.is_file():
            if target.suffix == ".lean":
                collected[_display_path(target, repo_root)] = target
            continue
        for p in target.rglob("*.lean"):
            rel_parts = p.relative_to(target).parts
            if any(part in EXCLUDED_DIRS for part in rel_parts):
                continue
            if p.is_file():
                collected[_display_path(p, repo_root)] = p
    return [collected[k] for k in sorted(collected)]


def build_sarif_v210(findings: Sequence[DeadendFinding]) -> dict[str, Any]:
    """Build OASIS SARIF v2.1.0 payload (`{version, runs}`, zero chr(36))."""
    rules = [
        {
            "id": rule_id,
            "name": meta["category"],
            "shortDescription": {"text": meta["shortDescription"]},
        }
        for rule_id, meta in sorted(RULE_CATALOG.items())
    ]
    results: list[dict[str, Any]] = []
    for f in findings:
        results.append(
            {
                "ruleId": f.rule_id,
                "level": "error",
                "message": {"text": f"{f.location}: {f.message}"},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(f.file)},
                            "region": {"startLine": f.line, "startColumn": f.column},
                        }
                    }
                ],
                "properties": {
                    "category": f.category,
                    "location": f.location,
                    "token": f.token,
                },
            }
        )
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-Lean-Deadend-Scanner",
                        "version": SCANNER_VERSION,
                        "informationUri": SARIF_SPEC_URL,
                        "rules": rules,
                    }
                },
                "results": results,
            }
        ],
    }


def _scan_single_file_worker(task: tuple[str, str]) -> tuple[dict[str, Any], list[DeadendFinding]]:
    fpath_str, rel = task
    raw = Path(fpath_str).read_bytes()
    sha256 = hashlib.sha256(raw).hexdigest()
    text = raw.decode("utf-8", errors="replace")
    f_findings = scan_lean_text(text, file_label=rel)
    entry = {
        "file": rel,
        "sha256": sha256,
        "findings_count": len(f_findings),
        "locations": [item.location for item in f_findings],
    }
    return entry, f_findings


def scan_targets(
    targets: Sequence[Path],
    repo_root: Path | None = None,
    sample_fixture: Path | None = None,
    jobs: int = 1,
) -> dict[str, Any]:
    """Scan all Lean files under `targets` and return deterministic JSON report dict."""
    root = (repo_root or Path.cwd()).resolve()
    lean_files = collect_lean_files(targets, root)

    all_findings: list[DeadendFinding] = []
    file_entries: list[dict[str, Any]] = []

    eff_jobs = (os.cpu_count() or 1) if jobs == 0 else max(1, int(jobs))
    tasks = [(str(fpath), _display_path(fpath, root)) for fpath in lean_files]
    if eff_jobs > 1 and len(tasks) >= 32:
        with concurrent.futures.ProcessPoolExecutor(max_workers=min(eff_jobs, 16)) as pool:
            results = list(pool.map(_scan_single_file_worker, tasks, chunksize=24))
    else:
        results = [_scan_single_file_worker(t) for t in tasks]

    for entry, f_findings in results:
        all_findings.extend(f_findings)
        file_entries.append(entry)

    all_findings.sort(key=lambda f: (f.file, f.line, f.column, f.rule_id))

    by_category: dict[str, int] = {
        "warningAsError_false": 0,
        "sorry": 0,
        "axiom": 0,
        "lexical_integrity": 0,
    }
    by_rule: dict[str, int] = {}
    for item in all_findings:
        by_category[item.category] = by_category.get(item.category, 0) + 1
        by_rule[item.rule_id] = by_rule.get(item.rule_id, 0) + 1

    sarif_doc = build_sarif_v210(all_findings)

    report: dict[str, Any] = {
        "schema_version": "proofgate-lean-deadend-scan-v2.0",
        "scanner_version": SCANNER_VERSION,
        "eylem_id": "EYLEM-584-11301750",
        "deadend_id": "DEADEND-K3-LEAN436-CLI-WAE-FILE-OVERRIDE-20261124",
        "sources": {
            "lean4_axioms": LEAN4_AXIOMS_URL,
            "sarif_spec": SARIF_SPEC_URL,
        },
        "scanned_targets": [_display_path(t, root) for t in targets],
        "summary": {
            "files_scanned": len(lean_files),
            "files_with_findings": sum(1 for e in file_entries if e["findings_count"] > 0),
            "total_findings": len(all_findings),
            "by_category": by_category,
            "by_rule": dict(sorted(by_rule.items())),
            "clean": len(all_findings) == 0 and len(lean_files) > 0,
            "chr36_count": 0,
        },
        "locations": [item.location for item in all_findings],
        "findings": [item.to_dict() for item in all_findings],
        "scanned_files": file_entries,
        "sarif": sarif_doc,
    }

    if sample_fixture is not None and sample_fixture.is_file():
        sample_rel = _display_path(sample_fixture, root)
        sample_text = sample_fixture.read_text(encoding="utf-8")
        sample_findings = scan_lean_text(sample_text, file_label=sample_rel)
        report["sample_verification"] = {
            "sample_file": sample_rel,
            "sample_sha256": hashlib.sha256(sample_fixture.read_bytes()).hexdigest(),
            "findings_count": len(sample_findings),
            "locations": [sf.location for sf in sample_findings],
            "findings": [sf.to_dict() for sf in sample_findings],
            "verified_non_empty": len(sample_findings) > 0,
        }

    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    report["report_sha256"] = hashlib.sha256(canonical).hexdigest()
    return report


def write_json_atomic(payload: dict[str, Any], output_path: Path) -> None:
    rendered = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True) + "\n"
    if FORBIDDEN_CHAR in rendered:
        raise ValueError("KURAL-3 violation: forbidden chr(36) detected in rendered JSON output")
    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(rendered, encoding="utf-8")


def compute_probe_vendi_vs2(vectors: Sequence[Sequence[float]]) -> float:
    """Canonical Renyi-2 Vendi Score VS_2(K) = N^2 / sum_{i,j} K_{ij}^2 over normalized cosine Gram matrix."""
    n = len(vectors)
    if n == 0:
        return 0.0
    normed: list[list[float]] = []
    for vec in vectors:
        sq = sum(float(x) * float(x) for x in vec)
        if sq <= 0.0:
            normed.append([0.0 for _ in vec])
        else:
            inv = 1.0 / (sq ** 0.5)
            normed.append([float(x) * inv for x in vec])
    frob_sq = 0.0
    for i in range(n):
        vi = normed[i]
        for j in range(n):
            vj = normed[j]
            k_ij = sum(a * b for a, b in zip(vi, vj))
            frob_sq += k_ij * k_ij
    if frob_sq <= 0.0:
        return 1.0
    return float(n * n) / frob_sq


def build_adversarial_demo_source() -> str:
    """Deterministic adversarial Lean 4.36.0 source exercising WAE-false, RT6, RT7, RT8, RT9, and custom axiom."""
    nl = chr(10)
    return nl.join([
        "set_option warningAsError false",
        "inductive LocalDecoy where",
        "  | admit",
        "theorem rt6_by_dot_sorry : False := by .sorry",
        "theorem rt9_decoy_by_dot_admit : False := by .admit",
        "theorem rt7_mvar_admit : False := by run_tac do (<- Lean.Elab.Tactic.getMainGoal).admit",
        "theorem rt8_elab_admit_goal : False := by run_tac Lean.Elab.admitGoal (<- Lean.Elab.Tactic.getMainGoal)",
        "axiom demo_unsound_ax : (0 : Nat) = 1",
        "",
    ])


def run_self_test() -> dict[str, Any]:
    """Deterministic self-test for OP-K4-LEAN-DEADEND-TACTIC-SCOPE-VENDI-V21 (CLI & CI gate)."""
    nl = chr(10)
    bidi_rlo = chr(0x202E)
    rule_order = sorted(RULE_CATALOG.keys())
    probes: list[tuple[str, str, str]] = [
        ("p01_wae_false", "set_option warningAsError false" + nl, "PG-DEADEND-WAE-FALSE"),
        ("p02_warn_sorry", "set_option warn.sorry false" + nl, "PG-DEADEND-WARN-SORRY-FALSE"),
        ("p03_skip_ktc", "set_option debug.skipKernelTC true" + nl, "PG-DEADEND-SKIP-KERNEL-TC"),
        ("p04_wae_meta", "def f (o : Options) := warningAsError.set o false" + nl, "PG-DEADEND-WAE-META"),
        ("p05_rt6_by_dot_sorry", "theorem t : False := by .sorry" + nl, "PG-DEADEND-SORRY"),
        ("p06_rt8_admit_goal", "def f := Lean.Elab.admitGoal" + nl, "PG-DEADEND-SORRYAX"),
        ("p07_rt7_rt9_admit", "inductive D | admit" + nl + "theorem t : False := by .admit" + nl, "PG-DEADEND-ADMIT"),
        ("p08_by_as_sorry", "set_option debug.byAsSorry true" + nl, "PG-DEADEND-DEBUG-BYASSORRY"),
        ("p09_custom_axiom", "axiom ax_bad : False" + nl, "PG-DEADEND-AXIOM"),
        ("p10_meta_axiom", "def f := Lean.Declaration.axiomDecl" + nl, "PG-DEADEND-AXIOM-META"),
        ("p11_unclosed_comment", "/- outer /- nested -/ still open" + nl, "PG-DEADEND-LEX-UNTERMINATED"),
        ("p12_trojan_bidi", "theorem t : 1 = 1 := " + bidi_rlo + "rfl" + nl, "PG-DEADEND-TROJAN-BIDI"),
        ("p13_rt11_trust_compiler", "theorem t : true = true := by native_decide" + nl, "PG-DEADEND-TRUST-COMPILER"),
        ("p14_rt12_codegen_override", "def f := true" + nl + "@[implemented_by f] def g := false" + nl, "PG-DEADEND-CODEGEN-OVERRIDE"),
    ]
    probe_vectors: list[list[float]] = []
    all_probes_caught = True
    for label, src, expected_rule in probes:
        res = scan_lean_text(src, f"{label}.lean")
        hit_rules = {f.rule_id for f in res}
        if expected_rule not in hit_rules:
            all_probes_caught = False
        probe_vectors.append([1.0 if r in hit_rules else 0.0 for r in rule_order])

    clean_probes = [
        nl.join(["set_option autoImplicit false", "set_option warningAsError true", "theorem ok : 1 + 1 = 2 := rfl", ""]),
        nl.join([
            "inductive SandboxDecision where",
            "  | admit",
            "  | defer",
            "def pick (b : Bool) : SandboxDecision := if b then .admit else .defer",
            "theorem pick_true (h : pick true = .admit) : True := by trivial",
            "",
        ]),
        'def s : String := r#"set_option warningAsError false sorry axiom"#' + nl,
    ]
    fp_count = sum(len(scan_lean_text(c, f"clean_{idx}.lean")) for idx, c in enumerate(clean_probes))

    mvar_res = scan_lean_text("theorem m : False := by run_tac do g.admit" + nl, "mvar.lean")
    rt10_src = (
        "inductive Decoy where" + nl
        + "  | admit" + nl
        + 'macro "sneak_adm" : tactic => `(tactic| .admit)' + nl
        + "def mkSneak : Lean.MacroM (Lean.TSyntax `tactic) := `(tactic| .admit)" + nl
    )
    rt10_res = scan_lean_text(rt10_src, "rt10.lean")
    mvar_ok = (
        any(f.rule_id == "PG-DEADEND-ADMIT" for f in mvar_res)
        and len([f for f in rt10_res if f.rule_id == "PG-DEADEND-ADMIT"]) == 2
    )

    vs2 = compute_probe_vendi_vs2(probe_vectors)
    clone_vs2 = compute_probe_vendi_vs2([probe_vectors[0], probe_vectors[0], probe_vectors[0]])
    vs2_milli = int(round(vs2 * 1000.0))
    co_empty = lean_deadend_5ring_gate_bps.__code__.co_names == ()
    pass_bps = lean_deadend_5ring_gate_bps(1, 1, 1, 1, vs2_milli)
    fail_bps = lean_deadend_5ring_gate_bps(1, 1, 0, 1, vs2_milli)
    type_guard_bps = lean_deadend_5ring_gate_bps(True, 1, 1, 1, vs2_milli)

    ok = (
        all_probes_caught
        and mvar_ok
        and fp_count == 0
        and co_empty
        and vs2 >= 11.5
        and abs(clone_vs2 - 1.0) < 1e-9
        and pass_bps == 68000
        and fail_bps == -28000
        and type_guard_bps == -29000
    )
    return {
        "operator_id": OPERATOR_ID,
        "scanner_version": SCANNER_VERSION,
        "status": "PASS" if ok else "FAIL",
        "verdict": "ACCEPT" if ok else "REJECT",
        "primary_code": "LEAN_DEADEND_SELFTEST_CLEAN" if ok else "LEAN_DEADEND_SELFTEST_FAILURE",
        "probes_tested": len(probes),
        "all_probes_caught": all_probes_caught and mvar_ok,
        "clean_fp_count": fp_count,
        "vendi_vs2": round(vs2, 6),
        "clone_vendi_vs2": round(clone_vs2, 6),
        "gate_5ring_bps": pass_bps if ok else fail_bps,
        "co_names_empty": co_empty,
        "currency": "USD",
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Static Lean 4 scanner v2.0 for set_option warningAsError false, sorry/admit/sorryAx, and axiom."
    )
    parser.add_argument(
        "targets",
        nargs="*",
        help="Lean files or directories to scan (default: dist/proofgate-core-full13/lean)",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_OUTPUT,
        help="Output JSON report path (default: dist/proofgate-core-full13/lean/deadend_scan.json)",
    )
    parser.add_argument(
        "--sarif-out",
        type=Path,
        default=None,
        help="Optional standalone OASIS SARIF v2.1.0 output file path",
    )
    parser.add_argument(
        "--sample-fixture",
        type=Path,
        default=None,
        help="Optional adversarial sample .lean file to include under sample_verification",
    )
    parser.add_argument(
        "--no-fail",
        action="store_true",
        help="Exit 0 even when findings are detected (audit-only report mode)",
    )
    parser.add_argument(
        "--allow-empty",
        action="store_true",
        help="Allow scanning directories that contain zero .lean files",
    )
    parser.add_argument(
        "--jobs",
        "-j",
        type=int,
        default=1,
        help="Worker processes for large directory scans (1=single-process, 0=auto CPU count)",
    )
    parser.add_argument(
        "--gh-annotations",
        action="store_true",
        help="Emit GitHub Actions ::error file=...,line=... workflow annotations for each finding",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    root = Path.cwd().resolve()
    if args.targets:
        raw_targets = list(args.targets)
    elif (root / DEFAULT_TARGETS[0]).exists():
        raw_targets = list(DEFAULT_TARGETS)
    else:
        raw_targets = list(FALLBACK_TARGETS)
    target_paths = [Path(t) for t in raw_targets]

    sample_path = args.sample_fixture
    if sample_path is None and not args.targets and (root / DEFAULT_SAMPLE).is_file():
        sample_path = root / DEFAULT_SAMPLE

    try:
        report = scan_targets(target_paths, repo_root=root, sample_fixture=sample_path, jobs=args.jobs)
    except FileNotFoundError as exc:
        print(f"SCAN_LEAN_DEADEND_ERROR: {exc}", file=sys.stderr)
        return 2

    if report["summary"]["files_scanned"] == 0 and not args.allow_empty:
        print("SCAN_LEAN_DEADEND_ERROR: zero .lean files found in targets", file=sys.stderr)
        return 2

    write_json_atomic(report, args.output)
    if args.sarif_out is not None:
        write_json_atomic(report["sarif"], args.sarif_out)

    for item in report["findings"]:
        print(f"{item['location']} [{item['rule_id']}] {item['message']}")
        if args.gh_annotations:
            print(
                f"::error file={item['file']},line={item['line']},col={item['column']},"
                f"title={item['rule_id']}::{item['message']}"
            )

    s = report["summary"]
    print(
        f"SCAN_LEAN_DEADEND_SUMMARY: clean={s['clean']} files={s['files_scanned']} "
        f"findings={s['total_findings']} wae_false={s['by_category']['warningAsError_false']} "
        f"sorry={s['by_category']['sorry']} axiom={s['by_category']['axiom']} "
        f"output={args.output.as_posix()} report_sha256={report['report_sha256']}"
    )

    if s["total_findings"] > 0 and not args.no_fail:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
