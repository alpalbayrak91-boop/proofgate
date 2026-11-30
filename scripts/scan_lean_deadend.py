#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Contributors
# SPDX-License-Identifier: MIT
"""Static Lean 4 Dead-End Pre-Audit Scanner (EYLEM-584-11301750).

Closes DEADEND-K3-LEAN436-CLI-WAE-FILE-OVERRIDE-20261124 by statically scanning
Lean 4 source files (.lean) before or alongside compiler execution and flagging:
  1. In-file CLI warningAsError overrides (`set_option warningAsError false`,
     `set_option warn.sorry false`, including `weak.` prefixes, French guillemets
     `«...»`, spaced dots, parenthesized `(false)` values, `in`-scoped forms, and
     metaprogramming option overrides such as `warningAsError.set`).
  2. Incomplete proof escapes (`sorry`, `sorryAx`, `admit`, `mkSorry`), including
     inside interpolated string splices (`s!"...{by sorry}..."`).
  3. Custom `axiom` declarations (`axiom ...`, `Declaration.axiomDecl`).
  4. Fail-closed lexical integrity hazards (unterminated comments/strings and
     invisible Trojan Source BiDi control characters).

Outputs deterministic JSON to `dist/proofgate-core-full13/lean/deadend_scan.json`
with exact `dosya:satir` (`file:line`) reporting and OASIS SARIF v2.1.0 (`{version, runs}`)
for direct GitHub Actions / GitLab CI integration.
"""

from __future__ import annotations

import argparse
import bisect
import dataclasses
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any, Sequence

FORBIDDEN_CHAR = chr(36)
DEFAULT_TARGETS: tuple[str, ...] = ("dist/proofgate-core-full13/lean",)
FALLBACK_TARGETS: tuple[str, ...] = ("formal",)
DEFAULT_OUTPUT = Path("dist/proofgate-core-full13/lean/deadend_scan.json")
DEFAULT_SAMPLE = Path("tests/fixtures/lean_deadend_sample.lean")
EXCLUDED_DIRS: frozenset[str] = frozenset({".git", ".lake", "build", "__pycache__", ".pytest_cache", "node_modules"})
INTERP_PREFIXES: frozenset[str] = frozenset({"s", "f", "m"})

SARIF_SPEC_URL = "https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html"
LEAN4_AXIOMS_URL = "https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/"

TROJAN_BIDI_RE = re.compile(r"[\u200b-\u200f\u202a-\u202e\u2066-\u2069\ufeff]")
WS_RE = re.compile(r"\s+")
BLOCK_COMMENT_DELIM_RE = re.compile(r"/-|-/")
INTERP_STR_SPECIAL_RE = re.compile(r'[\\{}"]')
STD_STR_SPECIAL_RE = re.compile(r'[\\"]')
CHAR_LITERAL_RE = re.compile(
    r"\A'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]{1,6}\}|.)|[^'\\\n])'"
)
PLAIN_IDENT_CONT_RE = re.compile(r"[^\W\d][\w']*", re.UNICODE)
NUMBER_RE = re.compile(r"\d[0-9A-Za-z_]*")
GUILLEMET_RE = re.compile(r"\u00ab([^\u00bb\n]+)\u00bb")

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
        "structure",
        "class",
        "instance",
        "example",
        "end",
        "namespace",
        "section",
        "deriving",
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
    "PG-DEADEND-WAE-META": {
        "category": "warningAsError_false",
        "shortDescription": "Metaprogramming option mutation targeting warningAsError/setOption",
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
    "PG-DEADEND-AXIOM": {
        "category": "axiom",
        "shortDescription": "Custom axiom declaration detected in Lean source",
    },
    "PG-DEADEND-AXIOM-META": {
        "category": "axiom",
        "shortDescription": "Metaprogramming Declaration.axiomDecl injection detected in Lean source",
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


@dataclasses.dataclass(frozen=True)
class LeanToken:
    kind: str
    text: str
    line: int
    column: int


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
    return GUILLEMET_RE.sub(r"\1", text)


def _is_ident_start(ch: str) -> bool:
    return ch.isalpha() or ch in ("_", "\u00ab")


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


def lex_lean_source(source: str, file_label: str, lines: Sequence[str]) -> tuple[list[LeanToken], list[DeadendFinding]]:
    """Regex-accelerated stateful Lean 4 lexical scanner with exact 1-based line/column.

    Handles:
      - `-- ...` line comments
      - Arbitrarily nested `/- ... -/` block comments
      - Raw string literals `r#"..."#` (internal quotes do not desync)
      - Character literals `'"'`, `'\\''`, hex/unicode escapes
      - Standard string literals `"..."` (including `panic! "{"`, `Foo . s! "{"`, `` `s! "{"``)
      - Interpolated string literals `s!"...{code}..."`, `f!"..."`, `m!"..."`
        (including `s! /- comment -/ "..."` and literal trailing `}` outside splices)
      - French guillemet identifiers `«...»` (including dotted `«weak».«warningAsError»`)
    """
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
    block_stack: list[int] = []
    # Each frame is [in_string_part: bool, brace_depth: int, start_offset: int]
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
                tokens.append(LeanToken("SYMBOL", "{", t_ln, t_col))
                i = k + 1
                continue
            if sp == "}":
                i = k + 1
                continue
            # sp == '"'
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
        if ch == "r" and nxt == "#" and not (_is_ident_cont(prev_ch) or prev_ch == "\u00bb"):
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
                tokens.append(LeanToken("STRING", '""', raw_ln, raw_col))
                i = end_pos + len(closing)
                continue

        # Lean 4 string interpolators: root s!"...", f!"...", m!"..."
        # Exclude qualified/quoted decoys like `Foo. s! "{"` or `` `s! "{"``.
        prev_is_qual_or_quote = bool(
            tokens and (tokens[-1].text in (".", "`") or tokens[-1].text.endswith("."))
        )
        if (
            ch in INTERP_PREFIXES
            and nxt == "!"
            and not (_is_ident_cont(prev_ch) or prev_ch in (".", "`", "\u00bb"))
            and not prev_is_qual_or_quote
        ):
            after_bang, unclosed_off = _skip_ws_and_comments(source, i + 2)
            if unclosed_off is not None:
                block_stack.append(unclosed_off)
                i = n
                break
            if after_bang < n and source[after_bang] == '"':
                s_ln, s_col = _offset_to_line_col(line_offsets, i)
                tokens.append(LeanToken("INTERP_START", ch + "!", s_ln, s_col))
                interp_frames.append([True, 0, i])
                i = after_bang + 1
                continue

        # Character literal 'c' / '\"' / '\n'
        if ch == "'" and not (_is_ident_cont(prev_ch) or prev_ch in (")", "]", "}", "\u00bb")):
            m_char = CHAR_LITERAL_RE.match(source[i : i + 16])
            if m_char is not None:
                c_ln, c_col = _offset_to_line_col(line_offsets, i)
                tokens.append(LeanToken("CHAR", "''", c_ln, c_col))
                i += len(m_char.group(0))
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
                tokens.append(LeanToken("STRING", '""', s_ln, s_col))
            i = j
            continue

        # Track splice braces when inside an interpolated string splice
        if interp_frames and not interp_frames[-1][0]:
            if ch == "{":
                interp_frames[-1][1] += 1
                t_ln, t_col = _offset_to_line_col(line_offsets, i)
                tokens.append(LeanToken("SYMBOL", "{", t_ln, t_col))
                i += 1
                continue
            if ch == "}":
                interp_frames[-1][1] -= 1
                t_ln, t_col = _offset_to_line_col(line_offsets, i)
                tokens.append(LeanToken("SYMBOL", "}", t_ln, t_col))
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
                if cur == "\u00ab":
                    end_g = source.find("\u00bb", i + 1)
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
                        token="\u00ab",
                        message="Unterminated French guillemet identifier",
                        snippet=_line_snippet(t_ln),
                    )
                )
            tokens.append(LeanToken("IDENT", source[start:i], t_ln, t_col))
            continue

        if ch.isdigit():
            t_ln, t_col = _offset_to_line_col(line_offsets, i)
            m_num = NUMBER_RE.match(source, i)
            end_num = m_num.end() if m_num is not None else (i + 1)
            tokens.append(LeanToken("NUMBER", source[i:end_num], t_ln, t_col))
            i = end_num
            continue

        t_ln, t_col = _offset_to_line_col(line_offsets, i)
        tokens.append(LeanToken("SYMBOL", ch, t_ln, t_col))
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
    unwrapped = _unwrap_guillemets(raw)
    if unwrapped.startswith("_root_."):
        return unwrapped[len("_root_.") :]
    return unwrapped


def _is_inductive_or_pattern_arm(tokens: Sequence[LeanToken], idx: int, in_inductive_decl: bool) -> bool:
    prev_tok = tokens[idx - 1] if idx > 0 else None
    if prev_tok is not None and prev_tok.text in (".", "`"):
        return True
    if prev_tok is not None and prev_tok.text == "|":
        if in_inductive_decl:
            return True
        nxt_tok = tokens[idx + 1] if (idx + 1) < len(tokens) else None
        if nxt_tok is not None and nxt_tok.text == "=>":
            return True
        if idx + 2 < len(tokens) and tokens[idx + 1].text == "=" and tokens[idx + 2].text == ">":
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

    in_inductive_decl = False
    i = 0
    m = len(tokens)
    while i < m:
        tok = tokens[i]
        prev_tok = tokens[i - 1] if i > 0 else None
        norm = _normalize_ident(tok.text)

        if tok.kind == "IDENT":
            if norm == "inductive":
                in_inductive_decl = True
            elif norm in DECL_STOP_WORDS and norm != "inductive":
                in_inductive_decl = False
        elif tok.text == ":" and (i + 1) < m and tokens[i + 1].text == "=":
            in_inductive_decl = False

        # 1. `set_option` directive parsing (handles spaced dots, `weak.`, guillemets, `(false)`, `in`)
        if tok.kind == "IDENT" and norm == "set_option":
            in_inductive_decl = False
            j = i + 1
            opt_parts: list[str] = []
            if j < m and tokens[j].kind == "IDENT":
                opt_parts.append(tokens[j].text)
                j += 1
                while j + 1 < m and tokens[j].text == "." and tokens[j + 1].kind == "IDENT":
                    opt_parts.append(".")
                    opt_parts.append(tokens[j + 1].text)
                    j += 2

            raw_opt = "".join(opt_parts)
            norm_opt = _unwrap_guillemets(raw_opt).strip(".")
            effective_opt = norm_opt[5:] if norm_opt.startswith("weak.") and len(norm_opt) > 5 else norm_opt

            paren_depth = 0
            while j < m and tokens[j].text == "(":
                paren_depth += 1
                j += 1

            raw_val = tokens[j].text if j < m else "<missing>"
            norm_val = _normalize_ident(raw_val).lower()
            if norm_val.endswith(".false"):
                norm_val = "false"
            if j < m:
                j += 1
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
            i += 1
            continue

        if tok.kind == "IDENT":
            is_field_or_quote = prev_tok is not None and prev_tok.text in (".", "`")

            # Metaprogramming warningAsError override (`warningAsError.set ... false`)
            if norm in ("warningAsError.set", "Lean.warningAsError.set"):
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-WAE-META",
                        category="warningAsError_false",
                        token=tok.text,
                        message=f"Metaprogramming option mutation `{tok.text}` bypasses CLI warningAsError lock",
                        snippet=_snippet(tok.line),
                    )
                )
            elif norm in ("setOption", "KVMap.setBool", "Lean.KVMap.setBool"):
                window = [_normalize_ident(tokens[k].text) for k in range(i + 1, min(m, i + 6))]
                if any("warningAsError" in w or "warn.sorry" in w for w in window):
                    findings.append(
                        DeadendFinding(
                            file=file_label,
                            line=tok.line,
                            column=tok.column,
                            rule_id="PG-DEADEND-WAE-META",
                            category="warningAsError_false",
                            token=tok.text,
                            message=f"Metaprogramming `{tok.text}` mutating warningAsError/warn.sorry",
                            snippet=_snippet(tok.line),
                        )
                    )

            # 2. `sorry` / `sorryAx` / `admit` / `mkSorry`
            elif not is_field_or_quote and norm == "sorry" and not _is_inductive_or_pattern_arm(tokens, i, in_inductive_decl):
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
            elif norm in ("sorryAx", "Lean.Meta.mkSorry", "Meta.mkSorry", "mkSorry") and not (
                norm == "sorryAx" and _is_inductive_or_pattern_arm(tokens, i, in_inductive_decl)
            ) and not is_field_or_quote:
                findings.append(
                    DeadendFinding(
                        file=file_label,
                        line=tok.line,
                        column=tok.column,
                        rule_id="PG-DEADEND-SORRYAX",
                        category="sorry",
                        token=tok.text,
                        message=f"Explicit sorry kernel axiom / meta-synthesis `{tok.text}` detected",
                        snippet=_snippet(tok.line),
                    )
                )
            elif not is_field_or_quote and norm == "admit" and not _is_inductive_or_pattern_arm(tokens, i, in_inductive_decl):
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

            # 3. `axiom` declarations & metaprogramming `Declaration.axiomDecl`
            elif not is_field_or_quote and norm == "axiom":
                decl_name = tokens[i + 1].text if (i + 1 < m and tokens[i + 1].kind == "IDENT") else "<anonymous>"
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
            elif norm in ("Declaration.axiomDecl", "Lean.Declaration.axiomDecl", "addDecl") and not is_field_or_quote:
                if norm != "addDecl" or any(
                    "axiomDecl" in _normalize_ident(tokens[k].text) for k in range(i + 1, min(m, i + 8))
                ):
                    findings.append(
                        DeadendFinding(
                            file=file_label,
                            line=tok.line,
                            column=tok.column,
                            rule_id="PG-DEADEND-AXIOM-META",
                            category="axiom",
                            token=tok.text,
                            message=f"Metaprogramming custom axiom injection `{tok.text}` detected",
                            snippet=_snippet(tok.line),
                        )
                    )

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
                            "artifactLocation": {"uri": f.file},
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
                        "version": "1.0.0",
                        "informationUri": SARIF_SPEC_URL,
                        "rules": rules,
                    }
                },
                "results": results,
            }
        ],
    }


def scan_targets(
    targets: Sequence[Path],
    repo_root: Path | None = None,
    sample_fixture: Path | None = None,
) -> dict[str, Any]:
    """Scan all Lean files under `targets` and return deterministic JSON report dict."""
    root = (repo_root or Path.cwd()).resolve()
    lean_files = collect_lean_files(targets, root)

    all_findings: list[DeadendFinding] = []
    file_entries: list[dict[str, Any]] = []

    for fpath in lean_files:
        rel = _display_path(fpath, root)
        raw = fpath.read_bytes()
        sha256 = hashlib.sha256(raw).hexdigest()
        text = raw.decode("utf-8", errors="replace")
        f_findings = scan_lean_text(text, file_label=rel)
        all_findings.extend(f_findings)
        file_entries.append(
            {
                "file": rel,
                "sha256": sha256,
                "findings_count": len(f_findings),
                "locations": [item.location for item in f_findings],
            }
        )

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
        "schema_version": "proofgate-lean-deadend-scan-v1.0",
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


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Static Lean 4 scanner for set_option warningAsError false, sorry/admit/sorryAx, and axiom."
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
        report = scan_targets(target_paths, repo_root=root, sample_fixture=sample_path)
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
