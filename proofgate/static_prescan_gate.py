# SPDX-License-Identifier: MIT
"""EYLEM-312 Static Pre-Scan Early-Warning / Reject Gate Before Lean 4.36.0 Compilation.

Wires deterministic ZAEH syntax-hijack, string-interpolation, and compiler-option
override pre-scan rules into the ProofGate meta-auditor pipeline strictly BEFORE
Lean 4.36.0 (--trust=0 -DwarningAsError=true) compilation and C++ leanchecker replay.

Zero external dependencies; KURAL-3 compliant (0 literal chr(36)).
"""
from __future__ import annotations

import pathlib
import re
from typing import Any, Dict, List, Optional, Set, Tuple

STATIC_PRESCAN_RULES: Tuple[Tuple[str, str, str, str], ...] = (
    (
        "INTERP_S_BANG",
        "no_comments_keep_interp",
        r"(?<![A-Za-z0-9_'])(?!f!\s*" + chr(34) + r")(?:[A-Za-z_][A-Za-z0-9_']*!\s*|!)" + chr(34),
        "Interpolated string literal (s!/m!/println!/custom!) can smuggle tactic/sorry splices past naive lexers.",
    ),
    (
        "INTERP_F_BANG",
        "no_comments_keep_interp",
        r"(?<![A-Za-z0-9_'])f!\s*" + chr(34),
        "Interpolated f! format string literal can smuggle tactic/sorry splices past naive lexers.",
    ),
    (
        "DOUBLE_BRACE_ESCAPE",
        "no_comments_keep_interp",
        r"\{\{|\}\}",
        "Double-brace escape sequence ({{ or }}) detected in Lean source or interpolated string.",
    ),
    (
        "LOCAL_SYNTAX_OVERRIDE",
        "code_only",
        r"(?<![A-Za-z0-9_'])(?:local|scoped)\s+(?:infix[lr]?|prefix|postfix|notation|macro_rules|macro|syntax|elab_rules|elab|(?:builtin_)?d?simproc|binder_predicate|unif_hint)\b",
        "Local/scoped syntax, notation, or macro override can hijack proposition semantics (ZAEH).",
    ),
    (
        "PRIORITY_HIGH_OVERRIDE",
        "code_only",
        r"\(\s*priority\s*:=\s*\(*\s*(?:high\b|default\s*\+\s*[1-9]|"
        r"0[xX][0-9A-Fa-f_]{3,}|\d(?:_?\d){3,})|"
        r"(?:@\s*|(?:(?:local|scoped)\s+)?\battribute\s*)\[[^\]]*\b"
        r"(?:default_)?instance\s+\(*\s*(?:high\b|default\s*\+\s*[1-9]|0[xX][0-9A-Fa-f_]{3,}|\d(?:_?\d){3,})",
        "High-priority instance or syntax override can shadow standard Lean/Mathlib semantics.",
    ),
    (
        "WAE_FALSE_OVERRIDE",
        "code_only",
        r"\bset_option\s+(?:weak\.)?(?:[A-Za-z_][A-Za-z0-9_']*\.)*warningAsError\s+false\b",
        "In-file set_option warningAsError false overrides CLI -DwarningAsError=true.",
    ),
    (
        "WARN_SORRY_FALSE",
        "code_only",
        r"\bset_option\s+(?:weak\.)?(?:[A-Za-z_][A-Za-z0-9_']*\.)*warn\.sorry\s+false\b",
        "In-file set_option warn.sorry false silences compiler sorry diagnostics.",
    ),
    (
        "PROOF_AS_SORRY",
        "code_only",
        r"\b(?:debug\.)?(?:proofAsSorry|byAsSorry)\b",
        "debug.proofAsSorry / byAsSorry bypasses kernel proof checking.",
    ),
    (
        "GUARD_MSGS_DROP",
        "code_only",
        r"(?<![.\w'])#\s*guard_msgs\b",
        "#guard_msgs directive can intercept or suppress compiler diagnostic errors/warnings.",
    ),
    (
        "DEBUG_SKIP_KERNEL_TC",
        "code_only",
        r"\bset_option\s+(?:weak\.)?(?:[A-Za-z_][A-Za-z0-9_']*\.)*debug\.skipKernelTC\b",
        "In-file set_option debug.skipKernelTC bypasses Lean kernel type-checking.",
    ),
)

_COMPILED_PRESCAN_RULES: Tuple[Tuple[str, str, re.Pattern[str], str], ...] = tuple(
    (rid, surface, re.compile(pattern), desc)
    for rid, surface, pattern, desc in STATIC_PRESCAN_RULES
)
PURE_MATH_RAW_TEXT_RULES: Tuple[Tuple[str, str, str, str], ...] = (
    (
        "DG_L2A_RUN_META_CMD",
        "raw",
        r"\brun_(?:cmd|tac|elab|meta)\b",
        "Meta-execution command (run_cmd/run_tac/run_elab/run_meta) detected in raw text (pure_math_mode).",
    ),
    (
        "DG_L2A_META_EXTENSION",
        "raw",
        r"\b(?:builtin_initialize|initialize|declare_syntax_cat|macro_rules|macro|syntax|"
        r"elab_rules|elab|command_elab|term_elab|d?simproc|by_elab|unif_hint|"
        r"implemented_by|extern|native_decide|dbg_trace)\b",
        "Metaprogramming/compiler-extension keyword detected in raw text (pure_math_mode).",
    ),
    (
        "DG_L2A_DANGEROUS_ATTR",
        "raw",
        r"(?:@\s*|(?:(?:local|scoped)\s+)?\battribute\s*)\[[^\]]*\b"
        r"(?:(?:builtin_)?(?:init|tactic|command_elab|term_elab|macro|elab|"
        r"simproc|dsimproc)|env_linter|implemented_by|extern|csimp)\b[^\]]*\]",
        "Dangerous attribute registration detected in raw text (pure_math_mode).",
    ),
    (
        "DG_L2A_UNSAFE_IDENT",
        "raw",
        r"\bunsafe\w*\b",
        "Unsafe declaration or primitive (unsafe*) detected in raw text (pure_math_mode).",
    ),
    (
        "DG_L2A_IO_MONAD",
        "raw",
        r"\bIO\b",
        "IO monad reference detected in raw text (pure_math_mode).",
    ),
    (
        "DG_L2A_KERNEL_TRUST_BYPASS",
        "raw",
        r"\b(?:debug\.skipKernelTC|Lean\.Meta\.mkSorry|"
        r"Lean\.ofReduceBool|Lean\.trustCompiler)\b",
        "Kernel trust/sorry bypass primitive detected in raw text (pure_math_mode).",
    ),
    (
        "DG_L2A_HASH_COMMAND",
        "raw",
        r"#\s*(?:eval|exit|print|reduce|guard_msgs|guard)\b",
        "Interactive #-command (#eval/#exit/#print/#reduce/#guard_msgs) detected in raw text (pure_math_mode).",
    ),
)

_COMPILED_PURE_MATH_RULES: Tuple[Tuple[str, str, re.Pattern[str], str], ...] = tuple(
    (rid, surface, re.compile(pattern), desc)
    for rid, surface, pattern, desc in PURE_MATH_RAW_TEXT_RULES
)



def _strip_lean_guillemets_with_map(text: str) -> Tuple[str, Optional[List[int]]]:
    """Normalize Lean 4 guillemet identifier quotes (U+00AB/U+00BB) while preserving source offsets."""
    if "\u00ab" not in text and "\u00bb" not in text:
        return text, None
    chars: List[str] = []
    idx_map: List[int] = []
    for idx, ch in enumerate(text):
        if ch not in ("\u00ab", "\u00bb"):
            chars.append(ch)
            idx_map.append(idx)
    idx_map.append(len(text))
    return "".join(chars), idx_map


_LEAN_CHAR_LIT_RE: re.Pattern[str] = re.compile(r"'(?:\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|u\{[0-9A-Fa-f]{1,6}\}|.)|[^\\'\n])'")


def _offset_to_line_col(source: str, offset: int) -> Tuple[int, int]:
    line = source.count("\n", 0, offset) + 1
    last_nl = source.rfind("\n", 0, offset)
    col = (offset - last_nl) if last_nl != -1 else (offset + 1)
    return line, col


_PRIO_KEYWORDS: Dict[str, int] = {
    "low": 100,
    "mid": 500,
    "default": 1000,
    "high": 10000,
}
_PRIO_TOKEN_RE: re.Pattern[str] = re.compile(
    r"\s*(?:(\(\s*|\))|([+-])|(0[xX][0-9A-Fa-f_]+|\d[0-9_]*)|([A-Za-z_][A-Za-z0-9_']*))"
)
_DEFAULT_INSTANCE_ATTR_RE: re.Pattern[str] = re.compile(
    r"(?:@\s*|(?:(?:local|scoped)\s+)?\battribute\s*)\[[^\]]*\bdefault_instance\b"
)
_ATTR_BLOCK_RE: re.Pattern[str] = re.compile(
    r"(?:@\s*|(?:(?:local|scoped)\s+)?\battribute\s*)\[([^\]]*)\]"
)
_ATTR_INSTANCE_ITEM_RE: re.Pattern[str] = re.compile(
    r"(?:^|,)\s*(?:(?:local|scoped)\s+)?instance\b([^,]*)"
)
_KW_PRIORITY_START_RE: re.Pattern[str] = re.compile(r"\(\s*priority\s*:=")


def _eval_lean_prio_expr(expr: str) -> Tuple[Optional[int], bool]:
    """Evaluate Lean 4 Init/Notation.lean `prio` arithmetic expression.

    Returns (value_or_None, is_bare_default). Any unknown/macro prio token or
    malformed expression returns (None, False) so callers fail closed.
    """
    stripped = expr.strip()
    if not stripped or len(stripped) > 256:
        return None, False
    tokens: List[Tuple[str, Any]] = []
    pos = 0
    n = len(stripped)
    while pos < n:
        if stripped[pos].isspace():
            pos += 1
            continue
        ch = stripped[pos]
        if ch in ("(", ")"):
            tokens.append(("PAREN", ch))
            pos += 1
            continue
        if ch in ("+", "-"):
            tokens.append(("OP", ch))
            pos += 1
            continue
        m = _PRIO_TOKEN_RE.match(stripped, pos)
        if m is None or m.end() == pos:
            return None, False
        _, _, num_tok, kw_tok = m.groups()
        if num_tok is not None:
            clean_num = num_tok.replace("_", "")
            if clean_num.lower().startswith("0x"):
                if len(clean_num) <= 2 or len(clean_num) > 18:
                    return None, False
                val = min(10**9, int(clean_num, 16))
            else:
                if len(clean_num) > 18:
                    val = 10**9
                else:
                    val = min(10**9, int(clean_num, 10))
            tokens.append(("NUM", val))
        elif kw_tok is not None:
            if kw_tok not in _PRIO_KEYWORDS:
                return None, False
            tokens.append(("KW", kw_tok))
        else:
            return None, False
        pos = m.end()

    if not tokens:
        return None, False
    non_paren = [t for t in tokens if t[0] != "PAREN"]
    is_bare_default = len(non_paren) == 1 and non_paren[0] == ("KW", "default")

    idx = 0
    tlen = len(tokens)

    def _parse_expr(depth: int) -> Optional[int]:
        nonlocal idx
        if depth > 32:
            return None
        lhs = _parse_atom(depth)
        if lhs is None:
            return None
        while idx < tlen and tokens[idx][0] == "OP":
            op = tokens[idx][1]
            idx += 1
            rhs = _parse_atom(depth)
            if rhs is None:
                return None
            if op == "+":
                lhs = min(10**9, lhs + rhs)
            else:
                lhs = max(0, lhs - rhs)
        return lhs

    def _parse_atom(depth: int) -> Optional[int]:
        nonlocal idx
        if idx >= tlen:
            return None
        tkind, tval = tokens[idx]
        if tkind == "NUM":
            idx += 1
            return int(tval)
        if tkind == "KW":
            idx += 1
            return _PRIO_KEYWORDS[tval]
        if tkind == "PAREN" and tval == "(":
            idx += 1
            inner = _parse_expr(depth + 1)
            if inner is None or idx >= tlen or tokens[idx] != ("PAREN", ")"):
                return None
            idx += 1
            return inner
        return None

    result = _parse_expr(0)
    if result is None or idx != tlen:
        return None, False
    return result, is_bare_default


def _is_high_or_unknown_prio_expr(expr: str) -> bool:
    val, is_bare_default = _eval_lean_prio_expr(expr)
    if val is None:
        return True
    if val > 1000:
        return True
    if val == 1000 and not is_bare_default:
        return True
    return False


def _find_extra_priority_high_offsets(code_text: str) -> List[int]:
    """Return start offsets in `code_text` for high/macro `prio` expressions and bare `default_instance`."""
    offsets: List[int] = []
    for m_def in _DEFAULT_INSTANCE_ATTR_RE.finditer(code_text):
        offsets.append(m_def.start())
    for m_kw in _KW_PRIORITY_START_RE.finditer(code_text):
        j = m_kw.end()
        n = len(code_text)
        depth = 1
        while j < n and depth > 0:
            if code_text[j] == "(":
                depth += 1
            elif code_text[j] == ")":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        expr = code_text[m_kw.end():j]
        if depth != 0 or _is_high_or_unknown_prio_expr(expr):
            offsets.append(m_kw.start())
    for m_attr in _ATTR_BLOCK_RE.finditer(code_text):
        body = m_attr.group(1)
        for m_item in _ATTR_INSTANCE_ITEM_RE.finditer(body):
            rest = m_item.group(1).strip()
            if rest and _is_high_or_unknown_prio_expr(rest):
                offsets.append(m_attr.start())
                break
    return offsets


def _scan_ws_and_comments_prescan(source: str, start: int) -> int:
    """Advance past Lean 4 whitespace, `--` line comments, and nested `/- ... -/` block comments."""
    n = len(source)
    k = start
    while k < n:
        c = source[k]
        if c.isspace():
            k += 1
            continue
        if c == "-" and k + 1 < n and source[k + 1] == "-":
            k += 2
            while k < n and source[k] != chr(10):
                k += 1
            continue
        if c == "/" and k + 1 < n and source[k + 1] == "-":
            depth = 1
            k += 2
            while k < n and depth > 0:
                if source[k] == "/" and k + 1 < n and source[k + 1] == "-":
                    depth += 1
                    k += 2
                elif source[k] == "-" and k + 1 < n and source[k + 1] == "/":
                    depth -= 1
                    k += 2
                else:
                    k += 1
            continue
        break
    return k


def _is_char_lit_eligible(source: str, pos: int, prev_just_closed_char: bool) -> bool:
    if prev_just_closed_char:
        return False
    p_back = pos - 1
    while p_back >= 0 and source[p_back] == chr(39):
        p_back -= 1
    if p_back >= 0 and (source[p_back].isalnum() or source[p_back] in ("_", ")", chr(187))):
        return False
    return True


_BUILTIN_INTERP_PREFIXES: Tuple[str, ...] = ("s", "m", "f", "println")
_PLAIN_TERM_BANG_MACROS: Tuple[str, ...] = ("panic", "assert", "debug_assert", "unreachable")


_MAX_POWERSET_PRESCAN_BANGS = 4


def _consume_interpolated_quote(
    source: str,
    quote_idx: int,
    *,
    allowed_custom_bangs: Optional[frozenset[str]] = None,
    discovered_custom_bangs: Optional[List[str]] = None,
    unterm_sink: Optional[List[bool]] = None,
) -> int:
    """Iteratively consume an interpolated string starting at opening quote `quote_idx`."""
    n = len(source)
    if quote_idx >= n or source[quote_idx] != chr(34):
        return min(n, quote_idx + 1)
    stack: List[int] = [0]
    i = quote_idx + 1
    just_closed_char = False
    while i < n and stack:
        prev_closed_char = just_closed_char
        just_closed_char = False
        c = source[i]
        if stack[-1] == 0:
            if c == chr(92) and i + 1 < n:
                i += 2
                continue
            if c == "{":
                stack[-1] = 1
                i += 1
                continue
            if c == chr(34):
                stack.pop()
                i += 1
                continue
            i += 1
            continue

        if c == chr(171):
            i += 1
            while i < n and source[i] != chr(187) and source[i] != chr(171):
                i += 1
            if i < n and source[i] == chr(187):
                i += 1
            continue
        if c == "-" and i + 1 < n and source[i + 1] == "-":
            i += 2
            while i < n and source[i] != chr(10):
                i += 1
            continue
        if c == "/" and i + 1 < n and source[i + 1] == "-":
            c_depth = 1
            i += 2
            while i < n and c_depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "-":
                    c_depth += 1
                    i += 2
                elif source[i] == "-" and i + 1 < n and source[i + 1] == "/":
                    c_depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        prev_ch = source[i - 1] if i > 0 else " "
        if c == "r" and not (prev_ch.isalnum() or prev_ch in ("_", chr(39), ".", "!", chr(187))):
            rj = i + 1
            while rj < n and source[rj] == "#":
                rj += 1
            if rj < n and source[rj] == chr(34):
                r_hashes = rj - (i + 1)
                r_close = chr(34) + ("#" * r_hashes)
                r_end = source.find(r_close, rj + 1)
                i = (r_end + len(r_close)) if r_end != -1 else n
                continue
        if (c.isalpha() or c == "_") and not (prev_ch.isalnum() or prev_ch in ("_", chr(39), ".", chr(187))):
            k_id = i
            while k_id < n and (source[k_id].isalnum() or source[k_id] in ("_", chr(39))):
                k_id += 1
            ident_tok = source[i:k_id]
            if k_id < n and source[k_id] == "!" and ident_tok not in _PLAIN_TERM_BANG_MACROS:
                is_builtin_b = ident_tok in _BUILTIN_INTERP_PREFIXES
                q_idx = _scan_ws_and_comments_prescan(source, k_id + 1)
                if q_idx < n and source[q_idx] == chr(34):
                    if not is_builtin_b and discovered_custom_bangs is not None and ident_tok not in discovered_custom_bangs:
                        discovered_custom_bangs.append(ident_tok)
                    if is_builtin_b or allowed_custom_bangs is None or (ident_tok in allowed_custom_bangs):
                        if len(stack) > 256:
                            if unterm_sink is not None:
                                unterm_sink.append(True)
                            return n
                        stack.append(0)
                        i = q_idx + 1
                        continue
            if ident_tok in ("dbg_trace", "throwError", "throwErrorAt"):
                q_idx = _scan_ws_and_comments_prescan(source, k_id)
                if q_idx < n and source[q_idx] == chr(34):
                    if len(stack) > 256:
                        return n
                    stack.append(0)
                    i = q_idx + 1
                    continue
            i = k_id
            continue
        if c == "!" and (prev_ch == chr(187) or not (prev_ch.isalnum() or prev_ch in ("_", chr(39), "."))):
            b_key = ""
            if prev_ch == chr(187):
                g_open = source.rfind(chr(171), 0, i)
                b_key = source[g_open:i] if g_open != -1 else (chr(171) + chr(187))
            q_idx = _scan_ws_and_comments_prescan(source, i + 1)
            if q_idx < n and source[q_idx] == chr(34):
                if discovered_custom_bangs is not None and b_key not in discovered_custom_bangs:
                    discovered_custom_bangs.append(b_key)
                if allowed_custom_bangs is None or (b_key in allowed_custom_bangs):
                    if len(stack) > 256:
                        return n
                    stack.append(0)
                    i = q_idx + 1
                    continue
        if c == "{":
            stack[-1] += 1
            i += 1
            continue
        if c == "}":
            stack[-1] -= 1
            i += 1
            continue
        if c == chr(39) and _is_char_lit_eligible(source, i, prev_closed_char):
            m_inner_char = _LEAN_CHAR_LIT_RE.match(source, i)
            if m_inner_char is not None:
                i = m_inner_char.end()
                just_closed_char = True
                continue
        if c == chr(34):
            i += 1
            closed_in = False
            while i < n:
                if source[i] == chr(92) and i + 1 < n:
                    i += 2
                    continue
                if source[i] == chr(34):
                    i += 1
                    closed_in = True
                    break
                i += 1
            if not closed_in and unterm_sink is not None:
                unterm_sink.append(True)
            continue
        i += 1
    if stack and unterm_sink is not None:
        unterm_sink.append(True)
    return i



def _consume_interpolated_quote_info(
    source: str,
    quote_idx: int,
    *,
    allowed_custom_bangs: Optional[frozenset[str]] = None,
) -> Tuple[int, bool, bool]:
    """Compatibility helper returning (end_idx, closed_ok, saw_top_brace) for quote-eclipse scanners."""
    sink: List[bool] = []
    end_i = _consume_interpolated_quote(
        source,
        quote_idx,
        allowed_custom_bangs=allowed_custom_bangs,
        unterm_sink=sink,
    )
    return end_i, (not sink), ("{" in source[quote_idx:end_i])

def _consume_interpolated_from_bang(source: str, bang_idx: int) -> int:
    """Consume `!*<ws/comment>"..."` interpolated string starting at `bang_idx` (`source[bang_idx] == '!'`)."""
    q_idx = _scan_ws_and_comments_prescan(source, bang_idx + 1)
    if q_idx < len(source) and source[q_idx] == chr(34):
        return _consume_interpolated_quote(source, q_idx)
    return min(len(source), bang_idx + 1)


def _consume_interpolated_string(source: str, start: int) -> int:
    """Consume `<ident>!<ws/comment>"..."` or `!<ws/comment>"..."` from `start`."""
    n = len(source)
    k = start
    while k < n and source[k] != "!":
        k += 1
    if k < n and source[k] == "!":
        q_idx = _scan_ws_and_comments_prescan(source, k + 1)
        if q_idx < n and source[q_idx] == chr(34):
            return _consume_interpolated_quote(source, q_idx)
    return min(n, start + 1)


def _strip_for_static_prescan_branch(
    source: str,
    *,
    allowed_custom_bangs: Optional[frozenset[str]] = None,
) -> Tuple[str, str, List[str], bool]:
    """Return (no_comments_keep_interp, code_only, discovered_custom_bangs, is_unterminated) preserving exact offsets."""
    n = len(source)
    keep_interp: List[str] = []
    code_only: List[str] = []
    i = 0
    just_closed_char = False
    discovered_custom_bangs: List[str] = []
    unterm_sink: List[bool] = []

    def _emit_blank(text: str, target: List[str]) -> None:
        for ch in text:
            target.append("\n" if ch == "\n" else " ")

    while i < n:
        prev_closed_char = just_closed_char
        just_closed_char = False
        ch = source[i]
        if ch == "\u00ab":
            start = i
            i += 1
            while i < n and source[i] != "\u00bb" and source[i] != "\u00ab":
                i += 1
            if i < n and source[i] == "\u00bb":
                i += 1
            seg = source[start:i]
            keep_interp.append(seg)
            code_only.append(seg)
            continue

        if ch == "-" and i + 1 < n and source[i + 1] == "-":
            start = i
            i += 2
            while i < n and source[i] != "\n":
                i += 1
            seg = source[start:i]
            _emit_blank(seg, keep_interp)
            _emit_blank(seg, code_only)
            continue

        if ch == "/" and i + 1 < n and source[i + 1] == "-":
            start = i
            depth = 1
            i += 2
            while i < n and depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "-":
                    depth += 1
                    i += 2
                elif source[i] == "-" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth > 0:
                unterm_sink.append(True)
            seg = source[start:i]
            _emit_blank(seg, keep_interp)
            _emit_blank(seg, code_only)
            continue

        prev_ch = source[i - 1] if i > 0 else " "
        if ch == "r" and not (prev_ch.isalnum() or prev_ch in "_'.!\u00bb"):
            j = i + 1
            while j < n and source[j] == "#":
                j += 1
            if j < n and source[j] == '"':
                hashes = j - (i + 1)
                closing = '"' + ("#" * hashes)
                end_pos = source.find(closing, j + 1)
                if end_pos == -1:
                    unterm_sink.append(True)
                end_idx = (end_pos + len(closing)) if end_pos != -1 else n
                seg = source[i:end_idx]
                _emit_blank(seg, keep_interp)
                _emit_blank(seg, code_only)
                i = end_idx
                continue

        if (ch.isalpha() or ch == "_") and not (prev_ch.isalnum() or prev_ch in "_'.\u00bb"):
            k = i
            while k < n and (source[k].isalnum() or source[k] in "_'"):
                k += 1
            ident_tok = source[i:k]
            if (
                k < n
                and source[k] == "!"
                and ident_tok not in _PLAIN_TERM_BANG_MACROS
            ):
                is_builtin_b = ident_tok in _BUILTIN_INTERP_PREFIXES
                q_idx = _scan_ws_and_comments_prescan(source, k + 1)
                if q_idx < n and source[q_idx] == '"':
                    if not is_builtin_b and ident_tok not in discovered_custom_bangs:
                        discovered_custom_bangs.append(ident_tok)
                    if is_builtin_b or allowed_custom_bangs is None or (ident_tok in allowed_custom_bangs):
                        end_interp = _consume_interpolated_quote(
                            source,
                            q_idx,
                            allowed_custom_bangs=allowed_custom_bangs,
                            discovered_custom_bangs=discovered_custom_bangs,
                            unterm_sink=unterm_sink,
                        )
                        keep_interp.append(source[i : k + 1])
                        _emit_blank(source[k + 1 : q_idx], keep_interp)
                        keep_interp.append(source[q_idx:end_interp])
                        _emit_blank(source[i:end_interp], code_only)
                        i = end_interp
                        continue
            if ident_tok in ("dbg_trace", "throwError", "throwErrorAt"):
                q_idx = _scan_ws_and_comments_prescan(source, k)
                if q_idx < n and source[q_idx] == '"':
                    end_interp = _consume_interpolated_quote(
                        source,
                        q_idx,
                        allowed_custom_bangs=allowed_custom_bangs,
                        discovered_custom_bangs=discovered_custom_bangs,
                        unterm_sink=unterm_sink,
                    )
                    keep_interp.append(source[i:k])
                    _emit_blank(source[k:q_idx], keep_interp)
                    keep_interp.append(source[q_idx:end_interp])
                    code_only.append(source[i:k])
                    _emit_blank(source[k:end_interp], code_only)
                    i = end_interp
                    continue

        if ch == "!" and (prev_ch == "\u00bb" or not (prev_ch.isalnum() or prev_ch in "_'.")):
            b_key = ""
            if prev_ch == "\u00bb":
                g_open = source.rfind("\u00ab", 0, i)
                b_key = source[g_open:i] if g_open != -1 else "\u00ab\u00bb"
            q_idx = _scan_ws_and_comments_prescan(source, i + 1)
            if q_idx < n and source[q_idx] == '"':
                if b_key not in discovered_custom_bangs:
                    discovered_custom_bangs.append(b_key)
                if allowed_custom_bangs is None or (b_key in allowed_custom_bangs):
                    end_interp = _consume_interpolated_quote(
                        source,
                        q_idx,
                        allowed_custom_bangs=allowed_custom_bangs,
                        discovered_custom_bangs=discovered_custom_bangs,
                        unterm_sink=unterm_sink,
                    )
                    keep_interp.append("!")
                    _emit_blank(source[i + 1 : q_idx], keep_interp)
                    keep_interp.append(source[q_idx:end_interp])
                    _emit_blank(source[i:end_interp], code_only)
                    i = end_interp
                    continue

        if ch == "'" and _is_char_lit_eligible(source, i, prev_closed_char):
            m_char = _LEAN_CHAR_LIT_RE.match(source, i)
            if m_char is not None:
                seg = m_char.group(0)
                _emit_blank(seg, keep_interp)
                _emit_blank(seg, code_only)
                i = m_char.end()
                just_closed_char = True
                continue

        if ch == '"':
            start = i
            i += 1
            closed_q = False
            while i < n:
                if source[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if source[i] == '"':
                    i += 1
                    closed_q = True
                    break
                i += 1
            if not closed_q:
                unterm_sink.append(True)
            seg = source[start:i]
            _emit_blank(seg, keep_interp)
            _emit_blank(seg, code_only)
            continue

        keep_interp.append(ch)
        code_only.append(ch)
        i += 1

    return "".join(keep_interp), "".join(code_only), discovered_custom_bangs, bool(unterm_sink)


def _join_prescan_streams(streams: Sequence[str]) -> str:
    if not streams:
        return ""
    if len(streams) == 1:
        return streams[0]
    acc = list(streams[0])
    for st in streams[1:]:
        for idx, ch in enumerate(st):
            if acc[idx] == " " and ch != " ":
                acc[idx] = ch
    return "".join(acc)


_PRESCAN_STANDALONE_BANG_SURFACE_RE = re.compile(
    r"(?<![.\w'])(?:import|macro|syntax|elab|notation|prefix|macro_rules|elab_rules)(?![\w'])"
)


def _strip_for_static_prescan_with_meta(source: str) -> Tuple[str, str, bool, List[str]]:
    """Fixed-Point Valid-Branch Power-Set Galois Join returning (keep_interp, code_only, overflow, names)."""
    ki_plain, co_plain, disc, unterm_plain = _strip_for_static_prescan_branch(source, allowed_custom_bangs=frozenset())
    allow_standalone_bang = bool(_PRESCAN_STANDALONE_BANG_SURFACE_RE.search(co_plain))
    pending_empty = ("" in disc) and not allow_standalone_bang
    discovered: List[str] = [nm for nm in disc if (nm != "" or allow_standalone_bang)]
    discovered_set = set(discovered)
    if not discovered:
        return ki_plain, co_plain, False, []
    cache: Dict[frozenset[str], Tuple[str, str, bool]] = {frozenset(): (ki_plain, co_plain, unterm_plain)}
    if len(discovered) > _MAX_POWERSET_PRESCAN_BANGS:
        ki_all, co_all, _, unterm_all = _strip_for_static_prescan_branch(source, allowed_custom_bangs=None)
        cache[frozenset(discovered)] = (ki_all, co_all, unterm_all)
    else:
        changed = True
        while changed and len(discovered) <= _MAX_POWERSET_PRESCAN_BANGS:
            changed = False
            snap = tuple(discovered)
            m = len(snap)
            for mask in range(1 << m):
                subset = frozenset(snap[b] for b in range(m) if (mask & (1 << b)))
                if subset in cache:
                    continue
                ki_b, co_b, disc_b, unterm_b = _strip_for_static_prescan_branch(source, allowed_custom_bangs=subset)
                cache[subset] = (ki_b, co_b, unterm_b)
                if not allow_standalone_bang and _PRESCAN_STANDALONE_BANG_SURFACE_RE.search(co_b):
                    allow_standalone_bang = True
                    if pending_empty and "" not in discovered_set:
                        discovered_set.add("")
                        discovered.append("")
                        changed = True
                for nm in disc_b:
                    if nm == "" and not allow_standalone_bang:
                        pending_empty = True
                        continue
                    if nm not in discovered_set:
                        discovered_set.add(nm)
                        discovered.append(nm)
                        changed = True
                if len(discovered) > _MAX_POWERSET_PRESCAN_BANGS:
                    break
    vals = list(cache.values())
    valid_vals = [v for v in vals if not v[2]]
    active_vals = valid_vals if valid_vals else vals
    overflow = len(discovered_set) > _MAX_POWERSET_PRESCAN_BANGS
    return _join_prescan_streams([v[0] for v in active_vals]), _join_prescan_streams([v[1] for v in active_vals]), overflow, sorted(discovered_set)


def _strip_for_static_prescan(source: str) -> Tuple[str, str]:
    ki, co, _, _ = _strip_for_static_prescan_with_meta(source)
    return ki, co


def static_prescan_lean_source(
    lean_source: str,
    *,
    mode: str = "reject",
    pure_math_mode: bool = False,
) -> Dict[str, Any]:
    """Run deterministic ZAEH/interpolation/option static pre-scan rules before Lean 4.36.0 compilation.

    mode='reject': fail-closed gate that blocks compilation on any finding.
    mode='warn': early-warning mode that records findings without blocking compilation.
    """
    if not isinstance(pure_math_mode, bool):
        raise ValueError(f"pure_math_mode must be a bool, got {pure_math_mode!r}")
    if mode not in ("reject", "warn"):
        raise ValueError(f"Unsupported static prescan mode: {mode!r}; expected 'reject' or 'warn'.")

    no_comments_keep_interp, code_only, custom_bang_overflow, custom_bang_names = _strip_for_static_prescan_with_meta(lean_source)
    raw_lines = lean_source.split("\n")
    surfaces = {
        "raw": lean_source,
        "no_comments_keep_interp": no_comments_keep_interp,
        "code_only": code_only,
    }

    findings: List[Dict[str, Any]] = []
    triggered_rules: List[str] = []
    severity = "error" if mode == "reject" else "warning"

    active_rules = (
        _COMPILED_PRESCAN_RULES + _COMPILED_PURE_MATH_RULES
        if pure_math_mode
        else _COMPILED_PRESCAN_RULES
    )
    norm_surfaces = {
        skey: _strip_lean_guillemets_with_map(stext)
        for skey, stext in surfaces.items()
    }
    seen_finding_keys: Set[Tuple[str, int, int]] = set()
    for rule_id, surface_key, regex, desc in active_rules:
        scan_keys: Tuple[str, ...] = (
            ("raw", "code_only")
            if (pure_math_mode and surface_key == "raw")
            else (surface_key,)
        )
        for skey in scan_keys:
            target_text, idx_map = norm_surfaces[skey]
            for match in regex.finditer(target_text):
                src_offset = idx_map[match.start()] if idx_map is not None else match.start()
                line_no, col_no = _offset_to_line_col(lean_source, src_offset)
                fkey = (rule_id, line_no, col_no)
                if fkey in seen_finding_keys:
                    continue
                seen_finding_keys.add(fkey)
                snippet = (raw_lines[line_no - 1].strip() if 1 <= line_no <= len(raw_lines) else "")[:200]
                findings.append(
                    {
                        "rule_id": rule_id,
                        "code": f"PG-PRESCAN-{rule_id}",
                        "line": line_no,
                        "col": col_no,
                        "severity": severity,
                        "message": desc,
                        "snippet": snippet.replace(chr(36), "USD_"),
                    }
                )
                if rule_id not in triggered_rules:
                    triggered_rules.append(rule_id)

    code_norm_text, code_idx_map = norm_surfaces["code_only"]
    prio_desc = "High-priority instance or syntax override can shadow standard Lean/Mathlib semantics."
    for extra_off in _find_extra_priority_high_offsets(code_norm_text):
        src_offset = code_idx_map[extra_off] if code_idx_map is not None else extra_off
        line_no, col_no = _offset_to_line_col(lean_source, src_offset)
        fkey = ("PRIORITY_HIGH_OVERRIDE", line_no, col_no)
        if fkey in seen_finding_keys:
            continue
        seen_finding_keys.add(fkey)
        snippet = (raw_lines[line_no - 1].strip() if 1 <= line_no <= len(raw_lines) else "")[:200]
        findings.append(
            {
                "rule_id": "PRIORITY_HIGH_OVERRIDE",
                "code": "PG-PRESCAN-PRIORITY_HIGH_OVERRIDE",
                "line": line_no,
                "col": col_no,
                "severity": severity,
                "message": prio_desc,
                "snippet": snippet.replace(chr(36), "USD_"),
            }
        )
        if "PRIORITY_HIGH_OVERRIDE" not in triggered_rules:
            triggered_rules.append("PRIORITY_HIGH_OVERRIDE")

    if custom_bang_overflow:
        ovf_rule = "AMBIGUOUS_CUSTOM_BANG_MACRO_SPACE"
        findings.append(
            {
                "rule_id": ovf_rule,
                "code": f"PG-PRESCAN-{ovf_rule}",
                "line": 1,
                "col": 1,
                "severity": severity,
                "message": f"Too many distinct custom bang-quote prefixes ({len(custom_bang_names)}) for bounded power-set Galois prescan.",
                "snippet": "",
            }
        )
        if ovf_rule not in triggered_rules:
            triggered_rules.append(ovf_rule)

    findings.sort(key=lambda item: (item["line"], item["col"], item["rule_id"]))
    passed = len(findings) == 0
    if passed:
        verdict = "ACCEPT"
        primary_code = "STATIC_PRESCAN_PASS"
    elif mode == "warn":
        verdict = "WARN"
        primary_code = findings[0]["code"]
    else:
        verdict = "REJECT"
        primary_code = findings[0]["code"]

    violations = [f"PG-PRESCAN-{rid}" for rid in triggered_rules]
    return {
        "gate": "ProofGate.StaticPrescanGate",
        "mode": mode,
        "pure_math_mode": pure_math_mode,
        "verdict": verdict,
        "compile_blocked": (not passed) and (mode == "reject"),
        "passed": passed,
        "primary_code": primary_code,
        "triggered_rules": triggered_rules,
        "violations": violations,
        "findings": findings,
    }


def run_meta_auditor_precompile_gate(
    lean_path: pathlib.Path,
    *,
    prescan_mode: str = "reject",
    fresh: bool = False,
    require_toolchain: bool = False,
    timeout_sec: Optional[int] = None,
    trust_level: int = 0,
    warning_as_error: bool = True,
    python_companion_source: str = "",
    pure_math_mode: bool = False,
) -> Dict[str, Any]:
    """Execute ProofGate meta-auditor static pre-scan gate BEFORE Lean 4.36.0 compilation.

    Pipeline order:
      1. Static pre-scan (INTERP_S_BANG, INTERP_F_BANG, DOUBLE_BRACE_ESCAPE,
         LOCAL_SYNTAX_OVERRIDE, PRIORITY_HIGH_OVERRIDE, WAE_FALSE_OVERRIDE,
         WARN_SORRY_FALSE, PROOF_AS_SORRY, GUARD_MSGS_DROP).
         In 'reject' mode, any violation halts immediately without invoking Lean 4.36.0.
      2. Meta-Auditor v2.1 static checks (MV21-D1..D6).
         Any violation halts before invoking Lean 4.36.0.
      3. Lean 4.36.0 --trust=0 compilation + C++ leanchecker replay (`replay_lean_kernel`).
    """
    if not isinstance(pure_math_mode, bool):
        raise ValueError(f"pure_math_mode must be a bool, got {pure_math_mode!r}")
    if prescan_mode not in ("reject", "warn"):
        raise ValueError(f"Unsupported prescan_mode: {prescan_mode!r}; expected 'reject' or 'warn'.")

    src_path = pathlib.Path(lean_path)
    if not src_path.is_file():
        return {
            "gate": "ProofGate.MetaAuditorPrecompileGate",
            "verdict": "REJECT",
            "pass": False,
            "primary_code": "REJECT_LEAN_SOURCE_NOT_FOUND",
            "stage_halted": "input_missing",
            "compilation_invoked": False,
            "violations": ["REJECT_LEAN_SOURCE_NOT_FOUND"],
            "early_warnings": [],
            "prescan": None,
            "meta_audit": None,
            "kernel_replay": None,
        }

    lean_source = src_path.read_text(encoding="utf-8")
    prescan = static_prescan_lean_source(lean_source, mode=prescan_mode, pure_math_mode=pure_math_mode)
    early_warnings = list(prescan["findings"]) if (prescan_mode == "warn" and not prescan["passed"]) else []

    if prescan["compile_blocked"]:
        return {
            "gate": "ProofGate.MetaAuditorPrecompileGate",
            "verdict": "REJECT",
            "pass": False,
            "primary_code": "REJECT_STATIC_PRESCAN",
            "stage_halted": "static_prescan",
            "compilation_invoked": False,
            "violations": list(prescan["violations"]),
            "early_warnings": early_warnings,
            "prescan": prescan,
            "meta_audit": None,
            "kernel_replay": None,
        }

    from .meta_auditor_v21_gate import audit_lean_source_v21

    meta_audit = audit_lean_source_v21(lean_source, python_companion_source)
    if not meta_audit["pass"]:
        mv_violations = [rv["ruleId"] for rv in meta_audit.get("rule_violations", [])]
        return {
            "gate": "ProofGate.MetaAuditorPrecompileGate",
            "verdict": "REJECT",
            "pass": False,
            "primary_code": str(meta_audit.get("primary_code") or "META_AUDITOR_V21_REJECT"),
            "stage_halted": "meta_auditor_v21",
            "compilation_invoked": False,
            "violations": mv_violations,
            "early_warnings": early_warnings,
            "prescan": prescan,
            "meta_audit": meta_audit,
            "kernel_replay": None,
        }

    from .leanchecker_bridge import replay_lean_kernel

    kr = replay_lean_kernel(
        src_path,
        fresh=fresh,
        require_toolchain=require_toolchain,
        timeout_sec=timeout_sec,
        trust_level=trust_level,
        warning_as_error=warning_as_error,
        static_prescan_mode="off",
    )
    kr_dict = kr.to_dict()
    compilation_invoked = kr.lean_rc is not None
    if kr.verdict == "ACCEPT":
        stage_halted: Optional[str] = None
    elif kr.verdict == "SKIPPED_NO_TOOLCHAIN":
        stage_halted = "toolchain_unavailable"
    else:
        stage_halted = "lean_compile_or_replay"

    return {
        "gate": "ProofGate.MetaAuditorPrecompileGate",
        "verdict": kr.verdict,
        "pass": kr.verdict == "ACCEPT",
        "primary_code": kr.primary_code,
        "stage_halted": stage_halted,
        "compilation_invoked": compilation_invoked,
        "violations": list(kr.violations),
        "early_warnings": early_warnings,
        "prescan": prescan,
        "meta_audit": meta_audit,
        "kernel_replay": kr_dict,
    }
