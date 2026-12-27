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
import unicodedata
from typing import Any, Dict, List, Optional, Set, Tuple

STATIC_PRESCAN_RULES: Tuple[Tuple[str, str, str, str], ...] = (
    (
        "INTERP_S_BANG",
        "no_comments_keep_interp",
        r"(?:(?:(?<![\w'\u00bb.\u2070-\u209f\u00b2\u00b3\u00b9\u0300-\u036f])(?!f!\s*"
        + chr(34)
        + r")(?:(?:\u00ab[^\u00bb]*\u00bb|[\w'?\u2070-\u209f\u00b2\u00b3\u00b9\u0300-\u036f]+)"
        + r"(?:\.(?:\u00ab[^\u00bb]*\u00bb|[\w'?\u2070-\u209f\u00b2\u00b3\u00b9\u0300-\u036f]+))*)?!\s*)"
        + r"|(?<![\w'])[.#%&*+\-/:<=>?@^|~!]+"
        + r"!\s*|(?<![\w'\u00bb])!\s*)"
        + chr(34),
        "Interpolated string literal (s!/m!/println!/custom!) can smuggle tactic/sorry splices past naive lexers.",
    ),
    (
        "INTERP_F_BANG",
        "no_comments_keep_interp",
        r"(?<![\w'\u00bb.\u2070-\u209f\u00b2\u00b3\u00b9\u0300-\u036f])f!\s*" + chr(34),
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


_LEAN_CHAR_LIT_RE: re.Pattern[str] = re.compile(r"'(?:\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|u\{[0-9A-Fa-f]{1,6}\}|.)|[^\\'\r])'")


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


_BUILTIN_INTERP_PREFIXES: Tuple[str, ...] = ("s", "m", "f", "println", "reportDbgIssue")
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
    # Stack frames: [mode, recent_tokens]
    stack: List[List[Any]] = [["INTERP_TEXT", []]]
    interp_depth = 1
    i = quote_idx + 1
    just_closed_char = False
    after_trivia = True
    while i < n and stack:
        top = stack[-1]
        mode = top[0]
        if mode == "INTERP_TEXT":
            just_closed_char = False
            c = source[i]
            if c == chr(92) and i + 1 < n:
                i += 2
                continue
            if c == "{":
                top[0] = "INTERP_CODE"
                top[1] = []
                after_trivia = True
                i += 1
                continue
            if c == chr(34):
                stack.pop()
                interp_depth -= 1
                if stack:
                    stack[-1][1].append("<interp>")
                after_trivia = False
                i += 1
                continue
            i += 1
            continue

        prev_closed_char = just_closed_char
        just_closed_char = False
        recent: List[str] = top[1]
        c = source[i]

        if c == "}" and mode == "INTERP_CODE":
            top[0] = "INTERP_TEXT"
            top[1] = []
            i += 1
            continue
        if c == ")" and mode == "PAREN":
            stack.pop()
            stack[-1][1].append("<parens>")
            after_trivia = False
            i += 1
            continue
        if c == "]" and mode == "BRACKET":
            stack.pop()
            stack[-1][1].append("<brackets>")
            after_trivia = False
            i += 1
            continue
        if c == "}" and mode == "BRACE":
            stack.pop()
            stack[-1][1].append("<braces>")
            after_trivia = False
            i += 1
            continue
        if c.isspace():
            after_trivia = True
            i += 1
            continue
        if c in ";,":
            recent.clear()
            after_trivia = True
            i += 1
            continue
        if c == "(":
            stack.append(["PAREN", []])
            after_trivia = True
            i += 1
            continue
        if c == "[":
            stack.append(["BRACKET", []])
            after_trivia = True
            i += 1
            continue
        if c == "{":
            stack.append(["BRACE", []])
            after_trivia = True
            i += 1
            continue
        if c == "-" and i + 1 < n and source[i + 1] == "-":
            i += 2
            while i < n and source[i] != chr(10):
                i += 1
            after_trivia = True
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
            if c_depth > 0 and unterm_sink is not None:
                unterm_sink.append(True)
            after_trivia = True
            continue
        prev_ch = source[i - 1] if i > 0 else " "
        if c == "r" and not (_is_lean_id_rest(prev_ch) or prev_ch in (".", chr(187))):
            rj = i + 1
            while rj < n and source[rj] == "#":
                rj += 1
            if rj < n and source[rj] == chr(34):
                r_hashes = rj - (i + 1)
                r_close = chr(34) + ("#" * r_hashes)
                r_end = source.find(r_close, rj + 1)
                if r_end == -1 and unterm_sink is not None:
                    unterm_sink.append(True)
                recent.append("<str>")
                after_trivia = False
                i = (r_end + len(r_close)) if r_end != -1 else n
                continue
        if _is_lean_id_first(c) or c == chr(171):
            start_id = i
            if c == chr(171):
                i += 1
                while i < n and source[i] != chr(187):
                    i += 1
                if i < n and source[i] == chr(187):
                    i += 1
                elif unterm_sink is not None:
                    unterm_sink.append(True)
                if i < n and source[i] == "!":
                    i += 1
            else:
                i += 1
            while i < n:
                if _is_lean_id_rest(source[i]):
                    i += 1
                elif source[i] == "." and i + 1 < n and (_is_lean_id_first(source[i + 1]) or source[i + 1] == chr(171)):
                    i += 1
                    if source[i] == chr(171):
                        i += 1
                        while i < n and source[i] != chr(187):
                            i += 1
                        if i < n and source[i] == chr(187):
                            i += 1
                        elif unterm_sink is not None:
                            unterm_sink.append(True)
                        if i < n and source[i] == "!":
                            i += 1
                else:
                    break
            ident_tok = source[start_id:i]
            if ident_tok.endswith("!"):
                b_pref = ("." + ident_tok[:-1]) if prev_ch == "." else ident_tok[:-1]
                if b_pref not in _PLAIN_TERM_BANG_MACROS:
                    q_idx = _scan_ws_and_comments_prescan(source, i)
                    if q_idx < n and source[q_idx] == chr(34):
                        is_builtin_b = b_pref in _BUILTIN_INTERP_PREFIXES
                        if not is_builtin_b and discovered_custom_bangs is not None and b_pref not in discovered_custom_bangs:
                            discovered_custom_bangs.append(b_pref)
                        if is_builtin_b or allowed_custom_bangs is None or (b_pref in allowed_custom_bangs):
                            if interp_depth >= 256:
                                if unterm_sink is not None:
                                    unterm_sink.append(True)
                                return n
                            stack.append(["INTERP_TEXT", []])
                            interp_depth += 1
                            i = q_idx + 1
                            continue
            recent.append(ident_tok)
            after_trivia = False
            continue
        if c == "!":
            q_idx = _scan_ws_and_comments_prescan(source, i + 1)
            if q_idx < n and source[q_idx] == chr(34):
                if discovered_custom_bangs is not None and "" not in discovered_custom_bangs:
                    discovered_custom_bangs.append("")
                if allowed_custom_bangs is None or ("" in allowed_custom_bangs):
                    if interp_depth >= 256:
                        if unterm_sink is not None:
                            unterm_sink.append(True)
                        return n
                    stack.append(["INTERP_TEXT", []])
                    interp_depth += 1
                    i = q_idx + 1
                    continue
            recent.append("!")
            after_trivia = False
            i += 1
            continue
        if c == chr(39) and _is_char_lit_eligible(source, i, prev_closed_char):
            m_inner_char = _LEAN_CHAR_LIT_RE.match(source, i)
            if m_inner_char is not None:
                recent.append("<char>")
                after_trivia = False
                i = m_inner_char.end()
                just_closed_char = True
                continue
        if c == chr(34):
            if _is_bare_interp_context(recent):
                if interp_depth >= 256:
                    if unterm_sink is not None:
                        unterm_sink.append(True)
                    return n
                stack.append(["INTERP_TEXT", []])
                interp_depth += 1
                i += 1
                continue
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
            recent.append("<str>")
            after_trivia = False
            continue
        if "0" <= c <= "9":
            s_num = i
            i += 1
            while i < n and (source[i].isalnum() or source[i] == "_"):
                i += 1
            recent.append(source[s_num:i])
            after_trivia = False
            continue
        recent.append("<lead_dot>" if (c == "." and after_trivia) else c)
        after_trivia = False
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


def _is_lean_id_first(ch: str) -> bool:
    if ch == "_":
        return True
    if "a" <= ch <= "z" or "A" <= ch <= "Z":
        return True
    if ord(ch) < 128 or ch in (chr(171), chr(187)):
        return False
    return unicodedata.category(ch) in ("Lu", "Ll", "Lt", "Lm", "Lo", "Nl")


def _is_lean_id_rest(ch: str) -> bool:
    if _is_lean_id_first(ch):
        return True
    if "0" <= ch <= "9" or ch in "'!?":
        return True
    if ord(ch) >= 128:
        if "\u2070" <= ch <= "\u209f" or ch in ("\u00b2", "\u00b3", "\u00b9"):
            return True
        if unicodedata.category(ch) in ("Mn", "Mc", "Nd", "No"):
            return True
    return False


_BARE_INTERP_KEYWORDS: frozenset[str] = frozenset(
    {
        "dbg_trace",
        "throwError",
        "throwErrorAt",
        "throwNamedError",
        "throwNamedErrorAt",
        "logNamedError",
        "logNamedErrorAt",
        "logNamedWarning",
        "logNamedWarningAt",
        "trace",
        "trace_goal",
    }
)


def _is_prescan_arg_ident_tok(tok: str) -> bool:
    if not tok or tok in _BARE_INTERP_KEYWORDS:
        return False
    c0 = tok[0]
    if c0 in "<\"'0123456789;,()[]{}":
        return False
    return _is_lean_id_first(c0) or c0 == chr(171)


def _is_prescan_projectable_tok(tok: str) -> bool:
    return (
        tok in ("<parens>", "<braces>", "<brackets>", "\u27e9", "!")
        or _is_prescan_arg_ident_tok(tok)
        or (bool(tok) and tok[0].isdigit())
    )


def _consume_one_arg_back_prescan(recent: List[str], end_idx: int) -> Optional[int]:
    """Walk backward over one atomic + postfix Lean term/name argument in `recent[:end_idx]`."""
    p = end_idx
    while p > 0:
        if recent[p - 1] == "!" and p >= 2 and recent[p - 2] in ("<brackets>", "<parens>"):
            p -= 1
            continue
        if (
            recent[p - 1] == "<brackets>"
            and p >= 2
            and (
                recent[p - 2] in ("<parens>", "<braces>", "<brackets>", "\u27e9")
                or _is_prescan_arg_ident_tok(recent[p - 2])
            )
        ):
            p -= 1
            continue
        if (
            p >= 3
            and recent[p - 2] == "."
            and _is_prescan_projectable_tok(recent[p - 3])
            and (_is_prescan_arg_ident_tok(recent[p - 1]) or (bool(recent[p - 1]) and recent[p - 1][0].isdigit()))
        ):
            p -= 2
            continue
        break
    if p <= 0:
        return None
    tok = recent[p - 1]
    if tok in ("<parens>", "<braces>", "<brackets>"):
        p -= 1
        if p >= 1 and recent[p - 1] == "#":
            p -= 1
        return p
    if tok == "\u27e9":
        ang_depth = 1
        p -= 1
        while p > 0 and ang_depth > 0:
            if recent[p - 1] == "\u27e9":
                ang_depth += 1
            elif recent[p - 1] == "\u27e8":
                ang_depth -= 1
            p -= 1
        return p if ang_depth == 0 else None
    if _is_prescan_arg_ident_tok(tok):
        p -= 1
        while p >= 1 and recent[p - 1] in ("`", "<lead_dot>"):
            p -= 1
        return p
    if tok in ("<str>", "<char>", "<interp>") or (bool(tok) and tok[0].isdigit()):
        return p - 1
    return None


def _is_bare_interp_context(recent: List[str]) -> bool:
    if not recent:
        return False
    if recent[-1] in ("dbg_trace", "throwError"):
        return not (len(recent) >= 2 and recent[-2] == ".")
    if len(recent) >= 2 and recent[-2] in ("trace", "trace_goal") and recent[-1] == "<brackets>":
        return not (len(recent) >= 3 and recent[-3] == ".")
    p1 = _consume_one_arg_back_prescan(recent, len(recent))
    if p1 is not None and p1 >= 1:
        kw1 = recent[p1 - 1]
        if kw1 in ("throwErrorAt", "throwNamedError", "logNamedError", "logNamedWarning"):
            if not (p1 >= 2 and recent[p1 - 2] == "."):
                return True
        p2 = _consume_one_arg_back_prescan(recent, p1)
        if p2 is not None and p2 >= 1 and recent[p2 - 1] in (
            "throwNamedErrorAt",
            "logNamedErrorAt",
            "logNamedWarningAt",
        ):
            if not (p2 >= 2 and recent[p2 - 2] == "."):
                return True
    return False


def _mask_guillemet_keep_interp(seg: str) -> str:
    """Mask quotes and braces inside guillemet identifiers in keep_interp while preserving exact offsets."""
    out: List[str] = []
    in_g = False
    for ch in seg:
        if ch == chr(171):
            in_g = True
            out.append(ch)
        elif ch == chr(187):
            in_g = False
            out.append(ch)
        elif in_g and ch in (chr(34), "{", "}"):
            out.append("_")
        else:
            out.append(ch)
    return "".join(out)


def _strip_for_static_prescan_branch(
    source: str,
    *,
    allowed_custom_bangs: Optional[frozenset[str]] = None,
) -> Tuple[str, str, List[str], bool]:
    """7-mode iterative stack Galois branch lexer exposing `{ ... }` active Lean splices in `code_only`."""
    n = len(source)
    keep_interp: List[str] = []
    code_only: List[str] = []
    discovered_custom_bangs: List[str] = []
    unterminated = False
    just_closed_char = False
    after_trivia = True
    i = 0

    def _emit_code(seg: str) -> None:
        keep_interp.append(seg)
        code_only.append(seg)

    def _emit_ident_code(seg: str) -> None:
        keep_interp.append(_mask_guillemet_keep_interp(seg) if chr(171) in seg else seg)
        code_only.append(seg)

    def _emit_blank(seg: str) -> None:
        for c in seg:
            b = "\n" if c == "\n" else " "
            keep_interp.append(b)
            code_only.append(b)

    def _emit_interp_lit(seg: str) -> None:
        keep_interp.append(seg)
        for c in seg:
            code_only.append("\n" if c == "\n" else " ")

    # Stack frames: [mode, recent_tokens, lit_start]
    # Modes: "CODE", "PAREN", "BRACKET", "BRACE", "INTERP_TEXT", "INTERP_WAIT_RBRACE", "INTERP_CODE"
    stack: List[List[Any]] = [["CODE", [], 0]]

    while i < n:
        top = stack[-1]
        mode = top[0]

        if mode == "INTERP_TEXT":
            just_closed_char = False
            lit_start = top[2]
            while i < n:
                c = source[i]
                if c == "\\" and i + 1 < n:
                    i += 2
                    continue
                if c == "{":
                    _emit_interp_lit(source[lit_start : i + 1])
                    top[0] = "INTERP_WAIT_RBRACE"
                    stack.append(["INTERP_CODE", [], 0])
                    after_trivia = True
                    i += 1
                    break
                if c == '"':
                    i += 1
                    _emit_interp_lit(source[lit_start:i])
                    stack.pop()
                    stack[-1][1].append("<interp>")
                    after_trivia = False
                    break
                i += 1
            else:
                unterminated = True
                if lit_start < i:
                    _emit_interp_lit(source[lit_start:i])
                stack.pop()
            continue

        prev_closed_char = just_closed_char
        just_closed_char = False
        recent: List[str] = top[1]
        ch = source[i]

        if ch == "}" and mode == "INTERP_CODE":
            stack.pop()
            wait_frame = stack[-1]
            wait_frame[0] = "INTERP_TEXT"
            wait_frame[2] = i
            i += 1
            continue
        if ch == ")" and mode == "PAREN":
            _emit_code(")")
            stack.pop()
            stack[-1][1].append("<parens>")
            after_trivia = False
            i += 1
            continue
        if ch == "]" and mode == "BRACKET":
            _emit_code("]")
            stack.pop()
            stack[-1][1].append("<brackets>")
            after_trivia = False
            i += 1
            continue
        if ch == "}" and mode == "BRACE":
            _emit_code("}")
            stack.pop()
            stack[-1][1].append("<braces>")
            after_trivia = False
            i += 1
            continue

        if ch.isspace():
            _emit_code(ch)
            after_trivia = True
            i += 1
            continue

        if ch in ";,":
            _emit_code(ch)
            recent.clear()
            after_trivia = True
            i += 1
            continue

        if ch == "(":
            _emit_code("(")
            stack.append(["PAREN", [], 0])
            after_trivia = True
            i += 1
            continue
        if ch == "[":
            _emit_code("[")
            stack.append(["BRACKET", [], 0])
            after_trivia = True
            i += 1
            continue
        if ch == "{":
            _emit_code("{")
            stack.append(["BRACE", [], 0])
            after_trivia = True
            i += 1
            continue

        if ch == "-" and i + 1 < n and source[i + 1] == "-":
            start = i
            i += 2
            while i < n and source[i] != "\n":
                i += 1
            _emit_blank(source[start:i])
            after_trivia = True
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
                unterminated = True
            _emit_blank(source[start:i])
            after_trivia = True
            continue

        prev_ch = source[i - 1] if i > 0 else " "
        if ch == "r" and not (_is_lean_id_rest(prev_ch) or prev_ch in (".", chr(187))):
            j = i + 1
            while j < n and source[j] == "#":
                j += 1
            if j < n and source[j] == '"':
                hashes = j - (i + 1)
                closing = '"' + ("#" * hashes)
                end_pos = source.find(closing, j + 1)
                if end_pos == -1:
                    unterminated = True
                end_idx = (end_pos + len(closing)) if end_pos != -1 else n
                _emit_blank(source[i:end_idx])
                recent.append("<str>")
                after_trivia = False
                i = end_idx
                continue

        if _is_lean_id_first(ch) or ch == chr(171):
            start = i
            if ch == chr(171):
                i += 1
                while i < n and source[i] != chr(187):
                    i += 1
                if i < n and source[i] == chr(187):
                    i += 1
                else:
                    unterminated = True
                if i < n and source[i] == "!":
                    i += 1
            else:
                i += 1
            while i < n:
                if _is_lean_id_rest(source[i]):
                    i += 1
                elif source[i] == "." and i + 1 < n and (
                    _is_lean_id_first(source[i + 1]) or source[i + 1] == chr(171)
                ):
                    i += 1
                    if source[i] == chr(171):
                        i += 1
                        while i < n and source[i] != chr(187):
                            i += 1
                        if i < n and source[i] == chr(187):
                            i += 1
                        else:
                            unterminated = True
                        if i < n and source[i] == "!":
                            i += 1
                else:
                    break
            ident = source[start:i]
            _emit_ident_code(ident)
            if ident.endswith("!"):
                b_prefix = ("." + ident[:-1]) if prev_ch == "." else ident[:-1]
                if b_prefix in _PLAIN_TERM_BANG_MACROS:
                    recent.append(ident)
                    after_trivia = False
                    continue
                q_idx = _scan_ws_and_comments_prescan(source, i)
                if q_idx < n and source[q_idx] == '"':
                    is_builtin_b = b_prefix in _BUILTIN_INTERP_PREFIXES
                    if not is_builtin_b and b_prefix not in discovered_custom_bangs:
                        discovered_custom_bangs.append(b_prefix)
                    if is_builtin_b or allowed_custom_bangs is None or (b_prefix in allowed_custom_bangs):
                        _emit_blank(source[i:q_idx])
                        stack.append(["INTERP_TEXT", [], q_idx])
                        i = q_idx + 1
                        continue
            recent.append(ident)
            after_trivia = False
            continue

        if ch == "!":
            _emit_code("!")
            q_idx = _scan_ws_and_comments_prescan(source, i + 1)
            if not prev_closed_char and q_idx < n and source[q_idx] == '"':
                b_key = _extract_preceding_bang_prefix_prescan(source, i)
                if b_key not in _PLAIN_TERM_BANG_MACROS:
                    is_b_in = b_key in _BUILTIN_INTERP_PREFIXES
                    if not is_b_in and b_key not in discovered_custom_bangs:
                        discovered_custom_bangs.append(b_key)
                    if is_b_in or allowed_custom_bangs is None or (b_key in allowed_custom_bangs):
                        _emit_blank(source[i + 1 : q_idx])
                        stack.append(["INTERP_TEXT", [], q_idx])
                        i = q_idx + 1
                        continue
            recent.append("!")
            after_trivia = False
            i += 1
            continue

        if ch == "'" and _is_char_lit_eligible(source, i, prev_closed_char):
            m_char = _LEAN_CHAR_LIT_RE.match(source, i)
            if m_char is not None:
                _emit_blank(m_char.group(0))
                recent.append("<char>")
                after_trivia = False
                i = m_char.end()
                just_closed_char = True
                continue

        if ch == '"':
            if _is_bare_interp_context(recent):
                stack.append(["INTERP_TEXT", [], i])
                i += 1
                continue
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
                unterminated = True
            _emit_blank(source[start:i])
            recent.append("<str>")
            after_trivia = False
            continue

        if "0" <= ch <= "9":
            start = i
            i += 1
            while i < n and (source[i].isalnum() or source[i] == "_"):
                i += 1
            num = source[start:i]
            _emit_code(num)
            recent.append(num)
            after_trivia = False
            continue

        _emit_code(ch)
        recent.append("<lead_dot>" if (ch == "." and after_trivia) else ch)
        after_trivia = False
        i += 1

    while stack:
        top_f = stack.pop()
        if top_f[0] in ("INTERP_TEXT", "INTERP_WAIT_RBRACE", "INTERP_CODE"):
            unterminated = True
        if top_f[0] == "INTERP_TEXT" and top_f[2] < n:
            _emit_interp_lit(source[top_f[2] : n])

    return "".join(keep_interp), "".join(code_only), discovered_custom_bangs, unterminated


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


_PRESCAN_OP_BANG_CHARS: frozenset[str] = frozenset("!#%&*+-./:<=>?@^|~" + chr(36))
_PRESCAN_IMPORT_RE = re.compile(r"(?<![.\w'])import(?![\w'])")
_PRESCAN_MACRO_KW_RE = re.compile(
    r"(?<![.\w'])(?:macro|syntax|elab|notation|prefix|infix[lr]?|postfix|macro_rules|elab_rules)(?![\w'])"
)
_PRESCAN_STANDALONE_BANG_SURFACE_RE = re.compile(
    r"(?<![.\w'])(?:import|macro|syntax|elab|notation|prefix|infix[lr]?|postfix|macro_rules|elab_rules)(?![\w'])"
)


def _extract_preceding_bang_prefix_prescan(source: str, bang_idx: int) -> str:
    p = bang_idx - 1
    saw_ident_or_guil = False
    saw_op = False
    while p >= 0:
        c = source[p]
        if c == chr(187) and not saw_op:
            g_open = source.rfind(chr(171), 0, p)
            if g_open == -1:
                break
            saw_ident_or_guil = True
            p = g_open - 1
            continue
        if not saw_op and (_is_lean_id_rest(c) or c == "."):
            saw_ident_or_guil = True
            p -= 1
            continue
        if not saw_ident_or_guil and c in _PRESCAN_OP_BANG_CHARS:
            saw_op = True
            p -= 1
            continue
        break
    return source[p + 1 : bang_idx]


def _is_pure_op_bang_prescan(b_key: str) -> bool:
    return (b_key == "") or all(c in _PRESCAN_OP_BANG_CHARS for c in b_key)


def _has_op_bang_surface_prescan(op_key: str, raw_source: str, code_only: str) -> bool:
    if _PRESCAN_IMPORT_RE.search(code_only):
        return True
    if not _PRESCAN_MACRO_KW_RE.search(code_only):
        return False
    return bool(re.search(rf'"\s*{re.escape(op_key)}!\s*"', raw_source))


def _strip_for_static_prescan_with_meta(source: str) -> Tuple[str, str, bool, List[str]]:
    """Fixed-Point Valid-Branch Power-Set Galois Join (V5.1 Total Bang-Prefix Partition)."""
    ki_plain, co_plain, disc, unterm_plain = _strip_for_static_prescan_branch(source, allowed_custom_bangs=frozenset())
    pending_ops: Set[str] = set()
    discovered: List[str] = []
    discovered_set: Set[str] = set()
    for nm in disc:
        if _is_pure_op_bang_prescan(nm):
            if _has_op_bang_surface_prescan(nm, source, co_plain):
                if nm not in discovered_set:
                    discovered_set.add(nm)
                    discovered.append(nm)
            else:
                pending_ops.add(nm)
        elif nm not in discovered_set:
            discovered_set.add(nm)
            discovered.append(nm)
    if not discovered:
        return ki_plain, co_plain, False, []
    cache: Dict[frozenset[str], Tuple[str, str, bool]] = {frozenset(): (ki_plain, co_plain, unterm_plain)}
    overflow = len(discovered) > _MAX_POWERSET_PRESCAN_BANGS
    if overflow:
        ki_all, co_all, _, unterm_all = _strip_for_static_prescan_branch(source, allowed_custom_bangs=None)
        cache[frozenset(discovered)] = (ki_all, co_all, unterm_all)
    else:
        changed = True
        while changed and not overflow:
            changed = False
            snap = tuple(discovered)
            m = len(snap)
            for mask in range(1 << m):
                subset = frozenset(snap[b] for b in range(m) if (mask & (1 << b)))
                if subset in cache:
                    continue
                ki_b, co_b, disc_b, unterm_b = _strip_for_static_prescan_branch(source, allowed_custom_bangs=subset)
                cache[subset] = (ki_b, co_b, unterm_b)
                for pop in list(pending_ops):
                    if pop not in discovered_set and _has_op_bang_surface_prescan(pop, source, co_b):
                        discovered_set.add(pop)
                        discovered.append(pop)
                        pending_ops.discard(pop)
                        changed = True
                for nm in disc_b:
                    if _is_pure_op_bang_prescan(nm):
                        if not _has_op_bang_surface_prescan(nm, source, co_b):
                            pending_ops.add(nm)
                            continue
                    if nm not in discovered_set:
                        discovered_set.add(nm)
                        discovered.append(nm)
                        changed = True
                if len(discovered) > _MAX_POWERSET_PRESCAN_BANGS:
                    overflow = True
                    break
        if overflow:
            ki_all, co_all, _, unterm_all = _strip_for_static_prescan_branch(source, allowed_custom_bangs=None)
            cache[frozenset(discovered)] = (ki_all, co_all, unterm_all)
    vals = list(cache.values())
    valid_vals = [v for v in vals if not v[2]]
    active_vals = valid_vals if valid_vals else vals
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
    nl_offsets = [m.start() for m in re.finditer("\n", lean_source)]

    def _fast_line_col(offset: int) -> Tuple[int, int]:
        lo, hi = 0, len(nl_offsets)
        while lo < hi:
            mid = (lo + hi) >> 1
            if nl_offsets[mid] < offset:
                lo = mid + 1
            else:
                hi = mid
        col = (offset - nl_offsets[lo - 1]) if lo > 0 else (offset + 1)
        return lo + 1, col

    norm_surfaces: Dict[str, Tuple[str, Optional[List[int]]]] = {
        "no_comments_keep_interp": (no_comments_keep_interp, None),
        "code_only": _strip_lean_guillemets_with_map(code_only),
    }
    if pure_math_mode:
        norm_surfaces["raw"] = _strip_lean_guillemets_with_map(lean_source)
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
                line_no, col_no = _fast_line_col(src_offset)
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
        line_no, col_no = _fast_line_col(src_offset)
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
