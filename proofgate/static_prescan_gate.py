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
        r"(?<![A-Za-z0-9_'])(?!f!" + chr(34) + r")[A-Za-z0-9_']*!" + chr(34),
        "Interpolated string literal (s!/m!/custom!) can smuggle tactic/sorry splices past naive lexers.",
    ),
    (
        "INTERP_F_BANG",
        "no_comments_keep_interp",
        r"(?<![A-Za-z0-9_'])f!" + chr(34),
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
        r"#guard_msgs\s*\([^)]*\bdrop\b",
        "#guard_msgs (drop ...) suppresses compiler diagnostic messages.",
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


_LEAN_CHAR_LIT_RE: re.Pattern[str] = re.compile(
    r"'(?:\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|.)|[^\\'\r])'"
)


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


def _is_lean_id_first(ch: str) -> bool:
    if ch == "_":
        return True
    if "a" <= ch <= "z" or "A" <= ch <= "Z":
        return True
    if ord(ch) < 128 or ch in ("\u00ab", "\u00bb"):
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
        if unicodedata.category(ch) in ("Mn", "Mc", "Nd"):
            return True
    return False


def _is_bare_interp_context(recent: List[str]) -> bool:
    if not recent:
        return False
    if len(recent) >= 2 and recent[-2] == ".":
        return False
    if recent[-1] in ("dbg_trace", "throwError"):
        return True
    if len(recent) >= 2 and recent[-2] in ("throwErrorAt", "throwNamedError"):
        if not (len(recent) >= 3 and recent[-3] == "."):
            return True
    if len(recent) >= 2 and recent[-2] == "trace" and recent[-1] == "<brackets>":
        if not (len(recent) >= 3 and recent[-3] == "."):
            return True
    if len(recent) >= 3 and recent[-3] == "throwNamedErrorAt":
        if not (len(recent) >= 4 and recent[-4] == "."):
            return True
    return False


_MAX_POWERSET_PRESCAN_BANGS: int = 4
_BUILTIN_INTERP_BANGS: Set[str] = {"s!", "f!", "m!"}
_PLAIN_TERM_BANG_IDENTS: Set[str] = {"panic!", "unreachable!", "assert!", "debug_assert!"}
_STANDALONE_BANG_SURFACE_RE: re.Pattern[str] = re.compile(
    r"(?<![.\w'])(?:import|macro|syntax|elab|notation|prefix|infix[lr]?|postfix|macro_rules|elab_rules)(?![\w'])"
)


def _strip_for_static_prescan_branch(
    source: str,
    allowed_custom_bangs: Optional[Set[str]] = None,
) -> Tuple[str, str, List[str], bool, int]:
    """Single-branch iterative stack lexer returning (keep_interp, code_only, discovered_bangs, is_unterminated, max_interp_nesting)."""
    n = len(source)
    keep_interp: List[str] = []
    code_only: List[str] = []
    discovered_bangs: List[str] = []
    unterminated = False
    max_interp_nesting = 0
    interp_nesting = 0
    i = 0

    def _emit_code(seg: str) -> None:
        keep_interp.append(seg)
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
                    i += 1
                    break
                if c == '"':
                    i += 1
                    _emit_interp_lit(source[lit_start:i])
                    stack.pop()
                    interp_nesting = max(0, interp_nesting - 1)
                    stack[-1][1].append("<interp>")
                    break
                i += 1
            else:
                unterminated = True
                if lit_start < i:
                    _emit_interp_lit(source[lit_start:i])
                stack.pop()
                interp_nesting = max(0, interp_nesting - 1)
            continue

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
            i += 1
            continue
        if ch == "]" and mode == "BRACKET":
            _emit_code("]")
            stack.pop()
            stack[-1][1].append("<brackets>")
            i += 1
            continue
        if ch == "}" and mode == "BRACE":
            _emit_code("}")
            stack.pop()
            stack[-1][1].append("<braces>")
            i += 1
            continue

        if ch.isspace():
            _emit_code(ch)
            i += 1
            continue

        if ch in ";,":
            _emit_code(ch)
            recent.clear()
            i += 1
            continue

        if ch == "(":
            _emit_code("(")
            stack.append(["PAREN", [], 0])
            i += 1
            continue
        if ch == "[":
            _emit_code("[")
            stack.append(["BRACKET", [], 0])
            i += 1
            continue
        if ch == "{":
            _emit_code("{")
            stack.append(["BRACE", [], 0])
            i += 1
            continue

        if ch == "«":
            start = i
            i += 1
            while i < n and source[i] != "»":
                i += 1
            if i < n and source[i] == "»":
                i += 1
            else:
                unterminated = True
            seg = source[start:i]
            _emit_code(seg)
            recent.append(seg)
            continue

        if ch == "-" and i + 1 < n and source[i + 1] == "-":
            start = i
            i += 2
            while i < n and source[i] != "\n":
                i += 1
            _emit_blank(source[start:i])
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
            continue

        if ch == "r":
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
                i = end_idx
                continue

        if _is_lean_id_first(ch):
            start = i
            i += 1
            while i < n:
                if _is_lean_id_rest(source[i]):
                    i += 1
                elif source[i] == "." and i + 1 < n and (
                    _is_lean_id_first(source[i + 1]) or source[i + 1] == "«"
                ):
                    i += 1
                    if source[i] == "«":
                        i += 1
                        while i < n and source[i] != "»":
                            i += 1
                        if i < n and source[i] == "»":
                            i += 1
                        else:
                            unterminated = True
                else:
                    break
            ident = source[start:i]
            _emit_code(ident)
            if ident.endswith("!") and i < n and source[i] == '"':
                if ident in _PLAIN_TERM_BANG_IDENTS:
                    recent.append(ident)
                    continue
                if ident in _BUILTIN_INTERP_BANGS:
                    interp_nesting += 1; max_interp_nesting = max(max_interp_nesting, interp_nesting); stack.append(["INTERP_TEXT", [], i])
                    i += 1
                    continue
                if ident not in discovered_bangs:
                    discovered_bangs.append(ident)
                if allowed_custom_bangs is None or ident in allowed_custom_bangs:
                    interp_nesting += 1; max_interp_nesting = max(max_interp_nesting, interp_nesting); stack.append(["INTERP_TEXT", [], i])
                    i += 1
                    continue
            recent.append(ident)
            continue

        if ch == "!" and i + 1 < n and source[i + 1] == '"':
            _emit_code("!")
            if "!" not in discovered_bangs:
                discovered_bangs.append("!")
            if allowed_custom_bangs is None or "!" in allowed_custom_bangs:
                interp_nesting += 1; max_interp_nesting = max(max_interp_nesting, interp_nesting); stack.append(["INTERP_TEXT", [], i + 1])
                i += 2
                continue
            recent.append("!")
            i += 1
            continue

        if ch == "'" and (i == 0 or source[i - 1] != "»"):
            m_char = _LEAN_CHAR_LIT_RE.match(source, i)
            if m_char is not None:
                _emit_blank(m_char.group(0))
                recent.append("<char>")
                i = m_char.end()
                continue

        if ch == '"':
            if _is_bare_interp_context(recent):
                interp_nesting += 1; max_interp_nesting = max(max_interp_nesting, interp_nesting); stack.append(["INTERP_TEXT", [], i])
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
            continue

        if "0" <= ch <= "9":
            start = i
            i += 1
            while i < n and (source[i].isalnum() or source[i] == "_"):
                i += 1
            num = source[start:i]
            _emit_code(num)
            recent.append(num)
            continue

        _emit_code(ch)
        recent.append(ch)
        i += 1

    while stack:
        top_f = stack.pop()
        if top_f[0] in ("INTERP_TEXT", "INTERP_WAIT_RBRACE", "INTERP_CODE"):
            unterminated = True
        if top_f[0] == "INTERP_TEXT" and top_f[2] < n:
            _emit_interp_lit(source[top_f[2] : n])

    return "".join(keep_interp), "".join(code_only), discovered_bangs, unterminated, max_interp_nesting


def _join_prescan_views(views: List[str]) -> str:
    if not views:
        return ""
    if len(views) == 1:
        return views[0]
    acc = list(views[0])
    for vw in views[1:]:
        for idx, ch in enumerate(vw):
            if acc[idx] == " " and ch != " ":
                acc[idx] = ch
    return "".join(acc)


def _strip_for_static_prescan_with_depth(source: str) -> Tuple[str, str, int]:
    ki0, co0, disc0, unterm0, depth0 = _strip_for_static_prescan_branch(source, set())
    allow_bare = bool(_STANDALONE_BANG_SURFACE_RE.search(co0))
    pending_bare = ("!" in disc0) and not allow_bare
    discovered: List[str] = [b for b in disc0 if (b != "!" or allow_bare)]
    if not discovered:
        return ki0, co0, depth0
    disc_set: Set[str] = set(discovered)
    cache: Dict[Tuple[str, ...], Tuple[str, str, bool, int]] = {(): (ki0, co0, unterm0, depth0)}
    if len(discovered) > _MAX_POWERSET_PRESCAN_BANGS:
        ki_all, co_all, _, unterm_all, depth_all = _strip_for_static_prescan_branch(source, None)
        cache[tuple(sorted(disc_set))] = (ki_all, co_all, unterm_all, depth_all)
    else:
        changed = True
        while changed and len(discovered) <= _MAX_POWERSET_PRESCAN_BANGS:
            changed = False
            snap = tuple(discovered)
            m = len(snap)
            for mask in range(1 << m):
                sub_list = sorted(snap[b] for b in range(m) if (mask & (1 << b)))
                key = tuple(sub_list)
                if key in cache:
                    continue
                ki_b, co_b, disc_b, unterm_b, depth_b = _strip_for_static_prescan_branch(source, set(sub_list))
                cache[key] = (ki_b, co_b, unterm_b, depth_b)
                if not allow_bare and _STANDALONE_BANG_SURFACE_RE.search(co_b):
                    allow_bare = True
                    if pending_bare and "!" not in disc_set:
                        disc_set.add("!")
                        discovered.append("!")
                        changed = True
                for nm in disc_b:
                    if nm == "!" and not allow_bare:
                        pending_bare = True
                        continue
                    if nm not in disc_set:
                        disc_set.add(nm)
                        discovered.append(nm)
                        changed = True
                if len(discovered) > _MAX_POWERSET_PRESCAN_BANGS:
                    break
    vals = list(cache.values())
    valid_vals = [v for v in vals if not v[2]]
    active = valid_vals if valid_vals else vals
    max_depth = max((v[3] for v in active), default=0)
    return _join_prescan_views([v[0] for v in active]), _join_prescan_views([v[1] for v in active]), max_depth


def _strip_for_static_prescan(source: str) -> Tuple[str, str]:
    """Return (no_comments_keep_interp, code_only) preserving exact character offsets.

    Combines the iterative Lean 4.36.0 stack machine (exposing `{ ... }` active Lean
    code splices in `code_only`) with Valid-Branch Power-Set Galois filtering so plain
    functions named `foo!` with unbalanced braces in string literals (`foo!"{"`) do not
    trigger false-positive interpolation rules or quote eclipse.
    """
    ki, co, _ = _strip_for_static_prescan_with_depth(source)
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

    no_comments_keep_interp, code_only, max_interp_nesting = _strip_for_static_prescan_with_depth(lean_source)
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
        "max_interp_nesting": max_interp_nesting,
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
