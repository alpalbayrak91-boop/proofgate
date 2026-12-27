# SPDX-License-Identifier: MIT
"""Shared token-stream declaration and scope scanner for Lean 4 (check-lean + check-lean-v3)."""
from __future__ import annotations

import bisect
import re
import unicodedata
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

_MODIFIER_WORDS: frozenset[str] = frozenset({
    "private",
    "protected",
    "public",
    "noncomputable",
    "meta",
    "scoped",
    "local",
    "unsafe",
    "partial",
    "nonrec",
})

_CLAUSE_PREFIX_WORDS: frozenset[str] = frozenset({
    "open",
    "set_option",
    "variable",
    "universe",
})

MAX_LEAN_SOURCE_BYTES: int = 1_048_576
MAX_LEAN_NESTING_DEPTH: int = 512
MAX_LEAN_DECL_COUNT: int = 5_000
MAX_LEAN_CUMULATIVE_NESTING_WEIGHT: int = 524_288

_UNICODE_IDENT = r"(?![0-9\u2070-\u209f])\w[\w'\u0300-\u036f]*"
_UNICODE_IDENT_TOKEN_RE = re.compile(_UNICODE_IDENT)
_HOSTILE_SOURCE_CHAR_RE = re.compile(
    r"[\x00-\x08\x0e-\x1b\x1f\x7f-\x84\x86-\x9f\u00ad\u034f\u061c\u180e"
    r"\u200b-\u200f\u202a-\u202e\u2060\u2066-\u2069\ufeff\ufe00-\ufe0f"
    r"\ud800-\udfff\U000e0000-\U000e007f]"
)
_LONE_CR_RE = re.compile(r"\r(?!\n)")
_NON_ASCII_RUN_RE = re.compile(r"[^\x00-\x7f]+")
_NONASCII_IDENT_CAND_RE = re.compile(r"[\w'\u2100-\u214f\U0001d400-\U0001d7ff]+")
_ALLOWED_BLACKBOARD_STANDALONE = frozenset({"ℂ", "ℕ", "ℚ", "ℝ", "ℤ"})


def _classify_ident_script_bucket(ch: str) -> Optional[str]:
    cp = ord(ch)
    if ("A" <= ch <= "Z") or ("a" <= ch <= "z") or (0x00C0 <= cp <= 0x024F) or (0x1E00 <= cp <= 0x1EFF):
        return "LATIN"
    # Subscript/superscript digits and small modifier letters (e.g. ₁, ₀, ᵢ, ₙ) are non-confusable suffixes
    if (
        (0x2070 <= cp <= 0x209F)
        or (0x1D2C <= cp <= 0x1D6A)
        or (0x2C7C <= cp <= 0x2C7D)
        or ch.isdigit()
        or ch in "_'"
    ):
        return None
    if (0x0370 <= cp <= 0x03FF) or (0x1F00 <= cp <= 0x1FFF):
        return "GREEK"
    if (0x0400 <= cp <= 0x052F) or (0x2DE0 <= cp <= 0x2DFF) or (0xA640 <= cp <= 0xA69F):
        return "CYRILLIC"
    if ch in _ALLOWED_BLACKBOARD_STANDALONE or (0x1D538 <= cp <= 0x1D56B):
        return "BLACKBOARD_STD"
    if (
        (0x1D400 <= cp <= 0x1D7FF)
        or (0xFF21 <= cp <= 0xFF3A)
        or (0xFF41 <= cp <= 0xFF5A)
        or (0x13A0 <= cp <= 0x13FF)
        or (0x2100 <= cp <= 0x214F)
    ):
        return "CONFUSABLE_COMPAT"
    cat = unicodedata.category(ch)
    if cat in ("Mn", "Mc", "Me", "Nd", "No"):
        return None
    if ch.isalpha():
        uname = unicodedata.name(ch, "")
        return uname.split(" ", 1)[0] if uname else "OTHER_ALPHA"
    return None


def _audit_unicode_combining_and_mixed_script(
    code_only: str,
    guillemet_spans: List[Tuple[str, int]],
) -> List[Tuple[str, str, int]]:
    """Zero-ASCII-cost detector for ALL Mn/Mc/Me combining marks and mixed-script homoglyphs (preserving pure Greek)."""
    if code_only.isascii() and all(gs.isascii() for gs, _ in guillemet_spans):
        return []
    found: List[Tuple[str, str, int]] = []
    seen_line_codes: Set[Tuple[str, int]] = set()
    nl_offsets = [m.start() for m in re.finditer("\n", code_only)]

    def _emit_once(code: str, msg: str, ln: int) -> None:
        key = (code, ln)
        if key not in seen_line_codes:
            seen_line_codes.add(key)
            found.append((code, msg, ln))

    # 1. Reject ALL Unicode combining marks (Mn, Mc, Me) anywhere in non-comment/non-string Lean code
    if not code_only.isascii():
        for m_na in _NON_ASCII_RUN_RE.finditer(code_only):
            run_s = m_na.group(0)
            if not any(unicodedata.category(uc) in ("Mn", "Mc", "Me") for uc in set(run_s)):
                continue
            for off_c, ch in enumerate(run_s):
                cat = unicodedata.category(ch)
                if cat in ("Mn", "Mc", "Me"):
                    ln = bisect.bisect_right(nl_offsets, m_na.start() + off_c) + 1
                    _emit_once(
                        "REJECT_COMBINING_MARK_IDENTIFIER",
                        f"Forbidden Unicode combining mark U+{ord(ch):04X} ({cat}) in Lean identifier/code",
                        ln,
                    )
                    break

    for g_raw, g_ln in guillemet_spans:
        if not g_raw.isascii():
            for ch in g_raw:
                cat = unicodedata.category(ch)
                if cat in ("Mn", "Mc", "Me"):
                    _emit_once(
                        "REJECT_COMBINING_MARK_IDENTIFIER",
                        f"Forbidden Unicode combining mark U+{ord(ch):04X} ({cat}) in guillemet identifier",
                        g_ln,
                    )
                    break

    # 2. Reject mixed-script confusable homoglyphs (e.g. Greek Nu+Latin 'Νat', Cyrillic+Latin 'Nаt', Math-bold '𝐍at')
    #    while preserving pure Greek identifiers (e.g. 'α', 'β', 'Δ', 'α₁') and underscore-separated segments ('thm_α₁').
    def _check_word_token(word: str, ln: int) -> None:
        if word.isascii():
            return
        for seg in word.split("_"):
            if not seg or seg.isascii():
                continue
            seg_clean = seg.replace("'", "")
            if not seg_clean or seg_clean.isascii():
                continue
            buckets: Set[str] = set()
            for ch in set(seg_clean):
                b = _classify_ident_script_bucket(ch)
                if b is not None:
                    buckets.add(b)
            if "CONFUSABLE_COMPAT" in buckets:
                _emit_once(
                    "REJECT_CONFUSABLE_MIXED_SCRIPT_IDENT",
                    f"Confusable compatibility/homoglyph identifier '{word}'",
                    ln,
                )
                return
            if "BLACKBOARD_STD" in buckets and len(seg_clean) > 1:
                _emit_once(
                    "REJECT_CONFUSABLE_MIXED_SCRIPT_IDENT",
                    f"Mixed blackboard-symbol confusable identifier '{word}'",
                    ln,
                )
                return
            if len(buckets) >= 2:
                _emit_once(
                    "REJECT_CONFUSABLE_MIXED_SCRIPT_IDENT",
                    f"Mixed-script confusable homoglyph identifier '{word}' ({'+'.join(sorted(buckets))})",
                    ln,
                )
                return

    if not code_only.isascii():
        for m_id in _NONASCII_IDENT_CAND_RE.finditer(code_only):
            w = m_id.group(0)
            if not w.isascii():
                ln = bisect.bisect_right(nl_offsets, m_id.start()) + 1
                _check_word_token(w, ln)

    for g_raw, g_ln in guillemet_spans:
        if not g_raw.isascii():
            for m_gid in _NONASCII_IDENT_CAND_RE.finditer(g_raw):
                _check_word_token(m_gid.group(0), g_ln)

    return found
_CHAR_LIT_PREFLIGHT_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]{1,6}\}|[^\n])|[^'\\\n])'"
)
_PREFLIGHT_JUMP_RE = re.compile(
    r"""(?:/-|-/|--|@\[|[«»"'()\[\]{}⦃⦄\n]|r#*"|(?:[A-Za-z_][A-Za-z0-9_']*!|!)")"""
)
_IDENT_SEG = rf"(?:\u00ab[^\u00ab\u00bb]+\u00bb|{_UNICODE_IDENT})"
_IDENT_QUAL = rf"{_IDENT_SEG}(?:\.{_IDENT_SEG})*"


@dataclass(frozen=True)
class LeanToken:
    kind: str  # NEWLINE | ATTR | GUILLEMET | IDENT | HASH_PRINT | DOT | COLON_EQ | OTHER
    text: str
    start: int
    end: int
    line: int
    col: int


def _unwrap_guillemets_local(s: str) -> str:
    return re.sub(r"\u00ab([^\u00ab\u00bb]+)\u00bb", r"\1", s)


def tokenize_lean_code_only(code_only: str) -> Tuple[List[LeanToken], Dict[str, Any]]:
    """Tokenize comment/string-stripped Lean 4 source while preserving offsets and @[...] nesting."""
    tokens: List[LeanToken] = []
    n = len(code_only)
    i = 0
    line = 1
    line_start = 0
    unterminated_attr = False
    unterminated_attr_line = 1
    unterminated_attr_offset = 0

    while i < n:
        ch = code_only[i]
        if ch == "\n":
            tokens.append(LeanToken("NEWLINE", "\n", i, i + 1, line, i - line_start))
            i += 1
            line += 1
            line_start = i
            continue
        if ch in " \t\r\f\v":
            i += 1
            continue

        tok_line = line
        tok_col = i - line_start
        tok_start = i

        # Balanced @[...] attribute block (may span multiple lines)
        if ch == "@" and i + 1 < n and code_only[i + 1] == "[":
            depth = 1
            j = i + 2
            cur_line = line
            cur_ls = line_start
            while j < n and depth > 0:
                cj = code_only[j]
                if cj == "\n":
                    cur_line += 1
                    cur_ls = j + 1
                elif cj == "[":
                    depth += 1
                elif cj == "]":
                    depth -= 1
                j += 1
            if depth > 0:
                unterminated_attr = True
                unterminated_attr_line = tok_line
                unterminated_attr_offset = tok_start
                tokens.append(LeanToken("ATTR", code_only[tok_start:n], tok_start, n, tok_line, tok_col))
                i = n
                line = cur_line
                line_start = cur_ls
                break
            tokens.append(LeanToken("ATTR", code_only[tok_start:j], tok_start, j, tok_line, tok_col))
            i = j
            line = cur_line
            line_start = cur_ls
            continue

        # Guillemet identifier «...» (including closed multiline guillemets)
        if ch == "\u00ab":
            close = code_only.find("\u00bb", i + 1)
            nested = code_only.find("\u00ab", i + 1)
            if close != -1 and (nested == -1 or close < nested):
                j = close + 1
                g_seg = code_only[tok_start:j]
                nl_cnt = g_seg.count("\n")
                if nl_cnt:
                    line += nl_cnt
                    line_start = tok_start + g_seg.rfind("\n") + 1
                tokens.append(LeanToken("GUILLEMET", g_seg, tok_start, j, tok_line, tok_col))
                i = j
                continue

        # #print command token
        if ch == "#" and code_only.startswith("#print", i):
            end_p = i + 6
            if end_p == n or not (code_only[end_p].isalnum() or code_only[end_p] in "_'"):
                tokens.append(LeanToken("HASH_PRINT", "#print", tok_start, end_p, tok_line, tok_col))
                i = end_p
                continue

        # Standard identifier (including Unicode combining marks U+0300..U+036F)
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (code_only[j].isalnum() or code_only[j] in "_'" or (0x0300 <= ord(code_only[j]) <= 0x036F)):
                j += 1
            tokens.append(LeanToken("IDENT", code_only[tok_start:j], tok_start, j, tok_line, tok_col))
            i = j
            continue

        if ch == ".":
            tokens.append(LeanToken("DOT", ".", tok_start, i + 1, tok_line, tok_col))
            i += 1
            continue

        if ch == ":" and i + 1 < n and code_only[i + 1] == "=":
            tokens.append(LeanToken("COLON_EQ", ":=", tok_start, i + 2, tok_line, tok_col))
            i += 2
            continue

        tokens.append(LeanToken("OTHER", ch, tok_start, i + 1, tok_line, tok_col))
        i += 1

    meta = {
        "unterminated_attr": unterminated_attr,
        "unterminated_attr_line": unterminated_attr_line,
        "unterminated_attr_offset": unterminated_attr_offset,
    }
    return tokens, meta


def _consume_qualified_ident(tokens: Sequence[LeanToken], idx: int) -> Optional[Tuple[str, int, int, int]]:
    """Consume IDENT|GUILLEMET ('.' IDENT|GUILLEMET)* with no intervening whitespace."""
    if idx >= len(tokens) or tokens[idx].kind not in ("IDENT", "GUILLEMET"):
        return None
    start_off = tokens[idx].start
    end_off = tokens[idx].end
    parts = [tokens[idx].text]
    k = idx + 1
    while k + 1 < len(tokens):
        t_dot = tokens[k]
        t_seg = tokens[k + 1]
        if (
            t_dot.kind == "DOT"
            and t_dot.start == end_off
            and t_seg.kind in ("IDENT", "GUILLEMET")
            and t_seg.start == t_dot.end
        ):
            parts.append("." + t_seg.text)
            end_off = t_seg.end
            k += 2
        else:
            break
    return "".join(parts), start_off, end_off, k


def _prefix_tokens_allow_decl(prefix_tokens: Sequence[LeanToken]) -> Tuple[bool, bool]:
    """Validate tokens between line start and `theorem`/`lemma`; return (allowed, has_private)."""
    if not prefix_tokens:
        return True, False
    has_private = False
    i = 0
    m = len(prefix_tokens)
    while i < m:
        tok = prefix_tokens[i]
        if tok.kind == "ATTR":
            i += 1
            continue
        if tok.kind == "IDENT" and tok.text in _MODIFIER_WORDS:
            if tok.text == "private":
                has_private = True
            i += 1
            continue
        if tok.kind == "IDENT" and tok.text in _CLAUSE_PREFIX_WORDS:
            # Consume until matching `in` keyword on the same line
            j = i + 1
            found_in = False
            while j < m:
                if prefix_tokens[j].kind == "IDENT" and prefix_tokens[j].text == "in":
                    found_in = True
                    i = j + 1
                    break
                if prefix_tokens[j].text == ":":
                    return False, False
                j += 1
            if not found_in:
                return False, False
            continue
        return False, False
    return True, has_private


def scan_lean_declarations_and_scopes(
    code_only: str,
    *,
    extract_binder_groups: Callable[[str], Tuple[List[Tuple[str, str]], str]],
    skip_optional_universe_params: Callable[[str, int], int],
    find_top_level_sig_end: Callable[[str, int], Tuple[int, str]],
) -> Dict[str, Any]:
    """Shared token-stream scanner for multiline/guillemet/attributed theorems, scopes, and #print axioms."""
    _guil_lb_chars = ("\n", "\r", "\x0b", "\x0c", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029")
    gmap_local: Dict[str, str] = {}
    nl_sentinels: List[str] = []
    flat_for_lines = code_only
    if "\u00ab" in code_only and any(ch in code_only for ch in _guil_lb_chars):
        pua_cp = 0xE000
        ch_to_sentinel: Dict[str, str] = {}
        for lb_ch in _guil_lb_chars:
            if lb_ch in code_only:
                while chr(pua_cp) in code_only and pua_cp < 0xF8FF:
                    pua_cp += 1
                s_ch = chr(pua_cp)
                pua_cp = min(0xF8FF, pua_cp + 1)
                ch_to_sentinel[lb_ch] = s_ch
                gmap_local[s_ch] = lb_ch
                if lb_ch == "\n":
                    nl_sentinels.append(s_ch)

        def _flat_g(m: re.Match[str]) -> str:
            seg = m.group(0)
            for lb_ch, s_ch in ch_to_sentinel.items():
                if lb_ch in seg:
                    seg = seg.replace(lb_ch, s_ch)
            return seg

        flat_for_lines = re.sub(r"\u00ab[^\u00ab\u00bb]+\u00bb", _flat_g, code_only)

    def _unflat(s: str) -> str:
        for k_s, v_s in gmap_local.items():
            if k_s in s:
                s = s.replace(k_s, v_s)
        return s

    lines = flat_for_lines.split("\n")
    tokens, tok_meta = tokenize_lean_code_only(code_only)

    # Pass 1: Line-indexed scope tracking (namespace/section/mutual/end/variable/include/#print axioms)
    scope_stack: List[Dict[str, Any]] = [{"kind": "root", "name": "", "vars": []}]
    included_stack: List[Set[str]] = [set()]
    ns_re = re.compile(rf"^\s*namespace\s+({_IDENT_QUAL})\s*\Z")
    sec_re = re.compile(rf"^\s*(?:(?:public|meta|noncomputable)\s+)?(?:section|mutual)(?:\s+({_IDENT_QUAL}))?\s*\Z")
    end_re = re.compile(rf"^\s*end(?:\s+({_IDENT_QUAL}))?\s*\Z")
    var_re = re.compile(r"^\s*variable(?:\s+(.*))?\Z")
    var_cont_re = re.compile(r"^\s+[\(\{\[]")
    open_in_re = re.compile(r"^\s*(?:(?:open|set_option|variable|universe)\b[^:\n]*?\bin\s+)+")
    inc_re = re.compile(r"^\s*include\s+(.+)\Z")
    pa_re = re.compile(rf"^\s*#print\s+axioms\s+({_IDENT_QUAL})")

    line_active_vars: List[List[Tuple[str, str]]] = []
    line_included_names: List[Set[str]] = []
    line_ns: List[List[str]] = []
    print_calls: List[Tuple[List[str], str]] = []

    def _cur_ns() -> List[str]:
        return [fr["name"] for fr in scope_stack if fr["kind"] == "ns"]

    def _cur_vars() -> List[Tuple[str, str]]:
        out_v: List[Tuple[str, str]] = []
        for fr in scope_stack:
            out_v.extend(fr["vars"])
        return out_v

    def _cur_included() -> Set[str]:
        out_i: Set[str] = set()
        for s in included_stack:
            out_i.update(s)
        return out_i

    in_var_block = False
    for raw_ln in lines:
        ln = raw_ln.rstrip("\r")
        extra_nls = sum(raw_ln.count(k_s) for k_s in nl_sentinels) if nl_sentinels else 0
        m_ns = ns_re.match(ln)
        if m_ns:
            in_var_block = False
            for seg in [_unflat(_unwrap_guillemets_local(x)) for x in re.findall(_IDENT_SEG, m_ns.group(1))]:
                scope_stack.append({"kind": "ns", "name": seg, "vars": []})
                included_stack.append(set())
        elif (m_sec := sec_re.match(ln)) is not None:
            in_var_block = False
            sname = ".".join(_unflat(_unwrap_guillemets_local(x)) for x in re.findall(_IDENT_SEG, m_sec.group(1))) if m_sec.group(1) else ""
            scope_stack.append({"kind": "sec", "name": sname, "vars": []})
            included_stack.append(set())
        elif (m_end := end_re.match(ln)) is not None:
            in_var_block = False
            esegs = [_unflat(_unwrap_guillemets_local(x)) for x in re.findall(_IDENT_SEG, m_end.group(1))] if m_end.group(1) else []
            pops = len(esegs) if esegs else 1
            for _ in range(pops):
                if len(scope_stack) > 1:
                    scope_stack.pop()
                    included_stack.pop()
        elif (m_var := var_re.match(ln)) is not None and not open_in_re.match(ln):
            in_var_block = True
            rest_v = _unflat((m_var.group(1) or "").strip())
            if rest_v:
                binders, _ = extract_binder_groups(rest_v + " : _")
                scope_stack[-1]["vars"].extend(binders)
        elif in_var_block and var_cont_re.match(ln):
            binders, _ = extract_binder_groups(_unflat(ln.strip()) + " : _")
            scope_stack[-1]["vars"].extend(binders)
        elif (m_inc := inc_re.match(ln)) is not None:
            in_var_block = False
            for tok_nm in re.findall(_IDENT_SEG, m_inc.group(1)):
                included_stack[-1].add(_unflat(_unwrap_guillemets_local(tok_nm)))
        elif (m_pa := pa_re.match(ln)) is not None:
            in_var_block = False
            pa_segs = [_unflat(_unwrap_guillemets_local(x)) for x in re.findall(_IDENT_SEG, m_pa.group(1))]
            if pa_segs:
                pa_t = "_root_." + ".".join(pa_segs[1:]) if pa_segs[0] == "_root_" else ".".join(pa_segs)
                print_calls.append((_cur_ns(), pa_t))
        elif ln.strip():
            in_var_block = False

        cur_v = _cur_vars()
        cur_i = _cur_included()
        cur_n = _cur_ns()
        for _ in range(1 + extra_nls):
            line_active_vars.append(cur_v)
            line_included_names.append(cur_i)
            line_ns.append(cur_n)

    # Pass 2: Token-stream theorem/lemma discovery (handles multiline headers, comments, guillemets, attributes, modifiers)
    theorems: List[Dict[str, Any]] = []
    duplicate_fqns: List[str] = []
    seen_fqns: Set[str] = set()

    line_prefix_tokens: List[LeanToken] = []
    prev_nonempty_line_tokens: List[LeanToken] = []
    i = 0
    nt = len(tokens)
    while i < nt:
        tok = tokens[i]
        if tok.kind == "NEWLINE":
            if line_prefix_tokens:
                prev_nonempty_line_tokens = line_prefix_tokens
            line_prefix_tokens = []
            i += 1
            continue

        if tok.kind == "IDENT" and tok.text in ("theorem", "lemma"):
            allowed, has_private = _prefix_tokens_allow_decl(line_prefix_tokens)
            if allowed:
                # Skip any newlines (including blank lines left by stripped comments) before declaration name
                j = i + 1
                while j < nt and tokens[j].kind == "NEWLINE":
                    j += 1
                qname = _consume_qualified_ident(tokens, j)
                if qname is not None:
                    raw_qual, _nm_start, name_end, next_idx = qname
                    # Check immediately preceding non-empty line for standalone modifier lines
                    if not has_private and prev_nonempty_line_tokens:
                        if all(
                            pt.kind == "ATTR" or (pt.kind == "IDENT" and pt.text in _MODIFIER_WORDS)
                            for pt in prev_nonempty_line_tokens
                        ):
                            if any(pt.kind == "IDENT" and pt.text == "private" for pt in prev_nonempty_line_tokens):
                                has_private = True

                    line_idx = max(0, tok.line - 1)
                    sig_start = skip_optional_universe_params(code_only, name_end)
                    sig_end, sig_delim = find_top_level_sig_end(code_only, sig_start)
                    sig = code_only[sig_start:sig_end] if sig_end != -1 else ""

                    tactic_tail = ""
                    if sig_end != -1 and sig_delim == ":=":
                        after_assign = code_only[sig_end + 2 :].lstrip()
                        if after_assign.startswith("by"):
                            rest_by = after_assign[2:].lstrip()
                            tactic_tail = rest_by.split()[0] if rest_by.split() else ""

                    q_segs = [_unwrap_guillemets_local(x) for x in re.findall(_IDENT_SEG, raw_qual)]
                    raw_nm = ("_root_." + ".".join(q_segs[1:]) if (q_segs and q_segs[0] == "_root_") else ".".join(q_segs)) if q_segs else _unwrap_guillemets_local(raw_qual)
                    cns = line_ns[line_idx] if line_idx < len(line_ns) else []
                    if raw_nm.startswith("_root_."):
                        fqn = raw_nm[7:]
                    else:
                        fqn = ".".join(cns + [raw_nm]) if cns else raw_nm
                    if fqn in seen_fqns:
                        duplicate_fqns.append(fqn)
                    seen_fqns.add(fqn)

                    sig_binders, sig_ret = extract_binder_groups(sig)
                    active_vars = line_active_vars[line_idx] if line_idx < len(line_active_vars) else []
                    included_names = line_included_names[line_idx] if line_idx < len(line_included_names) else set()
                    has_used_secvar = False
                    _sig_ident_set = set(_unwrap_guillemets_local(x) for x in re.findall(_IDENT_SEG, sig)) if active_vars else set()
                    for _bk, _inner in active_vars:
                        if ":" in _inner:
                            _lhs, _ = _inner.split(":", 1)
                            for _vn in (_unwrap_guillemets_local(x) for x in re.findall(_IDENT_SEG, _lhs)):
                                if _vn in included_names or _vn in _sig_ident_set:
                                    has_used_secvar = True
                                    break
                        if has_used_secvar:
                            break
                    has_binders = (
                        bool(sig_binders)
                        or has_used_secvar
                        or ("forall" in sig_ret)
                        or ("∀" in sig_ret)
                        or ("→" in sig_ret)
                        or ("->" in sig_ret)
                    )
                    is_multiline_header = "\n" in code_only[tok.start : name_end]

                    theorems.append({
                        "fqn": fqn,
                        "short_name": raw_nm,
                        "is_private": has_private,
                        "is_multiline_header": is_multiline_header,
                        "has_binders": has_binders,
                        "tactic": tactic_tail,
                        "sig": sig,
                        "sig_end": sig_end,
                        "line": tok.line,
                        "start_offset": tok.start,
                        "end_offset": name_end,
                        "section_binders": list(active_vars),
                        "included_names": set(included_names),
                    })
                    line_prefix_tokens.append(tok)
                    i = next_idx
                    continue

        line_prefix_tokens.append(tok)
        i += 1

    all_thms = {t["fqn"] for t in theorems}
    resolved_prints: Set[str] = set()
    for cns, raw_target in print_calls:
        if raw_target.startswith("_root_."):
            resolved_prints.add(raw_target[7:])
            continue
        matched: Optional[str] = None
        for k in range(len(cns), -1, -1):
            cand = ".".join(cns[:k] + [raw_target]) if k > 0 else raw_target
            if cand in all_thms:
                matched = cand
                break
        resolved_prints.add(matched if matched is not None else (".".join(cns + [raw_target]) if cns else raw_target))

    return {
        "theorems": theorems,
        "duplicate_fqns": sorted(set(duplicate_fqns)),
        "resolved_prints": resolved_prints,
        "has_any_print_axioms": bool(print_calls),
        "unterminated_attr": tok_meta["unterminated_attr"],
        "unterminated_attr_line": tok_meta["unterminated_attr_line"],
        "unterminated_attr_offset": tok_meta["unterminated_attr_offset"],
    }


def _is_ident_cont_cp(ch: str) -> bool:
    return ch.isalnum() or ch in "_'" or (0x0300 <= ord(ch) <= 0x036F)


def audit_lean_adversarial_and_resource_preflight(
    src: str,
    *,
    require_computational_decl: bool = False,
    max_source_bytes: int = MAX_LEAN_SOURCE_BYTES,
    max_nesting_depth: int = MAX_LEAN_NESTING_DEPTH,
    max_decl_count: int = MAX_LEAN_DECL_COUNT,
    max_cumulative_nesting_weight: int = MAX_LEAN_CUMULATIVE_NESTING_WEIGHT,
) -> Dict[str, Any]:
    """Shared C-speed fail-closed adversarial syntax, hostile-encoding, and resource-budget preflight."""
    issues: List[Tuple[str, str, int]] = []
    if not isinstance(src, str):
        return {
            "ok": False,
            "issues": [("REJECT_UNTERMINATED_LEXER", "Lean source must be a string", 1)],
            "code_only": "",
            "decl_count": 0,
            "has_computational_decl": False,
        }
    work = src[1:] if src.startswith("\ufeff") else src
    raw_byte_len = len(work.encode("utf-8", errors="surrogatepass"))
    if raw_byte_len > max_source_bytes:
        return {
            "ok": False,
            "issues": [("REJECT_RESOURCE_BUDGET_EXCEEDED", f"Lean source ({raw_byte_len} B) exceeds {max_source_bytes} B budget", 1)],
            "code_only": "",
            "decl_count": 0,
            "has_computational_decl": False,
        }
    m_hostile = _HOSTILE_SOURCE_CHAR_RE.search(work)
    if m_hostile is not None:
        cp = ord(m_hostile.group(0))
        ln_h = work[: m_hostile.start()].count("\n") + 1
        issues.append(("REJECT_UNTERMINATED_LEXER", f"Forbidden control/NUL/surrogate/bidi/invisible codepoint U+{cp:04X}", ln_h))
    m_cr = _LONE_CR_RE.search(work)
    if m_cr is not None:
        ln_cr = work[: m_cr.start()].count("\n") + 1
        issues.append(("REJECT_UNTERMINATED_LEXER", "Bare CR (\\r without \\n) line-comment smuggling hazard", ln_cr))

    norm = work.replace("\r\n", "\n").replace("\r", "\n")
    if not norm.strip():
        issues.append(("REJECT_EMPTY_LEAN_SOURCE", "Empty or whitespace-only Lean 4 source", 1))
        return {
            "ok": False,
            "issues": issues,
            "code_only": "",
            "decl_count": 0,
            "has_computational_decl": False,
        }

    # When quotes co-occur with '!' or bare-interpolation keywords, run fast comment/brace depth guard
    # and delegate string/interpolation masking to lean_gate.lex_lean_source (Valid-Branch Power-Set Galois + 6-state stack).
    _use_galois_lex = ('"' in norm) and (
        ("!" in norm)
        or ("dbg_trace" in norm)
        or ("throwError" in norm)
        or ("throwNamedError" in norm)
        or ("logNamed" in norm)
        or ("trace" in norm)
    )
    if _use_galois_lex:
        _fast_bc = 0
        for _m_fast in _BC_STEP_RE.finditer(norm):
            _tkf = _m_fast.group(0)
            if _tkf == "/-":
                _fast_bc += 1
                if _fast_bc > max_nesting_depth:
                    issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", f"Nested block-comment depth exceeds {max_nesting_depth}", 1))
                    if norm.count("/-") != norm.count("-/"):
                        issues.append(("REJECT_UNTERMINATED_LEXER", "Unclosed nested block-comment flood", 1))
                    return {"ok": False, "issues": issues, "code_only": "", "decl_count": 0, "has_computational_decl": False}
            elif _tkf == "-/" and _fast_bc > 0:
                _fast_bc -= 1
        if norm.count("{") - norm.count("}") > max_nesting_depth:
            issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", f"Unbalanced brace excess exceeds {max_nesting_depth}", 1))
            issues.append(("REJECT_UNTERMINATED_LEXER", "Excessive unbalanced interpolation/brace depth", 1))
            return {"ok": False, "issues": issues, "code_only": "", "decl_count": 0, "has_computational_decl": False}
        from .lean_gate import _load_proofgate_sibling as _lps_lg
        _lg_mod = _lps_lg("lean_gate")
        _gx = _lg_mod.lex_lean_source(norm)
        if _gx["unterminated"] > 0:
            issues.append(("REJECT_UNTERMINATED_LEXER", f"Unterminated string/comment/interpolation ({_gx['unterminated']})", 1))
        if _gx.get("ambiguous_custom_bang_overflow"):
            issues.append(("REJECT_AMBIGUOUS_CUSTOM_BANG_MACRO_SPACE", "Too many custom bang macros for Galois lexing", 1))
        _gco = _gx["code_only"]
        delim_stack_g: List[Tuple[str, int]] = []
        guillemet_spans = []
        out_g: List[str] = []
        cum_w_g = 0
        ln_g = 1
        ig = 0
        ng = len(_gco)
        open_map_g = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}
        close_set_g = {")", "]", "}", "⦄"}
        _G_JUMP_RE = re.compile(r"(?:-/|@\[|[«»'()\[\]{}⦃⦄\n])")
        while ig < ng:
            mj = _G_JUMP_RE.search(_gco, ig)
            if mj is None:
                out_g.append(_gco[ig:])
                break
            jg = mj.start()
            if jg > ig:
                out_g.append(_gco[ig:jg])
            tkg = mj.group(0)
            chg = _gco[jg]
            if chg == "\n":
                out_g.append("\n")
                ln_g += 1
                ig = jg + 1
                continue
            if tkg == "-/":
                issues.append(("REJECT_UNTERMINATED_LEXER", "Stray closing block comment '-/'", ln_g))
                out_g.append("  ")
                ig = jg + 2
                continue
            if chg == "«":
                eg = _gco.find("»", jg + 1)
                ng_in = _gco.find("«", jg + 1)
                if eg == -1 or eg == jg + 1 or (ng_in != -1 and ng_in < eg):
                    issues.append(("REJECT_UNTERMINATED_LEXER", "Unclosed, empty, or nested guillemet", ln_g))
                    out_g.append(" ")
                    ig = jg + 1
                    continue
                g_raw = _gco[jg + 1 : eg]
                guillemet_spans.append((g_raw, ln_g))
                ln_g += g_raw.count("\n")
                out_g.append("«" + (".".join("") or "".join("\n" if c == "\n" else (c if (c.isascii() and (c.isalnum() or c == "_")) else "g") for c in g_raw)) + "»")
                ig = eg + 1
                continue
            if chg == "»":
                issues.append(("REJECT_UNTERMINATED_LEXER", "Stray closing guillemet '»'", ln_g))
                out_g.append(" ")
                ig = jg + 1
                continue
            if chg == "'":
                pb = jg - 1
                while pb >= 0 and _gco[pb] == "'":
                    pb -= 1
                is_pr = pb >= 0 and (_is_ident_cont_cp(_gco[pb]) or _gco[pb] in ")»]ℕℤℚℝℂ")
                if not is_pr:
                    mcl = _CHAR_LIT_PREFLIGHT_RE.match(_gco, jg)
                    if mcl is not None:
                        out_g.append(_gco[jg : mcl.end()])
                        ig = mcl.end()
                        continue
                    p_nw = _gco[pb] if pb >= 0 else " "
                    if p_nw.isspace() or p_nw in ":=([,+-*/":
                        issues.append(("REJECT_UNTERMINATED_LEXER", "Malformed or unclosed character literal", ln_g))
                out_g.append("'")
                ig = jg + 1
                continue
            if tkg == "@[":
                delim_stack_g.append(("]", ln_g))
                cum_w_g += len(delim_stack_g)
                if len(delim_stack_g) > max_nesting_depth or cum_w_g > max_cumulative_nesting_weight:
                    issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", "Delimiter nesting budget exceeded", ln_g))
                    return {"ok": False, "issues": issues, "code_only": "", "decl_count": 0, "has_computational_decl": False}
                out_g.append("@[")
                ig = jg + 2
                continue
            if chg in open_map_g:
                delim_stack_g.append((open_map_g[chg], ln_g))
                cum_w_g += len(delim_stack_g)
                if len(delim_stack_g) > max_nesting_depth or cum_w_g > max_cumulative_nesting_weight:
                    issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", "Delimiter nesting budget exceeded", ln_g))
                    return {"ok": False, "issues": issues, "code_only": "", "decl_count": 0, "has_computational_decl": False}
                out_g.append(chg)
                ig = jg + 1
                continue
            if chg in close_set_g:
                if not delim_stack_g or delim_stack_g[-1][0] != chg:
                    issues.append(("REJECT_MALFORMED_DECLARATION", f"Unbalanced closing delimiter '{chg}'", ln_g))
                else:
                    delim_stack_g.pop()
                out_g.append(chg)
                ig = jg + 1
                continue
            out_g.append(tkg)
            ig = jg + len(tkg)
        if delim_stack_g:
            exp_cl, open_ln = delim_stack_g[-1]
            code_tag = "REJECT_UNTERMINATED_ATTRIBUTE" if exp_cl == "]" else "REJECT_MALFORMED_DECLARATION"
            issues.append((code_tag, f"Unclosed delimiter expecting '{exp_cl}' opened at line {open_ln}", open_ln))
        code_only = "".join(out_g)
        n = 0
    else:
        n = len(norm)
    i = 0
    line_no = 1
    out: List[str] = []
    delim_stack: List[Tuple[str, int]] = []  # (expected_closer, open_line)
    interp_stack: List[int] = []  # brace depth inside active s!"...{...}..."
    guillemet_spans: List[Tuple[str, int]] = []
    cum_nesting_weight: int = 0
    open_to_close = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}
    close_set = {")", "]", "}", "⦄"}

    while i < n:
        m_j = _PREFLIGHT_JUMP_RE.search(norm, i)
        if m_j is None:
            out.append(norm[i:])
            break
        j = m_j.start()
        if j > i:
            out.append(norm[i:j])
        tok = m_j.group(0)
        ch = norm[j]
        nxt = norm[j + 1] if j + 1 < n else ""

        if ch == "\n":
            out.append("\n")
            line_no += 1
            i = j + 1
            continue

        # Line comment --
        if ch == "-" and nxt == "-":
            nl_p = norm.find("\n", j + 2)
            if nl_p == -1:
                out.append(" " * (n - j))
                break
            out.append(" " * (nl_p - j))
            i = nl_p
            continue

        # Stray block-comment closer -/
        if ch == "-" and nxt == "/":
            issues.append(("REJECT_UNTERMINATED_LEXER", "Stray closing block-comment delimiter '-/' without opening '/-'", line_no))
            out.append("  ")
            i = j + 2
            continue

        # Block comment /- ... -/ (nested)
        if ch == "/" and nxt == "-":
            b_depth = 1
            b_open_line = line_no
            out.append("  ")
            k = j + 2
            while k < n and b_depth > 0:
                m_bc = re.search(r"/-|-/|\n", norm, pos=0) if False else None
                # Fast find next '/', '-', or '\n' via regex
                m_bc = _BC_STEP_RE.search(norm, k)
                if m_bc is None:
                    out.append(" " * (n - k))
                    k = n
                    break
                p_bc = m_bc.start()
                if p_bc > k:
                    out.append(" " * (p_bc - k))
                tk = m_bc.group(0)
                if tk == "\n":
                    out.append("\n")
                    line_no += 1
                    k = p_bc + 1
                elif tk == "/-":
                    b_depth += 1
                    cum_nesting_weight += b_depth
                    if b_depth > max_nesting_depth or cum_nesting_weight > max_cumulative_nesting_weight:
                        issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", f"Nested block-comment depth exceeds {max_nesting_depth}", line_no))
                        if norm.count("/-") != norm.count("-/"):
                            issues.append(("REJECT_UNTERMINATED_LEXER", "Unclosed nested block-comment flood", line_no))
                        return {"ok": False, "issues": issues, "code_only": "", "decl_count": 0, "has_computational_decl": False}
                    out.append("  ")
                    k = p_bc + 2
                else:  # -/
                    b_depth -= 1
                    out.append("  ")
                    k = p_bc + 2
            if b_depth > 0:
                issues.append(("REJECT_UNTERMINATED_LEXER", "Unclosed block comment '/-' at EOF", b_open_line))
            i = k
            continue

        # Guillemet «...» or stray » (closed multiline guillemets are valid Lean 4)
        if ch == "«":
            end_g = norm.find("»", j + 1)
            nested_g = norm.find("«", j + 1)
            if end_g == -1 or end_g == j + 1 or (nested_g != -1 and nested_g < end_g):
                issues.append(("REJECT_UNTERMINATED_LEXER", "Unclosed, empty, or nested guillemet identifier", line_no))
                out.append(" ")
                i = j + 1
                continue
            g_raw = norm[j + 1 : end_g]
            guillemet_spans.append((g_raw, line_no))
            line_no += g_raw.count("\n")
            masked_g = "".join("\n" if c == "\n" else (c if (c.isascii() and (c.isalnum() or c == "_")) else "g") for c in g_raw)
            out.append("«" + (masked_g or "g") + "»")
            i = end_g + 1
            continue
        if ch == "»":
            issues.append(("REJECT_UNTERMINATED_LEXER", "Stray closing guillemet '»' without opening '«'", line_no))
            out.append(" ")
            i = j + 1
            continue

        # Raw string r#*"..."#*
        if ch == "r" and tok.startswith("r") and tok.endswith('"'):
            prev_c = norm[j - 1] if j > 0 else " "
            if not _is_ident_cont_cp(prev_c):
                hashes = len(tok) - 2
                closing = '"' + ("#" * hashes)
                ep = norm.find(closing, j + len(tok))
                if ep == -1:
                    issues.append(("REJECT_UNTERMINATED_LEXER", "Unclosed raw string literal at EOF", line_no))
                    seg = norm[j:]
                    line_no += seg.count("\n")
                    out.append("".join("\n" if c == "\n" else " " for c in seg))
                    break
                seg = norm[j : ep + len(closing)]
                line_no += seg.count("\n")
                out.append('"' + "".join("\n" if c == "\n" else " " for c in seg[1:-1]) + '"')
                i = ep + len(closing)
                continue
            out.append("r")
            i = j + 1
            continue

        # Interpolated string s!"..." / !"..."
        if tok.endswith('!"') and len(tok) >= 2:
            prev_c = norm[j - 1] if j > 0 else " "
            if tok == '!"' and _is_ident_cont_cp(prev_c):
                out.append("!")
                i = j + 1
                continue
            if len(interp_stack) + 1 > max_nesting_depth:
                issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", f"String interpolation nesting exceeds {max_nesting_depth}", line_no))
                return {"ok": False, "issues": issues, "code_only": "", "decl_count": 0, "has_computational_decl": False}
            out.append(" " * len(tok))
            k = j + len(tok)
            in_str_seg = True
            str_open_ln = line_no
            while k < n:
                ck = norm[k]
                if in_str_seg:
                    if ck == "\\" and k + 1 < n:
                        if norm[k + 1] == "\n":
                            out.append(" \n")
                            line_no += 1
                        else:
                            out.append("  ")
                        k += 2
                        continue
                    if ck == "{":
                        interp_stack.append(len(delim_stack))
                        delim_stack.append(("}", line_no))
                        if len(delim_stack) > max_nesting_depth:
                            issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", f"Delimiter nesting depth exceeds {max_nesting_depth}", line_no))
                            return {"ok": False, "issues": issues, "code_only": "", "decl_count": 0, "has_computational_decl": False}
                        out.append(" ")
                        in_str_seg = False
                        k += 1
                        continue
                    if ck == '"':
                        out.append(" ")
                        k += 1
                        in_str_seg = False
                        break
                    if ck == "\n":
                        out.append("\n")
                        line_no += 1
                    else:
                        out.append(" ")
                    k += 1
                else:
                    break
            if in_str_seg:
                issues.append(("REJECT_UNTERMINATED_LEXER", "Unclosed interpolated string literal at EOF", str_open_ln))
            i = k
            continue

        # Standard string "..."
        if ch == '"':
            k = j + 1
            s_open_ln = line_no
            closed = False
            out.append('"')
            while k < n:
                ck = norm[k]
                if ck == "\\" and k + 1 < n:
                    if norm[k + 1] == "\n":
                        out.append(" \n")
                        line_no += 1
                    else:
                        out.append("  ")
                    k += 2
                    continue
                if ck == '"':
                    out.append('"')
                    k += 1
                    closed = True
                    break
                if ck == "\n":
                    out.append("\n")
                    line_no += 1
                else:
                    out.append(" ")
                k += 1
            if not closed:
                issues.append(("REJECT_UNTERMINATED_LEXER", "Unclosed string literal at EOF", s_open_ln))
            i = k
            continue

        # Character literal 'x' vs identifier prime x'
        if ch == "'":
            p_back = j - 1
            while p_back >= 0 and norm[p_back] == "'":
                p_back -= 1
            is_prime = p_back >= 0 and (_is_ident_cont_cp(norm[p_back]) or norm[p_back] in ")»]ℕℤℚℝℂ")
            if not is_prime:
                m_cl = _CHAR_LIT_PREFLIGHT_RE.match(norm, j)
                if m_cl is not None:
                    clen = m_cl.end() - j
                    out.append("'" + (" " * max(0, clen - 2)) + "'")
                    i = m_cl.end()
                    continue
                # Unclosed character literal (e.g., 'a at EOL/EOF)
                prev_nonws = norm[p_back] if p_back >= 0 else " "
                if prev_nonws.isspace() or prev_nonws in ":=([,+-*/":
                    issues.append(("REJECT_UNTERMINATED_LEXER", "Malformed or unclosed character literal", line_no))
            out.append("'")
            i = j + 1
            continue

        # @[...] attribute opener
        if tok == "@[":
            delim_stack.append(("]", line_no))
            cum_nesting_weight += len(delim_stack)
            if len(delim_stack) > max_nesting_depth or cum_nesting_weight > max_cumulative_nesting_weight:
                issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", f"Delimiter/cumulative nesting budget exceeded (depth={len(delim_stack)}, weight={cum_nesting_weight})", line_no))
                return {"ok": False, "issues": issues, "code_only": "", "decl_count": 0, "has_computational_decl": False}
            out.append("@[")
            i = j + 2
            continue

        if ch in open_to_close:
            delim_stack.append((open_to_close[ch], line_no))
            cum_nesting_weight += len(delim_stack)
            if len(delim_stack) > max_nesting_depth or cum_nesting_weight > max_cumulative_nesting_weight:
                issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", f"Delimiter/cumulative nesting budget exceeded (depth={len(delim_stack)}, weight={cum_nesting_weight})", line_no))
                return {"ok": False, "issues": issues, "code_only": "", "decl_count": 0, "has_computational_decl": False}
            out.append(ch)
            i = j + 1
            continue

        if ch in close_set:
            if not delim_stack or delim_stack[-1][0] != ch:
                issues.append(("REJECT_MALFORMED_DECLARATION", f"Unbalanced closing delimiter '{ch}'", line_no))
                out.append(ch)
                i = j + 1
                continue
            delim_stack.pop()
            if interp_stack and ch == "}" and len(delim_stack) == interp_stack[-1]:
                interp_stack.pop()
                # Resume rest of interpolated string segment!
                out.append(" ")
                k = j + 1
                in_str_seg = True
                str_open_ln = line_no
                while k < n:
                    ck = norm[k]
                    if ck == "\\" and k + 1 < n:
                        if norm[k + 1] == "\n":
                            out.append(" \n")
                            line_no += 1
                        else:
                            out.append("  ")
                        k += 2
                        continue
                    if ck == "{":
                        interp_stack.append(len(delim_stack))
                        delim_stack.append(("}", line_no))
                        if len(delim_stack) > max_nesting_depth:
                            issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", f"Delimiter nesting depth exceeds {max_nesting_depth}", line_no))
                            return {"ok": False, "issues": issues, "code_only": "", "decl_count": 0, "has_computational_decl": False}
                        out.append(" ")
                        in_str_seg = False
                        k += 1
                        break
                    if ck == '"':
                        out.append(" ")
                        k += 1
                        in_str_seg = False
                        break
                    if ck == "\n":
                        out.append("\n")
                        line_no += 1
                    else:
                        out.append(" ")
                    k += 1
                if in_str_seg:
                    issues.append(("REJECT_UNTERMINATED_LEXER", "Unclosed interpolated string tail at EOF", str_open_ln))
                i = k
                continue
            out.append(ch)
            i = j + 1
            continue

        out.append(tok)
        i = j + len(tok)

    if not _use_galois_lex:
        if delim_stack:
            exp_cl, open_ln = delim_stack[-1]
            code_tag = "REJECT_UNTERMINATED_ATTRIBUTE" if exp_cl == "]" else "REJECT_MALFORMED_DECLARATION"
            issues.append((code_tag, f"Unclosed delimiter expecting '{exp_cl}' opened at line {open_ln}", open_ln))
        code_only = "".join(out)
    if not code_only.strip():
        issues.append(("REJECT_EMPTY_LEAN_SOURCE", "Comment-only or empty Lean 4 source", 1))
        return {"ok": False, "issues": issues, "code_only": code_only, "decl_count": 0, "has_computational_decl": False}

    issues.extend(_audit_unicode_combining_and_mixed_script(code_only, guillemet_spans))

    # Structural scope & declaration validation on balanced code_only
    first_nonws = code_only.lstrip()
    if first_nonws.startswith(":="):
        issues.append(("REJECT_MALFORMED_DECLARATION", "Stray top-level ':=' at start of file", 1))

    # Legacy Lean 3 'constant <name> : ...'
    m_const = re.search(r"(?m)^\s*(?:(?:private|protected|public|noncomputable|scoped|local|unsafe)\s+)*constant\b", code_only)
    if m_const is not None:
        ln_c = code_only[: m_const.start()].count("\n") + 1
        issues.append(("REJECT_NONSTANDARD_AXIOM", "Legacy 'constant' axiom declaration is forbidden", ln_c))

    # Scope balance (namespace / section / mutual vs end) & declaration inventory
    scope_frames: List[Tuple[str, str, int]] = []
    has_import = False
    comp_decl_count = 0
    total_decl_count = 0
    declared_short_names: Set[str] = set()
    print_axiom_targets: List[Tuple[str, int]] = []

    _flat_co_for_scopes = re.sub(r"\u00ab[^\u00ab\u00bb]+\u00bb", lambda mm: "«" + re.sub(r"[\n\r\x0b\x0c\x1c\x1d\x1e\x85\u2028\u2029]", "_", mm.group(0)[1:-1]) + "»", code_only) if "«" in code_only else code_only
    lines_co = [ln.rstrip("\r") for ln in _flat_co_for_scopes.split("\n")]
    n_lines = len(lines_co)
    for idx_ln, raw_ln in enumerate(lines_co, 1):
        st = raw_ln.strip()
        if not st:
            continue
        if st.startswith(":="):
            issues.append(("REJECT_MALFORMED_DECLARATION", "Stray top-level ':=' at line start", idx_ln))
        if re.match(r"^(?:(?:public|private|meta)\s+)?import\b", st):
            has_import = True
            continue
        m_ns = re.match(rf"^namespace\s+({_IDENT_QUAL})\s*\Z", st)
        if m_ns:
            for seg in m_ns.group(1).split("."):
                scope_frames.append(("namespace", seg, idx_ln))
            continue
        m_sec = re.match(rf"^(?:(?:public|meta|noncomputable)\s+)?(section|mutual)(?:\s+({_IDENT_QUAL}))?\s*\Z", st)
        if m_sec:
            scope_frames.append((m_sec.group(1), m_sec.group(2) or "", idx_ln))
            continue
        m_end = re.match(rf"^end(?:\s+({_IDENT_QUAL}))?\s*\Z", st)
        if m_end:
            ename = m_end.group(1) or ""
            pops = len(ename.split(".")) if ename else 1
            if len(scope_frames) < pops:
                issues.append(("REJECT_MALFORMED_DECLARATION", f"Unmatched 'end {ename}' without open section/namespace", idx_ln))
                scope_frames.clear()
            else:
                if ename and scope_frames[-1][0] == "mutual":
                    issues.append(("REJECT_MALFORMED_DECLARATION", f"Named 'end {ename}' cannot close 'mutual' block opened at line {scope_frames[-1][2]}", idx_ln))
                for _ in range(pops):
                    scope_frames.pop()
            continue
        m_pa = re.match(rf"^#print\s+axioms\s+({_IDENT_QUAL})", st)
        if m_pa:
            _pa_s = [_unwrap_guillemets_local(x) for x in re.findall(_IDENT_SEG, m_pa.group(1))]
            print_axiom_targets.append((_pa_s[-1] if _pa_s else m_pa.group(1).rsplit(".", 1)[-1], idx_ln))
            continue

    for kind_sc, name_sc, ln_sc in scope_frames:
        if kind_sc == "section" and name_sc:
            issues.append(("REJECT_MALFORMED_DECLARATION", f"Unclosed named 'section {name_sc}' at EOF", ln_sc))
        elif kind_sc == "mutual":
            issues.append(("REJECT_MALFORMED_DECLARATION", "Unclosed 'mutual' block without matching 'end' at EOF", ln_sc))

    # Token-level declaration header & body completeness scan
    toks, _tmeta = tokenize_lean_code_only(code_only)
    nt = len(toks)
    ti = 0
    line_pfx: List[LeanToken] = []
    _DECL_KWS = frozenset({"theorem", "lemma", "def", "abbrev", "example", "axiom", "opaque", "structure", "inductive", "class", "instance"})
    _NAMED_DECL_KWS = frozenset({"theorem", "lemma", "def", "abbrev", "axiom", "opaque", "structure", "inductive", "class"})
    _COMP_DECL_KWS = frozenset({"theorem", "lemma", "def", "abbrev", "example", "axiom", "opaque", "instance"})

    while ti < nt:
        tk = toks[ti]
        if tk.kind == "NEWLINE":
            line_pfx = []
            ti += 1
            continue
        if tk.kind == "IDENT" and tk.text in _DECL_KWS:
            ok_pfx, _ = _prefix_tokens_allow_decl(line_pfx)
            if ok_pfx:
                kw = tk.text
                total_decl_count += 1
                if total_decl_count > max_decl_count:
                    issues.append(("REJECT_RESOURCE_BUDGET_EXCEEDED", f"Declaration count exceeds {max_decl_count} budget", tk.line))
                    return {"ok": False, "issues": issues, "code_only": code_only, "decl_count": total_decl_count, "has_computational_decl": comp_decl_count > 0}
                if kw in _COMP_DECL_KWS:
                    comp_decl_count += 1
                # Advance past blank/newline tokens to find declaration name (if named)
                nj = ti + 1
                while nj < nt and toks[nj].kind == "NEWLINE":
                    nj += 1
                body_scan_start = tk.end
                if kw in _NAMED_DECL_KWS:
                    qn = _consume_qualified_ident(toks, nj)
                    if qn is None or qn[0].split(".", 1)[0] in _DECL_KWS:
                        issues.append(("REJECT_MALFORMED_DECLARATION", f"Missing or invalid identifier after '{kw}'", tk.line))
                        line_pfx.append(tk)
                        ti += 1
                        continue
                    q_text, _, q_end, next_ti = qn
                    _qs_d = [_unwrap_guillemets_local(x).replace("\n", "_") for x in re.findall(_IDENT_SEG, q_text)]
                    short_q = _qs_d[-1] if _qs_d else _unwrap_guillemets_local(q_text).replace("\n", "_").rsplit(".", 1)[-1]
                    declared_short_names.add(short_q)
                    body_scan_start = q_end
                else:
                    next_ti = nj

                # Determine slice up to next top-level declaration/command to verify body presence
                if kw in ("theorem", "lemma", "def", "abbrev", "example"):
                    # Scan forward in code_only from body_scan_start at depth 0 for ':=' / 'where' / '|'
                    d0 = 0
                    p_scan = body_scan_start
                    seen_c = False
                    pend_let = 0
                    found_body_delim = ""
                    delim_end_pos = -1
                    while p_scan < len(code_only):
                        cc = code_only[p_scan]
                        if cc in "([{⦃":
                            d0 += 1
                        elif cc in ")]}⦄":
                            d0 = max(0, d0 - 1)
                        elif d0 == 0:
                            if cc == "\n":
                                # Stop if next line starts a new top-level declaration or command!
                                m_nxt = _TOP_BOUNDARY_AFTER_NL_RE.match(code_only, p_scan + 1)
                                if m_nxt is not None:
                                    break
                                # Pattern-matching equation arm '| pat => rhs'
                                m_arm = _EQN_ARM_LINE_RE.match(code_only, p_scan + 1)
                                if m_arm is not None and (seen_c or kw in ("def", "abbrev")):
                                    found_body_delim = "|"
                                    delim_end_pos = p_scan + 1
                                    break
                            if seen_c and cc in ("l", "h"):
                                for _lkw in ("let", "have"):
                                    _ll = len(_lkw)
                                    if (
                                        code_only[p_scan : p_scan + _ll] == _lkw
                                        and (p_scan == 0 or not _is_ident_cont_cp(code_only[p_scan - 1]))
                                        and (p_scan + _ll >= len(code_only) or not _is_ident_cont_cp(code_only[p_scan + _ll]))
                                    ):
                                        pend_let += 1
                                        break
                            if cc == ":" and p_scan + 1 < len(code_only) and code_only[p_scan + 1] == "=":
                                if pend_let > 0:
                                    pend_let -= 1
                                    p_scan += 2
                                    continue
                                found_body_delim = ":="
                                delim_end_pos = p_scan + 2
                                break
                            if cc == ":":
                                seen_c = True
                            if cc == "|" and (seen_c or kw in ("def", "abbrev")) and re.match(r"\|\s*[^|\n]+?=>", code_only[p_scan : p_scan + 256]):
                                found_body_delim = "|"
                                delim_end_pos = p_scan
                                break
                            if kw in ("def", "instance") and cc == "w" and code_only[p_scan : p_scan + 5] == "where":
                                if (p_scan == 0 or not _is_ident_cont_cp(code_only[p_scan - 1])) and (
                                    p_scan + 5 >= len(code_only) or not _is_ident_cont_cp(code_only[p_scan + 5])
                                ):
                                    found_body_delim = "where"
                                    delim_end_pos = p_scan + 5
                                    break
                        p_scan += 1

                    if not found_body_delim:
                        issues.append(("REJECT_MALFORMED_DECLARATION", f"Bodyless or truncated '{kw}' declaration missing ':='", tk.line))
                    elif found_body_delim == ":=":
                        # Ensure RHS after ':=' is non-empty before EOF or next top-level command (use _gx['with_strings'] when Galois lex blanked string literals)
                        m_stop = _TOP_BOUNDARY_MULTILINE_RE.search(code_only, delim_end_pos)
                        _stop_idx = m_stop.start() if m_stop else len(code_only)
                        _rhs_src = _gx["with_strings"] if (_use_galois_lex and len(_gx.get("with_strings", "")) == len(code_only)) else code_only
                        rhs_slice = _rhs_src[delim_end_pos:_stop_idx].strip()
                        if not rhs_slice:
                            issues.append(("REJECT_MALFORMED_DECLARATION", f"Truncated '{kw}' declaration with empty body after ':='", tk.line))
                line_pfx.append(tk)
                ti = max(ti + 1, next_ti)
                continue
        line_pfx.append(tk)
        ti += 1

    if not has_import and print_axiom_targets:
        for pa_short, pa_ln in print_axiom_targets:
            clean_pa = pa_short.replace("«", "").replace("»", "")
            if clean_pa not in declared_short_names and pa_short not in declared_short_names:
                issues.append(("REJECT_LOW_PRINT_AXIOMS_COVERAGE", f"'#print axioms {pa_short}' references undeclared identifier", pa_ln))

    if require_computational_decl and comp_decl_count == 0:
        issues.append(("REJECT_EMPTY_LEAN_SOURCE", "No theorem, lemma, def, abbrev, example, instance, or axiom declarations found", 1))

    return {
        "ok": len(issues) == 0,
        "issues": issues,
        "code_only": code_only,
        "decl_count": total_decl_count,
        "has_computational_decl": comp_decl_count > 0,
    }


_BC_STEP_RE = re.compile(r"/-|-/|\n")
_EQN_ARM_LINE_RE = re.compile(r"[ \t]*\|(?!\|)[^\n]*=>")
_TOP_BOUNDARY_AFTER_NL_RE = re.compile(
    r"[ \t]*(?:(?:@\[[^\]]*\]\s*|(?:private|protected|public|noncomputable|meta|scoped|local|unsafe|partial|nonrec)\s+)*"
    r"(?:theorem|lemma|def|abbrev|example|axiom|opaque|structure|inductive|class|instance)\b"
    r"|(?:namespace|section|mutual|end|#print|#check|#eval|set_option|universe)\b)"
)
_TOP_BOUNDARY_MULTILINE_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:@\[[^\]]*\]\s*|(?:private|protected|public|noncomputable|meta|scoped|local|unsafe|partial|nonrec)\s+)*"
    r"(?:theorem|lemma|def|abbrev|example|axiom|opaque|structure|inductive|class|instance)\b"
    r"|(?:namespace|section|mutual|end|#print|#check|#eval|set_option|universe)\b)"
)
