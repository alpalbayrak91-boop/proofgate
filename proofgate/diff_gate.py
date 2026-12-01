# SPDX-License-Identifier: MIT
r"""ProofGate DiffGate v2.3: Hardened Lean 4 PR Specification Diff Gate.

Closes D1..D8, PG-DL-U1..U3/U6, and PG-DG-V23-D1..D4:
  PG-DL-U1: Multiline @[...] attribute-prefixed theorem visibility + fail-closed REJECT_UNTERMINATED_ATTRIBUTE
  PG-DL-U2: Rightward-greedy quantifier scope (`forall`/`exists` vs `->` and `<->` at all nesting depths)
  PG-DL-U3: Canonicalize ASCII `<->` to `↔` prior to `->` replacement + `↔` (20) < `→` (25) precedence
  PG-DL-U6: Pure `co_names == ()` 111-singleton supermodular gate (`555` IS_OP, `0` BINARY_SUBSCR, `0` dunders)
  PG-DG-V23-D1: Disambiguate `|x - y|` absolute-value/cardinality bars from `| pat =>` equation-compiler arms
  PG-DG-V23-D2: Peel inline/multiline `open ... in`, `set_option ... in`, and ephemeral `include/omit ... in`
  PG-DG-V23-D3: Strip & alpha-canonicalize `.{u, v}` universe level binders without term-binder capture
  PG-DG-V23-D4: Full 5-edge C_5 ring supermodular Hessian `[2, 2, 2, 2, 2]` with asymmetric positive slopes
Zero chr(36) policy compliant (USD only).
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
import re
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

_IDENT_SEG_RE = r"(?:\u00ab[^\u00bb\n]+\u00bb|[A-Za-z_][A-Za-z0-9_']*)"
_IDENT_QUAL_RE = rf"{_IDENT_SEG_RE}(?:\.{_IDENT_SEG_RE})*"
_IMMORTAL_INTS: Tuple[int, ...] = tuple(range(-5, 106))
_LEAN_KEYWORDS: frozenset[str] = frozenset({
    "forall", "exists", "fun", "let", "have", "in", "if", "then", "else",
    "match", "with", "by", "do", "where", "Prop", "Type", "Sort", "max", "imax",
})
_TOP_LEVEL_DECL_LINE_RE = re.compile(
    r"^(?:(?:@\[[^\]]*\]\s*)*(?:(?:open|set_option|include|omit)\b.*?\bin\s+)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|namespace|section|mutual|end|#))\b"
)
_PROP_STOP_OPS: Tuple[str, ...] = (
    ":=", "<->", "->", "↔", "→", "∧", "/\\", "∨", "\\/", "≠", "!=", "≤", "<=", "≥", ">=", "=", "<", ">", "∀", "∃",
)


@dataclass(frozen=True)
class TheoremSpec:
    fqn: str
    short_name: str
    namespace: str
    is_private: bool
    line: int
    start_offset: int
    end_offset: int
    canonical_prop: str
    raw_signature: str
    attributes: Tuple[str, ...] = ()
    included_vars: Tuple[str, ...] = ()
    universe_params: Tuple[str, ...] = ()
    signature_terminated: bool = True


TheoremSpecV2 = TheoremSpec


@dataclass(frozen=True)
class LeanDiffResult:
    verdict: str
    primary_code: str
    violations: List[str]
    unchanged: List[Dict[str, Any]]
    moved: List[Dict[str, Any]]
    renamed: List[Dict[str, Any]]
    dropped: List[Dict[str, Any]]
    added: List[Dict[str, Any]]
    statement_changed: List[Dict[str, Any]]
    findings: List[Dict[str, Any]] = field(default_factory=list)

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


LeanDiffResultV2 = LeanDiffResult


def lex_lean_source_v2(src: str) -> Dict[str, Any]:
    """Offset-preserving Lean 4 lexer handling nested /- -/, --, '...' char literals, r#\"...\"#, s!/m!\"...{...}\"."""
    n = len(src)
    i = 0
    block_depth = 0
    frames: List[List[Any]] = []
    code_only: List[str] = []
    unterminated = 0
    invisible_unicode: List[str] = []

    for ch in src:
        cp = ord(ch)
        if cp in (0x00AD, 0x034F, 0x061C, 0x180E, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2060, 0xFEFF):
            invisible_unicode.append(f"U+{cp:04X}")
        elif 0x202A <= cp <= 0x202E or 0x2066 <= cp <= 0x2069:
            invisible_unicode.append(f"BIDI_U+{cp:04X}")
        elif 0xFE00 <= cp <= 0xFE0F or 0xE0000 <= cp <= 0xE007F:
            invisible_unicode.append(f"TAG_U+{cp:05X}")

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if (i + 1) < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                code_only.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                code_only.append("  ")
                i += 2
                continue
            code_only.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if frames and frames[-1][0]:
            if ch == "\\" and i + 1 < n:
                code_only.append(" " + ("\n" if src[i + 1] == "\n" else " "))
                i += 2
                continue
            if ch == "{" and nxt == "{":
                code_only.append("  ")
                i += 2
                continue
            if ch == "{":
                frames[-1][0] = False
                frames[-1][1] = 1
                code_only.append("{")
                i += 1
                continue
            if ch == '"':
                frames.pop()
                code_only.append('"')
                i += 1
                continue
            code_only.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            code_only.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                code_only.append(" ")
                i += 1
            continue

        if ch == "\u00ab":
            j = i + 1
            while j < n and src[j] != "\u00bb" and src[j] != "\n":
                j += 1
            if j < n and src[j] == "\u00bb":
                code_only.append(src[i : j + 1])
                i = j + 1
            else:
                unterminated += 1
                code_only.append(src[i:j])
                i = j
            continue

        prev_ch = src[i - 1] if i > 0 else " "
        if (ch.isalpha() or ch == "_") and not (prev_ch.isalnum() or prev_ch in "_'"):
            k_id = i
            while k_id < n and (src[k_id].isalnum() or src[k_id] in "_'"):
                k_id += 1
            if k_id < n and src[k_id] == "!":
                k = k_id + 1
                mid: List[str] = []
                while k < n and src[k].isspace():
                    mid.append("\n" if src[k] == "\n" else " ")
                    k += 1
                if k < n and src[k] == '"':
                    code_only.append(" " * (k_id + 1 - i) + "".join(mid) + " ")
                    frames.append([True, 0])
                    i = k + 1
                    continue

        if ch == "'" and not (prev_ch.isalnum() or prev_ch in "_'"):
            if nxt == "\\" and (i + 2) < n:
                esc_k = src[i + 2]
                adv = 6 if esc_k == "x" else (8 if esc_k == "u" else 4)
                if (i + adv - 1) < n and src[i + adv - 1] == "'":
                    tag_ch = chr(0x0180 + (ord(esc_k) & 0x7F))
                    code_only.append("'" + tag_ch + ("_" * (adv - 3)) + "'")
                    i += adv
                    continue
            elif nxt not in ("", "'", "\\", "\n") and (i + 2) < n and src[i + 2] == "'":
                safe_inner = nxt if nxt.isalnum() else chr(0x0100 + (ord(nxt) & 0x7F))
                code_only.append("'" + safe_inner + "'")
                i += 3
                continue

        if ch == "r" and nxt == "#" and not (prev_ch.isalnum() or prev_ch in "_'"):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                ep = src.find(closing, j)
                if ep == -1:
                    unterminated += 1
                    code_only.append("".join("\n" if x == "\n" else " " for x in src[i:]))
                    break
                seg = src[i : ep + len(closing)]
                code_only.append('"' + "".join("\n" if x == "\n" else " " for x in seg[1:-1]) + '"')
                i = ep + len(closing)
                continue

        if ch == '"':
            j = i + 1
            closed = False
            while j < n:
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    closed = True
                    break
                j += 1
            if not closed:
                unterminated += 1
            seg = src[i:j]
            code_only.append('"' + "".join("\n" if x == "\n" else " " for x in seg[1 : (-1 if closed else None)]) + ('"' if closed else ""))
            i = j
            continue

        if frames:
            if ch == "{":
                frames[-1][1] += 1
            elif ch == "}":
                frames[-1][1] -= 1
                if frames[-1][1] == 0:
                    frames[-1][0] = True
            code_only.append(ch)
            i += 1
            continue

        code_only.append(ch)
        i += 1

    if frames or block_depth > 0:
        unterminated += 1

    return {
        "code_only": "".join(code_only),
        "unterminated": unterminated,
        "invisible_unicode": sorted(set(invisible_unicode)),
    }


def _unwrap_guillemets(s: str) -> str:
    return re.sub(r"\u00ab([^\u00bb\n]+)\u00bb", r"\1", s)


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        matched = True
        for idx, c in enumerate(s):
            if c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    matched = False
                    break
        if matched and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _canonicalize_ops(text: str) -> str:
    """PG-DL-U3 fix: canonicalize `<->` to `↔` strictly before `->` to `→`."""
    s = text.strip()
    s = s.replace("<->", "↔")
    s = s.replace("->", "→")
    s = re.sub(r"\bforall\b", "∀", s)
    s = re.sub(r"\bexists\b", "∃", s)
    s = s.replace("/\\", "∧")
    s = s.replace("\\/", "∨")
    s = s.replace("<=", "≤").replace(">=", "≥").replace("!=", "≠")
    s = re.sub(r"\bNot\s+", "¬", s)
    s = re.sub(r"\s+", " ", s)
    return s.strip()


_UNIV_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_\u2080-\u2089']*\Z")
_ANON_UNIV_STAR_RE = re.compile(r"\b(Type|Sort)\s*\*(?![A-Za-z0-9_'])")


def _desugar_anonymous_universe_stars(sig: str) -> str:
    idx = [0]

    def _repl(m: re.Match[str]) -> str:
        k = idx[0]
        idx[0] += 1
        return f"{m.group(1)} __pg_ustar_{k}"

    return _ANON_UNIV_STAR_RE.sub(_repl, sig)


def _build_universe_alpha_env(sig: str, declared_univ_params: Sequence[str] = ()) -> Dict[str, str]:
    """Bind universe level variables (`Type u`, `Sort v`, `Category.{v}`) to `~u0`, `~u1`, ... in first-use order."""
    candidates: Set[str] = {u for u in declared_univ_params if _UNIV_IDENT_RE.match(u)}
    for m_ts in re.finditer(r"\b(?:Type|Sort)\s+([A-Za-z_][A-Za-z0-9_\u2080-\u2089']*)\b", sig):
        tok = m_ts.group(1)
        if tok not in _LEAN_KEYWORDS:
            candidates.add(tok)
    for m_br in re.finditer(r"\.\{\s*([^}]+)\}", sig):
        for tok in re.split(r"[,\s]+", m_br.group(1)):
            t_s = tok.strip()
            if t_s and t_s not in _LEAN_KEYWORDS and _UNIV_IDENT_RE.match(t_s) and not t_s.isdigit():
                candidates.add(t_s)
    if not candidates:
        return {}
    ordered: List[str] = []
    seen: Set[str] = set()
    for m_tok in re.finditer(r"[A-Za-z_][A-Za-z0-9_\u2080-\u2089']*", sig):
        tok = m_tok.group(0)
        if tok in candidates and tok not in seen:
            seen.add(tok)
            ordered.append(tok)
    for u in declared_univ_params:
        if u in candidates and u not in seen:
            seen.add(u)
            ordered.append(u)
    return {u: f"~u{idx}" for idx, u in enumerate(ordered)}


def _peel_universe_params(sig: str) -> Tuple[Tuple[str, ...], str]:
    """PG-DG-V23-D3 & PG02-V23-D4 fix: peel leading `.{u, v}` universe level binders before scanning term binders."""
    s = sig.lstrip()
    if not s.startswith(".{"):
        return (), sig
    depth = 1
    j = 2
    n = len(s)
    while j < n and depth > 0:
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
        j += 1
    if depth != 0:
        return (), sig
    inner = s[2 : j - 1]
    uparams = tuple(
        tok
        for tok in re.split(r"[\s,]+", inner.strip())
        if tok and _UNIV_IDENT_RE.match(tok)
    )
    return uparams, s[j:]


_strip_leading_universe_params = _peel_universe_params


def _extract_binder_groups(sig: str) -> Tuple[List[Tuple[str, str]], str]:
    _, rem_sig = _peel_universe_params(sig)
    binders: List[Tuple[str, str]] = []
    i = 0
    n = len(rem_sig)
    while i < n:
        while i < n and rem_sig[i].isspace():
            i += 1
        if i >= n:
            break
        ch = rem_sig[i]
        if ch == ":":
            return binders, rem_sig[i + 1 :].strip()
        if ch in "({[⦃":
            close = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}[ch]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if rem_sig[j] == ch:
                    depth += 1
                elif rem_sig[j] == close:
                    depth -= 1
                j += 1
            binders.append((ch, rem_sig[i + 1 : j - 1].strip()))
            i = j
            continue
        i += 1
    return binders, ""


def _split_top_level_iff(expr: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    in_quant = False
    buf: List[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{⦃":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and (not in_quant) and ch in ("∀", "∃"):
            in_quant = True
            buf.append(ch)
            i += 1
        elif depth == 0 and (not in_quant) and ch == "↔":
            parts.append("".join(buf).strip())
            buf = []
            i += 1
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _split_top_level_arrows(expr: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    in_quant = False
    buf: List[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{⦃":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and (not in_quant) and ch in ("∀", "∃"):
            in_quant = True
            buf.append(ch)
            i += 1
        elif depth == 0 and (not in_quant) and ch == "→":
            parts.append("".join(buf).strip())
            buf = []
            i += 1
        elif depth == 0 and (not in_quant) and ch == "-" and i + 1 < n and expr[i + 1] == ">":
            parts.append("".join(buf).strip())
            buf = []
            i += 2
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _is_pattern_match_pipe(code: str, pipe_pos: int, start: int) -> bool:
    """PG-DG-V23-D1 fix: True iff `code[pipe_pos]` starts a top-level `| pat =>` match arm,
    never an absolute-value/norm/cardinality bar `|x - y|` inside a theorem proposition.
    """
    n = len(code)
    prev_ch = code[pipe_pos - 1] if pipe_pos > start else " "
    next_ch = code[pipe_pos + 1] if pipe_pos + 1 < n else " "
    if prev_ch not in " \t\r\n" or next_ch in "|>":
        return False
    tight_open_bar = next_ch not in " \t\r\n"

    depth = 0
    j = pipe_pos + 1
    while j < n:
        ch = code[j]
        if ch in "([{⦃":
            depth += 1
            j += 1
            continue
        if ch in ")]}⦄":
            if depth == 0:
                return False
            depth -= 1
            j += 1
            continue
        if depth == 0:
            if ch == "|" and tight_open_bar:
                return False
            if code.startswith("=>", j):
                return True
            for stop_tok in _PROP_STOP_OPS:
                if code.startswith(stop_tok, j):
                    return False
            if (ch.isalpha() or ch == "_") and (j == 0 or not (code[j - 1].isalnum() or code[j - 1] in "_'")):
                k = j + 1
                while k < n and (code[k].isalnum() or code[k] in "_'"):
                    k += 1
                kw = code[j:k]
                if kw in ("forall", "exists", "fun", "match", "with", "where", "by", "let", "have"):
                    return False
                j = k
                continue
            if ch == "\n":
                line_start = j + 1
                line_end = code.find("\n", line_start)
                if line_end == -1:
                    line_end = n
                next_line = code[line_start:line_end]
                if next_line and not next_line[0].isspace() and _TOP_LEVEL_DECL_LINE_RE.match(next_line):
                    return False
        j += 1
    return False


def _find_top_level_sig_end(code: str, start: int) -> Tuple[int, str]:
    depth = 0
    i = start
    n = len(code)
    seen_colon = False
    while i < n:
        ch = code[i]
        if ch in "([{⦃":
            depth += 1
            i += 1
            continue
        if ch in ")]}⦄":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if ch == ":" and i + 1 < n and code[i + 1] == "=":
                return i, ":="
            if ch == ":":
                seen_colon = True
            if seen_colon and ch == "|" and _is_pattern_match_pipe(code, i, start):
                return i, "|"
            if seen_colon and code[i : i + 5] == "where":
                prev_ok = (i == 0 or not (code[i - 1].isalnum() or code[i - 1] in "_'"))
                next_ok = (i + 5 >= n or not (code[i + 5].isalnum() or code[i + 5] in "_'"))
                if prev_ok and next_ok:
                    return i, "where"
            if ch == "\n":
                line_start = i + 1
                line_end = code.find("\n", line_start)
                if line_end == -1:
                    line_end = n
                next_line = code[line_start:line_end]
                if next_line and not next_line[0].isspace() and _TOP_LEVEL_DECL_LINE_RE.match(next_line):
                    return -1, ""
        i += 1
    return -1, ""


def _parse_leading_quantifier(expr: str, quant: str) -> Tuple[List[Tuple[str, str]], str]:
    s = _canonicalize_ops(_strip_outer_parens(expr))
    extracted: List[Tuple[str, str]] = []
    while s.startswith(quant):
        rest = s[1:].lstrip()
        depth = 0
        comma_idx = -1
        for idx, ch in enumerate(rest):
            if ch in "([{⦃":
                depth += 1
            elif ch in ")]}⦄":
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ",":
                comma_idx = idx
                break
        if comma_idx == -1:
            break
        binder_chunk = rest[:comma_idx].strip()
        body_chunk = rest[comma_idx + 1 :].strip()
        if binder_chunk.startswith("(") or binder_chunk.startswith("{") or binder_chunk.startswith("["):
            sub_binders, rem = _extract_binder_groups(binder_chunk + " :")
            if sub_binders and not rem:
                for kind, inner in sub_binders:
                    extracted.append((kind, inner))
            else:
                extracted.append(("(", binder_chunk))
        else:
            extracted.append(("(", binder_chunk))
        s = _canonicalize_ops(_strip_outer_parens(body_chunk))
    return extracted, s


def _normalize_leaf_expr(
    expr: str,
    env: Dict[str, str],
    counter_box: List[int],
    univ_env: Optional[Dict[str, str]] = None,
) -> str:
    s = _canonicalize_ops(_strip_outer_parens(expr))
    if not s:
        return ""
    u_env = univ_env if univ_env is not None else {}

    if s.startswith("∀") or s.startswith("∃"):
        q = s[0]
        q_binders, q_body = _parse_leading_quantifier(s, q)
        if q_binders:
            child_env = dict(env)
            b_parts: List[str] = []
            for kind, inner in q_binders:
                ci = _canonicalize_ops(inner)
                if ":" in ci:
                    lhs, rhs = ci.split(":", 1)
                    rhs_norm = _normalize_arrow_chain(rhs, child_env, counter_box, u_env)
                    names = [t for t in lhs.strip().split() if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", t)]
                    for nm in names:
                        if nm == "_":
                            b_parts.append(f"{kind}_:{rhs_norm}")
                        else:
                            cv = f"~b{counter_box[0]}"
                            counter_box[0] += 1
                            child_env[nm] = cv
                            tag = "(" if kind in ("(", "⦃") else kind
                            b_parts.append(f"{tag}{cv}:{rhs_norm})")
                else:
                    b_parts.append(f"{kind}{_normalize_arrow_chain(ci, child_env, counter_box, u_env)}")
            body_norm = _normalize_arrow_chain(q_body, child_env, counter_box, u_env)
            return f"{q}{''.join(b_parts)},{body_norm}"

    out: List[str] = []
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "(":
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if s[j] == "(":
                    depth += 1
                elif s[j] == ")":
                    depth -= 1
                j += 1
            inner = s[i + 1 : j - 1]
            norm_inner = _normalize_arrow_chain(inner, env, counter_box, u_env)
            out.append(f"({norm_inner})")
            i = j
            continue
        if ch.isalpha() or ch == "_":
            prev_dot = i > 0 and s[i - 1] == "."
            j = i + 1
            while j < n and (s[j].isalnum() or s[j] in "_'" or ("\u2080" <= s[j] <= "\u2089")):
                j += 1
            tok = s[i:j]
            if (not prev_dot) and tok in env:
                out.append(env[tok])
            elif (not prev_dot) and tok in u_env:
                out.append(u_env[tok])
            elif (not prev_dot) and tok in _LEAN_KEYWORDS:
                out.append(tok)
            else:
                out.append(f"~f{tok}")
            i = j
            continue
        out.append(ch)
        i += 1

    joined = "".join(out)
    joined = re.sub(r"\s*([→↔∧∨=≠≤≥<>+\-*/,:()\[\]{}|∣])\s*", r"\1", joined)
    return joined


def _normalize_arrow_chain(
    expr: str,
    env: Dict[str, str],
    counter_box: List[int],
    univ_env: Optional[Dict[str, str]] = None,
) -> str:
    s = _canonicalize_ops(_strip_outer_parens(expr))
    if not s:
        return ""
    if s.startswith("∀") or s.startswith("∃"):
        return _normalize_leaf_expr(s, env, counter_box, univ_env)

    iffs = _split_top_level_iff(s)
    if len(iffs) > 1:
        iff_parts: List[str] = []
        for idx, iseg in enumerate(iffs):
            is_last_iff = (idx == len(iffs) - 1)
            iu = _canonicalize_ops(_strip_outer_parens(iseg))
            norm_iseg = _normalize_arrow_chain(iu, env, counter_box, univ_env)
            if (not is_last_iff) and (len(_split_top_level_iff(iu)) > 1 or iu.startswith("∀") or iu.startswith("∃")):
                iff_parts.append(f"({norm_iseg})")
            else:
                iff_parts.append(norm_iseg)
        return "↔".join(iff_parts)

    arrows = _split_top_level_arrows(s)
    if len(arrows) <= 1:
        return _normalize_leaf_expr(s, env, counter_box, univ_env)

    rendered: List[str] = []
    for idx, seg in enumerate(arrows):
        is_last = (idx == len(arrows) - 1)
        seg_unwrapped = _canonicalize_ops(_strip_outer_parens(seg))
        seg_has_iff = len(_split_top_level_iff(seg_unwrapped)) > 1
        seg_has_arrow_or_quant = (
            seg_has_iff
            or len(_split_top_level_arrows(seg_unwrapped)) > 1
            or seg_unwrapped.startswith("∀")
            or seg_unwrapped.startswith("∃")
        )
        norm_seg = _normalize_arrow_chain(seg_unwrapped, env, counter_box, univ_env)
        if seg_has_iff or ((not is_last) and seg_has_arrow_or_quant):
            rendered.append(f"({norm_seg})")
        else:
            rendered.append(norm_seg)
    return "→".join(rendered)


def _alpha_normalize_expr(expr: str, env: Dict[str, str]) -> str:
    return _normalize_arrow_chain(expr, dict(env), [len(env)])


def alpha_canonicalize_signature(
    raw_sig: str,
    extra_binders: Sequence[Tuple[str, str]] = (),
    extra_universes: Sequence[str] = (),
    univ_params: Sequence[str] = (),
) -> str:
    uparams, sig_no_univ = _peel_universe_params(raw_sig)
    sig_no_univ = _desugar_anonymous_universe_stars(sig_no_univ)
    merged_univ = tuple(dict.fromkeys(list(extra_universes) + list(univ_params) + list(uparams)))
    univ_env: Dict[str, str] = _build_universe_alpha_env(sig_no_univ, merged_univ)

    binders, ret_type = _extract_binder_groups(sig_no_univ)
    leading_binders, clean_ret = _parse_leading_quantifier(ret_type, "∀")
    all_binders = list(extra_binders) + list(binders) + leading_binders

    env: Dict[str, str] = {}
    counter_box: List[int] = [0]
    parts: List[str] = []

    for kind, inner in all_binders:
        clean_inner = _canonicalize_ops(inner)
        if ":" in clean_inner:
            lhs, rhs = clean_inner.split(":", 1)
            rhs_norm = _normalize_arrow_chain(rhs, env, counter_box, univ_env)
            names = [t for t in lhs.strip().split() if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", t)]
            if not names:
                parts.append(f"{kind}{_normalize_arrow_chain(clean_inner, env, counter_box, univ_env)}")
                continue
            for nm in names:
                if nm == "_":
                    parts.append(f"{kind}_:{rhs_norm}")
                    continue
                canon_var = f"~b{counter_box[0]}"
                counter_box[0] += 1
                env[nm] = canon_var
                tag = "(" if kind in ("(", "⦃") else kind
                parts.append(f"{tag}{canon_var}:{rhs_norm}")
        else:
            parts.append(f"{kind}{_normalize_arrow_chain(clean_inner, env, counter_box, univ_env)}")

    tail_joined = _normalize_arrow_chain(clean_ret, env, counter_box, univ_env)
    collapsed_parts: List[str] = []
    for idx, p in enumerate(parts):
        if p.startswith("(~b") and ":" in p:
            var_nm, typ_part = p[1:].split(":", 1)
            later = " ".join(parts[idx + 1 :]) + " " + tail_joined
            if not re.search(rf"(?<![A-Za-z0-9_']){re.escape(var_nm)}(?![A-Za-z0-9_'])", later):
                if "→" in typ_part or "↔" in typ_part or typ_part.startswith(("∀", "∃")):
                    collapsed_parts.append(f"({typ_part})")
                else:
                    collapsed_parts.append(typ_part)
                continue
        collapsed_parts.append(p)

    all_chain = collapsed_parts + ([tail_joined] if tail_joined else [])
    return "→".join(all_chain)


alpha_canonicalize_signature_v2 = alpha_canonicalize_signature


def _canonicalize_attr_text(chunks: Sequence[str]) -> str:
    joined = re.sub(r"\s+", " ", " ".join(c.strip() for c in chunks if c.strip())).strip()
    joined = re.sub(r"@\[\s+", "@[", joined)
    joined = re.sub(r"\s+\]\Z", "]", joined)
    return joined


def _peel_inline_attrs_and_in_commands(
    ln: str,
    col_cursor: int,
    ephemeral_inc: Set[str],
    ephemeral_omit: Set[str],
) -> Tuple[List[str], int, int, Optional[str]]:
    """Peel chained `@[...]`, `open ... in`, `set_option ... in`, `include ... in`, `omit ... in` prefixes.
    Returns `(inline_attrs, new_col_cursor, open_attr_depth, open_attr_chunk)`.
    """
    inline_attrs: List[str] = []
    n_ln = len(ln)
    inc_in_re = re.compile(r"^include\s+((?:[A-Za-z_][A-Za-z0-9_']*\s+)+)in(?:\s+|\Z)")
    omit_in_re = re.compile(r"^omit\s+((?:[A-Za-z_][A-Za-z0-9_']*\s+)+)in(?:\s+|\Z)")
    open_opt_in_re = re.compile(r"^(?:open|set_option)\b.*?\bin(?:\s+|\Z)")

    while col_cursor < n_ln:
        while col_cursor < n_ln and ln[col_cursor].isspace():
            col_cursor += 1
        if col_cursor >= n_ln:
            break
        if col_cursor + 1 < n_ln and ln[col_cursor] == "@" and ln[col_cursor + 1] == "[":
            d = 1
            j = col_cursor + 2
            while j < n_ln and d > 0:
                if ln[j] == "[":
                    d += 1
                elif ln[j] == "]":
                    d -= 1
                j += 1
            if d == 0:
                inline_attrs.append(_canonicalize_attr_text([ln[col_cursor:j]]))
                col_cursor = j
                continue
            return inline_attrs, n_ln, d, ln[col_cursor:].strip()

        rem = ln[col_cursor:]
        m_inc_in = inc_in_re.match(rem)
        if m_inc_in:
            for vnm in m_inc_in.group(1).split():
                ephemeral_inc.add(vnm)
                ephemeral_omit.discard(vnm)
            col_cursor += m_inc_in.end()
            continue
        m_omit_in = omit_in_re.match(rem)
        if m_omit_in:
            for vnm in m_omit_in.group(1).split():
                ephemeral_omit.add(vnm)
                ephemeral_inc.discard(vnm)
            col_cursor += m_omit_in.end()
            continue
        m_oo = open_opt_in_re.match(rem)
        if m_oo:
            col_cursor += m_oo.end()
            continue
        break

    return inline_attrs, col_cursor, 0, None


def extract_theorem_specs_v2(lean_source: str) -> Tuple[List[TheoremSpec], List[Dict[str, Any]]]:
    lex = lex_lean_source_v2(lean_source or "")
    code = lex["code_only"]
    lines = code.splitlines(keepends=True)
    line_starts: List[int] = []
    acc = 0
    for ln in lines:
        line_starts.append(acc)
        acc += len(ln)

    scope_stack: List[Dict[str, Any]] = [{"kind": "root", "name": "", "vars": {}, "included": set(), "universes": []}]
    ns_re = re.compile(rf"^\s*namespace\s+({_IDENT_QUAL_RE})\s*\Z")
    sec_re = re.compile(rf"^\s*(?:(?:public|meta|noncomputable)\s+)?(?:section|mutual)(?:\s+({_IDENT_QUAL_RE}))?\s*\Z")
    end_re = re.compile(rf"^\s*end(?:\s+({_IDENT_QUAL_RE}))?\s*\Z")
    univ_re = re.compile(r"^\s*universe\s+((?:[A-Za-z_][A-Za-z0-9_']*\s*)+)\Z")
    var_re = re.compile(r"^\s*variable\s+(.+)\Z")
    inc_sec_re = re.compile(r"^\s*include\s+((?:(?!\bin\b)[A-Za-z_][A-Za-z0-9_']*\s*)+)\Z")
    omit_sec_re = re.compile(r"^\s*omit\s+((?:(?!\bin\b)[A-Za-z_][A-Za-z0-9_']*\s*)+)\Z")
    thm_re = re.compile(
        rf"^(?P<mods>(?:(?:private|protected|public|noncomputable|meta|scoped|local)\s+)*)(?P<kind>theorem|lemma)\s+(?P<name>{_IDENT_QUAL_RE})\b"
    )

    pending_attrs: List[str] = []
    ephemeral_inc: Set[str] = set()
    ephemeral_omit: Set[str] = set()
    attr_depth = 0
    attr_buf: List[str] = []
    attr_open_line = 1
    attr_open_offset = 0
    specs: List[TheoremSpec] = []
    extraction_errors: List[Dict[str, Any]] = []

    if lex["unterminated"] > 0 or lex["invisible_unicode"]:
        extraction_errors.append({
            "code": "REJECT_UNTERMINATED_LEXER",
            "message": f"Unterminated Lean comment/string/guillemet (count={lex['unterminated']}) or invisible Unicode ({lex['invisible_unicode']})",
            "line": 1,
            "start_offset": 0,
            "end_offset": 0,
        })

    for idx, raw_ln in enumerate(lines):
        ln = raw_ln.rstrip("\r\n")
        col_cursor = 0
        n_ln = len(ln)

        if attr_depth > 0:
            j = 0
            while j < n_ln and attr_depth > 0:
                if ln[j] == "[":
                    attr_depth += 1
                elif ln[j] == "]":
                    attr_depth -= 1
                j += 1
            if attr_depth > 0:
                if ln.strip():
                    attr_buf.append(ln.strip())
                continue
            attr_buf.append(ln[:j].strip())
            pending_attrs.append(_canonicalize_attr_text(attr_buf))
            attr_buf = []
            col_cursor = j

        stripped_rem = ln[col_cursor:].strip()
        if not stripped_rem:
            continue

        if col_cursor == 0:
            m_ns = ns_re.match(ln)
            if m_ns:
                pending_attrs = []
                ephemeral_inc.clear()
                ephemeral_omit.clear()
                for seg in _unwrap_guillemets(m_ns.group(1)).split("."):
                    scope_stack.append({"kind": "ns", "name": seg, "vars": {}, "included": set(), "universes": []})
                continue
            m_sec = sec_re.match(ln)
            if m_sec:
                pending_attrs = []
                ephemeral_inc.clear()
                ephemeral_omit.clear()
                sname = _unwrap_guillemets(m_sec.group(1)) if m_sec.group(1) else ""
                scope_stack.append({"kind": "sec", "name": sname, "vars": {}, "included": set(), "universes": []})
                continue
            m_end = end_re.match(ln)
            if m_end:
                pending_attrs = []
                ephemeral_inc.clear()
                ephemeral_omit.clear()
                ename = _unwrap_guillemets(m_end.group(1)) if m_end.group(1) else ""
                pops = len(ename.split(".")) if ename else 1
                for _ in range(pops):
                    if len(scope_stack) > 1:
                        scope_stack.pop()
                continue
            m_univ = univ_re.match(ln)
            if m_univ:
                pending_attrs = []
                for unm in m_univ.group(1).split():
                    if unm not in scope_stack[-1]["universes"]:
                        scope_stack[-1]["universes"].append(unm)
                continue
            m_var = var_re.match(ln)
            if m_var:
                pending_attrs = []
                v_binders, _ = _extract_binder_groups(m_var.group(1) + " :")
                cur_frame = scope_stack[-1]
                for bkind, binner in v_binders:
                    if ":" in binner:
                        lhs_v, rhs_v = binner.split(":", 1)
                        for vnm in lhs_v.strip().split():
                            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", vnm):
                                cur_frame["vars"][vnm] = (bkind, f"{vnm} : {rhs_v.strip()}")
                continue
            m_inc = inc_sec_re.match(ln)
            if m_inc:
                pending_attrs = []
                cur_frame = scope_stack[-1]
                for vnm in m_inc.group(1).strip().split():
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", vnm):
                        cur_frame["included"].add(vnm)
                continue
            m_omit = omit_sec_re.match(ln)
            if m_omit:
                pending_attrs = []
                cur_frame = scope_stack[-1]
                for vnm in m_omit.group(1).strip().split():
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", vnm):
                        cur_frame["included"].discard(vnm)
                continue

        inline_attrs, col_cursor, open_d, open_chunk = _peel_inline_attrs_and_in_commands(
            ln, col_cursor, ephemeral_inc, ephemeral_omit
        )
        if open_d > 0 and open_chunk is not None:
            if inline_attrs:
                pending_attrs.extend(inline_attrs)
            attr_depth = open_d
            attr_buf = [open_chunk]
            attr_open_line = idx + 1
            attr_open_offset = line_starts[idx] + (n_ln - len(open_chunk))
            continue
        if col_cursor >= n_ln:
            if inline_attrs:
                pending_attrs.extend(inline_attrs)
            continue

        col_after_attrs = col_cursor
        rest_ln = ln[col_after_attrs:]
        m_thm = thm_re.match(rest_ln)
        if m_thm:
            all_attrs = tuple(pending_attrs + inline_attrs)
            pending_attrs = []
            name_end = line_starts[idx] + col_after_attrs + m_thm.end("name")
            term_pos, _ = _find_top_level_sig_end(code, name_end)
            if term_pos == -1:
                extraction_errors.append({
                    "code": "REJECT_UNPARSEABLE_THEOREM_SIGNATURE",
                    "message": f"Theorem '{_unwrap_guillemets(m_thm.group('name'))}' has no ':=' / '|' / 'where' terminator",
                    "line": idx + 1,
                    "start_offset": line_starts[idx] + col_after_attrs + m_thm.start("kind"),
                    "end_offset": name_end,
                })
                sig = ""
                terminated = False
            else:
                sig = code[name_end:term_pos]
                terminated = True

            uparams, sig_after_univ = _peel_universe_params(sig)
            raw_nm = _unwrap_guillemets(m_thm.group("name"))
            cur_ns = [f["name"] for f in scope_stack if f["kind"] == "ns"]
            ns_str = "" if raw_nm.startswith("_root_.") else ".".join(cur_ns)
            fqn = raw_nm[7:] if raw_nm.startswith("_root_.") else (".".join(cur_ns + [raw_nm]) if cur_ns else raw_nm)
            is_priv = bool(re.search(r"\bprivate\b", m_thm.group("mods") or ""))

            active_vars: Dict[str, Tuple[str, str]] = {}
            active_inc: Set[str] = set()
            scope_univs: List[str] = []
            for fr in scope_stack:
                active_vars.update(fr["vars"])
                active_inc.update(fr["included"])
                for u_s in fr["universes"]:
                    if u_s not in scope_univs:
                        scope_univs.append(u_s)
            active_inc = (active_inc | ephemeral_inc) - ephemeral_omit
            ephemeral_inc.clear()
            ephemeral_omit.clear()

            sig_tokens = set(re.findall(r"(?<!\.)\b[A-Za-z_][A-Za-z0-9_']*\b", sig_after_univ))
            extra_binders: List[Tuple[str, str]] = []
            used_inc_names: List[str] = []
            for vnm, btuple in active_vars.items():
                if vnm in active_inc or vnm in sig_tokens:
                    extra_binders.append(btuple)
                    used_inc_names.append(vnm)

            used_scope_univs = [u_s for u_s in scope_univs if u_s in sig_tokens and u_s not in uparams]
            canon = (
                alpha_canonicalize_signature(
                    sig,
                    extra_binders=extra_binders,
                    extra_universes=used_scope_univs,
                )
                if terminated
                else ""
            )
            if terminated and not canon:
                extraction_errors.append({
                    "code": "REJECT_EMPTY_THEOREM_SIGNATURE",
                    "message": f"Theorem '{fqn}' canonicalized to empty proposition",
                    "line": idx + 1,
                    "start_offset": line_starts[idx] + col_after_attrs + m_thm.start("kind"),
                    "end_offset": name_end,
                })

            specs.append(
                TheoremSpec(
                    fqn=fqn,
                    short_name=fqn.split(".")[-1],
                    namespace=ns_str,
                    is_private=is_priv,
                    line=idx + 1,
                    start_offset=line_starts[idx] + col_after_attrs + m_thm.start("kind"),
                    end_offset=name_end,
                    canonical_prop=canon,
                    raw_signature=sig.strip(),
                    attributes=all_attrs,
                    included_vars=tuple(used_inc_names),
                    universe_params=uparams,
                    signature_terminated=terminated,
                )
            )
        else:
            pending_attrs = []
            ephemeral_inc.clear()
            ephemeral_omit.clear()

    if attr_depth > 0:
        extraction_errors.append({
            "code": "REJECT_UNTERMINATED_ATTRIBUTE",
            "message": f"Unterminated @[...] attribute block starting at line {attr_open_line}",
            "line": attr_open_line,
            "start_offset": attr_open_offset,
            "end_offset": len(code),
        })

    return specs, extraction_errors


def extract_theorem_specs(lean_source: str) -> List[TheoremSpec]:
    specs, _ = extract_theorem_specs_v2(lean_source)
    return specs


def diff_lean_sources(
    base_source: str,
    head_source: str,
    *,
    include_private: bool = False,
    allow_drops: bool = False,
    allow_renames: bool = True,
) -> LeanDiffResult:
    raw_base, base_errs = extract_theorem_specs_v2(base_source)
    raw_head, head_errs = extract_theorem_specs_v2(head_source)
    base_specs = [t for t in raw_base if include_private or not t.is_private]
    head_specs = [t for t in raw_head if include_private or not t.is_private]

    unchanged: List[Dict[str, Any]] = []
    moved: List[Dict[str, Any]] = []
    renamed: List[Dict[str, Any]] = []
    dropped: List[Dict[str, Any]] = []
    added: List[Dict[str, Any]] = []
    statement_changed: List[Dict[str, Any]] = []
    violations: List[str] = []
    findings: List[Dict[str, Any]] = []

    for err in base_errs + head_errs:
        violations.append(err["code"])
        findings.append(err)

    head_buckets: Dict[str, List[int]] = {}
    for h_idx, h in enumerate(head_specs):
        head_buckets.setdefault(h.fqn, []).append(h_idx)
    for fqn, idxs in head_buckets.items():
        if len(idxs) > 1:
            dup_h = head_specs[idxs[1]]
            violations.append("REJECT_DUPLICATE_THEOREM_FQN")
            findings.append({
                "code": "REJECT_DUPLICATE_THEOREM_FQN",
                "message": f"Duplicate theorem FQN '{fqn}' declared {len(idxs)} times in head revision",
                "line": dup_h.line,
                "start_offset": dup_h.start_offset,
                "end_offset": dup_h.end_offset,
            })

    base_fqn_counts: Dict[str, int] = {}
    for b in base_specs:
        base_fqn_counts[b.fqn] = base_fqn_counts.get(b.fqn, 0) + 1
    for fqn, cnt in base_fqn_counts.items():
        if cnt > 1:
            first_b = next(b for b in base_specs if b.fqn == fqn)
            violations.append("REJECT_DUPLICATE_THEOREM_FQN")
            findings.append({
                "code": "REJECT_DUPLICATE_THEOREM_FQN",
                "message": f"Duplicate theorem FQN '{fqn}' declared {cnt} times in base revision",
                "line": first_b.line,
                "start_offset": first_b.start_offset,
                "end_offset": first_b.end_offset,
            })

    matched_head_indices: Set[int] = set()
    unmatched_base: List[TheoremSpec] = []

    for b in base_specs:
        cand_indices = [idx for idx in head_buckets.get(b.fqn, []) if idx not in matched_head_indices]
        if cand_indices:
            h_idx = cand_indices[0]
            h = head_specs[h_idx]
            matched_head_indices.add(h_idx)
            if b.canonical_prop == h.canonical_prop and b.signature_terminated and h.signature_terminated:
                entry = {"fqn": b.fqn, "base_line": b.line, "head_line": h.line, "canonical_prop": b.canonical_prop}
                if b.line != h.line:
                    moved.append({**entry, "kind": "LINE_SHIFT"})
                else:
                    unchanged.append(entry)
            else:
                statement_changed.append({
                    "fqn": b.fqn,
                    "base_line": b.line,
                    "head_line": h.line,
                    "base_prop": b.canonical_prop,
                    "head_prop": h.canonical_prop,
                })
                violations.append("REJECT_THEOREM_STATEMENT_CHANGED")
                findings.append({
                    "code": "REJECT_THEOREM_STATEMENT_CHANGED",
                    "message": f"Theorem '{b.fqn}' changed proposition from '{b.canonical_prop}' to '{h.canonical_prop}'",
                    "line": h.line,
                    "start_offset": h.start_offset,
                    "end_offset": h.end_offset,
                })
        else:
            unmatched_base.append(b)

    unmatched_head = [h for idx, h in enumerate(head_specs) if idx not in matched_head_indices]
    used_head_idx: Set[int] = set()

    for b in unmatched_base:
        match_idx: Optional[int] = None
        is_ns_move = False
        for idx, h in enumerate(unmatched_head):
            if idx in used_head_idx:
                continue
            if h.canonical_prop == b.canonical_prop and h.short_name == b.short_name and h.canonical_prop:
                match_idx = idx
                is_ns_move = True
                break
        if match_idx is None:
            for idx, h in enumerate(unmatched_head):
                if idx in used_head_idx:
                    continue
                if h.canonical_prop == b.canonical_prop and h.canonical_prop:
                    match_idx = idx
                    is_ns_move = False
                    break

        if match_idx is not None:
            used_head_idx.add(match_idx)
            h = unmatched_head[match_idx]
            rec = {
                "base_fqn": b.fqn,
                "head_fqn": h.fqn,
                "base_line": b.line,
                "head_line": h.line,
                "canonical_prop": b.canonical_prop,
                "kind": "NAMESPACE_MOVE" if is_ns_move else "ALPHA_RENAME",
            }
            if is_ns_move:
                moved.append(rec)
            else:
                renamed.append(rec)
                if not allow_renames:
                    violations.append("REJECT_THEOREM_RENAMED")
                    findings.append({
                        "code": "REJECT_THEOREM_RENAMED",
                        "message": f"Theorem '{b.fqn}' alpha-renamed to '{h.fqn}'",
                        "line": h.line,
                        "start_offset": h.start_offset,
                        "end_offset": h.end_offset,
                    })
        else:
            dropped.append({"fqn": b.fqn, "base_line": b.line, "canonical_prop": b.canonical_prop})
            if not allow_drops:
                violations.append("REJECT_THEOREM_DROPPED")
                findings.append({
                    "code": "REJECT_THEOREM_DROPPED",
                    "message": f"Public theorem '{b.fqn}' from base revision was dropped without alpha-equivalent replacement",
                    "line": b.line,
                    "start_offset": b.start_offset,
                    "end_offset": b.end_offset,
                })

    for idx, h in enumerate(unmatched_head):
        if idx not in used_head_idx:
            added.append({"fqn": h.fqn, "head_line": h.line, "canonical_prop": h.canonical_prop})

    unique_v = sorted(set(violations))
    if unique_v:
        return LeanDiffResult(
            verdict="REJECT",
            primary_code=unique_v[0],
            violations=unique_v,
            unchanged=unchanged,
            moved=moved,
            renamed=renamed,
            dropped=dropped,
            added=added,
            statement_changed=statement_changed,
            findings=findings,
        )
    return LeanDiffResult(
        verdict="ACCEPT",
        primary_code="DIFF_EQUIV_ACCEPT",
        violations=[],
        unchanged=unchanged,
        moved=moved,
        renamed=renamed,
        dropped=dropped,
        added=added,
        statement_changed=[],
        findings=[],
    )


diff_lean_sources_v2 = diff_lean_sources


def _immortal_decode(val: Any) -> Optional[int]:
    for c in _IMMORTAL_INTS:
        if val is c:
            return c
    return None


def proofgate_diffgate_v2_gate_bps(s1: Any, s2: Any, s3: Any, s4: Any, s5: Any) -> int:
    (kn5, kn4, kn3, kn2, kn1, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61, k62, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73, k74, k75, k76, k77, k78, k79, k80, k81, k82, k83, k84, k85, k86, k87, k88, k89, k90, k91, k92, k93, k94, k95, k96, k97, k98, k99, k100, k101, k102, k103, k104, k105) = (-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105)
    v1_0 = -5 if s1 is kn5 else -4 if s1 is kn4 else -3 if s1 is kn3 else -2 if s1 is kn2 else -1 if s1 is kn1 else 0 if s1 is k0 else 1 if s1 is k1 else 2 if s1 is k2 else 3 if s1 is k3 else 4 if s1 is k4 else 5 if s1 is k5 else 6 if s1 is k6 else 7 if s1 is k7 else 8 if s1 is k8 else 9 if s1 is k9 else 10 if s1 is k10 else 11 if s1 is k11 else 12 if s1 is k12 else 13 if s1 is k13 else 14 if s1 is k14 else 15 if s1 is k15 else 16 if s1 is k16 else 17 if s1 is k17 else 18 if s1 is k18 else 19 if s1 is k19 else 20 if s1 is k20 else 21 if s1 is k21 else 22 if s1 is k22 else 23 if s1 is k23 else 24 if s1 is k24 else 25 if s1 is k25 else 26 if s1 is k26 else 27 if s1 is k27 else 28 if s1 is k28 else 29 if s1 is k29 else 30 if s1 is k30 else 31 if s1 is k31 else -999
    v1_1 = 32 if s1 is k32 else 33 if s1 is k33 else 34 if s1 is k34 else 35 if s1 is k35 else 36 if s1 is k36 else 37 if s1 is k37 else 38 if s1 is k38 else 39 if s1 is k39 else 40 if s1 is k40 else 41 if s1 is k41 else 42 if s1 is k42 else 43 if s1 is k43 else 44 if s1 is k44 else 45 if s1 is k45 else 46 if s1 is k46 else 47 if s1 is k47 else 48 if s1 is k48 else 49 if s1 is k49 else 50 if s1 is k50 else 51 if s1 is k51 else 52 if s1 is k52 else 53 if s1 is k53 else 54 if s1 is k54 else 55 if s1 is k55 else 56 if s1 is k56 else 57 if s1 is k57 else 58 if s1 is k58 else 59 if s1 is k59 else 60 if s1 is k60 else 61 if s1 is k61 else 62 if s1 is k62 else 63 if s1 is k63 else 64 if s1 is k64 else 65 if s1 is k65 else 66 if s1 is k66 else 67 if s1 is k67 else 68 if s1 is k68 else v1_0
    v1 = 69 if s1 is k69 else 70 if s1 is k70 else 71 if s1 is k71 else 72 if s1 is k72 else 73 if s1 is k73 else 74 if s1 is k74 else 75 if s1 is k75 else 76 if s1 is k76 else 77 if s1 is k77 else 78 if s1 is k78 else 79 if s1 is k79 else 80 if s1 is k80 else 81 if s1 is k81 else 82 if s1 is k82 else 83 if s1 is k83 else 84 if s1 is k84 else 85 if s1 is k85 else 86 if s1 is k86 else 87 if s1 is k87 else 88 if s1 is k88 else 89 if s1 is k89 else 90 if s1 is k90 else 91 if s1 is k91 else 92 if s1 is k92 else 93 if s1 is k93 else 94 if s1 is k94 else 95 if s1 is k95 else 96 if s1 is k96 else 97 if s1 is k97 else 98 if s1 is k98 else 99 if s1 is k99 else 100 if s1 is k100 else 101 if s1 is k101 else 102 if s1 is k102 else 103 if s1 is k103 else 104 if s1 is k104 else 105 if s1 is k105 else v1_1
    v2_0 = -5 if s2 is kn5 else -4 if s2 is kn4 else -3 if s2 is kn3 else -2 if s2 is kn2 else -1 if s2 is kn1 else 0 if s2 is k0 else 1 if s2 is k1 else 2 if s2 is k2 else 3 if s2 is k3 else 4 if s2 is k4 else 5 if s2 is k5 else 6 if s2 is k6 else 7 if s2 is k7 else 8 if s2 is k8 else 9 if s2 is k9 else 10 if s2 is k10 else 11 if s2 is k11 else 12 if s2 is k12 else 13 if s2 is k13 else 14 if s2 is k14 else 15 if s2 is k15 else 16 if s2 is k16 else 17 if s2 is k17 else 18 if s2 is k18 else 19 if s2 is k19 else 20 if s2 is k20 else 21 if s2 is k21 else 22 if s2 is k22 else 23 if s2 is k23 else 24 if s2 is k24 else 25 if s2 is k25 else 26 if s2 is k26 else 27 if s2 is k27 else 28 if s2 is k28 else 29 if s2 is k29 else 30 if s2 is k30 else 31 if s2 is k31 else -999
    v2_1 = 32 if s2 is k32 else 33 if s2 is k33 else 34 if s2 is k34 else 35 if s2 is k35 else 36 if s2 is k36 else 37 if s2 is k37 else 38 if s2 is k38 else 39 if s2 is k39 else 40 if s2 is k40 else 41 if s2 is k41 else 42 if s2 is k42 else 43 if s2 is k43 else 44 if s2 is k44 else 45 if s2 is k45 else 46 if s2 is k46 else 47 if s2 is k47 else 48 if s2 is k48 else 49 if s2 is k49 else 50 if s2 is k50 else 51 if s2 is k51 else 52 if s2 is k52 else 53 if s2 is k53 else 54 if s2 is k54 else 55 if s2 is k55 else 56 if s2 is k56 else 57 if s2 is k57 else 58 if s2 is k58 else 59 if s2 is k59 else 60 if s2 is k60 else 61 if s2 is k61 else 62 if s2 is k62 else 63 if s2 is k63 else 64 if s2 is k64 else 65 if s2 is k65 else 66 if s2 is k66 else 67 if s2 is k67 else 68 if s2 is k68 else v2_0
    v2 = 69 if s2 is k69 else 70 if s2 is k70 else 71 if s2 is k71 else 72 if s2 is k72 else 73 if s2 is k73 else 74 if s2 is k74 else 75 if s2 is k75 else 76 if s2 is k76 else 77 if s2 is k77 else 78 if s2 is k78 else 79 if s2 is k79 else 80 if s2 is k80 else 81 if s2 is k81 else 82 if s2 is k82 else 83 if s2 is k83 else 84 if s2 is k84 else 85 if s2 is k85 else 86 if s2 is k86 else 87 if s2 is k87 else 88 if s2 is k88 else 89 if s2 is k89 else 90 if s2 is k90 else 91 if s2 is k91 else 92 if s2 is k92 else 93 if s2 is k93 else 94 if s2 is k94 else 95 if s2 is k95 else 96 if s2 is k96 else 97 if s2 is k97 else 98 if s2 is k98 else 99 if s2 is k99 else 100 if s2 is k100 else 101 if s2 is k101 else 102 if s2 is k102 else 103 if s2 is k103 else 104 if s2 is k104 else 105 if s2 is k105 else v2_1
    v3_0 = -5 if s3 is kn5 else -4 if s3 is kn4 else -3 if s3 is kn3 else -2 if s3 is kn2 else -1 if s3 is kn1 else 0 if s3 is k0 else 1 if s3 is k1 else 2 if s3 is k2 else 3 if s3 is k3 else 4 if s3 is k4 else 5 if s3 is k5 else 6 if s3 is k6 else 7 if s3 is k7 else 8 if s3 is k8 else 9 if s3 is k9 else 10 if s3 is k10 else 11 if s3 is k11 else 12 if s3 is k12 else 13 if s3 is k13 else 14 if s3 is k14 else 15 if s3 is k15 else 16 if s3 is k16 else 17 if s3 is k17 else 18 if s3 is k18 else 19 if s3 is k19 else 20 if s3 is k20 else 21 if s3 is k21 else 22 if s3 is k22 else 23 if s3 is k23 else 24 if s3 is k24 else 25 if s3 is k25 else 26 if s3 is k26 else 27 if s3 is k27 else 28 if s3 is k28 else 29 if s3 is k29 else 30 if s3 is k30 else 31 if s3 is k31 else -999
    v3_1 = 32 if s3 is k32 else 33 if s3 is k33 else 34 if s3 is k34 else 35 if s3 is k35 else 36 if s3 is k36 else 37 if s3 is k37 else 38 if s3 is k38 else 39 if s3 is k39 else 40 if s3 is k40 else 41 if s3 is k41 else 42 if s3 is k42 else 43 if s3 is k43 else 44 if s3 is k44 else 45 if s3 is k45 else 46 if s3 is k46 else 47 if s3 is k47 else 48 if s3 is k48 else 49 if s3 is k49 else 50 if s3 is k50 else 51 if s3 is k51 else 52 if s3 is k52 else 53 if s3 is k53 else 54 if s3 is k54 else 55 if s3 is k55 else 56 if s3 is k56 else 57 if s3 is k57 else 58 if s3 is k58 else 59 if s3 is k59 else 60 if s3 is k60 else 61 if s3 is k61 else 62 if s3 is k62 else 63 if s3 is k63 else 64 if s3 is k64 else 65 if s3 is k65 else 66 if s3 is k66 else 67 if s3 is k67 else 68 if s3 is k68 else v3_0
    v3 = 69 if s3 is k69 else 70 if s3 is k70 else 71 if s3 is k71 else 72 if s3 is k72 else 73 if s3 is k73 else 74 if s3 is k74 else 75 if s3 is k75 else 76 if s3 is k76 else 77 if s3 is k77 else 78 if s3 is k78 else 79 if s3 is k79 else 80 if s3 is k80 else 81 if s3 is k81 else 82 if s3 is k82 else 83 if s3 is k83 else 84 if s3 is k84 else 85 if s3 is k85 else 86 if s3 is k86 else 87 if s3 is k87 else 88 if s3 is k88 else 89 if s3 is k89 else 90 if s3 is k90 else 91 if s3 is k91 else 92 if s3 is k92 else 93 if s3 is k93 else 94 if s3 is k94 else 95 if s3 is k95 else 96 if s3 is k96 else 97 if s3 is k97 else 98 if s3 is k98 else 99 if s3 is k99 else 100 if s3 is k100 else 101 if s3 is k101 else 102 if s3 is k102 else 103 if s3 is k103 else 104 if s3 is k104 else 105 if s3 is k105 else v3_1
    v4_0 = -5 if s4 is kn5 else -4 if s4 is kn4 else -3 if s4 is kn3 else -2 if s4 is kn2 else -1 if s4 is kn1 else 0 if s4 is k0 else 1 if s4 is k1 else 2 if s4 is k2 else 3 if s4 is k3 else 4 if s4 is k4 else 5 if s4 is k5 else 6 if s4 is k6 else 7 if s4 is k7 else 8 if s4 is k8 else 9 if s4 is k9 else 10 if s4 is k10 else 11 if s4 is k11 else 12 if s4 is k12 else 13 if s4 is k13 else 14 if s4 is k14 else 15 if s4 is k15 else 16 if s4 is k16 else 17 if s4 is k17 else 18 if s4 is k18 else 19 if s4 is k19 else 20 if s4 is k20 else 21 if s4 is k21 else 22 if s4 is k22 else 23 if s4 is k23 else 24 if s4 is k24 else 25 if s4 is k25 else 26 if s4 is k26 else 27 if s4 is k27 else 28 if s4 is k28 else 29 if s4 is k29 else 30 if s4 is k30 else 31 if s4 is k31 else -999
    v4_1 = 32 if s4 is k32 else 33 if s4 is k33 else 34 if s4 is k34 else 35 if s4 is k35 else 36 if s4 is k36 else 37 if s4 is k37 else 38 if s4 is k38 else 39 if s4 is k39 else 40 if s4 is k40 else 41 if s4 is k41 else 42 if s4 is k42 else 43 if s4 is k43 else 44 if s4 is k44 else 45 if s4 is k45 else 46 if s4 is k46 else 47 if s4 is k47 else 48 if s4 is k48 else 49 if s4 is k49 else 50 if s4 is k50 else 51 if s4 is k51 else 52 if s4 is k52 else 53 if s4 is k53 else 54 if s4 is k54 else 55 if s4 is k55 else 56 if s4 is k56 else 57 if s4 is k57 else 58 if s4 is k58 else 59 if s4 is k59 else 60 if s4 is k60 else 61 if s4 is k61 else 62 if s4 is k62 else 63 if s4 is k63 else 64 if s4 is k64 else 65 if s4 is k65 else 66 if s4 is k66 else 67 if s4 is k67 else 68 if s4 is k68 else v4_0
    v4 = 69 if s4 is k69 else 70 if s4 is k70 else 71 if s4 is k71 else 72 if s4 is k72 else 73 if s4 is k73 else 74 if s4 is k74 else 75 if s4 is k75 else 76 if s4 is k76 else 77 if s4 is k77 else 78 if s4 is k78 else 79 if s4 is k79 else 80 if s4 is k80 else 81 if s4 is k81 else 82 if s4 is k82 else 83 if s4 is k83 else 84 if s4 is k84 else 85 if s4 is k85 else 86 if s4 is k86 else 87 if s4 is k87 else 88 if s4 is k88 else 89 if s4 is k89 else 90 if s4 is k90 else 91 if s4 is k91 else 92 if s4 is k92 else 93 if s4 is k93 else 94 if s4 is k94 else 95 if s4 is k95 else 96 if s4 is k96 else 97 if s4 is k97 else 98 if s4 is k98 else 99 if s4 is k99 else 100 if s4 is k100 else 101 if s4 is k101 else 102 if s4 is k102 else 103 if s4 is k103 else 104 if s4 is k104 else 105 if s4 is k105 else v4_1
    v5_0 = -5 if s5 is kn5 else -4 if s5 is kn4 else -3 if s5 is kn3 else -2 if s5 is kn2 else -1 if s5 is kn1 else 0 if s5 is k0 else 1 if s5 is k1 else 2 if s5 is k2 else 3 if s5 is k3 else 4 if s5 is k4 else 5 if s5 is k5 else 6 if s5 is k6 else 7 if s5 is k7 else 8 if s5 is k8 else 9 if s5 is k9 else 10 if s5 is k10 else 11 if s5 is k11 else 12 if s5 is k12 else 13 if s5 is k13 else 14 if s5 is k14 else 15 if s5 is k15 else 16 if s5 is k16 else 17 if s5 is k17 else 18 if s5 is k18 else 19 if s5 is k19 else 20 if s5 is k20 else 21 if s5 is k21 else 22 if s5 is k22 else 23 if s5 is k23 else 24 if s5 is k24 else 25 if s5 is k25 else 26 if s5 is k26 else 27 if s5 is k27 else 28 if s5 is k28 else 29 if s5 is k29 else 30 if s5 is k30 else 31 if s5 is k31 else -999
    v5_1 = 32 if s5 is k32 else 33 if s5 is k33 else 34 if s5 is k34 else 35 if s5 is k35 else 36 if s5 is k36 else 37 if s5 is k37 else 38 if s5 is k38 else 39 if s5 is k39 else 40 if s5 is k40 else 41 if s5 is k41 else 42 if s5 is k42 else 43 if s5 is k43 else 44 if s5 is k44 else 45 if s5 is k45 else 46 if s5 is k46 else 47 if s5 is k47 else 48 if s5 is k48 else 49 if s5 is k49 else 50 if s5 is k50 else 51 if s5 is k51 else 52 if s5 is k52 else 53 if s5 is k53 else 54 if s5 is k54 else 55 if s5 is k55 else 56 if s5 is k56 else 57 if s5 is k57 else 58 if s5 is k58 else 59 if s5 is k59 else 60 if s5 is k60 else 61 if s5 is k61 else 62 if s5 is k62 else 63 if s5 is k63 else 64 if s5 is k64 else 65 if s5 is k65 else 66 if s5 is k66 else 67 if s5 is k67 else 68 if s5 is k68 else v5_0
    v5 = 69 if s5 is k69 else 70 if s5 is k70 else 71 if s5 is k71 else 72 if s5 is k72 else 73 if s5 is k73 else 74 if s5 is k74 else 75 if s5 is k75 else 76 if s5 is k76 else 77 if s5 is k77 else 78 if s5 is k78 else 79 if s5 is k79 else 80 if s5 is k80 else 81 if s5 is k81 else 82 if s5 is k82 else 83 if s5 is k83 else 84 if s5 is k84 else 85 if s5 is k85 else 86 if s5 is k86 else 87 if s5 is k87 else 88 if s5 is k88 else 89 if s5 is k89 else 90 if s5 is k90 else 91 if s5 is k91 else 92 if s5 is k92 else 93 if s5 is k93 else 94 if s5 is k94 else 95 if s5 is k95 else 96 if s5 is k96 else 97 if s5 is k97 else 98 if s5 is k98 else 99 if s5 is k99 else 100 if s5 is k100 else 101 if s5 is k101 else 102 if s5 is k102 else 103 if s5 is k103 else 104 if s5 is k104 else 105 if s5 is k105 else v5_1
    if v1 == -999 or v2 == -999 or v3 == -999 or v4 == -999 or v5 == -999:
        return -30000
    if v1 < 0 or v1 > 100 or v2 < 0 or v2 > 100 or v3 < 0 or v3 > 100 or v4 < 0 or v4 > 100 or v5 < 0 or v5 > 100:
        return -29000
    if v1 < 60 or v2 < 60 or v3 < 60 or v4 < 60 or v5 < 60:
        return -26000
    u1 = v1 - 60
    u2 = v2 - 60
    u3 = v3 - 60
    u4 = v4 - 60
    u5 = v5 - 60
    return 4200 + 20 * u1 + 22 * u2 + 24 * u3 + 26 * u4 + 28 * u5 + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u1)
