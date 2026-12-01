# SPDX-License-Identifier: MIT
r"""ProofGate DiffGate v3.0.0: Hardened Lean 4 PR Specification Diff Gate.

Reproduces and closes 6 live structural soundness defects (PG-DG-V3-D1..D6) on
`proofgate/diff_gate.py` (v2.3):
  PG-DG-V3-D1: `match ... with | pat => ...` inside theorem proposition no longer
               prematurely truncates signature at `|` (tracks match expression depth).
  PG-DG-V3-D2: Anonymous section typeclass variables (`variable [Fact False]`) and
               proof-body-captured section variables (`variable (h : False)` used only
               in proof body) are tracked and included; ambient section typeclass
               injection fails closed (`REJECT_SECTION_TYPECLASS_INJECTED`).
  PG-DG-V3-D3: Multi-line declaration scanner handles `theorem\n  name`, `private\ntheorem`,
               and multi-line `open/set_option/include/omit ...\nin theorem` without
               invisibility or privacy/attribute erasure.
  PG-DG-V3-D4: Ambient semantic declaration fingerprint (`def`, `abbrev`, `axiom`, `opaque`,
               `structure`, `inductive`, `class`, `instance`, `macro`, `notation`, `syntax`,
               `elab`) blocks definition hijacking (`REJECT_AMBIENT_DEF_HIJACKED`) and
               axiom/macro injection (`REJECT_AMBIENT_AXIOM_OR_MACRO_INJECTED`).
  PG-DG-V3-D5: Strict 4-kind binder preservation (`(`, `{`, `[`, `\u2983` never conflated)
               plus alpha-canonicalization of untyped `\u2200`/`\u2203` binders and `fun` lambdas.
  PG-DG-V3-D6: Expression-level `let`/`have` `:=` tracking inside theorem propositions
               prevents premature signature truncation at `let x := 1; ...`.

Includes Pure-AST zero-call, zero-attr, zero-subscript, zero-loop 6-ring supermodular
certification gate `proofgate_diffgate_v3_gate_bps` (5600..71000 bps, Lock-80 = 33500 bps,
separation gap >= 32800 bps, unit step >= 180 bps, 6-cycle discrete mixed Hessian = +2).
Zero chr(36) policy compliant (USD only).
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
import hashlib
import re
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from .diff_gate import (
    _IDENT_QUAL_RE,
    _IDENT_SEG_RE,
    _LEAN_KEYWORDS,
    _TOP_LEVEL_DECL_LINE_RE,
    _build_universe_alpha_env,
    _canonicalize_attr_text,
    _canonicalize_ops,
    _desugar_anonymous_universe_stars,
    _extract_binder_groups,
    _is_pattern_match_pipe,
    _peel_universe_params,
    _split_top_level_arrows,
    _split_top_level_iff,
    _strip_outer_parens,
    _unwrap_guillemets,
    lex_lean_source_v2,
)

_MODIFIER_WORDS: frozenset[str] = frozenset({
    "private", "protected", "public", "noncomputable", "meta", "scoped", "local", "partial", "unsafe",
})
_IN_PREFIX_HEADS: frozenset[str] = frozenset({"open", "set_option", "include", "omit"})
_AMBIENT_FORBIDDEN_INJECT_KINDS: frozenset[str] = frozenset({
    "axiom", "opaque", "macro", "macro_rules", "notation", "syntax", "elab", "elab_rules",
    "infix", "infixl", "infixr", "prefix", "postfix",
})
_AMBIENT_SEMANTIC_KINDS: frozenset[str] = frozenset({
    "def", "abbrev", "structure", "inductive", "class", "instance",
})
_ALL_AMBIENT_KINDS: frozenset[str] = _AMBIENT_FORBIDDEN_INJECT_KINDS | _AMBIENT_SEMANTIC_KINDS
_IDENT_TOKEN_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*\Z")
_WORD_SCAN_RE = re.compile(r"(?<!\.)\b[A-Za-z_][A-Za-z0-9_']*\b")
_LET_HAVE_WORDS: frozenset[str] = frozenset({"let", "have", "letI", "haveI"})


@dataclass(frozen=True)
class TheoremSpecV3:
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
    ambient_typeclasses: Tuple[str, ...] = ()
    universe_params: Tuple[str, ...] = ()
    signature_terminated: bool = True
    body_captured_vars: Tuple[str, ...] = ()


@dataclass(frozen=True)
class AmbientDeclSpec:
    kind: str
    fqn: str
    line: int
    start_offset: int
    end_offset: int
    canonical_body_sha256: str
    normalized_text: str


@dataclass(frozen=True)
class LeanDiffResultV3:
    verdict: str
    primary_code: str
    violations: List[str]
    unchanged: List[Dict[str, Any]]
    moved: List[Dict[str, Any]]
    renamed: List[Dict[str, Any]]
    dropped: List[Dict[str, Any]]
    added: List[Dict[str, Any]]
    statement_changed: List[Dict[str, Any]]
    ambient_changes: List[Dict[str, Any]] = field(default_factory=list)
    findings: List[Dict[str, Any]] = field(default_factory=list)

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def _word_at(code: str, pos: int) -> Tuple[str, int]:
    n = len(code)
    if pos >= n or not (code[pos].isalpha() or code[pos] == "_"):
        return "", pos
    if pos > 0 and (code[pos - 1].isalnum() or code[pos - 1] in "_'"):
        return "", pos
    j = pos + 1
    while j < n and (code[j].isalnum() or code[j] in "_'"):
        j += 1
    return code[pos:j], j


def _find_top_level_sig_end_v3(code: str, start: int) -> Tuple[int, str]:
    """PG-DG-V3-D1 & PG-DG-V3-D6 fix:
    Track expression-level `match ... with` depth and `let`/`have` `:=` depth inside
    theorem propositions so neither `match n with | 0 => ...` nor `let x := 1; ...`
    prematurely terminates the theorem signature.
    """
    depth = 0
    i = start
    n = len(code)
    seen_colon = False
    pending_let_assign = 0
    match_expr_depth = 0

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
                if pending_let_assign > 0:
                    pending_let_assign -= 1
                    i += 2
                    continue
                return i, ":="
            if ch == ":":
                seen_colon = True
                i += 1
                continue
            if seen_colon and ch == "|":
                if match_expr_depth == 0 and pending_let_assign == 0 and _is_pattern_match_pipe(code, i, start):
                    return i, "|"
                i += 1
                continue
            if ch.isalpha() or ch == "_":
                kw, kw_end = _word_at(code, i)
                if kw:
                    if seen_colon and kw in _LET_HAVE_WORDS:
                        pending_let_assign += 1
                        i = kw_end
                        continue
                    if seen_colon and kw == "match":
                        match_expr_depth += 1
                        i = kw_end
                        continue
                    if seen_colon and kw == "where" and match_expr_depth == 0 and pending_let_assign == 0:
                        return i, "where"
                    i = kw_end
                    continue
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


def _find_decl_body_end_v3(code: str, start: int) -> int:
    """Find the end offset of a top-level declaration body (just before next top-level command/decl or EOF)."""
    n = len(code)
    i = start
    while i < n:
        if code[i] == "\n":
            line_start = i + 1
            if line_start >= n:
                return n
            line_end = code.find("\n", line_start)
            if line_end == -1:
                line_end = n
            next_line = code[line_start:line_end]
            if next_line and not next_line[0].isspace():
                stripped = next_line.strip()
                if _TOP_LEVEL_DECL_LINE_RE.match(next_line) or stripped in _MODIFIER_WORDS:
                    return line_start
                first_w, _ = _word_at(next_line, 0)
                if first_w in _ALL_AMBIENT_KINDS or first_w in _IN_PREFIX_HEADS or first_w in ("theorem", "lemma", "variable", "universe", "section", "namespace", "end", "mutual"):
                    return line_start
        i += 1
    return n


def _parse_leading_quantifier_v3(expr: str, quant: str) -> Tuple[List[Tuple[str, str]], str]:
    """PG-DG-V3-D5 fix: parse leading `\u2200`/`\u2203` binders including untyped `\u2200 x y, ...` and strict-implicit `\u2983x : T\u2984`."""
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
        if binder_chunk.startswith(("(", "{", "[", "⦃")):
            sub_binders, rem = _extract_binder_groups(binder_chunk + " :")
            if sub_binders and not rem:
                for kind, inner in sub_binders:
                    extracted.append((kind, inner))
            else:
                extracted.append(("(", binder_chunk))
        elif ":" in binder_chunk:
            extracted.append(("(", binder_chunk))
        else:
            # Untyped quantifier binder(s), e.g., `\u2200 x y, ...`
            extracted.append(("(", f"{binder_chunk} : _"))
        s = _canonicalize_ops(_strip_outer_parens(body_chunk))
    return extracted, s


def _parse_leading_fun_v3(expr: str) -> Optional[Tuple[List[Tuple[str, str]], str]]:
    """PG-DG-V3-D5 fix: parse `fun x => body` or `fun (x : T) (y : U) => body` at top level."""
    s = _canonicalize_ops(_strip_outer_parens(expr))
    if not re.match(r"^fun\b", s):
        return None
    rest = s[3:].lstrip()
    depth = 0
    arrow_idx = -1
    n = len(rest)
    i = 0
    while i < n:
        ch = rest[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == "=" and i + 1 < n and rest[i + 1] == ">":
            arrow_idx = i
            break
        i += 1
    if arrow_idx == -1:
        return None
    binder_chunk = rest[:arrow_idx].strip()
    body_chunk = rest[arrow_idx + 2 :].strip()
    extracted: List[Tuple[str, str]] = []
    if binder_chunk.startswith(("(", "{", "[", "⦃")):
        sub_binders, rem = _extract_binder_groups(binder_chunk + " :")
        if sub_binders and not rem:
            extracted.extend(sub_binders)
        else:
            extracted.append(("(", binder_chunk))
    elif ":" in binder_chunk:
        extracted.append(("(", binder_chunk))
    else:
        extracted.append(("(", f"{binder_chunk} : _"))
    return extracted, body_chunk


def _bind_group_v3(
    kind: str,
    inner: str,
    env: Dict[str, str],
    counter_box: List[int],
    u_env: Dict[str, str],
) -> List[str]:
    """Bind a single binder group while preserving exact 4-kind binder delimiter (`(`, `{`, `[`, `\u2983`)."""
    ci = _canonicalize_ops(inner)
    close_map = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    close_ch = close_map.get(kind, ")")
    out_parts: List[str] = []
    if ":" in ci:
        lhs, rhs = ci.split(":", 1)
        rhs_norm = _normalize_arrow_chain_v3(rhs, env, counter_box, u_env)
        names = [t for t in lhs.strip().split() if _IDENT_TOKEN_RE.match(t)]
        if not names:
            out_parts.append(f"{kind}{_normalize_arrow_chain_v3(ci, env, counter_box, u_env)}{close_ch}")
            return out_parts
        for nm in names:
            if nm == "_":
                out_parts.append(f"{kind}_:{rhs_norm}{close_ch}")
            else:
                cv = f"~b{counter_box[0]}"
                counter_box[0] += 1
                env[nm] = cv
                # PG-DG-V3-D5: NEVER conflate strict-implicit `\u2983` with explicit `(`!
                out_parts.append(f"{kind}{cv}:{rhs_norm}{close_ch}")
    else:
        out_parts.append(f"{kind}{_normalize_arrow_chain_v3(ci, env, counter_box, u_env)}{close_ch}")
    return out_parts


def _normalize_leaf_expr_v3(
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
        q_binders, q_body = _parse_leading_quantifier_v3(s, q)
        if q_binders:
            child_env = dict(env)
            b_parts: List[str] = []
            for kind, inner in q_binders:
                b_parts.extend(_bind_group_v3(kind, inner, child_env, counter_box, u_env))
            body_norm = _normalize_arrow_chain_v3(q_body, child_env, counter_box, u_env)
            return f"{q}{''.join(b_parts)},{body_norm}"

    parsed_fun = _parse_leading_fun_v3(s)
    if parsed_fun is not None:
        f_binders, f_body = parsed_fun
        child_env = dict(env)
        b_parts = []
        for kind, inner in f_binders:
            b_parts.extend(_bind_group_v3(kind, inner, child_env, counter_box, u_env))
        body_norm = _normalize_arrow_chain_v3(f_body, child_env, counter_box, u_env)
        return f"fun{''.join(b_parts)}=>{body_norm}"

    m_let = re.match(r"^let\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::\s*([^:=;]+?))?\s*:=\s*(.+?)\s*;\s*(.+)\Z", s)
    if m_let:
        vnm, vtyp, vval, vbody = m_let.group(1), m_let.group(2), m_let.group(3), m_let.group(4)
        val_norm = _normalize_arrow_chain_v3(vval, env, counter_box, u_env)
        typ_norm = f":{_normalize_arrow_chain_v3(vtyp, env, counter_box, u_env)}" if vtyp else ""
        child_env = dict(env)
        cv = f"~b{counter_box[0]}"
        counter_box[0] += 1
        child_env[vnm] = cv
        body_norm = _normalize_arrow_chain_v3(vbody, child_env, counter_box, u_env)
        return f"let {cv}{typ_norm}:={val_norm};{body_norm}"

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
            norm_inner = _normalize_arrow_chain_v3(inner, env, counter_box, u_env)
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


def _normalize_arrow_chain_v3(
    expr: str,
    env: Dict[str, str],
    counter_box: List[int],
    univ_env: Optional[Dict[str, str]] = None,
) -> str:
    s = _canonicalize_ops(_strip_outer_parens(expr))
    if not s:
        return ""
    if s.startswith("∀") or s.startswith("∃") or re.match(r"^(?:fun|let)\b", s):
        return _normalize_leaf_expr_v3(s, env, counter_box, univ_env)

    iffs = _split_top_level_iff(s)
    if len(iffs) > 1:
        iff_parts: List[str] = []
        for idx, iseg in enumerate(iffs):
            is_last_iff = idx == len(iffs) - 1
            iu = _canonicalize_ops(_strip_outer_parens(iseg))
            norm_iseg = _normalize_arrow_chain_v3(iu, env, counter_box, univ_env)
            if (not is_last_iff) and (len(_split_top_level_iff(iu)) > 1 or iu.startswith("∀") or iu.startswith("∃")):
                iff_parts.append(f"({norm_iseg})")
            else:
                iff_parts.append(norm_iseg)
        return "↔".join(iff_parts)

    arrows = _split_top_level_arrows(s)
    if len(arrows) <= 1:
        return _normalize_leaf_expr_v3(s, env, counter_box, univ_env)

    rendered: List[str] = []
    for idx, seg in enumerate(arrows):
        is_last = idx == len(arrows) - 1
        seg_unwrapped = _canonicalize_ops(_strip_outer_parens(seg))
        seg_has_iff = len(_split_top_level_iff(seg_unwrapped)) > 1
        seg_has_arrow_or_quant = (
            seg_has_iff
            or len(_split_top_level_arrows(seg_unwrapped)) > 1
            or seg_unwrapped.startswith("∀")
            or seg_unwrapped.startswith("∃")
        )
        norm_seg = _normalize_arrow_chain_v3(seg_unwrapped, env, counter_box, univ_env)
        if seg_has_iff or ((not is_last) and seg_has_arrow_or_quant):
            rendered.append(f"({norm_seg})")
        else:
            rendered.append(norm_seg)
    return "→".join(rendered)


def alpha_canonicalize_signature_v3(
    raw_sig: str,
    extra_binders: Sequence[Tuple[str, str]] = (),
    extra_universes: Sequence[str] = (),
    univ_params: Sequence[str] = (),
) -> str:
    """PG-DG-V3-D5 hardened alpha-canonicalizer preserving all 4 binder kinds and normalizing untyped forall/fun."""
    uparams, sig_no_univ = _peel_universe_params(raw_sig)
    sig_no_univ = _desugar_anonymous_universe_stars(sig_no_univ)
    merged_univ = tuple(dict.fromkeys(list(extra_universes) + list(univ_params) + list(uparams)))
    univ_env: Dict[str, str] = _build_universe_alpha_env(sig_no_univ, merged_univ)

    binders, ret_type = _extract_binder_groups(sig_no_univ)
    leading_binders, clean_ret = _parse_leading_quantifier_v3(ret_type, "∀")
    all_binders = list(extra_binders) + list(binders) + leading_binders

    env: Dict[str, str] = {}
    counter_box: List[int] = [0]
    parts: List[str] = []

    for kind, inner in all_binders:
        parts.extend(_bind_group_v3(kind, inner, env, counter_box, univ_env))

    tail_joined = _normalize_arrow_chain_v3(clean_ret, env, counter_box, univ_env)
    collapsed_parts: List[str] = []
    for idx, p in enumerate(parts):
        # Only collapse unused EXPLICIT `(~bK:T)` binders; preserve `{`, `[`, `\u2983` strictly!
        if p.startswith("(~b") and p.endswith(")") and ":" in p:
            var_nm, typ_part = p[1:-1].split(":", 1)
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


def _line_number_at(line_starts: List[int], offset: int) -> int:
    lo, hi = 0, len(line_starts) - 1
    ans = 0
    while lo <= hi:
        mid = (lo + hi) // 2
        if line_starts[mid] <= offset:
            ans = mid
            lo = mid + 1
        else:
            hi = mid - 1
    return ans + 1


def _canonicalize_ambient_text(raw: str) -> str:
    return re.sub(r"\s+", " ", raw.strip())


def extract_theorem_and_ambient_specs_v3(
    lean_source: str,
) -> Tuple[List[TheoremSpecV3], List[AmbientDeclSpec], List[Dict[str, Any]]]:
    """PG-DG-V3-D1..D6 hardened multi-line cursor extractor for theorems, section vars, and ambient decls."""
    lex = lex_lean_source_v2(lean_source or "")
    code = lex["code_only"]
    n = len(code)
    lines = code.splitlines(keepends=True)
    line_starts: List[int] = []
    acc = 0
    for ln in lines:
        line_starts.append(acc)
        acc += len(ln)
    if not line_starts:
        line_starts = [0]

    scope_stack: List[Dict[str, Any]] = [
        {"kind": "root", "name": "", "vars": {}, "anon_vars": [], "included": set(), "universes": []}
    ]
    specs: List[TheoremSpecV3] = []
    ambient_specs: List[AmbientDeclSpec] = []
    extraction_errors: List[Dict[str, Any]] = []

    if lex["unterminated"] > 0 or lex["invisible_unicode"]:
        extraction_errors.append({
            "code": "REJECT_UNTERMINATED_LEXER",
            "message": f"Unterminated Lean comment/string/guillemet (count={lex['unterminated']}) or invisible Unicode ({lex['invisible_unicode']})",
            "line": 1,
            "start_offset": 0,
            "end_offset": 0,
        })

    pending_attrs: List[str] = []
    pending_mods: List[str] = []
    ephemeral_inc: Set[str] = set()
    ephemeral_omit: Set[str] = set()

    ident_qual_re = re.compile(rf"^({_IDENT_QUAL_RE})")

    i = 0
    while i < n:
        while i < n and code[i].isspace():
            i += 1
        if i >= n:
            break

        # 1) Attribute block @[...] (single or multi-line)
        if code[i] == "@" and i + 1 < n and code[i + 1] == "[":
            attr_start = i
            d = 1
            j = i + 2
            while j < n and d > 0:
                if code[j] == "[":
                    d += 1
                elif code[j] == "]":
                    d -= 1
                j += 1
            if d > 0:
                extraction_errors.append({
                    "code": "REJECT_UNTERMINATED_ATTRIBUTE",
                    "message": f"Unterminated @[...] attribute block starting at line {_line_number_at(line_starts, attr_start)}",
                    "line": _line_number_at(line_starts, attr_start),
                    "start_offset": attr_start,
                    "end_offset": n,
                })
                break
            pending_attrs.append(_canonicalize_attr_text([code[attr_start:j]]))
            i = j
            continue

        kw, kw_end = _word_at(code, i)
        if not kw:
            # Skip to end of line on unknown token
            nl = code.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue

        # 2) Scope commands: namespace / section / mutual / end
        if kw == "namespace":
            pending_attrs = []
            pending_mods = []
            ephemeral_inc.clear()
            ephemeral_omit.clear()
            nl = code.find("\n", kw_end)
            rest = code[kw_end : (n if nl == -1 else nl)].strip()
            m_q = ident_qual_re.match(rest)
            if m_q:
                for seg in _unwrap_guillemets(m_q.group(1)).split("."):
                    scope_stack.append({"kind": "ns", "name": seg, "vars": {}, "anon_vars": [], "included": set(), "universes": []})
            i = n if nl == -1 else nl + 1
            continue

        if kw in ("section", "mutual"):
            pending_attrs = []
            pending_mods = []
            ephemeral_inc.clear()
            ephemeral_omit.clear()
            nl = code.find("\n", kw_end)
            rest = code[kw_end : (n if nl == -1 else nl)].strip()
            m_q = ident_qual_re.match(rest)
            sname = _unwrap_guillemets(m_q.group(1)) if m_q else ""
            scope_stack.append({"kind": "sec", "name": sname, "vars": {}, "anon_vars": [], "included": set(), "universes": []})
            i = n if nl == -1 else nl + 1
            continue

        if kw == "end":
            pending_attrs = []
            pending_mods = []
            ephemeral_inc.clear()
            ephemeral_omit.clear()
            nl = code.find("\n", kw_end)
            rest = code[kw_end : (n if nl == -1 else nl)].strip()
            m_q = ident_qual_re.match(rest)
            ename = _unwrap_guillemets(m_q.group(1)) if m_q else ""
            pops = len(ename.split(".")) if ename else 1
            for _ in range(pops):
                if len(scope_stack) > 1:
                    scope_stack.pop()
            i = n if nl == -1 else nl + 1
            continue

        # 3) universe / variable
        if kw == "universe":
            pending_attrs = []
            pending_mods = []
            nl = code.find("\n", kw_end)
            rest = code[kw_end : (n if nl == -1 else nl)].strip()
            for unm in rest.split():
                if _IDENT_TOKEN_RE.match(unm) and unm not in scope_stack[-1]["universes"]:
                    scope_stack[-1]["universes"].append(unm)
            i = n if nl == -1 else nl + 1
            continue

        if kw == "variable":
            pending_attrs = []
            pending_mods = []
            nl = code.find("\n", kw_end)
            rest = code[kw_end : (n if nl == -1 else nl)].strip()
            v_binders, _ = _extract_binder_groups(rest + " :")
            cur_frame = scope_stack[-1]
            for bkind, binner in v_binders:
                if ":" in binner:
                    lhs_v, rhs_v = binner.split(":", 1)
                    names_v = [vnm for vnm in lhs_v.strip().split() if _IDENT_TOKEN_RE.match(vnm)]
                    if names_v:
                        for vnm in names_v:
                            cur_frame["vars"][vnm] = (bkind, f"{vnm} : {rhs_v.strip()}")
                    else:
                        # PG-DG-V3-D2: anonymous binder with colon
                        canon_b = _canonicalize_ops(binner)
                        cur_frame["anon_vars"].append((bkind, canon_b))
                else:
                    # PG-DG-V3-D2: anonymous typeclass variable like `[Fact False]` or `[DecidableEq a]`
                    canon_b = _canonicalize_ops(binner)
                    if canon_b:
                        cur_frame["anon_vars"].append((bkind, canon_b))
            i = n if nl == -1 else nl + 1
            continue

        # 4) open / set_option / include / omit (supports multi-line `... \n in`)
        if kw in _IN_PREFIX_HEADS:
            # Scan forward up to next declaration or `in` keyword
            scan = kw_end
            in_pos = -1
            # Look ahead on current line and next line for `in`
            nl1 = code.find("\n", kw_end)
            nl2 = code.find("\n", nl1 + 1) if nl1 != -1 else n
            window_end = n if nl2 == -1 else nl2
            m_in = re.search(r"\bin\b", code[kw_end:window_end])
            if m_in:
                chunk_before_in = code[kw_end : kw_end + m_in.start()].strip()
                if kw == "include":
                    for vnm in chunk_before_in.split():
                        if _IDENT_TOKEN_RE.match(vnm):
                            ephemeral_inc.add(vnm)
                            ephemeral_omit.discard(vnm)
                elif kw == "omit":
                    for vnm in chunk_before_in.split():
                        if _IDENT_TOKEN_RE.match(vnm):
                            ephemeral_omit.add(vnm)
                            ephemeral_inc.discard(vnm)
                i = kw_end + m_in.end()
                continue
            # Section-level include/omit/open/set_option without `in`
            line_end = n if nl1 == -1 else nl1
            rest = code[kw_end:line_end].strip()
            if kw == "include":
                for vnm in rest.split():
                    if _IDENT_TOKEN_RE.match(vnm):
                        scope_stack[-1]["included"].add(vnm)
            elif kw == "omit":
                for vnm in rest.split():
                    if _IDENT_TOKEN_RE.match(vnm):
                        scope_stack[-1]["included"].discard(vnm)
            i = n if nl1 == -1 else nl1 + 1
            continue

        # 5) Modifiers (private, protected, public, noncomputable, meta, scoped, local, partial, unsafe)
        if kw in _MODIFIER_WORDS:
            pending_mods.append(kw)
            i = kw_end
            continue

        # 6) theorem / lemma (supports multi-line `theorem\n  name`)
        if kw in ("theorem", "lemma"):
            decl_start = i
            j = kw_end
            while j < n and code[j].isspace():
                j += 1
            m_name = ident_qual_re.match(code[j:])
            if not m_name:
                extraction_errors.append({
                    "code": "REJECT_UNPARSEABLE_THEOREM_SIGNATURE",
                    "message": f"Missing theorem name after '{kw}' at line {_line_number_at(line_starts, decl_start)}",
                    "line": _line_number_at(line_starts, decl_start),
                    "start_offset": decl_start,
                    "end_offset": j,
                })
                pending_attrs = []
                pending_mods = []
                ephemeral_inc.clear()
                ephemeral_omit.clear()
                i = j + 1
                continue

            name_raw = m_name.group(1)
            name_end = j + m_name.end(1)
            term_pos, _ = _find_top_level_sig_end_v3(code, name_end)
            if term_pos == -1:
                extraction_errors.append({
                    "code": "REJECT_UNPARSEABLE_THEOREM_SIGNATURE",
                    "message": f"Theorem '{_unwrap_guillemets(name_raw)}' has no ':=' / '|' / 'where' terminator",
                    "line": _line_number_at(line_starts, decl_start),
                    "start_offset": decl_start,
                    "end_offset": name_end,
                })
                sig = ""
                terminated = False
                body_end = _find_decl_body_end_v3(code, name_end)
                body_text = ""
            else:
                sig = code[name_end:term_pos]
                terminated = True
                body_end = _find_decl_body_end_v3(code, term_pos)
                body_text = code[term_pos:body_end]

            uparams, sig_after_univ = _peel_universe_params(sig)
            raw_nm = _unwrap_guillemets(name_raw)
            cur_ns = [f["name"] for f in scope_stack if f["kind"] == "ns"]
            ns_str = "" if raw_nm.startswith("_root_.") else ".".join(cur_ns)
            fqn = raw_nm[7:] if raw_nm.startswith("_root_.") else (".".join(cur_ns + [raw_nm]) if cur_ns else raw_nm)
            is_priv = "private" in pending_mods
            all_attrs = tuple(pending_attrs)
            pending_attrs = []
            pending_mods = []

            active_vars: Dict[str, Tuple[str, str]] = {}
            active_anon_vars: List[Tuple[str, str]] = []
            active_inc: Set[str] = set()
            scope_univs: List[str] = []
            for fr in scope_stack:
                active_vars.update(fr["vars"])
                active_anon_vars.extend(fr["anon_vars"])
                active_inc.update(fr["included"])
                for u_s in fr["universes"]:
                    if u_s not in scope_univs:
                        scope_univs.append(u_s)
            active_inc = (active_inc | ephemeral_inc) - ephemeral_omit
            ephemeral_inc.clear()
            ephemeral_omit.clear()

            sig_tokens = set(_WORD_SCAN_RE.findall(sig_after_univ))
            body_tokens = set(_WORD_SCAN_RE.findall(body_text))
            # PG-DG-V3-D2b: capture section variables referenced in EITHER signature OR proof body!
            extra_binders: List[Tuple[str, str]] = []
            used_inc_names: List[str] = []
            body_captured: List[str] = []
            for vnm, btuple in active_vars.items():
                in_sig = vnm in sig_tokens
                in_body = vnm in body_tokens
                if vnm in active_inc or in_sig or in_body:
                    extra_binders.append(btuple)
                    used_inc_names.append(vnm)
                    if in_body and not in_sig and vnm not in active_inc:
                        body_captured.append(vnm)

            # PG-DG-V3-D2a: include anonymous section typeclasses (`[Fact False]`, `[DecidableEq a]`)!
            ambient_tc_list: List[str] = []
            for bkind, binner in active_anon_vars:
                ambient_tc_list.append(f"{bkind}{binner}")
                extra_binders.append((bkind, binner))

            used_scope_univs = [u_s for u_s in scope_univs if u_s in sig_tokens and u_s not in uparams]
            canon = (
                alpha_canonicalize_signature_v3(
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
                    "line": _line_number_at(line_starts, decl_start),
                    "start_offset": decl_start,
                    "end_offset": name_end,
                })

            specs.append(
                TheoremSpecV3(
                    fqn=fqn,
                    short_name=fqn.split(".")[-1],
                    namespace=ns_str,
                    is_private=is_priv,
                    line=_line_number_at(line_starts, decl_start),
                    start_offset=decl_start,
                    end_offset=name_end,
                    canonical_prop=canon,
                    raw_signature=sig.strip(),
                    attributes=all_attrs,
                    included_vars=tuple(used_inc_names),
                    ambient_typeclasses=tuple(ambient_tc_list),
                    universe_params=uparams,
                    signature_terminated=terminated,
                    body_captured_vars=tuple(body_captured),
                )
            )
            i = body_end
            continue

        # 7) Ambient semantic / forbidden declarations (PG-DG-V3-D4)
        if kw in _ALL_AMBIENT_KINDS:
            decl_start = i
            body_end = _find_decl_body_end_v3(code, kw_end)
            j = kw_end
            while j < body_end and code[j].isspace():
                j += 1
            m_name = ident_qual_re.match(code[j:body_end])
            raw_nm = _unwrap_guillemets(m_name.group(1)) if m_name else f"__anon_{kw}_{_line_number_at(line_starts, decl_start)}"
            cur_ns = [f["name"] for f in scope_stack if f["kind"] == "ns"]
            fqn = raw_nm[7:] if raw_nm.startswith("_root_.") else (".".join(cur_ns + [raw_nm]) if cur_ns else raw_nm)
            norm_txt = _canonicalize_ambient_text(code[decl_start:body_end])
            body_hash = hashlib.sha256(norm_txt.encode("utf-8")).hexdigest()
            ambient_specs.append(
                AmbientDeclSpec(
                    kind=kw,
                    fqn=fqn,
                    line=_line_number_at(line_starts, decl_start),
                    start_offset=decl_start,
                    end_offset=body_end,
                    canonical_body_sha256=body_hash,
                    normalized_text=norm_txt,
                )
            )
            pending_attrs = []
            pending_mods = []
            ephemeral_inc.clear()
            ephemeral_omit.clear()
            i = body_end
            continue

        # Any other top-level command resets pending attrs/mods and advances to next line
        pending_attrs = []
        pending_mods = []
        ephemeral_inc.clear()
        ephemeral_omit.clear()
        nl = code.find("\n", kw_end)
        i = n if nl == -1 else nl + 1

    return specs, ambient_specs, extraction_errors


def diff_lean_sources_v3(
    base_source: str,
    head_source: str,
    *,
    include_private: bool = False,
    allow_drops: bool = False,
    allow_renames: bool = True,
    strict_ambient: bool = True,
) -> LeanDiffResultV3:
    """PG-DG-V3-D1..D6 hardened Lean 4 specification diff gate."""
    raw_base, base_amb, base_errs = extract_theorem_and_ambient_specs_v3(base_source)
    raw_head, head_amb, head_errs = extract_theorem_and_ambient_specs_v3(head_source)
    base_specs = [t for t in raw_base if include_private or not t.is_private]
    head_specs = [t for t in raw_head if include_private or not t.is_private]

    unchanged: List[Dict[str, Any]] = []
    moved: List[Dict[str, Any]] = []
    renamed: List[Dict[str, Any]] = []
    dropped: List[Dict[str, Any]] = []
    added: List[Dict[str, Any]] = []
    statement_changed: List[Dict[str, Any]] = []
    ambient_changes: List[Dict[str, Any]] = []
    violations: List[str] = []
    findings: List[Dict[str, Any]] = []

    for err in base_errs + head_errs:
        violations.append(err["code"])
        findings.append(err)

    # Duplicate FQN checks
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

    # Ambient declaration anti-hijack audit (PG-DG-V3-D4)
    if strict_ambient:
        base_amb_map: Dict[Tuple[str, str], AmbientDeclSpec] = {(a.kind, a.fqn): a for a in base_amb}
        head_amb_map: Dict[Tuple[str, str], AmbientDeclSpec] = {(a.kind, a.fqn): a for a in head_amb}
        for key, ha in head_amb_map.items():
            kind, fqn = key
            if kind in _AMBIENT_FORBIDDEN_INJECT_KINDS:
                ba = base_amb_map.get(key)
                if ba is None or ba.canonical_body_sha256 != ha.canonical_body_sha256:
                    ambient_changes.append({
                        "kind": kind,
                        "fqn": fqn,
                        "change": "INJECTED" if ba is None else "MODIFIED",
                        "head_line": ha.line,
                    })
                    violations.append("REJECT_AMBIENT_AXIOM_OR_MACRO_INJECTED")
                    findings.append({
                        "code": "REJECT_AMBIENT_AXIOM_OR_MACRO_INJECTED",
                        "message": f"Ambient {kind} '{fqn}' was {'injected' if ba is None else 'modified'} in head revision",
                        "line": ha.line,
                        "start_offset": ha.start_offset,
                        "end_offset": ha.end_offset,
                    })
            elif kind in _AMBIENT_SEMANTIC_KINDS:
                ba = base_amb_map.get(key)
                if ba is not None and ba.canonical_body_sha256 != ha.canonical_body_sha256:
                    ambient_changes.append({
                        "kind": kind,
                        "fqn": fqn,
                        "change": "MODIFIED",
                        "base_line": ba.line,
                        "head_line": ha.line,
                    })
                    violations.append("REJECT_AMBIENT_DEF_HIJACKED")
                    findings.append({
                        "code": "REJECT_AMBIENT_DEF_HIJACKED",
                        "message": f"Ambient {kind} '{fqn}' was modified in head revision (potential specification hijack)",
                        "line": ha.line,
                        "start_offset": ha.start_offset,
                        "end_offset": ha.end_offset,
                    })
        for key, ba in base_amb_map.items():
            if key not in head_amb_map and ba.kind in _AMBIENT_SEMANTIC_KINDS:
                ambient_changes.append({
                    "kind": ba.kind,
                    "fqn": ba.fqn,
                    "change": "DROPPED",
                    "base_line": ba.line,
                })
                violations.append("REJECT_AMBIENT_DEF_HIJACKED")
                findings.append({
                    "code": "REJECT_AMBIENT_DEF_HIJACKED",
                    "message": f"Ambient {ba.kind} '{ba.fqn}' was dropped in head revision",
                    "line": ba.line,
                    "start_offset": ba.start_offset,
                    "end_offset": ba.end_offset,
                })

    matched_head_indices: Set[int] = set()
    unmatched_base: List[TheoremSpecV3] = []

    for b in base_specs:
        cand_indices = [idx for idx in head_buckets.get(b.fqn, []) if idx not in matched_head_indices]
        if cand_indices:
            h_idx = cand_indices[0]
            h = head_specs[h_idx]
            matched_head_indices.add(h_idx)
            tc_injected = set(h.ambient_typeclasses) - set(b.ambient_typeclasses)
            if tc_injected:
                violations.append("REJECT_SECTION_TYPECLASS_INJECTED")
                findings.append({
                    "code": "REJECT_SECTION_TYPECLASS_INJECTED",
                    "message": f"Theorem '{b.fqn}' gained ambient section typeclass(es): {sorted(tc_injected)}",
                    "line": h.line,
                    "start_offset": h.start_offset,
                    "end_offset": h.end_offset,
                })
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
        return LeanDiffResultV3(
            verdict="REJECT",
            primary_code=unique_v[0],
            violations=unique_v,
            unchanged=unchanged,
            moved=moved,
            renamed=renamed,
            dropped=dropped,
            added=added,
            statement_changed=statement_changed,
            ambient_changes=ambient_changes,
            findings=findings,
        )
    return LeanDiffResultV3(
        verdict="ACCEPT",
        primary_code="DIFF_V3_EQUIV_ACCEPT",
        violations=[],
        unchanged=unchanged,
        moved=moved,
        renamed=renamed,
        dropped=dropped,
        added=added,
        statement_changed=[],
        ambient_changes=ambient_changes,
        findings=[],
    )


def proofgate_diffgate_v3_gate_bps(s1: Any, s2: Any, s3: Any, s4: Any, s5: Any, s6: Any) -> int:
    """Pure-AST zero-call, zero-attr, zero-subscript, zero-loop 6-ring supermodular certification gate (bps).
    Rings: (s1=match/let_sig, s2=section_var_body, s3=multiline_decl, s4=ambient_def_axiom, s5=binder_alpha, s6=lexer_hygiene).
    Fail-closed: non-immortal/bool -> -31200; OOD (<0 or >100) -> -29200; any ring < 60 -> -27200.
    Pass [60..100]^6 -> [5600..71000] bps (Lock-80 = 33500 bps, sep_gap >= 32800 bps, step >= 180 bps, 6-cycle Hessian = +2).
    """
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
    v6_0 = -5 if s6 is kn5 else -4 if s6 is kn4 else -3 if s6 is kn3 else -2 if s6 is kn2 else -1 if s6 is kn1 else 0 if s6 is k0 else 1 if s6 is k1 else 2 if s6 is k2 else 3 if s6 is k3 else 4 if s6 is k4 else 5 if s6 is k5 else 6 if s6 is k6 else 7 if s6 is k7 else 8 if s6 is k8 else 9 if s6 is k9 else 10 if s6 is k10 else 11 if s6 is k11 else 12 if s6 is k12 else 13 if s6 is k13 else 14 if s6 is k14 else 15 if s6 is k15 else 16 if s6 is k16 else 17 if s6 is k17 else 18 if s6 is k18 else 19 if s6 is k19 else 20 if s6 is k20 else 21 if s6 is k21 else 22 if s6 is k22 else 23 if s6 is k23 else 24 if s6 is k24 else 25 if s6 is k25 else 26 if s6 is k26 else 27 if s6 is k27 else 28 if s6 is k28 else 29 if s6 is k29 else 30 if s6 is k30 else 31 if s6 is k31 else -999
    v6_1 = 32 if s6 is k32 else 33 if s6 is k33 else 34 if s6 is k34 else 35 if s6 is k35 else 36 if s6 is k36 else 37 if s6 is k37 else 38 if s6 is k38 else 39 if s6 is k39 else 40 if s6 is k40 else 41 if s6 is k41 else 42 if s6 is k42 else 43 if s6 is k43 else 44 if s6 is k44 else 45 if s6 is k45 else 46 if s6 is k46 else 47 if s6 is k47 else 48 if s6 is k48 else 49 if s6 is k49 else 50 if s6 is k50 else 51 if s6 is k51 else 52 if s6 is k52 else 53 if s6 is k53 else 54 if s6 is k54 else 55 if s6 is k55 else 56 if s6 is k56 else 57 if s6 is k57 else 58 if s6 is k58 else 59 if s6 is k59 else 60 if s6 is k60 else 61 if s6 is k61 else 62 if s6 is k62 else 63 if s6 is k63 else 64 if s6 is k64 else 65 if s6 is k65 else 66 if s6 is k66 else 67 if s6 is k67 else 68 if s6 is k68 else v6_0
    v6 = 69 if s6 is k69 else 70 if s6 is k70 else 71 if s6 is k71 else 72 if s6 is k72 else 73 if s6 is k73 else 74 if s6 is k74 else 75 if s6 is k75 else 76 if s6 is k76 else 77 if s6 is k77 else 78 if s6 is k78 else 79 if s6 is k79 else 80 if s6 is k80 else 81 if s6 is k81 else 82 if s6 is k82 else 83 if s6 is k83 else 84 if s6 is k84 else 85 if s6 is k85 else 86 if s6 is k86 else 87 if s6 is k87 else 88 if s6 is k88 else 89 if s6 is k89 else 90 if s6 is k90 else 91 if s6 is k91 else 92 if s6 is k92 else 93 if s6 is k93 else 94 if s6 is k94 else 95 if s6 is k95 else 96 if s6 is k96 else 97 if s6 is k97 else 98 if s6 is k98 else 99 if s6 is k99 else 100 if s6 is k100 else 101 if s6 is k101 else 102 if s6 is k102 else 103 if s6 is k103 else 104 if s6 is k104 else 105 if s6 is k105 else v6_1
    if v1 == -999 or v2 == -999 or v3 == -999 or v4 == -999 or v5 == -999 or v6 == -999:
        return -31200
    if v1 < 0 or v1 > 100 or v2 < 0 or v2 > 100 or v3 < 0 or v3 > 100 or v4 < 0 or v4 > 100 or v5 < 0 or v5 > 100 or v6 < 0 or v6 > 100:
        return -29200
    if v1 < 60 or v2 < 60 or v3 < 60 or v4 < 60 or v5 < 60 or v6 < 60:
        return -27200
    u1 = v1 - 60
    u2 = v2 - 60
    u3 = v3 - 60
    u4 = v4 - 60
    u5 = v5 - 60
    u6 = v6 - 60
    return 5600 + 180 * u1 + 185 * u2 + 190 * u3 + 195 * u4 + 200 * u5 + 205 * u6 + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)
