# SPDX-License-Identifier: MIT
"""ProofGate LeanGate v3.0.0 Hardened: Closes D1-D6 live bypasses on lean_gate.py v2.4.

Closes:
- D1 (MULTILINE_DECL_AND_OPEN_IN_BYPASS): Multi-line `theorem\n name`, `lemma\n name`,
  and modifier/open-in split declarations invisible to v2.4 line-by-line regex.
- D2 (GUILLEMET_SET_OPTION_AND_MODIFIER_BYPASS): French guillemet `set_option` bypasses
  such as `set_option «warningAsError» false`, `set_option «debug».«skipKernelTC» true`,
  `set_option «linter».«unusedVariables» false`, and `set_option «autoImplicit» true`.
- D3 (SECTION_VARIABLE_INCLUDE_VACUITY_BYPASS): Enclosing `section` / `namespace`
  `variable (h : False)` + `include h` (or uninhabited/contradictory section variables)
  smuggled into theorems without appearing in the theorem header.
- D4 (ABBREV_DEF_UNINHABITED_ALIAS_BYPASS): Transitive `abbrev` / `def` aliases for
  uninhabited domains (`abbrev MyBot := False`, `abbrev Z0 := Fin 0`, multi-hop chains).
- D5 (METAPROG_MACRO_ELAB_SYNTAX_SMUGGLING_BYPASS): Metaprogramming escape surfaces
  (`macro`, `macro_rules`, `elab`, `elab_rules`, `syntax`, `run_cmd`, `initialize`,
  `builtin_initialize`, `closeMainGoal`, `evalSorry`).
- D6 (G30_PREFIX_DIV_INV_BYPASS): Prefix/functional division, modulo, and reciprocal
  junk-value terms (`Nat.div`, `Int.ediv`, `Int.tdiv`, `Int.fdiv`, `HDiv.hDiv`,
  `Nat.mod`, `Int.emod`, `Inv.inv`, `⁻¹`) with literal 0, algebraic zero, or unguarded
  denominators.

Also provides `proofgate_leangate_v3_6ring_gate_bps`: a Pure-AST zero-call, zero-attr,
zero-FloorDiv, zero-loop 6-ring supermodular certification gate (bps).
Zero chr(36) policy compliant (USD only).
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
import hashlib
import collections
import re
import threading
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

try:
    from .v134_setoption_guard import static_audit_lean_source as _v134_static_audit_lean_source
except ImportError:
    try:
        from v134_setoption_guard import static_audit_lean_source as _v134_static_audit_lean_source  # type: ignore[no-redef]
    except ImportError:
        _v134_static_audit_lean_source = None  # type: ignore[assignment]

try:
    from .lean_gate import (
        HARDENED_LEAN_CLI_FLAGS,
    STATIC_ACCEPT_CODE,
        LeanGateResult,
        STANDARD_AXIOMS,
        TAINT_CLEAN,
        TAINT_JUNK_VALUE,
        TAINT_KERNEL_ESCAPE,
        TAINT_VACUOUS,
        _detect_vacuous_hypotheses,
        _detect_vacuous_hypotheses_atoms,
        _extract_binder_groups,
        _find_top_level_sig_end,
        _g30_collect_scoped_shadows,
        _g30_extract_header_and_body,
        _g30_extract_polarity_safe_guards,
        _g30_find_matching_delim,
        _g30_is_algebraic_zero_or_nonpos_expr,
        _g30_is_provably_pos_contract,
        _g30_parse_header_structure,
        _is_uninhabited_domain,
        _normalize_prop,
        _skip_optional_universe_params,
        _unwrap_guillemets,
        audit_lean_cli_flags,
        audit_lean_declaration_g30,
        _METAPROG_LEAN_ATTR_HEADS,
    check_lean_source,
    iter_lean_attribute_entries,
        lattice_join,
        lex_lean_source,
    )
except ImportError:
    from lean_gate import (  # type: ignore[no-redef]
        HARDENED_LEAN_CLI_FLAGS,
        LeanGateResult,
        STANDARD_AXIOMS,
        TAINT_CLEAN,
        TAINT_JUNK_VALUE,
        TAINT_KERNEL_ESCAPE,
        TAINT_VACUOUS,
        _detect_vacuous_hypotheses,
        _detect_vacuous_hypotheses_atoms,
        _extract_binder_groups,
        _find_top_level_sig_end,
        _g30_collect_scoped_shadows,
        _g30_extract_header_and_body,
        _g30_extract_polarity_safe_guards,
        _g30_find_matching_delim,
        _g30_is_algebraic_zero_or_nonpos_expr,
        _g30_is_provably_pos_contract,
        _g30_parse_header_structure,
        _is_uninhabited_domain,
        _normalize_prop,
        _skip_optional_universe_params,
        _unwrap_guillemets,
        audit_lean_cli_flags,
        audit_lean_declaration_g30,
        check_lean_source,
        lattice_join,
        lex_lean_source,
    )

_UNICODE_IDENT = r"(?![0-9\u2070-\u209f])\w[\w'\u0300-\u036f]*"
_V3_IDENT_TOK_RE = re.compile(_UNICODE_IDENT)
_IDENT_SEG = rf"(?:\u00ab[^\u00ab\u00bb]+\u00bb|{_UNICODE_IDENT})"
_IDENT_QUAL = rf"{_IDENT_SEG}(?:\.{_IDENT_SEG})*"

_MODIFIER_WORDS = (
    "private",
    "protected",
    "public",
    "noncomputable",
    "meta",
    "scoped",
    "local",
    "unsafe",
)

_MULTILINE_DECL_RE = re.compile(
    rf"(?<![.\w'\u00bb])(?P<kind>theorem|lemma)\s+(?P<name>{_IDENT_QUAL})(?![\w'.\u00ab])",
    re.MULTILINE,
)

_ALIAS_DECL_RE = re.compile(
    rf"(?m)^\s*(?:(?:private|protected|public|noncomputable|local|scoped)\s+)*"
    rf"(?:abbrev|def)\s+(?P<name>{_IDENT_QUAL})(?:\.\{{[^}}]*\}})?"
    rf"(?P<binders>(?:\s*(?:\([^()\n]*\)|\{{[^{{}}\n]*\}}|\[[^\[\]\n]*\]))*)"
    rf"\s*(?::\s*(?:Prop|Type(?:\s+\d+)?|Sort(?:\s+\d+)?))?\s*:=\s*(?P<rhs>[^\n]+)"
)

_METAPROG_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    (
        "METAPROG_MACRO_ELAB_DECL",
        re.compile(
            r"(?m)^\s*(?:(?:local|scoped|private|protected|noncomputable|meta)\s+|open\s+[^\n]+?\s+in\s+|set_option\s+[^\n]+?\s+in\s+)*"
            r"(?:macro_rules|macro|elab_rules|elab|command_elab|term_elab|by_elab|declare_syntax_cat|syntax|run_cmd|initialize|builtin_initialize|infix[lr]?|prefix|postfix|notation|(?:builtin_)?d?simproc|binder_predicate|unif_hint)\b"
        ),
    ),
    (
        "METAPROG_TACTIC_KERNEL_API",
        re.compile(
            r"\b(?:Lean\.Elab\.Tactic\.closeMainGoal|closeMainGoal|evalSorry|Lean\.Meta\.mkSorry|Environment\.addDecl|run_tac)\b"
        ),
    ),
)

_PREFIX_DIV_FN_RE = re.compile(
    r"\b(?P<fn>Nat\.div|Int\.ediv|Int\.tdiv|Int\.fdiv|Int\.div|HDiv\.hDiv|Div\.div|Nat\.mod|Int\.emod|Int\.tmod|Int\.fmod|HMod\.hMod|Mod\.mod)\b"
)

_DOT_DIV_MOD_RE = re.compile(
    r"\.(?P<fn>div|mod|ediv|tdiv|fdiv|emod|tmod|fmod)\b"
)

_DIV_MOD_NS_PREFIXES = frozenset({
    "Nat", "Int", "Rat", "Real", "Div", "HDiv", "Mod", "HMod", "_root_",
    "Fin", "UInt8", "UInt16", "UInt32", "UInt64", "USize",
})

_PREFIX_INV_RE = re.compile(
    r"\b(?P<fn>Inv\.inv)\s+(?P<arg>\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*|-?\d+)"
)

_POSTFIX_INV_RE = re.compile(
    r"(?P<arg>\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*|-?\d+)\s*⁻¹"
)


def _strip_guillemets_for_options(text: str) -> str:
    """Unwrap Lean 4 French guillemets «ident» -> ident for option/keyword hygiene checks."""
    return _unwrap_guillemets(text)


_GUILLEMET_LINEBREAK_CHARS: Tuple[str, ...] = (
    "\r",
    "\n",
    "\x0b",
    "\x0c",
    "\x1c",
    "\x1d",
    "\x1e",
    "\x85",
    "\u2028",
    "\u2029",
)
_GUILLEMET_DEFAULT_SENTINELS: Tuple[str, ...] = (
    "\ue000",
    "\ue001",
    "\ue002",
    "\ue003",
    "\ue004",
    "\ue005",
    "\ue006",
    "\ue007",
    "\ue008",
    "\ue009",
)
_PUA_START_CP: int = 0xE000
_PUA_END_CP: int = 0xF8FF
_PUA_TOTAL_SLOTS: int = _PUA_END_CP - _PUA_START_CP + 1
_LEGACY_GUIL_LOCK = threading.Lock()
_LEGACY_PUA_CURSOR: int = 0
_LEGACY_FLAT_TO_GMAP: "collections.OrderedDict[str, Tuple[Tuple[str, str], ...]]" = collections.OrderedDict()
_LEGACY_SENTINEL_TO_ORIG: "collections.OrderedDict[str, str]" = collections.OrderedDict()


def _alloc_collision_free_guillemet_map(
    text: str,
    *,
    start_offset: int = 0,
) -> Tuple[Tuple[Tuple[str, str], ...], bool, int]:
    """Pure collision-free BMP PUA sentinel allocator starting at `start_offset` (Theorems 8C-4, 10C-2, 10C-3)."""
    used = {ch for ch in text if _PUA_START_CP <= ord(ch) <= _PUA_END_CP}
    need = len(_GUILLEMET_LINEBREAK_CHARS)
    chosen: List[str] = []
    scanned = 0
    idx = start_offset % _PUA_TOTAL_SLOTS
    while scanned < _PUA_TOTAL_SLOTS and len(chosen) < need:
        ch = chr(_PUA_START_CP + idx)
        idx = (idx + 1) % _PUA_TOTAL_SLOTS
        scanned += 1
        if ch not in used:
            chosen.append(ch)
            used.add(ch)
    if len(chosen) < need:
        return tuple(zip(_GUILLEMET_LINEBREAK_CHARS, _GUILLEMET_DEFAULT_SENTINELS)), True, idx
    return tuple(zip(_GUILLEMET_LINEBREAK_CHARS, chosen)), False, idx


def _flatten_guillemet_newlines_with_map(
    text: str,
) -> Tuple[str, Tuple[Tuple[str, str], ...], bool]:
    """Pure reentrant flattener returning `(flat_text, gmap, pua_exhausted)` with zero shared mutable state."""
    gmap, exhausted, _ = _alloc_collision_free_guillemet_map(text, start_offset=0)

    def _repl(m: re.Match[str]) -> str:
        s = m.group(0)
        for src_ch, dst_ch in gmap:
            if src_ch in s:
                s = s.replace(src_ch, dst_ch)
        return s

    return re.sub(r"\u00ab[^\u00ab\u00bb]+\u00bb", _repl, text), gmap, exhausted


def _flatten_guillemet_newlines(text: str) -> str:
    """1-arg reentrant/interleaving-safe wrapper using rotating disjoint BMP PUA sentinels + exact output map cache."""
    global _LEGACY_PUA_CURSOR
    with _LEGACY_GUIL_LOCK:
        gmap, _exhausted, next_cursor = _alloc_collision_free_guillemet_map(
            text,
            start_offset=_LEGACY_PUA_CURSOR,
        )
        _LEGACY_PUA_CURSOR = next_cursor

        def _repl(m: re.Match[str]) -> str:
            s = m.group(0)
            for src_ch, dst_ch in gmap:
                if src_ch in s:
                    s = s.replace(src_ch, dst_ch)
            return s

        flat_spans: List[str] = []
        def _repl_collect(m: re.Match[str]) -> str:
            out_s = _repl(m)
            flat_spans.append(out_s)
            return out_s

        flat = re.sub(r"\u00ab[^\u00ab\u00bb]+\u00bb", _repl_collect, text)
        for key_s in (flat, *flat_spans, *(sp[1:-1] for sp in flat_spans)):
            _LEGACY_FLAT_TO_GMAP[key_s] = gmap
            _LEGACY_FLAT_TO_GMAP.move_to_end(key_s)
        while len(_LEGACY_FLAT_TO_GMAP) > 4096:
            _LEGACY_FLAT_TO_GMAP.popitem(last=False)
        for src_ch, dst_ch in gmap:
            _LEGACY_SENTINEL_TO_ORIG[dst_ch] = src_ch
            _LEGACY_SENTINEL_TO_ORIG.move_to_end(dst_ch)
        while len(_LEGACY_SENTINEL_TO_ORIG) > 5120:
            _LEGACY_SENTINEL_TO_ORIG.popitem(last=False)
        return flat


def _restore_guillemet_newlines(
    text: str,
    gmap: Optional[Sequence[Tuple[str, str]]] = None,
) -> str:
    """Restore line-break characters using explicit `gmap` (pure) or rotating disjoint sentinel registry (1-arg)."""
    if gmap is not None:
        s = text
        for src_ch, dst_ch in reversed(gmap):
            if dst_ch in s:
                s = s.replace(dst_ch, src_ch)
        return s
    with _LEGACY_GUIL_LOCK:
        exact_gmap = _LEGACY_FLAT_TO_GMAP.get(text)
        if exact_gmap is not None:
            s = text
            for src_ch, dst_ch in reversed(exact_gmap):
                if dst_ch in s:
                    s = s.replace(dst_ch, src_ch)
            return s
        if not any(_PUA_START_CP <= ord(ch) <= _PUA_END_CP for ch in text):
            return text
        return "".join(_LEGACY_SENTINEL_TO_ORIG.get(ch, ch) for ch in text)


def _split_qual_ident_segments(
    qual_raw: str,
    gmap: Optional[Sequence[Tuple[str, str]]] = None,
) -> List[str]:
    segs = [
        _restore_guillemet_newlines(_unwrap_guillemets(seg), gmap).strip()
        for seg in re.findall(_IDENT_SEG, qual_raw)
    ]
    return [sg for sg in segs if sg]


def _scoped_name_candidates(
    cur_ns: Sequence[str],
    qual_raw: str,
    gmap: Optional[Sequence[Tuple[str, str]]] = None,
) -> List[str]:
    segs = _split_qual_ident_segments(qual_raw, gmap)
    if not segs:
        return []
    if segs[0] == "_root_":
        core = segs[1:]
        if not core:
            return []
        fqn = ".".join(core)
        return [fqn, f"_root_.{fqn}"]
    full = list(cur_ns) + segs
    out: List[str] = []
    for k in range(len(full)):
        cand = ".".join(full[k:])
        if cand not in out:
            out.append(cand)
    if cur_ns:
        rfqn = "_root_." + ".".join(full)
        if rfqn not in out:
            out.append(rfqn)
    return out


def _collapse_spaces_keep_ident_newlines(text: str) -> str:
    return re.sub(r"[ \t]+", " ", text).strip()


def _extract_empty_inductives_and_structure_fields(code_only: str) -> Tuple[Dict[str, str], Dict[str, List[Tuple[str, str]]]]:
    """D7+D8 closure: detect zero-constructor inductives and structure field types (multiline & namespace-aware)."""
    empty_inductives: Dict[str, str] = {}
    struct_fields: Dict[str, List[Tuple[str, str]]] = {}
    flat_code, gmap, _ = _flatten_guillemet_newlines_with_map(code_only)
    lines = [ln.rstrip("\r") for ln in flat_code.split("\n")]
    bs = chr(92)
    ns_re = re.compile(rf"^{bs}s*namespace{bs}s+({_IDENT_QUAL}){bs}s*{bs}Z")
    sec_re = re.compile(rf"^{bs}s*(?:(?:public|meta|noncomputable){bs}s+)?(?:section|mutual)(?:{bs}s+({_IDENT_QUAL}))?{bs}s*{bs}Z")
    end_re = re.compile(rf"^{bs}s*end(?:{bs}s+({_IDENT_QUAL}))?{bs}s*{bs}Z")
    ind_re = re.compile(
        f"^{bs}s*(?:(?:private|protected|public|noncomputable){bs}s+)*inductive{bs}s+(?P<name>{_IDENT_QUAL})(?![{bs}w'.\u00ab])"
    )
    str_re = re.compile(
        f"^{bs}s*(?:(?:private|protected|public|noncomputable){bs}s+)*structure{bs}s+(?P<name>{_IDENT_QUAL})(?![{bs}w'.\u00ab])"
    )
    top_cmd_re = re.compile(
        f"^(?:theorem|lemma|def|abbrev|inductive|structure|class|instance|axiom|opaque|section|namespace|end|variable|include|open|set_option|#print|#check|#eval|example|private|protected|public|noncomputable|@{bs}[){bs}b"
    )
    field_re = re.compile(f"^{bs}s+(?P<fname>{_IDENT_SEG}){bs}s*:{bs}s*(?P<ftype>.+){bs}Z")

    scope_stack: List[Tuple[str, str]] = []

    def _cur_ns() -> List[str]:
        return [nm for kind, nm in scope_stack if kind == "ns"]

    i = 0
    n = len(lines)
    while i < n:
        ln = lines[i]
        m_ns = ns_re.match(ln)
        if m_ns:
            for seg in _split_qual_ident_segments(m_ns.group(1), gmap):
                scope_stack.append(("ns", seg))
            i += 1
            continue
        m_sec = sec_re.match(ln)
        if m_sec:
            sname = ".".join(_split_qual_ident_segments(m_sec.group(1), gmap)) if m_sec.group(1) else ""
            scope_stack.append(("sec", sname))
            i += 1
            continue
        m_end = end_re.match(ln)
        if m_end:
            pops = len(_split_qual_ident_segments(m_end.group(1), gmap)) if m_end.group(1) else 1
            for _ in range(max(1, pops)):
                if scope_stack:
                    scope_stack.pop()
            i += 1
            continue

        m_ind = ind_re.match(ln)
        if m_ind:
            cands = _scoped_name_candidates(_cur_ns(), m_ind.group("name"), gmap)
            has_ctor = False
            j = i + 1
            while j < n:
                nxt = lines[j]
                stripped = nxt.strip()
                if not stripped:
                    j += 1
                    continue
                if top_cmd_re.match(nxt):
                    break
                if stripped.startswith("|"):
                    has_ctor = True
                    break
                j += 1
            if cands and not has_ctor:
                for cname in cands:
                    empty_inductives[cname] = "empty_inductive"
            i = j
            continue

        m_str = str_re.match(ln)
        if m_str:
            cands = _scoped_name_candidates(_cur_ns(), m_str.group("name"), gmap)
            fields: List[Tuple[str, str]] = []
            j = i + 1
            while j < n:
                nxt = lines[j]
                stripped = nxt.strip()
                if not stripped:
                    j += 1
                    continue
                if top_cmd_re.match(nxt) or (not nxt[0].isspace()):
                    break
                mf = field_re.match(nxt)
                if mf:
                    fname = _restore_guillemet_newlines(_unwrap_guillemets(mf.group("fname")), gmap).strip()
                    ftype = _collapse_spaces_keep_ident_newlines(
                        _restore_guillemet_newlines(_unwrap_guillemets(mf.group("ftype")), gmap)
                    )
                    if fname and ftype:
                        fields.append((fname, ftype))
                j += 1
            if cands and fields:
                for cname in cands:
                    struct_fields[cname] = fields
            i = j
            continue
        i += 1
    return empty_inductives, struct_fields


def _extract_uninhabited_aliases(code_only: str) -> Dict[str, str]:
    """Compute transitive closure (depth <= 16) of abbrev/def aliases resolving to uninhabited domains."""
    flat_code, gmap, _ = _flatten_guillemet_newlines_with_map(code_only)
    flat_lines = [ln + "\n" for ln in flat_code.split("\n")]
    ns_re = re.compile(rf"^\s*namespace\s+({_IDENT_QUAL})\s*\Z")
    sec_re = re.compile(rf"^\s*(?:(?:public|meta|noncomputable)\s+)?(?:section|mutual)(?:\s+({_IDENT_QUAL}))?\s*\Z")
    end_re = re.compile(rf"^\s*end(?:\s+({_IDENT_QUAL}))?\s*\Z")
    scope_stack: List[Tuple[str, str]] = []
    line_ns_list: List[List[str]] = []
    for raw_ln in flat_lines:
        ln = raw_ln.rstrip("\r\n")
        if (m_ns := ns_re.match(ln)) is not None:
            for seg in _split_qual_ident_segments(m_ns.group(1), gmap):
                scope_stack.append(("ns", seg))
        elif (m_sec := sec_re.match(ln)) is not None:
            sname = ".".join(_split_qual_ident_segments(m_sec.group(1), gmap)) if m_sec.group(1) else ""
            scope_stack.append(("sec", sname))
        elif (m_end := end_re.match(ln)) is not None:
            pops = len(_split_qual_ident_segments(m_end.group(1), gmap)) if m_end.group(1) else 1
            for _ in range(max(1, pops)):
                if scope_stack:
                    scope_stack.pop()
        line_ns_list.append([nm for kind, nm in scope_stack if kind == "ns"])

    raw_aliases: Dict[str, str] = {}
    param_aliases: Set[str] = set()
    for m in _ALIAS_DECL_RE.finditer(flat_code):
        line_idx = flat_code[: m.start()].count("\n")
        cur_ns = line_ns_list[line_idx] if line_idx < len(line_ns_list) else []
        cands = _scoped_name_candidates(cur_ns, m.group("name"), gmap)
        rhs = _collapse_spaces_keep_ident_newlines(
            _restore_guillemet_newlines(_unwrap_guillemets(m.group("rhs")), gmap)
        )
        binders = (m.group("binders") or "").strip()
        if cands and rhs:
            for cname in cands:
                raw_aliases[cname] = rhs
                if binders:
                    param_aliases.add(cname)

    empty_inductives, struct_fields = _extract_empty_inductives_and_structure_fields(code_only)
    uninhabited_map: Dict[str, str] = dict(empty_inductives)
    for sname, fields in struct_fields.items():
        for fname, ftype in fields:
            if _is_uninhabited_domain(_normalize_prop(ftype)):
                uninhabited_map[sname] = f"structure_uninhabited_field({fname}: {ftype})"
                break
    for name, rhs in raw_aliases.items():
        rhs_norm = _normalize_prop(rhs)
        if _is_uninhabited_domain(rhs_norm):
            uninhabited_map[name] = f"param_alias({rhs_norm})" if name in param_aliases else rhs_norm

    for _ in range(16):
        changed = False
        for name, rhs in raw_aliases.items():
            if name in uninhabited_map:
                continue
            if rhs in uninhabited_map:
                root_desc = uninhabited_map[rhs]
                uninhabited_map[name] = f"param_alias({rhs} -> {root_desc})" if name in param_aliases else f"{rhs} -> {root_desc}"
                changed = True
                continue
            for alias_k, alias_root in list(uninhabited_map.items()):
                if re.search(rf"\b(?:Prod|PProd|PLift|ULift)\b.*(?<![.\w']){re.escape(alias_k)}(?![.\w'])", rhs):
                    uninhabited_map[name] = f"{rhs} (via {alias_k} -> {alias_root})"
                    changed = True
                    break
                if re.search(rf"(?:(?<![.\w']){re.escape(alias_k)}(?![.\w'])\s*×|×\s*(?<![.\w']){re.escape(alias_k)}(?![.\w']))", rhs):
                    uninhabited_map[name] = f"{rhs} (via {alias_k} -> {alias_root})"
                    changed = True
                    break
        for sname, fields in struct_fields.items():
            if sname in uninhabited_map:
                continue
            for fname, ftype in fields:
                if ftype in uninhabited_map:
                    uninhabited_map[sname] = f"structure_uninhabited_field({fname}: {ftype} -> {uninhabited_map[ftype]})"
                    changed = True
                    break
        if not changed:
            break
    return uninhabited_map


def _substitute_aliases_in_sig(sig: str, uninhabited_aliases: Mapping[str, str]) -> str:
    """Replace known uninhabited alias identifiers (including D13 parameterized applications) with `False`."""
    if not uninhabited_aliases:
        return sig
    out = _unwrap_guillemets(sig)
    for alias_name in sorted(uninhabited_aliases.keys(), key=len, reverse=True):
        val = uninhabited_aliases.get(alias_name, "")
        if val.startswith("param_alias("):
            out = re.sub(
                rf"(?<![.\w']){re.escape(alias_name)}(?![.\w'])(?:\s+(?:\([^()\n]*\)|[A-Za-z0-9_'.]+))*",
                "False",
                out,
            )
        else:
            out = re.sub(rf"(?<![.\w']){re.escape(alias_name)}(?![.\w'])", "False", out)
    return out


def _scan_multiline_declarations_and_scopes(
    code_only: str,
    uninhabited_aliases: Mapping[str, str],
) -> Dict[str, Any]:
    """Delegate to shared token-stream scanner and annotate own/alias/section vacuity."""
    from .lean_decl_scanner import scan_lean_declarations_and_scopes

    scanned = scan_lean_declarations_and_scopes(
        code_only,
        extract_binder_groups=_extract_binder_groups,
        skip_optional_universe_params=_skip_optional_universe_params,
        find_top_level_sig_end=_find_top_level_sig_end,
    )
    thms = scanned["theorems"]
    for idx_t, thm in enumerate(thms):
        sig = thm["sig"]
        sig_end = thm["sig_end"]
        body_preview = code_only[sig_end : min(len(code_only), sig_end + 1200)] if sig_end != -1 else ""
        included_names = thm.get("included_names", set())
        inherited_binders: List[str] = []
        for b_kind, inner in thm.get("section_binders", ()):
            if b_kind == "[":
                inherited_binders.append(f"[{inner}]")
            elif ":" in inner:
                lhs, _ = inner.split(":", 1)
                vnames = [_unwrap_guillemets(t) for t in re.findall(_IDENT_SEG, lhs)]
                _unw_body = _unwrap_guillemets(sig + " " + body_preview)
                _used_toks = set(_V3_IDENT_TOK_RE.findall(_unw_body))
                if any(vn in included_names or vn in _used_toks or (vn and vn in _unw_body and re.search(rf"(?<![\w']){re.escape(vn)}(?![\w'])", _unw_body)) for vn in vnames):
                    inherited_binders.append(f"({inner})")
        sig_with_aliases = _substitute_aliases_in_sig(sig, uninhabited_aliases)
        alias_vacuity = _detect_vacuous_hypotheses(sig_with_aliases) if sig_with_aliases else None
        own_vacuity = _detect_vacuous_hypotheses(sig) if sig else None
        section_vacuity: Optional[str] = None
        if inherited_binders:
            inh_with_aliases = _substitute_aliases_in_sig(" ".join(inherited_binders), uninhabited_aliases)
            combined_sig = inh_with_aliases + " " + sig_with_aliases
            comb_vac = _detect_vacuous_hypotheses(combined_sig)
            if comb_vac is not None and own_vacuity is None:
                section_vacuity = comb_vac
        thm["own_vacuity"] = own_vacuity
        thm["alias_vacuity"] = alias_vacuity if (alias_vacuity is not None and own_vacuity is None) else None
        thm["section_vacuity"] = section_vacuity
    return scanned


def _parse_two_lean_args(text: str, start_idx: int) -> Optional[Tuple[str, str]]:
    """Extract the next two whitespace-separated Lean argument expressions (atom or parenthesized)."""
    args: List[str] = []
    i = start_idx
    n = len(text)
    for _ in range(2):
        while i < n and text[i].isspace():
            i += 1
        if i >= n:
            return None
        if text[i] == "(":
            close_i = _g30_find_matching_delim(text, i)
            args.append(text[i : close_i + 1])
            i = close_i + 1
        else:
            j = i
            while j < n and (text[j].isalnum() or text[j] in "_'.-"):
                j += 1
            if j == i:
                return None
            args.append(text[i:j])
            i = j
    return args[0], args[1]


def _audit_g30_prefix_div_and_inv(decl_name: str, decl_src: str, start_line: int, section_binders: Optional[Sequence[Tuple[str, str]]] = None, *, already_lexed: bool = False) -> List[Dict[str, Any]]:
    """D6 closure: detect unguarded prefix Nat.div/Int.ediv/HDiv.hDiv/Nat.mod/Inv.inv/⁻¹ zero denominators."""
    if not (_PREFIX_DIV_FN_RE.search(decl_src) or _PREFIX_INV_RE.search(decl_src) or _DOT_DIV_MOD_RE.search(decl_src) or "⁻¹" in decl_src):
        return []
    clean = decl_src if already_lexed else lex_lean_source(decl_src)["code_only"]
    header, _ = _g30_extract_header_and_body(clean)
    types, hyps, _ = _g30_parse_header_structure(header)
    if section_binders:
        for _bkind, _binner in section_binders:
            if ":" in _binner:
                _blhs, _brhs = _binner.split(":", 1)
                _brhs = _brhs.strip()
                for _sv in re.findall(_UNICODE_IDENT, _blhs):
                    if _sv and _sv not in types:
                        types[_sv] = _brhs
    guards = _g30_extract_polarity_safe_guards(hyps, types)
    tracked = set(guards.keys()) | set(types.keys())
    shadows = _g30_collect_scoped_shadows(clean, tracked)

    def is_shadowed(v: str, pos: int) -> bool:
        return any(lo <= pos < hi for lo, hi in shadows.get(v, ()))

    def _check_denom(denom_expr: str, pos: int, fn_tag: str) -> Optional[Dict[str, Any]]:
        d_norm = _normalize_prop(denom_expr)
        line_no = start_line + clean[:pos].count("\n")
        if d_norm == "0" or _g30_is_algebraic_zero_or_nonpos_expr(denom_expr) is not None:
            if d_norm == "0" or "const_nonpos(0)" in str(_g30_is_algebraic_zero_or_nonpos_expr(denom_expr)) or "self_cancel" in str(_g30_is_algebraic_zero_or_nonpos_expr(denom_expr)) or "mul_zero" in str(_g30_is_algebraic_zero_or_nonpos_expr(denom_expr)):
                return {
                    "code": "REJECT_G30_PREFIX_DIVZERO",
                    "message": f"Theorem '{decl_name}' calls {fn_tag} with zero denominator '{d_norm}'",
                    "line": line_no,
                    "fn": fn_tag,
                }
        if re.match(r"^-?\d+\Z", d_norm) and int(d_norm) != 0:
            return None
        from .denom_positivity_guard import DenomVerdict, classify_denominator
        _nat_vars = {k for k, t in types.items() if t.strip() in ("Nat", "ℕ")}
        _nz_vars = {k for k, s in guards.items() if "NONZERO" in s}
        _pos_vars = {k for k, s in guards.items() if "POS" in s}
        if classify_denominator(denom_expr, nonzero_vars=_nz_vars, pos_vars=_pos_vars, nat_vars=_nat_vars, is_shadowed=lambda v, _p=pos: is_shadowed(v, _p)) == DenomVerdict.NONZERO:
            return None
        if _g30_is_provably_pos_contract(denom_expr, types, guards, is_shadowed, pos) is not None:
            return None
        if re.match(rf"^{_UNICODE_IDENT}\Z", d_norm):
            if "NONZERO" in guards.get(d_norm, set()) and not is_shadowed(d_norm, pos):
                return None
            return {
                "code": "REJECT_G30_PREFIX_DIVZERO",
                "message": f"Theorem '{decl_name}' calls {fn_tag} with unguarded/shadowed denominator '{d_norm}'",
                "line": line_no,
                "fn": fn_tag,
            }
        return {
            "code": "REJECT_G30_PREFIX_DIVZERO",
            "message": f"Theorem '{decl_name}' calls {fn_tag} with unguarded compound denominator '{d_norm}'",
            "line": line_no,
            "fn": fn_tag,
        }

    hits: List[Dict[str, Any]] = []
    for m in _PREFIX_DIV_FN_RE.finditer(clean):
        fn_name = m.group("fn")
        parsed = _parse_two_lean_args(clean, m.end())
        if parsed is None:
            continue
        _, denom = parsed
        h = _check_denom(denom, m.start(), fn_name)
        if h is not None:
            hits.append(h)

    for m in _PREFIX_INV_RE.finditer(clean):
        h = _check_denom(m.group("arg"), m.start(), m.group("fn"))
        if h is not None:
            hits.append(h)

    for m in _DOT_DIV_MOD_RE.finditer(clean):
        dot_pos = m.start()
        j = dot_pos - 1
        while j >= 0 and (clean[j].isalnum() or clean[j] in "_'"):
            j -= 1
        prev_ident = clean[j + 1 : dot_pos]
        if prev_ident in _DIV_MOD_NS_PREFIXES:
            continue
        i = m.end()
        n_len = len(clean)
        while i < n_len and clean[i].isspace():
            i += 1
        if i >= n_len:
            continue
        if clean[i] == "(":
            close_i = _g30_find_matching_delim(clean, i)
            denom = clean[i : close_i + 1]
        else:
            k = i
            while k < n_len and (clean[k].isalnum() or clean[k] in "_'.-"):
                k += 1
            if k == i:
                continue
            denom = clean[i:k]
        h = _check_denom(denom, dot_pos, f".{m.group('fn')}")
        if h is not None:
            hits.append(h)

    for m in _POSTFIX_INV_RE.finditer(clean):
        h = _check_denom(m.group("arg"), m.start(), "postfix_inv")
        if h is not None:
            hits.append(h)

    return hits


def proofgate_leangate_v3_6ring_gate_bps(
    r1: int, r2: int, r3: int, r4: int, r5: int, r6: int
) -> int:
    """Pure-AST zero-call, zero-attr, zero-FloorDiv, zero-loop 6-ring supermodular gate (bps).

    - OOD / bool / non-int on any ring -> -31200
    - Any ring < 60 -> -27200
    - Pass [60..100]^6 -> [5400..65400] bps (Lock-80 = 30600 bps)
    - Separation gap >= 32600 bps, unit step >= 170 bps, 6-cycle mixed Hessian = +2 bps.
    """
    if r1 is True or r1 is False or r2 is True or r2 is False or r3 is True or r3 is False or r4 is True or r4 is False or r5 is True or r5 is False or r6 is True or r6 is False:
        return -31200
    if r1 < 0 or r1 > 100 or r2 < 0 or r2 > 100 or r3 < 0 or r3 > 100 or r4 < 0 or r4 > 100 or r5 < 0 or r5 > 100 or r6 < 0 or r6 > 100:
        return -31200
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60 or r6 < 60:
        return -27200
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    d6 = r6 - 60
    return (
        5400
        + 170 * (d1 + d2 + d3 + d4 + d5 + d6)
        + 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)
    )


@dataclass(frozen=True)
class LeanGateV3Result:
    verdict: str
    primary_code: str
    violations: List[str]
    theorem_count: int
    cov_bps: int
    has_auto_implicit_false: bool
    printed_theorem_count: int
    vacuous_theorems: List[str]
    uninhabited_aliases: Dict[str, str]
    d1_d6_flags: Dict[str, bool]
    gate_bps: int
    findings: List[Dict[str, Any]] = field(default_factory=list)
    source_sha256: str = ""
    lean_cli_flags: Tuple[str, ...] = HARDENED_LEAN_CLI_FLAGS
    kernel_checked: bool = False
    evidence_level: str = "STATIC_ONLY"

    def to_dict(self) -> Dict[str, Any]:
        d = asdict(self)
        d["lean_cli_flags"] = list(self.lean_cli_flags)
        return d


def check_lean_source_v3(
    lean_source: str,
    *,
    printed_axioms: Optional[Iterable[str]] = None,
    compiler_warnings: Optional[Iterable[str]] = None,
    require_print_axioms: bool = True,
    require_all_print_axioms: Optional[bool] = None,
    require_auto_implicit_false: bool = False,
    check_vacuity: bool = True,
    check_g30_junk_guards: bool = False,
    check_g30_polarity_junk: bool = False,
    check_v134_setoption: bool = True,
    v134_allow_strictening: bool = True,
    lean_cli_flags: Sequence[str] = HARDENED_LEAN_CLI_FLAGS,
    forbid_metaprog: bool = True,
    auto_implicit_enforced_by_cli: bool = False,
    strict: bool = False,
    enforce_syntax_oracle: Optional[bool] = None,
    syntax_oracle_lean_bin: Optional[str] = None,
) -> LeanGateV3Result:
    """LeanGate v3.0.0 Hardened with fail-closed internal exception and resource-budget protection."""
    resolved_flags_safe: Tuple[str, ...] = tuple(str(f) for f in lean_cli_flags)
    try:
        from .denom_positivity_guard import denom_budget_scope
        with denom_budget_scope():
            return _check_lean_source_v3_impl(
                lean_source,
                printed_axioms=printed_axioms,
                compiler_warnings=compiler_warnings,
                require_print_axioms=require_print_axioms,
                require_all_print_axioms=require_all_print_axioms,
                require_auto_implicit_false=require_auto_implicit_false,
                check_vacuity=check_vacuity,
                check_g30_junk_guards=check_g30_junk_guards,
                check_g30_polarity_junk=check_g30_polarity_junk,
                check_v134_setoption=check_v134_setoption,
                v134_allow_strictening=v134_allow_strictening,
                lean_cli_flags=resolved_flags_safe,
                forbid_metaprog=forbid_metaprog,
                auto_implicit_enforced_by_cli=auto_implicit_enforced_by_cli,
                strict=strict,
                enforce_syntax_oracle=enforce_syntax_oracle,
                syntax_oracle_lean_bin=syntax_oracle_lean_bin,
            )
    except (Exception, RecursionError, MemoryError) as exc:
        raw_s = lean_source if isinstance(lean_source, str) else ""
        msg = f"Fail-closed internal LeanGate v3 exception ({type(exc).__name__}): {exc}"
        return LeanGateV3Result(
            verdict="REJECT",
            primary_code="REJECT_INTERNAL_AUDITOR_EXCEPTION",
            violations=["REJECT_INTERNAL_AUDITOR_EXCEPTION"],
            theorem_count=0,
            cov_bps=0,
            has_auto_implicit_false=False,
            printed_theorem_count=0,
            vacuous_theorems=[],
            uninhabited_aliases={},
            d1_d6_flags={
                "D1_multiline_decl": False,
                "D2_guillemet_option": False,
                "D3_section_variable_vacuity": False,
                "D4_abbrev_alias_vacuity": False,
                "D5_metaprog_escape": False,
                "D6_g30_prefix_div_inv": False,
            },
            gate_bps=proofgate_leangate_v3_6ring_gate_bps(0, 100, 100, 100, 100, 100),
            findings=[{"code": "REJECT_INTERNAL_AUDITOR_EXCEPTION", "message": msg, "line": 1, "start_offset": 0, "end_offset": 0, "snippet": ""}],
            source_sha256=hashlib.sha256(raw_s.encode("utf-8", errors="surrogatepass")).hexdigest(),
            lean_cli_flags=resolved_flags_safe,
            kernel_checked=False,
            evidence_level="STATIC_REJECTED",
        )


def _check_lean_source_v3_impl(
    lean_source: str,
    *,
    printed_axioms: Optional[Iterable[str]] = None,
    compiler_warnings: Optional[Iterable[str]] = None,
    require_print_axioms: bool = True,
    require_all_print_axioms: Optional[bool] = None,
    require_auto_implicit_false: bool = False,
    check_vacuity: bool = True,
    check_g30_junk_guards: bool = False,
    check_g30_polarity_junk: bool = False,
    check_v134_setoption: bool = True,
    v134_allow_strictening: bool = True,
    lean_cli_flags: Sequence[str] = HARDENED_LEAN_CLI_FLAGS,
    forbid_metaprog: bool = True,
    auto_implicit_enforced_by_cli: bool = False,
    strict: bool = False,
    enforce_syntax_oracle: Optional[bool] = None,
    syntax_oracle_lean_bin: Optional[str] = None,
) -> LeanGateV3Result:
    if check_g30_polarity_junk:
        check_g30_junk_guards = True
    if strict:
        if require_print_axioms and require_all_print_axioms is None:
            require_all_print_axioms = True
        require_auto_implicit_false = True
        check_vacuity = True
        forbid_metaprog = True
    require_all_print_axioms = bool(require_all_print_axioms) if require_all_print_axioms is not None else False

    src = lean_source or ""
    resolved_cli_flags: Tuple[str, ...] = tuple(str(f) for f in lean_cli_flags)
    base = check_lean_source(
        src,
        printed_axioms=printed_axioms,
        compiler_warnings=compiler_warnings,
        require_print_axioms=require_print_axioms,
        require_all_print_axioms=require_all_print_axioms,
        require_auto_implicit_false=require_auto_implicit_false,
        check_vacuity=check_vacuity,
        check_g30_junk_guards=check_g30_junk_guards,
        check_g30_polarity_junk=check_g30_polarity_junk,
        check_v134_setoption=False,
        lean_cli_flags=resolved_cli_flags,
        auto_implicit_enforced_by_cli=auto_implicit_enforced_by_cli,
        strict=strict,
        enforce_syntax_oracle=False,
    )

    violations: List[str] = list(base.violations)
    _, _pua_exhausted, _ = _alloc_collision_free_guillemet_map(src)
    if _pua_exhausted and "REJECT_UNTERMINATED_LEXER" not in violations:
        violations.append("REJECT_UNTERMINATED_LEXER")
    findings: List[Dict[str, Any]] = list(base.findings)
    vacuous_theorems: List[str] = list(base.vacuous_theorems)

    if "REJECT_RESOURCE_BUDGET_EXCEEDED" in violations:
        return LeanGateV3Result(
            verdict="REJECT",
            primary_code="REJECT_RESOURCE_BUDGET_EXCEEDED",
            violations=sorted(set(violations)),
            theorem_count=0,
            cov_bps=0,
            has_auto_implicit_false=False,
            printed_theorem_count=0,
            vacuous_theorems=[],
            uninhabited_aliases={},
            d1_d6_flags={
                "D1_multiline_decl": False,
                "D2_guillemet_option": False,
                "D3_section_variable_vacuity": False,
                "D4_abbrev_alias_vacuity": False,
                "D5_metaprog_escape": False,
                "D6_g30_prefix_div_inv": False,
            },
            gate_bps=proofgate_leangate_v3_6ring_gate_bps(0, 100, 100, 100, 100, 100),
            findings=findings,
            source_sha256=hashlib.sha256(src.encode("utf-8", errors="surrogatepass")).hexdigest(),
            lean_cli_flags=resolved_cli_flags,
            kernel_checked=False,
            evidence_level="STATIC_REJECTED",
        )
    lex = lex_lean_source(src)
    with_strings = lex["with_strings"]
    code_only = lex["code_only"]

    d_flags: Dict[str, bool] = {
        "D1_multiline_decl": False,
        "D2_guillemet_option": False,
        "D3_section_variable_vacuity": False,
        "D4_abbrev_alias_vacuity": False,
        "D5_metaprog_escape": False,
        "D6_g30_prefix_div_inv": False,
    }

    def _add(code: str, message: str, line: int = 1) -> None:
        if code not in violations:
            violations.append(code)
        findings.append({
            "code": code,
            "message": message,
            "line": line,
            "start_offset": 0,
            "end_offset": 0,
            "snippet": "",
        })

    # D2: Unwrap guillemets before option & kernel-bypass scans
    unwrapped_code = _strip_guillemets_for_options(code_only)
    unwrapped_ws = _strip_guillemets_for_options(with_strings)
    if unwrapped_code != code_only or unwrapped_ws != with_strings:
        m_gskip = re.search(
            r"\bset_option\s+(?:weak\s*\.\s*)?debug\s*\.\s*(?:skipKernelTC|proofAsSorry|byAsSorry)\b(?:\s*\(?\s*true\s*\)?)?",
            unwrapped_ws,
        )
        if m_gskip:
            d_flags["D2_guillemet_option"] = True
            _add("REJECT_GUILLEMET_OPTION_BYPASS", f"Guillemet-obfuscated kernel bypass: {m_gskip.group(0)}")
            _add("REJECT_SKIP_KERNEL_TC", "Dangerous debug kernel bypass option detected (guillemet)")
        m_gopt = re.search(
            r"\bset_option\s+(?:weak\s*\.\s*)?(?:warningAsError\s+\(?\s*false\s*\)?|maxHeartbeats\s+0|linter\.[A-Za-z0-9_.]+\s+\(?\s*false\s*\)?)",
            unwrapped_code,
        )
        if m_gopt:
            d_flags["D2_guillemet_option"] = True
            _add("REJECT_GUILLEMET_OPTION_BYPASS", f"Guillemet-obfuscated option override: {m_gopt.group(0)}")
            _add("REJECT_OPTION_OVERRIDE_BYPASS", f"File-local set_option downgrade detected (guillemet): {m_gopt.group(0)}")
        m_gauto = re.search(
            r"\bset_option\s+(?:weak\s*\.\s*)?(?:autoImplicit|relaxedAutoImplicit)\s+\(?\s*true\s*\)?",
            unwrapped_code,
        )
        if require_auto_implicit_false and m_gauto:
            d_flags["D2_guillemet_option"] = True
            _add("REJECT_GUILLEMET_OPTION_BYPASS", f"Guillemet-obfuscated autoImplicit re-enable: {m_gauto.group(0)}")
            _add("REJECT_MISSING_AUTO_IMPLICIT_FALSE", "autoImplicit re-enabled via guillemet set_option")

    if check_v134_setoption:
        for cli_issue in audit_lean_cli_flags(resolved_cli_flags):
            _add(cli_issue["code"], cli_issue["message"], 1)
    if check_v134_setoption and _v134_static_audit_lean_source is not None:
        v134_res = _v134_static_audit_lean_source(src, allow_strictening=v134_allow_strictening)
        if not v134_res.allowed:
            for v_item in v134_res.violations:
                if v_item.rule_id == "PG_NATIVE_DECIDE_FORBIDDEN":
                    continue
                if v_item.rule_id == "PG_SETOPT_GUILLEMET_OBFUSCATION":
                    d_flags["D2_guillemet_option"] = True
                    _add("REJECT_GUILLEMET_OPTION_BYPASS", v_item.detail, v_item.line)
                _add("REJECT_OPTION_OVERRIDE_BYPASS", v_item.detail, v_item.line)
                _add(v_item.rule_id, v_item.detail, v_item.line)
                if any(k in v_item.option_name for k in ("skipKernelTC", "proofAsSorry", "byAsSorry")):
                    _add("REJECT_SKIP_KERNEL_TC", v_item.detail, v_item.line)

    # D4: Transitive uninhabited alias closure
    uninhabited_aliases = _extract_uninhabited_aliases(code_only)

    # D1 + D3 + D4: Full multiline declaration + section-variable scope scan
    scan = _scan_multiline_declarations_and_scopes(code_only, uninhabited_aliases)
    thms = scan["theorems"]
    pub_thms = [t for t in thms if not t["is_private"]]
    resolved_prints = scan["resolved_prints"]
    printed_pub = [t for t in pub_thms if t["fqn"] in resolved_prints]

    theorem_count = max(base.theorem_count, len(thms))
    if pub_thms:
        cov_bps = (10_000 * len(printed_pub)) // len(pub_thms)
    elif thms:
        cov_bps = (10_000 * sum(1 for t in thms if t["fqn"] in resolved_prints)) // len(thms)
    else:
        cov_bps = 10_000

    if thms:
        if require_print_axioms and not scan["has_any_print_axioms"]:
            _add("REJECT_MISSING_PRINT_AXIOMS", "Public theorems present without any #print axioms command")
        if require_all_print_axioms and cov_bps < 10_000:
            missing = [t["fqn"] for t in pub_thms if t["fqn"] not in resolved_prints]
            _add("REJECT_LOW_PRINT_AXIOMS_COVERAGE", f"#print axioms coverage is {cov_bps} bps (< 10000); missing: {missing}")
            _add("REJECT_MISSING_PRINT_AXIOMS", "Missing #print axioms for one or more theorems")

    for idx_t, thm in enumerate(thms):
        fqn = thm["fqn"]
        ln_no = thm["line"]
        _v_before = len(violations)
        if check_vacuity:
            if thm["own_vacuity"] is not None:
                if fqn not in vacuous_theorems:
                    vacuous_theorems.append(fqn)
                _add("REJECT_VACUOUS_HYPOTHESIS", f"Theorem '{fqn}' has vacuous hypotheses: {thm['own_vacuity']}", ln_no)
            if thm["alias_vacuity"] is not None:
                d_flags["D4_abbrev_alias_vacuity"] = True
                if fqn not in vacuous_theorems:
                    vacuous_theorems.append(fqn)
                _add("REJECT_UNINHABITED_ALIAS_VACUITY", f"Theorem '{fqn}' uses uninhabited alias: {thm['alias_vacuity']}", ln_no)
                _add("REJECT_VACUOUS_HYPOTHESIS", f"Theorem '{fqn}' vacuous via alias: {thm['alias_vacuity']}", ln_no)
            if thm["section_vacuity"] is not None:
                d_flags["D3_section_variable_vacuity"] = True
                if fqn not in vacuous_theorems:
                    vacuous_theorems.append(fqn)
                _add("REJECT_SECTION_VARIABLE_VACUITY", f"Theorem '{fqn}' inherits vacuous section variable: {thm['section_vacuity']}", ln_no)
                _add("REJECT_VACUOUS_HYPOTHESIS", f"Theorem '{fqn}' vacuous via section variable: {thm['section_vacuity']}", ln_no)

        if check_g30_junk_guards:
            slice_end = thms[idx_t + 1]["start_offset"] if idx_t + 1 < len(thms) else len(code_only)
            decl_slice = code_only[thm["start_offset"] : slice_end]
            # Run G30 on multiline-discovered theorems too
            if thm["is_multiline_header"]:
                for w in audit_lean_declaration_g30(fqn, decl_slice, start_line=ln_no, section_binders=thm.get("section_binders", ())):
                    if w.taint_level == TAINT_JUNK_VALUE:
                        _add("REJECT_G30_JUNK_VALUE", f"Multiline theorem '{fqn}' triggered {w.rule_id}", w.line)
                    elif w.taint_level == TAINT_KERNEL_ESCAPE:
                        _add("REJECT_G30_KERNEL_ESCAPE", f"Multiline theorem '{fqn}' triggered {w.rule_id}", w.line)
            # D6: prefix Nat.div/Int.ediv/HDiv.hDiv/Nat.mod/Inv.inv/⁻¹ zero check
            for hit in _audit_g30_prefix_div_and_inv(fqn, decl_slice, start_line=ln_no, section_binders=thm.get("section_binders", ()), already_lexed=True):
                d_flags["D6_g30_prefix_div_inv"] = True
                _add(hit["code"], hit["message"], hit["line"])
                _add("REJECT_G30_JUNK_VALUE", hit["message"], hit["line"])

        if thm["is_multiline_header"] and (len(violations) > _v_before or base.theorem_count < len(thms) or (fqn in vacuous_theorems) or (require_all_print_axioms and fqn not in resolved_prints) or any(v.startswith("REJECT_G30_") for v in violations)):
            d_flags["D1_multiline_decl"] = True

    # D5: Metaprogramming escape surface
    if forbid_metaprog:
        for tag, pat in _METAPROG_PATTERNS:
            m_mp = pat.search(unwrapped_code)
            if m_mp:
                d_flags["D5_metaprog_escape"] = True
                ln_mp = unwrapped_code[: m_mp.start()].count("\n") + 1
                _add("REJECT_METAPROG_ESCAPE_SURFACE", f"Metaprogramming escape surface ({tag}): {m_mp.group(0).strip()}", ln_mp)
        for attr_head, attr_s, _attr_e in iter_lean_attribute_entries(code_only):
            if attr_head in _METAPROG_LEAN_ATTR_HEADS:
                d_flags["D5_metaprog_escape"] = True
                ln_attr = code_only[:attr_s].count("\n") + 1
                _add("REJECT_METAPROG_ESCAPE_SURFACE", f"Metaprogramming elaborator/macro attribute detected: {attr_head}", ln_attr)
                break

    r_scores = (
        0 if (d_flags["D1_multiline_decl"] and violations) else 100,
        0 if d_flags["D2_guillemet_option"] else 100,
        0 if d_flags["D3_section_variable_vacuity"] else 100,
        0 if d_flags["D4_abbrev_alias_vacuity"] else 100,
        0 if d_flags["D5_metaprog_escape"] else 100,
        0 if d_flags["D6_g30_prefix_div_inv"] else 100,
    )
    import os as _os_v3_so
    _use_v3_so = (
        enforce_syntax_oracle
        if enforce_syntax_oracle is not None
        else (_os_v3_so.environ.get("PROOFGATE_ENFORCE_SYNTAX_ORACLE", "").strip() == "1")
    )
    if _use_v3_so:
        from .lean_syntax_oracle_arbiter import evaluate_oracle_policy_violations, query_lean_syntax_oracle

        _orc_v3 = query_lean_syntax_oracle(src, lean_bin=syntax_oracle_lean_bin)
        _ov_v3, _of_v3 = evaluate_oracle_policy_violations(
            _orc_v3,
            require_toolchain=True,
            require_clean_compile=True,
            check_vacuity=check_vacuity,
            forbid_metaprog=forbid_metaprog,
            forbid_interp_prescan=False,
            require_print_axioms=require_print_axioms,
        )
        for _oc_code, _of_item in zip(_ov_v3, _of_v3):
            _add(_oc_code, str(_of_item.get("message") or _oc_code), 1)

    unique_v = sorted(set(violations))
    if unique_v:
        # Ensure gate_bps fails closed whenever any violation exists
        eff_scores = r_scores if any(x < 60 for x in r_scores) else (0, 100, 100, 100, 100, 100)
        gate_bps = proofgate_leangate_v3_6ring_gate_bps(*eff_scores)
        verdict = "REJECT"
        primary_code = unique_v[0]
    else:
        gate_bps = proofgate_leangate_v3_6ring_gate_bps(*r_scores)
        verdict = "ACCEPT"
        primary_code = STATIC_ACCEPT_CODE

    return LeanGateV3Result(
        verdict=verdict,
        primary_code=primary_code,
        violations=unique_v,
        theorem_count=theorem_count,
        cov_bps=cov_bps,
        has_auto_implicit_false=base.has_auto_implicit_false,
        printed_theorem_count=len(printed_pub),
        vacuous_theorems=sorted(set(vacuous_theorems)),
        uninhabited_aliases=uninhabited_aliases,
        d1_d6_flags=d_flags,
        gate_bps=gate_bps,
        findings=findings,
        source_sha256=hashlib.sha256(src.encode("utf-8", errors="surrogatepass")).hexdigest(),
        lean_cli_flags=resolved_cli_flags,
        kernel_checked=False,
        evidence_level="STATIC_ONLY" if verdict == "ACCEPT" else "STATIC_REJECTED",
    )


__all__ = [
    "LeanGateV3Result",
    "check_lean_source_v3",
    "proofgate_leangate_v3_6ring_gate_bps",
]
