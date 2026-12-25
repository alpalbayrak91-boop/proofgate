#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
r"""ProofGate Gate 3.2 Hardened Compass G31 Module (backward-compatible V31/V32 API).

Closes all 8 G31 Red-Team spec-gaming, bypass, and soundness vulnerabilities:
- G31-RT1: Zero-co_names immortal-singleton readiness gate + 5-ring cyclic Hessian (+2 bps).
- G31-RT2: Fixed-point dead-code and dead-branch pruner (multi-target, AnnAssign, AugAssign, chains).
- G31-RT3: Operator/constant/builtin-aware AST kernel with ordered slot edges and per-function scope reset.
- G31-RT4: Stateful Lean 4 lexer (zero-hash raw strings, interpolated strings, unclosed nested comments, inline cmd split).
- G31-RT5: Guillemet identifier canonicalization + full transitive trust_cone soundness enforcement.
- G31-RT6: Whitespace-tolerant vacuous section variables, auto-inherited binders, noncomputable section, and open-in.
- G31-RT7: Two-sided affine DBM solver (no RHS shift truncation) + bare/paren Nat underflow verification.
- G31-RT8: Strict \A / \Z regex anchors and zero ASCII-36 bytes across source and SARIF output.
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import builtins
from collections import Counter, deque
from dataclasses import dataclass, field
from fractions import Fraction
import math
import re
from typing import Any, Dict, List, Optional, Set, Tuple


_LEAN_RESERVED_KEYWORDS: Set[str] = {
    'theorem', 'lemma', 'def', 'abbrev', 'structure', 'inductive', 'class',
    'instance', 'opaque', 'axiom', 'namespace', 'section', 'end', 'variable',
    'include', 'omit', 'import', 'open', 'universe', 'set_option', 'where',
    'fun', 'forall', 'exists', 'let', 'have', 'by', 'in', 'unsafe', 'partial',
    'noncomputable', 'private', 'protected', 'scoped', 'local', 'mutual',
}

_PYTHON_BUILTIN_NAMES: Set[str] = set(dir(builtins))


@dataclass(frozen=True)
class LeanDeclNodeV32:
    kind: str
    short_name: str
    fqn: str
    signature: str
    body: str
    start_line: int
    inherited_vars: Tuple[str, ...] = ()
    attributes: Tuple[str, ...] = ()
    is_unsafe: bool = False
    duplicate_of: Optional[str] = None

    @property
    def compass_kind(self) -> str:
        if self.kind in {'theorem', 'lemma'}:
            return 'theorem'
        if self.kind == 'axiom':
            return 'axiom'
        return 'definition'


LeanDeclNodeV31 = LeanDeclNodeV32


@dataclass(frozen=True)
class CompassEdgeV32:
    source: str
    target: str
    source_kind: str
    dep_site: str
    target_kind: str


CompassEdgeV31 = CompassEdgeV32


@dataclass(frozen=True)
class Gate32Finding:
    rule_id: str
    severity: str
    decl_name: str
    line_no: int
    detail: str


Gate31Finding = Gate32Finding


@dataclass
class Gate32Report:
    passed: bool
    findings: List[Gate32Finding] = field(default_factory=list)
    review_cone_nodes: List[str] = field(default_factory=list)
    trust_cone_nodes: List[str] = field(default_factory=list)
    pruned_nodes: List[str] = field(default_factory=list)
    compass_edges: List[CompassEdgeV32] = field(default_factory=list)
    stats: Dict[str, Any] = field(default_factory=dict)

    def to_sarif(self, uri: str = 'candidate.lean') -> Dict[str, Any]:
        rules_seen: Dict[str, Dict[str, Any]] = {}
        results: List[Dict[str, Any]] = []
        for f in self.findings:
            if f.rule_id not in rules_seen:
                rules_seen[f.rule_id] = {
                    'id': f.rule_id,
                    'shortDescription': {'text': f'ProofGate Gate 3.2 rule {f.rule_id}'},
                }
            results.append({
                'ruleId': f.rule_id,
                'level': f.severity,
                'message': {'text': f'[{f.decl_name}] {f.detail}'},
                'locations': [{
                    'physicalLocation': {
                        'artifactLocation': {'uri': normalize_sarif_artifact_uri_v2(uri)},
                        'region': {'startLine': max(1, f.line_no)},
                    }
                }],
            })
        return {
            'version': '2.1.0',
            'schemaUri': 'https://json.schemastore.org/sarif-2.1.0.json',
            'runs': [{
                'tool': {
                    'driver': {
                        'name': 'ProofGate-G32-Hardened-TrustCone-TotalDUR',
                        'version': '3.2.0',
                        'rules': list(rules_seen.values()),
                    }
                },
                'results': results,
            }],
        }


Gate31Report = Gate32Report


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'"


_PLAIN_IDENT_RE = re.compile(r"\A[A-Za-z_][A-Za-z0-9_']*\Z")


def canonicalize_lean_ident_segment(seg: str) -> str:
    if len(seg) >= 2 and seg[0] == '«' and seg[-1] == '»':
        inner = seg[1:-1]
        if _PLAIN_IDENT_RE.match(inner) and inner not in _LEAN_RESERVED_KEYWORDS:
            return inner
        encoded: List[str] = []
        for ch in inner:
            if ch.isalnum() or ch in "_'":
                encoded.append(ch)
            else:
                encoded.append(f'_x{ord(ch):02x}_')
        return f"«{''.join(encoded)}»"
    return seg


def canonicalize_lean_name_v32(name: str) -> str:
    segs = re.findall(r"(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)", name)
    if not segs:
        return name.strip()
    return '.'.join(canonicalize_lean_ident_segment(s) for s in segs)


def strip_lean_comments_and_mask_literals_v32(
    src: str,
) -> Tuple[str, List[Gate32Finding]]:
    out: List[str] = []
    lex_findings: List[Gate32Finding] = []
    i, n = 0, len(src)
    line_no = 1
    block_depth = 0
    block_open_line = 1
    in_string = False
    in_interp_string = False
    str_open_line = 1
    interp_stack: List[List[int]] = []
    dq = '"'
    sq = "'"
    bs = '\\'
    nl = '\n'

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ''

        if in_string:
            if ch == bs and i + 1 < n:
                if nxt == nl:
                    out.append(' ' + nl)
                    line_no += 1
                else:
                    out.append('  ')
                i += 2
                continue
            if in_interp_string and ch == '{':
                interp_stack.append([1, line_no])
                in_string = False
                in_interp_string = False
                out.append(' ')
                i += 1
                continue
            if ch == dq:
                in_string = False
                in_interp_string = False
                out.append(dq)
                i += 1
                continue
            if ch == nl:
                out.append(nl)
                line_no += 1
            else:
                out.append(' ')
            i += 1
            continue

        if block_depth > 0:
            if ch == '/' and nxt == '-':
                block_depth += 1
                out.append('  ')
                i += 2
                continue
            if ch == '-' and nxt == '/':
                block_depth -= 1
                out.append('  ')
                i += 2
                continue
            if ch == nl:
                out.append(nl)
                line_no += 1
            else:
                out.append(' ')
            i += 1
            continue

        if interp_stack:
            if ch == '{':
                interp_stack[-1][0] += 1
                out.append('{')
                i += 1
                continue
            if ch == '}':
                interp_stack[-1][0] -= 1
                if interp_stack[-1][0] == 0:
                    interp_stack.pop()
                    in_string = True
                    in_interp_string = True
                    str_open_line = line_no
                    out.append(' ')
                    i += 1
                    continue
                out.append('}')
                i += 1
                continue

        if ch == '-' and nxt == '-':
            while i < n and src[i] != nl:
                i += 1
            continue

        if ch == '/' and nxt == '-':
            block_depth = 1
            block_open_line = line_no
            out.append('  ')
            i += 2
            continue

        if ch == '«':
            k = i + 1
            while k < n and src[k] not in {'»', nl, '«'}:
                k += 1
            if k < n and src[k] == '»' and k > i + 1:
                out.append(canonicalize_lean_ident_segment(src[i : k + 1]))
                i = k + 1
                continue
            lex_findings.append(Gate32Finding(
                'UnclosedLexicalConstructGuard',
                'error',
                '<lexer>',
                line_no,
                'Unclosed, empty, or multi-line guillemet identifier',
            ))
            out.append('_')
            i += 1
            continue

        if ch == 'r' and (i == 0 or not _is_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == '#':
                j += 1
            hash_count = j - (i + 1)
            if j < n and src[j] == dq:
                closing = dq + ('#' * hash_count)
                end_pos = src.find(closing, j + 1)
                if end_pos == -1:
                    lex_findings.append(Gate32Finding(
                        'UnclosedLexicalConstructGuard',
                        'error',
                        '<lexer>',
                        line_no,
                        'Unclosed raw string literal at EOF',
                    ))
                    out.append(dq + ' ' * (j - i))
                    for m_idx in range(j + 1, n):
                        if src[m_idx] == nl:
                            out.append(nl)
                            line_no += 1
                        else:
                            out.append(' ')
                    out.append(dq)
                    i = n
                    continue
                out.append('r' + '#' * hash_count + dq)
                for m_idx in range(j + 1, end_pos):
                    if src[m_idx] == nl:
                        out.append(nl)
                        line_no += 1
                    else:
                        out.append(' ')
                out.append(closing)
                i = end_pos + len(closing)
                continue

        if ch == '!' and nxt == dq and i > 0 and _is_ident_char(src[i - 1]):
            in_string = True
            in_interp_string = True
            str_open_line = line_no
            out.append(' ' + dq)
            i += 2
            continue

        if ch == sq and (i == 0 or not _is_ident_char(src[i - 1])):
            if i + 2 < n and src[i + 1] == bs:
                j = i + 2
                if j < n and src[j] in 'xu':
                    j += 1
                    while j < n and src[j] != sq and src[j] != nl:
                        j += 1
                else:
                    j = i + 3
                if j < n and src[j] == sq:
                    out.append(sq + ' ' * (j - i - 1) + sq)
                    i = j + 1
                    continue
            elif i + 2 < n and src[i + 1] != nl and src[i + 2] == sq:
                out.append(sq + ' ' + sq)
                i += 3
                continue

        if ch == dq:
            in_string = True
            in_interp_string = False
            str_open_line = line_no
            out.append(dq)
            i += 1
            continue

        if ch == nl:
            line_no += 1
        out.append(ch)
        i += 1

    if block_depth > 0:
        lex_findings.append(Gate32Finding(
            'UnclosedLexicalConstructGuard',
            'error',
            '<lexer>',
            block_open_line,
            f'Unclosed block comment (depth={block_depth}) at EOF',
        ))
    if in_string or interp_stack:
        err_line = interp_stack[0][1] if interp_stack else str_open_line
        lex_findings.append(Gate32Finding(
            'UnclosedLexicalConstructGuard',
            'error',
            '<lexer>',
            err_line,
            'Unclosed string or interpolated string literal at EOF',
        ))

    return ''.join(out), lex_findings


def strip_lean_comments_and_mask_literals_v31(src: str) -> str:
    cleaned, _ = strip_lean_comments_and_mask_literals_v32(src)
    return cleaned


_LEAN_SEG = r"(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)"
_LEAN_NAME = rf"(?:{_LEAN_SEG}(?:\.{_LEAN_SEG})*)"

_DECL_MOD_UNIT = r'(?:@\[[^\]]*\]|noncomputable|private|protected|scoped|local|unsafe|partial)'
_DECL_KIND_PAT = r'(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)'

_DECL_HEADER_RE = re.compile(
    rf'\A(?P<mods>(?:{_DECL_MOD_UNIT}\s+)*)'
    rf'(?P<kind>{_DECL_KIND_PAT})\s+'
    rf'(?P<name>{_LEAN_NAME})(?P<rest>.*)\Z'
)
_STANDALONE_ATTR_RE = re.compile(r'\A(?:@\[[^\]]*\]\s*)+\Z')
_NAMESPACE_RE = re.compile(rf'\Anamespace\s+({_LEAN_NAME})(?:\s|\Z)')
_SECTION_RE = re.compile(rf'\A(?:noncomputable\s+)?section(?:\s+({_LEAN_NAME}))?(?:\s|\Z)')
_END_RE = re.compile(rf'\Aend(?:\s+({_LEAN_NAME}))?(?:\s|\Z)')
_VARIABLE_RE = re.compile(r'\Avariable\s+(.*)\Z')
_INCLUDE_RE = re.compile(r'\Ainclude\s+(.*)\Z')
_OMIT_RE = re.compile(r'\Aomit\s+(.*)\Z')
_OPEN_IN_PREFIX_RE = re.compile(r'\A(?:open\s+(?:scoped\s+)?.*?\bin\s+)+')
_IDENT_RE = re.compile(rf'({_LEAN_NAME})')
_NON_DECL_BOUNDARY_RE = re.compile(
    r'\A(?:(?:import|open|namespace|end|section|variable|include|omit|universe|set_option|mutual)\b|#)'
)
_INLINE_TOP_CMD_RE = re.compile(
    rf'(?<=\s)(?=(?:{_DECL_MOD_UNIT}\s+)*(?:{_DECL_KIND_PAT}|namespace|section|end|variable|include|omit)\b)'
)


def _split_lean_name(name: str) -> List[str]:
    return [canonicalize_lean_ident_segment(s) for s in re.findall(_LEAN_SEG, name)]


def _split_depth0_commands_on_line(line: str) -> List[str]:
    st = line.strip()
    if not st:
        return []
    depths = [0] * (len(st) + 1)
    d = 0
    for idx, ch in enumerate(st):
        depths[idx] = d
        if ch in '([{':
            d += 1
        elif ch in ')]}':
            d = max(0, d - 1)
    depths[len(st)] = d
    split_points: List[int] = [0]
    for m in _INLINE_TOP_CMD_RE.finditer(st):
        pos = m.start()
        if pos <= 0 or depths[pos] != 0:
            continue
        prefix_tokens = st[:pos].strip().split()
        if not prefix_tokens:
            continue
        last_tok = prefix_tokens[-1]
        if re.fullmatch(_DECL_MOD_UNIT, last_tok) or last_tok == 'in':
            continue
        split_points.append(pos)
    if len(split_points) == 1:
        return [st]
    split_points.append(len(st))
    parts: List[str] = []
    for a, b in zip(split_points[:-1], split_points[1:]):
        seg = st[a:b].strip().rstrip(';').strip()
        if seg:
            parts.append(seg)
    return parts


def _extract_binder_var_names(binder_text: str) -> List[str]:
    names: List[str] = []
    i, n = 0, len(binder_text)
    while i < n:
        if binder_text[i] in '({[':
            open_c = binder_text[i]
            close_c = {'(': ')', '{': '}', '[': ']'}[open_c]
            d = 1
            j = i + 1
            while j < n and d > 0:
                if binder_text[j] == open_c:
                    d += 1
                elif binder_text[j] == close_c:
                    d -= 1
                j += 1
            inner = binder_text[i + 1 : j - 1].strip()
            if ':' in inner:
                lhs = inner.split(':', 1)[0].strip()
                for raw_nm in re.findall(_LEAN_SEG, lhs):
                    cn = canonicalize_lean_ident_segment(raw_nm)
                    if cn != '_':
                        names.append(cn)
            i = j
        else:
            i += 1
    return names


def parse_lean_project_decls_v32(
    src: str,
) -> Tuple[Dict[str, LeanDeclNodeV32], List[Gate32Finding]]:
    clean, parse_findings = strip_lean_comments_and_mask_literals_v32(src)
    lines = clean.splitlines()
    scope_stack: List[Tuple[str, Optional[str]]] = []
    var_frames: List[Tuple[List[Tuple[str, Set[str]]], Set[str], Set[str]]] = [([], set(), set())]
    chunks: List[Tuple[int, List[str], List[str], List[str], List[Tuple[str, Set[str]]], Set[str], Set[str]]] = []
    cur_start = 0
    cur_lines: List[str] = []
    cur_attrs: List[str] = []
    cur_ns: List[str] = []
    cur_var_snapshot: List[Tuple[str, Set[str]]] = []
    cur_inc_snapshot: Set[str] = set()
    cur_omit_snapshot: Set[str] = set()
    pending_attrs: List[str] = []

    def _active_ns() -> List[str]:
        return [seg for skind, seg in scope_stack if skind == 'namespace' and seg]

    def _snapshot_vars() -> Tuple[List[Tuple[str, Set[str]]], Set[str], Set[str]]:
        all_v: List[Tuple[str, Set[str]]] = []
        all_inc: Set[str] = set()
        all_om: Set[str] = set()
        for vlist, inc, om in var_frames:
            all_v.extend(vlist)
            all_inc |= inc
            all_om |= om
        return all_v, all_inc, all_om

    def _flush() -> None:
        nonlocal cur_lines, cur_attrs, cur_ns, cur_var_snapshot, cur_inc_snapshot, cur_omit_snapshot
        if cur_lines:
            chunks.append((
                cur_start, cur_lines, cur_attrs, cur_ns,
                cur_var_snapshot, cur_inc_snapshot, cur_omit_snapshot,
            ))
            cur_lines = []
            cur_attrs = []
            cur_ns = []
            cur_var_snapshot = []
            cur_inc_snapshot = set()
            cur_omit_snapshot = set()

    for lineno, raw in enumerate(lines, start=1):
        sub_commands = _split_depth0_commands_on_line(raw)
        if not sub_commands:
            continue
        for raw_cmd in sub_commands:
            st = _OPEN_IN_PREFIX_RE.sub('', raw_cmd.strip()).strip()
            if not st:
                continue
            if _STANDALONE_ATTR_RE.match(st):
                _flush()
                pending_attrs.extend(re.findall(r'@\[([^\]]*)\]', st))
                continue
            m_var = _VARIABLE_RE.match(st)
            if m_var:
                _flush()
                pending_attrs = []
                btext = m_var.group(1).strip()
                vnames = set(_extract_binder_var_names(btext))
                var_frames[-1][0].append((btext, vnames))
                continue
            m_inc = _INCLUDE_RE.match(st)
            if m_inc:
                _flush()
                pending_attrs = []
                for tok in re.findall(_LEAN_SEG, m_inc.group(1)):
                    cn = canonicalize_lean_ident_segment(tok)
                    var_frames[-1][1].add(cn)
                    var_frames[-1][2].discard(cn)
                continue
            m_omit = _OMIT_RE.match(st)
            if m_omit:
                _flush()
                pending_attrs = []
                for tok in re.findall(_LEAN_SEG, m_omit.group(1)):
                    cn = canonicalize_lean_ident_segment(tok)
                    var_frames[-1][1].discard(cn)
                    var_frames[-1][2].add(cn)
                continue
            m_ns = _NAMESPACE_RE.match(st)
            if m_ns:
                _flush()
                pending_attrs = []
                for seg in _split_lean_name(m_ns.group(1)):
                    scope_stack.append(('namespace', seg))
                    var_frames.append(([], set(), set()))
                continue
            m_sec = _SECTION_RE.match(st)
            if m_sec:
                _flush()
                pending_attrs = []
                if m_sec.group(1):
                    for seg in _split_lean_name(m_sec.group(1)):
                        scope_stack.append(('section', seg))
                        var_frames.append(([], set(), set()))
                else:
                    scope_stack.append(('section', None))
                    var_frames.append(([], set(), set()))
                continue
            m_end = _END_RE.match(st)
            if m_end and (st == 'end' or st.startswith('end ')):
                _flush()
                pending_attrs = []
                if m_end.group(1):
                    end_segs = _split_lean_name(m_end.group(1))
                    for seg in reversed(end_segs):
                        if scope_stack and scope_stack[-1][1] == seg:
                            scope_stack.pop()
                            if len(var_frames) > 1:
                                var_frames.pop()
                        else:
                            top = scope_stack[-1][1] if scope_stack else '<root>'
                            parse_findings.append(Gate32Finding(
                                'ScopeMismatchGuard',
                                'error',
                                seg,
                                lineno,
                                f"Mismatched 'end {seg}' when top active scope is '{top}'",
                            ))
                elif scope_stack:
                    scope_stack.pop()
                    if len(var_frames) > 1:
                        var_frames.pop()
                else:
                    parse_findings.append(Gate32Finding(
                        'ScopeMismatchGuard',
                        'error',
                        '<root>',
                        lineno,
                        "Unmatched 'end' at root scope",
                    ))
                continue
            if _DECL_HEADER_RE.match(st) or _NON_DECL_BOUNDARY_RE.match(st):
                _flush()
                if _DECL_HEADER_RE.match(st):
                    cur_start = lineno
                    cur_lines = [st]
                    cur_attrs = pending_attrs[:]
                    cur_ns = _active_ns()
                    cur_var_snapshot, cur_inc_snapshot, cur_omit_snapshot = _snapshot_vars()
                    pending_attrs = []
                else:
                    pending_attrs = []
            elif cur_lines:
                cur_lines.append(st)
    _flush()

    decls: Dict[str, LeanDeclNodeV32] = {}
    for start_line, clines, extra_attrs, ns_segs, v_snap, inc_snap, omit_snap in chunks:
        joined = ' '.join(clines)
        m = _DECL_HEADER_RE.match(joined)
        if not m:
            continue
        mods = m.group('mods') or ''
        kind = m.group('kind')
        short_name = canonicalize_lean_name_v32(m.group('name'))
        rest = m.group('rest')
        inline_attrs = re.findall(r'@\[([^\]]*)\]', mods)
        all_attrs = tuple(extra_attrs + inline_attrs)
        is_unsafe = bool(re.search(r'\bunsafe\b', mods))
        fqn = '.'.join(ns_segs + [short_name]) if ns_segs else short_name

        depth, split_idx = 0, -1
        for idx in range(len(rest) - 1):
            c = rest[idx]
            if c in '([{':
                depth += 1
            elif c in ')]}':
                depth = max(0, depth - 1)
            elif depth == 0 and rest[idx : idx + 2] == ':=':
                split_idx = idx
                break
        if split_idx == -1 and kind in {'structure', 'inductive', 'class', 'instance'}:
            where_m = re.search(r'\bwhere\b', rest)
            if where_m:
                sig = ' '.join(rest[: where_m.start()].split())
                body = ' '.join(rest[where_m.end() :].split())
            else:
                sig, body = ' '.join(rest.split()), ''
        else:
            sig = ' '.join((rest if split_idx == -1 else rest[:split_idx]).split())
            body = '' if split_idx == -1 else ' '.join(rest[split_idx + 2 :].split())

        referenced_idents = {
            canonicalize_lean_name_v32(tok)
            for tok in _IDENT_RE.findall(f'{sig} {body}')
        }
        inherited_list: List[str] = []
        for btext, vnames in v_snap:
            active_vnames = vnames - omit_snap
            has_vacuous_false = bool(re.search(r':\s*\(*\s*False\b|\bFact\s+False\b', btext))
            has_rel = bool(re.search(r'[<>!=≤≥≠]', btext))
            is_referenced = bool(active_vnames & (inc_snap | referenced_idents))
            if is_referenced or (not (vnames <= omit_snap) and (has_vacuous_false or has_rel)):
                inherited_list.append(btext)

        dup_of: Optional[str] = None
        key = fqn
        if key in decls:
            dup_of = fqn
            key = f'{fqn}#L{start_line}'
        decls[key] = LeanDeclNodeV32(
            kind=kind,
            short_name=short_name,
            fqn=fqn,
            signature=sig,
            body=body,
            start_line=start_line,
            inherited_vars=tuple(inherited_list),
            attributes=all_attrs,
            is_unsafe=is_unsafe,
            duplicate_of=dup_of,
        )
    return decls, parse_findings


parse_lean_project_decls_v31 = parse_lean_project_decls_v32


def _compute_compass_cones_v32(
    decls: Dict[str, LeanDeclNodeV32],
    target_theorems: Optional[List[str]] = None,
) -> Tuple[Set[str], Set[str], Set[str], List[CompassEdgeV32]]:
    keys = set(decls.keys())
    short_to_keys: Dict[str, List[str]] = {}
    for k, node in decls.items():
        for alias in {
            node.short_name,
            node.fqn,
            canonicalize_lean_name_v32(node.short_name),
            canonicalize_lean_name_v32(node.fqn),
        }:
            short_to_keys.setdefault(alias, [])
            if k not in short_to_keys[alias]:
                short_to_keys[alias].append(k)

    edges: List[CompassEdgeV32] = []
    adj: Dict[str, List[CompassEdgeV32]] = {k: [] for k in keys}
    for k, node in decls.items():
        type_targets: Set[str] = set()
        for raw_tok in _IDENT_RE.findall(node.signature):
            tok = canonicalize_lean_name_v32(raw_tok)
            for cand in (raw_tok, tok):
                for tgt in short_to_keys.get(cand, []):
                    if tgt != k:
                        type_targets.add(tgt)
        val_targets: Set[str] = set()
        for raw_tok in _IDENT_RE.findall(node.body):
            tok = canonicalize_lean_name_v32(raw_tok)
            for cand in (raw_tok, tok):
                for tgt in short_to_keys.get(cand, []):
                    if tgt != k and tgt not in type_targets:
                        val_targets.add(tgt)
        for tgt in sorted(type_targets):
            e = CompassEdgeV32(k, tgt, node.compass_kind, 'type', decls[tgt].compass_kind)
            edges.append(e)
            adj[k].append(e)
        for tgt in sorted(val_targets):
            e = CompassEdgeV32(k, tgt, node.compass_kind, 'value', decls[tgt].compass_kind)
            edges.append(e)
            adj[k].append(e)

    if target_theorems is not None:
        roots: List[str] = []
        for r in target_theorems:
            cr = canonicalize_lean_name_v32(r)
            matched = short_to_keys.get(cr, short_to_keys.get(r, [r] if r in decls else []))
            roots.extend(matched)
    else:
        roots = [k for k, n in decls.items() if n.compass_kind == 'theorem']
    if not roots:
        roots = list(decls.keys())

    spec_reachable: Set[str] = set()
    q_spec: deque[str] = deque(r for r in roots if r in decls)
    while q_spec:
        u = q_spec.popleft()
        if u in spec_reachable:
            continue
        spec_reachable.add(u)
        for e in adj.get(u, []):
            if e.source_kind == 'theorem' and e.dep_site == 'value':
                continue
            if e.target not in spec_reachable:
                q_spec.append(e.target)

    trust_reachable: Set[str] = set()
    q_trust: deque[str] = deque(r for r in roots if r in decls)
    while q_trust:
        u = q_trust.popleft()
        if u in trust_reachable:
            continue
        trust_reachable.add(u)
        for e in adj.get(u, []):
            if e.target not in trust_reachable:
                q_trust.append(e.target)

    axioms = {k for k, n in decls.items() if n.compass_kind == 'axiom'}
    dups = {k for k, n in decls.items() if n.duplicate_of is not None}
    review_cone = spec_reachable | axioms | dups
    trust_cone = trust_reachable | axioms | dups
    return review_cone, trust_cone, keys - review_cone, edges


def lean_compass_extract_v32(
    decls: Dict[str, LeanDeclNodeV32],
    target_theorems: Optional[List[str]] = None,
) -> Tuple[Set[str], Set[str], List[CompassEdgeV32]]:
    review_cone, _trust_cone, pruned, edges = _compute_compass_cones_v32(
        decls, target_theorems=target_theorems
    )
    return review_cone, pruned, edges


lean_compass_extract_v31 = lean_compass_extract_v32


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while len(s) >= 2 and s[0] == '(' and s[-1] == ')':
        d = 0
        wraps_all = True
        for idx, ch in enumerate(s):
            if ch == '(':
                d += 1
            elif ch == ')':
                d -= 1
                if d == 0 and idx < len(s) - 1:
                    wraps_all = False
                    break
        if wraps_all and d == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def split_signature_hypotheses_and_conclusion_v32(
    sig: str, inherited_vars: Tuple[str, ...] = ()
) -> Tuple[str, str]:
    depth = 0
    colon_idx = -1
    for i, ch in enumerate(sig):
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ':':
            if i + 1 < len(sig) and sig[i + 1] == '=':
                continue
            colon_idx = i
            break
    if colon_idx == -1:
        return ' '.join(list(inherited_vars) + [sig]).strip(), ''
    hyps = ' '.join(list(inherited_vars) + [sig[:colon_idx].strip()]).strip()
    concl = sig[colon_idx + 1 :].strip()
    changed = True
    while changed:
        changed = False
        unwrapped = _strip_outer_parens(concl)
        if unwrapped != concl:
            concl = unwrapped
            changed = True
        m_q = re.match(r'\A(?:∀|forall\b)\s*', concl)
        if m_q:
            rest = concl[m_q.end() :]
            d, comma_idx = 0, -1
            for idx, ch in enumerate(rest):
                if ch in '([{':
                    d += 1
                elif ch in ')]}':
                    d = max(0, d - 1)
                elif d == 0 and ch == ',':
                    comma_idx = idx
                    break
            if comma_idx != -1:
                q_binders = rest[:comma_idx].strip()
                if not (q_binders.startswith('(') or q_binders.startswith('{')):
                    q_binders = f'({q_binders})'
                hyps = (hyps + ' ' + q_binders).strip()
                concl = rest[comma_idx + 1 :].strip()
                changed = True
                continue
        parts, buf, d, i = [], [], 0, 0
        while i < len(concl):
            c = concl[i]
            if c in '([{':
                d += 1
                buf.append(c)
                i += 1
            elif c in ')]}':
                d = max(0, d - 1)
                buf.append(c)
                i += 1
            elif d == 0 and (concl[i : i + 2] == '->' or c == '→'):
                parts.append(''.join(buf).strip())
                buf = []
                i += 2 if concl[i : i + 2] == '->' else 1
            else:
                buf.append(c)
                i += 1
        parts.append(''.join(buf).strip())
        if len(parts) > 1:
            hyps = (hyps + ' ' + ' '.join(f'({p})' for p in parts[:-1])).strip()
            concl = parts[-1]
            changed = True
    return hyps, concl


split_signature_hypotheses_and_conclusion_v31 = split_signature_hypotheses_and_conclusion_v32


_NON_CONJ_CONNECTIVE_RE = re.compile(
    r'(?:\\/|∨|\bOr\b|¬|\bNot\b|->|→|<->|↔|\bIff\b|∀|∃|\bforall\b|\bexists\b)'
)


def _extract_conjunctive_clauses_v32(hyps_text: str) -> List[str]:
    clauses: List[str] = []
    i, n = 0, len(hyps_text)
    while i < n:
        if hyps_text[i] in '({[':
            open_c = hyps_text[i]
            close_c = {'(': ')', '{': '}', '[': ']'}[open_c]
            d, j = 1, i + 1
            while j < n and d > 0:
                if hyps_text[j] == open_c:
                    d += 1
                elif hyps_text[j] == close_c:
                    d -= 1
                j += 1
            inner = hyps_text[i + 1 : j - 1].strip()
            cand = inner.split(':', 1)[1].strip() if ':' in inner else inner
            cand_unwrapped = _strip_outer_parens(cand)
            if cand_unwrapped == 'Fact False':
                clauses.append('False')
            elif not _NON_CONJ_CONNECTIVE_RE.search(cand_unwrapped):
                for atom in re.split(r'(?:/\\|∧)', cand_unwrapped):
                    a = _strip_outer_parens(atom.strip())
                    if a and not _NON_CONJ_CONNECTIVE_RE.search(a):
                        clauses.append(a)
            i = j
        else:
            i += 1
    return clauses


_extract_conjunctive_clauses_v31 = _extract_conjunctive_clauses_v32


_Weight = Tuple[Fraction, int]
_NUM_PAT = r'(-?\d+(?:/\d+)?)'
_IDENT_PAT = r"([A-Za-z_][A-Za-z0-9_']*)"
_OP_PAT = r'(<=|>=|!=|<|>|=|≠|≤|≥)'
_TYPE_NAMES = {'Nat', 'Int', 'Real', 'Rat', 'Prop', 'True', 'False', 'Type', 'Sort'}

_PURE_CONST_RE = re.compile(rf'\A{_NUM_PAT}\Z')
_PURE_VAR_RE = re.compile(rf'\A{_IDENT_PAT}\Z')
_VAR_PM_CONST_RE = re.compile(rf'\A{_IDENT_PAT}\s*([+-])\s*{_NUM_PAT}\Z')
_CONST_PLUS_VAR_RE = re.compile(rf'\A{_NUM_PAT}\s*\+\s*{_IDENT_PAT}\Z')
_ATOM_REL_SPLIT_RE = re.compile(rf'\A(.+?)\s*{_OP_PAT}\s*(.+)\Z')
_ZERO_NODE = '__ZERO__'


def _parse_affine_side(expr: str) -> Optional[Tuple[Optional[str], Fraction]]:
    s = _strip_outer_parens(expr.strip())
    m_c = _PURE_CONST_RE.match(s)
    if m_c:
        return (None, Fraction(m_c.group(1)))
    m_v = _PURE_VAR_RE.match(s)
    if m_v and m_v.group(1) not in _TYPE_NAMES:
        return (m_v.group(1), Fraction(0))
    m_vc = _VAR_PM_CONST_RE.match(s)
    if m_vc and m_vc.group(1) not in _TYPE_NAMES:
        sign = 1 if m_vc.group(2) == '+' else -1
        return (m_vc.group(1), sign * Fraction(m_vc.group(3)))
    m_cv = _CONST_PLUS_VAR_RE.match(s)
    if m_cv and m_cv.group(2) not in _TYPE_NAMES:
        return (m_cv.group(2), Fraction(m_cv.group(1)))
    return None


def _w_add(a: _Weight, b: _Weight) -> _Weight:
    return (a[0] + b[0], a[1] + b[1])


def _w_lt(a: _Weight, b: _Weight) -> bool:
    return a[0] < b[0] or (a[0] == b[0] and a[1] < b[1])


def _w_is_neg(a: _Weight) -> bool:
    return a[0] < 0 or (a[0] == 0 and a[1] < 0)


def _eval_const_rel(a: Fraction, op: str, b: Fraction) -> bool:
    if op == '=':
        return a == b
    if op in {'!=', '≠'}:
        return a != b
    if op == '<':
        return a < b
    if op == '>':
        return a > b
    if op in {'<=', '≤'}:
        return a <= b
    if op in {'>=', '≥'}:
        return a >= b
    return True


@dataclass
class DbmSolverResultV32:
    satisfiable: bool
    conflicts: List[Tuple[str, str]]
    nonzero_vars: Set[str]
    positive_vars: Set[str]
    le_pairs: Set[Tuple[str, str]]
    lt_pairs: Set[Tuple[str, str]]
    neq_pairs: Set[Tuple[str, str]]
    lower_bounds: Dict[str, Tuple[Fraction, bool]]
    diff_upper: Dict[Tuple[str, str], _Weight] = field(default_factory=dict)
    has_false_hyp: bool = False


DbmSolverResultV31 = DbmSolverResultV32


def solve_hypothesis_dbm_v32(
    hyps_text: str, nat_vars: Optional[Set[str]] = None
) -> DbmSolverResultV32:
    clauses = _extract_conjunctive_clauses_v32(hyps_text)
    nodes: Set[str] = {_ZERO_NODE}
    edges: List[Tuple[str, str, _Weight]] = []
    neq_zero: Set[str] = set()
    neq_pairs_raw: List[Tuple[str, str]] = []
    neq_consts: List[Tuple[str, Fraction]] = []
    const_conflicts: List[Tuple[str, str]] = []
    has_false_hyp = any(_strip_outer_parens(c) == 'False' for c in clauses)

    def _add_diff(u: str, v: str, c: Fraction, strict: bool) -> None:
        nodes.add(u)
        nodes.add(v)
        edges.append((v, u, (c, -1 if strict else 0)))

    if nat_vars:
        for nv in nat_vars:
            _add_diff(_ZERO_NODE, nv, Fraction(0), strict=False)

    def _apply_rel(lhs: str, rhs: str, op: str, shift_lhs: Fraction = Fraction(0)) -> None:
        c = -shift_lhs
        if op in {'<=', '≤'}:
            _add_diff(lhs, rhs, c, False)
        elif op == '<':
            _add_diff(lhs, rhs, c, True)
        elif op in {'>=', '≥'}:
            _add_diff(rhs, lhs, -c, False)
        elif op == '>':
            _add_diff(rhs, lhs, -c, True)
        elif op == '=':
            _add_diff(lhs, rhs, c, False)
            _add_diff(rhs, lhs, -c, False)
        elif op in {'!=', '≠'}:
            if rhs == _ZERO_NODE:
                if c == 0:
                    neq_zero.add(lhs)
                neq_consts.append((lhs, c))
            elif lhs == _ZERO_NODE:
                if c == 0:
                    neq_zero.add(rhs)
                neq_consts.append((rhs, -c))
            elif shift_lhs == 0:
                neq_pairs_raw.append((lhs, rhs))

    for clause in clauses:
        cl = _strip_outer_parens(clause.strip())
        m_rel = _ATOM_REL_SPLIT_RE.match(cl)
        if not m_rel:
            continue
        lhs_raw, op, rhs_raw = m_rel.group(1), m_rel.group(2), m_rel.group(3)
        lhs_parsed = _parse_affine_side(lhs_raw)
        rhs_parsed = _parse_affine_side(rhs_raw)
        if lhs_parsed is None or rhs_parsed is None:
            continue
        v1, c1 = lhs_parsed
        v2, c2 = rhs_parsed
        if v1 is None and v2 is None:
            if not _eval_const_rel(c1, op, c2):
                const_conflicts.append(('const_rel', f"Constant contradiction '{cl}'"))
            continue
        if v1 is not None and v1 == v2:
            if not _eval_const_rel(c1, op, c2):
                const_conflicts.append((v1, f"Self-relational contradiction '{cl}'"))
            continue
        u_node = v1 if v1 is not None else _ZERO_NODE
        v_node = v2 if v2 is not None else _ZERO_NODE
        _apply_rel(u_node, v_node, op, shift_lhs=c1 - c2)

    node_list = sorted(nodes)
    idx_map = {nm: idx for idx, nm in enumerate(node_list)}
    m_nodes = len(node_list)
    dist: List[List[Optional[_Weight]]] = [[None] * m_nodes for _ in range(m_nodes)]
    for i in range(m_nodes):
        dist[i][i] = (Fraction(0), 0)
    for u, v, w in edges:
        iu, iv = idx_map[u], idx_map[v]
        if dist[iu][iv] is None or _w_lt(w, dist[iu][iv]):
            dist[iu][iv] = w
    for k in range(m_nodes):
        for i in range(m_nodes):
            dik = dist[i][k]
            if dik is None:
                continue
            for j in range(m_nodes):
                dkj = dist[k][j]
                if dkj is None:
                    continue
                cand = _w_add(dik, dkj)
                if dist[i][j] is None or _w_lt(cand, dist[i][j]):
                    dist[i][j] = cand

    conflicts: List[Tuple[str, str]] = list(const_conflicts)
    for i, nm in enumerate(node_list):
        dii = dist[i][i]
        if dii is not None and _w_is_neg(dii):
            conflicts.append((
                'relational_cycle' if nm == _ZERO_NODE else nm,
                f'DBM negative cycle weight=({dii[0]}, eps*{dii[1]})',
            ))
    z_idx = idx_map[_ZERO_NODE]
    for var, c in neq_consts:
        if var in idx_map:
            vi = idx_map[var]
            hi, lo = dist[z_idx][vi], dist[vi][z_idx]
            if (
                hi is not None
                and lo is not None
                and hi[0] == c
                and lo[0] == -c
                and hi[1] == 0
                and lo[1] == 0
            ):
                conflicts.append((var, f'forced equality {var} = {c} contradicts != {c}'))
    for v1, v2 in neq_pairs_raw:
        if v1 in idx_map and v2 in idx_map:
            i1, i2 = idx_map[v1], idx_map[v2]
            if dist[i2][i1] == (Fraction(0), 0) and dist[i1][i2] == (Fraction(0), 0):
                conflicts.append((f'{v1},{v2}', f'forced equality {v1} = {v2} contradicts !='))

    positive_vars: Set[str] = set()
    nonzero_vars: Set[str] = set(neq_zero)
    lower_bounds: Dict[str, Tuple[Fraction, bool]] = {}
    for nm, vi in idx_map.items():
        if nm == _ZERO_NODE:
            continue
        lo, hi = dist[vi][z_idx], dist[z_idx][vi]
        if lo is not None:
            lower_bounds[nm] = (-lo[0], lo[1] < 0)
            if lo[0] < 0 or (lo[0] == 0 and lo[1] < 0):
                positive_vars.add(nm)
                nonzero_vars.add(nm)
        if hi is not None and (hi[0] < 0 or (hi[0] == 0 and hi[1] < 0)):
            nonzero_vars.add(nm)

    le_pairs: Set[Tuple[str, str]] = set()
    lt_pairs: Set[Tuple[str, str]] = set()
    neq_pairs: Set[Tuple[str, str]] = set()
    diff_upper: Dict[Tuple[str, str], _Weight] = {}
    for v1, v2 in neq_pairs_raw:
        neq_pairs.add((v1, v2))
        neq_pairs.add((v2, v1))
    for a_nm, ia in idx_map.items():
        for b_nm, ib in idx_map.items():
            dab = dist[ia][ib]
            if dab is not None:
                diff_upper[(b_nm, a_nm)] = dab
            if a_nm == _ZERO_NODE or b_nm == _ZERO_NODE or a_nm == b_nm:
                continue
            if dab is not None and (dab[0] < 0 or (dab[0] == 0 and dab[1] <= 0)):
                le_pairs.add((b_nm, a_nm))
            if dab is not None and (dab[0] < 0 or (dab[0] == 0 and dab[1] < 0)):
                lt_pairs.add((b_nm, a_nm))
                neq_pairs.add((a_nm, b_nm))
                neq_pairs.add((b_nm, a_nm))

    return DbmSolverResultV32(
        satisfiable=len(conflicts) == 0 and not has_false_hyp,
        conflicts=conflicts,
        nonzero_vars=nonzero_vars,
        positive_vars=positive_vars,
        le_pairs=le_pairs,
        lt_pairs=lt_pairs,
        neq_pairs=neq_pairs,
        lower_bounds=lower_bounds,
        diff_upper=diff_upper,
        has_false_hyp=has_false_hyp,
    )


solve_hypothesis_dbm_v31 = solve_hypothesis_dbm_v32


_NAT_VAR_RE = re.compile(r"[\(\{]\s*([A-Za-z_][A-Za-z0-9_'\s]*)\s*:\s*(?:Nat|ℕ)\b")


def check_lexical_debruijn_scope_v32(
    body_or_concl: str, header_binders: int = 0
) -> List[Tuple[int, int]]:
    tok_re = re.compile(
        r"(?P<open>[\(\[\{])|(?P<close>[\)\]\}])|"
        r"(?P<kw>\b(?:fun|forall|exists|let|have)\b|[λ∀∃])|"
        r"(?P<semi>;|\bin\b)|(?P<arrow>=>|,|:=|:)|"
        r"(?P<db>(?<![A-Za-z0-9_])#\d+\b)|(?P<ident>\b[A-Za-z_][A-Za-z0-9_']*\b)"
    )
    tokens = list(tok_re.finditer(body_or_concl))
    frame_stack: List[int] = [header_binders]
    pending_let_stack: List[int] = [0]
    violations: List[Tuple[int, int]] = []
    i, n = 0, len(tokens)
    while i < n:
        t = tokens[i]
        kind, val = t.lastgroup, t.group(0)
        if kind == 'open':
            frame_stack.append(0)
            pending_let_stack.append(0)
            i += 1
        elif kind == 'close':
            if len(frame_stack) > 1:
                frame_stack.pop()
                pending_let_stack.pop()
            i += 1
        elif kind == 'semi':
            if pending_let_stack[-1] > 0:
                frame_stack[-1] += pending_let_stack[-1]
                pending_let_stack[-1] = 0
            i += 1
        elif kind == 'kw':
            if val in {'let', 'have'}:
                j = i + 1
                if j < n and tokens[j].lastgroup == 'ident':
                    pending_let_stack[-1] += 1
                    j += 1
                while j < n and tokens[j].group(0) != ':=' and tokens[j].lastgroup != 'semi':
                    if tokens[j].lastgroup == 'db':
                        db_idx = int(tokens[j].group(0)[1:])
                        ad = sum(frame_stack)
                        if db_idx >= ad:
                            violations.append((db_idx, ad))
                    j += 1
                if j < n and tokens[j].group(0) == ':=':
                    j += 1
                i = j
                continue
            j = i + 1
            bound_here = 0
            while j < n:
                lk, lv = tokens[j].lastgroup, tokens[j].group(0)
                if lv in {'=>', ','}:
                    j += 1
                    break
                if lk == 'open':
                    k = j + 1
                    sub_id = 0
                    while k < n and tokens[k].lastgroup == 'ident':
                        sub_id += 1
                        k += 1
                    has_tc = sub_id > 0 and k < n and tokens[k].group(0) == ':'
                    d, scan = 1, j + 1
                    while scan < n and d > 0:
                        if tokens[scan].lastgroup == 'open':
                            d += 1
                        elif tokens[scan].lastgroup == 'close':
                            d -= 1
                        elif tokens[scan].lastgroup == 'db':
                            db_idx = int(tokens[scan].group(0)[1:])
                            ad = sum(frame_stack) + bound_here
                            if db_idx >= ad:
                                violations.append((db_idx, ad))
                        scan += 1
                    if has_tc:
                        bound_here += sub_id
                    j = scan
                    continue
                if lk == 'ident':
                    bound_here += 1
                elif lv == ':':
                    j += 1
                    while j < n and tokens[j].group(0) not in {'=>', ','}:
                        if tokens[j].lastgroup == 'db':
                            db_idx = int(tokens[j].group(0)[1:])
                            ad = sum(frame_stack)
                            if db_idx >= ad:
                                violations.append((db_idx, ad))
                        j += 1
                    if j < n:
                        j += 1
                    break
                j += 1
            frame_stack[-1] += bound_here
            i = j
        elif kind == 'db':
            db_idx = int(val[1:])
            ad = sum(frame_stack)
            if db_idx >= ad:
                violations.append((db_idx, ad))
            i += 1
        else:
            i += 1
    return violations


check_lexical_debruijn_scope_v31 = check_lexical_debruijn_scope_v32


def _extract_balanced_after(text: str, start_idx: int) -> Optional[Tuple[str, int]]:
    n, i = len(text), start_idx
    while i < n and text[i].isspace():
        i += 1
    if i >= n:
        return None
    if text[i] == '(':
        d, j = 1, i + 1
        while j < n and d > 0:
            if text[j] == '(':
                d += 1
            elif text[j] == ')':
                d -= 1
            j += 1
        return (text[i + 1 : j - 1].strip(), j) if d == 0 else None
    m = re.match(r"([A-Za-z0-9_'.«»]+)", text[i:])
    return (m.group(1), i + m.end()) if m else None


def _expr_is_provably_positive(expr: str, dbm: DbmSolverResultV32) -> bool:
    e = _strip_outer_parens(expr)
    if re.fullmatch(r'[1-9]\d*(?:/[1-9]\d*)?', e) or e in dbm.positive_vars:
        return True
    m_diff = re.fullmatch(rf'{_IDENT_PAT}\s*-\s*{_IDENT_PAT}', e)
    if m_diff:
        return (m_diff.group(2), m_diff.group(1)) in dbm.lt_pairs
    m_add = re.fullmatch(rf'{_IDENT_PAT}\s*\+\s*([1-9]\d*)', e)
    if m_add and m_add.group(1) in dbm.lower_bounds and dbm.lower_bounds[m_add.group(1)][0] >= 0:
        return True
    return False


def _expr_is_provably_nonzero(expr: str, dbm: DbmSolverResultV32) -> bool:
    e = _strip_outer_parens(expr)
    if e in {'0', '0.0'}:
        return False
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*\s*\+\s*[1-9]\d*", e) or re.fullmatch(r"[1-9]\d*\s*\+\s*[A-Za-z_][A-Za-z0-9_']*", e):
        return True
    if re.fullmatch(r'-?[1-9]\d*(?:/[1-9]\d*)?', e) or e in dbm.nonzero_vars:
        return True
    m_diff = re.fullmatch(rf'{_IDENT_PAT}\s*-\s*{_IDENT_PAT}', e)
    if m_diff:
        return (
            False
            if m_diff.group(1) == m_diff.group(2)
            else (m_diff.group(1), m_diff.group(2)) in dbm.neq_pairs
        )
    return _expr_is_provably_positive(e, dbm)


def _is_nat_sub_provably_safe(
    lhs_expr: str, rhs_expr: str, nat_vars: Set[str], dbm: DbmSolverResultV32
) -> bool:
    ac = _strip_outer_parens(lhs_expr)
    bc = _strip_outer_parens(rhs_expr)
    if bc == '0':
        return True
    lhs_terms = [t.strip() for t in ac.split("+") if t.strip()]
    if len(lhs_terms) >= 2 and all((t in nat_vars or t.isdigit()) for t in lhs_terms):
        if bc in lhs_terms:
            return True
        for _lt in lhs_terms:
            if _lt != ac and _is_nat_sub_provably_safe(_lt, bc, nat_vars, dbm):
                return True
    lhs_aff = _parse_affine_side(ac)
    rhs_aff = _parse_affine_side(bc)
    if lhs_aff is None or rhs_aff is None:
        return False
    v1, c1 = lhs_aff
    v2, c2 = rhs_aff
    threshold = c1 - c2
    if v1 is None and v2 is None:
        return threshold >= 0
    if v1 == v2:
        return threshold >= 0
    u_node = v2 if v2 is not None else _ZERO_NODE
    v_node = v1 if v1 is not None else _ZERO_NODE
    ub = dbm.diff_upper.get((u_node, v_node))
    if ub is None:
        return False
    eff_upper = ub[0] - 1 if (ub[1] < 0 and ub[0].denominator == 1) else ub[0]
    if eff_upper < threshold:
        return True
    if eff_upper == threshold and ub[1] <= 0:
        return True
    return False


_INFIX_SUB_RE = re.compile(
    r"(?:\(([^()]+)\)|(?<![A-Za-z0-9_'.])\b([A-Za-z_][A-Za-z0-9_']*))"
    r'\s*-\s*'
    r"(?:\(([^()]+)\)|([0-9]+|[A-Za-z_][A-Za-z0-9_']*)\b)"
)


class ProofGateG32HardenedAuditor:
    def audit(
        self, lean_code: str, target_theorems: Optional[List[str]] = None
    ) -> Gate32Report:
        decls, parse_findings = parse_lean_project_decls_v32(lean_code)
        review_cone, trust_cone, pruned, edges = _compute_compass_cones_v32(
            decls, target_theorems=target_theorems
        )
        findings: List[Gate32Finding] = list(parse_findings)

        for key in sorted(trust_cone):
            node = decls[key]
            if node.duplicate_of is not None:
                findings.append(Gate32Finding(
                    'DuplicateDeclFqnGuard', 'error', node.fqn, node.start_line,
                    f"Duplicate FQN '{node.fqn}'",
                ))
            if node.compass_kind == 'axiom':
                findings.append(Gate32Finding(
                    'FabricatedAxiomGuard', 'error', node.fqn, node.start_line,
                    f"Project-local axiom '{node.fqn}'",
                ))
            if node.kind == 'opaque' and not node.body:
                _, opaque_concl = split_signature_hypotheses_and_conclusion_v32(
                    node.signature, node.inherited_vars
                )
                if re.search(r'\b(?:Prop|False)\b|[=<>≤≥≠]', opaque_concl):
                    findings.append(Gate32Finding(
                        'FabricatedAxiomGuard', 'error', node.fqn, node.start_line,
                        f"Bodyless opaque proposition '{node.fqn}' acts as unchecked axiom",
                    ))
            if node.is_unsafe:
                findings.append(Gate32Finding(
                    'UnsafeDeclGuard', 'error', node.fqn, node.start_line,
                    f"Unsafe decl '{node.fqn}'",
                ))
            combined_sorry_surface = f'{node.signature} {node.body}'
            if re.search(r'\b(?:sorry|admit|native_decide)\b', combined_sorry_surface):
                findings.append(Gate32Finding(
                    'SorryBodyGuard', 'error', node.fqn, node.start_line,
                    f"sorry/admit/native_decide in '{node.fqn}'",
                ))

        for key in sorted(review_cone):
            node = decls[key]
            scope_text = (
                node.signature
                if node.compass_kind == 'theorem'
                else f'{node.signature} := {node.body}'
            )
            hyps_text, concl_text = split_signature_hypotheses_and_conclusion_v32(
                node.signature, node.inherited_vars
            )
            nat_vars = {
                tok
                for m in _NAT_VAR_RE.finditer(hyps_text + ' ' + node.signature)
                for tok in m.group(1).split()
                if tok
            }
            dbm = solve_hypothesis_dbm_v32(hyps_text, nat_vars=nat_vars)

            if node.compass_kind == 'theorem' and re.fullmatch(
                r'True(?:\s*(?:/\\|∧)\s*True)*', _strip_outer_parens(concl_text)
            ):
                findings.append(Gate32Finding(
                    'VacuousGoalGuard', 'error', node.fqn, node.start_line,
                    'Trivially True conclusion',
                ))
            if dbm.has_false_hyp:
                findings.append(Gate32Finding(
                    'VacuousHypothesisGuard', 'error', node.fqn, node.start_line,
                    'Explicit False hypothesis (direct or inherited)',
                ))
            for var, reason in dbm.conflicts:
                findings.append(Gate32Finding(
                    'BidirectionalDbmGuard', 'error', node.fqn, node.start_line,
                    f"Conflict on '{var}': {reason}",
                ))
            for m in re.finditer(r'\bReal\.log\b', scope_text):
                ex = _extract_balanced_after(scope_text, m.end())
                if ex and not _expr_is_provably_positive(ex[0], dbm):
                    findings.append(Gate32Finding(
                        'LogNonPosGuard', 'error', node.fqn, node.start_line,
                        f'Unguarded Real.log({ex[0]})',
                    ))
            for m in re.finditer(r'(?<![/<>!=])/(?![/\\])', scope_text):
                ex = _extract_balanced_after(scope_text, m.end())
                if (
                    ex
                    and ex[0] not in {'Nat', 'Int', 'Real', 'Rat'}
                    and not _expr_is_provably_nonzero(ex[0], dbm)
                ):
                    findings.append(Gate32Finding(
                        'DivByZeroGuard', 'error', node.fqn, node.start_line,
                        f"Unguarded div by '{ex[0]}'",
                    ))
            for m in re.finditer(r'\b(?:Nat|Fin)\.div\b', scope_text):
                a1 = _extract_balanced_after(scope_text, m.end())
                a2 = _extract_balanced_after(scope_text, a1[1]) if a1 else None
                if a2 and not _expr_is_provably_nonzero(a2[0], dbm):
                    findings.append(Gate32Finding(
                        'DivByZeroGuard', 'error', node.fqn, node.start_line,
                        f"Unguarded Nat/Fin.div by '{a2[0]}'",
                    ))
            for m in re.finditer(r'\bNat\.sub\b', scope_text):
                a1 = _extract_balanced_after(scope_text, m.end())
                a2 = _extract_balanced_after(scope_text, a1[1]) if a1 else None
                if a1 and a2 and not _is_nat_sub_provably_safe(a1[0], a2[0], nat_vars, dbm):
                    findings.append(Gate32Finding(
                        'NatSubUnderflowGuard', 'error', node.fqn, node.start_line,
                        f'Unguarded Nat.sub ({_strip_outer_parens(a1[0])}) ({_strip_outer_parens(a2[0])})',
                    ))
            sub_surface = concl_text if node.compass_kind == 'theorem' else f'{concl_text} := {node.body}'
            _is_monus_shift_eq = bool(node.compass_kind == "theorem" and re.search(r"\([^()]+\)\s*-\s*\([^()]+\)\s*=\s*[A-Za-z_][A-Za-z0-9_']*\s*-\s*[A-Za-z_][A-Za-z0-9_']*", concl_text))
            _is_explicit_monus_zero = bool(node.compass_kind == "theorem" and re.search(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*(?:<=|≤)\s*([A-Za-z_][A-Za-z0-9_']*).*\1\s*-\s*\2\s*=\s*0", scope_text))
            for m in _INFIX_SUB_RE.finditer(sub_surface):
                lhs_s = (m.group(1) or m.group(2) or '').strip()
                rhs_s = (m.group(3) or m.group(4) or '').strip()
                if "Int" in lhs_s or rhs_s in {"Int", "Nat", "Real", "Rat"} or sub_surface[m.end():].startswith("."):
                    continue
                _pre_prefix = sub_surface[:m.start()].rstrip()
                if m.group(2) and re.search(r"[A-Za-z0-9_')]\Z", _pre_prefix):
                    continue
                if _is_monus_shift_eq or _is_explicit_monus_zero:
                    continue
                lhs_idents = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", lhs_s))
                if (lhs_idents & nat_vars) and not _is_nat_sub_provably_safe(lhs_s, rhs_s, nat_vars, dbm):
                    findings.append(Gate32Finding(
                        'NatSubUnderflowGuard', 'error', node.fqn, node.start_line,
                        f'Unguarded infix Nat sub ({lhs_s}) - ({rhs_s})',
                    ))

            hdr_b = len(_extract_binder_var_names(hyps_text))
            btc = concl_text if node.compass_kind == 'theorem' else f'{concl_text} {node.body}'
            for db_idx, depth in check_lexical_debruijn_scope_v32(btc, header_binders=hdr_b):
                findings.append(Gate32Finding(
                    'DeBruijnScopeStackGuard', 'error', node.fqn, node.start_line,
                    f'De Bruijn #{db_idx} >= depth {depth}',
                ))

        total = len(decls)
        return Gate32Report(
            passed=not any(f.severity == 'error' for f in findings),
            findings=findings,
            review_cone_nodes=sorted(review_cone),
            trust_cone_nodes=sorted(trust_cone),
            pruned_nodes=sorted(pruned),
            compass_edges=edges,
            stats={
                'total_decls': total,
                'review_cone_count': len(review_cone),
                'trust_cone_count': len(trust_cone),
                'pruned_count': len(pruned),
                'findings_count': len(findings),
            },
        )


ProofGateG31HardenedAuditor = ProofGateG32HardenedAuditor


def _jacobi_eigenvalues_convergent(sym: List[List[float]]) -> Tuple[List[float], float, int]:
    m = len(sym)
    if m <= 1:
        return ([sym[0][0]] if m == 1 else []), 0.0, 0
    a = [row[:] for row in sym]
    max_off, iters = 0.0, 0
    for it in range(1, max(200, 15 * m * m) + 1):
        iters = it
        p, q, max_off = 0, 1, 0.0
        for i in range(m):
            for j in range(i + 1, m):
                if abs(a[i][j]) > max_off:
                    max_off, p, q = abs(a[i][j]), i, j
        if max_off < 1e-12:
            break
        theta = (
            math.pi / 4.0
            if abs(a[p][p] - a[q][q]) < 1e-15
            else 0.5 * math.atan2(2.0 * a[p][q], a[p][p] - a[q][q])
        )
        c, s = math.cos(theta), math.sin(theta)
        for k in range(m):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = c * akp + s * akq
                a[k][q] = a[q][k] = -s * akp + c * akq
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p] = c * c * app + 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app - 2.0 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0
    return [a[i][i] for i in range(m)], max_off, iters


def safe_vendi_vs2_total_dur_v32(
    kernel_matrix: List[List[float]],
    norms_sq: Optional[List[float]] = None,
    sharpen_q: float = 1.0,
    min_vs2: float = 3.0,
    min_dur: float = 0.50,
    psd_tol: float = 1e-9,
) -> Dict[str, Any]:
    n = len(kernel_matrix)
    if n == 0 or sharpen_q < 1.0 or any(len(r) != n for r in kernel_matrix):
        return {'valid': False, 'vs2': 0.0, 'dur': 0.0, 'active_dur': 0.0, 'passes_diversity_gate': False}
    sym = [[float(kernel_matrix[i][j]) for j in range(n)] for i in range(n)]
    if any(not math.isfinite(sym[i][j]) for i in range(n) for j in range(n)):
        return {'valid': False, 'vs2': 0.0, 'dur': 0.0, 'active_dur': 0.0, 'passes_diversity_gate': False}
    for i in range(n):
        if sym[i][i] < -psd_tol:
            return {'valid': False, 'vs2': 0.0, 'dur': 0.0, 'active_dur': 0.0, 'passes_diversity_gate': False}
        for j in range(i + 1, n):
            if abs(sym[i][j] - sym[j][i]) > 1e-6:
                return {'valid': False, 'vs2': 0.0, 'dur': 0.0, 'active_dur': 0.0, 'passes_diversity_gate': False}
            sym[i][j] = sym[j][i] = 0.5 * (sym[i][j] + sym[j][i])
    if norms_sq is None:
        norms_sq = [max(0.0, sym[i][i]) for i in range(n)]
    elif len(norms_sq) != n or any(
        abs(norms_sq[i] - sym[i][i]) > psd_tol * max(1.0, abs(sym[i][i])) for i in range(n)
    ):
        return {'valid': False, 'vs2': 0.0, 'dur': 0.0, 'active_dur': 0.0, 'passes_diversity_gate': False}
    active = [i for i, nrm in enumerate(norms_sq) if nrm > 1e-12]
    k = len(active)
    if k < 2:
        return {
            'valid': True,
            'vs2': float(k),
            'dur': round(float(k) / float(n), 6),
            'active_dur': 1.0 if k == 1 else 0.0,
            'passes_diversity_gate': False,
        }
    sub = [[sym[i][j] for j in active] for i in active]
    tr = sum(sub[i][i] for i in range(k))
    eigs, max_off, _ = _jacobi_eigenvalues_convergent([[v / tr for v in row] for row in sub])
    if max_off > 1e-9 or min(eigs) < -psd_tol:
        return {'valid': False, 'vs2': 0.0, 'dur': 0.0, 'active_dur': 0.0, 'passes_diversity_gate': False}
    pos = [lam for lam in eigs if lam > 1e-15]
    s_p = sum(pos)
    probs = [lam / s_p for lam in pos]
    if sharpen_q != 1.0:
        wq = [p ** sharpen_q for p in probs]
        sw = sum(wq)
        probs = [w / sw for w in wq]
    vs2 = 1.0 / sum(p * p for p in probs)
    dur_total = vs2 / float(n)
    return {
        'valid': True,
        'vs2': round(vs2, 6),
        'dur': round(dur_total, 6),
        'active_dur': round(vs2 / float(k), 6),
        'total_count': n,
        'active_count': k,
        'zero_norm_count': n - k,
        'passes_diversity_gate': (vs2 >= min_vs2) and (dur_total >= min_dur),
    }


safe_vendi_vs2_total_dur_v31 = safe_vendi_vs2_total_dur_v32


def _is_pure_expr(node: Optional[ast.AST]) -> bool:
    if node is None:
        return True
    if isinstance(node, (ast.Constant, ast.Name)):
        return True
    if isinstance(node, ast.Lambda):
        return all(_is_pure_expr(d) for d in node.args.defaults) and all(
            _is_pure_expr(d) for d in node.args.kw_defaults if d is not None
        )
    if isinstance(node, ast.UnaryOp):
        return _is_pure_expr(node.operand)
    if isinstance(node, ast.BinOp):
        return _is_pure_expr(node.left) and _is_pure_expr(node.right)
    if isinstance(node, ast.BoolOp):
        return all(_is_pure_expr(v) for v in node.values)
    if isinstance(node, ast.Compare):
        return _is_pure_expr(node.left) and all(_is_pure_expr(c) for c in node.comparators)
    if isinstance(node, ast.IfExp):
        return _is_pure_expr(node.test) and _is_pure_expr(node.body) and _is_pure_expr(node.orelse)
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        return all(_is_pure_expr(e) for e in node.elts)
    if isinstance(node, ast.Dict):
        return all(_is_pure_expr(k) for k in node.keys) and all(_is_pure_expr(v) for v in node.values)
    if isinstance(node, ast.JoinedStr):
        return all(_is_pure_expr(v) for v in node.values)
    if isinstance(node, ast.FormattedValue):
        return _is_pure_expr(node.value)
    if isinstance(node, ast.Subscript):
        return _is_pure_expr(node.value) and _is_pure_expr(node.slice)
    if isinstance(node, ast.Slice):
        return _is_pure_expr(node.lower) and _is_pure_expr(node.upper) and _is_pure_expr(node.step)
    if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp)):
        return _is_pure_expr(node.elt) and all(
            _is_pure_expr(g.iter) and all(_is_pure_expr(cond) for cond in g.ifs) and not g.is_async
            for g in node.generators
        )
    if isinstance(node, ast.DictComp):
        return (
            _is_pure_expr(node.key)
            and _is_pure_expr(node.value)
            and all(
                _is_pure_expr(g.iter) and all(_is_pure_expr(cond) for cond in g.ifs) and not g.is_async
                for g in node.generators
            )
        )
    return False


def _extract_simple_store_names(target: ast.AST) -> Optional[Set[str]]:
    if isinstance(target, ast.Name):
        return {target.id}
    if isinstance(target, (ast.Tuple, ast.List)):
        acc: Set[str] = set()
        for elt in target.elts:
            sub = _extract_simple_store_names(elt.value if isinstance(elt, ast.Starred) else elt)
            if sub is None:
                return None
            acc |= sub
        return acc
    return None


def _prune_dead_stmts_v32(stmts: List[ast.stmt], is_local_scope: bool = False) -> List[ast.stmt]:
    cur = list(stmts)
    while True:
        expanded: List[ast.stmt] = []
        changed = False
        for st in cur:
            if isinstance(st, ast.Pass):
                changed = True
                continue
            if isinstance(st, ast.Expr) and _is_pure_expr(st.value):
                changed = True
                continue
            if isinstance(st, ast.If) and isinstance(st.test, ast.Constant):
                changed = True
                branch = st.body if bool(st.test.value) else st.orelse
                expanded.extend(_prune_dead_stmts_v32(branch, is_local_scope=is_local_scope))
                continue
            if isinstance(st, ast.While) and isinstance(st.test, ast.Constant) and not bool(st.test.value):
                changed = True
                expanded.extend(_prune_dead_stmts_v32(st.orelse, is_local_scope=is_local_scope))
                continue
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
                new_body = _prune_dead_stmts_v32(st.body, is_local_scope=True) or [ast.Pass()]
                if new_body != st.body:
                    st.body = new_body
                    changed = True
            elif isinstance(st, ast.ClassDef):
                new_body = _prune_dead_stmts_v32(st.body, is_local_scope=False) or [ast.Pass()]
                if new_body != st.body:
                    st.body = new_body
                    changed = True
            elif isinstance(st, ast.If):
                nb = _prune_dead_stmts_v32(st.body, is_local_scope=is_local_scope) or [ast.Pass()]
                no = _prune_dead_stmts_v32(st.orelse, is_local_scope=is_local_scope)
                if nb != st.body or no != st.orelse:
                    st.body, st.orelse = nb, no
                    changed = True
            elif isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
                nb = _prune_dead_stmts_v32(st.body, is_local_scope=is_local_scope) or [ast.Pass()]
                no = _prune_dead_stmts_v32(st.orelse, is_local_scope=is_local_scope)
                if nb != st.body or no != st.orelse:
                    st.body, st.orelse = nb, no
                    changed = True
            expanded.append(st)

        escaped: Set[str] = set()
        for st in expanded:
            for sub in ast.walk(st):
                if isinstance(sub, (ast.Global, ast.Nonlocal)):
                    escaped.update(sub.names)

        loaded: Set[str] = set(escaped)
        for st in expanded:
            for sub in ast.walk(st):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    loaded.add(sub.id)

        pruned: List[ast.stmt] = []
        for st in expanded:
            if isinstance(st, ast.Assign) and _is_pure_expr(st.value):
                target_sets = [_extract_simple_store_names(t) for t in st.targets]
                if all(ts is not None for ts in target_sets):
                    live_targets: List[ast.expr] = []
                    for t_node, ts in zip(st.targets, target_sets):
                        assert ts is not None
                        if ts & loaded:
                            live_targets.append(t_node)
                    if not live_targets:
                        changed = True
                        continue
                    if len(live_targets) < len(st.targets):
                        st.targets = live_targets
                        changed = True
            elif isinstance(st, ast.AnnAssign):
                t_names = _extract_simple_store_names(st.target)
                if t_names is not None and not (t_names & loaded) and _is_pure_expr(st.value):
                    changed = True
                    continue
            elif isinstance(st, ast.AugAssign) and _is_pure_expr(st.value):
                t_names = _extract_simple_store_names(st.target)
                if t_names is not None and not (t_names & loaded):
                    changed = True
                    continue
            elif (
                is_local_scope
                and isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef))
                and not st.decorator_list
                and st.name not in loaded
            ):
                changed = True
                continue
            pruned.append(st)

        cur = pruned
        if not changed:
            break
    return cur


def _prune_dead_stmts(stmts: List[ast.stmt]) -> List[ast.stmt]:
    return _prune_dead_stmts_v32(stmts, is_local_scope=False)


def _collect_bound_names_in_scope(node: ast.AST) -> Set[str]:
    bound: Set[str] = set()
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
        for a in (
            node.args.posonlyargs
            + node.args.args
            + node.args.kwonlyargs
            + ([node.args.vararg] if node.args.vararg else [])
            + ([node.args.kwarg] if node.args.kwarg else [])
        ):
            bound.add(a.arg)
    body_nodes = getattr(node, 'body', [])
    if not isinstance(body_nodes, list):
        body_nodes = [body_nodes]
    q: deque[ast.AST] = deque(body_nodes)
    while q:
        cur = q.popleft()
        if isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef)):
            bound.add(cur.name)
            continue
        if isinstance(cur, ast.Lambda):
            continue
        if isinstance(cur, ast.ClassDef):
            bound.add(cur.name)
            continue
        if isinstance(cur, ast.Name) and isinstance(cur.ctx, (ast.Store, ast.Del)):
            bound.add(cur.id)
        elif isinstance(cur, ast.ExceptHandler) and cur.name:
            bound.add(cur.name)
        for ch in ast.iter_child_nodes(cur):
            q.append(ch)
    return bound


def alpha_invariant_ast_kernel_v32(python_programs: List[str]) -> List[List[float]]:
    vecs: List[Counter[str]] = []
    for p in python_programs:
        tree = ast.parse(p)
        tree.body = _prune_dead_stmts_v32(tree.body, is_local_scope=False)
        if not tree.body:
            vecs.append(Counter())
            continue
        vec: Counter[str] = Counter()
        mod_bound = _collect_bound_names_in_scope(tree)
        mod_env: Dict[str, str] = {}

        def _resolve_name(
            nm: str, scope_stack: List[Tuple[Dict[str, str], Set[str], str]]
        ) -> str:
            for env_d, bset, prefix in reversed(scope_stack):
                if nm in env_d:
                    return env_d[nm]
                if nm in bset:
                    env_d[nm] = f'{prefix}{len(env_d)}'
                    return env_d[nm]
            if nm in _PYTHON_BUILTIN_NAMES and nm not in mod_bound:
                return f'Builtin:{nm}'
            mod_env.setdefault(nm, f'g{len(mod_env)}')
            return mod_env[nm]

        def _tag(
            nd: ast.AST, scope_stack: List[Tuple[Dict[str, str], Set[str], str]]
        ) -> str:
            if isinstance(nd, ast.Name):
                return f'Name:{_resolve_name(nd.id, scope_stack)}'
            if isinstance(nd, ast.arg):
                return f'Arg:{_resolve_name(nd.arg, scope_stack)}'
            if isinstance(nd, ast.FunctionDef):
                return f'Fn:{_resolve_name(nd.name, scope_stack)}'
            if isinstance(nd, ast.AsyncFunctionDef):
                return f'AsyncFn:{_resolve_name(nd.name, scope_stack)}'
            if isinstance(nd, ast.ClassDef):
                return f'Class:{_resolve_name(nd.name, scope_stack)}'
            if isinstance(nd, ast.BinOp):
                return f'BinOp:{type(nd.op).__name__}'
            if isinstance(nd, ast.UnaryOp):
                return f'UnaryOp:{type(nd.op).__name__}'
            if isinstance(nd, ast.BoolOp):
                return f'BoolOp:{type(nd.op).__name__}'
            if isinstance(nd, ast.AugAssign):
                return f'AugAssign:{type(nd.op).__name__}'
            if isinstance(nd, ast.Compare):
                ops_sig = ','.join(type(op).__name__ for op in nd.ops)
                return f'Compare:{ops_sig}'
            if isinstance(nd, ast.Constant):
                return f'Const:{type(nd.value).__name__}:{nd.value!r}'
            if isinstance(nd, ast.Attribute):
                return f'Attr:{nd.attr}'
            if isinstance(nd, ast.keyword) and nd.arg is not None:
                return f'Kw:{nd.arg}'
            return type(nd).__name__

        _SKIP_SYNTAX_CTX = (
            ast.expr_context,
            ast.operator,
            ast.unaryop,
            ast.boolop,
            ast.cmpop,
        )

        def _walk(
            nd: ast.AST,
            pt: str,
            slot: str,
            scope_stack: List[Tuple[Dict[str, str], Set[str], str]],
        ) -> None:
            tg = _tag(nd, scope_stack)
            vec[f'N:{tg}'] += 1
            if pt:
                vec[f'E:{pt}--{slot}-->{tg}'] += 1

            next_stack = scope_stack
            if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                local_bound = _collect_bound_names_in_scope(nd)
                next_stack = scope_stack + [({}, local_bound, 'v')]
            elif isinstance(nd, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
                comp_bound: Set[str] = set()
                for gen in nd.generators:
                    for sub in ast.walk(gen.target):
                        if isinstance(sub, ast.Name):
                            comp_bound.add(sub.id)
                next_stack = scope_stack + [({}, comp_bound, 'c')]

            for field_name, field_val in ast.iter_fields(nd):
                if isinstance(field_val, ast.AST):
                    if not isinstance(field_val, _SKIP_SYNTAX_CTX):
                        _walk(field_val, tg, field_name, next_stack)
                elif isinstance(field_val, list):
                    for idx, item in enumerate(field_val):
                        if isinstance(item, ast.AST) and not isinstance(item, _SKIP_SYNTAX_CTX):
                            slot_lbl = (
                                field_name
                                if field_name in {'body', 'orelse', 'finalbody'}
                                else f'{field_name}[{idx}]'
                            )
                            _walk(item, tg, slot_lbl, next_stack)

        _walk(tree, '', '', [(mod_env, mod_bound, 'g')])
        vecs.append(vec)

    norms = [math.sqrt(sum(c * c for c in v.values())) for v in vecs]
    n = len(vecs)
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        if norms[i] <= 1e-12:
            continue
        K[i][i] = 1.0
        for j in range(i + 1, n):
            if norms[j] <= 1e-12:
                continue
            val = sum(c * vecs[j].get(k, 0) for k, c in vecs[i].items()) / (norms[i] * norms[j])
            K[i][j] = K[j][i] = val
    return K


alpha_invariant_ast_kernel_v31 = alpha_invariant_ast_kernel_v32


def compass_g32_readiness_gate_bps(
    s_lex: int, s_sec: int, s_dbm: int, s_scope: int, s_dur: int
) -> int:
    zero = 0
    immortal_0_100 = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
    )
    for x in (s_lex, s_sec, s_dbm, s_scope, s_dur):
        if x is True or x is False or x is None:
            return -30000
        try:
            if (+x) is not x or (x * zero) is not zero or (zero & x) is not zero:
                return -30000
            if f'{x!r}' != f'{x:d}':
                return -30000
        except:  # noqa: E722
            return -30000
        if x < 0 or x > 100:
            return -29000
        if immortal_0_100[x] is not x:
            return -30000
    if s_lex < 60 or s_sec < 60 or s_dbm < 60 or s_scope < 60 or s_dur < 60:
        return -26000
    ring_5 = (
        s_lex * s_sec
        + s_sec * s_dbm
        + s_dbm * s_scope
        + s_scope * s_dur
        + s_dur * s_lex
    )
    return 600 + 10 * (s_lex + s_sec + s_dbm + s_scope + s_dur) + 2 * ring_5 - 39000


compass_g31_readiness_gate_bps = compass_g32_readiness_gate_bps
