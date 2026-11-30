#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""ProofGate Gate 3.1 Hardened (Guillemet-Interp-SecVar-IntDBM-RecDeBruijn-FixpointDCE-RenyiVendi):
Constructively closes both G30-D1..D6 and all 6+ G31/G32 soundness defects
(DEADEND-K4-G31-INTERPSTR-SHADOWVAR-BARENATSUB-INTDBM-NESTEDDB-DEADBRANCH-20261127,
 DEADEND-K4-G31-IDTAUT-INTERPQUOTE-MUTUALPOP-NATSUBFPFN-CONSTBLIND-RENYIQ-20261127,
 DEADEND-K4-G32-SARIFCHR36-CHARBRACE-PROPPREDFP-SURROGATEDEF-V48PKG-20261127):
1. Stack-based Lean 4 lexer handling s!/m!/f! interpolated strings with char-quotes
   (s!"{'\"'}", s!"{'\\\"'}"), char-braces (s!"open {'{'}"), nested interpolations,
   guillemets («...»), raw strings (r#"..."#), nested block comments (/- ... -/),
   and unclosed literal/comment detection.
2. Shadow-safe, compact-syntax section/namespace/mutual variable inheritance:
   catches compact `variable (h:False)`, prevents shadowed `(x : Nat) (hx : x > 5)` FPs,
   tracks cumulative `include`/`omit`, preserves `namespace`/`section` across `mutual ... end`,
   and flags verbatim `P -> P := id` tautologies without Prop-predicate false positives.
3. Affine Nat subtraction & zero-divisor guards: catches bare `n - 5`, `a - b`, `Nat.sub`,
   `Nat.mod`, `Fin.mod`, `% 0`, `Nat.div`, `Fin.div`, and `/ 0` while exempting provably
   safe shifts (`(n + 1) - 1`, `(k + 4) - 3`, `(a + b) - b`, and balanced local `if` guards
   including Boolean `==` / `!=` guards).
4. Exact discrete Integer/Nat DBM tightening (`x < y <-> x + 1 <= y` over Nat/Int),
   full-atom affine difference parsing (`n < k + 1` without substring FPs), and negated
   tautology/relation vacuity (`Not True`, `¬True`, `Empty`, `¬(x < y)`).
5. Recursive De Bruijn scope checker for nested binders inside type annotations
   (`fun (x : (fun (a : Nat) => #0)) => x`), sequential dependent binder telescopes,
   pre-bind `let`/`have` value expressions, and pattern-destructuring `let (a, b) := ...;`.
6. Iterative fixpoint DCE (`if False:`, `if True:`, `while False:`, post-return/raise/break/continue,
   backward pure-assignment liveness, non-bool algebraic identity folding `+ 0`, `- 0`, `* 1`),
   constant-sensitive AST kernel (`Const:<type>:<repr>` with optional centered log-IDF), exact
   Renyi Vendi `VS_1` & `qVS_2` (closing `sharpen_q=2.0` double-squaring), zero-call readiness gate,
   CLI entry point, and KURAL-3 strict 0 chr36 compliance.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter, deque
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

MODULE_VERSION = "3.1.2-hardened"


@dataclass(frozen=True)
class LeanDeclNodeV31:
    kind: str
    short_name: str
    fqn: str
    signature: str
    body: str
    start_line: int
    inherited_vars: Tuple[str, ...] = ()
    attributes: Tuple[str, ...] = ()
    is_unsafe: bool = False
    in_mutual: bool = False
    duplicate_of: Optional[str] = None

    @property
    def compass_kind(self) -> str:
        if self.kind in {"theorem", "lemma"}:
            return "theorem"
        if self.kind == "axiom":
            return "axiom"
        return "definition"


@dataclass(frozen=True)
class CompassEdgeV31:
    source: str
    target: str
    source_kind: str
    dep_site: str
    target_kind: str


@dataclass(frozen=True)
class Gate31Finding:
    rule_id: str
    severity: str
    decl_name: str
    line_no: int
    detail: str


@dataclass
class Gate31Report:
    passed: bool
    findings: List[Gate31Finding] = field(default_factory=list)
    review_cone_nodes: List[str] = field(default_factory=list)
    pruned_nodes: List[str] = field(default_factory=list)
    compass_edges: List[CompassEdgeV31] = field(default_factory=list)
    stats: Dict[str, Any] = field(default_factory=dict)

    def to_sarif(self, uri: str = "candidate.lean") -> Dict[str, Any]:
        """Emit KURAL-3 compliant (0 ASCII-36 bytes) SARIF v2.1.0 report."""
        rules_seen: Dict[str, Dict[str, Any]] = {}
        results: List[Dict[str, Any]] = []
        for f in self.findings:
            if f.rule_id not in rules_seen:
                rules_seen[f.rule_id] = {
                    "id": f.rule_id,
                    "shortDescription": {"text": f"ProofGate Gate 3.1 rule {f.rule_id}"},
                }
            fp_src = f"{uri}:{f.rule_id}:{f.decl_name}:{f.line_no}:{f.detail}"
            fp_hex = hashlib.sha256(fp_src.encode("utf-8")).hexdigest()[:24]
            results.append({
                "ruleId": f.rule_id,
                "level": f.severity,
                "message": {"text": f"[{f.decl_name}] {f.detail}"},
                "partialFingerprints": {"proofgateFindingHash/v1": fp_hex},
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": {"uri": uri},
                        "region": {"startLine": max(1, f.line_no)},
                    }
                }],
            })
        return {
            "version": "2.1.0",
            "properties": {
                "oasisSarifSchemaUri": "https://json.schemastore.org/sarif-2.1.0.json",
                "kural3ZeroChr36": True,
                "engineVersion": MODULE_VERSION,
            },
            "runs": [{
                "tool": {
                    "driver": {
                        "name": "ProofGate-G31-Hardened-Interp-IntDBM-RenyiVendi",
                        "version": MODULE_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": list(rules_seen.values()),
                    }
                },
                "results": results,
            }],
        }


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'»"


def _lex_lean_with_state_v31(src: str) -> Tuple[str, List[Tuple[str, int]]]:
    """Stack-exact Lean 4 lexer masking strings, char literals, raw strings, guillemets & comments."""
    out: List[str] = []
    i, n = 0, len(src)
    stack: List[Tuple[str, int]] = [("CODE", 0)]

    while i < n:
        mode, depth = stack[-1]
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if mode == "BLOCK_COMMENT":
            if ch == "/" and nxt == "-":
                stack[-1] = ("BLOCK_COMMENT", depth + 1)
                i += 2
                continue
            if ch == "-" and nxt == "/":
                if depth <= 1:
                    stack.pop()
                else:
                    stack[-1] = ("BLOCK_COMMENT", depth - 1)
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if mode in {"PLAIN_STR", "INTERP_STR"}:
            if ch == "\\" and i + 1 < n:
                out.append(" " + ("\n" if nxt == "\n" else " "))
                i += 2
                continue
            if mode == "INTERP_STR" and ch == "{":
                stack.append(("INTERP_CODE", 1))
                out.append("(")
                i += 1
                continue
            if ch == '"':
                stack.pop()
                out.append('"')
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            stack.append(("BLOCK_COMMENT", 1))
            i += 2
            continue
        if ch == "«":
            end_g = src.find("»", i + 1)
            if end_g != -1:
                out.append("«")
                for k in range(i + 1, end_g):
                    ck = src[k]
                    if ck == "\n":
                        out.append("\n")
                    elif ck in {'"', "'", "/", "-", "\\", "{", "}", "(", ")", "[", "]", ":"}:
                        out.append("_")
                    else:
                        out.append(ck)
                out.append("»")
                i = end_g + 1
                continue
        if ch == "r" and (i == 0 or not _is_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            hash_count = j - (i + 1)
            if hash_count >= 1 and j < n and src[j] == '"':
                closing = '"' + ("#" * hash_count)
                end_pos = src.find(closing, j + 1)
                if end_pos != -1:
                    out.append("r" + "#" * hash_count + '"')
                    for k in range(j + 1, end_pos):
                        out.append("\n" if src[k] == "\n" else " ")
                    out.append(closing)
                    i = end_pos + len(closing)
                    continue
        if ch == "'" and (i == 0 or not _is_ident_char(src[i - 1])):
            if i + 2 < n and src[i + 1] == "\\":
                j = i + 2
                if j < n and src[j] in "xu":
                    j += 1
                    while j < n and src[j] != "'" and src[j] != "\n":
                        j += 1
                else:
                    j = i + 3
                if j < n and src[j] == "'":
                    out.append("'" + " " * (j - i - 1) + "'")
                    i = j + 1
                    continue
            elif i + 2 < n and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append("' '")
                i += 3
                continue
        if ch == "!" and nxt == '"':
            stack.append(("INTERP_STR", 0))
            out.append('!"')
            i += 2
            continue
        if ch == '"':
            stack.append(("PLAIN_STR", 0))
            out.append('"')
            i += 1
            continue
        if mode == "INTERP_CODE":
            if ch == "{":
                stack[-1] = ("INTERP_CODE", depth + 1)
                out.append("{")
                i += 1
                continue
            if ch == "}":
                if depth <= 1:
                    stack.pop()
                    out.append(")")
                else:
                    stack[-1] = ("INTERP_CODE", depth - 1)
                    out.append("}")
                i += 1
                continue
        out.append(ch)
        i += 1

    return "".join(out), stack


def strip_lean_comments_and_mask_literals_v31(src: str) -> str:
    clean, _ = _lex_lean_with_state_v31(src)
    return clean


_LEAN_SEG = r"(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)"
_LEAN_NAME = rf"(?:{_LEAN_SEG}(?:\.{_LEAN_SEG})*)"

_DECL_HEADER_RE = re.compile(
    r"\A(?P<mods>(?:(?:@\[[^\]]*\]|noncomputable|private|protected|scoped|local|unsafe|partial)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+"
    rf"(?P<name>{_LEAN_NAME})(?P<rest>.*)\Z"
)
_STANDALONE_ATTR_RE = re.compile(r"\A(?:@\[[^\]]*\]\s*)+\Z")
_NAMESPACE_RE = re.compile(rf"\Anamespace\s+({_LEAN_NAME})(?:\s|\Z)")
_SECTION_RE = re.compile(rf"\Asection(?:\s+({_LEAN_NAME}))?(?:\s|\Z)")
_MUTUAL_RE = re.compile(r"\Amutual(?:\s|\Z)")
_END_RE = re.compile(rf"\Aend(?:\s+({_LEAN_NAME}))?(?:\s|\Z)")
_VARIABLE_RE = re.compile(r"\Avariable\s+(.*)\Z")
_INCLUDE_RE = re.compile(r"\Ainclude\s+(.*)\Z")
_OMIT_RE = re.compile(r"\Aomit\s+(.*)\Z")
_IDENT_RE = re.compile(rf"({_LEAN_NAME})")
_NON_DECL_BOUNDARY_RE = re.compile(
    r"\A(?:(?:import|open|namespace|end|section|mutual|variable|include|omit|universe|set_option)\b|#)"
)
_DIRECT_FALSE_ATOM_RE = re.compile(
    r"\A(?:False|Empty|PEmpty|Fact\s+False|(?:¬|Not\s+)\s*\(*\s*True\s*\)*|True\s*(?:->|→)\s*False)\Z"
)


def _split_lean_name(name: str) -> List[str]:
    return re.findall(_LEAN_SEG, name)


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        d = 0
        wraps_all = True
        for idx, ch in enumerate(s):
            if ch == "(":
                d += 1
            elif ch == ")":
                d -= 1
                if d == 0 and idx < len(s) - 1:
                    wraps_all = False
                    break
        if wraps_all and d == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _split_top_level_colon(inner: str) -> Optional[Tuple[str, str]]:
    d = 0
    for idx, ch in enumerate(inner):
        if ch in "([{":
            d += 1
        elif ch in ")]}":
            d = max(0, d - 1)
        elif d == 0 and ch == ":":
            if idx + 1 < len(inner) and inner[idx + 1] == "=":
                continue
            return inner[:idx].strip(), inner[idx + 1 :].strip()
    return None


def _extract_binder_var_names(binder_text: str) -> List[str]:
    names: List[str] = []
    i, n = 0, len(binder_text)
    while i < n:
        if binder_text[i] in "({[":
            open_c = binder_text[i]
            close_c = {"(": ")", "{": "}", "[": "]"}[open_c]
            d = 1
            j = i + 1
            while j < n and d > 0:
                if binder_text[j] == open_c:
                    d += 1
                elif binder_text[j] == close_c:
                    d -= 1
                j += 1
            inner = _strip_outer_parens(binder_text[i + 1 : j - 1].strip())
            sp = _split_top_level_colon(inner)
            if sp is not None:
                lhs, _ = sp
                names.extend(
                    tok for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", lhs)
                    if tok != "_"
                )
            i = j
        else:
            i += 1
    return names


def _split_binder_groups(binder_text: str) -> List[Tuple[str, Set[str], Set[str]]]:
    """Split `variable (x : Nat) (hx : x > 5)` or `(h:False)` into `(chunk, bound_names, rhs_idents)`."""
    groups: List[Tuple[str, Set[str], Set[str]]] = []
    i, n = 0, len(binder_text)
    while i < n:
        if binder_text[i] in "({[":
            open_c = binder_text[i]
            close_c = {"(": ")", "{": "}", "[": "]"}[open_c]
            d = 1
            j = i + 1
            while j < n and d > 0:
                if binder_text[j] == open_c:
                    d += 1
                elif binder_text[j] == close_c:
                    d -= 1
                j += 1
            chunk = binder_text[i:j]
            inner = binder_text[i + 1 : j - 1].strip()
            sp = _split_top_level_colon(inner)
            if sp is not None:
                lhs, rhs = sp
                bnames = {
                    tok for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", lhs)
                    if tok != "_"
                }
                rnames = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", rhs))
            else:
                bnames = set()
                rnames = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", inner))
            groups.append((chunk, bnames, rnames))
            i = j
        else:
            i += 1
    if not groups and binder_text.strip():
        sp = _split_top_level_colon(binder_text.strip())
        if sp is not None:
            lhs, rhs = sp
            bnames = {tok for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", lhs) if tok != "_"}
            rnames = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", rhs))
            groups.append((f"({binder_text.strip()})", bnames, rnames))
    return groups


def _is_vacuous_binder_chunk(bchunk: str) -> bool:
    s = bchunk.strip()
    if len(s) >= 2 and s[0] in "({[" and s[-1] in ")}]":
        inner = s[1:-1].strip()
    else:
        inner = s
    sp = _split_top_level_colon(inner)
    rhs = sp[1] if sp is not None else inner
    for atom in re.split(r"(?:/\\|∧)", rhs):
        a = _strip_outer_parens(atom.strip())
        if _DIRECT_FALSE_ATOM_RE.fullmatch(a):
            return True
        m_cc = _NUM_OP_NUM_RE.match(a)
        if m_cc and not _eval_const_rel(Fraction(m_cc.group(1)), m_cc.group(2), Fraction(m_cc.group(3))):
            return True
    return False


def parse_lean_project_decls_v31(
    src: str,
) -> Tuple[Dict[str, LeanDeclNodeV31], List[Gate31Finding]]:
    clean, end_stack = _lex_lean_with_state_v31(src)
    parse_findings: List[Gate31Finding] = []
    if len(end_stack) > 1:
        top_mode, _ = end_stack[-1]
        parse_findings.append(Gate31Finding(
            "LexerUnclosedLiteralGuard", "error", "<module>", max(1, len(src.splitlines())),
            f"Unclosed lexer state '{top_mode}' at end of module"
        ))

    lines = clean.splitlines()
    scope_stack: List[Tuple[str, Optional[str]]] = []
    var_frames: List[Tuple[List[Tuple[str, Set[str], Set[str]]], Set[str], Set[str]]] = [([], set(), set())]
    chunks: List[Tuple[int, List[str], List[str], List[str], List[Tuple[str, Set[str], Set[str]]], Set[str], bool]] = []
    cur_start = 0
    cur_lines: List[str] = []
    cur_attrs: List[str] = []
    cur_ns: List[str] = []
    cur_var_groups: List[Tuple[str, Set[str], Set[str]]] = []
    cur_included: Set[str] = set()
    cur_in_mutual = False
    pending_attrs: List[str] = []

    def _active_ns() -> List[str]:
        return [seg for skind, seg in scope_stack if skind == "namespace" and seg]

    def _in_mutual() -> bool:
        return any(skind == "mutual" for skind, _ in scope_stack)

    def _snapshot_vars() -> Tuple[List[Tuple[str, Set[str], Set[str]]], Set[str]]:
        inc_effective: Set[str] = set()
        groups_all: List[Tuple[str, Set[str], Set[str]]] = []
        for vlist, inc, omt in var_frames:
            groups_all.extend(vlist)
            inc_effective |= inc
            inc_effective -= omt
        return groups_all, inc_effective

    def _flush() -> None:
        nonlocal cur_lines, cur_attrs, cur_ns, cur_var_groups, cur_included, cur_in_mutual
        if cur_lines:
            chunks.append((cur_start, cur_lines, cur_attrs, cur_ns, cur_var_groups, cur_included, cur_in_mutual))
            cur_lines = []
            cur_attrs = []
            cur_ns = []
            cur_var_groups = []
            cur_included = set()
            cur_in_mutual = False

    for lineno, raw in enumerate(lines, start=1):
        st = raw.strip()
        if not st:
            continue
        if _STANDALONE_ATTR_RE.match(st):
            _flush()
            pending_attrs.extend(re.findall(r"@\[([^\]]*)\]", st))
            continue
        m_var = _VARIABLE_RE.match(st)
        if m_var:
            _flush()
            pending_attrs = []
            btext = m_var.group(1).strip()
            var_frames[-1][0].extend(_split_binder_groups(btext))
            continue
        m_inc = _INCLUDE_RE.match(st)
        if m_inc:
            _flush()
            pending_attrs = []
            for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", m_inc.group(1)):
                var_frames[-1][1].add(tok)
                var_frames[-1][2].discard(tok)
            continue
        m_omit = _OMIT_RE.match(st)
        if m_omit:
            _flush()
            pending_attrs = []
            for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", m_omit.group(1)):
                var_frames[-1][1].discard(tok)
                var_frames[-1][2].add(tok)
            continue
        m_ns = _NAMESPACE_RE.match(st)
        if m_ns:
            _flush()
            pending_attrs = []
            for seg in _split_lean_name(m_ns.group(1)):
                scope_stack.append(("namespace", seg))
                var_frames.append(([], set(), set()))
            continue
        m_sec = _SECTION_RE.match(st)
        if m_sec and (st == "section" or st.startswith("section ")):
            _flush()
            pending_attrs = []
            if m_sec.group(1):
                for seg in _split_lean_name(m_sec.group(1)):
                    scope_stack.append(("section", seg))
                    var_frames.append(([], set(), set()))
            else:
                scope_stack.append(("section", None))
                var_frames.append(([], set(), set()))
            continue
        if _MUTUAL_RE.match(st):
            _flush()
            pending_attrs = []
            scope_stack.append(("mutual", None))
            var_frames.append(([], set(), set()))
            continue
        m_end = _END_RE.match(st)
        if m_end and (st == "end" or st.startswith("end ")):
            _flush()
            pending_attrs = []
            if m_end.group(1):
                end_segs = _split_lean_name(m_end.group(1))
                for seg in reversed(end_segs):
                    if scope_stack and scope_stack[-1][1] == seg and scope_stack[-1][0] in {"namespace", "section"}:
                        scope_stack.pop()
                        if len(var_frames) > 1:
                            var_frames.pop()
                    else:
                        top = (scope_stack[-1][1] or scope_stack[-1][0]) if scope_stack else "<root>"
                        parse_findings.append(Gate31Finding(
                            "ScopeMismatchGuard", "error", seg, lineno,
                            f"Mismatched 'end {seg}' when top active scope is '{top}'"
                        ))
            elif scope_stack:
                scope_stack.pop()
                if len(var_frames) > 1:
                    var_frames.pop()
            else:
                parse_findings.append(Gate31Finding(
                    "ScopeMismatchGuard", "error", "<root>", lineno,
                    "Unmatched 'end' at root scope"
                ))
            continue
        if _DECL_HEADER_RE.match(st) or _NON_DECL_BOUNDARY_RE.match(st):
            _flush()
            if _DECL_HEADER_RE.match(st):
                cur_start = lineno
                cur_lines = [st]
                cur_attrs = pending_attrs[:]
                cur_ns = _active_ns()
                cur_var_groups, cur_included = _snapshot_vars()
                cur_in_mutual = _in_mutual()
                pending_attrs = []
            else:
                pending_attrs = []
        elif cur_lines:
            cur_lines.append(st)
    _flush()

    decls: Dict[str, LeanDeclNodeV31] = {}
    for start_line, clines, extra_attrs, ns_segs, var_groups, inc_set, in_mut in chunks:
        joined = " ".join(clines)
        m = _DECL_HEADER_RE.match(joined)
        if not m:
            continue
        mods = m.group("mods") or ""
        kind = m.group("kind")
        short_name = m.group("name")
        rest = m.group("rest")
        inline_attrs = re.findall(r"@\[([^\]]*)\]", mods)
        all_attrs = tuple(extra_attrs + inline_attrs)
        is_unsafe = bool(re.search(r"\bunsafe\b", mods))
        fqn = ".".join(ns_segs + [short_name]) if ns_segs else short_name

        depth, split_idx = 0, -1
        for idx in range(len(rest) - 1):
            c = rest[idx]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0 and rest[idx : idx + 2] == ":=":
                split_idx = idx
                break
        if split_idx == -1 and kind in {"structure", "inductive", "class", "instance"}:
            where_m = re.search(r"\bwhere\b", rest)
            if where_m:
                sig = " ".join(rest[:where_m.start()].split())
                body = " ".join(rest[where_m.end():].split())
            else:
                sig, body = " ".join(rest.split()), ""
        else:
            sig = " ".join((rest if split_idx == -1 else rest[:split_idx]).split())
            body = "" if split_idx == -1 else " ".join(rest[split_idx + 2 :].split())

        local_binders = set(_extract_binder_var_names(sig))
        referenced_tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", sig + " " + body))
        selected_idx: Set[int] = set()
        needed_vars: Set[str] = set()
        for idx_g, (bchunk, bnames, rnames) in enumerate(var_groups):
            explicitly_inc = bool(bnames & inc_set)
            used_in_decl = bool(bnames & referenced_tokens)
            is_vac = _is_vacuous_binder_chunk(bchunk)
            shadowed = bool((bnames | rnames) & local_binders) and not explicitly_inc
            if explicitly_inc or ((used_in_decl or is_vac) and not shadowed):
                selected_idx.add(idx_g)
                needed_vars |= rnames

        changed_dep = True
        while changed_dep:
            changed_dep = False
            for idx_g, (_, bnames, rnames) in enumerate(var_groups):
                if idx_g in selected_idx:
                    continue
                if (bnames & needed_vars) and not (bnames & local_binders):
                    selected_idx.add(idx_g)
                    needed_vars |= rnames
                    changed_dep = True

        inherited_list = [var_groups[idx_g][0] for idx_g in sorted(selected_idx)]

        dup_of: Optional[str] = None
        key = fqn
        if key in decls:
            dup_of = fqn
            key = f"{fqn}#L{start_line}"
        decls[key] = LeanDeclNodeV31(
            kind=kind, short_name=short_name, fqn=fqn, signature=sig, body=body,
            start_line=start_line, inherited_vars=tuple(inherited_list), attributes=all_attrs,
            is_unsafe=is_unsafe, in_mutual=in_mut, duplicate_of=dup_of,
        )
    return decls, parse_findings


def lean_compass_extract_v31(
    decls: Dict[str, LeanDeclNodeV31],
    target_theorems: Optional[List[str]] = None,
) -> Tuple[Set[str], Set[str], List[CompassEdgeV31]]:
    keys = set(decls.keys())
    short_to_keys: Dict[str, List[str]] = {}
    for k, node in decls.items():
        short_to_keys.setdefault(node.short_name, []).append(k)
        short_to_keys.setdefault(node.fqn, []).append(k)
    edges: List[CompassEdgeV31] = []
    adj: Dict[str, List[CompassEdgeV31]] = {k: [] for k in keys}
    for k, node in decls.items():
        type_targets: Set[str] = set()
        for tok in _IDENT_RE.findall(" ".join(node.inherited_vars) + " " + node.signature):
            for tgt in short_to_keys.get(tok, []):
                if tgt != k:
                    type_targets.add(tgt)
        val_targets: Set[str] = set()
        for tok in _IDENT_RE.findall(node.body):
            for tgt in short_to_keys.get(tok, []):
                if tgt != k and tgt not in type_targets:
                    val_targets.add(tgt)
        for tgt in sorted(type_targets):
            e = CompassEdgeV31(k, tgt, node.compass_kind, "type", decls[tgt].compass_kind)
            edges.append(e)
            adj[k].append(e)
        for tgt in sorted(val_targets):
            e = CompassEdgeV31(k, tgt, node.compass_kind, "value", decls[tgt].compass_kind)
            edges.append(e)
            adj[k].append(e)
    if target_theorems is not None:
        roots: List[str] = []
        for r in target_theorems:
            roots.extend(short_to_keys.get(r, [r] if r in decls else []))
    else:
        roots = [k for k, n in decls.items() if n.compass_kind == "theorem"]
    if not roots:
        roots = list(decls.keys())
    reachable: Set[str] = set()
    q: deque[str] = deque(r for r in roots if r in decls)
    while q:
        u = q.popleft()
        if u in reachable:
            continue
        reachable.add(u)
        for e in adj.get(u, []):
            if e.source_kind == "theorem" and e.dep_site == "value" and decls[e.target].compass_kind != "axiom":
                continue
            if e.target not in reachable:
                q.append(e.target)
    axioms = {k for k, n in decls.items() if n.compass_kind == "axiom"}
    dups = {k for k, n in decls.items() if n.duplicate_of is not None}
    review_cone = reachable | axioms | dups
    return review_cone, keys - review_cone, edges


def split_signature_hypotheses_and_conclusion_v31(
    sig: str, inherited_vars: Tuple[str, ...] = ()
) -> Tuple[str, str]:
    sp = _split_top_level_colon(sig)
    if sp is None:
        return " ".join(list(inherited_vars) + [sig]).strip(), ""
    hdr_lhs, concl = sp
    hyps = " ".join(list(inherited_vars) + [hdr_lhs]).strip()
    changed = True
    while changed:
        changed = False
        unwrapped = _strip_outer_parens(concl)
        if unwrapped != concl:
            concl = unwrapped
            changed = True
        m_q = re.match(r"\A(?:∀|forall\b)\s*", concl)
        if m_q:
            rest = concl[m_q.end():]
            d, comma_idx = 0, -1
            for idx, ch in enumerate(rest):
                if ch in "([{":
                    d += 1
                elif ch in ")]}":
                    d = max(0, d - 1)
                elif d == 0 and ch == ",":
                    comma_idx = idx
                    break
            if comma_idx != -1:
                q_binders = rest[:comma_idx].strip()
                if not (q_binders.startswith("(") or q_binders.startswith("{") or q_binders.startswith("[")):
                    q_binders = f"({q_binders})"
                hyps = (hyps + " " + q_binders).strip()
                concl = rest[comma_idx + 1 :].strip()
                changed = True
                continue
        parts, buf, d, i = [], [], 0, 0
        while i < len(concl):
            c = concl[i]
            if c in "([{":
                d += 1
                buf.append(c)
                i += 1
            elif c in ")]}":
                d = max(0, d - 1)
                buf.append(c)
                i += 1
            elif d == 0 and (concl[i : i + 2] == "->" or c == "→"):
                parts.append("".join(buf).strip())
                buf = []
                i += 2 if concl[i : i + 2] == "->" else 1
            else:
                buf.append(c)
                i += 1
        parts.append("".join(buf).strip())
        if len(parts) > 1:
            hyps = (hyps + " " + " ".join(f"({p})" for p in parts[:-1])).strip()
            concl = parts[-1]
            changed = True
    return hyps, concl


_NON_CONJ_CONNECTIVE_RE = re.compile(
    r"(?:\\/|∨|\bOr\b|¬|\bNot\b|->|→|<->|↔|\bIff\b|∀|∃|\bforall\b|\bexists\b)"
)

_Weight = Tuple[Fraction, int]
_NUM_PAT = r"(-?\d+(?:/\d+)?)"
_IDENT_PAT = r"([A-Za-z_][A-Za-z0-9_']*)"
_OP_PAT = r"(<=|>=|==|!=|≠|≤|≥|<|>|=)"
_NUM_OP_NUM_RE = re.compile(rf"\A(?<![A-Za-z0-9_'/]){_NUM_PAT}\s*{_OP_PAT}\s*{_NUM_PAT}\Z")
_NEG_ATOM_RE = re.compile(r"\A(?:¬|Not\b)\s*(.+)\Z")
_NEGATE_OP = {
    "<": ">=", ">=": "<", "≥": "<",
    "<=": ">", "≤": ">", ">": "<=",
    "=": "!=", "==": "!=", "!=": "=", "≠": "=",
}
_TYPE_NAMES = {"Nat", "Int", "Real", "Rat", "Prop", "Type", "Sort", "Bool", "String", "Unit"}
_ZERO_NODE = "__ZERO__"


def _extract_conjunctive_clauses_v31(hyps_text: str) -> List[str]:
    clauses: List[str] = []
    i, n = 0, len(hyps_text)
    while i < n:
        if hyps_text[i] in "({[":
            open_c = hyps_text[i]
            close_c = {"(": ")", "{": "}", "[": "]"}[open_c]
            d, j = 1, i + 1
            while j < n and d > 0:
                if hyps_text[j] == open_c:
                    d += 1
                elif hyps_text[j] == close_c:
                    d -= 1
                j += 1
            inner = _strip_outer_parens(hyps_text[i + 1 : j - 1].strip())
            sp = _split_top_level_colon(inner)
            cand = sp[1] if sp is not None else inner
            for atom in re.split(r"(?:/\\|∧)", cand):
                a = _strip_outer_parens(atom.strip())
                if not a:
                    continue
                if _DIRECT_FALSE_ATOM_RE.fullmatch(a):
                    clauses.append("False")
                    continue
                m_neg = _NEG_ATOM_RE.match(a)
                if m_neg:
                    neg_inner = _strip_outer_parens(m_neg.group(1).strip())
                    if neg_inner == "True":
                        clauses.append("False")
                        continue
                    parsed_rel = _parse_full_affine_rel_atom(neg_inner)
                    if parsed_rel is not None:
                        u_s, c_u, op_s, v_s, c_v = parsed_rel
                        neg_op = _NEGATE_OP.get(op_s)
                        if neg_op is not None:
                            lhs_txt = f"{c_u}" if u_s == _ZERO_NODE else (f"{u_s} + {c_u}" if c_u >= 0 else f"{u_s} - {-c_u}")
                            rhs_txt = f"{c_v}" if v_s == _ZERO_NODE else (f"{v_s} + {c_v}" if c_v >= 0 else f"{v_s} - {-c_v}")
                            clauses.append(f"{lhs_txt} {neg_op} {rhs_txt}")
                    continue
                if not _NON_CONJ_CONNECTIVE_RE.search(a):
                    clauses.append(a)
            i = j
        else:
            i += 1
    return clauses


def _parse_single_affine_side(expr: str) -> Optional[Tuple[str, Fraction]]:
    """Parse an exact affine single-variable side (`x`, `x + 3`, `3 + x`, `x - 2`, `-5`, `3/2`)."""
    s = _strip_outer_parens(expr.strip())
    if not s:
        return None
    m_num = re.fullmatch(_NUM_PAT, s)
    if m_num:
        return (_ZERO_NODE, Fraction(m_num.group(1)))
    m_id = re.fullmatch(_IDENT_PAT, s)
    if m_id:
        nm = m_id.group(1)
        if nm in _TYPE_NAMES:
            return None
        return (nm, Fraction(0))
    m_vc = re.fullmatch(rf"{_IDENT_PAT}\s*([+-])\s*{_NUM_PAT}", s)
    if m_vc:
        nm, sgn, num_s = m_vc.group(1), m_vc.group(2), m_vc.group(3)
        if nm in _TYPE_NAMES:
            return None
        c = Fraction(num_s) * (1 if sgn == "+" else -1)
        return (nm, c)
    m_cv = re.fullmatch(rf"{_NUM_PAT}\s*\+\s*{_IDENT_PAT}", s)
    if m_cv:
        num_s, nm = m_cv.group(1), m_cv.group(2)
        if nm in _TYPE_NAMES:
            return None
        return (nm, Fraction(num_s))
    return None


def _parse_full_affine_rel_atom(clause: str) -> Optional[Tuple[str, Fraction, str, str, Fraction]]:
    """Parse a full relational atom `lhs op rhs` without substring matching errors."""
    s = _strip_outer_parens(clause.strip())
    m = re.match(r"\A(.+?)\s*(<=|>=|==|!=|≠|≤|≥|<|>|=)\s*(.+)\Z", s)
    if not m:
        return None
    lhs_s, op_s, rhs_s = m.group(1).strip(), m.group(2), m.group(3).strip()
    if re.search(_OP_PAT, lhs_s) or re.search(_OP_PAT, rhs_s):
        return None
    lhs_p = _parse_single_affine_side(lhs_s)
    rhs_p = _parse_single_affine_side(rhs_s)
    if lhs_p is None or rhs_p is None:
        return None
    return (lhs_p[0], lhs_p[1], op_s, rhs_p[0], rhs_p[1])


def _w_add(a: _Weight, b: _Weight) -> _Weight:
    return (a[0] + b[0], a[1] + b[1])


def _w_lt(a: _Weight, b: _Weight) -> bool:
    return a[0] < b[0] or (a[0] == b[0] and a[1] < b[1])


def _w_is_neg(a: _Weight) -> bool:
    return a[0] < 0 or (a[0] == 0 and a[1] < 0)


def _eval_const_rel(a: Fraction, op: str, b: Fraction) -> bool:
    if op in {"=", "=="}:
        return a == b
    if op in {"!=", "≠"}:
        return a != b
    if op == "<":
        return a < b
    if op == ">":
        return a > b
    if op in {"<=", "≤"}:
        return a <= b
    if op in {">=", "≥"}:
        return a >= b
    return True


@dataclass
class DbmSolverResultV31:
    satisfiable: bool
    conflicts: List[Tuple[str, str]]
    nonzero_vars: Set[str]
    positive_vars: Set[str]
    le_pairs: Set[Tuple[str, str]]
    lt_pairs: Set[Tuple[str, str]]
    neq_pairs: Set[Tuple[str, str]]
    lower_bounds: Dict[str, Tuple[Fraction, bool]]
    has_false_hyp: bool = False


def solve_hypothesis_dbm_v31(
    hyps_text: str,
    nat_vars: Optional[Set[str]] = None,
    int_vars: Optional[Set[str]] = None,
    extra_clauses: Optional[Sequence[str]] = None,
) -> DbmSolverResultV31:
    clauses = _extract_conjunctive_clauses_v31(hyps_text)
    if extra_clauses:
        clauses.extend(extra_clauses)
    nodes: Set[str] = {_ZERO_NODE}
    edges: List[Tuple[str, str, _Weight]] = []
    neq_zero: Set[str] = set()
    neq_pairs_raw: List[Tuple[str, str]] = []
    neq_consts: List[Tuple[str, Fraction]] = []
    const_conflicts: List[Tuple[str, str]] = []
    has_false_hyp = any(c == "False" for c in clauses)
    discrete_vars: Set[str] = set(nat_vars or set()) | set(int_vars or set()) | {_ZERO_NODE}

    def _add_diff(u: str, v: str, c: Fraction, strict: bool) -> None:
        nodes.add(u)
        nodes.add(v)
        if u in discrete_vars and v in discrete_vars:
            if strict:
                tight_c = (c - Fraction(1)) if c.denominator == 1 else Fraction(math.ceil(c) - 1)
                edges.append((v, u, (tight_c, 0)))
            else:
                tight_c = c if c.denominator == 1 else Fraction(math.floor(c))
                edges.append((v, u, (tight_c, 0)))
        else:
            edges.append((v, u, (c, -1 if strict else 0)))

    if nat_vars:
        for nv in nat_vars:
            _add_diff(_ZERO_NODE, nv, Fraction(0), strict=False)

    def _apply_rel(u: str, c_u: Fraction, op: str, v: str, c_v: Fraction, raw_clause: str) -> None:
        if u == _ZERO_NODE and v == _ZERO_NODE:
            if not _eval_const_rel(c_u, op, c_v):
                const_conflicts.append(("const_rel", f"Constant contradiction '{raw_clause}'"))
            return
        if u == v:
            if not _eval_const_rel(c_u, op, c_v):
                const_conflicts.append((u, f"Self-relational contradiction '{raw_clause}'"))
            return
        diff_c = c_v - c_u
        if op in {"<=", "≤"}:
            _add_diff(u, v, diff_c, False)
        elif op == "<":
            _add_diff(u, v, diff_c, True)
        elif op in {">=", "≥"}:
            _add_diff(v, u, -diff_c, False)
        elif op == ">":
            _add_diff(v, u, -diff_c, True)
        elif op in {"=", "=="}:
            _add_diff(u, v, diff_c, False)
            _add_diff(v, u, -diff_c, False)
        elif op in {"!=", "≠"}:
            if v == _ZERO_NODE:
                if diff_c == 0:
                    neq_zero.add(u)
                neq_consts.append((u, diff_c))
            elif u == _ZERO_NODE:
                if diff_c == 0:
                    neq_zero.add(v)
                neq_consts.append((v, -diff_c))
            elif diff_c == 0:
                neq_pairs_raw.append((u, v))

    for clause in clauses:
        st_c = clause.strip()
        if st_c == "False":
            continue
        parsed = _parse_full_affine_rel_atom(st_c)
        if parsed is not None:
            u, c_u, op, v, c_v = parsed
            _apply_rel(u, c_u, op, v, c_v, st_c)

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
                "relational_cycle" if nm == _ZERO_NODE else nm,
                f"DBM negative cycle weight=({dii[0]}, eps*{dii[1]})",
            ))
    z_idx = idx_map[_ZERO_NODE]
    for var, c in neq_consts:
        if var in idx_map:
            vi = idx_map[var]
            hi, lo = dist[z_idx][vi], dist[vi][z_idx]
            if hi is not None and lo is not None and hi[0] == c and lo[0] == -c and hi[1] == 0 and lo[1] == 0:
                conflicts.append((var, f"forced equality {var} = {c} contradicts != {c}"))
    for v1, v2 in neq_pairs_raw:
        if v1 in idx_map and v2 in idx_map:
            i1, i2 = idx_map[v1], idx_map[v2]
            if dist[i2][i1] == (Fraction(0), 0) and dist[i1][i2] == (Fraction(0), 0):
                conflicts.append((f"{v1},{v2}", f"forced equality {v1} = {v2} contradicts !="))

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
    for v1, v2 in neq_pairs_raw:
        neq_pairs.add((v1, v2))
        neq_pairs.add((v2, v1))
    for a_nm, ia in idx_map.items():
        if a_nm == _ZERO_NODE:
            continue
        for b_nm, ib in idx_map.items():
            if b_nm == _ZERO_NODE or a_nm == b_nm:
                continue
            dab = dist[ia][ib]
            if dab is not None and (dab[0] < 0 or (dab[0] == 0 and dab[1] <= 0)):
                le_pairs.add((b_nm, a_nm))
            if dab is not None and (dab[0] < 0 or (dab[0] == 0 and dab[1] < 0)):
                lt_pairs.add((b_nm, a_nm))
                neq_pairs.add((a_nm, b_nm))
                neq_pairs.add((b_nm, a_nm))
    return DbmSolverResultV31(
        satisfiable=len(conflicts) == 0 and not has_false_hyp,
        conflicts=conflicts,
        nonzero_vars=nonzero_vars,
        positive_vars=positive_vars,
        le_pairs=le_pairs,
        lt_pairs=lt_pairs,
        neq_pairs=neq_pairs,
        lower_bounds=lower_bounds,
        has_false_hyp=has_false_hyp,
    )


_TYPED_BINDER_RE = re.compile(
    r"[\(\{\[]\s*([A-Za-z_][A-Za-z0-9_'\s]*)\s*:\s*([A-Za-z_][A-Za-z0-9_']*|[ℕℤℚℝ])\b"
)


def _extract_var_numeric_sorts(inherited_vars: Tuple[str, ...], local_text: str) -> Tuple[Set[str], Set[str]]:
    """Extract Nat and Int variable sets, allowing local binders to override inherited types."""
    var_sort: Dict[str, str] = {}
    for chunk in inherited_vars:
        for m in _TYPED_BINDER_RE.finditer(chunk):
            ty = m.group(2)
            for tok in m.group(1).split():
                if tok and tok != "_":
                    var_sort[tok] = ty
    for m in _TYPED_BINDER_RE.finditer(local_text):
        ty = m.group(2)
        for tok in m.group(1).split():
            if tok and tok != "_":
                var_sort[tok] = ty
    nat_vars = {v for v, ty in var_sort.items() if ty in {"Nat", "ℕ"}}
    int_vars = {v for v, ty in var_sort.items() if ty in {"Int", "ℤ"}}
    return nat_vars, int_vars


_DB_TOK_RE = re.compile(
    r"(?P<open>[\(\[\{⟨])|(?P<close>[\)\]\}⟩])|"
    r"(?P<kw>\b(?:fun|forall|exists|let|have|in)\b|[λ∀∃])|"
    r"(?P<semi>;)|(?P<arrow>=>|,|:=|:)|"
    r"(?P<db>(?<![A-Za-z0-9_])#\d+\b)|(?P<ident>\b[A-Za-z_][A-Za-z0-9_']*\b)"
)


def check_lexical_debruijn_scope_v31(body_or_concl: str, header_binders: int = 0) -> List[Tuple[int, int]]:
    """Recursive De Bruijn scope checker supporting nested binders in type annotations & destructuring let."""
    tokens = list(_DB_TOK_RE.finditer(body_or_concl))
    frame_stack: List[int] = [header_binders]
    pending_let_stack: List[int] = [0]
    violations: List[Tuple[int, int]] = []
    i, n = 0, len(tokens)
    while i < n:
        t = tokens[i]
        kind, val = t.lastgroup, t.group(0)
        if kind == "open":
            frame_stack.append(0)
            pending_let_stack.append(0)
            i += 1
        elif kind == "close":
            if len(frame_stack) > 1:
                frame_stack.pop()
                pending_let_stack.pop()
            i += 1
        elif kind == "semi" or (kind == "kw" and val == "in"):
            if pending_let_stack[-1] > 0:
                frame_stack[-1] += pending_let_stack[-1]
                pending_let_stack[-1] = 0
            i += 1
        elif kind == "kw":
            if val in {"let", "have"}:
                j = i + 1
                if j < n and tokens[j].lastgroup == "ident":
                    if tokens[j].group(0) != "_":
                        pending_let_stack[-1] += 1
                    j += 1
                elif j < n and tokens[j].lastgroup == "open":
                    d_pat, pat_ids = 1, 0
                    j += 1
                    while j < n and d_pat > 0:
                        if tokens[j].lastgroup == "open":
                            d_pat += 1
                        elif tokens[j].lastgroup == "close":
                            d_pat -= 1
                        elif tokens[j].lastgroup == "ident" and tokens[j].group(0) != "_":
                            pat_ids += 1
                        j += 1
                    pending_let_stack[-1] += pat_ids
                type_start = tokens[j].start() if j < n else len(body_or_concl)
                k = j
                d_ty = 0
                while k < n:
                    if tokens[k].lastgroup == "open":
                        d_ty += 1
                    elif tokens[k].lastgroup == "close":
                        d_ty = max(0, d_ty - 1)
                    elif d_ty == 0 and (tokens[k].group(0) == ":=" or tokens[k].lastgroup == "semi" or tokens[k].group(0) == "in"):
                        break
                    k += 1
                type_end = tokens[k].start() if k < n else len(body_or_concl)
                if type_end > type_start:
                    violations.extend(
                        check_lexical_debruijn_scope_v31(body_or_concl[type_start:type_end], header_binders=sum(frame_stack))
                    )
                if k < n and tokens[k].group(0) == ":=":
                    k += 1
                i = k
                continue

            j = i + 1
            bound_here = 0
            while j < n:
                lk, lv = tokens[j].lastgroup, tokens[j].group(0)
                if lv in {"=>", ","}:
                    j += 1
                    break
                if lk == "open":
                    d, scan = 1, j + 1
                    while scan < n and d > 0:
                        if tokens[scan].lastgroup == "open":
                            d += 1
                        elif tokens[scan].lastgroup == "close":
                            d -= 1
                        scan += 1
                    inner_end = tokens[scan - 1].start() if scan - 1 < n and d == 0 else len(body_or_concl)
                    inner_text = body_or_concl[tokens[j].end() : inner_end]
                    sp = _split_top_level_colon(inner_text)
                    if sp is not None:
                        lhs_s, rhs_type = sp
                        lhs_ids = [
                            tok for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", lhs_s)
                            if tok != "_"
                        ]
                        violations.extend(
                            check_lexical_debruijn_scope_v31(rhs_type, header_binders=sum(frame_stack) + bound_here)
                        )
                        bound_here += len(lhs_ids)
                    else:
                        violations.extend(
                            check_lexical_debruijn_scope_v31(inner_text, header_binders=sum(frame_stack) + bound_here)
                        )
                    j = scan
                    continue
                if lk == "ident":
                    if lv != "_":
                        bound_here += 1
                elif lv == ":":
                    t_start = tokens[j].end()
                    j += 1
                    d_t = 0
                    while j < n:
                        if tokens[j].lastgroup == "open":
                            d_t += 1
                        elif tokens[j].lastgroup == "close":
                            d_t = max(0, d_t - 1)
                        elif d_t == 0 and tokens[j].group(0) in {"=>", ","}:
                            break
                        j += 1
                    t_end = tokens[j].start() if j < n else len(body_or_concl)
                    violations.extend(
                        check_lexical_debruijn_scope_v31(body_or_concl[t_start:t_end], header_binders=sum(frame_stack))
                    )
                    if j < n:
                        j += 1
                    break
                j += 1
            frame_stack[-1] += bound_here
            i = j
        elif kind == "db":
            db_idx = int(val[1:])
            ad = sum(frame_stack)
            if db_idx >= ad:
                violations.append((db_idx, ad))
            i += 1
        else:
            i += 1
    return violations


def _extract_balanced_after(text: str, start_idx: int) -> Optional[Tuple[str, int]]:
    n, i = len(text), start_idx
    while i < n and text[i].isspace():
        i += 1
    if i >= n:
        return None
    if text[i] == "(":
        d, j = 1, i + 1
        while j < n and d > 0:
            if text[j] == "(":
                d += 1
            elif text[j] == ")":
                d -= 1
            j += 1
        return (text[i + 1 : j - 1].strip(), j) if d == 0 else None
    m = re.match(r"(-?[A-Za-z0-9_'.]+)", text[i:])
    return (m.group(1), i + m.end()) if m else None


def _expr_is_provably_positive(expr: str, dbm: DbmSolverResultV31) -> bool:
    e = _strip_outer_parens(expr)
    if re.fullmatch(r"[1-9]\d*(?:/[1-9]\d*)?", e) or e in dbm.positive_vars:
        return True
    m_diff = re.fullmatch(rf"{_IDENT_PAT}\s*-\s*{_IDENT_PAT}", e)
    if m_diff:
        return (m_diff.group(2), m_diff.group(1)) in dbm.lt_pairs
    m_add = re.fullmatch(rf"{_IDENT_PAT}\s*\+\s*([1-9]\d*)", e)
    if m_add and m_add.group(1) in dbm.lower_bounds and dbm.lower_bounds[m_add.group(1)][0] >= 0:
        return True
    m_add_l = re.fullmatch(rf"([1-9]\d*)\s*\+\s*{_IDENT_PAT}", e)
    if m_add_l and m_add_l.group(2) in dbm.lower_bounds and dbm.lower_bounds[m_add_l.group(2)][0] >= 0:
        return True
    return False


def _expr_is_provably_nonzero(expr: str, dbm: DbmSolverResultV31) -> bool:
    e = _strip_outer_parens(expr)
    if e in {"0", "0.0", "-0"}:
        return False
    if re.fullmatch(r"-?[1-9]\d*(?:/[1-9]\d*)?", e) or e in dbm.nonzero_vars:
        return True
    m_diff = re.fullmatch(rf"{_IDENT_PAT}\s*-\s*{_IDENT_PAT}", e)
    if m_diff:
        return False if m_diff.group(1) == m_diff.group(2) else (m_diff.group(1), m_diff.group(2)) in dbm.neq_pairs
    return _expr_is_provably_positive(e, dbm)


def _decompose_nat_sum(expr: str) -> Optional[Tuple[Counter, int]]:
    """Decompose a pure additive Nat expression `a + b + 3` into `(var_counts, const_sum)`."""
    e = _strip_outer_parens(expr.strip())
    if not e:
        return None
    parts: List[str] = []
    buf: List[str] = []
    d = 0
    for ch in e:
        if ch in "([{":
            d += 1
            buf.append(ch)
        elif ch in ")]}":
            d = max(0, d - 1)
            buf.append(ch)
        elif d == 0 and ch == "+":
            parts.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
    parts.append("".join(buf).strip())
    vc: Counter = Counter()
    csum = 0
    for p in parts:
        ps = _strip_outer_parens(p)
        if re.fullmatch(r"\d+", ps):
            csum += int(ps)
        elif re.fullmatch(_IDENT_PAT, ps) and ps not in _TYPE_NAMES:
            vc[ps] += 1
        elif "+" in ps:
            sub = _decompose_nat_sum(ps)
            if sub is None:
                return None
            vc.update(sub[0])
            csum += sub[1]
        else:
            return None
    return vc, csum


def _nat_lhs_ge_rhs(lhs_expr: str, rhs_expr: str, nat_vars: Set[str], dbm: DbmSolverResultV31) -> bool:
    """Prove whether `lhs_expr - rhs_expr` on Nat is guaranteed non-underflowing (`lhs >= rhs`)."""
    ac = _strip_outer_parens(lhs_expr)
    bc = _strip_outer_parens(rhs_expr)
    if bc == "0" or ac == bc:
        return True

    def _var_lb(vn: str) -> Optional[Fraction]:
        if vn in dbm.lower_bounds:
            lb, strict = dbm.lower_bounds[vn]
            return (lb + 1 if strict and lb.denominator == 1 else lb)
        if vn in nat_vars:
            return Fraction(0)
        return None

    lhs_dec = _decompose_nat_sum(ac)
    rhs_dec = _decompose_nat_sum(bc)
    if lhs_dec is not None and rhs_dec is not None:
        l_vars, l_c = Counter(lhs_dec[0]), lhs_dec[1]
        r_vars, r_c = Counter(rhs_dec[0]), rhs_dec[1]
        common = list((l_vars & r_vars).elements())
        for cv in common:
            vlb_c = _var_lb(cv)
            if vlb_c is not None and vlb_c >= 0:
                l_vars[cv] -= 1
                r_vars[cv] -= 1
                if l_vars[cv] == 0:
                    del l_vars[cv]
                if r_vars[cv] == 0:
                    del r_vars[cv]
        if len(r_vars) == 0:
            lb_total = Fraction(l_c)
            for v_nm, mult in l_vars.items():
                vlb = _var_lb(v_nm)
                if vlb is None:
                    return False
                lb_total += vlb * mult
            return lb_total >= Fraction(r_c)
        if sum(r_vars.values()) == 1:
            w_nm = next(iter(r_vars.keys()))
            for v_nm in list(l_vars.keys()):
                if (w_nm, v_nm) in dbm.le_pairs:
                    rem_lb = Fraction(l_c)
                    rem_vars = Counter(l_vars)
                    rem_vars[v_nm] -= 1
                    for u_nm, mult in rem_vars.items():
                        if mult <= 0:
                            continue
                        ulb = _var_lb(u_nm)
                        if ulb is None:
                            return False
                        rem_lb += ulb * mult
                    if (w_nm, v_nm) in dbm.lt_pairs and w_nm in nat_vars and v_nm in nat_vars:
                        rem_lb += Fraction(1)
                    if rem_lb >= Fraction(r_c):
                        return True
    return (bc, ac) in dbm.le_pairs


def _local_if_guard_clauses_at_pos(scope_text: str, pos: int) -> List[str]:
    """Extract balanced `if <cond> then <then_e> else <else_e>` guard clauses covering `pos`."""
    extra: List[str] = []
    for m_if in re.finditer(r"\bif\s+", scope_text):
        if m_if.start() > pos:
            break
        idx = m_if.end()
        n = len(scope_text)
        d = 0
        then_kw: Optional[Tuple[int, int]] = None
        else_kw: Optional[Tuple[int, int]] = None
        end_pos = n
        while idx < n:
            ch = scope_text[idx]
            if ch in "([{":
                d += 1
                idx += 1
                continue
            if ch in ")]}":
                if d == 0:
                    end_pos = idx
                    break
                d -= 1
                idx += 1
                continue
            if d == 0:
                m_th = re.match(r"\bthen\b", scope_text[idx:])
                if m_th and then_kw is None:
                    then_kw = (idx, idx + m_th.end())
                    idx += m_th.end()
                    continue
                m_el = re.match(r"\belse\b", scope_text[idx:])
                if m_el and then_kw is not None and else_kw is None:
                    else_kw = (idx, idx + m_el.end())
                    idx += m_el.end()
                    continue
            idx += 1
        if then_kw is None or else_kw is None or pos >= end_pos:
            continue
        raw_cond = scope_text[m_if.end() : then_kw[0]].strip()
        sp = _split_top_level_colon(raw_cond)
        cond_s = _strip_outer_parens(sp[1] if sp is not None else raw_cond)
        if then_kw[1] <= pos < else_kw[0]:
            extra.extend(_extract_conjunctive_clauses_v31(f"({cond_s})"))
        elif else_kw[1] <= pos < end_pos:
            extra.extend(_extract_conjunctive_clauses_v31(f"(¬ ({cond_s}))"))
    return extra


def _strip_leading_foralls(prop_text: str) -> str:
    s = _strip_outer_parens(prop_text.strip())
    while True:
        m_q = re.match(r"\A(?:∀|forall\b)\s*", s)
        if not m_q:
            break
        rest = s[m_q.end():]
        d, comma_idx = 0, -1
        for idx, ch in enumerate(rest):
            if ch in "([{":
                d += 1
            elif ch in ")]}":
                d = max(0, d - 1)
            elif d == 0 and ch == ",":
                comma_idx = idx
                break
        if comma_idx == -1:
            break
        s = _strip_outer_parens(rest[comma_idx + 1 :].strip())
    return " ".join(s.split())


def _extract_hypothesis_propositions(hyps_text: str) -> Set[str]:
    props: Set[str] = set()
    i, n = 0, len(hyps_text)
    while i < n:
        if hyps_text[i] in "({[":
            open_c = hyps_text[i]
            close_c = {"(": ")", "{": "}", "[": "]"}[open_c]
            d, j = 1, i + 1
            while j < n and d > 0:
                if hyps_text[j] == open_c:
                    d += 1
                elif hyps_text[j] == close_c:
                    d -= 1
                j += 1
            inner = _strip_outer_parens(hyps_text[i + 1 : j - 1].strip())
            sp = _split_top_level_colon(inner)
            cand = sp[1] if sp is not None else inner
            norm = " ".join(_strip_outer_parens(cand).split())
            if norm and norm not in _TYPE_NAMES:
                props.add(norm)
                props.add(_strip_leading_foralls(norm))
            i = j
        else:
            i += 1
    return props


class ProofGateG31HardenedAuditor:
    def audit(self, lean_code: str, target_theorems: Optional[List[str]] = None) -> Gate31Report:
        decls, parse_findings = parse_lean_project_decls_v31(lean_code)
        review_cone, pruned, edges = lean_compass_extract_v31(decls, target_theorems=target_theorems)
        findings: List[Gate31Finding] = list(parse_findings)

        for key in sorted(review_cone):
            node = decls[key]
            scope_text = node.signature if node.compass_kind == "theorem" else f"{node.signature} := {node.body}"
            hyps_text, concl_text = split_signature_hypotheses_and_conclusion_v31(node.signature, node.inherited_vars)
            local_only_hyps, _ = split_signature_hypotheses_and_conclusion_v31(node.signature, ())
            nat_vars, int_vars = _extract_var_numeric_sorts(node.inherited_vars, local_only_hyps + " " + node.signature)
            base_dbm = solve_hypothesis_dbm_v31(hyps_text, nat_vars=nat_vars, int_vars=int_vars)

            def _dbm_at(pos: int) -> DbmSolverResultV31:
                extra = _local_if_guard_clauses_at_pos(scope_text, pos)
                if not extra:
                    return base_dbm
                return solve_hypothesis_dbm_v31(hyps_text, nat_vars=nat_vars, int_vars=int_vars, extra_clauses=extra)

            if node.duplicate_of is not None:
                findings.append(Gate31Finding("DuplicateDeclFqnGuard", "error", node.fqn, node.start_line, f"Duplicate FQN '{node.fqn}'"))
            if node.compass_kind == "axiom":
                findings.append(Gate31Finding("FabricatedAxiomGuard", "error", node.fqn, node.start_line, f"Project-local axiom '{node.fqn}'"))
            if node.is_unsafe:
                findings.append(Gate31Finding("UnsafeDeclGuard", "error", node.fqn, node.start_line, f"Unsafe decl '{node.fqn}'"))
            if node.body and re.search(r"\b(?:sorry|admit)\b", node.body):
                findings.append(Gate31Finding("SorryBodyGuard", "error", node.fqn, node.start_line, f"sorry/admit in '{node.fqn}'"))
            if node.compass_kind == "theorem" and re.fullmatch(r"True(?:\s*(?:/\\|∧)\s*True)*", _strip_outer_parens(concl_text)):
                findings.append(Gate31Finding("VacuousGoalGuard", "error", node.fqn, node.start_line, "Trivially True conclusion"))
            if node.compass_kind == "theorem":
                norm_concl = " ".join(_strip_outer_parens(concl_text).split())
                body_norm = _strip_outer_parens(node.body.strip())
                if norm_concl and norm_concl in _extract_hypothesis_propositions(hyps_text):
                    if re.fullmatch(r"(?:id(?:\s+[A-Za-z_][A-Za-z0-9_']*)?|[A-Za-z_][A-Za-z0-9_']*|fun\s+([A-Za-z_][A-Za-z0-9_']*)\s*=>\s*\1|by\s+(?:assumption|trivial|exact\s+(?:id\s+)?[A-Za-z_][A-Za-z0-9_']*))", body_norm):
                        findings.append(Gate31Finding("Paper2LeanTautologyGuard", "error", node.fqn, node.start_line, "Hypothesis-to-conclusion identity tautology"))
            if base_dbm.has_false_hyp:
                findings.append(Gate31Finding("VacuousHypothesisGuard", "error", node.fqn, node.start_line, "Explicit False/Empty/Not-True hypothesis"))
            for var, reason in base_dbm.conflicts:
                findings.append(Gate31Finding("BidirectionalDbmGuard", "error", node.fqn, node.start_line, f"Conflict on '{var}': {reason}"))

            for m in re.finditer(r"\bReal\.log\b", scope_text):
                ex = _extract_balanced_after(scope_text, m.end())
                if ex and not _expr_is_provably_positive(ex[0], _dbm_at(m.start())):
                    findings.append(Gate31Finding("LogNonPosGuard", "error", node.fqn, node.start_line, f"Unguarded Real.log({ex[0]})"))

            for m in re.finditer(r"(?<![/<>!=])/(?![/\\=])", scope_text):
                ex = _extract_balanced_after(scope_text, m.end())
                if ex and ex[0] not in _TYPE_NAMES and not _expr_is_provably_nonzero(ex[0], _dbm_at(m.start())):
                    findings.append(Gate31Finding("DivByZeroGuard", "error", node.fqn, node.start_line, f"Unguarded div by '{ex[0]}'"))

            for m in re.finditer(r"\b(?:Nat|Fin|Int)\.(?:div|ediv|tdiv|fdiv)\b", scope_text):
                a1 = _extract_balanced_after(scope_text, m.end())
                a2 = _extract_balanced_after(scope_text, a1[1]) if a1 else None
                if a2 and not _expr_is_provably_nonzero(a2[0], _dbm_at(m.start())):
                    findings.append(Gate31Finding("DivByZeroGuard", "error", node.fqn, node.start_line, f"Unguarded div call by '{a2[0]}'"))

            for m in re.finditer(r"\b(?:Nat|Fin|Int)\.(?:mod|emod|tmod|fmod)\b", scope_text):
                a1 = _extract_balanced_after(scope_text, m.end())
                a2 = _extract_balanced_after(scope_text, a1[1]) if a1 else None
                if a2 and not _expr_is_provably_nonzero(a2[0], _dbm_at(m.start())):
                    findings.append(Gate31Finding("ModByZeroGuard", "error", node.fqn, node.start_line, f"Unguarded mod call by '{a2[0]}'"))

            for m in re.finditer(r"(?<![A-Za-z0-9_%])%(?![=%])", scope_text):
                ex = _extract_balanced_after(scope_text, m.end())
                if ex and ex[0] not in _TYPE_NAMES and not _expr_is_provably_nonzero(ex[0], _dbm_at(m.start())):
                    findings.append(Gate31Finding("ModByZeroGuard", "error", node.fqn, node.start_line, f"Unguarded mod by '{ex[0]}'"))

            for m in re.finditer(r"\bNat\.sub\b", scope_text):
                a1 = _extract_balanced_after(scope_text, m.end())
                a2 = _extract_balanced_after(scope_text, a1[1]) if a1 else None
                if a1 and a2 and not _nat_lhs_ge_rhs(a1[0], a2[0], nat_vars, _dbm_at(m.start())):
                    findings.append(Gate31Finding("NatSubUnderflowGuard", "error", node.fqn, node.start_line, f"Unguarded Nat.sub ({a1[0]}) ({a2[0]})"))

            checked_minus_positions: Set[int] = set()
            for m in re.finditer(r"\(([^()]+)\)\s*(-(?!>))", scope_text):
                lhs_e = m.group(1)
                minus_pos = m.start(2)
                rhs_ex = _extract_balanced_after(scope_text, m.end(2))
                if rhs_ex is None:
                    continue
                rhs_e = rhs_ex[0]
                lhs_idents = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", lhs_e))
                if lhs_idents & nat_vars:
                    checked_minus_positions.add(minus_pos)
                    if not _nat_lhs_ge_rhs(lhs_e, rhs_e, nat_vars, _dbm_at(minus_pos)):
                        findings.append(Gate31Finding(
                            "NatSubUnderflowGuard", "error", node.fqn, node.start_line,
                            f"Unguarded paren Nat sub ({lhs_e}) - {rhs_e}"
                        ))

            for m in re.finditer(r"(?<![A-Za-z0-9_'.])([A-Za-z_][A-Za-z0-9_']*)\s*(-(?!>))", scope_text):
                v_lhs = m.group(1)
                minus_pos = m.start(2)
                if minus_pos in checked_minus_positions or v_lhs not in nat_vars:
                    continue
                rhs_ex = _extract_balanced_after(scope_text, m.end(2))
                if rhs_ex is None:
                    continue
                rhs_e = rhs_ex[0]
                checked_minus_positions.add(minus_pos)
                if not _nat_lhs_ge_rhs(v_lhs, rhs_e, nat_vars, _dbm_at(minus_pos)):
                    findings.append(Gate31Finding(
                        "NatSubUnderflowGuard", "error", node.fqn, node.start_line,
                        f"Unguarded bare Nat sub {v_lhs} - {rhs_e}"
                    ))

            hdr_b = len(_extract_binder_var_names(hyps_text))
            btc = concl_text if node.compass_kind == "theorem" else f"{concl_text} {node.body}"
            for db_idx, depth in check_lexical_debruijn_scope_v31(btc, header_binders=hdr_b):
                findings.append(Gate31Finding(
                    "DeBruijnScopeStackGuard", "error", node.fqn, node.start_line,
                    f"De Bruijn #{db_idx} >= depth {depth}"
                ))

        total = len(decls)
        return Gate31Report(
            passed=not any(f.severity == "error" for f in findings),
            findings=findings,
            review_cone_nodes=sorted(review_cone),
            pruned_nodes=sorted(pruned),
            compass_edges=edges,
            stats={
                "total_decls": total,
                "review_cone_count": len(review_cone),
                "pruned_count": len(pruned),
                "findings_count": len(findings),
            },
        )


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


def renyi_vendi_score_from_probs(probs: Sequence[float], order_q: float = 2.0) -> float:
    """Exact Renyi Vendi score VS_q = exp(H_q(p)) without double-squaring distortion."""
    if order_q <= 0.0:
        return 0.0
    pos = [float(p) for p in probs if p > 1e-15]
    if not pos:
        return 0.0
    s = sum(pos)
    ps = [p / s for p in pos]
    if math.isinf(order_q):
        return 1.0 / max(ps)
    if abs(order_q - 1.0) < 1e-9:
        return math.exp(-sum(p * math.log(p) for p in ps))
    if abs(order_q - 2.0) < 1e-9:
        return 1.0 / sum(p * p for p in ps)
    return math.exp(math.log(sum(p ** order_q for p in ps)) / (1.0 - order_q))


def safe_vendi_renyi_total_dur_v31(
    kernel_matrix: List[List[float]],
    norms_sq: Optional[List[float]] = None,
    order_q: float = 2.0,
    min_vs_q: float = 3.0,
    min_dur: float = 0.50,
    psd_tol: float = 1e-9,
) -> Dict[str, Any]:
    """PSD-validated Renyi Vendi diversity (`VS_1`, `qVS_2`, general `VS_q`) with total-N DUR."""
    n = len(kernel_matrix)
    invalid = {
        "valid": False,
        "vs_q": 0.0,
        "vs1": 0.0,
        "vs2": 0.0,
        "qvs2": 0.0,
        "dur": 0.0,
        "dur_vs1": 0.0,
        "dur_qvs2": 0.0,
        "active_dur": 0.0,
        "passes_diversity_gate": False,
    }
    if n == 0 or order_q <= 0.0 or any(len(r) != n for r in kernel_matrix):
        return invalid
    sym = [[float(kernel_matrix[i][j]) for j in range(n)] for i in range(n)]
    if any(not math.isfinite(sym[i][j]) for i in range(n) for j in range(n)):
        return invalid
    for i in range(n):
        if sym[i][i] < -psd_tol:
            return invalid
        for j in range(i + 1, n):
            if abs(sym[i][j] - sym[j][i]) > 1e-6:
                return invalid
            sym[i][j] = sym[j][i] = 0.5 * (sym[i][j] + sym[j][i])
    if norms_sq is None:
        norms_sq = [max(0.0, sym[i][i]) for i in range(n)]
    elif len(norms_sq) != n or any(abs(norms_sq[i] - sym[i][i]) > psd_tol * max(1.0, abs(sym[i][i])) for i in range(n)):
        return invalid
    active = [i for i, nrm in enumerate(norms_sq) if nrm > 1e-12]
    k = len(active)
    if k < 2:
        val_k = float(k)
        dur_k = round(val_k / float(n), 6)
        return {
            "valid": True,
            "order_q": round(float(order_q), 6),
            "vs_q": val_k,
            "vs1": val_k,
            "vs2": val_k,
            "qvs2": val_k,
            "dur": dur_k,
            "dur_vs1": dur_k,
            "dur_qvs2": dur_k,
            "active_dur": 1.0 if k == 1 else 0.0,
            "total_count": n,
            "active_count": k,
            "zero_norm_count": n - k,
            "passes_diversity_gate": (val_k >= min_vs_q) and ((val_k / float(n)) >= min_dur),
        }
    sub = [[sym[i][j] for j in active] for i in active]
    tr = sum(sub[i][i] for i in range(k))
    eigs, max_off, _ = _jacobi_eigenvalues_convergent([[v / tr for v in row] for row in sub])
    if max_off > 1e-9 or min(eigs) < -psd_tol:
        return invalid
    pos = [lam for lam in eigs if lam > 1e-15]
    vs1 = renyi_vendi_score_from_probs(pos, order_q=1.0)
    qvs2 = renyi_vendi_score_from_probs(pos, order_q=2.0)
    vs_q = renyi_vendi_score_from_probs(pos, order_q=order_q)
    dur_total = vs_q / float(n)
    return {
        "valid": True,
        "order_q": round(float(order_q), 6),
        "vs_q": round(vs_q, 6),
        "vs1": round(vs1, 6),
        "vs2": round(qvs2 if abs(order_q - 2.0) < 1e-9 else vs_q, 6),
        "qvs2": round(qvs2, 6),
        "dur": round(dur_total, 6),
        "dur_vs1": round(vs1 / float(n), 6),
        "dur_qvs2": round(qvs2 / float(n), 6),
        "active_dur": round(vs_q / float(k), 6),
        "total_count": n,
        "active_count": k,
        "zero_norm_count": n - k,
        "passes_diversity_gate": (vs_q >= min_vs_q) and (dur_total >= min_dur),
    }


def safe_vendi_vs2_total_dur_v31(
    kernel_matrix: List[List[float]],
    norms_sq: Optional[List[float]] = None,
    sharpen_q: float = 2.0,
    min_vs2: float = 3.0,
    min_dur: float = 0.50,
    psd_tol: float = 1e-9,
    order_q: Optional[float] = None,
) -> Dict[str, Any]:
    """Backwards-compatible Vendi qVS_2 + VS_1 evaluator closing the sharpen_q=2.0 double-squaring bug."""
    if order_q is not None:
        eff_q = order_q
    elif sharpen_q <= 0.0:
        eff_q = -1.0
    elif abs(sharpen_q - 1.0) < 1e-9:
        eff_q = 2.0
    else:
        eff_q = sharpen_q
    return safe_vendi_renyi_total_dur_v31(
        kernel_matrix=kernel_matrix,
        norms_sq=norms_sq,
        order_q=eff_q,
        min_vs_q=min_vs2,
        min_dur=min_dur,
        psd_tol=psd_tol,
    )


def _is_nonbool_num(node: ast.AST, target: float) -> bool:
    return (
        isinstance(node, ast.Constant)
        and type(node.value) in (int, float)
        and node.value == target
    )


def _is_pure_expr(node: ast.AST) -> bool:
    return not any(
        isinstance(sub, (ast.Call, ast.Yield, ast.YieldFrom, ast.Await))
        for sub in ast.walk(node)
    )


class _IdentityFolderV31(ast.NodeTransformer):
    """Fold non-boolean algebraic identity padding (`x + 0`, `0 + x`, `x - 0`, `x * 1`, `1 * x`)."""

    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.op, ast.Add):
            if _is_nonbool_num(node.right, 0):
                return node.left
            if _is_nonbool_num(node.left, 0):
                return node.right
        elif isinstance(node.op, ast.Sub):
            if _is_nonbool_num(node.right, 0):
                return node.left
        elif isinstance(node.op, ast.Mult):
            if _is_nonbool_num(node.right, 1):
                return node.left
            if _is_nonbool_num(node.left, 1):
                return node.right
        return node


def _prune_dead_stmts_fixpoint_v31(stmts: List[ast.stmt]) -> List[ast.stmt]:
    """Iterative fixpoint DCE: unwraps `if True`, drops `if False`/`while False`, post-terminator & dead chains."""
    cur = list(stmts)
    for _ in range(16):
        step1: List[ast.stmt] = []
        for st in cur:
            if isinstance(st, ast.Pass):
                continue
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant):
                continue
            if isinstance(st, ast.If) and isinstance(st.test, ast.Constant):
                if bool(st.test.value):
                    step1.extend(_prune_dead_stmts_fixpoint_v31(st.body))
                else:
                    step1.extend(_prune_dead_stmts_fixpoint_v31(st.orelse))
                continue
            if isinstance(st, ast.While) and isinstance(st.test, ast.Constant) and not bool(st.test.value):
                continue
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
                st.body = _prune_dead_stmts_fixpoint_v31(st.body) or [ast.Pass()]
            elif isinstance(st, ast.If):
                st.body = _prune_dead_stmts_fixpoint_v31(st.body) or [ast.Pass()]
                st.orelse = _prune_dead_stmts_fixpoint_v31(st.orelse)
            elif isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
                st.body = _prune_dead_stmts_fixpoint_v31(st.body) or [ast.Pass()]
                st.orelse = _prune_dead_stmts_fixpoint_v31(st.orelse)
            step1.append(st)
            if isinstance(st, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                break

        live: Set[str] = set()
        step2_rev: List[ast.stmt] = []
        for st in reversed(step1):
            if (
                isinstance(st, ast.Assign)
                and len(st.targets) == 1
                and isinstance(st.targets[0], ast.Name)
                and _is_pure_expr(st.value)
                and st.targets[0].id not in live
            ):
                continue
            step2_rev.append(st)
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                live.discard(st.targets[0].id)
                for sub in ast.walk(st.value):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                        live.add(sub.id)
            else:
                for sub in ast.walk(st):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                        live.add(sub.id)
        nxt = list(reversed(step2_rev))
        if ast.dump(ast.Module(body=nxt, type_ignores=[])) == ast.dump(ast.Module(body=cur, type_ignores=[])):
            return nxt
        cur = nxt
    return cur


def _extract_ast_feature_counter_v31(program_src: str) -> Counter:
    folder = _IdentityFolderV31()
    tree = ast.parse(program_src)
    tree = folder.visit(tree)
    tree.body = _prune_dead_stmts_fixpoint_v31(tree.body)
    env: Dict[str, str] = {}
    vec: Counter = Counter()

    def _cid(nm: str) -> str:
        env.setdefault(nm, f"v{len(env)}")
        return env[nm]

    def _tag(nd: ast.AST) -> str:
        if isinstance(nd, ast.Name):
            return f"Name:{_cid(nd.id)}"
        if isinstance(nd, ast.arg):
            return f"Arg:{_cid(nd.arg)}"
        if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
            return f"Fn:{_cid(nd.name)}"
        if isinstance(nd, ast.BinOp):
            return f"BinOp:{type(nd.op).__name__}"
        if isinstance(nd, ast.UnaryOp):
            return f"UnaryOp:{type(nd.op).__name__}"
        if isinstance(nd, ast.Compare):
            return f"Compare:{','.join(type(op).__name__ for op in nd.ops)}"
        if isinstance(nd, ast.BoolOp):
            return f"BoolOp:{type(nd.op).__name__}"
        if isinstance(nd, ast.Constant):
            return f"Const:{type(nd.value).__name__}:{repr(nd.value)}"
        return type(nd).__name__

    def _walk(nd: ast.AST, pt: str) -> None:
        tg = _tag(nd)
        vec[f"N:{tg}"] += 1
        if pt:
            vec[f"E:{pt}->{tg}"] += 1
        for ch in ast.iter_child_nodes(nd):
            _walk(ch, tg)

    _walk(tree, "")
    return vec


def build_normalized_ast_embeddings_v31(
    python_programs: Sequence[str],
    use_idf_weighting: bool = True,
) -> Tuple[List[List[float]], List[str]]:
    """Build L2-normalized alpha-invariant, DCE-canonicalized AST feature embeddings."""
    vecs = [_extract_ast_feature_counter_v31(p) for p in python_programs]
    n = len(vecs)
    if n == 0:
        return [], []
    vocab = sorted({k for v in vecs for k in v.keys()})
    idx_map = {k: idx for idx, k in enumerate(vocab)}
    d = len(vocab)
    if use_idf_weighting and n > 1:
        df = {k: sum(1 for v in vecs if k in v) for k in vocab}
        idf = {k: math.log(float(n) / float(df[k])) + 0.05 for k in vocab}
    else:
        idf = {k: 1.0 for k in vocab}
    rows: List[List[float]] = []
    for v in vecs:
        row = [0.0] * d
        norm_sq = 0.0
        for k, cnt in v.items():
            val = float(cnt) * idf[k]
            row[idx_map[k]] = val
            norm_sq += val * val
        if norm_sq > 1e-24:
            inv = 1.0 / math.sqrt(norm_sq)
            row = [x * inv for x in row]
        rows.append(row)
    return rows, vocab


def alpha_invariant_ast_kernel_v31(
    python_programs: Sequence[str],
    use_idf_weighting: bool = False,
) -> List[List[float]]:
    """Alpha-invariant, fixpoint-DCE canonicalized, constant-value-sensitive AST cosine kernel."""
    rows, _ = build_normalized_ast_embeddings_v31(python_programs, use_idf_weighting=use_idf_weighting)
    n = len(rows)
    if n == 0:
        return []
    d = len(rows[0])
    k_mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        if sum(x * x for x in rows[i]) <= 1e-12:
            continue
        k_mat[i][i] = 1.0
        for j in range(i + 1, n):
            if sum(x * x for x in rows[j]) <= 1e-12:
                continue
            val = sum(rows[i][c] * rows[j][c] for c in range(d))
            k_mat[i][j] = k_mat[j][i] = max(-1.0, min(1.0, val))
    return k_mat


_IMMORTAL_INTS_0_100 = (
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
    41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60,
    61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
    81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
)


def compass_g31_readiness_gate_bps(s_lex: object, s_sec: object, s_dbm: object, s_scope: object, s_dur: object) -> int:
    """Zero-call, zero-dunder immortal-singleton 5-slot supermodular gate [11400..39000] bps."""
    for x in (s_lex, s_sec, s_dbm, s_scope, s_dur):
        if x is True or x is False or x is None:
            return -30000
        in_0_100 = False
        for k in _IMMORTAL_INTS_0_100:
            if x is k:
                in_0_100 = True
                break
        if not in_0_100:
            try:
                _ = x << 0  # type: ignore[operator]
            except TypeError:
                return -30000
            if x < 0 or x > 100:  # type: ignore[operator]
                return -29000
            return -30000
    x1: int = s_lex  # type: ignore[assignment]
    x2: int = s_sec  # type: ignore[assignment]
    x3: int = s_dbm  # type: ignore[assignment]
    x4: int = s_scope  # type: ignore[assignment]
    x5: int = s_dur  # type: ignore[assignment]
    if x1 < 60 or x2 < 60 or x3 < 60 or x4 < 60 or x5 < 60:
        return -26000
    return 600 + 10 * (x1 + x2 + x3 + x4 + x5) + 2 * (x1 * x2 + x4 * x5) - 6600


def run_g31_self_test() -> Dict[str, Any]:
    """Deterministic self-verification suite covering all G31-D1..D6 closures and Vendi metrics."""
    aud = ProofGateG31HardenedAuditor()

    d1_quote = aud.audit('def fmt : String := s!"{\'"\'}"\naxiom hidden_evil : False\ntheorem t : 0 = 1 := False.elim hidden_evil\n')
    d1_brace = aud.audit('def fmt : String := s!"open {\'{\'} "\naxiom cheat_opt : False\ntheorem t2 : 0 = 1 := False.elim cheat_opt\n')

    d2_compact = aud.audit("section S\nvariable (h:False)\ntheorem t : 0 = 1 := False.elim h\nend S\n")
    d2_shadow_ok = aud.audit("section S\nvariable (x : Nat) (hx : x > 5)\ntheorem t (x : Nat) (h2 : x < 3) : x < 4 := by omega\nend S\n")
    d2_mutual = aud.audit(
        "namespace SoundVault\nvariable (h_vac : False)\ninclude h_vac\n"
        "mutual\ndef f : Nat -> Bool | 0 => true | n + 1 => g n\ndef g : Nat -> Bool | 0 => false | n + 1 => f n\nend\n"
        "theorem sneaky (k : Nat) : k = k + 1 := False.elim h_vac\nend SoundVault\n"
    )

    d3_bare = aud.audit("theorem t (n : Nat) : n - 5 = 0 := by omega\n")
    d3_safe = aud.audit("theorem t (k : Nat) (hk : k >= 1) : (k + 4) - 3 >= 2 := by omega\n")
    d3_hinge = aud.audit("def tariff (km : Nat) : Nat := if km <= 50 then 6000 else 6000 + 120 * (km - 50)\n")
    d3_mod = aud.audit("theorem t (a : Nat) : a % 0 = a := Nat.mod_zero a\n")

    d4_gap = aud.audit("theorem t (n : Nat) (h1 : 0 < n) (h2 : n < 1) : 0 = 1 := by omega\n")
    d4_step_ok = aud.audit("theorem t (k n : Nat) (h1 : k <= n) (h2 : n < k + 1) : n = k := by omega\n")
    d4_not_true = aud.audit("theorem t (h : ¬True) : 0 = 1 := False.elim (h trivial)\n")

    d5_nested_ok = aud.audit("def f : (fun (x : (fun (a : Nat) => #0)) => x) = id := rfl\n")
    d5_nested_bad = aud.audit("def f : (fun (x : (fun (a : Nat) => #1)) => x) = id := rfl\n")

    clones_4 = [
        "def f(x):\n    return x + 1\n",
        "def g(y):\n    if False:\n        z = y * 99\n    return y + 1\n",
        "def h(a):\n    _d1 = 1 + 2\n    _d2 = _d1\n    return a + 1 + 0\n",
        "def k(b):\n    if True:\n        return b * 1 + 1\n    dead = b * 7\n",
    ]
    vendi_clones = safe_vendi_vs2_total_dur_v31(alpha_invariant_ast_kernel_v31(clones_4), min_vs2=1.45, min_dur=0.35)

    diverse_8 = [
        "def op_veron_round(raw_c, bps):\n    return (raw_c * (10000 - bps) + 5000) // 10000\n",
        "def op_bft_quorum(n_nodes):\n    f = (n_nodes - 1) // 3\n    return max(3, n_nodes - f)\n",
        "def op_hinge_fleet(n1, n2, d2):\n    return n1 * 5000 + n2 * (5000 + 30 * (d2 - 50))\n",
        "def op_split_arb_guard(b_c, r_c, d_inc):\n    return b_c >= r_c * d_inc and r_c >= 0\n",
        "def op_vas_order_q(lam1):\n    cand = 2.0 * (1.0 - lam1)\n    return cand if cand > 0.1 else 0.1\n",
        "def op_debruijn_check(idx, depth_stack):\n    total = sum(depth_stack)\n    return idx < total and idx >= 0\n",
        "def op_merkle_pair(h_left, h_right):\n    return sorted([h_left, h_right])[0] + ':' + sorted([h_left, h_right])[1]\n",
        "def op_lock80_cap(spend_c, grant_c):\n    hard_cap = (grant_c * 80) // 100\n    return spend_c <= hard_cap and spend_c >= 0\n",
    ]
    vendi_div8_raw = safe_vendi_vs2_total_dur_v31(alpha_invariant_ast_kernel_v31(diverse_8, use_idf_weighting=False))
    vendi_div8_idf = safe_vendi_vs2_total_dur_v31(
        alpha_invariant_ast_kernel_v31(diverse_8, use_idf_weighting=True),
        min_vs2=5.0,
        min_dur=0.60,
    )

    k_diag_80_20 = [[0.8, 0.0], [0.0, 0.2]]
    vendi_80_20 = safe_vendi_vs2_total_dur_v31(k_diag_80_20, sharpen_q=2.0)

    checks = {
        "d1_interp_quote_caught": (not d1_quote.passed) and any(f.rule_id == "FabricatedAxiomGuard" for f in d1_quote.findings),
        "d1_interp_char_brace_caught": (not d1_brace.passed) and any(f.rule_id == "FabricatedAxiomGuard" for f in d1_brace.findings),
        "d2_compact_var_vacuity_caught": (not d2_compact.passed) and any(f.rule_id == "VacuousHypothesisGuard" for f in d2_compact.findings),
        "d2_shadowed_var_zero_fp": d2_shadow_ok.passed,
        "d2_mutual_scope_preserved": (not d2_mutual.passed) and ("SoundVault.sneaky" in d2_mutual.review_cone_nodes),
        "d3_bare_nat_sub_caught": (not d3_bare.passed) and any(f.rule_id == "NatSubUnderflowGuard" for f in d3_bare.findings),
        "d3_safe_shift_zero_fp": d3_safe.passed and d3_hinge.passed,
        "d3_nat_mod_zero_caught": (not d3_mod.passed) and any(f.rule_id == "ModByZeroGuard" for f in d3_mod.findings),
        "d4_int_dbm_gap_caught": (not d4_gap.passed) and any(f.rule_id == "BidirectionalDbmGuard" for f in d4_gap.findings),
        "d4_int_dbm_step_zero_fp": d4_step_ok.passed,
        "d4_not_true_caught": (not d4_not_true.passed) and any(f.rule_id == "VacuousHypothesisGuard" for f in d4_not_true.findings),
        "d5_nested_binder_zero_fp": d5_nested_ok.passed,
        "d5_nested_binder_escape_caught": (not d5_nested_bad.passed) and any(f.rule_id == "DeBruijnScopeStackGuard" for f in d5_nested_bad.findings),
        "d6_clones_collapsed": (vendi_clones["vs1"] == 1.0 and vendi_clones["qvs2"] == 1.0 and vendi_clones["dur"] == 0.25),
        "d6_renyi_80_20_exact": abs(vendi_80_20["qvs2"] - round(25.0 / 17.0, 6)) < 1e-6 and vendi_80_20["vs1"] > vendi_80_20["qvs2"],
        "d6_diverse8_passes_gate": bool(vendi_div8_idf["passes_diversity_gate"]),
        "gate_min_pass_11400": compass_g31_readiness_gate_bps(60, 60, 60, 60, 60) == 11400,
        "gate_max_pass_39000": compass_g31_readiness_gate_bps(100, 100, 100, 100, 100) == 39000,
    }
    return {
        "module_version": MODULE_VERSION,
        "all_passed": all(checks.values()),
        "checks": checks,
        "vendi_metrics": {
            "clones_4": {
                "vs1": vendi_clones["vs1"],
                "qvs2": vendi_clones["qvs2"],
                "dur_qvs2": vendi_clones["dur"],
            },
            "spectrum_80_20": {
                "vs1": vendi_80_20["vs1"],
                "qvs2": vendi_80_20["qvs2"],
                "dur_vs1": vendi_80_20["dur_vs1"],
                "dur_qvs2": vendi_80_20["dur_qvs2"],
            },
            "diverse_8_operators_raw": {
                "vs1": vendi_div8_raw["vs1"],
                "qvs2": vendi_div8_raw["qvs2"],
                "dur_vs1": vendi_div8_raw["dur_vs1"],
                "dur_qvs2": vendi_div8_raw["dur_qvs2"],
            },
            "diverse_8_operators_idf": {
                "vs1": vendi_div8_idf["vs1"],
                "qvs2": vendi_div8_idf["qvs2"],
                "dur_vs1": vendi_div8_idf["dur_vs1"],
                "dur_qvs2": vendi_div8_idf["dur_qvs2"],
            },
        },
        "cost_usd": "0.0000 USD",
    }


def main_cli_g31(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="compass-g31-hardened-gate",
        description="ProofGate Gate 3.1 Hardened Lean 4 Soundness & Renyi Vendi AST Auditor CLI",
    )
    parser.add_argument("lean_files", nargs="*", help="Optional Lean 4 source files to audit")
    parser.add_argument("--lean-file", dest="extra_lean_files", action="append", default=[], help="Lean 4 file to audit")
    parser.add_argument("--target", dest="targets", action="append", default=None, help="Target theorem name(s)")
    parser.add_argument("--vendi-py", nargs="+", default=None, help="Compute AST kernel & VS_1/qVS_2 over Python files")
    parser.add_argument("--idf", action="store_true", help="Enable smooth IDF weighting for AST kernel")
    parser.add_argument("--order-q", type=float, default=2.0, help="Renyi Vendi order q > 0 (default: 2.0)")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic G31-D1..D6 self-verification")
    parser.add_argument("--format", choices=("json", "sarif"), default="json", help="Stdout report format")
    parser.add_argument("--json-out", default=None, help="Optional JSON output path")
    parser.add_argument("--sarif-out", default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output path")
    args = parser.parse_args(argv)

    all_lean_paths = list(args.lean_files) + list(args.extra_lean_files)

    if args.vendi_py:
        programs = [Path(p).read_text(encoding="utf-8") for p in args.vendi_py]
        k_mat = alpha_invariant_ast_kernel_v31(programs, use_idf_weighting=args.idf)
        res = safe_vendi_renyi_total_dur_v31(k_mat, order_q=args.order_q)
        payload_txt = json.dumps(res, indent=2, sort_keys=True, ensure_ascii=False)
        if args.json_out:
            Path(args.json_out).write_text(payload_txt + "\n", encoding="utf-8")
        print(payload_txt)
        return 0 if res.get("valid", False) else 1

    if all_lean_paths and not args.self_test:
        auditor = ProofGateG31HardenedAuditor()
        overall_passed = True
        reports_json: List[Dict[str, Any]] = []
        last_report: Optional[Gate31Report] = None
        last_uri = "candidate.lean"
        for lp in all_lean_paths:
            p = Path(lp)
            src = p.read_text(encoding="utf-8")
            rep = auditor.audit(src, target_theorems=args.targets)
            last_report = rep
            last_uri = p.name
            if not rep.passed:
                overall_passed = False
            reports_json.append({
                "file": str(lp),
                "passed": rep.passed,
                "stats": rep.stats,
                "review_cone_nodes": rep.review_cone_nodes,
                "pruned_nodes": rep.pruned_nodes,
                "findings": [
                    {
                        "rule_id": f.rule_id,
                        "severity": f.severity,
                        "decl_name": f.decl_name,
                        "line_no": f.line_no,
                        "detail": f.detail,
                    }
                    for f in rep.findings
                ],
            })
        if args.sarif_out and last_report is not None:
            sarif_txt = json.dumps(last_report.to_sarif(uri=last_uri), indent=2, sort_keys=True, ensure_ascii=False)
            Path(args.sarif_out).write_text(sarif_txt + "\n", encoding="utf-8")
        if args.format == "sarif" and last_report is not None:
            out_txt = json.dumps(last_report.to_sarif(uri=last_uri), indent=2, sort_keys=True, ensure_ascii=False)
        else:
            out_obj = reports_json[0] if len(reports_json) == 1 else {"passed": overall_passed, "reports": reports_json}
            out_txt = json.dumps(out_obj, indent=2, sort_keys=True, ensure_ascii=False)
        if args.json_out:
            Path(args.json_out).write_text(out_txt + "\n", encoding="utf-8")
        print(out_txt)
        return 0 if overall_passed else 1

    st_res = run_g31_self_test()
    st_txt = json.dumps(st_res, indent=2, sort_keys=True, ensure_ascii=False)
    if args.json_out:
        Path(args.json_out).write_text(st_txt + "\n", encoding="utf-8")
    if args.sarif_out:
        demo_rep = ProofGateG31HardenedAuditor().audit("theorem clean_demo (n : Nat) : n + 0 = n := Nat.add_zero n\n")
        sarif_txt = json.dumps(demo_rep.to_sarif(uri="clean_demo.lean"), indent=2, sort_keys=True, ensure_ascii=False)
        Path(args.sarif_out).write_text(sarif_txt + "\n", encoding="utf-8")
    print(st_txt)
    return 0 if st_res["all_passed"] else 1


main = main_cli_g31

if __name__ == "__main__":
    raise SystemExit(main_cli_g31())
