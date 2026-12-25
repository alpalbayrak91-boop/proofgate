#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate G6.1 Hardening: Attribute-Prefix & Multi-Layer De Bruijn Shadowing
Guard, Compound Nat-Sub / Tsum-Lambda / Poly-Dot / General-ZPow / Body Auditors,
Exact Fraction Integer/Nat DBM + Disequality Vacuity Solver, Clamp-Free
Cauchy-Schwarz PSD Certification & VAS_2, Nikolaou (2026) Multi-Level Proof
Kernel + Yu et al. (2026) GapScore + Ma et al. (2026) Schur-Lev Selector,
SARIF v2.1.0 Exporter, and Zero-Dunder Supermodular Gate.

Closes all 5 constructively refuted ProofGate G6.0 defect classes (G60-D1..D5)
from worker-r Madde #3 (id e7726c6a815f33a7), plus residual gaps in earlier
G6.1 prototypes:
  - G60-D1: Attribute-prefix-aware (@[simp], @[inline, reducible]) and `abbrev`
            declaration splitting; 4-layer De Bruijn lexical shadowing eviction
            (section -> premises -> forall -> let/fun) and type-level `let := ;`
            assignment splitting.
  - G60-D2: Balanced-paren compound Nat subtraction (n - (m+1), (n+1) - k, 0 - n),
            tsum (fun ...), (p * q).natDegree / leadingCoeff, general negative
            zpow ^ (-k) with bare or parenthesized bases, HDiv/Div, Nat.pred,
            def/abbrev body scanning, monotone shift positivity (0 <= x =>
            0 < x + c), and power non-zero closure (x != 0 => x ^ k != 0).
  - G60-D3: Exact Fraction Integer/Nat DBM with implicit Nat >= 0, discrete
            strict tightening (a < b => a + 1 <= b), two-sided offsets,
            Bellman-Ford negative-cycle detection, AND equality/disequality
            entailment contradiction detection (x != x, x = y and x != y,
            x <= y and y <= x and x != y).
  - G60-D4: Clamp-free Cauchy-Schwarz PSD certification (rejects |K_ij| > 1
            before Jacobi), zero-preserving norm mask (rejects negative diag
            and non-zero off-diag on zero-norm rows), and exact VAS_2.
  - G60-D5: Nikolaou (2026) convex PSD multi-level proof kernel
            (0.50*K_dep + 0.30*K_tac + 0.20*K_syn), Yu et al. (2026) GapScore,
            and Ma et al. (2026) iterative rank-1 Schur-complement Lev.

Zero external runtime dependencies, 0 chr(36), python3 -O -W error::DeprecationWarning.
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import inspect
import math
import re
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple

_U_IDENT = r"[^\W\d_][\w']*"


@dataclass(frozen=True)
class AuditFindingG61:
    rule_id: str
    severity: str
    line_no: int
    decl_name: str
    detail: str
    cwe: str = "CWE-682"


@dataclass(frozen=True)
class AuditReportG61:
    verdict: str
    findings: List[AuditFindingG61]
    decl_count: int
    metrics: Dict[str, int] = field(default_factory=dict)


@dataclass(frozen=True)
class LeanDeclG61:
    kind: str
    name: str
    start_line: int
    signature: str
    premises: str
    goal: str
    body: str
    inherited_vars: Tuple[str, ...] = ()
    attributes: Tuple[str, ...] = ()


def _build_line_offsets(text: str) -> List[int]:
    offsets = [0]
    for idx, ch in enumerate(text):
        if ch == "\n":
            offsets.append(idx + 1)
    return offsets


def _offset_to_line(offsets: Sequence[int], base_line: int, off: int) -> int:
    lo, hi = 0, len(offsets) - 1
    while lo <= hi:
        mid = (lo + hi) // 2
        if offsets[mid] <= off:
            lo = mid + 1
        else:
            hi = mid - 1
    return base_line + max(0, hi)


def _is_ident_char(ch: str) -> bool:
    return bool(ch) and (ch.isalnum() or ch in {"_", "'"})


def strip_lean4_comments_and_strings_g61(src: str) -> str:
    """9-state Lean 4 lexer preserving exact line offsets (incl. raw strings)."""
    out: List[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    in_guill = False
    raw_hashes = -1

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if raw_hashes >= 0:
            if ch == '"':
                end_ok = i + 1 + raw_hashes <= n and all(
                    src[i + 1 + h] == "#" for h in range(raw_hashes)
                )
                if end_ok:
                    out.append(" " * (1 + raw_hashes))
                    i += 1 + raw_hashes
                    raw_hashes = -1
                    continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_guill:
            if ch == "»":
                in_guill = False
                out.append("»")
            else:
                out.append("\n" if ch == "\n" else "_")
            i += 1
            continue

        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == "«":
            in_guill = True
            out.append("«")
            i += 1
            continue

        if ch == "r" and (i == 0 or not _is_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                raw_hashes = j - (i + 1)
                out.append(" " * (j - i + 1))
                i = j + 1
                continue

        if ch == "'" and (i == 0 or not _is_ident_char(src[i - 1])):
            if i + 2 < n and src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if i + 2 < n and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue

        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def _skip_balanced_group(text: str, start: int) -> int:
    if start >= len(text):
        return -1
    pairs = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
    opener = text[start]
    if opener not in pairs:
        return -1
    closer = pairs[opener]
    depth = 0
    for i in range(start, len(text)):
        ch = text[i]
        if ch == opener:
            depth += 1
        elif ch == closer:
            depth -= 1
            if depth == 0:
                return i + 1
    return -1


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and _skip_balanced_group(s, 0) == len(s):
        s = s[1:-1].strip()
    return s


def _find_depth0_assign_g61(text: str) -> int:
    """Finds top-level ':=' while skipping type-level 'let x := ...;'."""
    depth = 0
    i = 0
    n = len(text)
    in_type_let = False
    let_assign_seen = False
    while i < n:
        ch = text[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]⟩}⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if (
                text[i : i + 3] == "let"
                and (i == 0 or not _is_ident_char(text[i - 1]))
                and (i + 3 == n or text[i + 3].isspace())
            ):
                in_type_let = True
                let_assign_seen = False
                i += 3
                continue
            if (
                text[i : i + 4] == "have"
                and (i == 0 or not _is_ident_char(text[i - 1]))
                and (i + 4 == n or text[i + 4].isspace() or text[i + 4] == ":")
            ):
                in_type_let = True
                let_assign_seen = False
                i += 4
                continue
            if in_type_let and (ch == ";" or (let_assign_seen and ch == "\n")):
                in_type_let = False
                let_assign_seen = False
                i += 1
                continue
            if text[i : i + 2] == ":=":
                if in_type_let:
                    let_assign_seen = True
                    i += 2
                    continue
                return i
        i += 1
    return -1


def _find_depth0_colon(text: str) -> int:
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]⟩}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and (i + 1 >= n or text[i + 1] != "="):
            if i == 0 or text[i - 1] != ":":
                return i
        i += 1
    return -1


_DECL_MOD_PREFIX_RE_G61 = re.compile(
    r"(?:private|protected|public|noncomputable|unsafe|partial|local|scoped|meta)(?=\s)",
    re.UNICODE,
)

_MOD_KW_RE_G61 = re.compile(
    r"(?:(?:private|protected|public|noncomputable|unsafe|partial|local|scoped|meta)\s+)*"
    r"(section|namespace|end|variable|variables|theorem|lemma|def|abbrev|example)\b([^\n]*)",
    re.UNICODE,
)


def _scan_balanced_attrs_g61(src: str, pos: int) -> Tuple[int, Tuple[str, ...]]:
    """Consumes zero or more arbitrarily nested @[...] attribute blocks and
    interleaved declaration modifiers (e.g. scoped @[simp], private @[inline]) at pos."""
    n = len(src)
    attrs: List[str] = []
    cur = pos
    while cur < n:
        j = cur
        while j < n and src[j] in " \t":
            j += 1
        if j + 1 < n and src[j] == "@" and src[j + 1] == "[":
            depth = 0
            k = j + 1
            while k < n:
                ch = src[k]
                if ch == "[":
                    depth += 1
                elif ch == "]":
                    depth -= 1
                    if depth == 0:
                        break
                k += 1
            if depth != 0:
                break
            attrs.append(src[j + 2 : k])
            k += 1
            while k < n and src[k].isspace():
                k += 1
            cur = k
            continue
        k = j
        saw_mod = False
        while k < n:
            m_mod = _DECL_MOD_PREFIX_RE_G61.match(src, k)
            if not m_mod:
                break
            saw_mod = True
            k = m_mod.end()
            while k < n and src[k] in " \t":
                k += 1
        if saw_mod and k + 1 < n and src[k] == "@" and src[k + 1] == "[":
            cur = k
            continue
        break
    return cur, tuple(attrs)


def _find_top_level_decls_g61(clean_src: str) -> List[Tuple[int, int, Tuple[str, ...], str, str]]:
    """Single-pass line-start scanner handling arbitrarily nested @[...] attributes."""
    hits: List[Tuple[int, int, Tuple[str, ...], str, str]] = []
    n = len(clean_src)
    pos = 0
    while pos < n:
        line_start = pos
        cur = line_start
        while cur < n and clean_src[cur] in " \t":
            cur += 1
        after_attrs, attrs = _scan_balanced_attrs_g61(clean_src, cur)
        m = _MOD_KW_RE_G61.match(clean_src, after_attrs)
        if m:
            hits.append((line_start, after_attrs - line_start, attrs, m.group(1), m.group(2)))
            nl = clean_src.find("\n", m.end())
            pos = n if nl < 0 else nl + 1
        else:
            nl = clean_src.find("\n", line_start)
            pos = n if nl < 0 else nl + 1
    return hits


def split_lean4_declarations_g61(clean_src: str) -> List[LeanDeclG61]:
    """Closes G60-D1 (part 1): attribute-prefix-aware (@[simp], @[inline, ...])
    and `abbrev`-aware Lean 4 declaration splitter with section/namespace stack."""
    matches = _find_top_level_decls_g61(clean_src)
    if not matches:
        return []
    offsets = _build_line_offsets(clean_src)
    scope_stack: List[List[str]] = [[]]
    decls: List[LeanDeclG61] = []

    for idx, (start, attr_len, attrs, kw, raw_rest) in enumerate(matches):
        end = matches[idx + 1][0] if idx + 1 < len(matches) else len(clean_src)
        chunk = clean_src[start:end]

        if kw in {"section", "namespace"}:
            scope_stack.append([])
            continue
        if kw == "end":
            if len(scope_stack) > 1:
                scope_stack.pop()
            continue
        if kw in {"variable", "variables"}:
            kw_pos = chunk.find(kw)
            binder_text = chunk[kw_pos + len(kw) :].strip() if kw_pos >= 0 else ""
            scope_stack[-1].append(binder_text)
            continue

        rest = raw_rest.strip()
        m_name = re.match(rf"(«[^»]+»|{_U_IDENT})", rest, re.UNICODE)
        name = m_name.group(1) if m_name else f"{kw}_L{_offset_to_line(offsets, 1, start)}"

        sig_chunk = chunk[attr_len:] if attr_len else chunk
        assign_idx = _find_depth0_assign_g61(sig_chunk)
        if assign_idx >= 0:
            sig = sig_chunk[:assign_idx]
            body = sig_chunk[assign_idx + 2 :]
        else:
            sig = sig_chunk
            body = ""
        colon_idx = _find_depth0_colon(sig)
        if colon_idx >= 0:
            premises = sig[:colon_idx]
            goal = sig[colon_idx + 1 :]
        else:
            premises = sig
            goal = ""

        inherited: List[str] = []
        for frame in scope_stack:
            inherited.extend(frame)

        decls.append(
            LeanDeclG61(
                kind=kw,
                name=name,
                start_line=_offset_to_line(offsets, 1, start),
                signature=sig,
                premises=premises,
                goal=goal,
                body=body,
                inherited_vars=tuple(inherited),
                attributes=attrs,
            )
        )
    return decls


def _strip_binder_default_value_g61(text: str) -> str:
    """Strips a top-level Lean 4 default-value tail (':= <expr>') inside a binder
    so '=' in ':=' is never misclassified as a propositional equality hypothesis."""
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]⟩}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and text[i : i + 2] == ":=":
            return text[:i].rstrip()
        i += 1
    return text


def _extract_binder_groups(text: str) -> List[Tuple[str, str]]:
    groups: List[Tuple[str, str]] = []
    i = 0
    n = len(text)
    while i < n:
        if text[i] in "([{⦃":
            opener = text[i]
            end_g = _skip_balanced_group(text, i)
            if end_g > i:
                groups.append((opener, text[i + 1 : end_g - 1].strip()))
                i = end_g
                continue
        i += 1
    return groups


def _extract_binder_items_sequential_g61(
    text: str, include_bare: bool = False
) -> List[Tuple[str, str]]:
    """Scans Lean 4 binder text strictly left-to-right, returning bracketed
    groups ('(', '{', '[', '⦃') and—when include_bare=True—interleaved bare
    identifiers outside brackets (e.g. '∀ (n : Nat) (h : n ≠ 0) n, ...')."""
    items: List[Tuple[str, str]] = []
    i = 0
    n = len(text)
    _bare_skip = {"_", "Type", "Prop", "Sort"}
    while i < n:
        ch = text[i]
        if ch in "([{⦃":
            end_g = _skip_balanced_group(text, i)
            if end_g > i:
                items.append((ch, text[i + 1 : end_g - 1].strip()))
                i = end_g
                continue
        if include_bare and (_is_ident_char(ch) and not ch.isdigit()):
            j = i + 1
            while j < n and _is_ident_char(text[j]):
                j += 1
            tok = text[i:j]
            if tok not in _bare_skip:
                items.append(("bare", tok))
            i = j
            continue
        i += 1
    return items


def _extract_bound_names_and_types(binder_text: str) -> Tuple[Set[str], Set[str], Set[str]]:
    """Returns (all_bound_var_names, nat_vars, int_vars) from binder groups."""
    bound_vars: Set[str] = set()
    nat_vars: Set[str] = set()
    int_vars: Set[str] = set()
    for opener, raw_inner in _extract_binder_groups(binder_text):
        if opener == "[":
            continue
        inner = _strip_binder_default_value_g61(raw_inner)
        if ":" not in inner:
            for tok in re.findall(rf"\b({_U_IDENT})\b", inner, re.UNICODE):
                bound_vars.add(tok)
            continue
        lhs, rhs = inner.split(":", 1)
        rc = rhs.strip()
        is_nat = bool(re.fullmatch(r"(?:Nat|ℕ)", rc))
        is_int = bool(re.fullmatch(r"(?:Int|ℤ)", rc))
        is_prop_hyp = bool(
            re.search(r"<=|>=|≤|≥|<|>|=|≠|!=|\b(?:Summable|HasSum|Pos|NeZero|Fact)\b", rc)
        )
        for tok in re.findall(rf"\b({_U_IDENT})\b", lhs, re.UNICODE):
            if not is_prop_hyp:
                bound_vars.add(tok)
            if is_nat:
                nat_vars.add(tok)
            elif is_int:
                int_vars.add(tok)
    return bound_vars, nat_vars, int_vars


def _split_top_level_implications(goal: str) -> Tuple[List[str], str]:
    parts: List[str] = []
    depth = 0
    start = 0
    i = 0
    n = len(goal)
    while i < n:
        ch = goal[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]⟩}⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "→":
                parts.append(goal[start:i].strip())
                start = i + 1
            elif goal[i : i + 2] == "->":
                parts.append(goal[start:i].strip())
                start = i + 2
                i += 1
        i += 1
    tail = goal[start:].strip()
    return (parts, tail) if parts else ([], tail)


_CMP_OP_SPLIT_G61 = re.compile(r"(<=|>=|≤|≥|!=|≠|<|>|=)")


def _split_positive_conjuncts(expr: str) -> List[str]:
    atoms: List[str] = []
    for part in re.split(r"∧|/\\", expr):
        ps = _strip_outer_parens(part)
        if not ps:
            continue
        inner_ps, is_neg = _unwrap_negated_atom_g61(ps)
        if re.search(
            r"¬|\bNot\b|∨|\\/|(?<!\w)Or(?!\w)|→|->|↔|<->|∀|\bforall\b|∃|\bexists\b|∧|/\\",
            inner_ps,
        ):
            continue
        if is_neg:
            cmp_parts = _CMP_OP_SPLIT_G61.split(inner_ps)
            if len(cmp_parts) != 3:
                continue
            flipped = _NEG_OP_FLIP_G61.get(cmp_parts[1].strip())
            if flipped is None:
                continue
            atoms.append(f"{cmp_parts[0].strip()} {flipped} {cmp_parts[2].strip()}")
        else:
            atoms.append(inner_ps)
    return atoms


def _extract_atoms_from_binder_text(text: str) -> List[str]:
    atoms: List[str] = []
    for opener, inner in _extract_binder_groups(text):
        if opener == "[":
            rhs = inner.split(":", 1)[1].strip() if ":" in inner else inner
            m_fact = re.match(r"^Fact\s+(.+)\Z", rhs)
            atoms.extend(_split_positive_conjuncts(m_fact.group(1) if m_fact else rhs))
        elif ":" in inner:
            rhs = inner.split(":", 1)[1].strip()
            atoms.extend(_split_positive_conjuncts(rhs))
    return atoms


def _atom_mentions_any_var(atom: str, var_names: Set[str]) -> bool:
    if not var_names:
        return False
    return bool(set(re.findall(rf"\b({_U_IDENT})\b", atom, re.UNICODE)) & var_names)


def _unwrap_leading_foralls(goal: str) -> Tuple[Set[str], Set[str], Set[str], str]:
    bound_vars: Set[str] = set()
    bound_nats: Set[str] = set()
    bound_ints: Set[str] = set()
    cur = _strip_outer_parens(goal)
    while True:
        m = re.match(r"^(?:∀|forall\b)", cur)
        if not m:
            break
        depth = 0
        comma_idx = -1
        for i in range(m.end(), len(cur)):
            ch = cur[i]
            if ch in "([{⟨⦃":
                depth += 1
            elif ch in ")]⟩}⦄":
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ",":
                comma_idx = i
                break
        if comma_idx < 0:
            break
        binder_part = cur[m.end() : comma_idx].strip()
        groups = _extract_binder_groups(binder_part)
        if groups:
            bv, bn, bi = _extract_bound_names_and_types(binder_part)
            bound_vars.update(bv)
            bound_nats.update(bn)
            bound_ints.update(bi)
        else:
            bp_clean = _strip_binder_default_value_g61(binder_part)
            if ":" in bp_clean:
                lhs, rhs = bp_clean.split(":", 1)
                rc = rhs.strip()
                is_nat = bool(re.fullmatch(r"(?:Nat|ℕ)", rc))
                is_int = bool(re.fullmatch(r"(?:Int|ℤ)", rc))
                for tok in re.findall(rf"\b({_U_IDENT})\b", lhs, re.UNICODE):
                    bound_vars.add(tok)
                    if is_nat:
                        bound_nats.add(tok)
                    if is_int:
                        bound_ints.add(tok)
            else:
                bound_vars.update(re.findall(rf"\b({_U_IDENT})\b", binder_part, re.UNICODE))
        cur = _strip_outer_parens(cur[comma_idx + 1 :])
    return bound_vars, bound_nats, bound_ints, cur


def _collect_let_fun_shadows_g61(expr: str) -> Set[str]:
    shadows: Set[str] = set()
    _kw_skip = {"fun", "let", "in", "match", "with", "_"}
    _pat_kw_skip = _kw_skip | {"have", "by", "true", "false", "Prop", "Type", "Sort"}
    for m in re.finditer(rf"\blet\s+(?:rec\s+)?({_U_IDENT})\b", expr, re.UNICODE):
        shadows.add(m.group(1))
    for m in re.finditer(r"\b(let|have)\s+", expr, re.UNICODE):
        kw = m.group(1)
        pos = m.end()
        n_expr = len(expr)
        if pos >= n_expr:
            continue
        if expr[pos] in "(⟨":
            end_pos = _skip_balanced_group(expr, pos)
            if end_pos > pos + 1:
                tail = expr[end_pos:]
                if re.match(r"^\s*(?::[^:=\n]*?)?(?::=|<-|←)", tail, re.UNICODE):
                    inner_pat = expr[pos + 1 : end_pos - 1]
                    pat_no_ctor = re.sub(r"\b[A-Z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*\b", " ", inner_pat)
                    for bm in re.finditer(rf"\b({_U_IDENT})\b", pat_no_ctor, re.UNICODE):
                        cand = bm.group(1)
                        if cand not in _pat_kw_skip and not cand[0].isupper():
                            shadows.add(cand)
        elif kw == "have" and expr[pos] != ":":
            hm = re.match(rf"({_U_IDENT})\b", expr[pos:], re.UNICODE)
            if hm:
                cand = hm.group(1)
                tail = expr[pos + hm.end() :]
                if cand not in _pat_kw_skip and not cand[0].isupper() and re.match(r"^\s*(?::[^:=\n]*?)?:=", tail, re.UNICODE):
                    shadows.add(cand)
    def _has_depth0_assign(s: str) -> bool:
        d = 0
        for i_c in range(len(s) - 1):
            ch_c = s[i_c]
            if ch_c in "([{⟨⦃":
                d += 1
            elif ch_c in ")]⟩}⦄":
                d = max(0, d - 1)
            elif d == 0 and ch_c == ":" and s[i_c + 1] == "=":
                return True
        return False

    for m in re.finditer(r"(?:\bfun\b|λ)\s*([^;]+?)\s*(?:=>|↦)", expr, re.UNICODE):
        header = m.group(1)
        if _has_depth0_assign(header):
            continue
        grouped_names, _, _ = _extract_bound_names_and_types(header)
        shadows.update(grouped_names)
        for tm in re.finditer(r"\(([^():]+)\)", header, re.UNICODE):
            for bm in re.finditer(rf"\b({_U_IDENT})\b", tm.group(1), re.UNICODE):
                cand = bm.group(1)
                if cand not in _kw_skip and not cand[0].isupper():
                    shadows.add(cand)
        stripped = re.sub(r"\([^)]*\)|\{[^}]*\}|\[[^\]]*\]|⦃[^⦄]*⦄", " ", header)
        for bm in re.finditer(rf"\b({_U_IDENT})\b", stripped, re.UNICODE):
            cand = bm.group(1)
            if cand not in _kw_skip and not cand[0].isupper():
                shadows.add(cand)
    for m in re.finditer(r"\|\s*([^|\n:=]+?)\s*(?:=>|↦)", expr, re.UNICODE):
        pat = re.sub(r"\b[A-Z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*\b", " ", m.group(1))
        for bm in re.finditer(rf"\b({_U_IDENT})\b", pat, re.UNICODE):
            cand = bm.group(1)
            if cand not in _kw_skip and not cand[0].isupper():
                shadows.add(cand)
    for m in re.finditer(rf"(?:\bfun\b|λ)\s*(?:\(\s*)?({_U_IDENT})\b", expr, re.UNICODE):
        shadows.add(m.group(1))
    for m in re.finditer(r"(?:∃|\bexists\b)\s*([^,;]+?),", expr, re.UNICODE):
        ex_hdr = _strip_binder_default_value_g61(m.group(1).strip())
        if _extract_binder_groups(ex_hdr):
            ex_names, _, _ = _extract_bound_names_and_types(ex_hdr)
            shadows.update(ex_names)
            ex_bare = re.sub(r"\([^)]*\)|\{[^}]*\}|\[[^\]]*\]|⦃[^⦄]*⦄", " ", ex_hdr)
            for bm in re.finditer(rf"\b({_U_IDENT})\b", ex_bare, re.UNICODE):
                cand = bm.group(1)
                if cand not in _kw_skip and not cand[0].isupper():
                    shadows.add(cand)
        else:
            ex_lhs = ex_hdr.split(":", 1)[0] if ":" in ex_hdr else ex_hdr
            for bm in re.finditer(rf"\b({_U_IDENT})\b", ex_lhs, re.UNICODE):
                cand = bm.group(1)
                if cand not in _kw_skip and not cand[0].isupper():
                    shadows.add(cand)
    return shadows


def _apply_binder_groups_sequential_g61(
    binder_text: str,
    scoped_atoms: List[str],
    nat_vars: Set[str],
    int_vars: Set[str],
    include_bare: bool = False,
    eviction_snapshots: Optional[List[Tuple[List[str], Set[str], Set[str]]]] = None,
) -> Tuple[List[str], Set[str], Set[str]]:
    """Applies Lean 4 binder groups (and optionally interleaved bare binders)
    strictly left-to-right so intra-binder re-bindings evict earlier guards on
    shadowed variables while preserving hypothesis/Fact atoms for subsequent
    DBM and guard checks."""
    for opener, raw_inner in _extract_binder_items_sequential_g61(
        binder_text, include_bare=include_bare
    ):
        if opener == "[":
            rhs = raw_inner.split(":", 1)[1].strip() if ":" in raw_inner else raw_inner
            m_fact = re.match(r"^Fact\s+(.+)\Z", rhs)
            scoped_atoms.extend(
                _split_positive_conjuncts(m_fact.group(1) if m_fact else rhs)
            )
            continue
        if opener == "bare":
            gb = {raw_inner}
            if eviction_snapshots is not None and scoped_atoms and any(_atom_mentions_any_var(a, gb) for a in scoped_atoms):
                eviction_snapshots.append((list(scoped_atoms), set(nat_vars), set(int_vars)))
            scoped_atoms = [a for a in scoped_atoms if not _atom_mentions_any_var(a, gb)]
            nat_vars = nat_vars - gb
            int_vars = int_vars - gb
            continue
        inner = _strip_binder_default_value_g61(raw_inner)
        if ":" not in inner:
            gb = set(re.findall(rf"\b({_U_IDENT})\b", inner, re.UNICODE))
            if gb:
                if eviction_snapshots is not None and scoped_atoms and any(_atom_mentions_any_var(a, gb) for a in scoped_atoms):
                    eviction_snapshots.append((list(scoped_atoms), set(nat_vars), set(int_vars)))
                scoped_atoms = [a for a in scoped_atoms if not _atom_mentions_any_var(a, gb)]
                nat_vars = nat_vars - gb
                int_vars = int_vars - gb
            continue
        lhs, rhs = inner.split(":", 1)
        rc = rhs.strip()
        is_nat = bool(re.fullmatch(r"(?:Nat|ℕ)", rc))
        is_int = bool(re.fullmatch(r"(?:Int|ℤ)", rc))
        is_prop_hyp = bool(
            re.search(r"<=|>=|≤|≥|<|>|=|≠|!=|\b(?:Summable|HasSum|Pos|NeZero|Fact)\b", rc)
        )
        toks = set(re.findall(rf"\b({_U_IDENT})\b", lhs, re.UNICODE))
        if not is_prop_hyp and toks:
            if eviction_snapshots is not None and scoped_atoms and any(_atom_mentions_any_var(a, toks) for a in scoped_atoms):
                eviction_snapshots.append((list(scoped_atoms), set(nat_vars), set(int_vars)))
            scoped_atoms = [a for a in scoped_atoms if not _atom_mentions_any_var(a, toks)]
            nat_vars = (nat_vars - toks) | (toks if is_nat else set())
            int_vars = (int_vars - toks) | (toks if is_int else set())
        else:
            if is_nat:
                nat_vars = nat_vars | toks
            elif is_int:
                int_vars = int_vars | toks
        scoped_atoms.extend(_split_positive_conjuncts(rc))
    return scoped_atoms, nat_vars, int_vars


def _unwrap_one_forall_step_g61(cur: str) -> Optional[Tuple[str, str]]:
    m = re.match(r"^(?:∀|forall\b)", cur)
    if not m:
        return None
    depth = 0
    comma_idx = -1
    for i in range(m.end(), len(cur)):
        ch = cur[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]⟩}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ",":
            comma_idx = i
            break
    if comma_idx < 0:
        return None
    return cur[m.end() : comma_idx].strip(), _strip_outer_parens(cur[comma_idx + 1 :])


def _extract_scoped_context_with_dbm_snapshots_g61(
    decl: LeanDeclG61,
) -> Tuple[List[str], List[str], Set[str], Set[str], str, List[Tuple[List[str], Set[str], Set[str]]]]:
    """4-layer De Bruijn lexical shadowing eviction that also preserves pre-eviction
    DBM snapshots so outer contradictory hypotheses cannot be silenced by inner shadowing."""
    scoped_atoms: List[str] = []
    nat_vars: Set[str] = set()
    int_vars: Set[str] = set()
    dbm_snapshots: List[Tuple[List[str], Set[str], Set[str]]] = []
    for vc in decl.inherited_vars:
        scoped_atoms, nat_vars, int_vars = _apply_binder_groups_sequential_g61(
            vc, scoped_atoms, nat_vars, int_vars, eviction_snapshots=dbm_snapshots
        )

    scoped_atoms, nat_vars, int_vars = _apply_binder_groups_sequential_g61(
        decl.premises, scoped_atoms, nat_vars, int_vars, eviction_snapshots=dbm_snapshots
    )

    cur = _strip_outer_parens(decl.goal)
    for _ in range(16):
        step = _unwrap_one_forall_step_g61(cur)
        if step is not None:
            binder_part, next_cur = step
            if _extract_binder_groups(binder_part):
                scoped_atoms, nat_vars, int_vars = _apply_binder_groups_sequential_g61(
                    binder_part,
                    scoped_atoms,
                    nat_vars,
                    int_vars,
                    include_bare=True,
                    eviction_snapshots=dbm_snapshots,
                )
            elif ":" in _strip_binder_default_value_g61(binder_part):
                lhs, rhs = _strip_binder_default_value_g61(binder_part).split(":", 1)
                rc = rhs.strip()
                is_nat = bool(re.fullmatch(r"(?:Nat|ℕ)", rc))
                is_int = bool(re.fullmatch(r"(?:Int|ℤ)", rc))
                is_prop_hyp = bool(
                    re.search(r"<=|>=|≤|≥|<|>|=|≠|!=|\b(?:Summable|HasSum|Pos|NeZero|Fact)\b", rc)
                )
                toks = set(re.findall(rf"\b({_U_IDENT})\b", lhs, re.UNICODE))
                if not is_prop_hyp and toks:
                    if scoped_atoms and any(_atom_mentions_any_var(a, toks) for a in scoped_atoms):
                        dbm_snapshots.append((list(scoped_atoms), set(nat_vars), set(int_vars)))
                    scoped_atoms = [a for a in scoped_atoms if not _atom_mentions_any_var(a, toks)]
                    nat_vars = (nat_vars - toks) | (toks if is_nat else set())
                    int_vars = (int_vars - toks) | (toks if is_int else set())
                scoped_atoms.extend(_split_positive_conjuncts(rc))
            else:
                toks = set(re.findall(rf"\b({_U_IDENT})\b", binder_part, re.UNICODE))
                if toks:
                    if scoped_atoms and any(_atom_mentions_any_var(a, toks) for a in scoped_atoms):
                        dbm_snapshots.append((list(scoped_atoms), set(nat_vars), set(int_vars)))
                    scoped_atoms = [a for a in scoped_atoms if not _atom_mentions_any_var(a, toks)]
                    nat_vars = nat_vars - toks
                    int_vars = int_vars - toks
            cur = next_cur
            continue
        ants, tail = _split_top_level_implications(cur)
        if not ants:
            break
        for ant in ants:
            scoped_atoms.extend(_split_positive_conjuncts(ant))
        cur = _strip_outer_parens(tail)

    local_shadows = _collect_let_fun_shadows_g61(cur)
    if decl.kind in {"def", "abbrev"} and decl.body:
        local_shadows |= _collect_let_fun_shadows_g61(decl.body)
    goal_atoms = [a for a in scoped_atoms if not _atom_mentions_any_var(a, local_shadows)]
    return scoped_atoms, goal_atoms, nat_vars, int_vars, cur, dbm_snapshots


def _extract_scoped_context_g61(
    decl: LeanDeclG61,
) -> Tuple[List[str], List[str], Set[str], Set[str], str]:
    """Closes G60-D1 (part 2): 4-layer De Bruijn lexical shadowing eviction:
    section variables -> declaration premises -> leading foralls -> let/fun."""
    scoped_atoms, goal_atoms, nat_vars, int_vars, cur, _ = (
        _extract_scoped_context_with_dbm_snapshots_g61(decl)
    )
    return scoped_atoms, goal_atoms, nat_vars, int_vars, cur


def _parse_linear_side(side: str) -> Optional[Tuple[Optional[str], Fraction]]:
    s = _strip_outer_parens(side)
    num_re = r"(-?\d+(?:\.\d+)?)"
    m = re.fullmatch(num_re, s)
    if m:
        return None, Fraction(m.group(1))
    m = re.fullmatch(rf"({_U_IDENT})", s, re.UNICODE)
    if m:
        return m.group(1), Fraction(0)
    m = re.fullmatch(rf"({_U_IDENT})\s*([+-])\s*{num_re}", s, re.UNICODE)
    if m:
        val = Fraction(m.group(3))
        return m.group(1), (val if m.group(2) == "+" else -val)
    m = re.fullmatch(rf"{num_re}\s*\+\s*({_U_IDENT})", s, re.UNICODE)
    if m:
        return m.group(2), Fraction(m.group(1))
    return None


_AFFINE_TOK_RE_G61 = re.compile(
    rf"\s*(?:(\d+(?:\.\d+)?)|([+\-*()])|({_U_IDENT}))",
    re.UNICODE,
)


def _parse_affine_linear_expr_g61(side: str) -> Optional[Tuple[Dict[str, Fraction], Fraction]]:
    """Parses an affine expression of signed variables and constants (+, -, parens)
    into (var_coeffs, constant_term). Returns None for non-affine syntax."""
    s = side.strip()
    if not s:
        return None
    tokens: List[Tuple[str, str]] = []
    pos = 0
    n_s = len(s)
    while pos < n_s:
        if s[pos].isspace():
            pos += 1
            continue
        m = _AFFINE_TOK_RE_G61.match(s, pos)
        if not m or m.end() == pos:
            return None
        if m.group(1) is not None:
            tokens.append(("NUM", m.group(1)))
        elif m.group(2) is not None:
            tokens.append(("OP", m.group(2)))
        else:
            tokens.append(("ID", m.group(3)))
        pos = m.end()
    if not tokens:
        return None

    idx = 0

    def _parse_expr() -> Optional[Tuple[Dict[str, Fraction], Fraction]]:
        nonlocal idx
        res = _parse_mul()
        if res is None:
            return None
        coeffs, const = res
        while idx < len(tokens) and tokens[idx][0] == "OP" and tokens[idx][1] in {"+", "-"}:
            op = tokens[idx][1]
            idx += 1
            rhs = _parse_mul()
            if rhs is None:
                return None
            r_coeffs, r_const = rhs
            sign = Fraction(1) if op == "+" else Fraction(-1)
            const += sign * r_const
            for k_v, v_c in r_coeffs.items():
                coeffs[k_v] = coeffs.get(k_v, Fraction(0)) + sign * v_c
                if coeffs[k_v] == 0:
                    del coeffs[k_v]
        return coeffs, const

    def _parse_mul() -> Optional[Tuple[Dict[str, Fraction], Fraction]]:
        nonlocal idx
        res = _parse_term()
        if res is None:
            return None
        coeffs, const = res
        while idx < len(tokens) and tokens[idx][0] == "OP" and tokens[idx][1] == "*":
            idx += 1
            rhs = _parse_term()
            if rhs is None:
                return None
            r_coeffs, r_const = rhs
            if not coeffs:
                scale = const
                coeffs = {k_v: scale * v_c for k_v, v_c in r_coeffs.items() if scale * v_c != 0}
                const = scale * r_const
            elif not r_coeffs:
                scale = r_const
                coeffs = {k_v: scale * v_c for k_v, v_c in coeffs.items() if scale * v_c != 0}
                const = const * scale
            else:
                return None
        return coeffs, const

    def _parse_term() -> Optional[Tuple[Dict[str, Fraction], Fraction]]:
        nonlocal idx
        if idx >= len(tokens):
            return None
        kind, val = tokens[idx]
        if kind == "OP" and val in {"+", "-"}:
            idx += 1
            sub = _parse_term()
            if sub is None:
                return None
            sc, scon = sub
            if val == "-":
                return ({k_v: -v_c for k_v, v_c in sc.items()}, -scon)
            return sc, scon
        if kind == "OP" and val == "(":
            idx += 1
            sub = _parse_expr()
            if sub is None or idx >= len(tokens) or tokens[idx] != ("OP", ")"):
                return None
            idx += 1
            return sub
        if kind == "NUM":
            idx += 1
            return {}, Fraction(val)
        if kind == "ID":
            idx += 1
            return {val: Fraction(1)}, Fraction(0)
        return None

    parsed = _parse_expr()
    if parsed is None or idx != len(tokens):
        return None
    return parsed


_NEG_OP_FLIP_G61: Dict[str, str] = {
    "<=": ">",
    "≤": ">",
    "<": ">=",
    ">=": "<",
    "≥": "<",
    ">": "<=",
    "=": "!=",
    "!=": "=",
    "≠": "=",
}


def _unwrap_negated_atom_g61(atom: str) -> Tuple[str, bool]:
    """Strips leading logical negation ('¬' / 'Not') around a comparison atom."""
    cur = _strip_outer_parens(atom)
    negated = False
    while True:
        if cur.startswith("¬"):
            negated = not negated
            cur = _strip_outer_parens(cur[1:].strip())
            continue
        m_not = re.match(r"^Not(?=[\s(])", cur)
        if m_not:
            negated = not negated
            cur = _strip_outer_parens(cur[m_not.end() :].strip())
            continue
        break
    return cur, negated


def detect_exact_int_dbm_vacuity_g61(
    positive_atoms: Sequence[str],
    nat_vars: Set[str],
    int_vars: Set[str],
) -> List[Tuple[str, str]]:
    """Closes G60-D3: Exact arbitrary-precision Fraction DBM with:
      1) Implicit 0 <= n edge for every Nat variable;
      2) Discrete strict tightening (a < b => a + 1 <= b, i.e. a - b <= -1);
      3) Two-sided linear offsets (x + c1 <= y + c2);
      4) Bellman-Ford negative-cycle detection;
      5) Equality/disequality contradiction detection (x != x, x = y and x != y,
         or x <= y and y <= x and x != y via all-pairs difference bounds)."""
    ZERO = "__ZERO__"
    discrete_vars = nat_vars | int_vars
    edges: List[Tuple[str, str, Fraction, int]] = []
    nodes: Set[str] = {ZERO}
    diseqs: List[Tuple[str, str, Fraction]] = []

    def _add_edge(u: str, v: str, c: Fraction, st: int) -> None:
        nodes.add(u)
        nodes.add(v)
        edges.append((u, v, c, st))

    for nv in sorted(nat_vars):
        _add_edge(ZERO, nv, Fraction(0), 0)

    op_split = re.compile(r"(<=|>=|≤|≥|!=|≠|<|>|=)")
    expanded_pairs: List[Tuple[str, str, str, str]] = []
    for atom in positive_atoms:
        inner_atom, is_negated = _unwrap_negated_atom_g61(atom)
        parts = op_split.split(inner_atom)
        if len(parts) < 3 or len(parts) % 2 == 0:
            continue
        if is_negated:
            if len(parts) != 3:
                continue
            flipped = _NEG_OP_FLIP_G61.get(parts[1].strip())
            if flipped is None:
                continue
            expanded_pairs.append((atom, parts[0].strip(), flipped, parts[2].strip()))
        else:
            for k in range((len(parts) - 1) // 2):
                expanded_pairs.append((atom, parts[2 * k].strip(), parts[2 * k + 1].strip(), parts[2 * k + 2].strip()))
    for atom, lhs_s, op, rhs_s in expanded_pairs:
        la = _parse_affine_linear_expr_g61(lhs_s)
        ra = _parse_affine_linear_expr_g61(rhs_s)
        if la is None or ra is None:
            continue
        l_vars, l_const = la
        r_vars, r_const = ra
        # On Nat, subtraction is truncated; avoid interpreting negative variable
        # coefficients (e.g. 'n - m >= 0') as exact integer subtraction.
        if any(c < 0 for c in l_vars.values()) or any(c < 0 for c in r_vars.values()):
            if any(var_name in nat_vars for var_name in (set(l_vars) | set(r_vars))):
                continue
        diff_vars: Dict[str, Fraction] = dict(l_vars)
        for k_v, v_c in r_vars.items():
            diff_vars[k_v] = diff_vars.get(k_v, Fraction(0)) - v_c
            if diff_vars[k_v] == 0:
                del diff_vars[k_v]
        diff_c = r_const - l_const
        if len(diff_vars) == 0:
            u, v = ZERO, ZERO
        elif len(diff_vars) == 1:
            only_v, only_c = next(iter(diff_vars.items()))
            if only_c > 0:
                u, v = only_v, ZERO
                diff_c = diff_c / only_c
            elif only_c < 0:
                u, v = ZERO, only_v
                diff_c = diff_c / (-only_c)
            else:
                continue
        elif len(diff_vars) == 2:
            items = list(diff_vars.items())
            (v1, c1), (v2, c2) = items[0], items[1]
            if c1 > 0 and c2 == -c1:
                u, v = v1, v2
                diff_c = diff_c / c1
            elif c1 < 0 and c2 == -c1:
                u, v = v2, v1
                diff_c = diff_c / (-c1)
            else:
                continue
        else:
            continue

        if op in {"!=", "≠"}:
            nodes.add(u)
            nodes.add(v)
            if u == v and diff_c == 0:
                w = u if u != ZERO else lhs_s
                return [(w, f"Direct disequality self-contradiction '{atom}'")]
            diseqs.append((u, v, diff_c))
            continue

        is_disc = (
            (u in discrete_vars or u == ZERO)
            and (v in discrete_vars or v == ZERO)
            and (u != ZERO or v != ZERO)
        )
        if op == "=":
            if is_disc:
                _add_edge(u, v, Fraction(math.floor(diff_c)), 0)
                _add_edge(v, u, Fraction(math.floor(-diff_c)), 0)
            else:
                _add_edge(u, v, diff_c, 0)
                _add_edge(v, u, -diff_c, 0)
        elif op in {"<=", "≤"}:
            if is_disc:
                _add_edge(u, v, Fraction(math.floor(diff_c)), 0)
            else:
                _add_edge(u, v, diff_c, 0)
        elif op == "<":
            if is_disc:
                tight = diff_c - 1 if diff_c.denominator == 1 else Fraction(math.floor(diff_c))
                _add_edge(u, v, tight, 0)
            else:
                _add_edge(u, v, diff_c, -1)
        elif op in {">=", "≥"}:
            if is_disc:
                _add_edge(v, u, Fraction(math.floor(-diff_c)), 0)
            else:
                _add_edge(v, u, -diff_c, 0)
        elif op == ">":
            if is_disc:
                neg_c = -diff_c
                tight = neg_c - 1 if neg_c.denominator == 1 else Fraction(math.floor(neg_c))
                _add_edge(v, u, tight, 0)
            else:
                _add_edge(v, u, -diff_c, -1)

    if not edges and not diseqs:
        return []

    def _lt(a: Tuple[Fraction, int], b: Tuple[Fraction, int]) -> bool:
        return (a[0] < b[0]) if a[0] != b[0] else (a[1] < b[1])

    if edges:
        dist: Dict[str, Tuple[Fraction, int]] = {nd: (Fraction(0), 0) for nd in nodes}
        for _ in range(len(nodes) - 1):
            changed = False
            for u, v, c, st in edges:
                cand = (dist[v][0] + c, dist[v][1] + st)
                if _lt(cand, dist[u]):
                    dist[u] = cand
                    changed = True
            if not changed:
                break
        for u, v, c, st in edges:
            cand = (dist[v][0] + c, dist[v][1] + st)
            if _lt(cand, dist[u]):
                w = u if u != ZERO else v
                return [
                    (
                        w,
                        f"Exact Fraction/Int DBM negative-cycle UNSAT involving '{w}' ({u} - {v} <= {c}, strict={st < 0})",
                    )
                ]

    if diseqs and edges:
        node_list = sorted(nodes)
        idx_map = {nd: i for i, nd in enumerate(node_list)}
        m_n = len(node_list)
        inf_pair: Optional[Tuple[Fraction, int]] = None
        fw: List[List[Optional[Tuple[Fraction, int]]]] = [
            [inf_pair for _ in range(m_n)] for _ in range(m_n)
        ]
        for i in range(m_n):
            fw[i][i] = (Fraction(0), 0)
        for u, v, c, st in edges:
            iu, iv = idx_map[u], idx_map[v]
            cand = (c, st)
            cur_e = fw[iu][iv]
            if cur_e is None or _lt(cand, cur_e):
                fw[iu][iv] = cand
        for k in range(m_n):
            for i in range(m_n):
                ik = fw[i][k]
                if ik is None:
                    continue
                for j in range(m_n):
                    kj = fw[k][j]
                    if kj is None:
                        continue
                    cand = (ik[0] + kj[0], ik[1] + kj[1])
                    ij = fw[i][j]
                    if ij is None or _lt(cand, ij):
                        fw[i][j] = cand
        for u, v, c in diseqs:
            iu, iv = idx_map[u], idx_map[v]
            uv = fw[iu][iv]
            vu = fw[iv][iu]
            if uv is not None and vu is not None:
                if uv[0] == c and uv[1] == 0 and vu[0] == -c and vu[1] == 0:
                    w = u if u != ZERO else v
                    return [
                        (
                            w,
                            f"DBM equality-disequality contradiction: constraints entail {u} - {v} = {c}, contradicting {u} - {v} != {c}",
                        )
                    ]

    return []


def _is_literal_zero_term(term: str) -> bool:
    t = _strip_outer_parens(term)
    return t in {"0", "0.0"} or bool(re.fullmatch(r"0\s*:\s*[^)]+", t))


def _is_positive_numeric_literal(expr: str) -> bool:
    t = _strip_outer_parens(expr)
    mt = re.fullmatch(r"([0-9]+(?:\.[0-9]+)?)\s*:\s*[^)]+", t)
    if mt:
        t = mt.group(1)
    if re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", t):
        return Fraction(t) > 0
    return False


def _split_top_binop(expr: str, op_ch: str) -> Optional[Tuple[str, str]]:
    s = _strip_outer_parens(expr)
    depth = 0
    for i, ch in enumerate(s):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]⟩}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == op_ch and i > 0 and i + 1 < len(s):
            return s[:i].strip(), s[i + 1 :].strip()
    return None


def _expr_has_nonneg_guard_g61(
    positive_atoms: Sequence[str], expr: str, nat_vars: Set[str], depth: int = 0
) -> bool:
    if depth > 6:
        return False
    s = _strip_outer_parens(expr)
    if s in nat_vars or _is_literal_zero_term(s) or _is_positive_numeric_literal(s):
        return True
    if re.match(r"^Real\.exp\b", s):
        return True
    e = re.escape(s)
    pats = [
        rf"(?:^|\s)0\s*(?:≤|<=|<)\s*{e}(?:\Z|\s|\))",
        rf"(?:^|\s){e}\s*(?:≥|>=|>)\s*0(?:\Z|\s|\))",
        rf"\bPos\s+{e}\b",
    ]
    if any(re.search(p, atom) for atom in positive_atoms for p in pats):
        return True
    for op_ch in ("+", "*"):
        sp = _split_top_binop(s, op_ch)
        if sp is not None:
            if _expr_has_nonneg_guard_g61(
                positive_atoms, sp[0], nat_vars, depth + 1
            ) and _expr_has_nonneg_guard_g61(positive_atoms, sp[1], nat_vars, depth + 1):
                return True
    return False


def _expr_has_strict_pos_guard_g61(
    positive_atoms: Sequence[str], expr: str, nat_vars: Set[str], depth: int = 0
) -> bool:
    if depth > 6:
        return False
    s = _strip_outer_parens(expr)
    if _is_positive_numeric_literal(s):
        return True
    if re.match(r"^Real\.exp\b", s):
        return True
    e = re.escape(s)
    pats = [
        rf"(?:^|\s)0\s*<\s*{e}(?:\Z|\s|\))",
        rf"(?:^|\s){e}\s*>\s*0(?:\Z|\s|\))",
        rf"\bPos\s+{e}\b",
    ]
    if any(re.search(p, atom) for atom in positive_atoms for p in pats):
        return True
    sp_add = _split_top_binop(s, "+")
    if sp_add is not None:
        lhs, rhs = sp_add
        if (
            _expr_has_strict_pos_guard_g61(positive_atoms, lhs, nat_vars, depth + 1)
            and _expr_has_nonneg_guard_g61(positive_atoms, rhs, nat_vars, depth + 1)
        ) or (
            _expr_has_nonneg_guard_g61(positive_atoms, lhs, nat_vars, depth + 1)
            and _expr_has_strict_pos_guard_g61(positive_atoms, rhs, nat_vars, depth + 1)
        ):
            return True
    sp_mul = _split_top_binop(s, "*")
    if sp_mul is not None:
        if _expr_has_strict_pos_guard_g61(
            positive_atoms, sp_mul[0], nat_vars, depth + 1
        ) and _expr_has_strict_pos_guard_g61(
            positive_atoms, sp_mul[1], nat_vars, depth + 1
        ):
            return True
    m_diff = re.fullmatch(rf"({_U_IDENT})\s*-\s*({_U_IDENT})", s, re.UNICODE)
    if m_diff:
        a, b = re.escape(m_diff.group(1)), re.escape(m_diff.group(2))
        dpats = [
            rf"(?:^|\s){a}\s*>\s*{b}(?:\Z|\s|\))",
            rf"(?:^|\s){b}\s*<\s*{a}(?:\Z|\s|\))",
        ]
        if any(re.search(p, atom) for atom in positive_atoms for p in dpats):
            return True
    return False


def _expr_has_pos_or_nz_guard_g61(
    positive_atoms: Sequence[str], expr: str, nat_vars: Set[str], depth: int = 0
) -> bool:
    if depth > 6:
        return False
    s = _strip_outer_parens(expr)
    if _expr_has_strict_pos_guard_g61(positive_atoms, s, nat_vars, depth + 1):
        return True
    e = re.escape(s)
    pats = [
        rf"(?:^|\s){e}\s*(?:≠|!=)\s*0(?:\Z|\s|\))",
        rf"(?:^|\s)0\s*(?:≠|!=)\s*{e}(?:\Z|\s|\))",
        rf"\bNeZero\s+\(?\s*{e}\s*\)?",
    ]
    if any(re.search(p, atom) for atom in positive_atoms for p in pats):
        return True
    m_diff = re.fullmatch(rf"({_U_IDENT})\s*-\s*({_U_IDENT})", s, re.UNICODE)
    if m_diff:
        a, b = re.escape(m_diff.group(1)), re.escape(m_diff.group(2))
        dpats = [
            rf"(?:^|\s){a}\s*(?:≠|!=|>|<)\s*{b}(?:\Z|\s|\))",
            rf"(?:^|\s){b}\s*(?:≠|!=|>|<)\s*{a}(?:\Z|\s|\))",
        ]
        if any(re.search(p, atom) for atom in positive_atoms for p in dpats):
            return True
    sp_pow = _split_top_binop(s, "^")
    if sp_pow is not None:
        if _expr_has_pos_or_nz_guard_g61(positive_atoms, sp_pow[0], nat_vars, depth + 1):
            return True
    sp_mul = _split_top_binop(s, "*")
    if sp_mul is not None:
        if _expr_has_pos_or_nz_guard_g61(
            positive_atoms, sp_mul[0], nat_vars, depth + 1
        ) and _expr_has_pos_or_nz_guard_g61(
            positive_atoms, sp_mul[1], nat_vars, depth + 1
        ):
            return True
    return False


def _expr_has_order_guard_g61(
    positive_atoms: Sequence[str], a: str, b: str, nat_vars: Set[str]
) -> bool:
    sa = _strip_outer_parens(a)
    sb = _strip_outer_parens(b)
    if _is_literal_zero_term(sb):
        return True
    ea = re.escape(sa)
    eb = re.escape(sb)
    pats = [
        rf"(?:^|\s){eb}\s*(?:≤|<=|<)\s*{ea}(?:\Z|\s|\))",
        rf"(?:^|\s){ea}\s*(?:≥|>=|>)\s*{eb}(?:\Z|\s|\))",
    ]
    if any(re.search(p, atom) for atom in positive_atoms for p in pats):
        return True
    if sb == "1" and _expr_has_strict_pos_guard_g61(positive_atoms, sa, nat_vars):
        return True
    return False


def _scan_unary_call_or_dot_g61(
    sig: str, qual_fn: str, dot_method: str
) -> List[Tuple[int, str]]:
    """Scans qualified calls, bare id.method, AND parenthesized (expr).method."""
    hits: List[Tuple[int, str]] = []
    n = len(sig)
    for m in re.finditer(rf"\b{re.escape(qual_fn)}\b", sig):
        i = m.end()
        while i < n and sig[i].isspace():
            i += 1
        if i >= n:
            continue
        if sig[i] == "(":
            eg = _skip_balanced_group(sig, i)
            if eg > i:
                hits.append((m.start(), sig[i + 1 : eg - 1].strip()))
        else:
            mi = re.match(rf"({_U_IDENT}|-?\d+)", sig[i:], re.UNICODE)
            if mi:
                hits.append((m.start(), mi.group(1)))
    for m in re.finditer(rf"({_U_IDENT})\.{re.escape(dot_method)}\b", sig, re.UNICODE):
        if m.group(1) not in {"Int", "Real", "Nat", "Complex", "Polynomial"}:
            hits.append((m.start(), m.group(1)))
    for m in re.finditer(rf"\)\.{re.escape(dot_method)}\b", sig):
        close_pos = m.start()
        depth = 0
        p = close_pos
        while p >= 0:
            if sig[p] == ")":
                depth += 1
            elif sig[p] == "(":
                depth -= 1
                if depth == 0:
                    inner = sig[p + 1 : close_pos].strip()
                    if inner:
                        hits.append((p, inner))
                    break
            p -= 1
    return hits


def _scan_nat_sub_calls_g61(sig: str) -> List[Tuple[int, str, str]]:
    hits: List[Tuple[int, str, str]] = []
    n = len(sig)

    def _read_arg(pos: int) -> Optional[Tuple[str, int]]:
        while pos < n and sig[pos].isspace():
            pos += 1
        if pos >= n:
            return None
        if sig[pos] == "(":
            eg = _skip_balanced_group(sig, pos)
            if eg > pos:
                return sig[pos + 1 : eg - 1].strip(), eg
            return None
        mi = re.match(rf"({_U_IDENT}|\d+)", sig[pos:], re.UNICODE)
        if mi:
            return mi.group(1), pos + len(mi.group(1))
        return None

    for m in re.finditer(r"\bNat\.sub\b", sig):
        a1 = _read_arg(m.end())
        if a1 is None:
            continue
        a2 = _read_arg(a1[1])
        if a2 is None:
            continue
        hits.append((m.start(), a1[0], a2[0]))
    return hits


def _scan_infix_nat_subs_g61(text: str, nat_vars: Set[str]) -> List[Tuple[int, str, str]]:
    """Closes G60-D2 (part 1): catches bare AND compound Nat subtractions:
    n - m, n - (m + 1), (n + 1) - k, 0 - n."""
    if not nat_vars:
        return []
    hits: List[Tuple[int, str, str]] = []
    n = len(text)
    i = 0
    while i < n:
        if text[i] == "-":
            prev_ch = text[i - 1] if i > 0 else ""
            next_ch = text[i + 1] if i + 1 < n else ""
            if next_ch == ">" or prev_ch == "<":
                i += 1
                continue
            lk = i - 1
            while lk >= 0 and text[lk].isspace():
                lk -= 1
            if lk < 0:
                i += 1
                continue
            lhs_expr = ""
            lhs_start = lk
            if text[lk] == ")":
                depth = 0
                p = lk
                while p >= 0:
                    if text[p] == ")":
                        depth += 1
                    elif text[p] == "(":
                        depth -= 1
                        if depth == 0:
                            lhs_expr = text[p + 1 : lk].strip()
                            lhs_start = p
                            break
                    p -= 1
            elif _is_ident_char(text[lk]):
                p = lk
                while p >= 0 and _is_ident_char(text[p]):
                    p -= 1
                lhs_expr = text[p + 1 : lk + 1].strip()
                lhs_start = p + 1
            else:
                i += 1
                continue
            rk = i + 1
            while rk < n and text[rk].isspace():
                rk += 1
            if rk >= n:
                i += 1
                continue
            rhs_expr = ""
            if text[rk] == "(":
                eg = _skip_balanced_group(text, rk)
                if eg > rk:
                    rhs_expr = text[rk + 1 : eg - 1].strip()
            else:
                mr = re.match(rf"({_U_IDENT}|\d+)", text[rk:], re.UNICODE)
                if mr:
                    rhs_expr = mr.group(1)
            if lhs_expr and rhs_expr:
                lhs_toks = set(re.findall(rf"\b({_U_IDENT})\b", lhs_expr, re.UNICODE))
                rhs_toks = set(re.findall(rf"\b({_U_IDENT})\b", rhs_expr, re.UNICODE))
                if (lhs_toks & nat_vars) or (lhs_expr == "0" and (rhs_toks & nat_vars)):
                    hits.append((lhs_start, lhs_expr, rhs_expr))
        i += 1
    return hits


def _scan_tsum_calls_g61(sig: str) -> List[Tuple[int, str]]:
    """Closes G60-D2 (part 2): catches tsum f, tsum (fun n => ...), and ∑' n, ..."""
    hits: List[Tuple[int, str]] = []
    n = len(sig)
    for m in re.finditer(r"\btsum\b", sig):
        i = m.end()
        while i < n and sig[i].isspace():
            i += 1
        if i >= n:
            continue
        if sig[i] == "(":
            eg = _skip_balanced_group(sig, i)
            inner = sig[i + 1 : eg - 1].strip() if eg > i else ""
            if inner.startswith("fun") or inner.startswith("λ"):
                hits.append((m.start(), ""))
            else:
                tok = inner.split()[0] if inner.split() else ""
                hits.append((m.start(), tok))
        else:
            mi = re.match(rf"({_U_IDENT})", sig[i:], re.UNICODE)
            if mi:
                hits.append((m.start(), mi.group(1)))
    for m in re.finditer(r"∑'\s*[^,\n]+,\s*([^\n\)]+)", sig, re.UNICODE):
        body = m.group(1).strip()
        mf = re.match(rf"({_U_IDENT})", body, re.UNICODE)
        hits.append((m.start(), mf.group(1) if mf else ""))
    return hits


def _scan_div_inv_zpow_g61(sig: str) -> List[Tuple[int, str, str]]:
    """Closes G60-D2 (part 3): catches /, ⁻¹, Inv.inv, .inv, HDiv.hDiv, Div.div,
    and general negative zpow ^ (-k) for both bare and parenthesized bases."""
    hits: List[Tuple[int, str, str]] = []
    i = 0
    n = len(sig)
    while i < n:
        if sig[i] == "/":
            prev_ch = sig[i - 1] if i > 0 else ""
            next_ch = sig[i + 1] if i + 1 < n else ""
            if prev_ch in {"\\", "-"} or next_ch in {"\\", "-"}:
                i += 1
                continue
            j = i + 1
            while j < n and sig[j].isspace():
                j += 1
            if j < n:
                if sig[j] == "(":
                    eg = _skip_balanced_group(sig, j)
                    if eg > j:
                        denom = sig[j + 1 : eg - 1].strip()
                        if not _is_positive_numeric_literal(denom):
                            hits.append((i, denom, "div"))
                        i = eg
                        continue
                else:
                    mt = re.match(rf"({_U_IDENT}|\d+(?:\.\d+)?)", sig[j:], re.UNICODE)
                    if mt:
                        denom = mt.group(1)
                        if not _is_positive_numeric_literal(denom):
                            hits.append((i, denom, "div"))
                        i = j + len(denom)
                        continue
        i += 1

    for m in re.finditer(r"⁻¹", sig):
        pos = m.start()
        k = pos - 1
        while k >= 0 and sig[k].isspace():
            k -= 1
        if k < 0:
            continue
        if sig[k] == ")":
            depth = 0
            p = k
            while p >= 0:
                if sig[p] == ")":
                    depth += 1
                elif sig[p] == "(":
                    depth -= 1
                    if depth == 0:
                        denom = sig[p + 1 : k].strip()
                        if not _is_positive_numeric_literal(denom):
                            hits.append((pos, denom, "inv"))
                        break
                p -= 1
        else:
            p = k
            while p >= 0 and (_is_ident_char(sig[p]) or sig[p] == "."):
                p -= 1
            denom = sig[p + 1 : k + 1].strip()
            if denom and not _is_positive_numeric_literal(denom):
                hits.append((pos, denom, "inv"))

    for off, arg in _scan_unary_call_or_dot_g61(sig, "Inv.inv", "inv"):
        if not _is_positive_numeric_literal(arg):
            hits.append((off, arg, "inv"))

    neg_exp_re = re.compile(r"\^\s*\(\s*-\s*([1-9]\d*)(?:\s*:\s*[^)]+)?\s*\)")
    for m in neg_exp_re.finditer(sig):
        k = m.start() - 1
        while k >= 0 and sig[k].isspace():
            k -= 1
        if k < 0:
            continue
        base = ""
        base_start = k
        if sig[k] == ")":
            depth = 0
            p = k
            while p >= 0:
                if sig[p] == ")":
                    depth += 1
                elif sig[p] == "(":
                    depth -= 1
                    if depth == 0:
                        base = sig[p + 1 : k].strip()
                        base_start = p
                        break
                p -= 1
        else:
            p = k
            while p >= 0 and _is_ident_char(sig[p]):
                p -= 1
            base = sig[p + 1 : k + 1].strip()
            base_start = p + 1
        if base and not _is_positive_numeric_literal(base):
            hits.append((base_start, base, "zpow"))

    for m in re.finditer(
        rf"\bzpow\s+(\([^)]+\)|{_U_IDENT})\s+\(\s*-\s*([1-9]\d*)(?:\s*:\s*[^)]+)?\s*\)",
        sig,
        re.UNICODE,
    ):
        base = _strip_outer_parens(m.group(1))
        if base and not _is_positive_numeric_literal(base):
            hits.append((m.start(), base, "zpow"))

    def _read_arg(pos: int) -> Optional[Tuple[str, int]]:
        while pos < n and sig[pos].isspace():
            pos += 1
        if pos >= n:
            return None
        if sig[pos] == "(":
            eg = _skip_balanced_group(sig, pos)
            if eg > pos:
                return sig[pos + 1 : eg - 1].strip(), eg
            return None
        mi = re.match(rf"({_U_IDENT}|\d+(?:\.\d+)?)", sig[pos:], re.UNICODE)
        if mi:
            return mi.group(1), pos + len(mi.group(1))
        return None

    for m in re.finditer(r"\b(?:HDiv\.hDiv|Div\.div)\b", sig):
        a1 = _read_arg(m.end())
        if a1 is None:
            continue
        a2 = _read_arg(a1[1])
        if a2 is None:
            continue
        if not _is_positive_numeric_literal(a2[0]):
            hits.append((m.start(), a2[0], "hdiv"))

    return hits


class ProofGateG61Auditor:
    """Hardened ProofGate G6.1 static auditor closing G60-D1..D3."""

    def audit_source(self, src: str) -> AuditReportG61:
        clean = strip_lean4_comments_and_strings_g61(src)
        decls = split_lean4_declarations_g61(clean)
        findings: List[AuditFindingG61] = []
        counts = {
            "dbm_vacuity_hits": 0,
            "log_strict_pos_hits": 0,
            "sqrt_nonneg_hits": 0,
            "int_tonat_hits": 0,
            "nat_pred_hits": 0,
            "nat_sub_hits": 0,
            "nat_infix_sub_hits": 0,
            "tsum_junk_hits": 0,
            "poly_zero_hits": 0,
            "div_inv_zpow_hits": 0,
            "vacuous_goal_hits": 0,
        }

        for decl in decls:
            scan_text = (
                decl.signature + "\n" + decl.body
                if decl.kind in {"def", "abbrev"}
                else decl.signature
            )
            scan_offsets = _build_line_offsets(scan_text)
            prem_atoms, goal_atoms, nat_vars, int_vars, concl, dbm_snapshots = (
                _extract_scoped_context_with_dbm_snapshots_g61(decl)
            )

            dbm_hits = detect_exact_int_dbm_vacuity_g61(prem_atoms, nat_vars, int_vars)
            if not dbm_hits:
                for snap_atoms, snap_nats, snap_ints in dbm_snapshots:
                    dbm_hits = detect_exact_int_dbm_vacuity_g61(
                        snap_atoms, snap_nats, snap_ints
                    )
                    if dbm_hits:
                        break
            for _, reason in dbm_hits:
                counts["dbm_vacuity_hits"] += 1
                findings.append(
                    AuditFindingG61(
                        rule_id="ExactIntFractionDBMVacuityGuardV2",
                        severity="BLOCK",
                        line_no=decl.start_line,
                        decl_name=decl.name,
                        detail=f"[{decl.name}] {reason}",
                        cwe="CWE-570",
                    )
                )

            for off, arg in _scan_unary_call_or_dot_g61(scan_text, "Real.log", "log"):
                if not _expr_has_strict_pos_guard_g61(goal_atoms, arg, nat_vars):
                    counts["log_strict_pos_hits"] += 1
                    findings.append(
                        AuditFindingG61(
                            rule_id="RealLogStrictPosGuardV6",
                            severity="BLOCK",
                            line_no=_offset_to_line(scan_offsets, decl.start_line, off),
                            decl_name=decl.name,
                            detail=f"[{decl.name}] Unguarded Real.log on '{arg}' (shadowed or missing 0 < {arg})",
                            cwe="CWE-682",
                        )
                    )

            for off, arg in _scan_unary_call_or_dot_g61(scan_text, "Real.sqrt", "sqrt"):
                if not _expr_has_nonneg_guard_g61(goal_atoms, arg, nat_vars):
                    counts["sqrt_nonneg_hits"] += 1
                    findings.append(
                        AuditFindingG61(
                            rule_id="RealSqrtNonNegGuardV3",
                            severity="BLOCK",
                            line_no=_offset_to_line(scan_offsets, decl.start_line, off),
                            decl_name=decl.name,
                            detail=f"[{decl.name}] Unguarded Real.sqrt on '{arg}'",
                            cwe="CWE-682",
                        )
                    )

            for off, arg in _scan_unary_call_or_dot_g61(scan_text, "Int.toNat", "toNat"):
                if not _expr_has_nonneg_guard_g61(goal_atoms, arg, nat_vars):
                    counts["int_tonat_hits"] += 1
                    findings.append(
                        AuditFindingG61(
                            rule_id="IntToNatExprGuardV6",
                            severity="BLOCK",
                            line_no=_offset_to_line(scan_offsets, decl.start_line, off),
                            decl_name=decl.name,
                            detail=f"[{decl.name}] Unguarded Int.toNat on '{arg}'",
                            cwe="CWE-681",
                        )
                    )

            for off, arg in _scan_unary_call_or_dot_g61(scan_text, "Nat.pred", "pred"):
                if not _expr_has_pos_or_nz_guard_g61(goal_atoms, arg, nat_vars):
                    counts["nat_pred_hits"] += 1
                    findings.append(
                        AuditFindingG61(
                            rule_id="NatPredUnderflowGuardV1",
                            severity="BLOCK",
                            line_no=_offset_to_line(scan_offsets, decl.start_line, off),
                            decl_name=decl.name,
                            detail=f"[{decl.name}] Unguarded Nat.pred on '{arg}' (truncates 0 -> 0)",
                            cwe="CWE-191",
                        )
                    )

            for off, a, b in _scan_nat_sub_calls_g61(scan_text):
                if not _expr_has_order_guard_g61(goal_atoms, a, b, nat_vars):
                    counts["nat_sub_hits"] += 1
                    findings.append(
                        AuditFindingG61(
                            rule_id="NatSubExprGuardV6",
                            severity="BLOCK",
                            line_no=_offset_to_line(scan_offsets, decl.start_line, off),
                            decl_name=decl.name,
                            detail=f"[{decl.name}] Unguarded Nat.sub '{a}' '{b}'",
                            cwe="CWE-191",
                        )
                    )

            for off, a, b in _scan_infix_nat_subs_g61(scan_text, nat_vars):
                if not _expr_has_order_guard_g61(goal_atoms, a, b, nat_vars):
                    counts["nat_infix_sub_hits"] += 1
                    findings.append(
                        AuditFindingG61(
                            rule_id="NatInfixSubGuardV2",
                            severity="BLOCK",
                            line_no=_offset_to_line(scan_offsets, decl.start_line, off),
                            decl_name=decl.name,
                            detail=f"[{decl.name}] Unguarded infix Nat subtraction '{a} - {b}'",
                            cwe="CWE-191",
                        )
                    )

            for off, fn_hint in _scan_tsum_calls_g61(scan_text):
                if not any(
                    re.search(r"\b(?:Summable|HasSum)\b", a)
                    and (not fn_hint or fn_hint in a)
                    for a in goal_atoms
                ):
                    counts["tsum_junk_hits"] += 1
                    findings.append(
                        AuditFindingG61(
                            rule_id="JunkTsumGuardV2",
                            severity="BLOCK",
                            line_no=_offset_to_line(scan_offsets, decl.start_line, off),
                            decl_name=decl.name,
                            detail=f"[{decl.name}] Unguarded tsum/lambda series without Summable/HasSum",
                            cwe="CWE-682",
                        )
                    )

            for off, pv in (
                _scan_unary_call_or_dot_g61(scan_text, "Polynomial.natDegree", "natDegree")
                + _scan_unary_call_or_dot_g61(
                    scan_text, "Polynomial.leadingCoeff", "leadingCoeff"
                )
            ):
                if not _expr_has_pos_or_nz_guard_g61(goal_atoms, pv, nat_vars):
                    counts["poly_zero_hits"] += 1
                    findings.append(
                        AuditFindingG61(
                            rule_id="PolyZeroGuardV2",
                            severity="BLOCK",
                            line_no=_offset_to_line(scan_offsets, decl.start_line, off),
                            decl_name=decl.name,
                            detail=f"[{decl.name}] Unguarded Polynomial op on '{pv}' without {pv} != 0",
                            cwe="CWE-682",
                        )
                    )

            for off, denom, kind in _scan_div_inv_zpow_g61(scan_text):
                if _is_literal_zero_term(denom) or not _expr_has_pos_or_nz_guard_g61(
                    goal_atoms, denom, nat_vars
                ):
                    counts["div_inv_zpow_hits"] += 1
                    rule_map = {
                        "div": "DivZeroJunkGuardV5",
                        "inv": "InvZeroJunkGuardV3",
                        "zpow": "ZPowNegJunkGuardV2",
                        "hdiv": "HDivZeroJunkGuardV2",
                    }
                    findings.append(
                        AuditFindingG61(
                            rule_id=rule_map[kind],
                            severity="BLOCK",
                            line_no=_offset_to_line(scan_offsets, decl.start_line, off),
                            decl_name=decl.name,
                            detail=f"[{decl.name}] Unguarded {kind} on '{denom}' (Lean 4 junk-0)",
                            cwe="CWE-369",
                        )
                    )

            if _strip_outer_parens(concl) == "True":
                counts["vacuous_goal_hits"] += 1
                findings.append(
                    AuditFindingG61(
                        rule_id="VacuousGoalGuardV4",
                        severity="BLOCK",
                        line_no=decl.start_line,
                        decl_name=decl.name,
                        detail=f"[{decl.name}] Conclusion is trivially True",
                        cwe="CWE-570",
                    )
                )

        verdict = "ACCEPT" if not findings else "REJECT"
        return AuditReportG61(
            verdict=verdict,
            findings=findings,
            decl_count=len(decls),
            metrics=counts,
        )


def _jacobi_eig_full(
    sym: Sequence[Sequence[float]], max_iters: int = 160
) -> Tuple[List[float], List[List[float]]]:
    m = len(sym)
    if m == 0:
        return [], []
    if m == 1:
        return [float(sym[0][0])], [[1.0]]
    a = [[float(sym[i][j]) for j in range(m)] for i in range(m)]
    v = [[1.0 if i == j else 0.0 for j in range(m)] for i in range(m)]
    for _ in range(max_iters):
        p, q, max_off = 0, 1, 0.0
        for i in range(m):
            for j in range(i + 1, m):
                val = abs(a[i][j])
                if val > max_off:
                    max_off, p, q = val, i, j
        if max_off < 1e-13:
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
        for k in range(m):
            vkp, vkq = v[k][p], v[k][q]
            v[k][p] = c * vkp + s * vkq
            v[k][q] = -s * vkp + c * vkq
    return [a[i][i] for i in range(m)], v


def _normalize_and_certify_psd_g61(
    kernel_matrix: Sequence[Sequence[float]],
    psd_tol: float = 1e-7,
) -> Tuple[bool, str, List[int], List[List[float]], List[float], float]:
    """Closes G60-D4: Clamp-free Cauchy-Schwarz PSD certification with
    zero-preserving norm mask (no silent [-1, 1] clamping)."""
    n = len(kernel_matrix)
    if n == 0:
        return False, "empty_matrix", [], [], [], 0.0
    for i in range(n):
        if len(kernel_matrix[i]) != n:
            return False, "non_square_matrix", [], [], [], 0.0
        di = float(kernel_matrix[i][i])
        if not math.isfinite(di):
            return False, "non_finite_diag", [], [], [], 0.0
        if di < -psd_tol:
            return False, f"negative_diagonal_{di:.4e}", [], [], [], di

    active_idx = [i for i in range(n) if float(kernel_matrix[i][i]) > 1e-12]
    zero_idx = [i for i in range(n) if float(kernel_matrix[i][i]) <= 1e-12]
    for zi in zero_idx:
        for j in range(n):
            if abs(float(kernel_matrix[zi][j])) > 1e-9 or abs(float(kernel_matrix[j][zi])) > 1e-9:
                return False, f"cauchy_schwarz_zero_norm_violation_row_{zi}", active_idx, [], [], -1.0

    m = len(active_idx)
    if m == 0:
        return True, "all_zero_norms", [], [], [], 0.0

    k_sub = [[0.0] * m for _ in range(m)]
    max_asym = 0.0
    for r_i, i in enumerate(active_idx):
        di = float(kernel_matrix[i][i])
        for c_j, j in enumerate(active_idx):
            dj = float(kernel_matrix[j][j])
            denom = math.sqrt(di * dj)
            v_ij = float(kernel_matrix[i][j]) / denom
            v_ji = float(kernel_matrix[j][i]) / denom
            if not (math.isfinite(v_ij) and math.isfinite(v_ji)):
                return False, "non_finite_entry", active_idx, [], [], 0.0
            max_asym = max(max_asym, abs(v_ij - v_ji))
            sym_v = 0.5 * (v_ij + v_ji)
            if abs(sym_v) > 1.0 + 1e-9:
                return (
                    False,
                    f"cauchy_schwarz_violation_{sym_v:.4f}",
                    active_idx,
                    [],
                    [],
                    1.0 - abs(sym_v),
                )
            k_sub[r_i][c_j] = sym_v

    if max_asym > 1e-6:
        return False, "asymmetric_kernel", active_idx, [], [], 0.0

    eigs, _ = _jacobi_eig_full(k_sub)
    min_eig = min(eigs)
    if min_eig < -psd_tol:
        return False, f"non_psd_min_eig_{min_eig:.4e}", active_idx, [], eigs, min_eig
    return True, "ok", active_idx, k_sub, eigs, min_eig


def compute_psd_vas_vendi_g61(
    kernel_matrix: Sequence[Sequence[float]],
    psd_tol: float = 1e-7,
) -> Dict[str, object]:
    """Clamp-free PSD-certified Vendi (VS_1, VS_2, VS_inf), DUR, and
    leave-one-out Vendi Anomaly Score VAS_2 (Pasarkar & Dieng, NeurIPS 2026)."""
    ok, reason, active_idx, k_sub, eigs, min_eig = _normalize_and_certify_psd_g61(
        kernel_matrix, psd_tol=psd_tol
    )
    m = len(active_idx)
    if not ok or m == 0:
        return {
            "psd_valid": ok,
            "reason": reason,
            "active_n": m,
            "vs_1": 0.0,
            "vs_2": 0.0,
            "vs_inf": 0.0,
            "vs2_step": 0,
            "dur": 0.0,
            "dur_pct": 0,
            "min_eig": round(min_eig, 8),
            "vas_2_scores": [],
            "top_anomaly_global_idx": -1,
            "collapse_detected": True,
        }

    pos = [max(0.0, lam) for lam in eigs]
    tr = sum(pos)
    probs = [lam / tr for lam in pos if lam > 1e-12]
    h1 = -sum(p * math.log(p) for p in probs)
    vs_1 = math.exp(h1)
    frob_sq = sum(k_sub[i][j] * k_sub[i][j] for i in range(m) for j in range(m))
    vs_2 = (float(m * m) / frob_sq) if frob_sq > 1e-18 else 0.0
    lam_max = max(pos)
    vs_inf = tr / lam_max if lam_max > 1e-12 else 0.0
    dur = vs_2 / float(m)

    vas_scores: List[float] = []
    for i in range(m):
        if m == 1:
            vas_scores.append(1.0)
            continue
        row_sq = sum(k_sub[i][j] * k_sub[i][j] for j in range(m))
        frob_minus_i = max(1e-18, frob_sq - (2.0 * row_sq - k_sub[i][i] * k_sub[i][i]))
        vs2_minus_i = float((m - 1) * (m - 1)) / frob_minus_i
        vas_scores.append(round(vs_2 - vs2_minus_i, 6))

    top_local = max(range(m), key=lambda idx: (vas_scores[idx], -idx))
    return {
        "psd_valid": True,
        "reason": "ok",
        "active_n": m,
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "vs_inf": round(vs_inf, 6),
        "vs2_step": min(100, int(round(vs_2 * 10.0))),
        "dur": round(dur, 6),
        "dur_pct": min(100, max(0, int(round(dur * 100.0)))),
        "min_eig": round(min_eig, 8),
        "vas_2_scores": vas_scores,
        "top_anomaly_global_idx": active_idx[top_local],
        "collapse_detected": (vs_2 < 3.0) or (dur < 0.50),
    }


def _cosine_gram_from_tokens(token_lists: Sequence[Sequence[str]]) -> List[List[float]]:
    """Guaranteed PSD normalized linear Gram matrix over bag-of-tokens."""
    n = len(token_lists)
    vecs: List[Dict[str, float]] = []
    norms: List[float] = []
    for toks in token_lists:
        counts: Dict[str, float] = {}
        for t in toks:
            counts[t] = counts.get(t, 0.0) + 1.0
        norm = math.sqrt(sum(v * v for v in counts.values()))
        vecs.append(counts)
        norms.append(norm)
    k_mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            if norms[i] <= 1e-12 or norms[j] <= 1e-12:
                val = 1.0 if i == j else 0.0
            else:
                dot = sum(vecs[i][t] * vecs[j].get(t, 0.0) for t in vecs[i])
                val = dot / (norms[i] * norms[j])
            k_mat[i][j] = k_mat[j][i] = val
    return k_mat


def compute_multilevel_proof_kernel_g61(
    proofs: Sequence[Dict[str, Sequence[str]]],
    w_dep: float = 0.50,
    w_tac: float = 0.30,
    w_syn: float = 0.20,
) -> List[List[float]]:
    """Closes G60-D5 (part 1): Nikolaou (2026, arXiv:2611.31811v1) convex PSD
    multi-level proof-similarity kernel: K = w_dep*K_dep + w_tac*K_tac + w_syn*K_syn."""
    n = len(proofs)
    if n == 0:
        return []
    w_sum = w_dep + w_tac + w_syn
    if w_sum <= 0.0:
        raise ValueError("Kernel weights must sum to a positive number")
    wd, wt, ws = w_dep / w_sum, w_tac / w_sum, w_syn / w_sum
    k_dep = _cosine_gram_from_tokens([p.get("deps", ()) for p in proofs])
    k_tac = _cosine_gram_from_tokens([p.get("tactics", ()) for p in proofs])
    k_syn = _cosine_gram_from_tokens([p.get("syntax", ()) for p in proofs])
    return [
        [wd * k_dep[i][j] + wt * k_tac[i][j] + ws * k_syn[i][j] for j in range(n)]
        for i in range(n)
    ]


def compute_gap_score_g61(
    kernel_matrix: Sequence[Sequence[float]],
    psd_tol: float = 1e-7,
) -> Dict[str, object]:
    """Closes G60-D5 (part 2): Yu et al. (2026, arXiv:2610.20162v2) GapScore
    defensibility metric measuring spectral gap and minimum pairwise dissimilarity."""
    ok, reason, active_idx, k_sub, eigs, min_eig = _normalize_and_certify_psd_g61(
        kernel_matrix, psd_tol=psd_tol
    )
    m = len(active_idx)
    if not ok or m == 0:
        return {
            "psd_valid": ok,
            "reason": reason,
            "gap_score": 0.0,
            "min_dissimilarity": 0.0,
            "spectral_gap": 0.0,
        }
    if m == 1:
        return {
            "psd_valid": True,
            "reason": "ok",
            "gap_score": 1.0,
            "min_dissimilarity": 1.0,
            "spectral_gap": 1.0,
        }
    min_dissim = min(
        max(0.0, 1.0 - k_sub[i][j]) for i in range(m) for j in range(i + 1, m)
    )
    sorted_eigs = sorted((max(0.0, e) for e in eigs), reverse=True)
    tr = sum(sorted_eigs)
    spec_gap = (sorted_eigs[0] - sorted_eigs[-1]) / tr if tr > 1e-12 else 0.0
    gap_score = 0.5 * min_dissim + 0.5 * (1.0 - spec_gap)
    return {
        "psd_valid": True,
        "reason": "ok",
        "gap_score": round(gap_score, 6),
        "min_dissimilarity": round(min_dissim, 6),
        "spectral_gap": round(spec_gap, 6),
        "min_eig": round(min_eig, 8),
    }


def select_iterative_schur_lev_g61(
    kernel_matrix: Sequence[Sequence[float]],
    k_select: int,
    ridge_lambda: float = 0.05,
    psd_tol: float = 1e-7,
) -> Dict[str, object]:
    """Closes G60-D5 (part 3): Ma et al. (2026, arXiv:2609.32484v1) iterative
    rank-1 Schur-complement Leverage Score sampling with clamp-free PSD + GapScore."""
    base = compute_psd_vas_vendi_g61(kernel_matrix, psd_tol=psd_tol)
    ok, _, active_idx, k_sub, _, _ = _normalize_and_certify_psd_g61(
        kernel_matrix, psd_tol=psd_tol
    )
    m = len(active_idx)
    if not ok or m == 0:
        return {
            "selected_indices": [],
            "step_trace": [],
            "full_metrics": base,
            "subset_metrics": base,
            "subset_gap": compute_gap_score_g61(kernel_matrix, psd_tol=psd_tol),
        }

    target = max(1, min(k_select, m))
    lam = max(1e-6, float(ridge_lambda))
    r_mat = [[k_sub[i][j] for j in range(m)] for i in range(m)]
    remaining = set(range(m))
    chosen_local: List[int] = []
    step_trace: List[Dict[str, object]] = []

    for step in range(target):
        if step == 0:
            best_i = max(
                remaining,
                key=lambda i: (
                    r_mat[i][i] / (r_mat[i][i] + lam),
                    -sum(k_sub[i][j] * k_sub[i][j] for j in range(m)),
                    -i,
                ),
            )
        else:
            best_i = max(
                remaining,
                key=lambda i: (
                    max(0.0, r_mat[i][i]) / (max(0.0, r_mat[i][i]) + lam),
                    -i,
                ),
            )
        lev_val = max(0.0, r_mat[best_i][best_i]) / (max(0.0, r_mat[best_i][best_i]) + lam)
        chosen_local.append(best_i)
        remaining.remove(best_i)
        step_trace.append(
            {
                "step": step + 1,
                "chosen_global": active_idx[best_i],
                "residual_diag": round(r_mat[best_i][best_i], 6),
                "residual_leverage": round(lev_val, 6),
            }
        )
        denom = max(1e-12, r_mat[best_i][best_i] + lam)
        col_i = [r_mat[u][best_i] for u in range(m)]
        for u in remaining:
            cu = col_i[u]
            if abs(cu) < 1e-15:
                continue
            for v in remaining:
                r_mat[u][v] -= (cu * col_i[v]) / denom

    chosen_global = sorted(active_idx[i] for i in chosen_local)
    sub_mat = [[kernel_matrix[r][c] for c in chosen_global] for r in chosen_global]
    sub_metrics = compute_psd_vas_vendi_g61(sub_mat, psd_tol=psd_tol)
    sub_gap = compute_gap_score_g61(sub_mat, psd_tol=psd_tol)
    return {
        "selected_indices": chosen_global,
        "step_trace": step_trace,
        "full_metrics": base,
        "subset_metrics": sub_metrics,
        "subset_gap": sub_gap,
    }


def proofgate_g61_zerodunder_supermodular_gate_bps(
    g61_audit_ok: int,
    vendi_vs2_step: int,
    dur_pct: int,
    f1_pct: int,
    cs_psd_ok: int,
) -> int:
    """Pure-AST 5-arg ZERO-DUNDER CPython [-5..105] immortal-singleton IS_OP
    supermodular gate: Hostile (-30000) > OOD (-29000) > Policy (-26000) >
    PASS [4200..15760] bps (separation gap = 30200 bps, mixed Hessian = [2,2,2])."""
    k = (0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100)
    ng = (-5,-4,-3,-2,-1)
    hi = (101,102,103,104,105)
    a = g61_audit_ok
    b = vendi_vs2_step
    c = dur_pct
    d = f1_pct
    e = cs_psd_ok
    has_ood = 0
    if not (a is k[0] or a is k[1]):
        if (a is ng[0] or a is ng[1] or a is ng[2] or a is ng[3] or a is ng[4] or a is k[2] or a is k[3] or a is k[4] or a is k[5] or a is k[6] or a is k[7] or a is k[8] or a is k[9] or a is k[10] or a is k[11] or a is k[12] or a is k[13] or a is k[14] or a is k[15] or a is k[16] or a is k[17] or a is k[18] or a is k[19] or a is k[20] or a is k[21] or a is k[22] or a is k[23] or a is k[24] or a is k[25] or a is k[26] or a is k[27] or a is k[28] or a is k[29] or a is k[30] or a is k[31] or a is k[32] or a is k[33] or a is k[34] or a is k[35] or a is k[36] or a is k[37] or a is k[38] or a is k[39] or a is k[40] or a is k[41] or a is k[42] or a is k[43] or a is k[44] or a is k[45] or a is k[46] or a is k[47] or a is k[48] or a is k[49] or a is k[50] or a is k[51] or a is k[52] or a is k[53] or a is k[54] or a is k[55] or a is k[56] or a is k[57] or a is k[58] or a is k[59] or a is k[60] or a is k[61] or a is k[62] or a is k[63] or a is k[64] or a is k[65] or a is k[66] or a is k[67] or a is k[68] or a is k[69] or a is k[70] or a is k[71] or a is k[72] or a is k[73] or a is k[74] or a is k[75] or a is k[76] or a is k[77] or a is k[78] or a is k[79] or a is k[80] or a is k[81] or a is k[82] or a is k[83] or a is k[84] or a is k[85] or a is k[86] or a is k[87] or a is k[88] or a is k[89] or a is k[90] or a is k[91] or a is k[92] or a is k[93] or a is k[94] or a is k[95] or a is k[96] or a is k[97] or a is k[98] or a is k[99] or a is k[100] or a is hi[0] or a is hi[1] or a is hi[2] or a is hi[3] or a is hi[4]):
            has_ood = 1
        else:
            return -30000
    if not (b is k[0] or b is k[1] or b is k[2] or b is k[3] or b is k[4] or b is k[5] or b is k[6] or b is k[7] or b is k[8] or b is k[9] or b is k[10] or b is k[11] or b is k[12] or b is k[13] or b is k[14] or b is k[15] or b is k[16] or b is k[17] or b is k[18] or b is k[19] or b is k[20] or b is k[21] or b is k[22] or b is k[23] or b is k[24] or b is k[25] or b is k[26] or b is k[27] or b is k[28] or b is k[29] or b is k[30] or b is k[31] or b is k[32] or b is k[33] or b is k[34] or b is k[35] or b is k[36] or b is k[37] or b is k[38] or b is k[39] or b is k[40] or b is k[41] or b is k[42] or b is k[43] or b is k[44] or b is k[45] or b is k[46] or b is k[47] or b is k[48] or b is k[49] or b is k[50] or b is k[51] or b is k[52] or b is k[53] or b is k[54] or b is k[55] or b is k[56] or b is k[57] or b is k[58] or b is k[59] or b is k[60] or b is k[61] or b is k[62] or b is k[63] or b is k[64] or b is k[65] or b is k[66] or b is k[67] or b is k[68] or b is k[69] or b is k[70] or b is k[71] or b is k[72] or b is k[73] or b is k[74] or b is k[75] or b is k[76] or b is k[77] or b is k[78] or b is k[79] or b is k[80] or b is k[81] or b is k[82] or b is k[83] or b is k[84] or b is k[85] or b is k[86] or b is k[87] or b is k[88] or b is k[89] or b is k[90] or b is k[91] or b is k[92] or b is k[93] or b is k[94] or b is k[95] or b is k[96] or b is k[97] or b is k[98] or b is k[99] or b is k[100]):
        if (b is ng[0] or b is ng[1] or b is ng[2] or b is ng[3] or b is ng[4] or b is hi[0] or b is hi[1] or b is hi[2] or b is hi[3] or b is hi[4]):
            has_ood = 1
        else:
            return -30000
    if not (c is k[0] or c is k[1] or c is k[2] or c is k[3] or c is k[4] or c is k[5] or c is k[6] or c is k[7] or c is k[8] or c is k[9] or c is k[10] or c is k[11] or c is k[12] or c is k[13] or c is k[14] or c is k[15] or c is k[16] or c is k[17] or c is k[18] or c is k[19] or c is k[20] or c is k[21] or c is k[22] or c is k[23] or c is k[24] or c is k[25] or c is k[26] or c is k[27] or c is k[28] or c is k[29] or c is k[30] or c is k[31] or c is k[32] or c is k[33] or c is k[34] or c is k[35] or c is k[36] or c is k[37] or c is k[38] or c is k[39] or c is k[40] or c is k[41] or c is k[42] or c is k[43] or c is k[44] or c is k[45] or c is k[46] or c is k[47] or c is k[48] or c is k[49] or c is k[50] or c is k[51] or c is k[52] or c is k[53] or c is k[54] or c is k[55] or c is k[56] or c is k[57] or c is k[58] or c is k[59] or c is k[60] or c is k[61] or c is k[62] or c is k[63] or c is k[64] or c is k[65] or c is k[66] or c is k[67] or c is k[68] or c is k[69] or c is k[70] or c is k[71] or c is k[72] or c is k[73] or c is k[74] or c is k[75] or c is k[76] or c is k[77] or c is k[78] or c is k[79] or c is k[80] or c is k[81] or c is k[82] or c is k[83] or c is k[84] or c is k[85] or c is k[86] or c is k[87] or c is k[88] or c is k[89] or c is k[90] or c is k[91] or c is k[92] or c is k[93] or c is k[94] or c is k[95] or c is k[96] or c is k[97] or c is k[98] or c is k[99] or c is k[100]):
        if (c is ng[0] or c is ng[1] or c is ng[2] or c is ng[3] or c is ng[4] or c is hi[0] or c is hi[1] or c is hi[2] or c is hi[3] or c is hi[4]):
            has_ood = 1
        else:
            return -30000
    if not (d is k[0] or d is k[1] or d is k[2] or d is k[3] or d is k[4] or d is k[5] or d is k[6] or d is k[7] or d is k[8] or d is k[9] or d is k[10] or d is k[11] or d is k[12] or d is k[13] or d is k[14] or d is k[15] or d is k[16] or d is k[17] or d is k[18] or d is k[19] or d is k[20] or d is k[21] or d is k[22] or d is k[23] or d is k[24] or d is k[25] or d is k[26] or d is k[27] or d is k[28] or d is k[29] or d is k[30] or d is k[31] or d is k[32] or d is k[33] or d is k[34] or d is k[35] or d is k[36] or d is k[37] or d is k[38] or d is k[39] or d is k[40] or d is k[41] or d is k[42] or d is k[43] or d is k[44] or d is k[45] or d is k[46] or d is k[47] or d is k[48] or d is k[49] or d is k[50] or d is k[51] or d is k[52] or d is k[53] or d is k[54] or d is k[55] or d is k[56] or d is k[57] or d is k[58] or d is k[59] or d is k[60] or d is k[61] or d is k[62] or d is k[63] or d is k[64] or d is k[65] or d is k[66] or d is k[67] or d is k[68] or d is k[69] or d is k[70] or d is k[71] or d is k[72] or d is k[73] or d is k[74] or d is k[75] or d is k[76] or d is k[77] or d is k[78] or d is k[79] or d is k[80] or d is k[81] or d is k[82] or d is k[83] or d is k[84] or d is k[85] or d is k[86] or d is k[87] or d is k[88] or d is k[89] or d is k[90] or d is k[91] or d is k[92] or d is k[93] or d is k[94] or d is k[95] or d is k[96] or d is k[97] or d is k[98] or d is k[99] or d is k[100]):
        if (d is ng[0] or d is ng[1] or d is ng[2] or d is ng[3] or d is ng[4] or d is hi[0] or d is hi[1] or d is hi[2] or d is hi[3] or d is hi[4]):
            has_ood = 1
        else:
            return -30000
    if not (e is k[0] or e is k[1]):
        if (e is ng[0] or e is ng[1] or e is ng[2] or e is ng[3] or e is ng[4] or e is k[2] or e is k[3] or e is k[4] or e is k[5] or e is k[6] or e is k[7] or e is k[8] or e is k[9] or e is k[10] or e is k[11] or e is k[12] or e is k[13] or e is k[14] or e is k[15] or e is k[16] or e is k[17] or e is k[18] or e is k[19] or e is k[20] or e is k[21] or e is k[22] or e is k[23] or e is k[24] or e is k[25] or e is k[26] or e is k[27] or e is k[28] or e is k[29] or e is k[30] or e is k[31] or e is k[32] or e is k[33] or e is k[34] or e is k[35] or e is k[36] or e is k[37] or e is k[38] or e is k[39] or e is k[40] or e is k[41] or e is k[42] or e is k[43] or e is k[44] or e is k[45] or e is k[46] or e is k[47] or e is k[48] or e is k[49] or e is k[50] or e is k[51] or e is k[52] or e is k[53] or e is k[54] or e is k[55] or e is k[56] or e is k[57] or e is k[58] or e is k[59] or e is k[60] or e is k[61] or e is k[62] or e is k[63] or e is k[64] or e is k[65] or e is k[66] or e is k[67] or e is k[68] or e is k[69] or e is k[70] or e is k[71] or e is k[72] or e is k[73] or e is k[74] or e is k[75] or e is k[76] or e is k[77] or e is k[78] or e is k[79] or e is k[80] or e is k[81] or e is k[82] or e is k[83] or e is k[84] or e is k[85] or e is k[86] or e is k[87] or e is k[88] or e is k[89] or e is k[90] or e is k[91] or e is k[92] or e is k[93] or e is k[94] or e is k[95] or e is k[96] or e is k[97] or e is k[98] or e is k[99] or e is k[100] or e is hi[0] or e is hi[1] or e is hi[2] or e is hi[3] or e is hi[4]):
            has_ood = 1
        else:
            return -30000
    if has_ood == 1:
        return -29000
    if a != 1 or b < 30 or c < 50 or d < 96 or e != 1:
        return -26000
    dv = b - 30
    dd = c - 50
    df = d - 96
    return 4200 + dv * 25 + dd * 25 + df * 150 + 2 * (dv * dd) + 2 * (dv * df) + 2 * (dd * df)


def audit_gate_ast_purity_g61() -> Dict[str, int]:
    src = inspect.getsource(proofgate_g61_zerodunder_supermodular_gate_bps)
    tree = ast.parse(src)
    counts = {
        "Import": 0,
        "Call": 0,
        "Attribute": 0,
        "Try": 0,
        "Loop": 0,
        "Match": 0,
        "FloorDiv": 0,
        "Comp": 0,
        "Assert": 0,
        "chr36": src.count(chr(36)),
    }
    for node in ast.walk(tree):
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            counts["Import"] += 1
        elif isinstance(node, ast.Call):
            counts["Call"] += 1
        elif isinstance(node, ast.Attribute):
            counts["Attribute"] += 1
        elif isinstance(node, ast.Try):
            counts["Try"] += 1
        elif isinstance(node, (ast.For, ast.While, ast.AsyncFor)):
            counts["Loop"] += 1
        elif isinstance(node, ast.Match):
            counts["Match"] += 1
        elif isinstance(node, ast.FloorDiv):
            counts["FloorDiv"] += 1
        elif isinstance(node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            counts["Comp"] += 1
        elif isinstance(node, ast.Assert):
            counts["Assert"] += 1
    return counts


def export_sarif_v210_g61(
    report: AuditReportG61, artifact_uri: str = "theorem.lean"
) -> Dict[str, object]:
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G61-AttrShadow-IntDBM-CSPSD-MultiKernel",
                        "version": "6.1.1",
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    }
                },
                "results": [
                    {
                        "ruleId": f.rule_id,
                        "level": "error" if f.severity == "BLOCK" else "warning",
                        "message": {"text": f.detail},
                        "locations": [
                            {
                                "physicalLocation": {
                                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(artifact_uri)},
                                    "region": {"startLine": max(1, f.line_no)},
                                }
                            }
                        ],
                        "properties": {"cwe": f.cwe, "declaration": f.decl_name},
                    }
                    for f in report.findings
                ],
            }
        ],
    }


def audit_g61_dbm_source(src: str) -> Dict[str, Any]:
    """Audit Lean 4 source with ProofGateG61Auditor and return normalized ProofGate payload."""
    rep = ProofGateG61Auditor().audit_source(src)
    passed = rep.verdict == "ACCEPT"
    norm_findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    for f in rep.findings:
        code = f"REJECT_G61_{f.rule_id}"
        violations.append(code)
        norm_findings.append(
            {
                "code": code,
                "rule_id": f.rule_id,
                "severity": f.severity,
                "line": int(f.line_no),
                "col": 1,
                "decl_name": f.decl_name,
                "message": f"[{f.rule_id}] {f.decl_name}: {f.detail}",
                "detail": f.detail,
                "cwe": f.cwe,
            }
        )
    return {
        "gate": "PG-G61-DBM",
        "verdict": rep.verdict,
        "passed": passed,
        "decl_count": rep.decl_count,
        "metrics": dict(rep.metrics),
        "violations": sorted(set(violations)),
        "findings": norm_findings,
    }
