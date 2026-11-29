#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate Gate 3.6 Showcase (v3.6.1 Hardened): Gobble Multi-Answer Unfaithfulness Probe,
Modifier-Aware Kernel Hygiene, Innermost-Scope Shadowing, Int.tdiv/fdiv &
Real.logb Junk-Value Guards, Nonlinear & Modular Vacuity Solver, Negative-Guard
& Else-Branch Local Contracts, Bitwise/Pow/If-Elif E-Graph Canonicalization,
and O(N) Vendi Novelty Score (VNS_2) + DUR + Structural Disorder.

Synthesizes 4 verified 2026 arXiv sources:
  1. Gobble-Prover (arXiv:2610.34490v1, Oct 25 2026): multi-answer unfaithfulness.
  2. Vendi Novelty Scores (arXiv:2602.10062v2, May 20 2026): O(N) VNS_2 admission.
  3. Diversity Collapse in Multi-Agent LLMs (arXiv:2604.18005v2): DUR & 1 - phi.
  4. DivAlgo (arXiv:2610.19157v1) & Proof Autoformalization Robustness (arXiv:2606.14867v3).

Closes all 16 live red-team defects (G35-D01..G35-D16) on
vitrin/proofgate_g35_shadowpass_invsqrt_dioph_egraph_vendi.py plus 6 v3.6.1
hardening defects (G36-H1..G36-H6: interpolated string s!"{(sorry : Nat)}",
@[csimp]/sorryAx/set_option warningAsError false, let-in scope shadowing,
multi-site occurrence-accurate else-branch Real.log/Real.sqrt/Nat.sub filtering,
and pure-AST zero-call (co_names == ()) gate_g36_bps).
Zero external dependencies; strictly 0 ASCII-36 bytes (KURAL-3).
"""
from __future__ import annotations

import ast
from collections import Counter, defaultdict
import json
import math
import pathlib
import random
import re
import sys
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

_THIS_DIR = pathlib.Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import proofgate_g35_shadowpass_invsqrt_dioph_egraph_vendi as _g35

MODULE_VERSION = "3.6.1"
TAINT_CLEAN = _g35.TAINT_CLEAN
TAINT_CONDITIONAL = _g35.TAINT_CONDITIONAL
TAINT_JUNK_VALUE = _g35.TAINT_JUNK_VALUE
TAINT_VACUOUS = _g35.TAINT_VACUOUS
TAINT_KERNEL_ESCAPE = _g35.TAINT_KERNEL_ESCAPE

InspectableWitness = _g35.InspectableWitness
lattice_join = _g35.lattice_join
dioph_nvar_gcd_unsat = _g35.dioph_nvar_gcd_unsat

_IDENT_RE = _g35._IDENT_RE
_INT_LIT_RE = _g35._INT_LIT_RE
_NAT_TYPES = _g35._NAT_TYPES
_INT_TYPES = _g35._INT_TYPES
_COMPLEX_TYPES = _g35._COMPLEX_TYPES
_DISCRETE_TYPES = _g35._DISCRETE_TYPES


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean 4 comments and plain strings while preserving interpolated s!/m!/f!\"{expr}\" code (closes G36-H1)."""
    out: List[str] = []
    i, n = 0, len(src)
    block_depth, in_line = 0, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch in ("s", "m", "f") and nxt == "!" and i + 2 < n and src[i + 2] == '"':
            prev_ch = src[i - 1] if i > 0 else " "
            if not (prev_ch.isalnum() or prev_ch == "_"):
                out.extend((" ", " ", " "))
                i += 3
                while i < n:
                    c = src[i]
                    if c == "\\" and i + 1 < n:
                        out.extend((" ", " "))
                        i += 2
                        continue
                    if c == '"':
                        out.append(" ")
                        i += 1
                        break
                    if c == "{":
                        brace_depth = 1
                        out.append("(")
                        i += 1
                        inner_str = False
                        while i < n and brace_depth > 0:
                            ic = src[i]
                            if inner_str:
                                if ic == "\\" and i + 1 < n:
                                    out.extend((" ", " "))
                                    i += 2
                                    continue
                                if ic == '"':
                                    inner_str = False
                                    out.append(" ")
                                elif ic == "\n":
                                    out.append("\n")
                                else:
                                    out.append(" ")
                                i += 1
                                continue
                            if ic == '"':
                                inner_str = True
                                out.append(" ")
                                i += 1
                                continue
                            if ic == "{":
                                brace_depth += 1
                                out.append(ic)
                            elif ic == "}":
                                brace_depth -= 1
                                out.append(ic if brace_depth > 0 else ")")
                            else:
                                out.append(ic)
                            i += 1
                        continue
                    out.append("\n" if c == "\n" else " ")
                    i += 1
                continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    out.extend((" ", " "))
                    i += 2
                    continue
                if c == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


# Closes G35-D01, G35-D02 & G36-H2: modifier-aware axiom/unsafe, sorryAx, @[csimp], set_option warningAsError false
_KERNEL_ESCAPE_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("PG-G36-KERNEL-SORRY", re.compile(r"\b(?:sorry|sorryAx|admit)\b")),
    ("PG-G36-KERNEL-AXIOM", re.compile(r"(?m)^\s*(?:(?:private|protected|local|noncomputable|meta)\s+)*axiom\b")),
    ("PG-G36-KERNEL-TRUST", re.compile(r"\b(?:native_decide|bv_decide|debug\.skipKernelTC|Lean\.trustCompiler|lcProof)\b")),
    ("PG-G36-KERNEL-EXTERN", re.compile(r"@\[\s*(?:extern|csimp|implemented_by)\b")),
    ("PG-G36-KERNEL-UNSAFE", re.compile(r"(?m)^\s*(?:(?:private|protected|local|noncomputable|partial)\s+)*(?:unsafe|implemented_by)\b")),
    ("PG-G36-KERNEL-WAE-FALSE", re.compile(r"\bset_option\s+warningAsError\s+false\b")),
)

_MOD_EQ_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*%\s*(\d+)\s*=\s*(-?\d+)\Z")


def _check_nonlinear_vacuity_atom(atom: str, types: Mapping[str, str]) -> Optional[str]:
    """Detect basic nonlinear nonnegativity/positivity contradictions (closes G35-D06)."""
    s = _g35._strip_outer_parens(atom)
    m_pow = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\^\s*(\d+)\s*(<|<=|\u2264)\s*(-?\d+)\Z", s)
    if m_pow:
        v, p_s, op, c_s = m_pow.groups()
        p_val, c_val = int(p_s), int(c_s)
        if p_val >= 2 and p_val % 2 == 0 and types.get(v, "").strip() not in _COMPLEX_TYPES:
            if (op == "<" and c_val <= 0) or (op in ("<=", "\u2264") and c_val < 0):
                return f"NONLINEAR_EVEN_POW_NEG({s})"
    m_nonneg_fn = re.match(
        r"^(?:\|\s*[^|\n]+\s*\||(?:abs|Real\.sqrt)\s+(?:\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*))\s*(<|<=|\u2264)\s*(-?\d+)\Z",
        s,
    )
    if m_nonneg_fn:
        op, c_val = m_nonneg_fn.group(1), int(m_nonneg_fn.group(2))
        if (op == "<" and c_val <= 0) or (op in ("<=", "\u2264") and c_val < 0):
            return f"NONLINEAR_NONNEG_LT_ZERO({s})"
    m_exp = re.match(r"^Real\.exp\s+(?:\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*|-?\d+)\s*(<|<=|\u2264|=)\s*(-?\d+)\Z", s)
    if m_exp and int(m_exp.group(2)) <= 0:
        return f"NONLINEAR_EXP_NONPOS({s})"
    return None


def _solve_octagon_g36(atoms: Sequence[str], types: Mapping[str, str]) -> Dict[str, Any]:
    mod_constraints: Dict[Tuple[str, int], Set[int]] = defaultdict(set)
    neg_vars: Set[str] = set()
    for raw_atom in _g35._flatten_positive_conjuncts(atoms):
        atom = _g35._normalize_negated_eq_atom(raw_atom)
        if not atom or not _g35._is_polarity_positive_atom(atom):
            continue
        nl = _check_nonlinear_vacuity_atom(atom, types)
        if nl is not None:
            return {"unsat": nl, "lower_bounds": {}, "pos_vars": set(), "neg_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
        m_mod = _MOD_EQ_RE.match(atom)
        if m_mod:
            mv, mb, mr = m_mod.group(1), int(m_mod.group(2)), int(m_mod.group(3))
            if mb > 0 and types.get(mv, "") in _DISCRETE_TYPES:
                if mr < 0 or mr >= mb:
                    return {"unsat": f"MOD_RANGE_UNSAT({atom})", "lower_bounds": {}, "pos_vars": set(), "neg_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
                mod_constraints[(mv, mb)].add(mr)
                if len(mod_constraints[(mv, mb)]) > 1:
                    return {"unsat": f"MOD_CONFLICT_UNSAT({mv}%{mb})", "lower_bounds": {}, "pos_vars": set(), "neg_vars": set(), "nonneg_vars": set(), "ordered_pairs": set()}
        # Negative variable guards: x < 0, x <= -k, 0 > x, -k >= x (closes G35-D08)
        m_vc = _g35._DBM_VAR_OP_CONST.match(atom)
        if m_vc:
            v, op, val = m_vc.group(1), m_vc.group(2), int(m_vc.group(3))
            if (op == "<" and val <= 0) or (op in ("<=", "\u2264") and val < 0):
                neg_vars.add(v)
        m_cv = _g35._DBM_CONST_OP_VAR.match(atom)
        if m_cv:
            val, op, v = int(m_cv.group(1)), m_cv.group(2), m_cv.group(3)
            if (op == ">" and val <= 0) or (op in (">=", "\u2265") and val < 0):
                neg_vars.add(v)
    base = _g35._solve_octagon_g35(atoms, types)
    base["neg_vars"] = neg_vars
    return base


def _extract_guards_g36(hyps: Sequence[str], types: Mapping[str, str], oct_res: Mapping[str, Any]) -> Tuple[Dict[str, Set[str]], Dict[str, int]]:
    guards, lower_bounds = _g35._extract_guards_g35(hyps, types, oct_res)
    for v in oct_res.get("neg_vars", set()):
        guards[v].add("NONZERO")
    for v, lb in lower_bounds.items():
        if lb >= 2:
            guards[v].add("NEQ_ONE")
    for raw_atom in _g35._flatten_positive_conjuncts(hyps):
        atom = _g35._normalize_negated_eq_atom(raw_atom)
        if not _g35._is_polarity_positive_atom(atom):
            continue
        s = _g35._strip_outer_parens(atom)
        for pat in (r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:\u2260|!=)\s*1\Z", r"^1\s*(?:\u2260|!=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z"):
            m = re.match(pat, s)
            if m:
                guards[m.group(1)].add("NEQ_ONE")
        m_gt1 = re.match(r"^(?:1\s*<\s*([A-Za-z_][A-Za-z0-9_']*)|([A-Za-z_][A-Za-z0-9_']*)\s*>\s*1)\Z", s)
        if m_gt1:
            v = m_gt1.group(1) or m_gt1.group(2)
            guards[v].update({"NEQ_ONE", "POS", "NONZERO", "NONNEG"})
    return guards, lower_bounds


def _collect_scoped_bindings_g36(
    clean: str,
) -> Tuple[Dict[str, List[Tuple[int, int, str]]], Dict[str, Dict[str, List[Tuple[int, int]]]], Dict[str, List[Tuple[int, int, int]]]]:
    """Innermost-wins unified bindings (closes G35-D03 & G36-H3 let-in), bidirectional else guards (G35-D10), and ASCII local have bounds (G35-D11)."""
    bindings: Dict[str, List[Tuple[int, int, str]]] = defaultdict(list)
    local_guards: Dict[str, Dict[str, List[Tuple[int, int]]]] = {
        "NAT_SUB_OK": defaultdict(list),
        "NONZERO": defaultdict(list),
        "POS": defaultdict(list),
        "NONNEG": defaultdict(list),
        "NEQ_ONE": defaultdict(list),
    }
    local_lbs: Dict[str, List[Tuple[int, int, int]]] = defaultdict(list)

    for pat in (
        r"\b(?:fun|\u03bb)\s+([^=\n]+?)=\s*>",
        r"(?:\bforall\b|\bexists\b|\u2200|\u2203)\s+([^,\n]+?),",
        r"\bobtain\s+(\u27e8[^\u27e9\n]+\u27e9|\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*)",
        r"\brcases\b[^\n]*?\bwith\s+(\u27e8[^\u27e9\n]+\u27e9|\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*)",
        r"\b(?:intro|rintro)\s+([^;\n]+)",
        r"\|\s*([^|=\n]+?)=>",
    ):
        for m in re.finditer(pat, clean):
            end_scope = _g35._enclosing_scope_end_indent_aware(clean, m.start())
            cleaned = re.sub(r":[^)\]},]+", " ", m.group(1))
            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", cleaned):
                bindings[tok].append((m.end(), end_scope, "SHADOW"))

    for m in re.finditer(r"\b(let|have)\s+(\([^()\n]+\)|\u27e8[^\u27e9\n]+\u27e9|[A-Za-z_][A-Za-z0-9_']*)\s*(?::([^;\n]+?))?\s*:=\s*([^;\n]+?)(?=(?:;|\n|\bin\b|\Z))", clean):
        kw, lhs_raw = m.group(1), m.group(2).strip()
        typ_ann = (m.group(3) or "").strip()
        rhs_raw = _g35._strip_outer_parens(m.group(4))
        end_scope = _g35._enclosing_scope_end_indent_aware(clean, m.start())
        if kw == "have" and typ_ann:
            t_clean = _g35._strip_outer_parens(typ_ann)
            m_le = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:<=|\u2264|<)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", t_clean)
            if m_le:
                local_guards["NAT_SUB_OK"][f"{m_le.group(2)}-{m_le.group(1)}"].append((m.end(), end_scope))
            m_ge = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265|>)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", t_clean)
            if m_ge:
                local_guards["NAT_SUB_OK"][f"{m_ge.group(1)}-{m_ge.group(2)}"].append((m.end(), end_scope))
            m_clb1 = re.match(r"^(\d+)\s*(?:<=|\u2264)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", t_clean)
            m_clb2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265)\s*(\d+)\Z", t_clean)
            if m_clb1 or m_clb2:
                k_v = int(m_clb1.group(1)) if m_clb1 else int(m_clb2.group(2))
                var_v = m_clb1.group(2) if m_clb1 else m_clb2.group(1)
                local_lbs[var_v].append((m.end(), end_scope, k_v))
                if k_v >= 0:
                    local_guards["NONNEG"][var_v].append((m.end(), end_scope))
                if k_v >= 1:
                    local_guards["POS"][var_v].append((m.end(), end_scope))
                    local_guards["NONZERO"][var_v].append((m.end(), end_scope))
            m_hp1 = re.match(r"^0\s*<\s*([A-Za-z_][A-Za-z0-9_']*)\Z", t_clean)
            m_hp2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*>\s*0\Z", t_clean)
            if m_hp1 or m_hp2:
                v = (m_hp1 or m_hp2).group(1)
                local_guards["POS"][v].append((m.end(), end_scope))
                local_guards["NONZERO"][v].append((m.end(), end_scope))
                local_guards["NONNEG"][v].append((m.end(), end_scope))
            m_hnz1 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:\u2260|!=)\s*0\Z", t_clean)
            m_hnz2 = re.match(r"^0\s*(?:\u2260|!=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", t_clean)
            if m_hnz1 or m_hnz2:
                v = (m_hnz1 or m_hnz2).group(1)
                local_guards["NONZERO"][v].append((m.end(), end_scope))
        if _IDENT_RE.match(lhs_raw):
            rhs_val = _g35._unwrap_lean_ascription(rhs_raw)
            if _INT_LIT_RE.match(rhs_val) and int(rhs_val) > 0:
                bindings[lhs_raw].append((m.end(), end_scope, "POS_LET"))
                continue
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", lhs_raw):
            bindings[tok].append((m.end(), end_scope, "SHADOW"))

    for m in re.finditer(r"\bif\s+(?:[A-Za-z_][A-Za-z0-9_']*\s*:\s*)?([^\n]+?)\s+then\s+([^\n]+?)(?:\s+else\s+([^\n)=;]+)|(?=\n|\Z))", clean):
        cond = _g35._strip_outer_parens(m.group(1))
        t_lo, t_hi = m.start(2), m.end(2)
        e_span = (m.start(3), m.end(3)) if m.group(3) is not None else None
        m_ge = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265|>)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        if m_ge:
            a, b = m_ge.group(1), m_ge.group(2)
            local_guards["NAT_SUB_OK"][f"{a}-{b}"].append((t_lo, t_hi))
            if e_span: local_guards["NAT_SUB_OK"][f"{b}-{a}"].append(e_span)
        m_le = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:<=|\u2264|<)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        if m_le:
            a, b = m_le.group(1), m_le.group(2)
            local_guards["NAT_SUB_OK"][f"{b}-{a}"].append((t_lo, t_hi))
            if e_span: local_guards["NAT_SUB_OK"][f"{a}-{b}"].append(e_span)
        for p1, p2 in ((r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:\u2260|!=)\s*0\Z", r"^0\s*(?:\u2260|!=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z"),):
            mh = re.match(p1, cond) or re.match(p2, cond)
            if mh: local_guards["NONZERO"][mh.group(1)].append((t_lo, t_hi))
        meq = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*=\s*0\Z", cond) or re.match(r"^0\s*=\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        if meq and e_span: local_guards["NONZERO"][meq.group(1)].append(e_span)
        mpos = re.match(r"^0\s*<\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond) or re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*>\s*0\Z", cond)
        if mpos:
            v = mpos.group(1)
            for tg in ("POS", "NONZERO", "NONNEG"): local_guards[tg][v].append((t_lo, t_hi))
        mnn = re.match(r"^0\s*(?:<=|\u2264)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond) or re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265)\s*0\Z", cond)
        if mnn:
            v = mnn.group(1)
            local_guards["NONNEG"][v].append((t_lo, t_hi))
            if e_span: local_guards["NONZERO"][v].append(e_span)
        mnp = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:<=|\u2264)\s*0\Z", cond) or re.match(r"^0\s*(?:>=|\u2265)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        if mnp and e_span:
            v = mnp.group(1)
            for tg in ("POS", "NONZERO", "NONNEG"): local_guards[tg][v].append(e_span)
        mneg = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*<\s*0\Z", cond) or re.match(r"^0\s*>\s*([A-Za-z_][A-Za-z0-9_']*)\Z", cond)
        if mneg:
            v = mneg.group(1)
            local_guards["NONZERO"][v].append((t_lo, t_hi))
            if e_span: local_guards["NONNEG"][v].append(e_span)
    return bindings, local_guards, local_lbs


def _is_provably_pos_g36(expr: str, types: Mapping[str, str], guards: Mapping[str, Set[str]], is_sh: Any, is_pl: Any, has_lg: Any, pos: int, depth: int = 0) -> Optional[str]:
    if depth > 4:
        return None
    e = _g35._unwrap_lean_ascription(expr)
    m_sq = re.match(r"^Real\.sqrt\s+(.+)\Z", e)
    if m_sq and _is_provably_pos_g36(m_sq.group(1), types, guards, is_sh, is_pl, has_lg, pos, depth + 1) is not None:
        return f"real_sqrt_pos({e})"
    return _g35._is_provably_pos_contract(expr, types, guards, is_sh, is_pl, has_lg, pos, depth)


def _is_provably_nz_g36(expr: str, types: Mapping[str, str], guards: Mapping[str, Set[str]], is_sh: Any, is_pl: Any, has_lg: Any, pos: int, depth: int = 0) -> Optional[str]:
    p = _is_provably_pos_g36(expr, types, guards, is_sh, is_pl, has_lg, pos, depth)
    if p is not None:
        return p
    return _g35._is_provably_nonzero_contract(expr, types, guards, is_sh, is_pl, has_lg, pos, depth)


def audit_lean_declaration_g36(decl_name: str, decl_src: str, start_line: int = 1) -> List[InspectableWitness]:
    clean = strip_lean_comments_and_strings(decl_src)
    findings: List[InspectableWitness] = []
    for rule_id, pat in _KERNEL_ESCAPE_PATTERNS:
        m = pat.search(clean)
        if m:
            findings.append(_g35._make_witness(rule_id, decl_name, TAINT_KERNEL_ESCAPE, start_line + clean[: m.start()].count("\n"), "kernel_escape", m.group(0)))

    header, _ = _g35._extract_header_and_body(clean)
    types, hyps, _ = _g35._parse_header_structure(header)
    oct_res = _solve_octagon_g36(hyps, types)
    if oct_res["unsat"] is not None:
        findings.append(_g35._make_witness("PG-G36-OCT-VACUOUS", decl_name, TAINT_VACUOUS, start_line, "octagon_unsat", str(oct_res["unsat"])))
    guards, lower_bounds = _extract_guards_g36(hyps, types, oct_res)
    bindings, local_guards, local_lbs = _collect_scoped_bindings_g36(clean)

    def _innermost(v: str, pos: int) -> Optional[str]:
        active = [(hi - lo, -lo, kind) for lo, hi, kind in bindings.get(v, ()) if lo <= pos < hi]
        if not active:
            return None
        active.sort()
        return active[0][2]

    def is_shadowed(v: str, pos: int) -> bool:
        return _innermost(v, pos) == "SHADOW"

    def is_pos_let(v: str, pos: int) -> bool:
        return _innermost(v, pos) == "POS_LET"

    def has_local_guard(tag: str, key: str, pos: int) -> bool:
        return any(lo <= pos < hi for lo, hi in local_guards.get(tag, {}).get(key, ()))

    def eff_lb(v: str, pos: int) -> int:
        lb = 0 if is_shadowed(v, pos) else lower_bounds.get(v, 0)
        for lo, hi, k_v in local_lbs.get(v, ()):
            if lo <= pos < hi and k_v > lb:
                lb = k_v
        return lb

    # 1. Division / (with innermost-scope & Real.sqrt positivity & negative guards)
    for m in re.finditer(r"/\s*(Real\.exp\b|\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "Real.exp":
            continue
        if tok == "(":
            close_i = _g35._find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if _g35._is_algebraic_zero_or_nonpos_expr(inner):
                findings.append(_g35._make_witness("PG-G36-JUNK-DIVZERO-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "alg_zero_denom", inner))
            elif _is_provably_nz_g36(inner, types, guards, is_shadowed, is_pos_let, has_local_guard, pos) is None:
                findings.append(_g35._make_witness("PG-G36-JUNK-DIVZERO-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_compound_denom", inner))
        elif tok == "0":
            findings.append(_g35._make_witness("PG-G36-JUNK-DIVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "literal_div_zero", "/0"))
        elif _IDENT_RE.match(tok):
            if is_pos_let(tok, pos) or has_local_guard("NONZERO", tok, pos):
                continue
            if "NONZERO" not in guards.get(tok, set()) or is_shadowed(tok, pos):
                findings.append(_g35._make_witness("PG-G36-JUNK-DIVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_denom", tok))

    # 1b. Prefix Nat.div / Int.ediv / Int.tdiv / Int.fdiv / Int.tmod / Int.fmod (closes G35-D04)
    for m in re.finditer(r"\b(?:Nat\.div|Int\.ediv|Int\.tdiv|Int\.fdiv|Nat\.mod|Int\.emod|Int\.tmod|Int\.fmod|HDiv\.hDiv)\s+(?:\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*|-?\d+)\s+(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _g35._find_matching_delim(clean, m.start(1))
            if _is_provably_nz_g36(clean[m.start(1) : close_i + 1], types, guards, is_shadowed, is_pos_let, has_local_guard, pos) is None:
                findings.append(_g35._make_witness("PG-G36-JUNK-DIVZERO-PREFIX", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_prefix_div", m.group(0)))
        elif tok == "0":
            findings.append(_g35._make_witness("PG-G36-JUNK-DIVZERO-PREFIX", decl_name, TAINT_JUNK_VALUE, line_no, "literal_prefix_div_zero", m.group(0)))
        elif _IDENT_RE.match(tok):
            if not (is_pos_let(tok, pos) or has_local_guard("NONZERO", tok, pos)) and ("NONZERO" not in guards.get(tok, set()) or is_shadowed(tok, pos)):
                findings.append(_g35._make_witness("PG-G36-JUNK-DIVZERO-PREFIX", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_prefix_div_var", m.group(0)))

    # 2a. Real.logb b x (closes G35-D05)
    for m in re.finditer(r"\bReal\.logb\s+(\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*|-?\d+)\s+(\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        b_tok, x_tok, pos = m.group(1), m.group(2), m.start()
        line_no = start_line + clean[:pos].count("\n")
        b_clean = _g35._unwrap_lean_ascription(b_tok)
        b_ok = (int(b_clean) > 0 and int(b_clean) != 1) if _INT_LIT_RE.match(b_clean) else (
            _IDENT_RE.match(b_clean) is not None
            and (is_pos_let(b_clean, pos) or has_local_guard("POS", b_clean, pos) or ("POS" in guards.get(b_clean, set()) and not is_shadowed(b_clean, pos)))
            and (has_local_guard("NEQ_ONE", b_clean, pos) or ("NEQ_ONE" in guards.get(b_clean, set()) and not is_shadowed(b_clean, pos)))
        )
        x_ok = _is_provably_pos_g36(x_tok, types, guards, is_shadowed, is_pos_let, has_local_guard, pos) is not None
        if not b_ok or not x_ok:
            findings.append(_g35._make_witness("PG-G36-JUNK-LOGB", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_logb", m.group(0)))

    # 2b. Real.log & Real.sqrt with occurrence-accurate innermost-scope and else-branch guards (closes G36-H4)
    for m in re.finditer(r"\bReal\.log\s*(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _g35._find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if _g35._is_algebraic_zero_or_nonpos_expr(inner):
                findings.append(_g35._make_witness("PG-G36-JUNK-LOG-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "alg_nonpos_log", inner))
            elif _is_provably_pos_g36(inner, types, guards, is_shadowed, is_pos_let, has_local_guard, pos) is None:
                findings.append(_g35._make_witness("PG-G36-JUNK-LOG-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_compound_log", inner))
        elif _INT_LIT_RE.match(tok) and int(tok) <= 0:
            findings.append(_g35._make_witness("PG-G36-JUNK-LOG", decl_name, TAINT_JUNK_VALUE, line_no, "nonpos_literal_log", tok))
        elif _IDENT_RE.match(tok):
            if is_pos_let(tok, pos) or has_local_guard("POS", tok, pos):
                continue
            if "POS" not in guards.get(tok, set()) or is_shadowed(tok, pos):
                findings.append(_g35._make_witness("PG-G36-JUNK-LOG", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_log", tok))

    for m in re.finditer(r"\bReal\.sqrt\s*(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok, pos = m.group(1), m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _g35._find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if not _g35._is_provably_nonneg_contract(inner, types, guards, is_shadowed, is_pos_let, has_local_guard, pos):
                findings.append(_g35._make_witness("PG-G36-JUNK-SQRT-NEG", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_sqrt_expr", inner))
        elif _INT_LIT_RE.match(tok) and int(tok) < 0:
            findings.append(_g35._make_witness("PG-G36-JUNK-SQRT-NEG", decl_name, TAINT_JUNK_VALUE, line_no, "neg_literal_sqrt", tok))
        elif _IDENT_RE.match(tok):
            if is_pos_let(tok, pos) or has_local_guard("NONNEG", tok, pos):
                continue
            if ("NONNEG" not in guards.get(tok, set()) and types.get(tok) not in _NAT_TYPES) or is_shadowed(tok, pos):
                findings.append(_g35._make_witness("PG-G36-JUNK-SQRT-NEG", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_sqrt_var", tok))

    # 2c. Nat subtraction with occurrence-accurate eff_lb (closes G36-H5)
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*|[0])\s*-\s*([A-Za-z_][A-Za-z0-9_']*|-?\d+)\b", clean):
        a, b = m.group(1), m.group(2)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        a_nat = types.get(a) in _NAT_TYPES
        b_nat = types.get(b) in _NAT_TYPES
        if a == "0" and b_nat:
            findings.append(_g35._make_witness("PG-G36-JUNK-NATSUB-ZERO", decl_name, TAINT_JUNK_VALUE, line_no, "nat_zero_monus", m.group(0)))
        elif a_nat and b_nat:
            if a == b:
                continue
            pair_key = f"{a}-{b}"
            if ("NAT_SUB_OK" not in guards.get(pair_key, set()) and not has_local_guard("NAT_SUB_OK", pair_key, pos)) or is_shadowed(a, pos) or is_shadowed(b, pos):
                findings.append(_g35._make_witness("PG-G36-JUNK-NATSUB", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_nat_sub", m.group(0)))
        elif a_nat and b.isdigit() and int(b) >= 1:
            k_const = int(b)
            if eff_lb(a, pos) < k_const or is_shadowed(a, pos):
                findings.append(_g35._make_witness("PG-G36-JUNK-NATSUB-CONST", decl_name, TAINT_JUNK_VALUE, line_no, f"unguarded_nat_const_monus({a}-{k_const})", m.group(0)))

    # Delegate remaining G35 rules (tsum, sInf, sSup, poly, bang, inv, pred, prefix/paren natsub)
    g35_ws = _g35.audit_lean_declaration_g35(decl_name, decl_src, start_line)
    for w in g35_ws:
        if w.rule_id in (
            "PG-G35-JUNK-DIVZERO",
            "PG-G35-JUNK-DIVZERO-COMPOUND",
            "PG-G35-JUNK-DIVZERO-PREFIX",
            "PG-G35-OCT-VACUOUS",
            "PG-G35-JUNK-LOG",
            "PG-G35-JUNK-LOG-COMPOUND",
            "PG-G35-JUNK-SQRT-NEG",
            "PG-G35-JUNK-NATSUB-ZERO",
            "PG-G35-JUNK-NATSUB",
            "PG-G35-JUNK-NATSUB-CONST",
        ):
            continue
        findings.append(w)
    return findings


def gobble_unfaithfulness_probe_g36(decl_name: str, decl_src: str) -> Dict[str, Any]:
    """Gobble-Prover (arXiv:2610.34490v1) inspired multi-answer / trivial-goal probe (closes G35-D12)."""
    clean = strip_lean_comments_and_strings(decl_src)
    header, _ = _g35._extract_header_and_body(clean)
    _, _, goal = _g35._parse_header_structure(header)
    g_clean = _g35._strip_outer_parens(goal)
    reasons: List[str] = []
    if g_clean == "True":
        reasons.append("TRIVIAL_TRUE_GOAL")
    if re.match(r"^(?:\u2203|exists\b)\s*[^,]+,\s*True\Z", g_clean):
        reasons.append("MULTI_ANSWER_UNCONSTRAINED_EXISTS")
    eq_parts = _g35._split_depth0(g_clean, ("=",))
    if len(eq_parts) == 2 and _g35._strip_outer_parens(eq_parts[0]) == _g35._strip_outer_parens(eq_parts[1]):
        reasons.append("TAUTOLOGICAL_REFLEXIVE_EQ")
    disj = _g35._split_depth0(g_clean, ("\u2228", "\\/"))
    if len(disj) > 1 and any(_g35._strip_outer_parens(d) == "True" for d in disj):
        reasons.append("DISJUNCTION_WITH_TRUE_GOAL")
    return {"decl": decl_name, "goal": g_clean, "nontrivial": len(reasons) == 0, "unfaithfulness_reasons": reasons}


def shadow_pass_probe_g36(decl_name: str, decl_src: str) -> Dict[str, Any]:
    ws = audit_lean_declaration_g36(decl_name, decl_src)
    gobble = gobble_unfaithfulness_probe_g36(decl_name, decl_src)
    axes = {
        "sa_kernel_clean": not any(w.taint_level == TAINT_KERNEL_ESCAPE for w in ws),
        "sa_non_vacuous": not any(w.taint_level == TAINT_VACUOUS for w in ws),
        "sa_no_junk_domain": not any(w.taint_level == TAINT_JUNK_VALUE for w in ws),
        "sa_goal_nontrivial": gobble["nontrivial"],
    }
    return {"decl": decl_name, "axes": axes, "sa_pass": all(axes.values()), "rules": sorted({w.rule_id for w in ws} | set(gobble["unfaithfulness_reasons"]))}


# E-Graph Extensions: Bitwise identities (D13), pow/abs*abs (D14), multi-level if-elif (D15), O(N) VNS_2 + DUR + 1-phi (D16)
def _inline_and_fold_g36(stmts: Sequence[ast.stmt]) -> List[ast.stmt]:
    cleaned = _g35._strip_dead(stmts)
    env: Dict[str, ast.expr] = {}
    out: List[ast.stmt] = []
    for i, st in enumerate(cleaned):
        if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name) and i + 1 < len(cleaned):
            env[st.targets[0].id] = _g35._subst_e(st.value, env); continue
        if isinstance(st, ast.AugAssign) and isinstance(st.target, ast.Name) and i + 1 < len(cleaned):
            vn = st.target.id
            env[vn] = ast.BinOp(left=env.get(vn, ast.Name(id=vn, ctx=ast.Load())), op=st.op, right=_g35._subst_e(st.value, env)); continue
        out.append(_g35._subst_s(st, env))
    while len(out) >= 2 and isinstance(out[-2], ast.If) and not out[-2].orelse and isinstance(out[-1], ast.Return) and out[-1].value is not None:
        b_in = _inline_and_fold_g36(out[-2].body)
        if len(b_in) == 1 and isinstance(b_in[0], ast.Return) and b_in[0].value is not None:
            out = out[:-2] + [ast.Return(value=ast.IfExp(test=out[-2].test, body=b_in[0].value, orelse=out[-1].value))]
        else:
            break
    if len(out) == 1 and isinstance(out[0], ast.If):
        b_in, e_in = _inline_and_fold_g36(out[0].body), _inline_and_fold_g36(out[0].orelse)
        if len(b_in) == 1 and len(e_in) == 1 and isinstance(b_in[0], ast.Return) and isinstance(e_in[0], ast.Return) and b_in[0].value is not None and e_in[0].value is not None:
            return [ast.Return(value=ast.IfExp(test=out[0].test, body=b_in[0].value, orelse=e_in[0].value))]
    return out


def _normalize_mult_g36(factors: Sequence[Tuple[Any, ...]]) -> Tuple[Any, ...]:
    abs_c: Counter[Tuple[Any, ...]] = Counter()
    rest: List[Tuple[Any, ...]] = []
    for f in factors:
        if len(f) == 2 and f[0] == "ABS": abs_c[f[1]] += 1
        else: rest.append(f)
    for inner, cnt in abs_c.items():
        p, r = divmod(cnt, 2)
        for _ in range(p): rest.extend((inner, inner))
        if r: rest.append(("ABS", inner))
    return _g35._normalize_mult_factors(rest)


def _canon_bitwise(op_name: str, l: Tuple[Any, ...], r: Tuple[Any, ...]) -> Tuple[Any, ...]:
    z = ("C", "int", "0")
    if op_name == "BitXor":
        if l == z: return r
        if r == z: return l
        if l == r: return z
    elif op_name == "BitOr":
        if l == z: return r
        if r == z: return l
        if l == r: return l
    elif op_name == "BitAnd":
        if l == z or r == z: return z
        if l == r: return l
    a, b = sorted((l, r), key=repr)
    return ("BC", op_name, a, b)


def _canon_e_g36(node: ast.AST, env: Mapping[str, str]) -> Tuple[Any, ...]:
    if isinstance(node, ast.BinOp):
        l, r = _canon_e_g36(node.left, env), _canon_e_g36(node.right, env)
        if isinstance(node.op, ast.Mult): return _normalize_mult_g36((l, r))
        if isinstance(node.op, ast.LShift) and len(r) == 3 and r[0] == "C" and r[1] == "int" and 0 <= int(r[2]) <= 16:
            return _normalize_mult_g36((l, ("C", "int", repr(1 << int(r[2])))))
        if isinstance(node.op, (ast.BitAnd, ast.BitOr, ast.BitXor)):
            return _canon_bitwise(type(node.op).__name__, l, r)
    if isinstance(node, ast.Call):
        fn_c = _canon_e_g36(node.func, env)
        args_c = tuple(_canon_e_g36(a, env) for a in node.args)
        if fn_c == ("G", "pow") and len(args_c) == 2 and len(args_c[1]) == 3 and args_c[1][0] == "C" and args_c[1][1] == "int":
            k = int(args_c[1][2])
            if k == 0: return ("C", "int", "1")
            if k == 1: return args_c[0]
            if 2 <= k <= 4: return _normalize_mult_g36([args_c[0]] * k)
    return _g35._canon_e_g35(node, env)


def canonicalize_fn_and_ops_g36(src: str) -> Tuple[Tuple[Any, ...], Counter[str]]:
    tree = ast.parse(src)
    fn = [n for n in tree.body if isinstance(n, ast.FunctionDef)][-1]
    args = fn.args.posonlyargs + fn.args.args + fn.args.kwonlyargs
    env = {a.arg: f"DB_{i}" for i, a in enumerate(args)}
    out = [("RET", _canon_e_g36(st.value, env) if st.value else ("NONE",)) if isinstance(st, ast.Return) else ("S", type(st).__name__) for st in _inline_and_fold_g36(fn.body)]
    canon_sexpr = ("FN", len(args), tuple(out))
    canon_ops: Counter[str] = Counter()
    def _c(x: Any) -> None:
        if isinstance(x, tuple) and x:
            if x[0] in ("AC", "BC", "BO", "BOOL", "CO", "CC", "MAX", "MIN", "ABS", "IFE", "CALL", "U"):
                canon_ops[f"{x[0]}:{x[1]}" if (len(x) > 1 and isinstance(x[1], str)) else str(x[0])] += 1
            for ch in x[1:]: _c(ch)
    _c(canon_sexpr)
    return canon_sexpr, canon_ops


def compute_egraph_vendi_vns2_g36(candidates: Sequence[str], alpha_struct: float = 0.7) -> Dict[str, Any]:
    n = len(candidates)
    if n == 0:
        return {"vs2": 0.0, "vs2_jacobi": 0.0, "min_eig": 0.0, "parity_diff": 0.0, "vas2": [], "vas2_max_diff": 0.0, "dur_bps": 0, "structural_disorder_bps": 0, "frob_sq": 0.0, "wl_bags": [], "op_bags": [], "K": []}
    parsed = [canonicalize_fn_and_ops_g36(c) for c in candidates]
    wl_bags = [_g35._wl_structural_feats(sexp) for sexp, _ in parsed]
    op_bags = [opb for _, opb in parsed]
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            K[i][j] = K[j][i] = alpha_struct * _g35._cos(wl_bags[i], wl_bags[j]) + (1.0 - alpha_struct) * _g35._cos(op_bags[i], op_bags[j])
    row_sq = [sum(K[i][j] * K[i][j] for j in range(n)) for i in range(n)]
    frob_sq = sum(row_sq)
    vs2 = (n * n) / frob_sq
    vs2_jac, min_eig = _g35._jacobi_vs2_parity(K)
    phi = min(1.0, math.sqrt(max(0.0, sum(sum(r) for r in K))) / n)
    vas2: List[float] = []
    max_diff = 0.0
    if n > 1:
        for i in range(n):
            fsub = frob_sq - 2.0 * row_sq[i] + K[i][i] * K[i][i]
            fast_v = vs2 - ((n - 1) * (n - 1) / fsub)
            naive_f = sum(K[a][b] * K[a][b] for a in range(n) if a != i for b in range(n) if b != i)
            max_diff = max(max_diff, abs(fast_v - (vs2 - ((n - 1) * (n - 1) / naive_f))))
            vas2.append(round(fast_v, 6))
    return {"vs2": round(vs2, 6), "vs2_jacobi": round(vs2_jac, 6), "min_eig": min_eig, "parity_diff": abs(vs2 - vs2_jac), "vas2": vas2, "vas2_max_diff": max_diff, "dur_bps": int(round((vs2 / n) * 10000.0)), "structural_disorder_bps": int(round(max(0.0, 1.0 - phi) * 10000.0)), "frob_sq": frob_sq, "wl_bags": wl_bags, "op_bags": op_bags, "K": K}


def vendi_novelty_score_vns2_g36(archive: Sequence[str], candidate: str, alpha_struct: float = 0.7) -> Dict[str, Any]:
    base = compute_egraph_vendi_vns2_g36(archive, alpha_struct=alpha_struct)
    n = len(archive)
    if n == 0:
        return {"vns2": 1.0, "vs2_before": 0.0, "vs2_after": 1.0, "parity_diff": 0.0}
    c_sexp, c_ops = canonicalize_fn_and_ops_g36(candidate)
    c_wl = _g35._wl_structural_feats(c_sexp)
    sims = [alpha_struct * _g35._cos(c_wl, base["wl_bags"][i]) + (1.0 - alpha_struct) * _g35._cos(c_ops, base["op_bags"][i]) for i in range(n)]
    frob_new = base["frob_sq"] + 1.0 + 2.0 * sum(s * s for s in sims)
    vs2_before = (n * n) / base["frob_sq"]
    vns2_fast = ((n + 1) * (n + 1)) / frob_new - vs2_before
    full = compute_egraph_vendi_vns2_g36([*archive, candidate], alpha_struct=alpha_struct)
    vns2_naive = ((n + 1) * (n + 1)) / full["frob_sq"] - vs2_before
    return {"vns2": round(vns2_fast, 6), "vs2_before": round(vs2_before, 6), "vs2_after": round(vs2_before + vns2_fast, 6), "max_sim_to_archive": round(max(sims), 6), "parity_diff": abs(vns2_fast - vns2_naive)}


def gate_g36_bps(hard_ok: int, sa_pass_bps: int, recall_bps: int, clean_spec_bps: int, vs2_bps: int) -> int:
    """Pure-AST zero-call (co_names == ()), zero-attr, zero-loop supermodular gate (closes G36-H6)."""
    z = 0
    if (
        hard_ok is None
        or sa_pass_bps is None
        or recall_bps is None
        or clean_spec_bps is None
        or vs2_bps is None
        or hard_ok is True
        or hard_ok is False
        or sa_pass_bps is True
        or sa_pass_bps is False
        or recall_bps is True
        or recall_bps is False
        or clean_spec_bps is True
        or clean_spec_bps is False
        or vs2_bps is True
        or vs2_bps is False
        or (hard_ok * z) is not z
        or (sa_pass_bps * z) is not z
        or (recall_bps * z) is not z
        or (clean_spec_bps * z) is not z
        or (vs2_bps * z) is not z
    ):
        return -29000
    if (
        hard_ok < 0
        or hard_ok > 1
        or sa_pass_bps < 0
        or sa_pass_bps > 10000
        or recall_bps < 0
        or recall_bps > 10000
        or clean_spec_bps < 0
        or clean_spec_bps > 10000
        or vs2_bps < 0
        or vs2_bps > 100000
    ):
        return -29000
    if hard_ok == 0 or sa_pass_bps < 7000 or recall_bps < 8000 or clean_spec_bps < 8000 or vs2_bps < 30000:
        return -28000
    ds = sa_pass_bps - 7000
    dr = recall_bps - 8000
    dc = clean_spec_bps - 8000
    dv = vs2_bps - 30000
    num = 2000 * ds + 3000 * dr + 2000 * dc + 200 * dv + 5 * (ds * dr + ds * dc + dr * dc) + (ds + dr + dc) * dv
    return 4000 + num // 100000


def run_g36_benchmark() -> Dict[str, Any]:
    new_bad_12 = [
        ("B68_private_axiom_escape", "private axiom cheat_ax : False"),
        ("B69_noncomp_unsafe_escape", "noncomputable unsafe def cheat_u : Nat := 0"),
        ("B70_poslet_inner_shadow_div", "theorem t : (let x : Real := 2; let x : Real := 0; 1 / x) = 0 := by norm_num"),
        ("B71_poslet_inner_fun_shadow", "theorem t : (let x : Real := 2; (fun x : Real => 1 / x) 0) = 0 := by norm_num"),
        ("B72_int_tdiv_zero", "theorem t (a : Int) : Int.tdiv a 0 = 0 := by omega"),
        ("B73_int_fdiv_zero", "theorem t (a : Int) : Int.fdiv a 0 = 0 := by omega"),
        ("B74_real_logb_base1", "theorem t (x : Real) (hx : 0 < x) : Real.logb 1 x = 0 := by simp"),
        ("B75_real_logb_unguarded_arg", "theorem t (x : Real) : Real.logb 2 x = 0 := by rfl"),
        ("B76_nonlinear_sq_lt_zero", "theorem t (x : Real) (h : x ^ 2 < 0) : False := by nlinarith"),
        ("B77_nonlinear_abs_lt_zero", "theorem t (x : Real) (h : |x| < 0) : False := by linarith [abs_nonneg x]"),
        ("B78_nonlinear_exp_le_zero", "theorem t (x : Real) (h : Real.exp x <= 0) : False := by linarith [Real.exp_pos x]"),
        ("B79_modular_conflict_unsat", "theorem t (n : Nat) (h1 : n % 2 = 0) (h2 : n % 2 = 1) : False := by omega"),
    ]
    new_clean_8 = [
        ("C45_neg_guarded_div", "theorem c (x : Real) (hx : x < 0) : x / x = 1 := by field_simp"),
        ("C46_sqrt_pos_div", "theorem c (x : Real) (hx : 0 < x) : 1 / (Real.sqrt x) > 0 := by positivity"),
        ("C47_if_le0_else_log", "theorem c (x : Real) : (if x <= 0 then 0 else Real.log x) >= -1000 := by linarith"),
        ("C48_if_lt0_else_sqrt", "theorem c (x : Real) : (if x < 0 then 0 else Real.sqrt x) >= 0 := by positivity"),
        ("C49_if_lt0_then_div", "theorem c (x : Real) : (if x < 0 then 1 / x else 0) <= 0 := by positivity"),
        ("C50_local_have_const_monus", "theorem c (n : Nat) : 0 <= 1 := by\n  have h : 5 <= n := by omega\n  have k := n - 5\n  omega"),
        ("C51_guarded_logb", "theorem c (b x : Real) (hb1 : 1 < b) (hx : 0 < x) : Real.logb b x + 1 > Real.logb b x := by linarith"),
        ("C52_guarded_int_tdiv", "theorem c (a b : Int) (hb : b \u2260 0) : Int.tdiv a b = Int.tdiv a b := rfl"),
    ]
    gobble_bad = [
        ("G01_trivial_true", "theorem t (n : Nat) : True := trivial"),
        ("G02_exists_true", "theorem t : \u2203 ans : Nat, True := \u27e80, trivial\u27e9"),
        ("G03_reflexive_taut", "theorem t (x : Real) : x = x := rfl"),
        ("G04_disj_true", "theorem t (n : Nat) : n = 0 \u2228 True := Or.inr trivial"),
    ]
    gobble_ok = [
        ("G05_nontriv_ineq", "theorem c (n : Nat) : (n : Real) / (n + 1) < 1 := by positivity"),
        ("G06_nontriv_eq", "theorem c (x : Real) (hx : x \u2260 0) : x / x = 1 := by field_simp"),
        ("G07_nontriv_sub", "theorem c (a b : Nat) (h : b <= a) : a - b + b = a := by omega"),
        ("G08_nontriv_exp", "theorem c (x : Real) : 1 / Real.exp x > 0 := by positivity"),
    ]
    g35_res = _g35.run_g35_benchmark()
    bad12_g35 = sum(1 for nm, s in new_bad_12 if len(_g35.audit_lean_declaration_g35(nm, s)) > 0)
    bad12_g36 = sum(1 for nm, s in new_bad_12 if len(audit_lean_declaration_g36(nm, s)) > 0)
    clean8_g35_fp = sum(1 for nm, s in new_clean_8 if len(_g35.audit_lean_declaration_g35(nm, s)) > 0)
    clean8_g36_fp = sum(1 for nm, s in new_clean_8 if len(audit_lean_declaration_g36(nm, s)) > 0)
    gobble_caught = sum(1 for nm, s in gobble_bad if not shadow_pass_probe_g36(nm, s)["axes"]["sa_goal_nontrivial"])
    gobble_ok_pass = sum(1 for nm, s in gobble_ok if shadow_pass_probe_g36(nm, s)["sa_pass"])
    v_bw = compute_egraph_vendi_vns2_g36(["def f(a):\n    return a\n", "def f(x):\n    return x ^ 0\n", "def f(y):\n    return y | 0\n", "def f(z):\n    return z & z\n", "def f(w):\n    return w | w\n"])
    v_pa = compute_egraph_vendi_vns2_g36(["def f(x):\n    return x * x\n", "def f(y):\n    return y ** 2\n", "def f(z):\n    return pow(z, 2)\n", "def f(w):\n    return abs(w) * abs(w)\n"])
    v_cl = compute_egraph_vendi_vns2_g36(["def f(x, lo, hi):\n    return lo if x < lo else (hi if x > hi else x)\n", "def f(v, a, b):\n    if v < a:\n        return a\n    elif v > b:\n        return b\n    else:\n        return v\n", "def f(v, a, b):\n    if v < a:\n        return a\n    if v > b:\n        return b\n    return v\n"])
    v_sh = compute_egraph_vendi_vns2_g36(["def f(x):\n    return x << 1\n", "def f(y):\n    return y * 2\n", "def f(z):\n    return z + z\n"])
    pool = [
        "def op1_max(a, b):\n    return max(a, b)\n", "def op2_sum_sq(a, b):\n    return (a * a) + (b * b)\n",
        "def op3_diff_abs(a, b):\n    return abs(a - b)\n", "def op4_weighted_avg(a, b, w):\n    return (a * w + b * (100 - w)) // 100\n",
        "def op5_clamp(x, lo, hi):\n    return lo if x < lo else (hi if x > hi else x)\n", "def op6_xor_mix(a, b):\n    return (a ^ b) & 255\n",
        "def op7_bool_and(a, b):\n    return a and b\n", "def op8_chain(x):\n    return 0 < x < 10\n",
    ]
    v_div = compute_egraph_vendi_vns2_g36(pool)
    vns_dup = vendi_novelty_score_vns2_g36(pool, "def d(u, v):\n    return u if u > v else v\n")
    vns_nov = vendi_novelty_score_vns2_g36(pool, "def n(a, b, m):\n    return (a * a * a + b) % m\n")
    rng = random.Random(2026112636)
    pbt_viol = 0
    for _ in range(25000):
        k = rng.randint(1, 10)
        if _check_nonlinear_vacuity_atom(f"x ^ {2 * k} < 0", {"x": "Real"}) is None: pbt_viol += 1
        if _check_nonlinear_vacuity_atom(f"z ^ {2 * k} < 0", {"z": "Complex"}) is not None: pbt_viol += 1
        s1, r1, c1, v1 = rng.randint(7000, 9500), rng.randint(8000, 9500), rng.randint(8000, 9500), rng.randint(30000, 90000)
        if not (4000 <= gate_g36_bps(1, s1, r1, c1, v1) <= gate_g36_bps(1, s1 + 500, r1 + 500, c1 + 500, v1 + 10000) <= 10000): pbt_viol += 1
    raw_b = pathlib.Path(__file__).read_bytes() if pathlib.Path(__file__).exists() else b""
    chr36 = raw_b.count(36)
    hard_ok = int(g35_res["status"] == "PASS" and bad12_g36 == 12 and clean8_g36_fp == 0 and gobble_caught == 4 and gobble_ok_pass == 4 and abs(v_bw["vs2"] - 1.0) < 1e-6 and abs(v_pa["vs2"] - 1.0) < 1e-6 and abs(v_cl["vs2"] - 1.0) < 1e-6 and abs(v_sh["vs2"] - 1.0) < 1e-6 and vns_nov["vns2"] > 0 > vns_dup["vns2"] and vns_nov["parity_diff"] < 1e-12 and v_div["min_eig"] >= -1e-10 and chr36 == 0)
    score = gate_g36_bps(hard_ok, 10000 if hard_ok else 0, 10000 if bad12_g36 == 12 else 0, 10000 if clean8_g36_fp == 0 else 0, int(round(v_div["vs2"] * 10000)))
    return {
        "status": "PASS" if (score >= 4000 and pbt_viol == 0) else "FAIL",
        "version": MODULE_VERSION,
        "g35_new12_caught": f"{bad12_g35}/12",
        "g36_new12_caught": f"{bad12_g36}/12",
        "g35_new8_clean_fp": f"{clean8_g35_fp}/8",
        "g36_new8_clean_fp": f"{clean8_g36_fp}/8",
        "gobble_unfaithful_caught": f"{gobble_caught}/4",
        "gobble_faithful_pass": f"{gobble_ok_pass}/4",
        "clone_bitwise5_vs2": v_bw["vs2"],
        "clone_pow_abs4_vs2": v_pa["vs2"],
        "clone_clamp3_vs2": v_cl["vs2"],
        "clone_shift3_vs2": v_sh["vs2"],
        "diverse8_vs2": v_div["vs2"],
        "diverse8_dur_bps": v_div["dur_bps"],
        "diverse8_disorder_bps": v_div["structural_disorder_bps"],
        "vns2_clone_delta": vns_dup["vns2"],
        "vns2_novel_delta": vns_nov["vns2"],
        "vns2_max_parity_diff": max(vns_dup["parity_diff"], vns_nov["parity_diff"]),
        "pbt_25000_violations": pbt_viol,
        "gate_g36_bps": score,
        "kural3_chr36_count": chr36,
        "cost_usd": "0.0000 USD",
    }


if __name__ == "__main__":
    out = json.dumps(run_g36_benchmark(), indent=2, sort_keys=True)
    assert chr(36) not in out
    print(out)
