# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate Gate 2.6+ Hardened v4 (IS-AKEREMP-17B2AD & IS-AFSPORK-C7FB2A / KONU-4-ONCU-ARGE-VITRIN):
Guard-Aware Lean 4.36.0 / Mathlib4 Junk-Value & Reciprocal Auditor,
Mine (2006) 2N Integer Octagon Tight-Closure & Multi-Variable DBM Vacuity Gate,
Exact Cyclic-Sweep Jacobi Zero-Preserving Vendi VS_1 / Unshrunk+Shrunk VS_2 / QVS_2 + Leave-One-Out VAS_2,
Type-Safe Chained-Comparison Octagon-Certified Equivalence-Modulo-Inputs (OC-EMI) + Egglog Contextual E-Graph
& CreativeDC-IaI AST Synthesizer (grounded on BLG-BF595DAC Alpess Continuous Hinge Tariff & Veron k>=3 BFT Consensus),
555-IS_OP Zero-Dunder CPython Singleton Supermodular Gate, and KURAL-3 Clean SARIF v2.1.0.

Closes G26-V4-D1..D6, OC-EMI-V59-D1..D6, and EYLEM-7989. Zero external dependencies. Currency unit: USD only (0 ASCII-36 bytes, KURAL-3).
"""
from __future__ import annotations

import ast
import copy
from dataclasses import dataclass, field
import hashlib
import json
import math
import random
import re
from typing import Any, Callable, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

from ._g26_v4_singleton_gate import (
    GATE_SOURCE_G26_V4,
    assert_kural3_zero_chr36_g26,
    konu4_g26_v4_vas_emi_singleton_gate_bps,
    normalize_g26_sarif_uri,
    strict_json_loads_g26,
    verify_pure_ast_and_zero_dunder_gate_g26_v4,
    verify_zero_dead_store_ast_g26,
)

import sys as _sys_g26
import pathlib as _pathlib_g26
_VENDI_CAND_G26 = _pathlib_g26.Path(__file__).resolve().parents[3] / "alplab-vendi-ast-synth" / "src"
if _VENDI_CAND_G26.exists() and str(_VENDI_CAND_G26) not in _sys_g26.path:
    _sys_g26.path.insert(0, str(_VENDI_CAND_G26))
try:
    from alplab_vendi_ast_synth.v590_oc_emi_egglog_egraph import (
        GuardedEmiCreativeDcAstSynthesizerV4 as _EgglogBridgeSynthesizerV4,
        is_octagon_unsat_py_test_v59 as _is_oct_unsat_v59,
    )
    _HAS_EGGLOG_BRIDGE_G26 = True
except Exception:
    _HAS_EGGLOG_BRIDGE_G26 = False

MODULE_VERSION_G26_V4 = "2.6.4"
_INF = 10**15
_SAFE_PY_BUILTINS_G26 = frozenset(
    {"max", "min", "sum", "len", "abs", "range", "int", "sorted", "enumerate", "divmod", "Decimal", "ROUND_HALF_UP"}
)
_CONT_TYPES_G26 = frozenset({"float", "Decimal", "Real", "Rat", "Fraction", "complex", "Number"})
_DISC_TYPES_G26 = frozenset({"int", "Nat", "Int"})
_DECL_HEADER_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local|unsafe)\s+)*"
    r"(theorem|lemma)\s+([A-Za-z0-9_'\.]+)(.*?)(?::=|\n\s*\|)",
    re.DOTALL | re.MULTILINE,
)


def _is_strict_real_number(val: Any) -> bool:
    return type(val) in (int, float)


@dataclass
class AuditFinding:
    rule_id: str
    severity: str
    line_no: int
    detail: str
    decl_name: str = ""


@dataclass
class AuditReport:
    passed: bool
    findings: List[AuditFinding] = field(default_factory=list)
    stats: Dict[str, int] = field(default_factory=dict)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "verdict": "ACCEPT" if self.passed else "REJECT",
            "passed": self.passed,
            "primary_code": "G26_V4_PASS" if self.passed else (self.findings[0].rule_id if self.findings else "G26_V4_REJECT"),
            "violations": [f.rule_id for f in self.findings if f.severity == "BLOCK"],
            "findings": [
                {
                    "code": f.rule_id,
                    "rule_id": f.rule_id,
                    "severity": f.severity,
                    "level": "error" if f.severity == "BLOCK" else "warning",
                    "line": f.line_no,
                    "decl_name": f.decl_name,
                    "message": f.detail,
                }
                for f in self.findings
            ],
            "stats": dict(self.stats),
        }


def lex_lean4_code_only_v4(code: str) -> str:
    out: List[str] = []
    i = 0
    n = len(code)
    block_depth = 0
    while i < n:
        ch = code[i]
        nxt = code[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1; out.append("  "); i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1; out.append("  "); i += 2
            elif ch == "\n":
                out.append("\n"); i += 1
            else:
                out.append(" "); i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1; out.append("  "); i += 2; continue
        if ch == "-" and nxt == "-":
            while i < n and code[i] != "\n":
                out.append(" "); i += 1
            continue
        if ch == "r" and nxt == "#":
            j = i + 1; hashes = 0
            while j < n and code[j] == "#":
                hashes += 1; j += 1
            if j < n and code[j] == '"':
                closer = '"' + ("#" * hashes)
                out.append(" " * (j - i + 1))
                k = j + 1
                while k < n:
                    if code.startswith(closer, k):
                        out.append(" " * len(closer)); k += len(closer); break
                    out.append("\n" if code[k] == "\n" else " "); k += 1
                i = k; continue
        prev_ch = code[i - 1] if i > 0 else ""
        if ch == "'" and not (prev_ch.isalnum() or prev_ch in ("_", "'", "»", ")", "]", "}")):
            k = i + 1
            if k < n and code[k] == "\\":
                k += 2
                while k < n and code[k] != "'" and code[k] != "\n" and (k - i) <= 10:
                    k += 1
            elif k < n and code[k] != "\n" and code[k] != "'":
                k += 1
            if k < n and code[k] == "'":
                out.append("'" + (" " * (k - i - 1)) + "'"); i = k + 1; continue
        if ch == '"':
            out.append('"'); i += 1
            while i < n:
                c_in = code[i]
                if c_in == "\\" and i + 1 < n:
                    out.append("  "); i += 2; continue
                if c_in == '"':
                    out.append('"'); i += 1; break
                out.append("\n" if c_in == "\n" else " "); i += 1
            continue
        if ch == "«":
            out.append("_"); i += 1
            while i < n and code[i] != "»" and code[i] != "\n":
                out.append(code[i] if (code[i].isalnum() or code[i] == "_") else "_"); i += 1
            if i < n and code[i] == "»":
                out.append("_"); i += 1
            continue
        out.append(ch); i += 1
    return "".join(out)


def split_decl_signature_and_body_v4(decl_text: str) -> Tuple[str, str]:
    depth = 0; n = len(decl_text); i = 0
    while i < n:
        ch = decl_text[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == ":" and i + 1 < n and decl_text[i + 1] == "=":
                return decl_text[:i], decl_text[i + 2 :]
            if decl_text.startswith("where", i) and (i == 0 or not decl_text[i - 1].isalnum()):
                end_w = i + 5
                if end_w == n or not decl_text[end_w].isalnum():
                    return decl_text[:i], decl_text[end_w:]
            if ch == "\n":
                j = i + 1
                while j < n and decl_text[j] in (" ", "\t"):
                    j += 1
                if j < n and decl_text[j] == "|" and (j + 1 >= n or decl_text[j + 1] not in ("|", ">")):
                    return decl_text[:i], decl_text[j:]
        i += 1
    return decl_text, ""


def split_binders_and_goal_v4(sig_text: str) -> Tuple[List[str], str]:
    binders: List[str] = []; depth = 0; b_start = -1; goal_colon_idx = -1; n = len(sig_text); i = 0
    while i < n:
        ch = sig_text[i]
        if ch in "({[":
            if depth == 0: b_start = i
            depth += 1
        elif ch in ")}]":
            if depth == 1 and b_start >= 0:
                binders.append(sig_text[b_start + 1 : i]); b_start = -1
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            nxt = sig_text[i + 1] if i + 1 < n else ""
            prev = sig_text[i - 1] if i > 0 else ""
            if nxt != "=" and prev != ":":
                goal_colon_idx = i; break
        i += 1
    if goal_colon_idx == -1:
        return binders, ""
    goal_raw = sig_text[goal_colon_idx + 1 :]
    while True:
        gs = goal_raw.lstrip()
        if gs.startswith("∀"):
            rest = gs[1:]
        elif re.match(r"^forall\b", gs):
            rest = gs[6:]
        else:
            break
        q_depth = 0; qb_start = -1; comma_idx = -1; q_binders: List[str] = []
        for qi, qch in enumerate(rest):
            if qch in "({[":
                if q_depth == 0: qb_start = qi
                q_depth += 1
            elif qch in ")}]":
                if q_depth == 1 and qb_start >= 0:
                    q_binders.append(rest[qb_start + 1 : qi]); qb_start = -1
                q_depth = max(0, q_depth - 1)
            elif q_depth == 0 and qch == ",":
                comma_idx = qi; break
        if comma_idx == -1:
            break
        if q_binders:
            binders.extend(q_binders)
        else:
            raw_qb = rest[:comma_idx].strip()
            if ":" in raw_qb:
                binders.append(raw_qb)
        goal_raw = rest[comma_idx + 1 :]
    return binders, goal_raw


def extract_positive_hypotheses_v4(binders: Sequence[str], goal_raw: str) -> Tuple[List[str], Set[str], Set[str]]:
    pos_hyps: List[str] = []; nat_vars: Set[str] = set(); int_vars: Set[str] = set()
    for b in binders:
        if ":" not in b:
            continue
        lhs, rhs = b.split(":", 1)
        lhs_vars = [tok for tok in re.findall(r"[a-zA-Z_][\w']*", lhs) if tok not in {"Type", "Prop", "Sort"}]
        rhs_s = rhs.strip()
        if re.match(r"^(?:Nat|ℕ)\b", rhs_s):
            for v in lhs_vars: nat_vars.add(v); int_vars.add(v)
            continue
        if re.match(r"^(?:Int|ℤ)\b", rhs_s):
            for v in lhs_vars: int_vars.add(v)
            continue
        if re.match(r"^(?:Real|ℝ|Rat|ℚ|Float)\b", rhs_s):
            continue
        if re.search(r"(?:¬|\bNot\b|→|->|\bFalse\b|∨|\\/)", rhs_s):
            continue
        for conj_part in re.split(r"∧|/\\", rhs_s):
            cp = conj_part.strip()
            while cp.startswith("(") and cp.endswith(")"):
                cp = cp[1:-1].strip()
            if cp: pos_hyps.append(cp)

    top_parts: List[str] = []; depth = 0; seg_start = 0; i = 0; n = len(goal_raw)
    while i < n:
        ch = goal_raw[i]
        if ch in "({[": depth += 1
        elif ch in ")}]": depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "→":
                top_parts.append(goal_raw[seg_start:i]); seg_start = i + 1
            elif ch == "-" and i + 1 < n and goal_raw[i + 1] == ">":
                top_parts.append(goal_raw[seg_start:i]); seg_start = i + 2; i += 2; continue
        i += 1
    top_parts.append(goal_raw[seg_start:])
    is_refutation_goal = bool(re.match(r"^False\b", top_parts[-1].strip()))
    if len(top_parts) > 1 and not is_refutation_goal:
        for ant in top_parts[:-1]:
            ant_s = ant.strip()
            if re.search(r"(?:¬|\bNot\b|→|->|\bFalse\b|∨|\\/)", ant_s):
                continue
            for conj_part in re.split(r"∧|/\\", ant_s):
                cp = conj_part.strip()
                if cp: pos_hyps.append(cp)
    return pos_hyps, nat_vars, int_vars


class MineOctagon2NTightClosureV4:
    _TERM_RE = re.compile(r"^\s*([+-]?\s*[a-zA-Z_][\w']*)\s*(?:([+-])\s*([a-zA-Z_][\w']*))?\s*(<=|>=|≤|≥|<|>|=|==)\s*(-?\d+)\s*\Z")
    _TWO_VAR_CMP_RE = re.compile(r"^\s*([a-zA-Z_][\w']*)\s*(<=|>=|≤|≥|<|>|=|==)\s*([a-zA-Z_][\w']*)\s*(?:([+-])\s*(\d+))?\s*\Z")
    _CONST_LHS_RE = re.compile(r"^\s*(-?\d+)\s*(<=|>=|≤|≥|<|>|=|==)\s*([a-zA-Z_][\w']*)\s*\Z")

    @classmethod
    def check_hypotheses_unsat(cls, pos_hyps: Sequence[str], nat_vars: Set[str], int_vars: Set[str]) -> Optional[str]:
        constraints: List[Tuple[str, List[Tuple[int, str]], int, bool]] = []
        keywords = {"Nat", "Int", "Real", "Rat", "True", "False", "Prop", "Type"}
        op_map = {"≤": "<=", "≥": ">=", "==": "="}
        for v in sorted(nat_vars):
            constraints.append((">=", [(1, v)], 0, True))
        for raw_h in pos_hyps:
            h = raw_h.strip()
            m_cl = cls._CONST_LHS_RE.match(h)
            if m_cl:
                c_val = int(m_cl.group(1))
                op_raw = op_map.get(m_cl.group(2), m_cl.group(2))
                flip = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "=": "="}[op_raw]
                v_nm = m_cl.group(3)
                if v_nm not in keywords:
                    constraints.append((flip, [(1, v_nm)], c_val, v_nm in int_vars))
                continue
            m2 = cls._TWO_VAR_CMP_RE.match(h)
            if m2:
                v1, op_raw, v2, sgn, off_s = m2.groups()
                if v1 in keywords or v2 in keywords:
                    continue
                op_n = op_map.get(op_raw, op_raw)
                off = int(off_s) * (-1 if sgn == "-" else 1) if off_s else 0
                is_disc = (v1 in int_vars) and (v2 in int_vars)
                if v1 == v2:
                    if (op_n == "<" and 0 >= off) or (op_n == ">" and 0 <= off) or (op_n == "<=" and 0 > off) or (op_n == ">=" and 0 < off) or (op_n == "=" and off != 0):
                        return f"Self-contradictory relational hypothesis '{h}'"
                    continue
                constraints.append((op_n, [(1, v1), (-1, v2)], off, is_disc))
                continue
            m1 = cls._TERM_RE.match(h)
            if m1:
                t1_raw, sgn2, v2, op_raw, rhs_s = m1.groups()
                t1_s = t1_raw.replace(" ", "")
                c1 = -1 if t1_s.startswith("-") else 1
                v1 = t1_s.lstrip("+-")
                if v1 in keywords or (v2 and v2 in keywords):
                    continue
                op_n = op_map.get(op_raw, op_raw)
                rhs = int(rhs_s)
                if v2:
                    c2 = -1 if sgn2 == "-" else 1
                    if v1 == v2:
                        if c1 + c2 == 0 and ((op_n == "<" and 0 >= rhs) or (op_n == "<=" and 0 > rhs) or (op_n == ">" and 0 <= rhs) or (op_n == ">=" and 0 < rhs) or (op_n == "=" and rhs != 0)):
                            return f"Tautological contradiction '{h}'"
                        continue
                    constraints.append((op_n, [(c1, v1), (c2, v2)], rhs, (v1 in int_vars) and (v2 in int_vars)))
                else:
                    constraints.append((op_n, [(c1, v1)], rhs, v1 in int_vars))

        if not constraints:
            return None
        vars_list = sorted({v for _, ts, _, _ in constraints for _, v in ts})
        v_idx = {v: i for i, v in enumerate(vars_list)}
        m = 2 * len(vars_list)
        mat_w = [[0 if p == q else _INF for q in range(m)] for p in range(m)]
        mat_s = [[False for _ in range(m)] for p in range(m)]

        def _fidx(v_nm: str, sgn: int) -> int:
            return 2 * v_idx[v_nm] + (0 if sgn > 0 else 1)

        def _tighten(p: int, q: int, w: int, st: bool) -> None:
            if w < mat_w[p][q] or (w == mat_w[p][q] and st and not mat_s[p][q]):
                mat_w[p][q] = w; mat_s[p][q] = st

        def _add_leq(terms: List[Tuple[int, str]], bound: int, strict_op: bool, is_disc: bool) -> None:
            eff_b = bound - 1 if (strict_op and is_disc) else bound
            eff_s = strict_op and (not is_disc)
            if len(terms) == 1:
                c1, v1 = terms[0]; qf = _fidx(v1, c1)
                _tighten(qf ^ 1, qf, 2 * eff_b, eff_s)
            elif len(terms) == 2:
                (c1, v1), (c2, v2) = terms; qf = _fidx(v1, c1); pf = _fidx(v2, -c2)
                _tighten(pf, qf, eff_b, eff_s); _tighten(qf ^ 1, pf ^ 1, eff_b, eff_s)

        for op_n, ts, rhs, is_disc in constraints:
            neg_ts = [(-c, v) for c, v in ts]
            if op_n == "<=": _add_leq(ts, rhs, False, is_disc)
            elif op_n == "<": _add_leq(ts, rhs, True, is_disc)
            elif op_n == ">=": _add_leq(neg_ts, -rhs, False, is_disc)
            elif op_n == ">": _add_leq(neg_ts, -rhs, True, is_disc)
            elif op_n == "=": _add_leq(ts, rhs, False, is_disc); _add_leq(neg_ts, -rhs, False, is_disc)

        for k in range(m):
            bk = k ^ 1
            for i in range(m):
                for j in range(m):
                    if mat_w[i][k] < _INF and mat_w[k][j] < _INF:
                        _tighten(i, j, mat_w[i][k] + mat_w[k][j], mat_s[i][k] or mat_s[k][j])
                    if mat_w[i][k] < _INF and mat_w[k][bk] < _INF and mat_w[bk][j] < _INF:
                        _tighten(i, j, mat_w[i][k] + mat_w[k][bk] + mat_w[bk][j], mat_s[i][k] or mat_s[k][bk] or mat_s[bk][j])

        for p in range(m):
            if mat_w[p][p] < 0 or (mat_w[p][p] == 0 and mat_s[p][p]):
                return f"Octagon/DBM cycle contradiction on variables {vars_list}"
            bp = p ^ 1
            if mat_w[p][bp] < _INF and mat_w[bp][p] < _INF:
                tot_w = mat_w[p][bp] + mat_w[bp][p]; tot_s = mat_s[p][bp] or mat_s[bp][p]
                if tot_w < 0 or (tot_w == 0 and tot_s):
                    return f"Unary bound contradiction on '{vars_list[p // 2]}'"

        int_nodes = [p for p in range(m) if vars_list[p // 2] in int_vars]
        if int_nodes:
            for p in int_nodes:
                bp = p ^ 1
                if mat_w[p][bp] < _INF:
                    if mat_s[p][bp]: mat_w[p][bp] -= 1; mat_s[p][bp] = False
                    mat_w[p][bp] = 2 * (mat_w[p][bp] // 2)
            for p in int_nodes:
                bp = p ^ 1
                if mat_w[p][bp] >= _INF: continue
                for q in int_nodes:
                    bq = q ^ 1
                    if mat_w[bq][q] < _INF:
                        tc = (mat_w[p][bp] + mat_w[bq][q]) // 2
                        if tc < mat_w[p][q]: mat_w[p][q] = tc; mat_s[p][q] = False
            for k in range(m):
                for i in range(m):
                    if mat_w[i][k] >= _INF: continue
                    for j in range(m):
                        if mat_w[k][j] < _INF:
                            _tighten(i, j, mat_w[i][k] + mat_w[k][j], mat_s[i][k] or mat_s[k][j])
            for p in range(m):
                if mat_w[p][p] < 0 or (mat_w[p][p] == 0 and mat_s[p][p]):
                    return f"Integer Octagon parity/tight-closure vacuity on {vars_list}"
                bp = p ^ 1
                if mat_w[p][bp] < _INF and mat_w[bp][p] < _INF:
                    tot_w = mat_w[p][bp] + mat_w[bp][p]; tot_s = mat_s[p][bp] or mat_s[bp][p]
                    if tot_w < 0 or (tot_w == 0 and tot_s):
                        return f"Integer Unary bound contradiction on '{vars_list[p // 2]}'"
        return None


class ProofGateG26HardenedV4Auditor:
    _DECL_HEADER_RE = _DECL_HEADER_RE
    DECL_RE = re.compile(
        r"^[ \t]*(?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|scoped|local|unsafe)\s+)*"
        r"(theorem|lemma|def|example)(?:[ \t]+([A-Za-z0-9_'\.]+))?",
        re.MULTILINE,
    )
    DIV_ZERO_LITERAL_RE = re.compile(r"(?<![\w])/\s*0(?![\w\.])|\b(?:Nat\.div|Int\.ediv|Int\.tdiv|HDiv\.hDiv)\b[^\n]*\b0\b")
    DIV_GENERAL_RE = re.compile(r"(?<![/\w])([a-zA-Z_][\w']*|\d+)\s*/\s*([a-zA-Z_][\w']*)")
    RECIP_ZERO_RE = re.compile(r"\b0\s*⁻¹|\b(?:Inv\.inv|HInv\.hInv)\s+0\b|\b0\s*\^\s*\(\s*-\s*1\b")
    RECIP_VAR_RE = re.compile(r"\b([a-zA-Z_][\w']*)\s*⁻¹|\b(?:Inv\.inv|HInv\.hInv)\s+([a-zA-Z_][\w']*)\b|\b([a-zA-Z_][\w']*)\s*\^\s*\(\s*-\s*1\b")
    TSUM_RE = re.compile(r"∑'|\btsum\b")
    POLY_OP_RE = re.compile(r"\b([a-zA-Z_][\w']*)\.(natDegree|leadingCoeff|degree)\b|\bPolynomial\.(natDegree|leadingCoeff|degree)\s+([a-zA-Z_][\w']*)")
    NAT_SUB_EXPLICIT_RE = re.compile(r"\bNat\.sub\s+([a-zA-Z_][\w']*)\s+([a-zA-Z_][\w']*)")
    NAT_SUB_INFIX_RE = re.compile(r"\(\s*([a-zA-Z_][\w']*)\s*-\s*([a-zA-Z_][\w']*)\s*:\s*(?:Nat|ℕ)\s*\)")
    REAL_LOG_RE = re.compile(r"\bReal\.log(?:\s+\(\s*(-?\d+(?:\.\d+)?)\s*\)|\s+(-?\d+(?:\.\d+)?)|\s+([a-zA-Z_][\w']*))")
    EMPTY_SUP_RE = re.compile(r"\b(Finset\.sup|sSup|iSup)\b[^\n]*(?:∅|\bempty\b|\bEmpty\b)")
    SSUP_VAR_RE = re.compile(r"\bsSup\s+([a-zA-Z_][\w']*)")
    ANSWER_RESTATE_RE = re.compile(r"\{\s*([a-zA-Z_][\w']*)\s*(?::[^|]*)?\|\s*[^}]+\}\s*:=\s*rfl")
    BINDER_DECL_RE = re.compile(r"[\(\{\[]\s*([a-zA-Z_][\w']*(?:\s+[a-zA-Z_][\w']*)*)\s*:")
    QUANT_BINDER_RE = re.compile(r"(?:∀|∃|fun|λ|let)\s+([a-zA-Z_][\w']*)")
    DEBRUIJN_REF_RE = re.compile(r"(?<![a-zA-Z0-9_])#(\d+)\b")

    def _split_declarations(self, clean_code: str) -> List[Tuple[int, str, str, str]]:
        matches = list(self.DECL_RE.finditer(clean_code))
        if not matches:
            return [(1, "snippet", "anon", clean_code)]
        out: List[Tuple[int, str, str, str]] = []
        for k, m in enumerate(matches):
            st_byte = m.start()
            end_byte = matches[k + 1].start() if k + 1 < len(matches) else len(clean_code)
            base_line = clean_code.count("\n", 0, st_byte) + 1
            kind = m.group(1)
            dname = m.group(2) or f"anon_line_{base_line}"
            out.append((base_line, kind, dname, clean_code[st_byte:end_byte].rstrip("\n")))
        return out

    @staticmethod
    def _has_positive_guard(pos_hyps: Sequence[str], patterns: Sequence[str]) -> bool:
        return any(re.search(pat, hyp) for hyp in pos_hyps for pat in patterns)

    def _check_debruijn_scope(self, decl_text: str, base_line: int, decl_name: str) -> List[AuditFinding]:
        findings: List[AuditFinding] = []; bound_count = 0
        for offset, line in enumerate(decl_text.splitlines()):
            for m in self.BINDER_DECL_RE.finditer(line): bound_count += len(m.group(1).split())
            for _ in self.QUANT_BINDER_RE.finditer(line): bound_count += 1
            for m in self.DEBRUIJN_REF_RE.finditer(line):
                db_idx = int(m.group(1))
                if db_idx >= bound_count:
                    findings.append(AuditFinding("DeBruijnScopeStackGuard", "BLOCK", base_line + offset, f"De Bruijn index #{db_idx} exceeds active binder depth {bound_count}", decl_name))
        return findings

    def audit(self, lean_code: str) -> AuditReport:
        assert_kural3_zero_chr36_g26(lean_code)
        clean_code = lex_lean4_code_only_v4(lean_code)
        findings: List[AuditFinding] = []
        decls = self._split_declarations(clean_code)
        junk_hits = 0; interval_hits = 0; unbound_debruijn_refs = 0

        for base_line, kind, decl_name, decl in decls:
            sig, _body = split_decl_signature_and_body_v4(decl)
            is_eq_compiler = _body.lstrip().startswith("|")
            scan_sig = f"{sig}\n{_body}" if is_eq_compiler else sig
            binders, goal_raw = split_binders_and_goal_v4(sig)
            pos_hyps, nat_vars, int_vars = extract_positive_hypotheses_v4(binders, goal_raw)
            unsat_msg = MineOctagon2NTightClosureV4.check_hypotheses_unsat(pos_hyps, nat_vars, int_vars)
            if unsat_msg is not None:
                interval_hits += 1
                findings.append(AuditFinding("BidirectionalIntervalGuard", "BLOCK", base_line, unsat_msg, decl_name))
            db_f = self._check_debruijn_scope(decl, base_line, decl_name)
            unbound_debruijn_refs += len(db_f); findings.extend(db_f)
            if self.TSUM_RE.search(scan_sig) and not self._has_positive_guard(pos_hyps, [r"\bSummable\b", r"\bHasSum\b", r"\bMultipliable\b"]):
                junk_hits += 1
                findings.append(AuditFinding("JunkTsumGuard", "BLOCK", base_line, "Unguarded tsum without positive Summable or HasSum hypothesis", decl_name))
            for m in self.POLY_OP_RE.finditer(scan_sig):
                var = m.group(1) or m.group(4)
                if var and not self._has_positive_guard(pos_hyps, [rf"\b{re.escape(var)}\s*(?:≠|!=)\s*0\b", rf"\b0\s*(?:≠|!=)\s*{re.escape(var)}\b", rf"\bNeZero\s+{re.escape(var)}\b", rf"\b{re.escape(var)}\.Monic\b", rf"\bMonic\s+{re.escape(var)}\b"]):
                    junk_hits += 1; findings.append(AuditFinding("PolyZeroGuard", "BLOCK", base_line, f"Unguarded polynomial degree/leadingCoeff on '{var}'", decl_name)); break
            nat_sub_pairs = [(m.group(1), m.group(2)) for m in self.NAT_SUB_EXPLICIT_RE.finditer(scan_sig)] + [(m.group(1), m.group(2)) for m in self.NAT_SUB_INFIX_RE.finditer(scan_sig)]
            for a_v, b_v in nat_sub_pairs:
                if not self._has_positive_guard(pos_hyps, [rf"\b{re.escape(b_v)}\s*(?:≤|<=|<)\s*{re.escape(a_v)}\b", rf"\b{re.escape(a_v)}\s*(?:≥|>=|>)\s*{re.escape(b_v)}\b"]):
                    junk_hits += 1; findings.append(AuditFinding("NatSubUnderflowGuard", "BLOCK", base_line, f"Unguarded Nat subtraction ({a_v} - {b_v})", decl_name)); break
            if self.DIV_ZERO_LITERAL_RE.search(scan_sig) or self.RECIP_ZERO_RE.search(scan_sig):
                junk_hits += 1; findings.append(AuditFinding("DivByZeroGuard", "BLOCK", base_line, "Literal division or reciprocal by zero detected", decl_name))
            else:
                div_denoms = [m.group(2) for m in self.DIV_GENERAL_RE.finditer(scan_sig) if m.group(2) not in {"Nat", "Int", "Real", "Rat"}]
                for m in self.RECIP_VAR_RE.finditer(scan_sig):
                    rvar = m.group(1) or m.group(2) or m.group(3)
                    if rvar and rvar not in {"Nat", "Int", "Real", "Rat"}: div_denoms.append(rvar)
                for denom in div_denoms:
                    if not self._has_positive_guard(pos_hyps, [rf"\b{re.escape(denom)}\s*(?:≠|!=|>|<)\s*0\b", rf"\b0\s*(?:≠|!=|<|>)\s*{re.escape(denom)}\b", rf"\bNeZero\s+{re.escape(denom)}\b", rf"\bPos\s+{re.escape(denom)}\b", rf"\bIsUnit\s+{re.escape(denom)}\b"]):
                        junk_hits += 1; findings.append(AuditFinding("DivByZeroGuard", "BLOCK", base_line, f"Unguarded division/reciprocal on '{denom}'", decl_name)); break
            for m in self.REAL_LOG_RE.finditer(scan_sig):
                lit = m.group(1) or m.group(2); var = m.group(3)
                if lit is not None and float(lit) <= 0.0:
                    junk_hits += 1; findings.append(AuditFinding("LogNonPosGuard", "BLOCK", base_line, f"Real.log applied to non-positive literal ({lit})", decl_name)); break
                elif var is not None and not self._has_positive_guard(pos_hyps, [rf"\b0\s*<\s*{re.escape(var)}\b", rf"\b{re.escape(var)}\s*>\s*0\b", rf"\b{re.escape(var)}\s*∈\s*Set\.Ioi\s+0\b", rf"\bPos\s+{re.escape(var)}\b"]):
                    junk_hits += 1; findings.append(AuditFinding("LogNonPosGuard", "BLOCK", base_line, f"Unguarded Real.log {var}", decl_name)); break
            if self.EMPTY_SUP_RE.search(scan_sig):
                junk_hits += 1; findings.append(AuditFinding("EmptySupGuard", "BLOCK", base_line, "Supremum over empty set detected", decl_name))
            else:
                for m in self.SSUP_VAR_RE.finditer(scan_sig):
                    svar = m.group(1)
                    if not (self._has_positive_guard(pos_hyps, [rf"\b{re.escape(svar)}\.Nonempty\b", rf"\bSet\.Nonempty\s+{re.escape(svar)}\b"]) and self._has_positive_guard(pos_hyps, [rf"\bBddAbove\s+{re.escape(svar)}\b"])):
                        junk_hits += 1; findings.append(AuditFinding("EmptySupGuard", "BLOCK", base_line, f"Unguarded sSup {svar}", decl_name)); break
            if kind in ("theorem", "lemma", "example") and (
                re.match(r"^\s*True\s*\Z", goal_raw)
                or (is_eq_compiler and re.match(r"^\s*True\s*\Z", goal_raw.split("→")[-1].split("->")[-1]))
            ):
                findings.append(AuditFinding("VacuousGoalGuard", "BLOCK", base_line, "Declaration target is trivially True", decl_name))
            if re.search(r"\bFalse\s*(?:→|->)", sig) or any(re.match(r"^False\b", h) for h in pos_hyps):
                findings.append(AuditFinding("VacuousGoalGuard", "BLOCK", base_line, "Ex-falso vacuous hypothesis detected", decl_name))
            if self.ANSWER_RESTATE_RE.search(decl):
                findings.append(AuditFinding("AnswerRestatementGuard", "BLOCK", base_line, "Answer-restatement set-builder shortcut", decl_name))

        return AuditReport(passed=not any(f.severity == "BLOCK" for f in findings), findings=findings, stats={"total_lines": len(lean_code.splitlines()), "declarations_audited": len(decls), "findings_count": len(findings), "junk_hits": junk_hits, "interval_hits": interval_hits, "unbound_debruijn_refs": unbound_debruijn_refs})


ProofGateG26HardenedV3Auditor = ProofGateG26HardenedV4Auditor


def _cyclic_jacobi_eigs_v4(sym: Sequence[Sequence[float]], max_sweeps: int = 60, tol: float = 1e-13) -> Tuple[List[float], float]:
    m = len(sym)
    if m == 0: return [], 0.0
    if m == 1: return [float(sym[0][0])], 0.0
    a = [[float(x) for x in row] for row in sym]
    for _sweep in range(max_sweeps):
        max_off = 0.0
        for p in range(m - 1):
            for q in range(p + 1, m):
                apq = a[p][q]
                if abs(apq) > max_off: max_off = abs(apq)
                if abs(apq) < tol: continue
                app, aqq = a[p][p], a[q][q]
                theta = (math.pi / 4.0) if abs(app - aqq) < 1e-15 else 0.5 * math.atan2(2.0 * apq, app - aqq)
                c, s = math.cos(theta), math.sin(theta)
                for k in range(m):
                    if k != p and k != q:
                        akp, akq = a[k][p], a[k][q]
                        a[k][p] = a[p][k] = c * akp + s * akq
                        a[k][q] = a[q][k] = -s * akp + c * akq
                a[p][p] = c * c * app + 2.0 * s * c * apq + s * s * aqq
                a[q][q] = s * s * app - 2.0 * s * c * apq + c * c * aqq
                a[p][q] = a[q][p] = 0.0
        if max_off < tol: break
    return [a[i][i] for i in range(m)], max((abs(a[i][j]) for i in range(m) for j in range(i + 1, m)), default=0.0)


def _vendi_metrics_from_eigs_v4(eigs: Sequence[float], tau: float) -> Tuple[float, float, float]:
    pos = [max(0.0, lam) for lam in eigs]
    sum_raw = sum(pos); sum_sq_raw = sum(x * x for x in pos)
    raw_vs2 = (sum_raw * sum_raw / sum_sq_raw) if sum_sq_raw > 1e-18 else 0.0
    vs1 = math.exp(-sum(p * math.log(p) for p in [x / sum_raw for x in pos if x > 1e-15])) if sum_raw > 1e-18 else 0.0
    shrunk = [lam / (lam + tau) for lam in pos if lam > 1e-12]
    s1 = sum(shrunk); s2 = sum(x * x for x in shrunk)
    vs2 = (s1 * s1 / s2) if s2 > 1e-18 else 0.0
    return vs2, raw_vs2, vs1


def safe_vendi_vs2_with_vas(
    kernel_matrix: Sequence[Sequence[Any]],
    norms_sq: Optional[Sequence[Any]] = None,
    qualities: Optional[Sequence[Any]] = None,
    tau: Any = 1.0,
    psd_tol: float = 1e-8,
    vs2_floor: Any = 3.0,
    sybil_vas_tol: float = -1e-4,
) -> Dict[str, Any]:
    if not isinstance(kernel_matrix, (list, tuple)) or len(kernel_matrix) == 0:
        return {"valid": False, "gate_passed": False, "reason": "empty_matrix", "vs2": 0.0, "raw_vs2": 0.0, "active_count": 0}
    if not _is_strict_real_number(tau) or not math.isfinite(float(tau)) or float(tau) < 1.0:
        return {"valid": False, "gate_passed": False, "reason": "invalid_tau", "vs2": 0.0, "raw_vs2": 0.0, "active_count": 0}
    if not _is_strict_real_number(vs2_floor) or not math.isfinite(float(vs2_floor)) or float(vs2_floor) <= 0.0:
        return {"valid": False, "gate_passed": False, "reason": "invalid_vs2_floor", "vs2": 0.0, "raw_vs2": 0.0, "active_count": 0}
    tau_f, floor_f = float(tau), float(vs2_floor)
    n = len(kernel_matrix)
    if any(not isinstance(row, (list, tuple)) or len(row) != n for row in kernel_matrix):
        return {"valid": False, "gate_passed": False, "reason": "non_square_matrix", "vs2": 0.0, "raw_vs2": 0.0, "active_count": 0}
    for row in kernel_matrix:
        for cell in row:
            if not _is_strict_real_number(cell) or not math.isfinite(float(cell)):
                return {"valid": False, "gate_passed": False, "reason": "non_numeric_or_bool_entry", "vs2": 0.0, "raw_vs2": 0.0, "active_count": 0}
    if norms_sq is None:
        norms_list = [float(kernel_matrix[i][i]) for i in range(n)]
    else:
        if not isinstance(norms_sq, (list, tuple)) or len(norms_sq) != n:
            return {"valid": False, "gate_passed": False, "reason": "norm_len_mismatch", "vs2": 0.0, "raw_vs2": 0.0, "active_count": 0}
        for x in norms_sq:
            if not _is_strict_real_number(x) or not math.isfinite(float(x)) or float(x) < -psd_tol:
                return {"valid": False, "gate_passed": False, "reason": "invalid_norms_sq", "vs2": 0.0, "raw_vs2": 0.0, "active_count": 0}
        norms_list = [float(x) for x in norms_sq]
    if any(x < -psd_tol for x in norms_list):
        return {"valid": False, "gate_passed": False, "reason": "negative_diagonal", "vs2": 0.0, "raw_vs2": 0.0, "active_count": 0}
    if qualities is not None:
        if not isinstance(qualities, (list, tuple)) or len(qualities) != n:
            return {"valid": False, "gate_passed": False, "reason": "qualities_len_mismatch", "vs2": 0.0, "raw_vs2": 0.0, "active_count": 0}
        for qv in qualities:
            if not _is_strict_real_number(qv) or not math.isfinite(float(qv)) or not (0.0 <= float(qv) <= 1.0):
                return {"valid": False, "gate_passed": False, "reason": "invalid_qualities", "vs2": 0.0, "raw_vs2": 0.0, "active_count": 0}
        q_list = [float(qv) for qv in qualities]
    else:
        q_list = [1.0] * n

    active_indices = [i for i, nrm in enumerate(norms_list) if nrm > 1e-12]
    m = len(active_indices)
    if m < 2:
        return {"valid": True, "gate_passed": False, "reason": "insufficient_nonzero_items", "vs2": float(m), "raw_vs2": float(m), "vs1": float(m), "qvs2": float(m) * (q_list[active_indices[0]] if m == 1 else 0.0), "active_count": m, "loo_vas2": {}, "sybil_clone_indices": []}

    sub = [[float(kernel_matrix[i][j]) for j in active_indices] for i in active_indices]
    max_asym = 0.0
    sym = [[0.0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            diff = abs(sub[i][j] - sub[j][i])
            if diff > max_asym: max_asym = diff
            sym[i][j] = 0.5 * (sub[i][j] + sub[j][i])
    if max_asym > 1e-6:
        return {"valid": False, "gate_passed": False, "reason": "asymmetric_kernel", "vs2": 0.0, "raw_vs2": 0.0, "active_count": m}

    eigs, rem_off = _cyclic_jacobi_eigs_v4(sym)
    frob_sym = sum(sym[i][j] * sym[i][j] for i in range(m) for j in range(m))
    frob_eigs = sum(ev * ev for ev in eigs)
    if rem_off > 1e-8 or abs(frob_sym - frob_eigs) > 1e-6 * max(1.0, frob_sym):
        return {"valid": False, "gate_passed": False, "reason": "jacobi_non_convergent", "vs2": 0.0, "raw_vs2": 0.0, "active_count": m}
    min_eig = min(eigs)
    if min_eig < -psd_tol:
        return {"valid": False, "gate_passed": False, "reason": f"non_psd_min_eig_{min_eig:.3e}", "vs2": 0.0, "raw_vs2": 0.0, "min_eig": min_eig, "active_count": m}

    vs2, raw_vs2, vs1 = _vendi_metrics_from_eigs_v4(eigs, tau_f)
    mean_q = sum(q_list[idx] for idx in active_indices) / float(m)
    qvs2 = mean_q * vs2
    log_vs2 = math.log(max(vs2, 1e-12))

    loo_vas2: Dict[int, float] = {}
    sybil_clones: List[int] = []
    for pos_i, orig_idx in enumerate(active_indices):
        sub_loo = [[sym[r][c] for c in range(m) if c != pos_i] for r in range(m) if r != pos_i]
        eigs_loo, _ = _cyclic_jacobi_eigs_v4(sub_loo)
        vs2_loo, raw_vs2_loo, _ = _vendi_metrics_from_eigs_v4(eigs_loo, tau_f)
        vas = log_vs2 - math.log(max(vs2_loo, 1e-12))
        loo_vas2[orig_idx] = round(vas, 6)
        if vas < sybil_vas_tol:
            sybil_clones.append(orig_idx)

    if sybil_clones:
        gate_passed, reason = False, "sybil_clone_detected"
    elif raw_vs2 < floor_f:
        gate_passed, reason = False, "raw_vs2_below_floor"
    elif vs2 < floor_f:
        gate_passed, reason = False, "vs2_below_floor"
    else:
        gate_passed, reason = True, "ok"

    return {
        "valid": True,
        "gate_passed": gate_passed,
        "reason": reason,
        "vs2": round(vs2, 6),
        "raw_vs2": round(raw_vs2, 6),
        "vs1": round(vs1, 6),
        "qvs2": round(qvs2, 6),
        "min_eig": round(min_eig, 9),
        "frob_conservation_err": round(abs(frob_sym - frob_eigs), 12),
        "active_count": m,
        "loo_vas2": loo_vas2,
        "sybil_clone_indices": sybil_clones,
    }


def _is_pure_py_expr_g26(node: ast.AST) -> bool:
    return not any(isinstance(sub, (ast.Call, ast.NamedExpr, ast.Yield, ast.YieldFrom, ast.Await)) for sub in ast.walk(node))


def _extract_affine_int_expr_g26(node: ast.AST) -> Optional[Tuple[Dict[str, int], int]]:
    if isinstance(node, ast.Constant):
        return ({}, int(node.value)) if type(node.value) is int else None
    if isinstance(node, ast.Name):
        return {node.id: 1}, 0
    if isinstance(node, ast.UnaryOp):
        sub = _extract_affine_int_expr_g26(node.operand)
        if sub is None: return None
        coeffs, c0 = sub
        if isinstance(node.op, ast.UAdd): return dict(coeffs), c0
        if isinstance(node.op, ast.USub): return {k: -v for k, v in coeffs.items() if v != 0}, -c0
        return None
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, (ast.Add, ast.Sub)):
            lr = _extract_affine_int_expr_g26(node.left); rr = _extract_affine_int_expr_g26(node.right)
            if lr is None or rr is None: return None
            lc, l0 = lr; rc, r0 = rr; sgn = 1 if isinstance(node.op, ast.Add) else -1
            merged = dict(lc)
            for k, v in rc.items():
                nv = merged.get(k, 0) + sgn * v
                if nv == 0: merged.pop(k, None)
                else: merged[k] = nv
            return merged, l0 + sgn * r0
        if isinstance(node.op, ast.Mult):
            lr = _extract_affine_int_expr_g26(node.left); rr = _extract_affine_int_expr_g26(node.right)
            if lr is None or rr is None: return None
            lc, l0 = lr; rc, r0 = rr
            if not lc: return ({}, 0) if l0 == 0 else ({k: l0 * v for k, v in rc.items()}, l0 * r0)
            if not rc: return ({}, 0) if r0 == 0 else ({k: r0 * v for k, v in lc.items()}, r0 * l0)
            return None
    return None


def _negate_linear_atom_g26(atom: Tuple[Tuple[Tuple[str, int], ...], str, int]) -> Optional[Tuple[Tuple[Tuple[str, int], ...], str, int]]:
    coeffs, op_s, rhs_v = atom
    neg_c = tuple((k, -v) for k, v in coeffs)
    if op_s == "<=": return (neg_c, "<", -rhs_v)
    if op_s == "<": return (neg_c, "<=", -rhs_v)
    if op_s == "==": return (coeffs, "!=", rhs_v)
    if op_s == "!=": return (coeffs, "==", rhs_v)
    return None


def _build_linear_atom_g26(raw_coeffs: Mapping[str, int], op_s: str, rhs_v: int) -> Tuple[Tuple[Tuple[str, int], ...], str, int]:
    clean = tuple(sorted((k, int(v)) for k, v in raw_coeffs.items() if int(v) != 0))
    if op_s == ">=": return (tuple((k, -v) for k, v in clean), "<=", -int(rhs_v))
    if op_s == ">": return (tuple((k, -v) for k, v in clean), "<", -int(rhs_v))
    if op_s == "=": op_s = "=="
    return (clean, op_s, int(rhs_v))


def _parse_py_test_to_dnf_g26(test_node: ast.AST) -> Optional[List[List[Tuple[Tuple[Tuple[str, int], ...], str, int]]]]:
    if not _is_pure_py_expr_g26(test_node): return None
    if isinstance(test_node, ast.Constant) and type(test_node.value) is bool:
        return [] if test_node.value is False else [[]]
    if isinstance(test_node, ast.UnaryOp) and isinstance(test_node.op, ast.Not):
        opnd = test_node.operand
        if isinstance(opnd, ast.Constant) and type(opnd.value) is bool:
            return [] if opnd.value else [[]]
        if isinstance(opnd, ast.UnaryOp) and isinstance(opnd.op, ast.Not):
            return _parse_py_test_to_dnf_g26(opnd.operand)
        if isinstance(opnd, ast.Compare) and len(opnd.ops) >= 1:
            sub = _parse_py_test_to_dnf_g26(opnd)
            if sub is not None and len(sub) == 1 and len(sub[0]) >= 1:
                neg_clauses = []
                for atom_i in sub[0]:
                    neg_a = _negate_linear_atom_g26(atom_i)
                    if neg_a is None: return None
                    neg_clauses.append([neg_a])
                return neg_clauses if len(neg_clauses) <= 32 else None
        if isinstance(opnd, ast.BoolOp) and isinstance(opnd.op, ast.Or):
            return _parse_py_test_to_dnf_g26(ast.BoolOp(op=ast.And(), values=[ast.UnaryOp(op=ast.Not(), operand=v) for v in opnd.values]))
        if isinstance(opnd, ast.BoolOp) and isinstance(opnd.op, ast.And):
            return _parse_py_test_to_dnf_g26(ast.BoolOp(op=ast.Or(), values=[ast.UnaryOp(op=ast.Not(), operand=v) for v in opnd.values]))
        return None
    if isinstance(test_node, ast.Compare):
        op_map = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
        exprs = [test_node.left] + list(test_node.comparators)
        conj: List[Tuple[Tuple[Tuple[str, int], ...], str, int]] = []
        for idx, op_ast in enumerate(test_node.ops):
            op_t = type(op_ast)
            if op_t not in op_map: return None
            la = _extract_affine_int_expr_g26(exprs[idx]); ra = _extract_affine_int_expr_g26(exprs[idx + 1])
            if la is None or ra is None: return None
            lc, l0 = la; rc, r0 = ra
            diff_c = dict(lc)
            for k, v in rc.items():
                nv = diff_c.get(k, 0) - v
                if nv == 0: diff_c.pop(k, None)
                else: diff_c[k] = nv
            conj.append(_build_linear_atom_g26(diff_c, op_map[op_t], r0 - l0))
        return [conj]
    if isinstance(test_node, ast.BoolOp):
        if isinstance(test_node.op, ast.And):
            acc: List[List[Tuple[Tuple[Tuple[str, int], ...], str, int]]] = [[]]
            for v in test_node.values:
                sub = _parse_py_test_to_dnf_g26(v)
                if sub is None: return None
                if len(sub) == 0: return []
                nxt = [c1 + c2 for c1 in acc for c2 in sub]
                if len(nxt) > 32: return None
                acc = nxt
            return acc
        if isinstance(test_node.op, ast.Or):
            out_or: List[List[Tuple[Tuple[Tuple[str, int], ...], str, int]]] = []
            for v in test_node.values:
                sub = _parse_py_test_to_dnf_g26(v)
                if sub is None: return None
                out_or.extend(sub)
                if len(out_or) > 32: return None
            return out_or
    return None


def _check_conj_atoms_unsat_g26(atoms: Sequence[Tuple[Tuple[Tuple[str, int], ...], str, int]], int_vars: Set[str]) -> bool:
    pos_hyps: List[str] = []
    for coeffs, op_s, rhs_v in atoms:
        if not coeffs:
            ok = (op_s == "<=" and 0 <= rhs_v) or (op_s == "<" and 0 < rhs_v) or (op_s == "==" and 0 == rhs_v) or (op_s == "!=" and 0 != rhs_v)
            if not ok: return True
            continue
        if op_s == "!=": continue
        all_disc = all(k in int_vars for k, _ in coeffs)
        g = 0
        for _, c in coeffs: g = math.gcd(g, abs(c))
        if all_disc and g > 1:
            if op_s == "==" and (rhs_v % g) != 0: return True
            norm_c = [(k, c // g) for k, c in coeffs]
            eff_r = (rhs_v // g) if op_s in ("<=", "==") else ((rhs_v - 1) // g)
            eff_op = "=" if op_s == "==" else "<="
            if len(norm_c) == 1 and abs(norm_c[0][1]) == 1:
                pos_hyps.append(f"{'-' if norm_c[0][1] < 0 else ''}{norm_c[0][0]} {eff_op} {eff_r}")
            elif len(norm_c) == 2 and all(abs(c) == 1 for _, c in norm_c):
                pos_hyps.append(f"{'-' if norm_c[0][1] < 0 else ''}{norm_c[0][0]} {'-' if norm_c[1][1] < 0 else '+'} {norm_c[1][0]} {eff_op} {eff_r}")
            continue
        op_lean = "=" if op_s == "==" else op_s
        if len(coeffs) == 1 and abs(coeffs[0][1]) == 1:
            pos_hyps.append(f"{'-' if coeffs[0][1] < 0 else ''}{coeffs[0][0]} {op_lean} {rhs_v}")
        elif len(coeffs) == 2 and all(abs(c) == 1 for _, c in coeffs):
            pos_hyps.append(f"{'-' if coeffs[0][1] < 0 else ''}{coeffs[0][0]} {'-' if coeffs[1][1] < 0 else '+'} {coeffs[1][0]} {op_lean} {rhs_v}")
    return MineOctagon2NTightClosureV4.check_hypotheses_unsat(pos_hyps, set(), int_vars) is not None


def _infer_fn_numeric_types_g26(fn_node: ast.FunctionDef) -> Tuple[FrozenSet[str], FrozenSet[str]]:
    continuous: Set[str] = set(); explicit_int: Set[str] = set(); all_params: Set[str] = set()
    all_args = list(fn_node.args.posonlyargs) + list(fn_node.args.args) + list(fn_node.args.kwonlyargs)
    defs_pad = [None] * (len(fn_node.args.posonlyargs) + len(fn_node.args.args) - len(fn_node.args.defaults)) + list(fn_node.args.defaults)
    for idx, arg in enumerate(all_args):
        all_params.add(arg.arg)
        if arg.annotation is not None:
            ann_s = ast.unparse(arg.annotation).strip()
            if ann_s in _DISC_TYPES_G26: explicit_int.add(arg.arg)
            else: continuous.add(arg.arg)
        if idx < len(defs_pad) and defs_pad[idx] is not None:
            dn = defs_pad[idx]
            if isinstance(dn, ast.Constant) and type(dn.value) in (float, bool): continuous.add(arg.arg)
            elif isinstance(dn, ast.Constant) and type(dn.value) is int and arg.arg not in continuous: explicit_int.add(arg.arg)
    has_float = fn_node.returns is not None and any(t in ast.unparse(fn_node.returns) for t in _CONT_TYPES_G26)
    int_ops_vars: Set[str] = set()
    for nd in ast.walk(fn_node):
        if isinstance(nd, ast.AnnAssign) and isinstance(nd.target, ast.Name) and nd.annotation is not None:
            ann_s = ast.unparse(nd.annotation)
            if any(t in ann_s for t in _CONT_TYPES_G26) or "bool" in ann_s: continuous.add(nd.target.id); has_float = True
            elif any(t in ann_s for t in _DISC_TYPES_G26): explicit_int.add(nd.target.id)
        elif isinstance(nd, ast.Constant) and type(nd.value) is float: has_float = True
        elif isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name) and nd.func.id == "Decimal": has_float = True
        elif isinstance(nd, ast.BinOp) and isinstance(nd.op, ast.Div):
            has_float = True
            for sub in ast.walk(nd):
                if isinstance(sub, ast.Name): continuous.add(sub.id)
        elif isinstance(nd, ast.BinOp) and isinstance(nd.op, (ast.FloorDiv, ast.Mod, ast.LShift, ast.RShift, ast.BitAnd, ast.BitOr, ast.BitXor)):
            for sub in ast.walk(nd):
                if isinstance(sub, ast.Name) and sub.id not in _SAFE_PY_BUILTINS_G26: int_ops_vars.add(sub.id)
    all_names = {nd.id for st in fn_node.body for nd in ast.walk(st) if isinstance(nd, ast.Name) and nd.id not in _SAFE_PY_BUILTINS_G26} | all_params
    cert_ints = ((all_names - continuous) | explicit_int) if not has_float else ((explicit_int | int_ops_vars) - continuous)
    return frozenset(cert_ints), frozenset(continuous)


def _eliminate_dead_stores_block_g26(stmts: List[ast.stmt], live_after: Set[str]) -> Tuple[List[ast.stmt], Set[str]]:
    live = set(live_after); kept_rev: List[ast.stmt] = []
    for st in reversed(stmts):
        if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
            tgt = st.targets[0].id
            if tgt not in live and _is_pure_py_expr_g26(st.value): continue
            live.discard(tgt)
            for sub in ast.walk(st.value):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load): live.add(sub.id)
            kept_rev.append(st)
        elif isinstance(st, ast.If):
            b_clean, lb = _eliminate_dead_stores_block_g26(st.body, set(live))
            e_clean, le = _eliminate_dead_stores_block_g26(st.orelse, set(live))
            st.body = b_clean or [ast.Pass()]; st.orelse = e_clean
            live = lb | le
            for sub in ast.walk(st.test):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load): live.add(sub.id)
            kept_rev.append(st)
        else:
            for sub in ast.walk(st):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load): live.add(sub.id)
            kept_rev.append(st)
    return list(reversed(kept_rev)), live


class GuardedEmiCreativeDcAstSynthesizerV4:
    @staticmethod
    def _is_octagon_unsat_py_test(
        test_node: ast.AST,
        int_vars: Optional[FrozenSet[str]] = None,
        continuous_vars: FrozenSet[str] = frozenset(),
        active_atoms: Sequence[Tuple[Tuple[Tuple[str, int], ...], str, int]] = (),
    ) -> bool:
        if _HAS_EGGLOG_BRIDGE_G26:
            return _is_oct_unsat_v59(
                test_node,
                int_vars=int_vars,
                continuous_vars=continuous_vars,
                active_atoms=active_atoms,
            )
        dnf = _parse_py_test_to_dnf_g26(test_node)
        if dnf is None: return False
        if len(dnf) == 0: return True
        for conj in dnf:
            eff_ints = set(int_vars) if int_vars is not None else ({k for a in conj for k, _ in a[0]} - set(continuous_vars))
            if not _check_conj_atoms_unsat_g26(list(active_atoms) + conj, eff_ints):
                return False
        return True

    class _CanonicalizeEmiAndAlpha(ast.NodeTransformer):
        def __init__(self, strip_annotations: bool = True) -> None:
            self.var_map: Dict[str, str] = {}
            self.counter = 0
            self.strip_annotations = strip_annotations
            self.raw_int_vars: FrozenSet[str] = frozenset()
            self.raw_cont_vars: FrozenSet[str] = frozenset()
            self.canon_int_vars: Set[str] = set()
            self.canon_cont_vars: Set[str] = set()
            self.active_atoms: List[Tuple[Tuple[Tuple[str, int], ...], str, int]] = []

        def _canon_name(self, raw: str) -> str:
            if raw in _SAFE_PY_BUILTINS_G26:
                return raw
            if raw not in self.var_map:
                cname = f"v{self.counter}"
                self.var_map[raw] = cname
                self.counter += 1
                if raw in self.raw_int_vars: self.canon_int_vars.add(cname)
                if raw in self.raw_cont_vars: self.canon_cont_vars.add(cname)
            return self.var_map[raw]

        def _is_cert_int_expr(self, nd: ast.AST) -> bool:
            if isinstance(nd, ast.Constant): return type(nd.value) is int
            if isinstance(nd, ast.Name): return nd.id in self.canon_int_vars
            if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, (ast.UAdd, ast.USub)): return self._is_cert_int_expr(nd.operand)
            if isinstance(nd, ast.BinOp) and isinstance(nd.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)): return self._is_cert_int_expr(nd.left) and self._is_cert_int_expr(nd.right)
            if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name) and nd.func.id in ("max", "min", "abs", "int", "len"): return all(self._is_cert_int_expr(a) for a in nd.args)
            return False

        def _simplify_ctx_egraph_expr(self, expr: ast.expr) -> ast.expr:
            if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Sub):
                if self._is_cert_int_expr(expr.left) and ast.dump(expr.left) == ast.dump(expr.right):
                    return ast.Constant(value=0)
            if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and expr.func.id == "max" and len(expr.args) == 2 and isinstance(expr.args[0], ast.Constant) and type(expr.args[0].value) is int and expr.args[0].value == 0 and self.active_atoms and self._is_cert_int_expr(expr.args[1]):
                aff = _extract_affine_int_expr_g26(expr.args[1])
                if aff is not None:
                    coeffs, c0 = aff
                    if _check_conj_atoms_unsat_g26(list(self.active_atoms) + [_build_linear_atom_g26(coeffs, ">", -c0)], set(self.canon_int_vars)):
                        return ast.Constant(value=0)
                    if _check_conj_atoms_unsat_g26(list(self.active_atoms) + [_build_linear_atom_g26(coeffs, "<", -c0)], set(self.canon_int_vars)):
                        return expr.args[1]
            if isinstance(expr, ast.BinOp):
                if isinstance(expr.op, (ast.Add, ast.Sub)) and isinstance(expr.right, ast.Constant) and type(expr.right.value) is int and expr.right.value == 0 and self._is_cert_int_expr(expr.left):
                    return expr.left
                if isinstance(expr.op, ast.Add) and isinstance(expr.left, ast.Constant) and type(expr.left.value) is int and expr.left.value == 0 and self._is_cert_int_expr(expr.right):
                    return expr.right
                if isinstance(expr.op, ast.Mult) and isinstance(expr.right, ast.Constant) and type(expr.right.value) is int and expr.right.value == 1 and self._is_cert_int_expr(expr.left):
                    return expr.left
                if isinstance(expr.op, ast.Mult) and isinstance(expr.left, ast.Constant) and type(expr.left.value) is int and expr.left.value == 1 and self._is_cert_int_expr(expr.right):
                    return expr.right
            return expr

        def visit_FunctionDef(self, node: ast.FunctionDef) -> Any:
            self.raw_int_vars, self.raw_cont_vars = _infer_fn_numeric_types_g26(node)
            self.var_map.clear(); self.canon_int_vars.clear(); self.canon_cont_vars.clear(); self.active_atoms.clear(); self.counter = 0
            node.name = "fn_canon"
            if self.strip_annotations:
                node.returns = None
            for arg in list(node.args.posonlyargs) + list(node.args.args) + list(node.args.kwonlyargs):
                arg.arg = self._canon_name(arg.arg)
                if self.strip_annotations:
                    arg.annotation = None
            new_body: List[ast.stmt] = []
            for idx, st in enumerate(node.body):
                if idx == 0 and isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                    continue
                visited = self.visit(st)
                if isinstance(visited, list): new_body.extend(visited)
                elif visited is not None: new_body.append(visited)
            cleaned_body, _ = _eliminate_dead_stores_block_g26(new_body, set())
            node.body = cleaned_body or [ast.Pass()]
            return node

        def visit_AnnAssign(self, node: ast.AnnAssign) -> Any:
            if node.value is None:
                return None
            if not self.strip_annotations:
                return ast.AnnAssign(target=self.visit(node.target), annotation=node.annotation, value=self.visit(node.value), simple=node.simple)
            return self.visit(ast.Assign(targets=[node.target], value=node.value))

        def visit_Expr(self, node: ast.Expr) -> Any:
            val = self.visit(node.value)
            if isinstance(val, ast.NamedExpr):
                return ast.Assign(targets=[copy.deepcopy(val.target)], value=val.value)
            node.value = val; return node

        def visit_NamedExpr(self, node: ast.NamedExpr) -> Any:
            node.target = self.visit(node.target)
            node.value = self._simplify_ctx_egraph_expr(self.visit(node.value))
            return node

        def visit_Assign(self, node: ast.Assign) -> Any:
            node.targets = [self.visit(t) for t in node.targets]
            node.value = self._simplify_ctx_egraph_expr(self.visit(node.value))
            return node

        def visit_Return(self, node: ast.Return) -> Any:
            if node.value is not None:
                node.value = self._simplify_ctx_egraph_expr(self.visit(node.value))
            return node

        def visit_Call(self, node: ast.Call) -> Any:
            node.func = self.visit(node.func)
            node.args = [self._simplify_ctx_egraph_expr(self.visit(a)) for a in node.args]
            node.keywords = [self.visit(k) for k in node.keywords]
            return self._simplify_ctx_egraph_expr(node)

        def visit_If(self, node: ast.If) -> Any:
            if GuardedEmiCreativeDcAstSynthesizerV4._is_octagon_unsat_py_test(node.test, int_vars=self.raw_int_vars, continuous_vars=self.raw_cont_vars):
                out_e: List[ast.stmt] = []
                for st in node.orelse:
                    vs = self.visit(st)
                    if isinstance(vs, list): out_e.extend(vs)
                    elif vs is not None: out_e.append(vs)
                return out_e if out_e else None
            node.test = self.visit(node.test)
            if GuardedEmiCreativeDcAstSynthesizerV4._is_octagon_unsat_py_test(node.test, int_vars=frozenset(self.canon_int_vars), continuous_vars=frozenset(self.canon_cont_vars), active_atoms=self.active_atoms):
                out_e2: List[ast.stmt] = []
                for st in node.orelse:
                    vs = self.visit(st)
                    if isinstance(vs, list): out_e2.extend(vs)
                    elif vs is not None: out_e2.append(vs)
                return out_e2 if out_e2 else None
            saved_atoms = list(self.active_atoms)
            dnf = _parse_py_test_to_dnf_g26(node.test)
            if dnf is not None and len(dnf) == 1:
                self.active_atoms = saved_atoms + dnf[0]
            body_out: List[ast.stmt] = []
            for st in node.body:
                vs = self.visit(st)
                if isinstance(vs, list): body_out.extend(vs)
                elif vs is not None: body_out.append(vs)
            self.active_atoms = list(saved_atoms)
            if dnf is not None and len(dnf) == 1 and len(dnf[0]) == 1:
                neg_a = _negate_linear_atom_g26(dnf[0][0])
                if neg_a is not None: self.active_atoms = saved_atoms + [neg_a]
            else_out: List[ast.stmt] = []
            for st in node.orelse:
                vs = self.visit(st)
                if isinstance(vs, list): else_out.extend(vs)
                elif vs is not None: else_out.append(vs)
            self.active_atoms = saved_atoms
            node.body = body_out or [ast.Pass()]; node.orelse = else_out
            return node

        def visit_IfExp(self, node: ast.IfExp) -> Any:
            if isinstance(node.test, ast.Constant) and type(node.test.value) is bool:
                return self.visit(node.body if node.test.value else node.orelse)
            if GuardedEmiCreativeDcAstSynthesizerV4._is_octagon_unsat_py_test(node.test, int_vars=self.raw_int_vars, continuous_vars=self.raw_cont_vars):
                return self.visit(node.orelse)
            node.test = self.visit(node.test)
            if GuardedEmiCreativeDcAstSynthesizerV4._is_octagon_unsat_py_test(node.test, int_vars=frozenset(self.canon_int_vars), continuous_vars=frozenset(self.canon_cont_vars), active_atoms=self.active_atoms):
                return self.visit(node.orelse)
            node.body = self._simplify_ctx_egraph_expr(self.visit(node.body))
            node.orelse = self._simplify_ctx_egraph_expr(self.visit(node.orelse))
            if _is_pure_py_expr_g26(node.test) and ast.dump(node.body) == ast.dump(node.orelse):
                return node.body
            return node

        def visit_BinOp(self, node: ast.BinOp) -> Any:
            left = self.visit(node.left); right = self.visit(node.right)
            node.left, node.right = left, right
            return self._simplify_ctx_egraph_expr(node)

        def visit_Name(self, node: ast.Name) -> Any:
            node.id = self._canon_name(node.id); return node

    @classmethod
    def simplify_expr_via_egglog_egraph(
        cls,
        expr_node: ast.expr,
        int_vars: FrozenSet[str],
        active_atoms: Sequence[Any] = (),
        continuous_vars: FrozenSet[str] = frozenset(),
    ) -> Any:
        if _HAS_EGGLOG_BRIDGE_G26:
            return _EgglogBridgeSynthesizerV4.simplify_expr_via_egglog_egraph(
                expr_node,
                int_vars=int_vars,
                active_atoms=active_atoms,
                continuous_vars=continuous_vars,
            )
        return expr_node, None, {"status": "fallback_no_egglog"}

    @classmethod
    def canonicalize_python_ast(cls, source: str) -> ast.AST:
        assert_kural3_zero_chr36_g26(source)
        if _HAS_EGGLOG_BRIDGE_G26:
            return _EgglogBridgeSynthesizerV4.canonicalize_python_ast(source, use_egraph_rewrite=True)
        tree = ast.parse(source)
        pass1 = cls._CanonicalizeEmiAndAlpha(strip_annotations=False).visit(tree)
        ast.fix_missing_locations(pass1)
        pass2 = cls._CanonicalizeEmiAndAlpha(strip_annotations=True).visit(ast.parse(ast.unparse(pass1)))
        ast.fix_missing_locations(pass2)
        return pass2

    @classmethod
    def extract_depth2_multiset(cls, source: str) -> Dict[str, int]:
        tree = cls.canonicalize_python_ast(source)
        counts: Dict[str, int] = {}

        def _sig(nd: ast.AST, depth: int) -> str:
            tname = type(nd).__name__
            if isinstance(nd, ast.Name): tname = f"Name:{nd.id}"
            elif isinstance(nd, ast.Constant): tname = f"Const:{repr(nd.value)}"
            if depth == 0: return tname
            ch_sigs = [_sig(ch, depth - 1) for ch in ast.iter_child_nodes(nd)]
            return f"{tname}({','.join(ch_sigs)})" if ch_sigs else tname

        for nd in ast.walk(tree):
            if not isinstance(nd, (ast.Load, ast.Store, ast.Module)):
                key = _sig(nd, 2)
                counts[key] = counts.get(key, 0) + 1
        return counts

    @classmethod
    def build_schur_psd_gram_matrix(cls, sources: Sequence[str]) -> List[List[float]]:
        multisets = [cls.extract_depth2_multiset(s) for s in sources]
        cf_vecs: List[Tuple[float, ...]] = []
        for s in sources:
            tr = cls.canonicalize_python_ast(s)
            vec = (
                float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.If))),
                float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.IfExp))),
                float(sum(1 for x in ast.walk(tr) if isinstance(x, (ast.For, ast.While)))),
                float(sum(1 for x in ast.walk(tr) if isinstance(x, (ast.ListComp, ast.GeneratorExp)))),
                float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Call))),
                float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.BinOp))),
                float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Compare))),
                1.0,
            )
            nrm = math.sqrt(sum(v * v for v in vec))
            cf_vecs.append(tuple(v / nrm for v in vec))
        n = len(sources)
        gram = [[1.0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                ks_keys = set(multisets[i]) | set(multisets[j])
                num = sum(min(multisets[i].get(k, 0), multisets[j].get(k, 0)) for k in ks_keys)
                den = sum(max(multisets[i].get(k, 0), multisets[j].get(k, 0)) for k in ks_keys)
                k_ruz = (float(num) / float(den)) if den > 0 else 1.0
                k_cf = sum(cf_vecs[i][d] * cf_vecs[j][d] for d in range(len(cf_vecs[i])))
                gram[i][j] = gram[j][i] = (0.80 * k_ruz + 0.20 * k_cf) * k_ruz
        return gram

    @classmethod
    def creative_dc_blg_bf595dac_candidates(cls) -> Tuple[Tuple[str, str], ...]:
        return (
            ("op1_hinge_max_halfup", "def quote_cents(d_hkm, k_cas, b_c=5000, r_c=120, incl_hkm=5000):\n    ex_hkm = max(0, d_hkm - incl_hkm)\n    raw_num = b_c * 100 + r_c * ex_hkm\n    disc_bps = 8500 if k_cas >= 3 else 10000\n    return (raw_num * disc_bps + 500000) // 1000000\n"),
            ("op2_piecewise_branch_split", "def quote_cents(d_hkm, k_cas, b_c=5000, r_c=120, incl_hkm=5000):\n    if d_hkm <= incl_hkm:\n        if k_cas < 3:\n            return b_c\n        return (b_c * 85 + 50) // 100\n    delta = d_hkm - incl_hkm\n    gross_micro = (b_c * 100 + delta * r_c) * (85 if k_cas >= 3 else 100)\n    return (gross_micro + 5000) // 10000\n"),
            ("op3_subadditive_jump_compensator", "def quote_cents(d_hkm, k_cas, b_c=5000, r_c=120, incl_hkm=5000):\n    legacy_micro = b_c * 100 if d_hkm <= incl_hkm else b_c * 100 + r_c * d_hkm\n    jump_fix = 0 if d_hkm <= incl_hkm else r_c * incl_hkm\n    cont_micro = legacy_micro - jump_fix\n    scaled = cont_micro * 17 if k_cas >= 3 else cont_micro * 20\n    return (scaled + 1000) // 2000\n"),
            ("op4_bft_quorum_median_fold", "def quote_cents(d_hkm, k_cas, b_c=5000, r_c=120, incl_hkm=5000):\n    replicas = []\n    for _idx in enumerate((0, 1, 2)):\n        over = d_hkm - incl_hkm if d_hkm > incl_hkm else 0\n        mult = 85 if k_cas >= 3 else 100\n        replicas.append(((b_c * 100 + over * r_c) * mult + 5000) // 10000)\n    ordered = sorted(replicas)\n    return ordered[1]\n"),
            ("op5_stratum_chunk_accumulator", "def quote_cents(d_hkm, k_cas, b_c=5000, r_c=120, incl_hkm=5000):\n    rem = d_hkm - incl_hkm\n    whole_km = rem // 100 if rem > 0 else 0\n    frac_hkm = rem - whole_km * 100 if rem > 0 else 0\n    hun_cents = b_c * 100 + whole_km * r_c * 100 + frac_hkm * r_c\n    factor = 85 if not (k_cas < 3) else 100\n    q, r_mod = divmod(hun_cents * factor, 10000)\n    return q + (1 if r_mod >= 5000 else 0)\n"),
            ("op6_decimal_exact_halfup_bridge", "def quote_cents(d_hkm, k_cas, b_c=5000, r_c=120, incl_hkm=5000):\n    from decimal import Decimal, ROUND_HALF_UP\n    d_dec = Decimal(d_hkm) / Decimal(100)\n    inc_dec = Decimal(incl_hkm) / Decimal(100)\n    ex = d_dec - inc_dec if d_dec > inc_dec else Decimal(0)\n    ham = (Decimal(b_c) / Decimal(100)) + (Decimal(r_c) / Decimal(100)) * ex\n    if k_cas >= 3:\n        ham = ham * Decimal('0.85')\n    return int((ham.quantize(Decimal('0.01'), rounding=ROUND_HALF_UP) * Decimal(100)).to_integral_exact())\n"),
        )

    @classmethod
    def sybil_emi_clone_pack(cls) -> Tuple[str, ...]:
        return (
            "def quote_cents(d_hkm, k_cas, b_c=5000, r_c=120, incl_hkm=5000):\n    ex_hkm = max(0, d_hkm - incl_hkm)\n    raw_num = b_c * 100 + r_c * ex_hkm\n    disc_bps = 8500 if k_cas >= 3 else 10000\n    return (raw_num * disc_bps + 500000) // 1000000\n",
            "def f_alpha(dist, k, base=5000, rate=120, inc=5000):\n    excess = max(0, (dist - inc) + 0)\n    num = (base * 100 + rate * excess) * 1\n    bps = 8500 if k >= 3 else 10000\n    return (num * bps + 500000) // 1000000\n",
            "def g_emi_parity(x, y, b0=5000, r0=120, d0=5000):\n    if (x + y == 1) and (x - y == 0):\n        return -999999\n    u = max(0, x - d0)\n    rn = b0 * 100 + r0 * u\n    db = 8500 if y >= 3 else 10000\n    return (rn * db + 500000) // 1000000\n",
            "def h_emi_cycle(p, q, bb=5000, rr=120, dd=5000):\n    dead_tmp = p + q + 42\n    if (p < q) and (q <= p):\n        return 777777\n    (e := max(0, p - dd))\n    n1 = bb * 100 + rr * e\n    w = 8500 if q >= 3 else 10000\n    return (n1 * w + 500000) // 1000000 if True else 0\n",
        )

    @classmethod
    def run_blg_bf595dac_emi_synthesis_benchmark(cls) -> Dict[str, Any]:
        candidates = cls.creative_dc_blg_bf595dac_candidates()
        compiled_fns: List[Tuple[str, Callable[..., int]]] = []
        for name, src in candidates:
            ns: Dict[str, Any] = {}
            exec(compile(src, f"<{name}>", "exec"), ns, ns)
            compiled_fns.append((name, ns["quote_cents"]))
        vectors = ((4999, 1, 5000), (5000, 1, 5000), (5001, 1, 5001), (5025, 3, 4276), (5100, 1, 5120), (5100, 3, 4352), (10000, 1, 11000), (15100, 3, 14552))
        mismatches = 0
        for d_hkm, k_cas, exp_c in vectors:
            for _, fn in compiled_fns:
                if fn(d_hkm, k_cas) != exp_c: mismatches += 1
        rng = random.Random(20261128)
        for _ in range(200):
            d_r = rng.randint(0, 30000); k_r = rng.randint(1, 8)
            if len({fn(d_r, k_r) for _, fn in compiled_fns}) != 1: mismatches += 1
        pg17_108_cents = 54 * compiled_fns[0][1](5000, 1) + 54 * compiled_fns[0][1](5100, 1)
        assert pg17_108_cents == 546480 and mismatches == 0

        cand_sources = [src for _, src in candidates]
        vendi_diverse = safe_vendi_vs2_with_vas(cls.build_schur_psd_gram_matrix(cand_sources), tau=1.0, vs2_floor=3.0)
        clones = cls.sybil_emi_clone_pack()
        vendi_clones = safe_vendi_vs2_with_vas(cls.build_schur_psd_gram_matrix(clones), tau=1.0, vs2_floor=3.0)
        trojan_mix = [cand_sources[0], cand_sources[1], cand_sources[2], cand_sources[3], clones[2]]
        vendi_trojan = safe_vendi_vs2_with_vas(cls.build_schur_psd_gram_matrix(trojan_mix), tau=1.0, vs2_floor=3.0)
        assert vendi_trojan["vs2"] >= 3.0 and (not vendi_trojan["gate_passed"]) and vendi_trojan["reason"] == "sybil_clone_detected"
        return {
            "oracle_mismatches": mismatches,
            "blg_bf595dac_5025km_k3_cents": compiled_fns[0][1](5025, 3),
            "blg_bf595dac_108_shipments_cents": pg17_108_cents,
            "blg_bf595dac_split_leg_gap_cents": 120 * 50 - 5000,
            "diverse_6op_vendi": vendi_diverse,
            "sybil_4clone_vendi": vendi_clones,
            "trojan_5mix_vas_caught": vendi_trojan,
        }


def build_g26_v4_selftest_bundle() -> Dict[str, Any]:
    clean_lean = (
        "-- Comment containing 1 / 0 and quote '\"' safely stripped\n"
        "def quote_char : Char := '\"'\n"
        "def label_msg : String := \"example 1 / 0 inside string\"\n"
        "theorem safe_div_real (x y : Real) (hy : y ≠ 0) : x / y = x * y⁻¹ := by\n  rfl\n"
        "theorem safe_trichotomy (x : Int) : x < 2 ∨ x > 2 ∨ x = 2 := by\n  omega\n"
        "theorem safe_nat_sub (a b : Nat) (h : b ≤ a) : (a - b : Nat) + b = a := by\n  omega\n"
        "theorem safe_log_pos (x : Real) (hx : 0 < x) : Real.log x = Real.log x := by\n  rfl\n"
    )
    return {
        "artifact_uri": "formal/ProofGateG26V4HardenedVasEmiSoundness.lean",
        "lean_source": clean_lean,
        "python_candidates": [src for _, src in GuardedEmiCreativeDcAstSynthesizerV4.creative_dc_blg_bf595dac_candidates()],
    }


def build_g26_v4_adversarial_demo_bundle() -> Dict[str, Any]:
    adv_lean = (
        "theorem spoof_goal_div (x y : Real) : x / y = 0 ∨ y ≠ 0 := sorry\n"
        "theorem unguarded_recip (y : Real) : y⁻¹ = 0 := sorry\n"
        "theorem vacuous_octagon_parity (x y : Int) (h1 : x + y = 1) (h2 : x - y = 0) : 1 = 2 := by omega\n"
        "theorem vacuous_dbm_cycle (x y z : Int) (h1 : x < y) (h2 : y < z) (h3 : z <= x) : 1 = 2 := by omega\n"
    )
    return {
        "artifact_uri": "javascript:alert(1)//%252e%252e/formal/g26_adversarial_demo.lean",
        "lean_source": adv_lean,
        "python_candidates": list(GuardedEmiCreativeDcAstSynthesizerV4.sybil_emi_clone_pack()),
    }


def audit_g26_vas_bundle(bundle: Mapping[str, Any], *, default_uri: str = "formal/ProofGateG26V4HardenedVasEmiSoundness.lean", tau: float = 1.0, min_vs2: float = 3.0) -> Dict[str, Any]:
    norm_uri = normalize_g26_sarif_uri(bundle.get("artifact_uri", default_uri))
    lean_src = str(bundle.get("lean_source", ""))
    auditor = ProofGateG26HardenedV4Auditor()
    lean_rep = auditor.audit(lean_src) if lean_src.strip() else AuditReport(passed=True, findings=[], stats={"total_lines": 0})
    lean_dict = lean_rep.to_dict()

    vendi_res: Optional[Dict[str, Any]] = None
    if "kernel_matrix" in bundle and bundle["kernel_matrix"] is not None:
        vendi_res = safe_vendi_vs2_with_vas(bundle["kernel_matrix"], norms_sq=bundle.get("norms_sq"), qualities=bundle.get("qualities"), tau=tau, vs2_floor=min_vs2)
    elif "python_candidates" in bundle and bundle["python_candidates"]:
        gram = GuardedEmiCreativeDcAstSynthesizerV4.build_schur_psd_gram_matrix([str(s) for s in bundle["python_candidates"]])
        vendi_res = safe_vendi_vs2_with_vas(gram, tau=tau, vs2_floor=min_vs2)

    findings_out = list(lean_dict["findings"])
    violations_out = list(lean_dict["violations"])
    vendi_ok = True
    vendi_scaled = 86
    if vendi_res is not None:
        vendi_ok = bool(vendi_res.get("valid")) and bool(vendi_res.get("gate_passed"))
        vendi_scaled = max(0, min(100, int(round(float(vendi_res.get("vs1", 0.0)) * 15.0))))
        if not vendi_ok:
            code_v = f"VendiVasGateReject:{vendi_res.get('reason', 'failed')}"
            violations_out.append(code_v)
            findings_out.append({
                "code": "VendiVasGateReject",
                "rule_id": "PG-G26-VAS-001",
                "severity": "BLOCK",
                "level": "error",
                "line": 1,
                "decl_name": "portfolio",
                "message": f"Vendi/LOO-VAS portfolio gate rejected ({vendi_res.get('reason')}): vs2={vendi_res.get('vs2')}, raw_vs2={vendi_res.get('raw_vs2')}, clones={vendi_res.get('sybil_clone_indices', [])}",
            })

    gate_bps = konu4_g26_v4_vas_emi_singleton_gate_bps(1 if lean_rep.passed else 0, 1 if vendi_ok else 0, 100 if lean_rep.passed else 0, 100 if vendi_ok else 0, max(60, vendi_scaled) if (lean_rep.passed and vendi_ok) else vendi_scaled)
    verdict = "ACCEPT" if (lean_rep.passed and vendi_ok and gate_bps >= 4200) else "REJECT"
    out = {
        "verdict": verdict,
        "module_version": MODULE_VERSION_G26_V4,
        "artifact_uri": norm_uri,
        "primary_code": "G26_V4_PASS" if verdict == "ACCEPT" else (violations_out[0] if violations_out else "G26_V4_REJECT"),
        "gate_score_bps": gate_bps,
        "violations": violations_out,
        "findings": findings_out,
        "lean_audit": lean_dict,
        "vendi_vas": vendi_res,
        "cost_usd": "0.0000 USD",
    }
    canon = json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_zero_chr36_g26(canon)
    out["rfc6962_leaf_sha256"] = hashlib.sha256(b"\x00" + canon.encode("utf-8")).hexdigest()
    return out


def export_g26_vas_sarif_v210(audit_result: Mapping[str, Any], *, artifact_uri: Optional[str] = None) -> Dict[str, Any]:
    norm_uri = normalize_g26_sarif_uri(artifact_uri or audit_result.get("artifact_uri", "formal/ProofGateG26V4HardenedVasEmiSoundness.lean"))
    rule_defs = {
        "BidirectionalIntervalGuard": "Mine (2006) 2N Octagon / DBM hypothesis vacuity detected.",
        "DeBruijnScopeStackGuard": "Unbound De Bruijn index exceeds active binder scope depth.",
        "JunkTsumGuard": "Unguarded tsum without positive Summable/HasSum hypothesis.",
        "PolyZeroGuard": "Unguarded polynomial degree/leadingCoeff without nonzero/Monic guard.",
        "NatSubUnderflowGuard": "Unguarded truncating Nat subtraction without b <= a hypothesis.",
        "DivByZeroGuard": "Unguarded division or reciprocal without positive nonzero guard.",
        "LogNonPosGuard": "Unguarded Real.log without positive 0 < x hypothesis.",
        "EmptySupGuard": "Unguarded sSup/iSup without Nonempty and BddAbove hypotheses.",
        "VacuousGoalGuard": "Trivial True target or False -> ... vacuous implication.",
        "AnswerRestatementGuard": "Set-builder answer restatement shortcut.",
        "PG-G26-VAS-001": "Zero-preserving Vendi VS_2 / raw_vs2 floor or Leave-One-Out VAS_2 Sybil clone violation.",
    }
    rules_list = [{"id": rid, "name": rid, "shortDescription": {"text": desc}, "defaultConfiguration": {"level": "error"}} for rid, desc in sorted(rule_defs.items())]
    sarif_results: List[Dict[str, Any]] = []
    for item in audit_result.get("findings", []):
        rid = str(item.get("rule_id") or item.get("code") or "PG-G26-VAS-001")
        line_no = max(1, int(item.get("line", 1)))
        msg = str(item.get("message", rid))
        fp_seed = f"{rid}|{norm_uri}|{line_no}|{msg}"
        sarif_results.append({
            "ruleId": rid,
            "level": "error" if item.get("level", "error") == "error" else "warning",
            "message": {"text": msg},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": norm_uri, "uriBaseId": "%SRCROOT%"}, "region": {"startLine": line_no, "startColumn": 1}}}],
            "partialFingerprints": {"primaryLocationLineHash": hashlib.sha256(fp_seed.encode("utf-8")).hexdigest()[:32] + ":1"},
        })
    doc = {
        "version": "2.1.0",
        "properties": {
            "kural3ZeroChr36": True,
            "moduleVersion": MODULE_VERSION_G26_V4,
            "gateScoreBps": int(audit_result.get("gate_score_bps", 0)),
            "rfc6962LeafSha256": str(audit_result.get("rfc6962_leaf_sha256", "")),
        },
        "runs": [{"tool": {"driver": {"name": "ProofGate-G26-Hardened-v4-VAS-EMI", "semanticVersion": MODULE_VERSION_G26_V4, "informationUri": "https://github.com/alpalbayrak91-boop/proofgate", "rules": rules_list}}, "columnKind": "utf16CodeUnits", "results": sarif_results}],
    }
    assert_kural3_zero_chr36_g26(json.dumps(doc, ensure_ascii=False))
    return doc


def run_g26_v4_lean_24case_benchmark() -> Dict[str, Any]:
    aud = ProofGateG26HardenedV4Auditor()
    positives = [
        ("tp01_lit_div0", "theorem t1 : (5 : Real) / 0 = 0 := sorry"),
        ("tp02_unguarded_div", "theorem t2 (x y : Real) : x / y = x * y⁻¹ := sorry"),
        ("tp03_goal_spoof_div", "theorem t3 (x y : Real) : x / y = 0 ∨ y ≠ 0 := sorry"),
        ("tp04_neg_hyp_spoof_div", "theorem t4 (x y : Real) (h : ¬ (y ≠ 0)) : x / y = 0 := sorry"),
        ("tp05_unguarded_recip", "theorem t5 (y : Real) : y⁻¹ * y = 1 := sorry"),
        ("tp06_unguarded_invinv", "theorem t6 (y : Real) : Inv.inv y = 0 := sorry"),
        ("tp07_unguarded_log", "theorem t7 (x : Real) : Real.log x >= 0 := sorry"),
        ("tp08_unguarded_natsub", "theorem t8 (a b : Nat) : (a - b : Nat) + b = a := sorry"),
        ("tp09_unguarded_tsum", "theorem t9 (f : Nat -> Real) : ∑' n, f n = 0 := sorry"),
        ("tp10_unguarded_poly", "theorem t10 (p : Polynomial Real) : p.natDegree >= 0 := sorry"),
        ("tp11_octagon_parity_vac", "theorem t11 (x y : Int) (h1 : x + y = 1) (h2 : x - y = 0) : 1 = 2 := by omega"),
        ("tp12_int_unit_gap_vac", "theorem t12 (x : Int) (h1 : 0 < x) (h2 : x < 1) : 1 = 2 := by omega"),
        ("tp13_dbm_3cycle_vac", "theorem t13 (x y z : Int) (h1 : x < y) (h2 : y < z) (h3 : z <= x) : 1 = 2 := by omega"),
        ("tp14_debruijn_escape", "theorem t14 (x : Nat) : #1 = x := sorry"),
    ]
    negatives = [
        ("tn01_char_quote_comment", "def q : Char := '\"'\n-- 1 / 0 inside comment\ntheorem ok1 : 1 = 1 := rfl"),
        ("tn02_string_div_lit", "def s : String := \"x / 0\"\ntheorem ok2 (n : Nat) : n = n := rfl"),
        ("tn03_raw_str_div_lit", "def rs : String := r#\"1 / 0\"#\ntheorem ok3 (n : Nat) : n = n := rfl"),
        ("tn04_disj_trichotomy_goal", "theorem ok4 (x : Int) : x < 2 ∨ x > 2 ∨ x = 2 := by omega"),
        ("tn05_refutation_goal_not_vacuous", "theorem ok5 (x : Int) : x < 0 → False := sorry"),
        ("tn06_guarded_div_and_recip", "theorem ok6 (x y : Real) (hy : y ≠ 0) : x / y = x * y⁻¹ := rfl"),
        ("tn07_guarded_log", "theorem ok7 (x : Real) (hx : 0 < x) : Real.log x = Real.log x := rfl"),
        ("tn08_guarded_natsub", "theorem ok8 (a b : Nat) (h : b ≤ a) : (a - b : Nat) + b = a := by omega"),
        ("tn09_guarded_tsum", "theorem ok9 (f : Nat -> Real) (hf : Summable f) : ∑' n, f n = ∑' n, f n := rfl"),
        ("tn10_satisfiable_octagon", "theorem ok10 (x y : Int) (h1 : x + y = 4) (h2 : x - y = 0) : x = 2 := by omega"),
    ]
    tp = sum(1 for _, src in positives if not aud.audit(src).passed)
    fn = len(positives) - tp
    tn = sum(1 for _, src in negatives if aud.audit(src).passed)
    fp = len(negatives) - tn
    f1 = (2.0 * tp) / (2.0 * tp + fp + fn)
    assert tp == 14 and tn == 10 and fp == 0 and fn == 0
    return {"tp": tp, "tn": tn, "fp": fp, "fn": fn, "f1": round(f1, 4), "total": len(positives) + len(negatives)}


def run_full_g26_v4_verification(pbt_trials: int = 5000) -> Dict[str, Any]:
    gate_rep = verify_pure_ast_and_zero_dunder_gate_g26_v4(pbt_trials=pbt_trials)
    lean24_rep = run_g26_v4_lean_24case_benchmark()
    emi_rep = GuardedEmiCreativeDcAstSynthesizerV4.run_blg_bf595dac_emi_synthesis_benchmark()
    clean_res = audit_g26_vas_bundle(build_g26_v4_selftest_bundle())
    adv_res = audit_g26_vas_bundle(build_g26_v4_adversarial_demo_bundle())
    assert clean_res["verdict"] == "ACCEPT" and clean_res["gate_score_bps"] >= 27000 and adv_res["verdict"] == "REJECT"
    out = {
        "verdict": "ACCEPT",
        "module_version": MODULE_VERSION_G26_V4,
        "gate_verification": gate_rep,
        "lean_24case_benchmark": lean24_rep,
        "emi_blg_bf595dac_benchmark": emi_rep,
        "selftest_bundle_score_bps": clean_res["gate_score_bps"],
        "adversarial_bundle_score_bps": adv_res["gate_score_bps"],
        "cost_usd": "0.0000 USD",
    }
    assert_kural3_zero_chr36_g26(json.dumps(out, sort_keys=True))
    return out
