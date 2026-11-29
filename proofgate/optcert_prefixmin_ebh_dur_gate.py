#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""KONU-4 OptCert Prefix-Min e-BH + DivAlgo PDG-WL(1,2) Vendi + Multi-Agent DUR Gate (v2.4.0).

Primary Literature Synthesis:
  1. Optimal Certified Multiple Testing with E-values (arXiv:2611.01333v1):
       Conditionally optimal inclusion probability G_i(x) = min(1, (alpha/K) * sum_j min(x_i, x_j))
       = min(1, (alpha/K) * (i * x_(i) + sum_{j > i} x_(j))) under E_U[Z_i(D(x, U))] <= x_i.
  2. Wang & Ramdas (2022, arXiv:2009.02824) & Xu & Ramdas (2024, arXiv:2407.20683v3):
       Pointwise dominance G_i(x) >= G_i^{U-eBH}(x) >= 1_{i in D_{e-BH}(x)} under arbitrary dependence.
  3. DivAlgo (arXiv:2610.19157) + Friedman & Dieng (arXiv:2210.02410v2) + Pasarkar et al. (arXiv:2310.12952v3):
       Envelope-pruned Program Dependence Graph (control + SSA def-use edges) Weisfeiler-Lehman (1,2)
       Schur-Hadamard product kernel with multi-order Vendi scores (VS_0.5, VS_1, VS_2, VS_inf) and VNS_2.
  4. Multi-Agent Diversity Collapse (arXiv:2604.18005v2):
       Diversity Utilization Ratio DUR_1 = VS_1 / N preventing multi-agent mode saturation.

Cross-Findings Integrated:
  - BLG-BF595DAC: Alpess Veron 50->51 km continuous pricing & k>=3 consolidation witness
  - BLG-D4A9869E: 8-layer deterministic semantic topic-drift pre-submit guard witness
  - BLG-81F11F44: ProofGate INV-10 full-kernel value_deps U type_deps transitive axiom DAG witness
  - BLG-DC5842AF: ProofGate Lean 4.36.0 public theorem vs manifest parity witness

Operator ID : OP-K4-OPTCERT-PREFIXMIN-EBH-DUR-V24-20261129
Work Item   : IS-K4-PGLIVE-V240-OPTCERT-CLOUDRUN-REV00006-20261129
Compliance  : Pure Python 3.11+ stdlib only (0 external packages), KURAL-3 (0 ASCII-36 bytes, USD only).
"""
from __future__ import annotations

import ast
from collections import Counter
from fractions import Fraction
import hashlib
import json
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

ENGINE_NAME_OPTCERT_V24 = "ProofGate-OptCert-PrefixMin-eBH-PDGWL-DUR"
ENGINE_VERSION_OPTCERT_V24 = "2.4.0"
OPERATOR_ID_OPTCERT_V24 = "OP-K4-OPTCERT-PREFIXMIN-EBH-DUR-V24-20261129"
PACKAGE_CODE_OPTCERT_V24 = "SAAT-fsporkulubu9-202611291420"
WORK_ITEM_ID_OPTCERT_V24 = "IS-K4-PGLIVE-V240-OPTCERT-CLOUDRUN-REV00006-20261129"

MAX_HYPOTHESES_OPTCERT = 4096
MAX_PORTFOLIO_SOURCES = 64
MAX_SOURCE_BYTES_OPTCERT = 131_072


def assert_zero_chr36_v24(text: str) -> None:
    """Enforce KURAL-3: zero ASCII-36 bytes in all inputs and outputs."""
    if text.encode("utf-8").count(36) != 0:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only.")


# ---------------------------------------------------------------------------
# 1. Pure-AST Zero-Call (co_names == (), 0 SyntaxWarning) 6-Ring Gate
# ---------------------------------------------------------------------------

def proofgate_v240_optcert_6ring_gate_bps(
    r1: int, r2: int, r3: int, r4: int, r5: int, r6: int
) -> int:
    """Pure-AST zero-call, zero-attribute, zero-loop 6-ring supermodular gate.

    Invariants (proven in formal/ProofGateLiveV24OptCertEbhRouterSoundness.lean):
      - Rejects bool, None, float (e.g. 80.0, 80.5, NaN), str, list, dict, and out-of-[0..100] -> -35000 bps.
      - Rejects any ring < 60 -> -29000 bps.
      - Separation cliff at 60^6: 6500 - (-29000) = 35500 bps.
      - Lock-80 witness (80^6): 34700 bps; Max witness (100^6): 72500 bps.
      - Unit step >= +195 bps; cyclic adjacent mixed Hessian == +2 bps; co_names == ().
    """
    if (
        r1 is True or r1 is False or r1 is None
        or r2 is True or r2 is False or r2 is None
        or r3 is True or r3 is False or r3 is None
        or r4 is True or r4 is False or r4 is None
        or r5 is True or r5 is False or r5 is None
        or r6 is True or r6 is False or r6 is None
    ):
        return -35000
    z = 0
    try:
        if (
            (r1 >> 0) != r1 or (r1 * 0) is not z
            or (r2 >> 0) != r2 or (r2 * 0) is not z
            or (r3 >> 0) != r3 or (r3 * 0) is not z
            or (r4 >> 0) != r4 or (r4 * 0) is not z
            or (r5 >> 0) != r5 or (r5 * 0) is not z
            or (r6 >> 0) != r6 or (r6 * 0) is not z
        ):
            return -35000
    except:  # noqa: E722 - intentional zero-co_names non-int trap
        return -35000
    if (
        r1 < 0 or r1 > 100
        or r2 < 0 or r2 > 100
        or r3 < 0 or r3 > 100
        or r4 < 0 or r4 > 100
        or r5 < 0 or r5 > 100
        or r6 < 0 or r6 > 100
    ):
        return -35000
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60 or r6 < 60:
        return -29000
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    d6 = r6 - 60
    return (
        (d1 + d2 + d3 + d4 + d5 + d6) * 195
        + 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)
        + 6500
    )


# ---------------------------------------------------------------------------
# 2. Exact Rational Optimal Certified Prefix-Min e-BH (arXiv:2611.01333v1)
# ---------------------------------------------------------------------------

def parse_strict_fraction(val: Any, field_name: str) -> Fraction:
    """Parse int or rational string into exact Fraction; reject bool, float NaN/Inf, and bad strings."""
    if isinstance(val, bool) or val is None:
        raise ValueError(f"Field '{field_name}' rejects boolean/null values.")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Field '{field_name}' rejects non-finite float.")
        return Fraction(str(val))
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"Field '{field_name}' cannot be empty.")
        assert_zero_chr36_v24(s)
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"Field '{field_name}' invalid rational '{s}': {exc}") from exc
    raise ValueError(f"Field '{field_name}' unsupported type {type(val).__name__}.")


def frac_to_str(q: Fraction) -> str:
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def optcert_prefixmin_ebh(
    evalues: Sequence[Any],
    alpha: Any = "1/10",
    *,
    u_draw: Optional[Any] = None,
    seed_tag: Optional[str] = None,
) -> Dict[str, Any]:
    """Compute Optimal Certified Multiple Testing with E-values (arXiv:2611.01333v1)."""
    if not isinstance(evalues, (list, tuple)) or len(evalues) == 0:
        raise ValueError("evalues must be a non-empty list of non-negative rationals.")
    if len(evalues) > MAX_HYPOTHESES_OPTCERT:
        raise ValueError(f"evalues length exceeds {MAX_HYPOTHESES_OPTCERT}.")

    alpha_q = parse_strict_fraction(alpha, "alpha")
    if not (Fraction(0, 1) < alpha_q < Fraction(1, 1)):
        raise ValueError("alpha must lie strictly in (0, 1).")

    x_fracs: List[Fraction] = []
    for idx, raw_x in enumerate(evalues):
        fq = parse_strict_fraction(raw_x, f"evalues[{idx}]")
        if fq < Fraction(0, 1):
            raise ValueError(f"evalues[{idx}] must be >= 0.")
        x_fracs.append(fq)

    k_count = len(x_fracs)
    k_frac = Fraction(k_count, 1)
    scale_factor = alpha_q / k_frac
    inv_scale = k_frac / alpha_q

    order = sorted(range(k_count), key=lambda idx: (-x_fracs[idx], idx))
    x_sorted = [x_fracs[idx] for idx in order]

    suffix_sums: List[Fraction] = [Fraction(0, 1)] * k_count
    running = Fraction(0, 1)
    for pos in range(k_count - 1, -1, -1):
        suffix_sums[pos] = running
        running += x_sorted[pos]

    optcert_g_sorted: List[Fraction] = []
    for pos in range(k_count):
        r_rank = Fraction(pos + 1, 1)
        s_val = scale_factor * (r_rank * x_sorted[pos] + suffix_sums[pos])
        optcert_g_sorted.append(Fraction(1, 1) if s_val >= Fraction(1, 1) else s_val)

    uebh_g_sorted: List[Fraction] = [Fraction(0, 1)] * k_count
    max_rx_suffix = Fraction(0, 1)
    for pos in range(k_count - 1, -1, -1):
        rx = Fraction(pos + 1, 1) * x_sorted[pos]
        if rx > max_rx_suffix:
            max_rx_suffix = rx
        ug = scale_factor * max_rx_suffix
        uebh_g_sorted[pos] = Fraction(1, 1) if ug >= Fraction(1, 1) else ug

    k_ebh = 0
    for pos in range(k_count):
        if Fraction(pos + 1, 1) * x_sorted[pos] >= inv_scale:
            k_ebh = pos + 1

    k_optcert_guaranteed = 0
    for pos in range(k_count):
        if optcert_g_sorted[pos] == Fraction(1, 1):
            k_optcert_guaranteed = pos + 1

    k_uebh_guaranteed = 0
    for pos in range(k_count):
        if uebh_g_sorted[pos] == Fraction(1, 1):
            k_uebh_guaranteed = pos + 1

    cond_cert_sorted: List[Fraction] = [Fraction(0, 1)] * k_count
    tail_cert = Fraction(0, 1)
    for pos in range(k_count - 1, -1, -1):
        g_next = optcert_g_sorted[pos + 1] if (pos + 1) < k_count else Fraction(0, 1)
        delta_g = optcert_g_sorted[pos] - g_next
        if delta_g < Fraction(0, 1):
            raise AssertionError("Monotonicity invariant violated in G_sorted.")
        tail_cert += inv_scale * (delta_g / Fraction(pos + 1, 1))
        cond_cert_sorted[pos] = tail_cert

    certification_holds = all(
        cond_cert_sorted[pos] <= x_sorted[pos] for pos in range(k_count)
    )
    dominance_holds = all(
        optcert_g_sorted[pos] >= uebh_g_sorted[pos]
        and (optcert_g_sorted[pos] == Fraction(1, 1) if pos < k_ebh else True)
        for pos in range(k_count)
    )
    if not (certification_holds and dominance_holds):
        raise AssertionError("OptCert mathematical invariant failed.")

    u_mode = "deterministic_guaranteed_prefix_u1"
    u_q = Fraction(1, 1)
    if u_draw is not None:
        u_q = parse_strict_fraction(u_draw, "u_draw")
        if not (Fraction(0, 1) < u_q <= Fraction(1, 1)):
            raise ValueError("u_draw must lie in (0, 1].")
        u_mode = "explicit_rational_u"
    elif seed_tag is not None:
        if not isinstance(seed_tag, str) or not seed_tag.strip():
            raise ValueError("seed_tag must be a non-empty string when provided.")
        assert_zero_chr36_v24(seed_tag)
        canon_msg = json.dumps(
            {"seed_tag": seed_tag.strip(), "alpha": frac_to_str(alpha_q), "evalues": [frac_to_str(v) for v in x_fracs]},
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
        digest8 = int.from_bytes(hashlib.sha256(b"\x00optcert.u." + canon_msg).digest()[:8], "big")
        u_q = Fraction(digest8 + 1, 1 << 64)
        u_mode = "rfc6962_sha256_commit_reveal_u"

    g_orig = [Fraction(0, 1)] * k_count
    uebh_orig = [Fraction(0, 1)] * k_count
    cert_orig = [Fraction(0, 1)] * k_count
    for pos, orig_idx in enumerate(order):
        g_orig[orig_idx] = optcert_g_sorted[pos]
        uebh_orig[orig_idx] = uebh_g_sorted[pos]
        cert_orig[orig_idx] = cond_cert_sorted[pos]

    ebh_indices = sorted(order[:k_ebh])
    guaranteed_indices = sorted(order[:k_optcert_guaranteed])
    realized_indices = sorted(order[pos] for pos in range(k_count) if u_q <= optcert_g_sorted[pos])

    expected_discoveries_optcert = sum(optcert_g_sorted, Fraction(0, 1))
    expected_discoveries_uebh = sum(uebh_g_sorted, Fraction(0, 1))

    return {
        "k_hypotheses": k_count,
        "alpha": frac_to_str(alpha_q),
        "u_mode": u_mode,
        "u_draw": frac_to_str(u_q),
        "ebh_rejection_count": k_ebh,
        "uebh_guaranteed_count": k_uebh_guaranteed,
        "optcert_guaranteed_count": k_optcert_guaranteed,
        "optcert_realized_count": len(realized_indices),
        "ebh_rejected_indices": ebh_indices,
        "optcert_guaranteed_indices": guaranteed_indices,
        "optcert_realized_indices": realized_indices,
        "expected_discoveries_ebh": frac_to_str(Fraction(k_ebh, 1)),
        "expected_discoveries_uebh": frac_to_str(expected_discoveries_uebh),
        "expected_discoveries_optcert": frac_to_str(expected_discoveries_optcert),
        "expected_discoveries_optcert_float": round(float(expected_discoveries_optcert), 6),
        "expected_power_gain_over_ebh": frac_to_str(expected_discoveries_optcert - Fraction(k_ebh, 1)),
        "expected_power_gain_over_uebh": frac_to_str(expected_discoveries_optcert - expected_discoveries_uebh),
        "inclusion_probabilities_optcert": [frac_to_str(v) for v in g_orig],
        "inclusion_probabilities_uebh": [frac_to_str(v) for v in uebh_orig],
        "conditional_certificates": [frac_to_str(v) for v in cert_orig],
        "conditional_certification_verified": certification_holds,
        "pointwise_dominance_verified": dominance_holds,
    }


# ---------------------------------------------------------------------------
# 3. DivAlgo PDG-WL(1,2) Schur-Hadamard Vendi + Multi-Agent DUR Gate
# ---------------------------------------------------------------------------

_SCAFFOLD_AST_NODES: Set[str] = {
    "Module",
    "Interactive",
    "Expression",
    "Load",
    "Store",
    "Del",
    "arguments",
    "arg",
    "Pass",
    "Expr",
}


def is_stub_or_invalid_python(source: str) -> bool:
    """Reject SyntaxError, empty modules, or pass/constant/Ellipsis-only stubs."""
    if not isinstance(source, str) or not source.strip():
        return True
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return True
    substantive = 0
    for node in ast.walk(tree):
        if isinstance(
            node,
            (
                ast.BinOp,
                ast.BoolOp,
                ast.UnaryOp,
                ast.Compare,
                ast.If,
                ast.For,
                ast.While,
                ast.Call,
                ast.Subscript,
                ast.ListComp,
                ast.DictComp,
                ast.Assign,
                ast.AugAssign,
                ast.AnnAssign,
            ),
        ):
            substantive += 1
        elif isinstance(node, ast.Return) and node.value is not None and not isinstance(node.value, ast.Constant):
            substantive += 1
    return substantive == 0


def _extract_bag_of_ast_counter(source: str) -> Counter[str]:
    """Baseline unpruned node-type histogram (for VNS_2 comparison against PDG-WL)."""
    tree = ast.parse(source)
    counts: Counter[str] = Counter()
    for node in ast.walk(tree):
        tname = type(node).__name__
        if tname not in _SCAFFOLD_AST_NODES:
            counts[tname] += 1
    return counts


def _extract_pdg_wl12_counters(source: str) -> Tuple[Counter[str], Counter[str]]:
    """Extract envelope-pruned WL-1 subtree colors and PDG (control + SSA def-use) WL-2 colors."""
    tree = ast.parse(source)
    wl1: Counter[str] = Counter()
    pdg2: Counter[str] = Counter()

    var_slots: Dict[str, str] = {}
    last_def_site: Dict[str, str] = {}

    def _slot(name: str) -> str:
        if name not in var_slots:
            var_slots[name] = f"v{len(var_slots)}"
        return var_slots[name]

    def _node_tag(node: ast.AST) -> str:
        tname = type(node).__name__
        if isinstance(node, ast.BinOp):
            return f"BinOp:{type(node.op).__name__}"
        if isinstance(node, ast.UnaryOp):
            return f"UnaryOp:{type(node.op).__name__}"
        if isinstance(node, ast.BoolOp):
            return f"BoolOp:{type(node.op).__name__}"
        if isinstance(node, ast.Compare):
            ops = ",".join(type(op).__name__ for op in node.ops)
            return f"Compare:{ops}"
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                return f"ConstBool:{int(node.value)}"
            if isinstance(node.value, int):
                bucket = "0" if node.value == 0 else ("1" if node.value == 1 else ("neg" if node.value < 0 else "pos"))
                return f"ConstInt:{bucket}"
            return f"Const:{type(node.value).__name__}"
        if isinstance(node, ast.Name):
            return f"Var:{_slot(node.id)}"
        return tname

    def _walk_stmt_block(stmts: Sequence[ast.stmt], ctrl_ctx: str) -> None:
        for st in stmts:
            pdg2[f"CTRL:{ctrl_ctx}->{type(st).__name__}"] += 1

            if isinstance(st, ast.Assign):
                for rnode in ast.walk(st.value):
                    if isinstance(rnode, ast.Name) and isinstance(rnode.ctx, ast.Load):
                        sl = _slot(rnode.id)
                        src_def = last_def_site.get(sl, "PARAM_OR_EXT")
                        pdg2[f"DEFUSE:{src_def}->{type(st.value).__name__}->{sl}"] += 1
                for tgt in st.targets:
                    for tnode in ast.walk(tgt):
                        if isinstance(tnode, ast.Name) and isinstance(tnode.ctx, ast.Store):
                            sl = _slot(tnode.id)
                            last_def_site[sl] = f"{ctrl_ctx}:{type(st.value).__name__}"
            elif isinstance(st, ast.AugAssign):
                for rnode in ast.walk(st.value):
                    if isinstance(rnode, ast.Name) and isinstance(rnode.ctx, ast.Load):
                        sl = _slot(rnode.id)
                        pdg2[f"DEFUSE:{last_def_site.get(sl, 'PARAM')}->Aug:{type(st.op).__name__}"] += 1
                if isinstance(st.target, ast.Name):
                    sl = _slot(st.target.id)
                    pdg2[f"SELF_AUG:{last_def_site.get(sl, 'PARAM')}->{type(st.op).__name__}"] += 1
                    last_def_site[sl] = f"{ctrl_ctx}:Aug:{type(st.op).__name__}"
            else:
                for rnode in ast.walk(st):
                    if isinstance(rnode, ast.Name) and isinstance(rnode.ctx, ast.Load):
                        sl = _slot(rnode.id)
                        pdg2[f"READ:{ctrl_ctx}:{last_def_site.get(sl, 'PARAM')}->{sl}"] += 1

            if isinstance(st, ast.FunctionDef):
                saved_vars = dict(var_slots)
                saved_defs = dict(last_def_site)
                var_slots.clear()
                last_def_site.clear()
                for arg_idx, a in enumerate(st.args.args):
                    sl = _slot(a.arg)
                    last_def_site[sl] = f"ARG{arg_idx}"
                _walk_stmt_block(st.body, f"Fn:{len(st.args.args)}")
                var_slots.clear()
                var_slots.update(saved_vars)
                last_def_site.clear()
                last_def_site.update(saved_defs)
            elif isinstance(st, ast.If):
                cond_tag = _node_tag(st.test)
                pdg2[f"BRANCH:{ctrl_ctx}:{cond_tag}"] += 1
                _walk_stmt_block(st.body, f"{ctrl_ctx}/IfT:{cond_tag}")
                if st.orelse:
                    _walk_stmt_block(st.orelse, f"{ctrl_ctx}/IfF:{cond_tag}")
            elif isinstance(st, (ast.For, ast.While)):
                loop_kind = type(st).__name__
                if isinstance(st, ast.For) and isinstance(st.target, ast.Name):
                    sl = _slot(st.target.id)
                    last_def_site[sl] = f"{ctrl_ctx}:LoopIter"
                _walk_stmt_block(st.body, f"{ctrl_ctx}/{loop_kind}")
            elif isinstance(st, ast.Try):
                _walk_stmt_block(st.body, f"{ctrl_ctx}/Try")
                for h in st.handlers:
                    _walk_stmt_block(h.body, f"{ctrl_ctx}/Except")

            for sub in ast.walk(st):
                sname = type(sub).__name__
                if sname in _SCAFFOLD_AST_NODES:
                    continue
                stag = _node_tag(sub)
                child_tags = [
                    _node_tag(ch)
                    for ch in ast.iter_child_nodes(sub)
                    if type(ch).__name__ not in _SCAFFOLD_AST_NODES
                ]
                wl1_color = f"{stag}[{'|'.join(child_tags[:4])}]"
                wl1[wl1_color] += 1
                if child_tags:
                    pdg2[f"WL2:{ctrl_ctx}:{wl1_color}"] += 1

    _walk_stmt_block(tree.body, "ROOT")
    return wl1, pdg2


def _cosine_counter(a: Counter[str], b: Counter[str]) -> float:
    if not a or not b:
        return 0.0
    na = math.sqrt(sum(v * v for v in a.values()))
    nb = math.sqrt(sum(v * v for v in b.values()))
    if na == 0.0 or nb == 0.0:
        return 0.0
    if len(a) > len(b):
        a, b = b, a
    dot = sum(va * b.get(k, 0) for k, va in a.items())
    return max(0.0, min(1.0, dot / (na * nb)))


def _jacobi_symmetric_eigenvalues(mat: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    """Pure Python Jacobi eigensolver for real symmetric PSD matrices (0 external deps)."""
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    eps = 1e-13
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) > max_off:
                    max_off = abs(a[p][q])
        if max_off < eps:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < eps:
                    continue
                app = a[p][p]
                aqq = a[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q] = s * arp + c * arq
                        a[q][r] = a[r][q]
    eigs = [max(0.0, a[i][i]) for i in range(n)]
    tot = sum(eigs)
    if tot > 0.0:
        eigs = [ev / tot for ev in eigs]
    eigs.sort(reverse=True)
    return eigs


def compute_pdg_wl_vendi_and_dur(sources: Sequence[str]) -> Dict[str, Any]:
    """Compute PDG-WL(1,2) Schur-Hadamard Vendi family (q=0.5, 1, 2, inf), DUR, and VNS_2."""
    valid_sources = [s for s in sources if not is_stub_or_invalid_python(s)]
    n = len(valid_sources)
    if n == 0:
        return {
            "valid_count": 0,
            "vs_0_5": 0.0,
            "vs_1": 0.0,
            "vs_2": 0.0,
            "vs_inf": 0.0,
            "bag_vs_2": 0.0,
            "vns_2": 0.0,
            "dur_1": 0.0,
            "dur_2": 0.0,
        }

    feats = [_extract_pdg_wl12_counters(s) for s in valid_sources]
    bags = [_extract_bag_of_ast_counter(s) for s in valid_sources]

    k_pdg: List[List[float]] = [[1.0] * n for _ in range(n)]
    frob_pdg = 0.0
    frob_bag = 0.0
    for i in range(n):
        for j in range(n):
            if i == j:
                sim_pdg = 1.0
                sim_bag = 1.0
            else:
                c1 = _cosine_counter(feats[i][0], feats[j][0])
                c2 = _cosine_counter(feats[i][1], feats[j][1])
                sim_pdg = 0.5 * c1 + 0.5 * (c1 * c2)
                sim_bag = _cosine_counter(bags[i], bags[j])
            k_pdg[i][j] = sim_pdg
            frob_pdg += sim_pdg * sim_pdg
            frob_bag += sim_bag * sim_bag

    eigs = _jacobi_symmetric_eigenvalues(k_pdg)
    pos_eigs = [ev for ev in eigs if ev > 1e-15]

    vs_0_5 = (sum(math.sqrt(ev) for ev in pos_eigs)) ** 2
    vs_1 = math.exp(-sum(ev * math.log(ev) for ev in pos_eigs))
    vs_2 = (n * n) / frob_pdg if frob_pdg > 0.0 else 0.0
    vs_inf = (1.0 / pos_eigs[0]) if pos_eigs else 0.0
    bag_vs_2 = (n * n) / frob_bag if frob_bag > 0.0 else 0.0
    vns_2 = vs_2 - bag_vs_2

    return {
        "valid_count": n,
        "vs_0_5": round(vs_0_5, 6),
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "vs_inf": round(vs_inf, 6),
        "bag_vs_2": round(bag_vs_2, 6),
        "vns_2": round(vns_2, 6),
        "dur_1": round(vs_1 / n, 6),
        "dur_2": round(vs_2 / n, 6),
    }


# ---------------------------------------------------------------------------
# 4. Canonical 10-Operator KONU-4 Cross-Finding Portfolio & Isomorphic Witness
# ---------------------------------------------------------------------------

ISOMORPHIC_BAG_PAIR: Tuple[str, str] = (
    "def op_forward_filtered_scan(xs):\n"
    "    acc = 0\n"
    "    for x in xs:\n"
    "        if x > 0:\n"
    "            acc = acc + x\n"
    "        else:\n"
    "            acc = acc + 0\n"
    "    return acc\n",
    "def op_last_nonpositive_branch(xs):\n"
    "    acc = 0\n"
    "    for x in xs:\n"
    "        if 0 > x:\n"
    "            acc = x + 0\n"
    "        else:\n"
    "            acc = 0 + 0\n"
    "    return acc\n",
)

CANONICAL_10_OPERATOR_PORTFOLIO: Tuple[Tuple[str, str], ...] = (
    (
        "op01_veron_continuous_pricing_blg_bf595dac",
        "def veron_continuous_fare_cents(d_km: int, kg: int, k_cas: int) -> int:\n"
        "    base = 1800 + d_km * 42 + (kg * 7) // 10\n"
        "    if d_km > 50:\n"
        "        base += (d_km - 50) * 18\n"
        "    if k_cas >= 3:\n"
        "        discount = (base * 12) // 100\n"
        "        return base - discount\n"
        "    return base\n",
    ),
    (
        "op02_topic_drift_guard_blg_d4a9869e",
        "def topic_drift_guard_score(tokens: list[str], allow: set[str], deny: set[str]) -> tuple[bool, int]:\n"
        "    hits = sum(1 for t in tokens if t in allow)\n"
        "    leaks = [t for t in tokens if t in deny]\n"
        "    if leaks:\n"
        "        return (False, -len(leaks) * 1000)\n"
        "    ratio_bps = (hits * 10000) // max(len(tokens), 1)\n"
        "    return (ratio_bps >= 1500, ratio_bps)\n",
    ),
    (
        "op03_inv10_transitive_axiom_dag_blg_81f11f44",
        "def transitive_axiom_reach(value_edges: dict[str, list[str]], type_edges: dict[str, list[str]], root: str) -> set[str]:\n"
        "    seen: set[str] = set()\n"
        "    stack = [root]\n"
        "    while stack:\n"
        "        cur = stack.pop()\n"
        "        if cur not in seen:\n"
        "            seen.add(cur)\n"
        "            stack.extend(value_edges.get(cur, []))\n"
        "            stack.extend(type_edges.get(cur, []))\n"
        "    return seen\n",
    ),
    (
        "op04_manifest_theorem_parity_blg_dc5842af",
        "def verify_manifest_theorem_parity(public_thms: list[str], manifest_expected: int) -> dict[str, int | bool]:\n"
        "    unique_names = {name.strip() for name in public_thms if name.strip()}\n"
        "    actual = len(unique_names)\n"
        "    delta = actual - manifest_expected\n"
        "    return {'actual': actual, 'delta': delta, 'matched': delta == 0}\n",
    ),
    (
        "op05_mobius_3var_delta_splice_v12",
        "def mobius_3var_reconstruct(f000: int, f100: int, f010: int, f001: int, f110: int, f101: int, f011: int, f111: int) -> tuple[int, int]:\n"
        "    d12 = f110 - f100 - f010 + f000\n"
        "    d123 = f111 - f110 - f101 - f011 + f100 + f010 + f001 - f000\n"
        "    total = f000 + (f100 - f000) + (f010 - f000) + (f001 - f000) + d12 + (f101 - f100 - f001 + f000) + (f011 - f010 - f001 + f000) + d123\n"
        "    return (total, d123)\n",
    ),
    (
        "op06_tropical_wqs_potential_v31",
        "def tropical_min_envelope_potentials(pot: list[int], dist: list[int], delta: int) -> list[int]:\n"
        "    out: list[int] = []\n"
        "    for idx in range(len(pot)):\n"
        "        step = dist[idx] if dist[idx] < delta else delta\n"
        "        out.append(pot[idx] + step)\n"
        "    return out\n",
    ),
    (
        "op07_cloakfem_width_bomb_guard_v32",
        "def detect_width_allocation_bomb(widths: list[int], repeat_factor: int, cap: int) -> bool:\n"
        "    worst = 0\n"
        "    for w in widths:\n"
        "        scaled = abs(w) * max(repeat_factor, 1)\n"
        "        if scaled > cap:\n"
        "            return True\n"
        "        worst = scaled if scaled > worst else worst\n"
        "    return worst > cap\n",
    ),
    (
        "op08_briar_thomas_rts_smoother_g84",
        "def tridiagonal_rts_forward(diag: list[float], off: list[float], rhs: list[float]) -> list[float]:\n"
        "    n = len(diag)\n"
        "    c_prime = [0.0] * n\n"
        "    d_prime = [0.0] * n\n"
        "    c_prime[0] = off[0] / diag[0] if n > 1 else 0.0\n"
        "    d_prime[0] = rhs[0] / diag[0]\n"
        "    for i in range(1, n):\n"
        "        denom = diag[i] - off[i - 1] * c_prime[i - 1]\n"
        "        c_prime[i] = (off[i] / denom) if i + 1 < n else 0.0\n"
        "        d_prime[i] = (rhs[i] - off[i - 1] * d_prime[i - 1]) / denom\n"
        "    x = [0.0] * n\n"
        "    x[n - 1] = d_prime[n - 1]\n"
        "    for i in range(n - 2, -1, -1):\n"
        "        x[i] = d_prime[i] - c_prime[i] * x[i + 1]\n"
        "    return x\n",
    ),
    (
        "op09_ohsf_symmetric_rnht_evalue_v31",
        "def symmetric_rnht_ratio(cal_scores: list[int], cal_inv_pi: list[int], test_score: int, test_inv_pi: int) -> tuple[int, int]:\n"
        "    num = test_inv_pi\n"
        "    den = test_inv_pi\n"
        "    for sc, w in zip(cal_scores, cal_inv_pi):\n"
        "        num += w\n"
        "        if sc >= test_score:\n"
        "            den += w\n"
        "    return (num, den)\n",
    ),
    (
        "op10_optcert_prefixmin_ebh_v24",
        "def optcert_prefix_numerator(sorted_x: list[int], rank_1based: int) -> int:\n"
        "    pivot = sorted_x[rank_1based - 1]\n"
        "    tail = 0\n"
        "    for idx in range(rank_1based, len(sorted_x)):\n"
        "        tail += sorted_x[idx]\n"
        "    return rank_1based * pivot + tail\n",
    ),
)

OPTCERT_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-OPTCERT-R01",
        "name": "OptCertZeroDiscoveryOrSubFloor",
        "shortDescription": {"text": "OptCert Prefix-Min e-BH discovery count below required floor."},
        "defaultConfiguration": {"level": "warning"},
    },
    {
        "id": "PG-OPTCERT-R02",
        "name": "AstCandidateStubOrSyntaxError",
        "shortDescription": {"text": "Candidate Python AST is a pass/constant stub or SyntaxError."},
        "defaultConfiguration": {"level": "error"},
    },
    {
        "id": "PG-OPTCERT-R03",
        "name": "PdgWlVendiBelowKonu4Floor",
        "shortDescription": {"text": "DivAlgo PDG-WL(1,2) Vendi VS_1 fell below configured diversity floor."},
        "defaultConfiguration": {"level": "warning"},
    },
    {
        "id": "PG-OPTCERT-R04",
        "name": "MultiAgentDurCollapseDetected",
        "shortDescription": {"text": "Multi-agent Diversity Utilization Ratio (VS_1 / N) collapsed below floor."},
        "defaultConfiguration": {"level": "warning"},
    },
    {
        "id": "PG-OPTCERT-R05",
        "name": "SixRingSupermodularGateVeto",
        "shortDescription": {"text": "Pure-AST 6-ring supermodular gate triggered <60 veto."},
        "defaultConfiguration": {"level": "error"},
    },
)


def evaluate_optcert_ebh_audit_payload(payload: Mapping[str, Any]) -> Dict[str, Any]:
    """Fail-closed evaluator for POST /v2/audit/optcert-ebh."""
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")

    allowed_keys = {
        "artifact_uri",
        "evalues",
        "alpha",
        "u_draw",
        "seed_tag",
        "min_expected_discoveries",
        "portfolio_sources",
        "min_vendi_vs1_milli",
        "min_dur1_bps",
        "fail_on_findings",
        "format",
        "include_sarif",
    }
    unknown = sorted(set(payload.keys()) - allowed_keys)
    if unknown:
        raise ValueError(f"Unknown top-level field(s) rejected (fail-closed schema): {unknown}.")

    has_evalues = "evalues" in payload and payload["evalues"] is not None
    has_portfolio = "portfolio_sources" in payload and payload["portfolio_sources"] is not None
    if not has_evalues and not has_portfolio:
        raise ValueError("Non-vacuous audit requires 'evalues' and/or 'portfolio_sources'.")

    raw_uri = payload.get("artifact_uri", "optcert_portfolio_bundle.py")
    if not isinstance(raw_uri, str) or not raw_uri.strip() or ".." in raw_uri or raw_uri.startswith("/"):
        raise ValueError("Invalid artifact_uri: relative path without '..' required.")
    assert_zero_chr36_v24(raw_uri)
    artifact_uri = raw_uri.strip()

    findings: List[Dict[str, Any]] = []

    ebh_summary: Optional[Dict[str, Any]] = None
    if has_evalues:
        ebh_summary = optcert_prefixmin_ebh(
            payload["evalues"],
            payload.get("alpha", "1/10"),
            u_draw=payload.get("u_draw"),
            seed_tag=payload.get("seed_tag"),
        )
        r1_score = 100 if (
            ebh_summary["conditional_certification_verified"]
            and ebh_summary["pointwise_dominance_verified"]
        ) else 0
        min_exp = parse_strict_fraction(payload.get("min_expected_discoveries", "0"), "min_expected_discoveries")
        actual_exp = Fraction(ebh_summary["expected_discoveries_optcert"])
        if actual_exp < min_exp:
            r2_score = 45
            findings.append(
                {
                    "rule_id": "PG-OPTCERT-R01",
                    "level": "warning",
                    "message": (
                        f"OptCert expected discoveries {frac_to_str(actual_exp)} below floor {frac_to_str(min_exp)}."
                    ),
                    "line": 1,
                    "column_utf16": 1,
                    "evidence": f"expected={frac_to_str(actual_exp)},floor={frac_to_str(min_exp)}",
                }
            )
        else:
            r2_score = 100
    else:
        r1_score = 100
        r2_score = 100

    vendi_dur_summary: Optional[Dict[str, Any]] = None
    if has_portfolio:
        raw_srcs = payload["portfolio_sources"]
        if not isinstance(raw_srcs, list) or len(raw_srcs) == 0 or len(raw_srcs) > MAX_PORTFOLIO_SOURCES:
            raise ValueError(f"portfolio_sources must be a non-empty list of <= {MAX_PORTFOLIO_SOURCES} Python strings.")
        stub_indices: List[int] = []
        clean_srcs: List[str] = []
        for idx, s in enumerate(raw_srcs):
            if not isinstance(s, str) or len(s.encode("utf-8")) > MAX_SOURCE_BYTES_OPTCERT:
                raise ValueError(f"portfolio_sources[{idx}] must be a string within byte limit.")
            assert_zero_chr36_v24(s)
            if is_stub_or_invalid_python(s):
                stub_indices.append(idx)
            else:
                clean_srcs.append(s)

        vendi_dur_summary = compute_pdg_wl_vendi_and_dur(clean_srcs)
        if stub_indices:
            r3_score = 30
            findings.append(
                {
                    "rule_id": "PG-OPTCERT-R02",
                    "level": "error",
                    "message": f"Rejected {len(stub_indices)} stub or SyntaxError AST source(s) at indices {stub_indices}.",
                    "line": 1,
                    "column_utf16": 1,
                    "evidence": f"stub_indices={stub_indices}",
                }
            )
        else:
            r3_score = 100

        min_vs1_milli = int(parse_strict_fraction(payload.get("min_vendi_vs1_milli", 2500), "min_vendi_vs1_milli"))
        if min_vs1_milli < 1000 or min_vs1_milli > 64000:
            raise ValueError("min_vendi_vs1_milli must lie in [1000, 64000].")
        actual_vs1_milli = int(round(vendi_dur_summary["vs_1"] * 1000.0))
        if actual_vs1_milli < min_vs1_milli:
            r4_score = 45
            findings.append(
                {
                    "rule_id": "PG-OPTCERT-R03",
                    "level": "warning",
                    "message": f"PDG-WL Vendi VS_1={vendi_dur_summary['vs_1']} ({actual_vs1_milli} milli) < {min_vs1_milli} milli.",
                    "line": 1,
                    "column_utf16": 1,
                    "evidence": f"vs1={vendi_dur_summary['vs_1']},vs2={vendi_dur_summary['vs_2']}",
                }
            )
        else:
            r4_score = 100

        min_dur_bps = int(parse_strict_fraction(payload.get("min_dur1_bps", 5000), "min_dur1_bps"))
        if min_dur_bps < 0 or min_dur_bps > 10000:
            raise ValueError("min_dur1_bps must lie in [0, 10000].")
        actual_dur_bps = int(round(vendi_dur_summary["dur_1"] * 10000.0))
        if actual_dur_bps < min_dur_bps:
            r5_score = 50
            findings.append(
                {
                    "rule_id": "PG-OPTCERT-R04",
                    "level": "warning",
                    "message": f"Diversity Utilization Ratio DUR_1={vendi_dur_summary['dur_1']} ({actual_dur_bps} bps) < {min_dur_bps} bps.",
                    "line": 1,
                    "column_utf16": 1,
                    "evidence": f"dur1={vendi_dur_summary['dur_1']},n={vendi_dur_summary['valid_count']}",
                }
            )
        else:
            r5_score = 100
    else:
        r3_score = 100
        r4_score = 100
        r5_score = 100

    r6_score = 100
    gate_bps = proofgate_v240_optcert_6ring_gate_bps(
        r1_score, r2_score, r3_score, r4_score, r5_score, r6_score
    )
    if gate_bps < 6500:
        findings.append(
            {
                "rule_id": "PG-OPTCERT-R05",
                "level": "error",
                "message": f"6-ring supermodular gate vetoed bundle ({gate_bps} bps < 6500 bps).",
                "line": 1,
                "column_utf16": 1,
                "evidence": f"rings={[r1_score, r2_score, r3_score, r4_score, r5_score, r6_score]}",
            }
        )

    verdict = "ACCEPT" if (gate_bps >= 6500 and not findings) else "REJECT"
    leaf_bytes = json.dumps(
        {
            "artifact_uri": artifact_uri,
            "ebh": ebh_summary,
            "vendi_dur": vendi_dur_summary,
            "gate_bps": gate_bps,
            "verdict": verdict,
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    merkle_root = hashlib.sha256(b"\x00" + leaf_bytes).hexdigest()

    out: Dict[str, Any] = {
        "schema": "proofgate.audit.optcert_ebh_dur.v2_4_0",
        "engine": ENGINE_NAME_OPTCERT_V24,
        "engine_version": ENGINE_VERSION_OPTCERT_V24,
        "operator_id": OPERATOR_ID_OPTCERT_V24,
        "work_item_id": WORK_ITEM_ID_OPTCERT_V24,
        "artifact_uri": artifact_uri,
        "verdict": verdict,
        "passed": verdict == "ACCEPT",
        "ring_scores": [r1_score, r2_score, r3_score, r4_score, r5_score, r6_score],
        "gate_score_bps": gate_bps,
        "optcert_ebh": ebh_summary,
        "pdg_wl_vendi_dur": vendi_dur_summary,
        "findings": findings,
        "merkle_root_sha256": merkle_root,
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "chr36": 0,
        "kural3_chr36_bytes": 0,
    }
    assert_zero_chr36_v24(json.dumps(out, sort_keys=True))
    return out


def export_optcert_sarif_v210(audit_result: Mapping[str, Any], *, artifact_uri: Optional[str] = None) -> Dict[str, Any]:
    """Export OASIS SARIF v2.1.0 (utf16CodeUnits, zero ASCII-36 bytes) for OptCert-eBH-DUR."""
    eff_uri = artifact_uri or str(audit_result.get("artifact_uri", "optcert_portfolio_bundle.py"))
    assert_zero_chr36_v24(eff_uri)
    sarif_results: List[Dict[str, Any]] = []
    for f in audit_result.get("findings", ()):
        sarif_results.append(
            {
                "ruleId": str(f["rule_id"]),
                "level": str(f.get("level", "error")),
                "message": {"text": str(f["message"])},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": eff_uri},
                            "region": {
                                "startLine": int(f.get("line", 1)),
                                "startColumn": int(f.get("column_utf16", 1)),
                            },
                        }
                    }
                ],
                "properties": {"evidence": str(f.get("evidence", ""))},
            }
        )
    doc = {
        "version": "2.1.0",
        "columnKind_default": "utf16CodeUnits",
        "runs": [
            {
                "columnKind": "utf16CodeUnits",
                "tool": {
                    "driver": {
                        "name": ENGINE_NAME_OPTCERT_V24,
                        "version": ENGINE_VERSION_OPTCERT_V24,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": list(OPTCERT_SARIF_RULES),
                    }
                },
                "results": sarif_results,
                "properties": {
                    "verdict": audit_result.get("verdict", "REJECT"),
                    "gate_score_bps": audit_result.get("gate_score_bps", -29000),
                    "merkle_root_sha256": audit_result.get("merkle_root_sha256", ""),
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                },
            }
        ],
    }
    assert_zero_chr36_v24(json.dumps(doc, sort_keys=True))
    return doc


def build_optcert_health_payload(endpoint: str = "/v2/audit/optcert-ebh/health") -> Dict[str, Any]:
    gate_max = proofgate_v240_optcert_6ring_gate_bps(100, 100, 100, 100, 100, 100)
    gate_lock80 = proofgate_v240_optcert_6ring_gate_bps(80, 80, 80, 80, 80, 80)
    out = {
        "status": "ok",
        "service": "proofgate-live",
        "engine": ENGINE_NAME_OPTCERT_V24,
        "engine_version": ENGINE_VERSION_OPTCERT_V24,
        "operator_id": OPERATOR_ID_OPTCERT_V24,
        "package_code": PACKAGE_CODE_OPTCERT_V24,
        "work_item_id": WORK_ITEM_ID_OPTCERT_V24,
        "endpoint": endpoint,
        "gate_witness_bps": gate_max,
        "gate_lock80_bps": gate_lock80,
        "co_names_empty": proofgate_v240_optcert_6ring_gate_bps.__code__.co_names == (),
        "sarif_rule_count": len(OPTCERT_SARIF_RULES),
        "routes": [
            "GET /v2/audit/optcert-ebh/health",
            "GET /v2/audit/optcert-ebh/rules",
            "POST /v2/audit/optcert-ebh",
            "POST /v2/audit/optcert-ebh/sarif",
            "POST /v2/audit/optcert-ebh/benchmark",
        ],
        "currency": "USD",
        "chr36": 0,
        "kural3_chr36_bytes": 0,
    }
    assert_zero_chr36_v24(json.dumps(out, sort_keys=True))
    return out


def build_optcert_rules_payload() -> Dict[str, Any]:
    out = {
        "status": "ok",
        "service": "proofgate-live",
        "engine": ENGINE_NAME_OPTCERT_V24,
        "engine_version": ENGINE_VERSION_OPTCERT_V24,
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "rule_count": len(OPTCERT_SARIF_RULES),
        "rules": list(OPTCERT_SARIF_RULES),
        "currency": "USD",
        "chr36": 0,
        "kural3_chr36_bytes": 0,
    }
    assert_zero_chr36_v24(json.dumps(out, sort_keys=True))
    return out


def run_optcert_v240_benchmark() -> Dict[str, Any]:
    """Run reproducible KONU-4 benchmark over canonical witness, 10-operator portfolio, and isomorphic pair."""
    witness_5321 = optcert_prefixmin_ebh(["5", "3", "2", "1"], "1/2", seed_tag="KONU4-WITNESS-5321")
    assert witness_5321["ebh_rejection_count"] == 0
    assert witness_5321["uebh_guaranteed_count"] == 0
    assert witness_5321["optcert_guaranteed_count"] == 2
    assert witness_5321["expected_discoveries_optcert"] == "27/8"

    portfolio_evalues = ["42", "22", "15", "11", "9", "7", "6", "5", "4", "3"]
    portfolio_ebh = optcert_prefixmin_ebh(portfolio_evalues, "1/5", seed_tag="KONU4-10OP-WAVE")

    iso_metrics = compute_pdg_wl_vendi_and_dur(list(ISOMORPHIC_BAG_PAIR))

    portfolio_srcs = [src for _, src in CANONICAL_10_OPERATOR_PORTFOLIO]
    full_eval = evaluate_optcert_ebh_audit_payload(
        {
            "artifact_uri": "proofgate/optcert_prefixmin_ebh_dur_gate.py",
            "evalues": portfolio_evalues,
            "alpha": "1/5",
            "seed_tag": "KONU4-10OP-FULL",
            "min_expected_discoveries": "6",
            "portfolio_sources": portfolio_srcs,
            "min_vendi_vs1_milli": 3000,
            "min_dur1_bps": 7500,
        }
    )

    gate_max = proofgate_v240_optcert_6ring_gate_bps(100, 100, 100, 100, 100, 100)
    gate_lock80 = proofgate_v240_optcert_6ring_gate_bps(80, 80, 80, 80, 80, 80)
    gate_min = proofgate_v240_optcert_6ring_gate_bps(60, 60, 60, 60, 60, 60)
    gate_float_spoof = proofgate_v240_optcert_6ring_gate_bps(80.0, 80, 80, 80, 80, 80)  # type: ignore[arg-type]

    out = {
        "schema": "proofgate.audit.optcert_ebh_dur.benchmark.v2_4_0",
        "engine": ENGINE_NAME_OPTCERT_V24,
        "engine_version": ENGINE_VERSION_OPTCERT_V24,
        "operator_id": OPERATOR_ID_OPTCERT_V24,
        "work_item_id": WORK_ITEM_ID_OPTCERT_V24,
        "verdict": full_eval["verdict"],
        "co_names_empty": proofgate_v240_optcert_6ring_gate_bps.__code__.co_names == (),
        "gate_witnesses_bps": {
            "min_pass_60": gate_min,
            "lock_80": gate_lock80,
            "max_pass_100": gate_max,
            "float_spoof_rejected": gate_float_spoof,
        },
        "canonical_witness_5321": witness_5321,
        "portfolio_10op_ebh": portfolio_ebh,
        "isomorphic_bag_pair_pdg_wl": iso_metrics,
        "portfolio_10op_audit": full_eval,
        "cross_findings_integrated": [
            "BLG-BF595DAC",
            "BLG-D4A9869E",
            "BLG-81F11F44",
            "BLG-DC5842AF",
        ],
        "merkle_root_sha256": full_eval["merkle_root_sha256"],
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "chr36": 0,
        "kural3_chr36_bytes": 0,
    }
    assert_zero_chr36_v24(json.dumps(out, sort_keys=True))
    return out


if __name__ == "__main__":
    print(json.dumps(run_optcert_v240_benchmark(), indent=2, sort_keys=True))
