# SPDX-License-Identifier: MIT
"""ProofGate Cellular Sheaf H^1 & Multi-Agent Lean 4 Spec-Drift DAG Gate (v1.0.0).

Zero-dependency Python 3.10+ stdlib formal bridge uniting:
1. ProofGate INV-10 transitive kernel-axiom closure and pairwise Lean 4
   specification faithfulness (`spec_diff_reward_hack_gate`), with
2. Cellular sheaf coboundary (`delta_0`), exact orthogonal Hodge projection (`im(delta_0)`
   vs `ker(delta_0^T) ~= H^1`), and non-Abelian GL(d)/O(d) fundamental-cycle holonomy.

Detects global multi-agent Lean 4 specification-drift and coercion-order obstructions
on 3-to-5 node strict DAGs where every single edge passes pairwise local spec checks
and every node uses only standard Lean 4 kernel axioms.

Zero ASCII-36 bytes; USD-only reporting; OASIS SARIF v2.1.0 + RFC 6962 Merkle receipts.
"""
from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
import re
import sys
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import unquote

from .spec_diff_reward_hack_gate import audit_spec_vs_candidate_submission

SHEAF_DAG_GATE_VERSION = "1.0.0"
SHEAF_DAG_ENGINE_NAME = "ProofGate.SheafSpecDriftDagGate"
SARIF_SCHEMA_URI = "https://json.schemastore.org/sarif-2.1.0.json"
PROOFGATE_REPO_URI = "https://github.com/alpalbayrak91-boop/proofgate"
HANSEN_GHRIST_ARXIV_URI = "https://arxiv.org/abs/1808.01513"

DEFAULT_STANDARD_AXIOMS: FrozenSet[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})


@dataclass(frozen=True)
class TransitiveAxiomAuditResult:
    verdict: str
    transitive_axioms: Tuple[str, ...]
    transitive_nonstandard_axioms: Tuple[str, ...]
    merkle_root: str


@dataclass(frozen=True)
class LeanInv10SourceResult:
    verdict: str
    theorem_count: int
    print_axioms_count: int
    nonstandard_postulates: Tuple[str, ...]


def _builtin_audit_transitive_axiom_graph(
    dep_graph: Mapping[str, Sequence[str]],
    direct_axioms: Mapping[str, Sequence[str]],
    roots: Sequence[str],
    allowed_axioms: Iterable[str] = DEFAULT_STANDARD_AXIOMS,
    target: str = "",
) -> TransitiveAxiomAuditResult:
    allowed = set(allowed_axioms)
    seen_nodes: Set[str] = set()
    dq: deque[str] = deque(sorted(set(roots)))
    collected: Set[str] = set()
    while dq:
        cur = dq.popleft()
        if cur in seen_nodes:
            continue
        seen_nodes.add(cur)
        for ax in direct_axioms.get(cur, ()):
            collected.add(str(ax))
        for nxt in dep_graph.get(cur, ()):
            if nxt not in seen_nodes:
                dq.append(nxt)
    trans = tuple(sorted(collected))
    nonstd = tuple(sorted(ax for ax in collected if ax not in allowed))
    digest = hashlib.sha256(
        json.dumps(
            {"target": target, "nodes": sorted(seen_nodes), "axioms": trans, "nonstd": nonstd},
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
    ).hexdigest()
    return TransitiveAxiomAuditResult(
        verdict="ACCEPT" if not nonstd else "REJECT",
        transitive_axioms=trans,
        transitive_nonstandard_axioms=nonstd,
        merkle_root=digest,
    )


def _strip_lean_comments(src: str) -> str:
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i:i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        elif src[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def _builtin_audit_lean_inv10_source(source: str, target: str = "") -> LeanInv10SourceResult:
    cleaned = _strip_lean_comments(source)
    thm_names: List[str] = []
    print_ax_names: List[str] = []
    bad_postulates: List[str] = []
    for raw_line in cleaned.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        tokens = line.split()
        head = tokens[0]
        if head in ("theorem", "lemma") and len(tokens) >= 2:
            thm_names.append(tokens[1].split(":")[0].split("(")[0])
        elif line.startswith("#print axioms "):
            parts = line[len("#print axioms "):].strip().split()
            if parts:
                print_ax_names.append(parts[0])
        elif head in ("axiom", "constant", "opaque"):
            bad_postulates.append(tokens[1] if len(tokens) >= 2 else head)
        if re.search(r"\b(sorry|admit|sorryAx)\b", line):
            bad_postulates.append("sorry_or_admit")
    parity_ok = len(thm_names) > 0 and thm_names == [p.split(".")[-1] for p in print_ax_names]
    verdict = "ACCEPT" if (not bad_postulates and parity_ok) else "REJECT"
    return LeanInv10SourceResult(
        verdict=verdict,
        theorem_count=len(thm_names),
        print_axioms_count=len(print_ax_names),
        nonstandard_postulates=tuple(sorted(set(bad_postulates))),
    )


try:
    from .inv10_transitive_axiom_gate import (  # type: ignore[import-not-found]
        STANDARD_AXIOMS,
        audit_lean_inv10_source,
        audit_transitive_axiom_graph,
    )
except ImportError:
    STANDARD_AXIOMS = DEFAULT_STANDARD_AXIOMS
    audit_transitive_axiom_graph = _builtin_audit_transitive_axiom_graph
    audit_lean_inv10_source = _builtin_audit_lean_inv10_source

SHEAF_DAG_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-SHEAF-001",
        "name": "NonStrictTopologicalDagViolation",
        "shortDescription": {"text": "Multi-agent dependency edge violates strict topological DAG ordering."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": PROOFGATE_REPO_URI,
    },
    {
        "id": "PG-SHEAF-002",
        "name": "TransitiveUnapprovedKernelAxiom",
        "shortDescription": {"text": "INV-10 transitive closure contains unapproved or non-standard Lean 4 axioms."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": PROOFGATE_REPO_URI,
    },
    {
        "id": "PG-SHEAF-003",
        "name": "PairwiseLocalSpecOrEdgeUnsat",
        "shortDescription": {"text": "Single-edge Lean spec-diff or local linear restriction equation is unsatisfiable."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": PROOFGATE_REPO_URI,
    },
    {
        "id": "PG-SHEAF-004",
        "name": "GlobalCellularSheafH1SpecDrift",
        "shortDescription": {"text": "Locally pairwise-consistent multi-agent DAG exhibits non-zero global H^1 specification-drift obstruction."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": HANSEN_GHRIST_ARXIV_URI,
    },
    {
        "id": "PG-SHEAF-005",
        "name": "NonAbelianCycleHolonomyFrustration",
        "shortDescription": {"text": "Locally pairwise-consistent multi-agent DAG exhibits non-trivial O(d)/GL(d) cycle holonomy collapsing H^0."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": HANSEN_GHRIST_ARXIV_URI,
    },
)

_BAD_URI_SCHEME_RE = re.compile(r"^\s*(javascript|data|vbscript|file|blob|http|https)\s*:", re.IGNORECASE)


def assert_zero_chr36(text: str) -> None:
    if text.encode("utf-8").count(36) != 0:
        raise ValueError("Forbidden ASCII-36 byte detected; write USD only.")


def sanitize_sheaf_sarif_uri(raw_uri: Any, fallback: str = "formal/ProofGateSheafSpecDriftDagSoundness.lean") -> str:
    if not isinstance(raw_uri, str) or not raw_uri.strip():
        return fallback
    cur = raw_uri.strip().replace("\\", "/")
    for _ in range(3):
        dec = unquote(cur)
        if dec == cur:
            break
        cur = dec
    if chr(36) in cur or any(ord(c) < 32 or ord(c) == 127 for c in cur):
        return fallback
    if _BAD_URI_SCHEME_RE.match(cur) or cur.startswith("/"):
        return fallback
    parts = [p for p in cur.split("/") if p and p != "."]
    if not parts or any(p == ".." for p in parts):
        return fallback
    return "/".join(parts)


def rfc6962_merkle_root_hex(leaves: Sequence[bytes]) -> str:
    if not leaves:
        return hashlib.sha256(b"").hexdigest()
    level = [hashlib.sha256(b"\x00" + lf).digest() for lf in leaves]
    while len(level) > 1:
        nxt: List[bytes] = []
        for i in range(0, len(level), 2):
            nxt.append(hashlib.sha256(b"\x01" + level[i] + level[i + 1]).digest() if i + 1 < len(level) else level[i])
        level = nxt
    return level[0].hex()


def _mat_mul(a: Sequence[Sequence[float]], b: Sequence[Sequence[float]]) -> List[List[float]]:
    m, k, n = len(a), len(a[0]), len(b[0])
    return [[sum(a[i][t] * b[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def _vec_norm2(x: Sequence[float]) -> float:
    return math.sqrt(sum(v * v for v in x))


def _frobenius_diff_identity(mat: Sequence[Sequence[float]]) -> float:
    n = len(mat)
    return math.sqrt(sum((mat[i][j] - (1.0 if i == j else 0.0)) ** 2 for i in range(n) for j in range(n)))


def _invert_square_matrix(mat: Sequence[Sequence[float]], tol: float = 1e-12) -> Optional[List[List[float]]]:
    n = len(mat)
    if n == 0 or any(len(r) != n for r in mat):
        return None
    aug = [list(map(float, mat[i])) + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv_row = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv_row][col]) <= tol:
            return None
        if piv_row != col:
            aug[col], aug[piv_row] = aug[piv_row], aug[col]
        inv_p = 1.0 / aug[col][col]
        for j in range(col, 2 * n):
            aug[col][j] *= inv_p
        for r in range(n):
            if r != col and aug[r][col] != 0.0:
                fac = aug[r][col]
                for j in range(col, 2 * n):
                    aug[r][j] -= fac * aug[col][j]
    return [row[n:] for row in aug]


def _householder_qr_pivoted(mat: Sequence[Sequence[float]], tol: float = 1e-9) -> Tuple[List[List[float]], List[List[float]], List[int], int]:
    m = len(mat)
    n = len(mat[0]) if m > 0 else 0
    if m == 0 or n == 0:
        return [], [], list(range(n)), 0
    a = [list(map(float, r)) for r in mat]
    piv = list(range(n))
    reflectors: List[Tuple[int, List[float], float]] = []
    max_diag = 0.0
    rank = 0
    for k in range(min(m, n)):
        best_col, best_sq = k, -1.0
        for j in range(k, n):
            s = sum(a[i][j] * a[i][j] for i in range(k, m))
            if s > best_sq:
                best_sq, best_col = s, j
        if best_sq <= 0.0:
            break
        sigma = math.sqrt(best_sq)
        if k == 0:
            max_diag = sigma
        thresh = max(tol, tol * max_diag * math.sqrt(float(max(m, n))))
        if sigma <= thresh:
            break
        if best_col != k:
            piv[k], piv[best_col] = piv[best_col], piv[k]
            for i in range(m):
                a[i][k], a[i][best_col] = a[i][best_col], a[i][k]
        x = [a[i][k] for i in range(k, m)]
        norm_x = math.sqrt(sum(v * v for v in x))
        if norm_x <= thresh:
            break
        sign = 1.0 if x[0] >= 0.0 else -1.0
        v = list(x)
        v[0] += sign * norm_x
        v_sq = sum(val * val for val in v)
        if v_sq <= 1e-30:
            break
        beta = 2.0 / v_sq
        reflectors.append((k, v, beta))
        for j in range(k, n):
            dot = sum(v[i - k] * a[i][j] for i in range(k, m))
            scale = beta * dot
            for i in range(k, m):
                a[i][j] -= scale * v[i - k]
        a[k][k] = -sign * norm_x
        for i in range(k + 1, m):
            a[i][k] = 0.0
        rank += 1
    q_r = [[1.0 if i == j else 0.0 for j in range(rank)] for i in range(m)]
    for k, v, beta in reversed(reflectors):
        for j in range(k, rank):
            dot = sum(v[i - k] * q_r[i][j] for i in range(k, m))
            scale = beta * dot
            for i in range(k, m):
                q_r[i][j] -= scale * v[i - k]
    return q_r, [a[i][:] for i in range(rank)], piv, rank


def _solve_hodge_harmonic_projection(
    delta: Sequence[Sequence[float]],
    rhs: Sequence[float],
    tol: float = 1e-9,
) -> Tuple[List[float], List[float], int]:
    m = len(delta)
    if m == 0 or not delta[0]:
        return [0.0] * m, list(map(float, rhs)), 0
    q_r, _, _, rank = _householder_qr_pivoted(delta, tol=tol)
    if rank == 0:
        return [0.0] * m, list(map(float, rhs)), 0
    c = [sum(q_r[i][j] * rhs[i] for i in range(m)) for j in range(rank)]
    exact_proj = [sum(q_r[i][j] * c[j] for j in range(rank)) for i in range(m)]
    harmonic = [rhs[i] - exact_proj[i] for i in range(m)]
    return exact_proj, harmonic, rank


@dataclass(frozen=True)
class ProofGateSheafNode:
    node_id: str
    topo_order: int
    stalk_dim: int = 1
    direct_axioms: Tuple[str, ...] = ("propext",)
    lean_baseline_spec: str = ""
    lean_candidate_submission: str = ""


@dataclass(frozen=True)
class ProofGateSheafEdge:
    edge_id: str
    source: str
    target: str
    restriction_source: Tuple[Tuple[float, ...], ...]
    restriction_target: Tuple[Tuple[float, ...], ...]
    offset: Tuple[float, ...]
    weight: float = 1.0
    contract_label: str = ""

    @classmethod
    def shift_1d(cls, edge_id: str, source: str, target: str, shift: float, *, weight: float = 1.0, contract_label: str = "") -> "ProofGateSheafEdge":
        return cls(edge_id, source, target, ((1.0,),), ((1.0,),), (float(shift),), weight, contract_label)

    @classmethod
    def transport_2d(
        cls,
        edge_id: str,
        source: str,
        target: str,
        matrix_2x2: Sequence[Sequence[float]],
        *,
        offset: Sequence[float] = (0.0, 0.0),
        weight: float = 1.0,
        contract_label: str = "",
    ) -> "ProofGateSheafEdge":
        t_mat = tuple(tuple(float(v) for v in r) for r in matrix_2x2)
        return cls(edge_id, source, target, t_mat, ((1.0, 0.0), (0.0, 1.0)), (float(offset[0]), float(offset[1])), weight, contract_label)


def sheaf_dag_gate_score_bps(
    nonstandard_count: int,
    all_pairwise_ok: bool,
    has_h1_obstruction: bool,
    has_holonomy_obstruction: bool,
    clean_edge_count: int,
) -> int:
    """Strict integer parity with Lean 4 SheafSpecDriftDagBridge.sheafDagGateScoreBps."""
    if type(nonstandard_count) is not int or type(clean_edge_count) is not int:
        return -29000
    if type(all_pairwise_ok) is not bool or type(has_h1_obstruction) is not bool or type(has_holonomy_obstruction) is not bool:
        return -29000
    if nonstandard_count < 0 or clean_edge_count < 0:
        return -29000
    if nonstandard_count > 0:
        return -26000
    if not all_pairwise_ok:
        return -24000
    if has_h1_obstruction:
        return -22000
    if has_holonomy_obstruction:
        return -21000
    return 5000 + clean_edge_count * 500


def _core_sheaf_eval(
    nodes: Sequence[ProofGateSheafNode],
    edges: Sequence[ProofGateSheafEdge],
    *,
    tol: float = 1e-8,
    holonomy_tol: float = 1e-7,
) -> Dict[str, Any]:
    node_map = {n.node_id: n for n in sorted(nodes, key=lambda x: x.node_id)}
    sorted_nodes = [node_map[k] for k in sorted(node_map)]
    sorted_edges = sorted(edges, key=lambda x: x.edge_id)

    pairwise_ok_map: Dict[str, bool] = {}
    for e in sorted_edges:
        d_e = len(e.restriction_source)
        a_loc = [[-v for v in e.restriction_source[r]] + list(e.restriction_target[r]) for r in range(d_e)]
        _, h_loc, _ = _solve_hodge_harmonic_projection(a_loc, e.offset, tol=tol)
        pairwise_ok_map[e.edge_id] = _vec_norm2(h_loc) <= tol * max(1.0, _vec_norm2(e.offset))

    slices: Dict[str, Tuple[int, int]] = {}
    col = 0
    for nd in sorted_nodes:
        slices[nd.node_id] = (col, col + nd.stalk_dim)
        col += nd.stalk_dim
    total_cols = col

    delta_w: List[List[float]] = []
    rhs_w: List[float] = []
    edge_slices: Dict[str, Tuple[int, int]] = {}
    row_cur = 0
    for e in sorted_edges:
        d_e = len(e.restriction_source)
        sw = math.sqrt(e.weight)
        s_lo, _ = slices[e.source]
        t_lo, _ = slices[e.target]
        for r in range(d_e):
            row = [0.0] * total_cols
            for j, val in enumerate(e.restriction_source[r]):
                row[s_lo + j] -= sw * val
            for j, val in enumerate(e.restriction_target[r]):
                row[t_lo + j] += sw * val
            delta_w.append(row)
            rhs_w.append(sw * e.offset[r])
        edge_slices[e.edge_id] = (row_cur, row_cur + d_e)
        row_cur += d_e

    _, h_vec, rank = _solve_hodge_harmonic_projection(delta_w, rhs_w, tol=tol)
    h1_energy = sum(v * v for v in h_vec)
    h1_norm = math.sqrt(h1_energy)
    dim_h0 = total_cols - rank
    dim_h1 = len(delta_w) - rank
    edge_stress = {e.edge_id: round(_vec_norm2(h_vec[edge_slices[e.edge_id][0]:edge_slices[e.edge_id][1]]), 9) for e in sorted_edges}

    adj: Dict[str, List[Tuple[str, ProofGateSheafEdge]]] = {nd.node_id: [] for nd in sorted_nodes}
    for e in sorted_edges:
        adj[e.source].append((e.target, e))
        adj[e.target].append((e.source, e))
    for nid in adj:
        adj[nid].sort(key=lambda p: (p[0], p[1].edge_id))

    visited_comp: Set[str] = set()
    cycle_records: List[Dict[str, Any]] = []
    max_hol = 0.0

    for start_nid in sorted(adj):
        if start_nid in visited_comp:
            continue
        parent_node: Dict[str, Optional[str]] = {start_nid: None}
        parent_edge: Dict[str, Optional[ProofGateSheafEdge]] = {start_nid: None}
        depth: Dict[str, int] = {start_nid: 0}
        tree_eids: Set[str] = set()
        comp_nids: Set[str] = {start_nid}
        dq: deque[str] = deque([start_nid])
        while dq:
            u = dq.popleft()
            visited_comp.add(u)
            for v, e in adj[u]:
                if v not in parent_node:
                    parent_node[v] = u
                    parent_edge[v] = e
                    depth[v] = depth[u] + 1
                    tree_eids.add(e.edge_id)
                    comp_nids.add(v)
                    dq.append(v)

        comp_edges = [e for e in sorted_edges if e.source in comp_nids and e.target in comp_nids]
        for e in comp_edges:
            if e.edge_id in tree_eids:
                continue
            u, v = e.source, e.target
            pu_n, pu_e, pv_n, pv_e = [u], [], [v], []
            cu, cv = u, v
            while depth[cu] > depth[cv]:
                pe = parent_edge[cu]
                assert pe is not None
                pu_e.append(pe)
                cu = parent_node[cu]  # type: ignore[assignment]
                pu_n.append(cu)
            while depth[cv] > depth[cu]:
                pe = parent_edge[cv]
                assert pe is not None
                pv_e.append(pe)
                cv = parent_node[cv]  # type: ignore[assignment]
                pv_n.append(cv)
            while cu != cv:
                peu, pev = parent_edge[cu], parent_edge[cv]
                assert peu is not None and pev is not None
                pu_e.append(peu)
                cu = parent_node[cu]  # type: ignore[assignment]
                pu_n.append(cu)
                pv_e.append(pev)
                cv = parent_node[cv]  # type: ignore[assignment]
                pv_n.append(cv)
            cyc_nodes = tuple(pu_n + list(reversed(pv_n[:-1])))
            cyc_edges = tuple(pu_e + list(reversed(pv_e)) + [e])

            sub_nds = [node_map[k] for k in sorted(set(cyc_nodes))]
            sub_slices: Dict[str, int] = {}
            sc = 0
            for snd in sub_nds:
                sub_slices[snd.node_id] = sc
                sc += snd.stalk_dim
            d_c: List[List[float]] = []
            r_c: List[float] = []
            for ce in cyc_edges:
                de = len(ce.restriction_source)
                sw_c = math.sqrt(ce.weight)
                for rr in range(de):
                    crow = [0.0] * sc
                    for j, val in enumerate(ce.restriction_source[rr]):
                        crow[sub_slices[ce.source] + j] -= sw_c * val
                    for j, val in enumerate(ce.restriction_target[rr]):
                        crow[sub_slices[ce.target] + j] += sw_c * val
                    d_c.append(crow)
                    r_c.append(sw_c * ce.offset[rr])
            _, hc_vec, _ = _solve_hodge_harmonic_projection(d_c, r_c, tol=tol)
            c_h1_norm = _vec_norm2(hc_vec)
            has_aff = c_h1_norm > tol * max(1.0, _vec_norm2(r_c))

            dims = {node_map[k].stalk_dim for k in cyc_nodes}
            hol_def = 0.0
            if len(dims) == 1:
                d = next(iter(dims))
                m_cur = [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
                ok_inv = True
                for idx, ce in enumerate(cyc_edges):
                    uu = cyc_nodes[idx]
                    vv = cyc_nodes[(idx + 1) % len(cyc_nodes)]
                    if ce.source == uu and ce.target == vv:
                        inv_t = _invert_square_matrix(ce.restriction_target)
                        if inv_t is None:
                            ok_inv = False
                            break
                        t_step = _mat_mul(inv_t, ce.restriction_source)
                    else:
                        inv_s = _invert_square_matrix(ce.restriction_source)
                        if inv_s is None:
                            ok_inv = False
                            break
                        t_step = _mat_mul(inv_s, ce.restriction_target)
                    m_cur = _mat_mul(t_step, m_cur)
                if ok_inv:
                    hol_def = _frobenius_diff_identity(m_cur)
                    inv_m = _invert_square_matrix(m_cur)
                    if inv_m is not None:
                        hol_def = max(hol_def, _frobenius_diff_identity(inv_m))
            has_hol_c = hol_def > holonomy_tol
            if has_aff or has_hol_c:
                max_hol = max(max_hol, hol_def)
                kind = "mixed_h1_holonomy" if (has_aff and has_hol_c) else ("affine_h1" if has_aff else "holonomy_frustration")
                cycle_records.append({
                    "cycle_nodes": list(cyc_nodes),
                    "cycle_edges": [ce.edge_id for ce in cyc_edges],
                    "obstruction_kind": kind,
                    "h1_obstruction_norm": round(c_h1_norm, 9),
                    "holonomy_defect": round(hol_def, 9),
                })

    return {
        "all_pairwise_ok": all(pairwise_ok_map.values()),
        "dim_h0": dim_h0,
        "dim_h1": dim_h1,
        "h1_norm": h1_norm,
        "h1_energy": h1_energy,
        "max_holonomy": max_hol,
        "edge_stress": edge_stress,
        "cycles": cycle_records,
    }


def audit_sheaf_spec_drift_dag(
    nodes: Sequence[ProofGateSheafNode],
    edges: Sequence[ProofGateSheafEdge],
    *,
    artifact_uri: str = "formal/ProofGateSheafSpecDriftDagSoundness.lean",
    allowed_axioms: Iterable[str] = STANDARD_AXIOMS,
    tol: float = 1e-8,
    holonomy_tol: float = 1e-7,
) -> Dict[str, Any]:
    uri = sanitize_sheaf_sarif_uri(artifact_uri)
    node_map = {n.node_id: n for n in nodes}
    findings: List[Dict[str, Any]] = []
    violations: List[str] = []

    is_strict_dag = all(
        (e.source in node_map and e.target in node_map and node_map[e.source].topo_order < node_map[e.target].topo_order)
        for e in edges
    )
    if not is_strict_dag:
        violations.append("PG-SHEAF-001")
        findings.append({"rule_id": "PG-SHEAF-001", "level": "error", "message": "Dependency edge violates strict topological DAG ordering", "uri": uri, "line": 1})

    dep_graph: Dict[str, List[str]] = {n.node_id: [] for n in nodes}
    direct_axioms: Dict[str, Sequence[str]] = {n.node_id: n.direct_axioms for n in nodes}
    for e in edges:
        if e.source in dep_graph and e.target in node_map:
            dep_graph[e.target].append(e.source)
    inv10_res = audit_transitive_axiom_graph(
        dep_graph=dep_graph,
        direct_axioms=direct_axioms,
        roots=[n.node_id for n in nodes],
        allowed_axioms=allowed_axioms,
        target=uri,
    )
    if inv10_res.verdict != "ACCEPT":
        violations.append("PG-SHEAF-002")
        findings.append({
            "rule_id": "PG-SHEAF-002",
            "level": "error",
            "message": f"INV-10 transitive non-standard axioms detected: {inv10_res.transitive_nonstandard_axioms}",
            "uri": uri,
            "line": 1,
        })

    spec_diff_ok = True
    for nd in nodes:
        if nd.lean_baseline_spec.strip() and nd.lean_candidate_submission.strip():
            sd = audit_spec_vs_candidate_submission(nd.lean_baseline_spec, nd.lean_candidate_submission)
            if sd["verdict"] != "FAITHFUL_PASS":
                spec_diff_ok = False
                violations.append("PG-SHEAF-003")
                findings.append({
                    "rule_id": "PG-SHEAF-003",
                    "level": "error",
                    "message": f"Node {nd.node_id} failed local Lean spec-diff check: {sd['reasons']}",
                    "uri": uri,
                    "line": 1,
                })

    core = _core_sheaf_eval(nodes, edges, tol=tol, holonomy_tol=holonomy_tol)
    all_pairwise_ok = bool(core["all_pairwise_ok"] and spec_diff_ok)
    if not core["all_pairwise_ok"]:
        violations.append("PG-SHEAF-003")
        findings.append({"rule_id": "PG-SHEAF-003", "level": "error", "message": "Single-edge local sheaf restriction is unsatisfiable", "uri": uri, "line": 1})

    has_h1 = float(core["h1_norm"]) > tol
    has_hol = float(core["max_holonomy"]) > holonomy_tol
    if has_h1:
        violations.append("PG-SHEAF-004")
        findings.append({
            "rule_id": "PG-SHEAF-004",
            "level": "error",
            "message": f"Global cellular sheaf H^1 specification-drift obstruction (||h||_2={core['h1_norm']:.6f}, dim_H1={core['dim_h1']})",
            "uri": uri,
            "line": 1,
        })
    if has_hol:
        violations.append("PG-SHEAF-005")
        findings.append({
            "rule_id": "PG-SHEAF-005",
            "level": "error",
            "message": f"Non-Abelian cycle holonomy frustration (defect={core['max_holonomy']:.6f}, dim_H0={core['dim_h0']})",
            "uri": uri,
            "line": 1,
        })

    cut_edges: List[str] = []
    cut_restores = not (has_h1 or has_hol) and core["all_pairwise_ok"]
    if not cut_restores and core["all_pairwise_ok"] and edges:
        cur_edges = list(edges)
        for _ in range(min(8, len(edges))):
            best_cand: Optional[Tuple[Tuple[int, float, float, str], ProofGateSheafEdge, Dict[str, Any]]] = None
            for cand in sorted(cur_edges, key=lambda x: (x.weight, x.edge_id)):
                trial = [e for e in cur_edges if e.edge_id != cand.edge_id]
                t_core = _core_sheaf_eval(nodes, trial, tol=tol, holonomy_tol=holonomy_tol)
                key = (len(t_core["cycles"]), round(float(t_core["h1_energy"]), 10), cand.weight, cand.edge_id)
                if best_cand is None or key < best_cand[0]:
                    best_cand = (key, cand, t_core)
            if best_cand is None:
                break
            _, chosen, nxt_core = best_cand
            cut_edges.append(chosen.edge_id)
            cur_edges = [e for e in cur_edges if e.edge_id != chosen.edge_id]
            if len(nxt_core["cycles"]) == 0 and float(nxt_core["h1_norm"]) <= tol:
                cut_restores = True
                break

    all_3node_ok = True
    if len(nodes) >= 4:
        n_list = list(nodes)
        for i in range(len(n_list)):
            for j in range(i + 1, len(n_list)):
                for k in range(j + 1, len(n_list)):
                    sub_n = [n_list[i], n_list[j], n_list[k]]
                    keep = {nd.node_id for nd in sub_n}
                    sub_e = [e for e in edges if e.source in keep and e.target in keep]
                    sc = _core_sheaf_eval(sub_n, sub_e, tol=tol, holonomy_tol=holonomy_tol)
                    if len(sc["cycles"]) > 0 or float(sc["h1_norm"]) > tol:
                        all_3node_ok = False
                        break
                if not all_3node_ok:
                    break
            if not all_3node_ok:
                break
    else:
        all_3node_ok = len(core["cycles"]) == 0 and not has_h1 and not has_hol

    if not is_strict_dag:
        gate_bps = -27000
    else:
        gate_bps = sheaf_dag_gate_score_bps(
            nonstandard_count=len(inv10_res.transitive_nonstandard_axioms),
            all_pairwise_ok=all_pairwise_ok,
            has_h1_obstruction=has_h1,
            has_holonomy_obstruction=has_hol,
            clean_edge_count=len(edges),
        )

    uniq_v = sorted(set(violations))
    accepted = len(uniq_v) == 0 and gate_bps >= 5000
    paradox = all_pairwise_ok and inv10_res.verdict == "ACCEPT" and is_strict_dag and (has_h1 or has_hol)

    leaves = [
        json.dumps({"uri": uri, "inv10": inv10_res.merkle_root, "strict_dag": is_strict_dag}, sort_keys=True, separators=(",", ":")).encode("utf-8"),
        json.dumps(
            {
                "dim_h0": core["dim_h0"],
                "dim_h1": core["dim_h1"],
                "h1_norm": round(float(core["h1_norm"]), 9),
                "max_holonomy": round(float(core["max_holonomy"]), 9),
                "cut_edges": cut_edges,
                "gate_bps": gate_bps,
            },
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8"),
    ]
    merkle_root = rfc6962_merkle_root_hex(leaves)

    payload: Dict[str, Any] = {
        "gate": SHEAF_DAG_ENGINE_NAME,
        "version": SHEAF_DAG_GATE_VERSION,
        "verdict": "ACCEPT" if accepted else "REJECT",
        "passed": accepted,
        "primary_code": "SHEAF_DAG_PASS" if accepted else uniq_v[0],
        "gate_score_bps": gate_bps,
        "artifact_uri": uri,
        "is_strict_dag": is_strict_dag,
        "inv10_verdict": inv10_res.verdict,
        "all_edges_pairwise_consistent": all_pairwise_ok,
        "all_3node_subgraphs_consistent": all_3node_ok,
        "has_local_to_global_paradox": paradox,
        "dim_h0": core["dim_h0"],
        "dim_h1": core["dim_h1"],
        "global_h1_obstruction_norm": round(float(core["h1_norm"]), 9),
        "global_h1_obstruction_energy": round(float(core["h1_energy"]), 9),
        "max_holonomy_defect": round(float(core["max_holonomy"]), 9),
        "cycle_obstructions": core["cycles"],
        "edge_harmonic_stress": core["edge_stress"],
        "recommended_cut_edges": cut_edges,
        "cut_restores_global_consistency": cut_restores,
        "violations": uniq_v,
        "findings": findings,
        "merkle_root_sha256": merkle_root,
        "currency": "USD",
        "cost_usd": "0.0000 USD",
    }
    raw = json.dumps(payload, sort_keys=True)
    assert_zero_chr36(raw)
    payload["receipt_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    return payload


def export_sheaf_dag_sarif_v210(report: Mapping[str, Any]) -> Dict[str, Any]:
    uri = sanitize_sheaf_sarif_uri(report.get("artifact_uri"))
    rule_idx = {r["id"]: i for i, r in enumerate(SHEAF_DAG_SARIF_RULES)}
    results = [
        {
            "ruleId": str(f["rule_id"]),
            "ruleIndex": rule_idx.get(str(f["rule_id"]), 0),
            "level": str(f.get("level", "error")),
            "message": {"text": str(f["message"]).replace(chr(36), "")},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": sanitize_sheaf_sarif_uri(f.get("uri") or uri)},
                    "region": {"startLine": max(1, int(f.get("line", 1))), "startColumn": 1},
                }
            }],
        }
        for f in report.get("findings", [])
    ]
    sarif = {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": SHEAF_DAG_ENGINE_NAME,
                    "version": SHEAF_DAG_GATE_VERSION,
                    "informationUri": PROOFGATE_REPO_URI,
                    "rules": list(SHEAF_DAG_SARIF_RULES),
                }
            },
            "columnKind": "utf16CodeUnits",
            "results": results,
            "properties": {
                "verdict": str(report.get("verdict", "REJECT")),
                "gateScoreBps": int(report.get("gate_score_bps", -29000)),
                "merkleRootSha256": str(report.get("merkle_root_sha256", "")),
                "currency": "USD",
                "costUsd": "0.0000 USD",
            },
        }],
    }
    assert_zero_chr36(json.dumps(sarif, sort_keys=True))
    return sarif


def run_sheaf_dag_selftest() -> Dict[str, Any]:
    sigma = ((0.0, 1.0), (1.0, 0.0))
    tau = ((1.0, 0.0), (0.0, -1.0))
    eye2 = ((1.0, 0.0), (0.0, 1.0))

    clean_nodes = [ProofGateSheafNode(f"c{i}", i, 2, ("propext",)) for i in range(4)]
    clean_edges = [
        ProofGateSheafEdge.transport_2d("e01", "c0", "c1", eye2, offset=(1.0, 0.0)),
        ProofGateSheafEdge.transport_2d("e13", "c1", "c3", eye2, offset=(0.0, 2.0)),
        ProofGateSheafEdge.transport_2d("e02", "c0", "c2", eye2, offset=(0.0, 2.0)),
        ProofGateSheafEdge.transport_2d("e23", "c2", "c3", eye2, offset=(1.0, 0.0)),
    ]
    rep_clean = audit_sheaf_spec_drift_dag(clean_nodes, clean_edges)

    w3_nodes = [ProofGateSheafNode(f"a{i}", i, 1, ("propext", "Quot.sound")) for i in range(3)]
    w3_edges = [
        ProofGateSheafEdge.shift_1d("e01", "a0", "a1", 1.0),
        ProofGateSheafEdge.shift_1d("e12", "a1", "a2", 1.0),
        ProofGateSheafEdge.shift_1d("e02", "a0", "a2", 1.0),
    ]
    rep_w3 = audit_sheaf_spec_drift_dag(w3_nodes, w3_edges)

    w4b_nodes = [ProofGateSheafNode(f"d{i}", i, 2, ("propext",)) for i in range(4)]
    w4b_edges = [
        ProofGateSheafEdge.transport_2d("e01", "d0", "d1", sigma, offset=(0.0, 0.0)),
        ProofGateSheafEdge.transport_2d("e13", "d1", "d3", sigma, offset=(0.0, 0.0)),
        ProofGateSheafEdge.transport_2d("e02", "d0", "d2", tau, offset=(1.0, 0.0)),
        ProofGateSheafEdge.transport_2d("e23", "d2", "d3", eye2, offset=(0.0, 0.0)),
    ]
    rep_w4b = audit_sheaf_spec_drift_dag(w4b_nodes, w4b_edges)

    w5_nodes = [ProofGateSheafNode(f"p{i}", i, 1, ("propext",)) for i in range(5)]
    w5_edges = [
        ProofGateSheafEdge.shift_1d("e01", "p0", "p1", 0.0),
        ProofGateSheafEdge.shift_1d("e02", "p0", "p2", 0.0),
        ProofGateSheafEdge.shift_1d("e13", "p1", "p3", 1.0),
        ProofGateSheafEdge.shift_1d("e23", "p2", "p3", 0.0),
        ProofGateSheafEdge.shift_1d("e14", "p1", "p4", 0.0),
        ProofGateSheafEdge.shift_1d("e34", "p3", "p4", 0.0),
    ]
    rep_w5 = audit_sheaf_spec_drift_dag(w5_nodes, w5_edges)

    ok = (
        rep_clean["verdict"] == "ACCEPT"
        and rep_clean["gate_score_bps"] == 7000
        and rep_w3["verdict"] == "REJECT"
        and rep_w3["has_local_to_global_paradox"] is True
        and rep_w3["primary_code"] == "PG-SHEAF-004"
        and rep_w4b["all_3node_subgraphs_consistent"] is True
        and set(rep_w4b["violations"]) == {"PG-SHEAF-004", "PG-SHEAF-005"}
        and rep_w5["recommended_cut_edges"] == ["e13"]
        and rep_w5["cut_restores_global_consistency"] is True
        and abs(Fraction(5, 11) - Fraction(str(round(rep_w5["edge_harmonic_stress"]["e13"], 6)))) < Fraction(1, 100000)
    )
    return {
        "status": "PASS" if ok else "FAIL",
        "clean_diamond": rep_clean,
        "w3_minimal_3node": rep_w3,
        "w4b_mixed_4node": rep_w4b,
        "w5_shared_bridge_5node": rep_w5,
        "currency": "USD",
        "cost_usd": "0.0000 USD",
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate Cellular Sheaf H^1 Spec-Drift DAG Gate")
    parser.add_argument("--self-test", action="store_true", help="Run canonical 3-to-5 node counterexample verification")
    args = parser.parse_args(list(argv) if argv is not None else None)
    res = run_sheaf_dag_selftest()
    txt = json.dumps(res, indent=2, sort_keys=True)
    assert_zero_chr36(txt)
    if args.self_test or argv is None:
        print(txt)
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
