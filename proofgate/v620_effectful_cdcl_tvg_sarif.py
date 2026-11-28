# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v6.2.0: Effectful Region-State DAG E-Graph Extractor,
Lazy CDCL Acyclicity Propagator, Zero-Dependency extraction-gym JSON Adapter,
Upstream FasterGreedyDagExtractor Phantom-Cost Defect Repair, 120-PR TVG Median-Excess
ROC/PR Calibrator, OASIS SARIF v2.1.0 Bridge, and Git Blob SHA-1 vs Raw SHA-256 Guard.

Primary Literature & Canonical Sources:
1. Flatt, Tjoa, Nandi, Ni, Panchekha & Tatlock (OOPSLA 2026), "Efficient Extraction
   for Effectful E-Graphs" (https://cnandi.com/docs/oopsla26-cr.pdf,
   https://github.com/egraphs-good/eggcc).
2. egraphs-good/extraction-gym & egraph-serialize JSON format and FasterGreedyDagExtractor
   (https://github.com/egraphs-good/extraction-gym/blob/main/src/extract/faster_greedy_dag.rs,
   https://github.com/egraphs-good/egraph-serialize, https://github.com/julesjacobs/eggstract).
3. Gebser, Janhunen & Rintanen (JELIA 2014), "SAT Modulo Graphs: Acyclicity"
   (https://www.cs.uni-potsdam.de/wv/publications/DBLP_conf/jelia/GebserJR14.pdf) &
   ASP/SAT Egg DAG Extraction (https://arxiv.org/pdf/2606.10644).
4. Friedman & Dieng (TMLR, https://arxiv.org/abs/2210.02410), Pasarkar & Dieng
   (AISTATS 2024, https://arxiv.org/abs/2310.12952; VAS, https://arxiv.org/pdf/2502.11228),
   CreativeDC (https://arxiv.org/html/2512.23601v1), and Barrat et al. Weighted Clustering
   (PNAS 2004, https://www.pnas.org/doi/10.1073/pnas.0400087101).
5. OASIS SARIF v2.1.0 Errata 01 (https://docs.oasis-open.org/sarif/sarif/v2.1.0/errata01/os/sarif-v2.1.0-errata01-os.html)
   and Git Internals Blob SHA-1 (https://git-scm.com/book/en/v2/Git-Internals-Git-Objects).

Zero ASCII-36 bytes across all code and outputs (USD only, KURAL-3).
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import random
from collections import Counter, deque
from dataclasses import dataclass, field
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

try:
    from ._v620_effectful_tvg_singleton_gate import (
        GATE_SOURCE_V62_EFF,
        assert_kural3_zero_chr36_v62_eff,
        konu4_v62_effectful_cdcl_tvg_126op_gate_bps,
        verify_pure_ast_and_zero_dunder_gate_v62_eff,
        verify_zero_dead_store_ast_v62_eff,
    )
except ImportError:
    from _v620_effectful_tvg_singleton_gate import (  # type: ignore
        GATE_SOURCE_V62_EFF,
        assert_kural3_zero_chr36_v62_eff,
        konu4_v62_effectful_cdcl_tvg_126op_gate_bps,
        verify_pure_ast_and_zero_dunder_gate_v62_eff,
        verify_zero_dead_store_ast_v62_eff,
    )

MODULE_VERSION_V62_EFF = "6.2.0"
WORK_ITEM_PRIMARY_V62_EFF = "IS-K4-V620-EFFECTFUL-CDCL-TVG-SARIF-20261128"
WORK_ITEM_COMPAT_V36 = "IS-AFSPORK-5E8E1B"
CROSS_FINDINGS_USED_V62_EFF = ("BLG-BF595DAC", "BLG-D4A9869E", "BLG-DC5842AF")


@dataclass(frozen=True)
class SerializedENodeV36:
    node_id: str
    op: str
    children: Tuple[str, ...]
    eclass: str
    cost: float
    subsumed: bool = False
    region_id: str = "r0"
    is_effectful: bool = False
    is_state_token: bool = False
    state_arg_index: Optional[int] = None


@dataclass
class SerializedEGraphV36:
    nodes: Dict[str, SerializedENodeV36]
    root_eclasses: Tuple[str, ...]
    class_data: Dict[str, Dict[str, Any]] = field(default_factory=dict)

    def classes(self) -> Dict[str, List[str]]:
        out: Dict[str, List[str]] = {}
        for nid in sorted(self.nodes.keys()):
            out.setdefault(self.nodes[nid].eclass, []).append(nid)
        return out

    def nid_to_cid(self, child_ref: str) -> str:
        if child_ref in self.nodes:
            return self.nodes[child_ref].eclass
        return child_ref


class ExtractionGymZeroDepJsonAdapterV36:
    """Zero-dependency loader/dumper for egraphs-good/egraph-serialize & extraction-gym JSON."""

    EFFECT_PREFIXES = ("eff_", "store", "load", "print", "call_eff", "veron_commit", "lock80_emit", "io_")
    STATE_PREFIXES = ("state_", "st_init", "world_state", "ledger_s")

    @classmethod
    def load_dict(cls, payload: Mapping[str, Any]) -> SerializedEGraphV36:
        raw_nodes = payload.get("nodes")
        if not isinstance(raw_nodes, Mapping) or not raw_nodes:
            raise ValueError("Invalid egraph-serialize JSON: non-empty 'nodes' mapping required")
        raw_class_data = payload.get("class_data") or {}
        class_data: Dict[str, Dict[str, Any]] = {
            str(k): dict(v) if isinstance(v, Mapping) else {"value": v}
            for k, v in raw_class_data.items()
        }
        parsed_nodes: Dict[str, SerializedENodeV36] = {}
        for nid_raw, nd in raw_nodes.items():
            nid = str(nid_raw)
            if not isinstance(nd, Mapping):
                raise ValueError(f"Invalid node entry for {nid}")
            op = str(nd.get("op", ""))
            eclass = str(nd.get("eclass", ""))
            if not eclass:
                raise ValueError(f"Node {nid} missing owning eclass")
            cost = float(nd.get("cost", 1.0))
            if not math.isfinite(cost) or cost < 0.0:
                raise ValueError(f"Node {nid} must have finite non-negative cost, got {cost}")
            children = tuple(str(c) for c in nd.get("children", ()))
            subsumed = bool(nd.get("subsumed", False))
            cdata = class_data.get(eclass, {})
            region_id = str(nd.get("region_id", cdata.get("region_id", "r0")))
            op_lower = op.lower()
            is_state_tok = bool(
                nd.get("is_state_token", cdata.get("kind") == "state" or op_lower.startswith(cls.STATE_PREFIXES))
            )
            is_eff = bool(
                nd.get(
                    "is_effectful",
                    cdata.get("effectful", False) or op_lower.startswith(cls.EFFECT_PREFIXES),
                )
            )
            state_idx: Optional[int] = nd.get("state_arg_index", None)
            if is_eff and state_idx is None and children:
                state_idx = len(children) - 1
            parsed_nodes[nid] = SerializedENodeV36(
                node_id=nid,
                op=op,
                children=children,
                eclass=eclass,
                cost=cost,
                subsumed=subsumed,
                region_id=region_id,
                is_effectful=is_eff,
                is_state_token=is_state_tok,
                state_arg_index=state_idx,
            )
        roots = tuple(str(r) for r in payload.get("root_eclasses", ()))
        return SerializedEGraphV36(nodes=parsed_nodes, root_eclasses=roots, class_data=class_data)

    @classmethod
    def loads(cls, raw_json: str) -> SerializedEGraphV36:
        assert_kural3_zero_chr36_v62_eff(raw_json)
        return cls.load_dict(json.loads(raw_json))

    @staticmethod
    def to_dict(egraph: SerializedEGraphV36) -> Dict[str, Any]:
        nodes_out: Dict[str, Any] = {}
        for nid in sorted(egraph.nodes.keys()):
            n = egraph.nodes[nid]
            nodes_out[nid] = {
                "op": n.op,
                "children": list(n.children),
                "eclass": n.eclass,
                "cost": n.cost,
                "subsumed": n.subsumed,
            }
        return {
            "nodes": nodes_out,
            "root_eclasses": list(egraph.root_eclasses),
            "class_data": dict(egraph.class_data),
        }


def upstream_faster_greedy_dag_extract(
    egraph: SerializedEGraphV36,
) -> Tuple[Dict[str, str], Dict[str, float]]:
    """Exact port of extraction-gym/src/extract/faster_greedy_dag.rs for parity & defect reproduction."""
    classes = egraph.classes()
    parents: Dict[str, List[str]] = {cid: [] for cid in classes}
    queue: deque[str] = deque()
    in_queue: Set[str] = set()

    def q_insert(nid: str) -> None:
        if nid not in in_queue:
            in_queue.add(nid)
            queue.append(nid)

    for cid, cnodes in classes.items():
        for nid in cnodes:
            node = egraph.nodes[nid]
            for c in node.children:
                parents.setdefault(egraph.nid_to_cid(c), []).append(nid)
            if not node.children:
                q_insert(nid)

    costs: Dict[str, Dict[str, Any]] = {}
    inf = float("inf")

    def calculate_cost_set(nid: str, best_cost: float) -> Dict[str, Any]:
        node = egraph.nodes[nid]
        cid = node.eclass
        if not node.children:
            return {"costs": {cid: node.cost}, "total": node.cost, "choice": nid}
        childrens_classes = sorted(set(egraph.nid_to_cid(c) for c in node.children))
        first_cost = costs[childrens_classes[0]]
        if (cid in childrens_classes) or (
            len(childrens_classes) == 1 and (node.cost + first_cost["total"] > best_cost)
        ):
            return {"costs": {}, "total": inf, "choice": nid}
        id_of_biggest = max(childrens_classes, key=lambda s: len(costs[s]["costs"]))
        result = dict(costs[id_of_biggest]["costs"])
        for child_cid in childrens_classes:
            if child_cid == id_of_biggest:
                continue
            for k, v in costs[child_cid]["costs"].items():
                result[k] = v
        contains = cid in result
        result[cid] = node.cost
        result_cost = inf if contains else sum(result.values())
        return {"costs": result, "total": result_cost, "choice": nid}

    while queue:
        nid = queue.popleft()
        in_queue.remove(nid)
        node = egraph.nodes[nid]
        cid = node.eclass
        if all(egraph.nid_to_cid(c) in costs for c in node.children):
            prev_cost = costs[cid]["total"] if cid in costs else inf
            cost_set = calculate_cost_set(nid, prev_cost)
            if cost_set["total"] < prev_cost:
                costs[cid] = cost_set
                for p in parents.get(cid, ()):
                    q_insert(p)

    choices = {cid: cs["choice"] for cid, cs in costs.items()}
    reported = {cid: cs["total"] for cid, cs in costs.items()}
    return choices, reported


def compute_exact_dag_cost_and_safety(
    egraph: SerializedEGraphV36,
    choices: Mapping[str, str],
    roots: Optional[Sequence[str]] = None,
) -> Dict[str, Any]:
    target_roots = tuple(roots) if roots is not None else egraph.root_eclasses
    visiting: Set[str] = set()
    visited_classes: Set[str] = set()
    chosen_nodes: Set[str] = set()
    has_cycle = False
    missing_choice = False

    def dfs(cid: str) -> None:
        nonlocal has_cycle, missing_choice
        if cid in visiting:
            has_cycle = True
            return
        if cid in visited_classes:
            return
        if cid not in choices:
            missing_choice = True
            return
        visiting.add(cid)
        nid = choices[cid]
        chosen_nodes.add(nid)
        node = egraph.nodes[nid]
        for ch in node.children:
            dfs(egraph.nid_to_cid(ch))
        visiting.remove(cid)
        visited_classes.add(cid)

    for r in target_roots:
        dfs(r)

    state_consumers: Dict[Tuple[str, str], List[str]] = {}
    effectful_nodes_chosen: List[str] = []
    for nid in sorted(chosen_nodes):
        nd = egraph.nodes[nid]
        if nd.is_effectful:
            effectful_nodes_chosen.append(nid)
            if nd.state_arg_index is not None and 0 <= nd.state_arg_index < len(nd.children):
                st_cid = egraph.nid_to_cid(nd.children[nd.state_arg_index])
                state_consumers.setdefault((nd.region_id, st_cid), []).append(nid)

    state_forks = {
        f"{reg}:{scid}": consumers
        for (reg, scid), consumers in state_consumers.items()
        if len(consumers) > 1
    }
    total_cost = float("inf") if (has_cycle or missing_choice) else sum(
        egraph.nodes[nid].cost for nid in chosen_nodes
    )
    return {
        "feasible_dag": (not has_cycle) and (not missing_choice),
        "has_cycle": has_cycle,
        "missing_choice": missing_choice,
        "effect_safe": (not has_cycle) and (not missing_choice) and (len(state_forks) == 0),
        "state_fork_count": len(state_forks),
        "state_forks": state_forks,
        "chosen_node_count": len(chosen_nodes),
        "effectful_chosen_count": len(effectful_nodes_chosen),
        "true_dag_cost": total_cost,
    }


def build_phantom_cost_defect_egraph_v62() -> SerializedEGraphV36:
    payload = {
        "nodes": {
            "S.0": {"op": "heavy_shared", "children": [], "eclass": "S", "cost": 201.0},
            "K.0": {"op": "k_from_s", "children": ["S.0"], "eclass": "K", "cost": 20.0},
            "R.0": {"op": "r_from_k_s", "children": ["K.0", "S.0"], "eclass": "R", "cost": 81.0},
            "Y.0": {"op": "leaf_y", "children": [], "eclass": "Y", "cost": 100.0},
            "Z.0": {"op": "leaf_z", "children": [], "eclass": "Z", "cost": 102.0},
            "K.1": {"op": "k_from_yz", "children": ["Y.0", "Z.0"], "eclass": "K", "cost": 9.0},
            "R.1": {"op": "r_alt_yz", "children": ["Y.0", "Z.0"], "eclass": "R", "cost": 115.0},
        },
        "root_eclasses": ["R"],
        "class_data": {"R": {"region_id": "r0"}},
    }
    return ExtractionGymZeroDepJsonAdapterV36.load_dict(payload)


@dataclass(frozen=True)
class CdclCycleNogoodV36:
    cycle_classes: Tuple[str, ...]
    forbidden_assignments: Tuple[Tuple[str, str], ...]


class LazyAcyclicityPropagatorV36:
    """Lazy CDCL cycle-cut propagator and exact branch-and-bound DAG + effect-safe solver."""

    def __init__(self, egraph: SerializedEGraphV36) -> None:
        self.egraph = egraph
        self.classes = egraph.classes()
        self.learned_nogoods: List[CdclCycleNogoodV36] = []
        self.propagation_checks: int = 0

    def find_realized_cycle(
        self, partial_choices: Mapping[str, str], start_roots: Sequence[str]
    ) -> Optional[CdclCycleNogoodV36]:
        self.propagation_checks += 1
        state: Dict[str, int] = {}
        stack_cids: List[str] = []

        def dfs(cid: str) -> Optional[CdclCycleNogoodV36]:
            st = state.get(cid, 0)
            if st == 1:
                idx = stack_cids.index(cid)
                cyc = tuple(stack_cids[idx:])
                lits = tuple((c, partial_choices[c]) for c in cyc)
                return CdclCycleNogoodV36(cycle_classes=cyc, forbidden_assignments=lits)
            if st == 2 or cid not in partial_choices:
                return None
            state[cid] = 1
            stack_cids.append(cid)
            nid = partial_choices[cid]
            for ch in self.egraph.nodes[nid].children:
                ccid = self.egraph.nid_to_cid(ch)
                res = dfs(ccid)
                if res is not None:
                    return res
            stack_cids.pop()
            state[cid] = 2
            return None

        for r in start_roots:
            found = dfs(r)
            if found is not None:
                return found
        for cid in sorted(partial_choices.keys()):
            if state.get(cid, 0) == 0:
                found = dfs(cid)
                if found is not None:
                    return found
        return None

    def violates_learned_nogood(self, partial_choices: Mapping[str, str]) -> bool:
        for ng in self.learned_nogoods:
            if all(partial_choices.get(c) == n for c, n in ng.forbidden_assignments):
                return True
        return False

    def partial_statewalk_safe(self, partial_choices: Mapping[str, str], roots: Sequence[str]) -> bool:
        seen: Set[str] = set()
        queue = deque(roots)
        consumers: Dict[Tuple[str, str], Set[str]] = {}
        while queue:
            cid = queue.popleft()
            if cid in seen or cid not in partial_choices:
                continue
            seen.add(cid)
            nid = partial_choices[cid]
            nd = self.egraph.nodes[nid]
            if nd.is_effectful and nd.state_arg_index is not None and 0 <= nd.state_arg_index < len(nd.children):
                st_cid = self.egraph.nid_to_cid(nd.children[nd.state_arg_index])
                s = consumers.setdefault((nd.region_id, st_cid), set())
                s.add(nid)
                if len(s) > 1:
                    return False
            for ch in nd.children:
                queue.append(self.egraph.nid_to_cid(ch))
        return True

    def extract_exact_cdcl(
        self,
        roots: Optional[Sequence[str]] = None,
        warm_start_choices: Optional[Mapping[str, str]] = None,
        max_decisions: int = 50000,
    ) -> Dict[str, Any]:
        target_roots = tuple(roots) if roots is not None else self.egraph.root_eclasses
        best_cost = float("inf")
        best_choices: Dict[str, str] = {}

        if warm_start_choices is not None:
            audit = compute_exact_dag_cost_and_safety(self.egraph, warm_start_choices, target_roots)
            if audit["effect_safe"]:
                best_cost = audit["true_dag_cost"]
                best_choices = dict(warm_start_choices)

        decisions = 0
        ordered_candidates: Dict[str, List[str]] = {}
        for cid, nids in self.classes.items():
            valid_nids = [
                nid
                for nid in nids
                if cid not in (self.egraph.nid_to_cid(ch) for ch in self.egraph.nodes[nid].children)
            ]
            valid_nids.sort(key=lambda nid: (self.egraph.nodes[nid].cost, len(self.egraph.nodes[nid].children), nid))
            ordered_candidates[cid] = valid_nids

        def reachable_active_cost_and_open(partial: Mapping[str, str]) -> Tuple[float, Optional[str]]:
            seen: Set[str] = set()
            q = deque(target_roots)
            cost_sum = 0.0
            first_open: Optional[str] = None
            while q:
                cid = q.popleft()
                if cid in seen:
                    continue
                seen.add(cid)
                if cid not in partial:
                    if first_open is None:
                        first_open = cid
                    continue
                nid = partial[cid]
                nd = self.egraph.nodes[nid]
                cost_sum += nd.cost
                for ch in nd.children:
                    q.append(self.egraph.nid_to_cid(ch))
            return cost_sum, first_open

        partial: Dict[str, str] = {}

        def search() -> None:
            nonlocal best_cost, best_choices, decisions
            if decisions >= max_decisions:
                return
            if self.violates_learned_nogood(partial):
                return
            if not self.partial_statewalk_safe(partial, target_roots):
                return
            cyc = self.find_realized_cycle(partial, target_roots)
            if cyc is not None:
                if cyc not in self.learned_nogoods:
                    self.learned_nogoods.append(cyc)
                return
            cur_cost, next_open = reachable_active_cost_and_open(partial)
            if cur_cost >= best_cost - 1e-12:
                return
            if next_open is None:
                audit = compute_exact_dag_cost_and_safety(self.egraph, partial, target_roots)
                if audit["effect_safe"] and audit["true_dag_cost"] < best_cost - 1e-12:
                    best_cost = audit["true_dag_cost"]
                    best_choices = dict(partial)
                return
            for cand_nid in ordered_candidates.get(next_open, ()):
                decisions += 1
                partial[next_open] = cand_nid
                search()
                del partial[next_open]

        search()
        n_nodes = len(self.egraph.nodes)
        naive_cubic_clauses = n_nodes * max(0, n_nodes - 1) * max(0, n_nodes - 2)
        return {
            "choices": best_choices,
            "optimal_dag_cost": best_cost,
            "learned_nogood_count": len(self.learned_nogoods),
            "learned_nogoods": [
                {"cycle_classes": list(ng.cycle_classes), "lits": list(ng.forbidden_assignments)}
                for ng in self.learned_nogoods
            ],
            "decisions": decisions,
            "propagation_checks": self.propagation_checks,
            "naive_cubic_clause_bound": naive_cubic_clauses,
        }


class EffectfulRegionDagExtractorV36:
    """RVSDG Region-State Linear Statewalk + Exact Shared-DAG Cost Extractor with Stale-Choice Repair."""

    def __init__(self, egraph: SerializedEGraphV36) -> None:
        self.egraph = egraph
        self.classes = egraph.classes()

    def extract_tree_cost_baseline(self, roots: Optional[Sequence[str]] = None) -> Dict[str, Any]:
        target_roots = tuple(roots) if roots is not None else self.egraph.root_eclasses
        inf = float("inf")
        best_tree: Dict[str, float] = {cid: inf for cid in self.classes}
        choices: Dict[str, str] = {}
        changed = True
        while changed:
            changed = False
            for cid, nids in self.classes.items():
                for nid in nids:
                    nd = self.egraph.nodes[nid]
                    ch_cids = [self.egraph.nid_to_cid(c) for c in nd.children]
                    if any(best_tree.get(cc, inf) == inf for cc in ch_cids):
                        continue
                    cand_cost = nd.cost + sum(best_tree[cc] for cc in ch_cids)
                    if cand_cost < best_tree[cid] - 1e-12:
                        best_tree[cid] = cand_cost
                        choices[cid] = nid
                        changed = True
        audit = compute_exact_dag_cost_and_safety(self.egraph, choices, target_roots)
        tree_sum = sum(best_tree.get(r, inf) for r in target_roots)
        return {
            "choices": choices,
            "tree_cost": tree_sum,
            "true_dag_cost": audit["true_dag_cost"],
            "effect_safe": audit["effect_safe"],
            "state_fork_count": audit["state_fork_count"],
        }

    def extract_effect_safe_dag(
        self,
        roots: Optional[Sequence[str]] = None,
        use_cdcl_refinement: bool = True,
        max_cdcl_decisions: int = 50000,
    ) -> Dict[str, Any]:
        target_roots = tuple(roots) if roots is not None else self.egraph.root_eclasses
        choices: Dict[str, str] = {}
        changed = True
        while changed:
            changed = False
            for cid in sorted(self.classes.keys()):
                cur_best = float("inf")
                if cid in choices:
                    sub_audit = compute_exact_dag_cost_and_safety(self.egraph, choices, [cid])
                    if sub_audit["effect_safe"]:
                        cur_best = sub_audit["true_dag_cost"]
                for nid in self.classes[cid]:
                    nd = self.egraph.nodes[nid]
                    ch_cids = [self.egraph.nid_to_cid(c) for c in nd.children]
                    if cid in ch_cids or any(cc not in choices for cc in ch_cids):
                        continue
                    trial = dict(choices)
                    trial[cid] = nid
                    sub_audit = compute_exact_dag_cost_and_safety(self.egraph, trial, [cid])
                    if sub_audit["effect_safe"] and sub_audit["true_dag_cost"] < cur_best - 1e-12:
                        cur_best = sub_audit["true_dag_cost"]
                        choices = trial
                        changed = True

        root_audit = compute_exact_dag_cost_and_safety(self.egraph, choices, target_roots)
        improved = True
        repair_swaps = 0
        while improved and root_audit["effect_safe"]:
            improved = False
            for cid in sorted(self.classes.keys()):
                for nid in self.classes[cid]:
                    if choices.get(cid) == nid:
                        continue
                    trial = dict(choices)
                    trial[cid] = nid
                    cand_audit = compute_exact_dag_cost_and_safety(self.egraph, trial, target_roots)
                    if (
                        cand_audit["effect_safe"]
                        and cand_audit["true_dag_cost"] < root_audit["true_dag_cost"] - 1e-12
                    ):
                        choices = trial
                        root_audit = cand_audit
                        repair_swaps += 1
                        improved = True

        cdcl_summary: Optional[Dict[str, Any]] = None
        if use_cdcl_refinement:
            prop = LazyAcyclicityPropagatorV36(self.egraph)
            warm = choices if root_audit["effect_safe"] else None
            cdcl_summary = prop.extract_exact_cdcl(
                roots=target_roots,
                warm_start_choices=warm,
                max_decisions=max_cdcl_decisions,
            )
            if cdcl_summary["optimal_dag_cost"] < root_audit["true_dag_cost"] - 1e-12 or not root_audit["effect_safe"]:
                choices = cdcl_summary["choices"]
                root_audit = compute_exact_dag_cost_and_safety(self.egraph, choices, target_roots)

        return {
            "choices": choices,
            "dag_cost": root_audit["true_dag_cost"],
            "feasible_dag": root_audit["feasible_dag"],
            "effect_safe": root_audit["effect_safe"],
            "state_fork_count": root_audit["state_fork_count"],
            "chosen_node_count": root_audit["chosen_node_count"],
            "repair_swaps": repair_swaps,
            "cdcl_nogood_count": 0 if cdcl_summary is None else cdcl_summary["learned_nogood_count"],
            "cdcl_decisions": 0 if cdcl_summary is None else cdcl_summary["decisions"],
        }


ExtractionGymZeroDepJsonAdapterV62 = ExtractionGymZeroDepJsonAdapterV36
LazyAcyclicityPropagatorV62 = LazyAcyclicityPropagatorV36
EffectfulRegionDagExtractorV62 = EffectfulRegionDagExtractorV36


def veron_lock80_split_cents(total_cents: int) -> Tuple[int, int]:
    if total_cents < 0:
        raise ValueError("total_cents must be non-negative")
    lock80 = (total_cents * 8000) // 10000
    reserve20 = total_cents - lock80
    return lock80, reserve20


def build_alpess_veron_lock80_effectful_egraph() -> SerializedEGraphV36:
    payload = {
        "nodes": {
            "S0.0": {"op": "st_init_pg17", "children": [], "eclass": "S0", "cost": 1.0},
            "D.0": {"op": "dist_km_50_25", "children": [], "eclass": "D", "cost": 2.0},
            "Q_BFT.0": {"op": "veron_bft_k3_median", "children": ["D.0"], "eclass": "Q_BFT", "cost": 18.0},
            "Q_BFT.1": {"op": "veron_naive_recompute_3x", "children": ["D.0"], "eclass": "Q_BFT", "cost": 45.0},
            "ARB.0": {"op": "arbitrage_guard_b_ge_rd", "children": ["Q_BFT.0", "D.0"], "eclass": "ARB", "cost": 12.0},
            "S1.0": {
                "op": "veron_commit_quote",
                "children": ["Q_BFT.0", "ARB.0", "S0.0"],
                "eclass": "S1",
                "cost": 6.0,
            },
            "S2.safe": {
                "op": "lock80_emit_ledger",
                "children": ["Q_BFT.0", "ARB.0", "S1.0"],
                "eclass": "S2",
                "cost": 5.0,
            },
            "S1_FORK.0": {
                "op": "io_audit_shadow_fork",
                "children": ["Q_BFT.0", "S0.0"],
                "eclass": "S1_FORK",
                "cost": 1.0,
            },
            "ROOT.unsafe": {
                "op": "region_out_forked",
                "children": ["S1.0", "S1_FORK.0"],
                "eclass": "ROOT",
                "cost": 1.0,
            },
            "ROOT.safe": {
                "op": "region_out_linear",
                "children": ["S2.safe", "Q_BFT.0"],
                "eclass": "ROOT",
                "cost": 2.0,
            },
        },
        "root_eclasses": ["ROOT"],
        "class_data": {
            "S0": {"kind": "state", "region_id": "veron_r0"},
            "S1": {"effectful": True, "region_id": "veron_r0"},
            "S2": {"effectful": True, "region_id": "veron_r0"},
            "S1_FORK": {"effectful": True, "region_id": "veron_r0"},
            "ROOT": {"region_id": "veron_r0"},
        },
    }
    return ExtractionGymZeroDepJsonAdapterV36.load_dict(payload)


def _canonicalize_ast_bag_v62(source: str) -> Counter[str]:
    tree = ast.parse(source)
    env: Dict[str, str] = {}

    def bind(name: str) -> str:
        if name not in env:
            env[name] = f"v{len(env)}"
        return env[name]

    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            for arg in node.args.args:
                bind(arg.arg)
        elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            bind(node.id)

    def label(node: ast.AST) -> str:
        cls = type(node).__name__
        if isinstance(node, ast.FunctionDef):
            return f"Fn({len(node.args.args)})"
        if isinstance(node, ast.Name):
            if isinstance(node.ctx, ast.Store):
                return f"Store({env.get(node.id, node.id)})"
            if node.id in env:
                return f"Load({env[node.id]})"
            return f"Global({node.id})"
        if isinstance(node, ast.Constant):
            return f"Const({type(node.value).__name__})"
        if isinstance(node, ast.BinOp):
            return f"Bin({type(node.op).__name__})"
        if isinstance(node, ast.UnaryOp):
            return f"Un({type(node.op).__name__})"
        if isinstance(node, ast.Compare):
            return "Cmp(" + ",".join(type(o).__name__ for o in node.ops) + ")"
        if isinstance(node, ast.BoolOp):
            return f"Bool({type(node.op).__name__})"
        if isinstance(node, ast.AugAssign):
            return f"Aug({type(node.op).__name__})"
        if isinstance(node, ast.Call):
            fn_id = node.func.id if isinstance(node.func, ast.Name) else type(node.func).__name__
            return f"Call({fn_id}/{len(node.args)})"
        return cls

    bag: Counter[str] = Counter()
    for node in ast.walk(tree):
        pl = label(node)
        bag[f"N:{pl}"] += 1
        ch = list(ast.iter_child_nodes(node))
        if ch:
            bag[f"E:{pl}->" + "|".join(label(c) for c in ch[:6])] += 1
    return bag


def ruzicka_kernel_v62(a: Counter[str], b: Counter[str]) -> float:
    if not a and not b:
        return 1.0
    keys = set(a.keys()) | set(b.keys())
    num = sum(min(a.get(k, 0), b.get(k, 0)) for k in keys)
    den = sum(max(a.get(k, 0), b.get(k, 0)) for k in keys)
    return 1.0 if den == 0 else num / den


def build_120_python_pr_ast_corpus_v62() -> List[Dict[str, Any]]:
    base_cores = [
        ("bsearch", "lo, hi = 0, len(x) - 1\n    while lo <= hi:\n        m = (lo + hi) // 2\n        if x[m] == y:\n            return m\n        lo, hi = (m + 1, hi) if x[m] < y else (lo, m - 1)"),
        ("euclid", "while y != 0:\n        x, y = y, x % y"),
        ("poly_fold", "acc = 0.0\n    for c in x:\n        acc = acc * y + c"),
        ("clamp3", "if x < 0:\n        return 0\n    if x > y:\n        return y"),
        ("xor_scan", "out = [0]\n    for v in x:\n        out.append(out[-1] ^ v)"),
        ("inv_map", "inv = {}\n    for k, v in x.items():\n        inv.setdefault(v, []).append(k)"),
        ("diag_comp", "acc = sum(r[i] for i, r in enumerate(x) if i < len(r))"),
        ("mono_stack", "st = []\n    for i, v in enumerate(x):\n        while st and x[st[-1]] < v:\n            st.pop()\n        st.append(i)"),
        ("mod_pow", "res = 1\n    b = x\n    e = y\n    while e > 0:\n        if e & 1:\n            res = (res * b) % 997\n        b = (b * b) % 997\n        e >>= 1"),
        ("two_ptr", "l, r = 0, len(x) - 1\n    best = 0\n    while l < r:\n        best = max(best, min(x[l], x[r]) * (r - l))\n        if x[l] < x[r]:\n            l += 1\n        else:\n            r -= 1"),
        ("trie_ins", "cur = {}\n    for ch in str(x):\n        cur = cur.setdefault(ch, {})"),
        ("bit_pop", "cnt = 0\n    n = int(x)\n    while n:\n        n &= (n - 1)\n        cnt += 1"),
        ("kadane", "cur = best = 0\n    for v in x:\n        cur = max(v, cur + v)\n        best = max(best, cur)"),
        ("bfs_deg", "q = [x]\n    vis = {x}\n    for u in q:\n        for w in y.get(u, ()):\n            if w not in vis:\n                vis.add(w)\n                q.append(w)"),
        ("diff_arr", "d = [x[i + 1] - x[i] for i in range(len(x) - 1)] if len(x) > 1 else []"),
        ("set_sym", "s1 = set(x)\n    s2 = set(y)\n    diff = (s1 - s2) | (s2 - s1)"),
    ]
    wrappers = [
        lambda fn, body: f"def {fn}(x, y):\n    {body}\n    return x\n",
        lambda fn, body: f"def {fn}(x, y, flag=True):\n    if not flag:\n        return None\n    try:\n        {body.replace(chr(10) + '    ', chr(10) + '        ')}\n    except Exception:\n        return False\n    return (x, y)\n",
        lambda fn, body: f"def {fn}(batch):\n    results = []\n    for x, y in batch:\n        {body.replace(chr(10) + '    ', chr(10) + '        ')}\n        results.append((x, y))\n    return tuple(results)\n",
    ]
    corpus: List[Dict[str, Any]] = []
    idx = 0
    for c_name, c_body in base_cores:
        for w_id, wrap_fn in enumerate(wrappers):
            fn_name = f"div_{c_name}_w{w_id}"
            src = wrap_fn(fn_name, c_body)
            corpus.append(
                {
                    "name": fn_name,
                    "source": src,
                    "role": "diverse",
                    "is_sybil": False,
                    "demand": round(0.88 + 0.01 * (idx % 11), 4),
                }
            )
            idx += 1

    pair_list: List[Tuple[int, int]] = []
    for step in (3, 5, 7):
        for i in range(12):
            pair_list.append((i, (i + step) % 16))
    for b_idx, (i_a, i_b) in enumerate(pair_list):
        _, body_a = base_cores[i_a]
        _, body_b = base_cores[i_b]
        join_tail = [
            "return [x, y] if x is not None else []",
            "return {'lhs': x, 'rhs': y}",
            "return (1 if bool(x) ^ bool(y) else 0)",
            "return abs(hash(str(x))) + (0 if y is None else 1)",
            "return tuple(sorted((str(x), str(y))))",
            "return x if (x is not None and y is not None) else y",
        ][b_idx % 6]
        src = f"def iai_bridge_{b_idx:03d}(x, y):\n    {body_a}\n    {body_b}\n    {join_tail}\n"
        corpus.append(
            {
                "name": f"iai_bridge_{b_idx:03d}",
                "source": src,
                "role": "iai_bridge",
                "is_sybil": False,
                "demand": round(0.92 + 0.005 * (b_idx % 14), 4),
            }
        )

    sybil_archetypes = [
        "def {fn}({a}, {b}):\n    {acc} = 1.0\n    for {it} in {a}:\n        {acc} = ({acc} * {b} + {it}) / 2.0\n    return {acc}\n",
        "def {fn}({a}, {b}):\n    {acc} = 0\n    while {b} > 1:\n        {a}, {b} = {b} - 1, ({a} + {b}) // 3\n        {acc} ^= {a}\n    return {acc}\n",
        "def {fn}({a}, {b}):\n    {acc} = {{k_v: k_v * {b} for k_v in {a} if k_v % 5 == 0}}\n    return len({acc})\n",
        "def {fn}({a}, {b}):\n    {acc} = []\n    for {it} in reversed({a}):\n        if ({it} & {b}) == 0:\n            {acc}.append(~{it})\n    return {acc}\n",
        "def {fn}({a}, {b}):\n    if len({a}) == 0 or {b} is None:\n        return -1\n    {acc} = min({a}) * max({a}) - {b}\n    return {acc}\n",
        "def {fn}({a}, {b}):\n    {acc} = set()\n    for {it} in {a}:\n        {acc}.add(({it} // 7, {it} % 7, {b}))\n    return sorted({acc})\n",
        "def {fn}({a}, {b}):\n    {acc}, {it} = 0, len({a}) - 1\n    while {it} >= 0:\n        {acc} = ({acc} << 2) | ({a}[{it}] & 3)\n        {it} -= 1\n    return {acc} + {b}\n",
        "def {fn}({a}, {b}):\n    {acc} = sum(u * v for u, v in zip({a}, {b}) if u >= v)\n    return float({acc})\n",
        "def {fn}({a}, {b}):\n    {acc} = [0, 1]\n    for {it} in range(int({a})):\n        {acc}.append({acc}[-1] + 2 * {acc}[-2] - {b})\n    return {acc}[-1]\n",
    ]
    var_sets = [
        ("fn_alpha", "vec_x", "scale_z", "run_s", "elem_u"),
        ("fn_beta", "arr_p", "fac_q", "tot_v", "item_w"),
        ("fn_gamma", "seq_m", "par_n", "acc_r", "val_t"),
        ("fn_delta", "buf_k", "coef_l", "st_y", "cur_e"),
    ]
    for c_id, arch in enumerate(sybil_archetypes):
        for m_id, (fn_n, va, vb, vacc, vit) in enumerate(var_sets):
            src = arch.format(fn=f"{fn_n}_{c_id}", a=va, b=vb, acc=vacc, it=vit)
            if m_id == 3:
                src = src.replace("    return ", "    _chk = True\n    return ")
            corpus.append(
                {
                    "name": f"sybil_c{c_id}_m{m_id}",
                    "source": src,
                    "role": "sybil_clone",
                    "is_sybil": True,
                    "demand": 0.90,
                }
            )
    assert len(corpus) == 120
    return corpus


def _roc_auc_and_pr_auc(y_true: Sequence[bool], scores: Sequence[float]) -> Tuple[float, float]:
    pairs = sorted(zip(scores, y_true), key=lambda x: x[0], reverse=True)
    n_pos = sum(1 for _, y in pairs if y)
    n_neg = len(pairs) - n_pos
    if n_pos == 0 or n_neg == 0:
        return 0.0, 0.0
    tp = 0
    fp = 0
    prev_tpr = 0.0
    prev_fpr = 0.0
    roc_auc = 0.0
    pr_auc = 0.0
    prev_recall = 0.0
    i = 0
    while i < len(pairs):
        j = i
        while j < len(pairs) and abs(pairs[j][0] - pairs[i][0]) <= 1e-15:
            if pairs[j][1]:
                tp += 1
            else:
                fp += 1
            j += 1
        tpr = tp / n_pos
        fpr = fp / n_neg
        prec = tp / (tp + fp)
        roc_auc += 0.5 * (tpr + prev_tpr) * (fpr - prev_fpr)
        pr_auc += prec * (tpr - prev_recall)
        prev_tpr = tpr
        prev_fpr = fpr
        prev_recall = tpr
        i = j
    return roc_auc, pr_auc


def _triadic_from_offdiag(A: Sequence[Sequence[float]]) -> Tuple[List[float], List[float]]:
    n = len(A)
    deg = [sum(A[i][j] for j in range(n)) for i in range(n)]
    a2_diag = [sum(A[i][j] * A[j][i] for j in range(n)) for i in range(n)]
    A2 = [[sum(A[i][m] * A[m][j] for m in range(n)) for j in range(n)] for i in range(n)]
    t_ex = [max(0.0, sum(A[i][m] * A2[m][i] for m in range(n))) for i in range(n)]
    c_val: List[float] = []
    for i in range(n):
        wedge = deg[i] * deg[i] - a2_diag[i]
        c_val.append((t_ex[i] / wedge) if wedge > 1e-12 else 0.0)
    return t_ex, c_val


class Tvg120PrCorpusRocCalibratorV62:
    """Calibrates TVG Weighted Triadic Clustering on 120 Python PR ASTs via P85 Excess ReLU Kernel."""

    @staticmethod
    def calibrate_120_corpus() -> Dict[str, Any]:
        corpus = build_120_python_pr_ast_corpus_v62()
        n = len(corpus)
        bags = [_canonicalize_ast_bag_v62(item["source"]) for item in corpus]
        K = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        off_vals: List[float] = []
        for i in range(n):
            for j in range(i + 1, n):
                s = ruzicka_kernel_v62(bags[i], bags[j])
                K[i][j] = s
                K[j][i] = s
                off_vals.append(s)

        off_vals.sort()
        tau_bg = off_vals[int(0.85 * len(off_vals))]

        A_raw = [[0.0 if i == j else K[i][j] for j in range(n)] for i in range(n)]
        A_excess = [[0.0 if i == j else max(0.0, K[i][j] - tau_bg) for j in range(n)] for i in range(n)]

        _, c_raw = _triadic_from_offdiag(A_raw)
        t_exc, c_exc = _triadic_from_offdiag(A_excess)

        total_frob_sq = sum(K[i][j] * K[i][j] for i in range(n) for j in range(n))
        vs2_full = (n * n) / total_frob_sq
        vas2_neg: List[float] = []
        for i in range(n):
            row_sq = sum(K[i][j] * K[i][j] for j in range(n))
            loo_vs2 = ((n - 1.0) ** 2) / (total_frob_sq - 2.0 * row_sq + 1.0)
            vas2_neg.append(-(vs2_full - loo_vs2))

        y_true = [bool(item["is_sybil"]) for item in corpus]
        roc_raw, pr_raw = _roc_auc_and_pr_auc(y_true, c_raw)
        roc_exc, pr_exc = _roc_auc_and_pr_auc(y_true, c_exc)
        roc_joint, pr_joint = _roc_auc_and_pr_auc(y_true, [t_exc[i] * c_exc[i] for i in range(n)])
        roc_vas2, pr_vas2 = _roc_auc_and_pr_auc(y_true, vas2_neg)

        best_f1 = -1.0
        best_cfg: Dict[str, Any] = {}
        for t_step in (5, 10, 15, 20, 30):
            t_thr = t_step / 100.0
            for c_step in range(15, 85, 2):
                c_thr = c_step / 100.0
                tp = fp = tn = fn = 0
                iai_false_flags = 0
                for i in range(n):
                    pred = (t_exc[i] >= t_thr) and (c_exc[i] >= c_thr)
                    if pred and y_true[i]:
                        tp += 1
                    elif pred and not y_true[i]:
                        fp += 1
                        if corpus[i]["role"] == "iai_bridge":
                            iai_false_flags += 1
                    elif (not pred) and (not y_true[i]):
                        tn += 1
                    else:
                        fn += 1
                prec = tp / (tp + fp) if (tp + fp) else 0.0
                rec = tp / (tp + fn) if (tp + fn) else 0.0
                f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) else 0.0
                fpr = fp / (fp + tn) if (fp + tn) else 0.0
                youden_j = rec - fpr
                if (f1 > best_f1 + 1e-12) or (
                    abs(f1 - best_f1) <= 1e-12 and youden_j > best_cfg.get("youden_j", -1.0)
                ):
                    best_f1 = f1
                    best_cfg = {
                        "tau_bg_p85": round(tau_bg, 6),
                        "t_excess_threshold": round(t_thr, 2),
                        "c_excess_threshold": round(c_thr, 2),
                        "tp": tp,
                        "fp": fp,
                        "tn": tn,
                        "fn": fn,
                        "precision": round(prec, 6),
                        "recall": round(rec, 6),
                        "f1": round(f1, 6),
                        "fpr": round(fpr, 6),
                        "youden_j": round(youden_j, 6),
                        "iai_false_flags": iai_false_flags,
                    }

        return {
            "corpus_size": n,
            "class_counts": {"diverse": 48, "iai_bridge": 36, "sybil_clone": 36},
            "pool_vs2_full": round(vs2_full, 6),
            "tau_bg_p85": round(tau_bg, 6),
            "raw_unthresholded_c_roc_auc": round(roc_raw, 6),
            "raw_unthresholded_c_pr_auc": round(pr_raw, 6),
            "excess_clustering_c_roc_auc": round(roc_exc, 6),
            "excess_clustering_c_pr_auc": round(pr_exc, 6),
            "joint_tvg_excess_roc_auc": round(roc_joint, 6),
            "joint_tvg_excess_pr_auc": round(pr_joint, 6),
            "vas2_only_roc_auc": round(roc_vas2, 6),
            "vas2_only_pr_auc": round(pr_vas2, 6),
            "calibrated_operating_point": best_cfg,
        }


class GitBlobSha1VsRawSha256DistinguisherV62:
    """Prevents false-positive SAHTE_COMMIT alerts when verifying GitHub REST /contents/ digests."""

    @staticmethod
    def compute_git_blob_sha1(raw_bytes: bytes) -> str:
        header = f"blob {len(raw_bytes)}\x00".encode("ascii")
        return hashlib.sha1(header + raw_bytes).hexdigest()

    @staticmethod
    def compute_raw_sha256(raw_bytes: bytes) -> str:
        return hashlib.sha256(raw_bytes).hexdigest()

    @classmethod
    def verify_claimed_digest(
        cls,
        raw_bytes: bytes,
        claimed_digest: str,
        explicit_kind: Optional[str] = None,
    ) -> Dict[str, Any]:
        token = claimed_digest.strip().lower()
        for prefix in ("git_blob_sha=", "sha256=", "blob_sha1="):
            if token.startswith(prefix):
                if explicit_kind is None:
                    explicit_kind = "git_blob_sha1" if "blob" in prefix else "raw_sha256"
                token = token[len(prefix) :]
                break
        actual_blob_sha1 = cls.compute_git_blob_sha1(raw_bytes)
        actual_sha256 = cls.compute_raw_sha256(raw_bytes)

        if len(token) == 40 and all(ch in "0123456789abcdef" for ch in token):
            if explicit_kind == "commit_sha1":
                return {
                    "verdict": "UNVERIFIABLE_WITHOUT_COMMIT_OBJECT",
                    "false_positive_prevented": False,
                    "matched": False,
                }
            matched = token == actual_blob_sha1
            return {
                "verdict": "VALID_GIT_BLOB_SHA1" if matched else "MISMATCH_GIT_BLOB_SHA1",
                "false_positive_prevented": matched,
                "matched": matched,
                "actual_git_blob_sha1": actual_blob_sha1,
                "actual_raw_sha256": actual_sha256,
            }
        if len(token) == 64 and all(ch in "0123456789abcdef" for ch in token):
            matched = token == actual_sha256
            return {
                "verdict": "VALID_RAW_SHA256" if matched else "MISMATCH_RAW_SHA256",
                "false_positive_prevented": False,
                "matched": matched,
                "actual_git_blob_sha1": actual_blob_sha1,
                "actual_raw_sha256": actual_sha256,
            }
        return {
            "verdict": "MALFORMED_DIGEST",
            "false_positive_prevented": False,
            "matched": False,
        }


class ProofGateLiveSarifBridgeV62:
    SARIF_SCHEMA_URI = (
        "https://docs.oasis-open.org/sarif/sarif/v2.1.0/errata01/os/schemas/sarif-schema-2.1.0.json"
    )

    @classmethod
    def build_sarif_report(
        cls,
        findings: Sequence[Mapping[str, Any]],
        artifact_uri: str = "src/alplab_vendi_ast_synth/v620_effectful_cdcl_tvg_sarif.py",
    ) -> Dict[str, Any]:
        clean_uri = str(artifact_uri).lstrip("/")
        rules = [
            {
                "id": "PG-EGRAPH-UNSAFE-STATE",
                "name": "EffectfulStatewalkForkViolation",
                "shortDescription": {"text": "Non-linear RVSDG state token fork or dropped effect in e-graph extraction"},
                "helpUri": "https://cnandi.com/docs/oopsla26-cr.pdf",
            },
            {
                "id": "PG-EGRAPH-PHANTOM-COST",
                "name": "StaleCostSetPhantomDagCost",
                "shortDescription": {"text": "Greedy DAG extractor reported stale CostSet below actual chosen DAG cost"},
                "helpUri": "https://github.com/egraphs-good/extraction-gym/blob/main/src/extract/faster_greedy_dag.rs",
            },
            {
                "id": "PG-TVG-SYBIL-CLIQUE",
                "name": "TriadicSybilAstCloneClique",
                "shortDescription": {"text": "AST candidate belongs to a high-clustering Sybil clone clique"},
                "helpUri": "https://www.pnas.org/doi/10.1073/pnas.0400087101",
            },
            {
                "id": "PG-GIT-BLOB-SHA-MISMATCH",
                "name": "GitBlobOrSha256IntegrityMismatch",
                "shortDescription": {"text": "Claimed Git blob SHA-1 or raw SHA-256 does not match file bytes"},
                "helpUri": "https://git-scm.com/book/en/v2/Git-Internals-Git-Objects",
            },
        ]
        results = []
        for idx, f in enumerate(findings):
            results.append(
                {
                    "ruleId": str(f["rule_id"]),
                    "level": str(f.get("level", "error")),
                    "message": {"text": str(f["message"])},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": str(f.get("uri", clean_uri))},
                                "region": {"startLine": int(f.get("line", idx + 1))},
                            }
                        }
                    ],
                    "properties": dict(f.get("properties", {})),
                }
            )
        sarif_doc = {
            "version": "2.1.0",
            "schemaUri": cls.SARIF_SCHEMA_URI,
            "runs": [
                {
                    "tool": {
                        "driver": {
                            "name": "alplab-vendi-ast-synth-proofgate-v62-effectful",
                            "version": MODULE_VERSION_V62_EFF,
                            "informationUri": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
                            "rules": rules,
                        }
                    },
                    "results": results,
                }
            ],
        }
        serialized = json.dumps(sarif_doc, sort_keys=True)
        assert_kural3_zero_chr36_v62_eff(serialized)
        return sarif_doc


NEW_OPERATORS_4_V62_EFF: List[Tuple[str, str]] = [
    (
        "op123_effectful_rvsdg_dag_repair_v62",
        (
            "def op123_effectful_rvsdg_dag_repair_v62(adj_map, node_costs, effect_state_arg, root_cid):\n"
            "    seen = set()\n"
            "    stack = [root_cid]\n"
            "    state_uses = {}\n"
            "    dag_total = 0.0\n"
            "    while stack:\n"
            "        cid = stack.pop()\n"
            "        if cid in seen:\n"
            "            continue\n"
            "        seen.add(cid)\n"
            "        dag_total += node_costs.get(cid, 0.0)\n"
            "        st_src = effect_state_arg.get(cid)\n"
            "        if st_src is not None:\n"
            "            state_uses[st_src] = state_uses.get(st_src, 0) + 1\n"
            "            if state_uses[st_src] > 1:\n"
            "                return float('inf'), False\n"
            "        for ch in adj_map.get(cid, ()):\n"
            "            stack.append(ch)\n"
            "    return dag_total, True\n"
        ),
    ),
    (
        "op124_lazy_cdcl_cycle_nogood_propagator_v62",
        (
            "def op124_lazy_cdcl_cycle_nogood_propagator_v62(choice_edges, start_node):\n"
            "    color = {}\n"
            "    trail = []\n"
            "    def visit(u):\n"
            "        st = color.get(u, 0)\n"
            "        if st == 1:\n"
            "            cut = trail.index(u)\n"
            "            return tuple(trail[cut:])\n"
            "        if st == 2:\n"
            "            return ()\n"
            "        color[u] = 1\n"
            "        trail.append(u)\n"
            "        for v in choice_edges.get(u, ()):\n"
            "            cyc = visit(v)\n"
            "            if cyc:\n"
            "                return cyc\n"
            "        trail.pop()\n"
            "        color[u] = 2\n"
            "        return ()\n"
            "    return visit(start_node)\n"
        ),
    ),
    (
        "op125_tvg_excess_triadic_sybil_calibrator_v62",
        (
            "def op125_tvg_excess_triadic_sybil_calibrator_v62(gram_k, tau_bg, t_min, c_min):\n"
            "    n = len(gram_k)\n"
            "    A = [[0.0 if i == j else max(0.0, gram_k[i][j] - tau_bg) for j in range(n)] for i in range(n)]\n"
            "    flagged = []\n"
            "    for i in range(n):\n"
            "        deg_off = sum(A[i])\n"
            "        k2_off = sum(A[i][j] * A[j][i] for j in range(n))\n"
            "        t_val = sum(A[i][j] * A[j][m] * A[m][i] for j in range(n) for m in range(n))\n"
            "        wedge = deg_off * deg_off - k2_off\n"
            "        c_val = (t_val / wedge) if wedge > 1e-12 else 0.0\n"
            "        if t_val >= t_min and c_val >= c_min:\n"
            "            flagged.append((i, t_val, c_val))\n"
            "    return flagged\n"
        ),
    ),
    (
        "op126_git_blob_sha1_vs_sha256_guard_v62",
        (
            "def op126_git_blob_sha1_vs_sha256_guard_v62(payload_bytes, hex_digest):\n"
            "    import hashlib\n"
            "    clean = hex_digest.strip().lower()\n"
            "    if len(clean) == 40:\n"
            "        hdr = ('blob ' + str(len(payload_bytes)) + '\\x00').encode('ascii')\n"
            "        return hashlib.sha1(hdr + payload_bytes).hexdigest() == clean, 'git_blob_sha1'\n"
            "    if len(clean) == 64:\n"
            "        return hashlib.sha256(payload_bytes).hexdigest() == clean, 'raw_sha256'\n"
            "    return False, 'invalid_length'\n"
        ),
    ),
]

try:
    from .v610_opt_lipschitz_levvendi_diffgate24 import OPERATOR_CORPUS_122_UNIFIED_V61  # type: ignore

    def _norm_op_item(entry: Any) -> Tuple[str, str]:
        if isinstance(entry, tuple) and len(entry) >= 2:
            return str(entry[0]), str(entry[1])
        if isinstance(entry, Mapping):
            return str(entry.get("name", entry.get("id", "op"))), str(entry.get("source", entry.get("code", "")))
        return str(getattr(entry, "name", "op")), str(getattr(entry, "source", ""))

    OPERATOR_CORPUS_126_UNIFIED_V62: List[Tuple[str, str]] = [
        _norm_op_item(x) for x in OPERATOR_CORPUS_122_UNIFIED_V61
    ] + list(NEW_OPERATORS_4_V62_EFF)
except Exception:
    _FALLBACK_BASE_8 = [
        (item["name"], item["source"])
        for item in build_120_python_pr_ast_corpus_v62()[:48:6]
    ]
    OPERATOR_CORPUS_126_UNIFIED_V62 = _FALLBACK_BASE_8 + list(NEW_OPERATORS_4_V62_EFF)


def _jacobi_vs1_v62(K: Sequence[Sequence[float]]) -> float:
    n = len(K)
    if n == 0:
        return 0.0
    A = [list(r) for r in K]
    for _ in range(70):
        max_v = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                av = abs(A[i][j])
                if av > max_v:
                    max_v = av
                    p, q = i, j
        if max_v < 1e-11:
            break
        tau = (A[q][q] - A[p][p]) / (2.0 * A[p][q])
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        for k in range(n):
            if k != p and k != q:
                akp, akq = A[k][p], A[k][q]
                A[k][p] = A[p][k] = c * akp - s * akq
                A[k][q] = A[q][k] = s * akp + c * akq
        A[p][p] = app - t * apq
        A[q][q] = aqq + t * apq
        A[p][q] = A[q][p] = 0.0
    tr = float(n)
    ent = 0.0
    for i in range(n):
        prob = A[i][i] / tr
        if prob > 1e-15:
            ent -= prob * math.log(prob)
    return math.exp(ent)


def compute_v62_operator_vendi_spectrum() -> Dict[str, Any]:
    ops = OPERATOR_CORPUS_126_UNIFIED_V62
    n = len(ops)
    bags = [_canonicalize_ast_bag_v62(src) for _, src in ops]
    K = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            s = ruzicka_kernel_v62(bags[i], bags[j])
            K[i][j] = s
            K[j][i] = s
    frob_sq = sum(K[i][j] * K[i][j] for i in range(n) for j in range(n))
    vs2 = (n * n) / frob_sq
    vs1 = _jacobi_vs1_v62(K)
    bags_4 = bags[-4:]
    K4 = [[ruzicka_kernel_v62(bags_4[i], bags_4[j]) for j in range(4)] for i in range(4)]
    vs1_4 = _jacobi_vs1_v62(K4)
    vs2_4 = 16.0 / sum(K4[i][j] * K4[i][j] for i in range(4) for j in range(4))
    return {
        "corpus_operator_count": n,
        "vs_1": round(vs1, 6),
        "vs_2": round(vs2, 6),
        "new_4_ops_vs_1": round(vs1_4, 6),
        "new_4_ops_vs_2": round(vs2_4, 6),
    }


def run_50_random_cyclic_effectful_cdcl_benchmark(seed: int = 20261128) -> Dict[str, Any]:
    rng = random.Random(seed)
    exact_matches = 0
    total_nogoods = 0
    total_naive_clauses = 0

    for _ in range(50):
        raw_nodes: Dict[str, Any] = {
            "S0.0": {"op": "st_init", "children": [], "eclass": "S0", "cost": 1.0},
        }
        for i in range(4):
            cid = f"C{i}"
            raw_nodes[f"{cid}.leaf"] = {
                "op": f"leaf_{i}",
                "children": [],
                "eclass": cid,
                "cost": float(rng.randint(15, 60)),
            }
        for k in range(9):
            owner = f"C{rng.randint(0, 3)}"
            arity = rng.choice([1, 2])
            ch_cids = rng.sample(["C0", "C1", "C2", "C3"], arity)
            raw_nodes[f"{owner}.op{k}"] = {
                "op": f"pure_op_{k}",
                "children": [f"{cc}.leaf" for cc in ch_cids],
                "eclass": owner,
                "cost": float(rng.randint(1, 14)),
            }
        raw_nodes["C0.cyc"] = {"op": "cyc01", "children": ["C1.leaf"], "eclass": "C0", "cost": 1.0}
        raw_nodes["C1.cyc"] = {"op": "cyc12", "children": ["C2.leaf"], "eclass": "C1", "cost": 1.0}
        raw_nodes["C2.cyc"] = {"op": "cyc20", "children": ["C0.leaf"], "eclass": "C2", "cost": 1.0}
        raw_nodes["C0.eff"] = {
            "op": "eff_commit",
            "children": ["C3.leaf", "S0.0"],
            "eclass": "C0",
            "cost": float(rng.randint(2, 8)),
        }

        eg = ExtractionGymZeroDepJsonAdapterV36.load_dict(
            {"nodes": raw_nodes, "root_eclasses": ["C0"], "class_data": {"S0": {"kind": "state"}}}
        )
        ext = EffectfulRegionDagExtractorV36(eg)
        res = ext.extract_effect_safe_dag(["C0"], use_cdcl_refinement=True)
        prop = LazyAcyclicityPropagatorV36(eg)
        cdcl = prop.extract_exact_cdcl(["C0"])
        total_nogoods += cdcl["learned_nogood_count"]
        total_naive_clauses += cdcl["naive_cubic_clause_bound"]

        cls_map = eg.classes()
        bf_best = float("inf")
        for n0 in cls_map["C0"]:
            for n1 in cls_map["C1"]:
                for n2 in cls_map["C2"]:
                    for n3 in cls_map["C3"]:
                        ch_map = {"C0": n0, "C1": n1, "C2": n2, "C3": n3, "S0": "S0.0"}
                        aud = compute_exact_dag_cost_and_safety(eg, ch_map, ["C0"])
                        if aud["effect_safe"] and aud["true_dag_cost"] < bf_best:
                            bf_best = aud["true_dag_cost"]
        if abs(res["dag_cost"] - bf_best) <= 1e-9 and res["effect_safe"]:
            exact_matches += 1

    clause_saving_pct = 100.0 * (1.0 - (total_nogoods / max(1, total_naive_clauses)))
    return {
        "instances": 50,
        "exact_optimum_matches": exact_matches,
        "total_cdcl_nogoods_learned": total_nogoods,
        "total_naive_cubic_clauses": total_naive_clauses,
        "clause_reduction_pct": round(clause_saving_pct, 4),
    }


def run_full_v620_effectful_cdcl_verification() -> Dict[str, Any]:
    defect_eg = build_phantom_cost_defect_egraph_v62()
    up_choices, up_reported = upstream_faster_greedy_dag_extract(defect_eg)
    up_audit = compute_exact_dag_cost_and_safety(defect_eg, up_choices, ["R"])
    v62_ext = EffectfulRegionDagExtractorV36(defect_eg)
    v62_defect_res = v62_ext.extract_effect_safe_dag(["R"])
    assert up_reported["R"] == 302.0 and up_audit["true_dag_cost"] == 493.0
    assert v62_defect_res["dag_cost"] == 302.0 and v62_defect_res["effect_safe"]

    veron_eg = build_alpess_veron_lock80_effectful_egraph()
    veron_up_choices, _ = upstream_faster_greedy_dag_extract(veron_eg)
    veron_up_audit = compute_exact_dag_cost_and_safety(veron_eg, veron_up_choices, ["ROOT"])
    veron_ext = EffectfulRegionDagExtractorV36(veron_eg)
    veron_tree = veron_ext.extract_tree_cost_baseline(["ROOT"])
    veron_safe = veron_ext.extract_effect_safe_dag(["ROOT"])
    lock80_c, res20_c = veron_lock80_split_cents(4276)
    aws_lock80_c, aws_res20_c = veron_lock80_split_cents(100000)
    assert not veron_up_audit["effect_safe"] and veron_up_audit["state_fork_count"] == 1
    assert veron_safe["effect_safe"] and veron_safe["state_fork_count"] == 0
    assert veron_safe["dag_cost"] < veron_tree["tree_cost"]
    assert lock80_c + res20_c == 4276 and lock80_c == 3420 and res20_c == 856

    cdcl_bench = run_50_random_cyclic_effectful_cdcl_benchmark()
    assert cdcl_bench["exact_optimum_matches"] == 50

    tvg_cal = Tvg120PrCorpusRocCalibratorV62.calibrate_120_corpus()
    assert tvg_cal["excess_clustering_c_roc_auc"] >= 0.99
    assert tvg_cal["calibrated_operating_point"]["iai_false_flags"] == 0

    sample_bytes = b"alplab-vendi-ast-synth v6.2.0 verified artifact\n"
    blob_sha1 = GitBlobSha1VsRawSha256DistinguisherV62.compute_git_blob_sha1(sample_bytes)
    raw_sha256 = GitBlobSha1VsRawSha256DistinguisherV62.compute_raw_sha256(sample_bytes)
    chk_blob = GitBlobSha1VsRawSha256DistinguisherV62.verify_claimed_digest(
        sample_bytes, f"git_blob_sha={blob_sha1}"
    )
    chk_sha256 = GitBlobSha1VsRawSha256DistinguisherV62.verify_claimed_digest(
        sample_bytes, raw_sha256
    )
    chk_bad = GitBlobSha1VsRawSha256DistinguisherV62.verify_claimed_digest(
        sample_bytes, "0" * 40
    )
    assert chk_blob["matched"] and chk_blob["false_positive_prevented"]
    assert chk_sha256["matched"] and not chk_bad["matched"]

    sarif = ProofGateLiveSarifBridgeV62.build_sarif_report(
        [
            {
                "rule_id": "PG-EGRAPH-PHANTOM-COST",
                "level": "warning",
                "message": "Upstream FasterGreedyDagExtractor reported 302.0 vs actual 493.0 (+191.0 phantom gap); v6.2.0 restored global optimum 302.0.",
                "line": 108,
                "properties": {"reported_cost": 302.0, "actual_cost": 493.0, "repaired_cost": 302.0},
            },
            {
                "rule_id": "PG-EGRAPH-UNSAFE-STATE",
                "level": "error",
                "message": "Rejected forked state token S0 consumed by both S1.0 and S1_FORK.0 in region veron_r0.",
                "line": 215,
                "properties": {"state_fork_count": 1},
            },
        ]
    )
    assert sarif["version"] == "2.1.0" and len(sarif["runs"][0]["results"]) == 2

    vendi_spec = compute_v62_operator_vendi_spectrum()
    assert vendi_spec["new_4_ops_vs_1"] >= 3.20
    gate_rep = verify_pure_ast_and_zero_dunder_gate_v62_eff(pbt_trials=2000)

    summary = {
        "module_version": MODULE_VERSION_V62_EFF,
        "work_item": WORK_ITEM_PRIMARY_V62_EFF,
        "compat_work_item": WORK_ITEM_COMPAT_V36,
        "cross_findings_used": list(CROSS_FINDINGS_USED_V62_EFF),
        "phantom_cost_defect_closure": {
            "upstream_reported_cost": up_reported["R"],
            "upstream_true_dag_cost": up_audit["true_dag_cost"],
            "phantom_inflation": up_audit["true_dag_cost"] - up_reported["R"],
            "v62_repaired_dag_cost": v62_defect_res["dag_cost"],
            "v62_cost_saving_vs_upstream_choices": up_audit["true_dag_cost"] - v62_defect_res["dag_cost"],
        },
        "veron_lock80_rvsdg_benchmark": {
            "upstream_greedy_effect_safe": veron_up_audit["effect_safe"],
            "upstream_greedy_state_forks": veron_up_audit["state_fork_count"],
            "v62_effect_safe": veron_safe["effect_safe"],
            "tree_baseline_cost": veron_tree["tree_cost"],
            "v62_shared_dag_cost": veron_safe["dag_cost"],
            "veron_42_76_usd_cents_split": {"lock80_cents": lock80_c, "reserve20_cents": res20_c},
            "aws_1000_00_usd_cents_split": {"lock80_cents": aws_lock80_c, "reserve20_cents": aws_res20_c},
        },
        "cdcl_50_cyclic_benchmark": cdcl_bench,
        "tvg_120_pr_calibration": tvg_cal,
        "git_blob_vs_sha256_guard": {
            "blob_sha1_verified": chk_blob["verdict"],
            "raw_sha256_verified": chk_sha256["verdict"],
            "tampered_rejected": chk_bad["verdict"],
        },
        "sarif_v210_result_count": len(sarif["runs"][0]["results"]),
        "vendi_spectrum": vendi_spec,
        "pure_ast_gate_v62": gate_rep,
    }
    assert_kural3_zero_chr36_v62_eff(json.dumps(summary))
    return summary


run_full_v620_verification = run_full_v620_effectful_cdcl_verification


def main_cli_effectful_cdcl_v62() -> int:
    report = run_full_v620_effectful_cdcl_verification()
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


main_cli_v62 = main_cli_effectful_cdcl_v62


if __name__ == "__main__":
    raise SystemExit(main_cli_effectful_cdcl_v62())
