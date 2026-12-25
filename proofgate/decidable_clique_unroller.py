# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate DecidableCliqueUnroller v2.0.0: SimpleGraph cliqueFinset k -> Fin^k decide AST transformer.

Detects Classical.decRel / Classical.propDecidable / open scoped Classical (PG-CLIQUE-UNROLL-01),
2^n powerset bottlenecks (cliqueFinset / Finset.powerset / CliqueFree, PG-CLIQUE-UNROLL-02),
and unsound native_decide bypasses on finite graph obligations (PG-CLIQUE-UNROLL-03)
with nested-comment & string-literal lexing (zero comment/string false positives).
Synthesizes computable Lean 4.36.0 DecAdjGraph + Nat.testBit Fin^k unrolled modules (k=3,4,5,
modular or 100% standalone --trust=0), exports SARIF v2.1.0, benchmarks bitmask DFS & universal
degree-sum unrolling on 8 extremal witnesses (including Greenwood-Gleason R(5,3)=14 n=13 and
Erdos-Laskar G_23), and computes DEADEND-K4-V1585 compliant uncentered zero-preserving Vendi
VS_2 / VS_1 (tau >= 1.0) plus Ospanov-Farnia truncated Vendi with fail-closed Non-PSD guarding.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import argparse
import hashlib
import json
import math
import pathlib
import re
import time
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple

MODULE_VERSION = "2.0.0"
RULE_CLASSICAL_DECREL = "PG-CLIQUE-UNROLL-01"
RULE_POWERSET_BOTTLENECK = "PG-CLIQUE-UNROLL-02"
RULE_NATIVE_DECIDE_BYPASS = "PG-CLIQUE-UNROLL-03"

_CLASSICAL_PATTERNS = (
    re.compile(r"\bClassical\.dec(?:Rel|Pred|Eq)?\b"),
    re.compile(r"\bClassical\.propDecidable\b"),
    re.compile(r"\bopen\s+(?:scoped\s+)?Classical\b"),
    re.compile(r"\battribute\s*\[\s*local\s+instance\s*\]\s*Classical\."),
)

_POWERSET_PATTERNS = (
    re.compile(r"\.cliqueFinset\b"),
    re.compile(r"\bSimpleGraph\.cliqueFinset\b"),
    re.compile(r"\bFinset\.powersetCard\b"),
    re.compile(r"\bFinset\.powerset\b"),
    re.compile(r"\.CliqueFree\b"),
    re.compile(r"\bSimpleGraph\.CliqueFree\b"),
)

_NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
_SIMPLEGRAPH_FIN_RE = re.compile(r"SimpleGraph\s*\(\s*Fin\s+(\d+)\s*\)", re.MULTILINE)


@dataclass(frozen=True)
class CliqueUnrollFinding:
    rule_id: str
    lineno: int
    snippet: str
    reason: str
    recommended_rewrite: str


@dataclass(frozen=True)
class CliqueAuditResult:
    verdict: str
    findings: List[CliqueUnrollFinding] = field(default_factory=list)
    detected_n: Optional[int] = None
    powerset_candidates: Optional[int] = None

    def to_dict(self) -> Dict[str, Any]:
        return {
            "verdict": self.verdict,
            "detected_n": self.detected_n,
            "powerset_candidates": self.powerset_candidates,
            "findings": [asdict(f) for f in self.findings],
        }


def strip_lean4_comments_and_strings(source: str) -> str:
    """Strip Lean 4 line comments (--), nested block comments (/- ... -/), and string/char literals.

    Preserves newline positions so line numbers remain exact.
    """
    out: List[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False
    in_char = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if (i + 1) < n else ""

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

        if in_string:
            if ch == "\\" and (i + 1) < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_char:
            if ch == "\\" and (i + 1) < n:
                out.append("  ")
                i += 2
                continue
            if ch == "'":
                in_char = False
                out.append(" ")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        if ch == "'" and (i + 2) < n:
            if source[i + 1] == "\\" and (i + 3) < n and source[i + 3] == "'":
                in_char = True
                out.append(" ")
                i += 1
                continue
            if source[i + 1] != "'" and source[i + 2] == "'":
                in_char = True
                out.append(" ")
                i += 1
                continue

        out.append(ch)
        i += 1

    return "".join(out)


def audit_lean_clique_bottlenecks(lean_source: str) -> CliqueAuditResult:
    """Detect Classical.decRel, 2^n powerset cliqueFinset bottlenecks, and native_decide bypasses."""
    clean_src = strip_lean4_comments_and_strings(lean_source)
    findings: List[CliqueUnrollFinding] = []
    all_n = [int(m.group(1)) for m in _SIMPLEGRAPH_FIN_RE.finditer(clean_src)]
    detected_n: Optional[int] = max(all_n) if all_n else None
    has_graph_or_powerset_context = bool(all_n) or any(p.search(clean_src) for p in _POWERSET_PATTERNS)

    for lineno, code in enumerate(clean_src.splitlines(), start=1):
        stripped = code.strip()
        if not stripped:
            continue
        for pat in _CLASSICAL_PATTERNS:
            if pat.search(stripped):
                findings.append(
                    CliqueUnrollFinding(
                        rule_id=RULE_CLASSICAL_DECREL,
                        lineno=lineno,
                        snippet=stripped,
                        reason="Classical decidability instance blocks kernel decide reduction.",
                        recommended_rewrite="Define computable DecAdjGraph (Fin n -> Fin n -> Bool) and close with unroll_clique_free.",
                    )
                )
                break
        for pat in _POWERSET_PATTERNS:
            if pat.search(stripped):
                findings.append(
                    CliqueUnrollFinding(
                        rule_id=RULE_POWERSET_BOTTLENECK,
                        lineno=lineno,
                        snippet=stripped,
                        reason="cliqueFinset / Finset.powerset triggers 2^n subset enumeration.",
                        recommended_rewrite="Rewrite to strictly ordered Fin^k (v_0 < ... < v_{k-1}) early-pruned unroller.",
                    )
                )
                break
        if has_graph_or_powerset_context and _NATIVE_DECIDE_RE.search(stripped):
            findings.append(
                CliqueUnrollFinding(
                    rule_id=RULE_NATIVE_DECIDE_BYPASS,
                    lineno=lineno,
                    snippet=stripped,
                    reason="native_decide bypasses Lean --trust=0 kernel reduction on finite graph goal.",
                    recommended_rewrite="Use kernel-verified decide over unrolled DecAdjGraph with Nat.testBit.",
                )
            )

    powerset_candidates = (1 << detected_n) if (detected_n is not None and detected_n <= 60) else None
    verdict = "ACCEPT" if not findings else "REWRITE_RECOMMENDED"
    return CliqueAuditResult(
        verdict=verdict,
        findings=findings,
        detected_n=detected_n,
        powerset_candidates=powerset_candidates,
    )


def export_clique_unroller_sarif_v210(
    result: CliqueAuditResult,
    artifact_uri: str = "Formal.lean",
) -> Dict[str, Any]:
    """Export CliqueAuditResult to OASIS SARIF v2.1.0 format."""
    safe_uri = artifact_uri.replace("\\", "/").lstrip("/")
    if not safe_uri or ".." in safe_uri.split("/") or chr(36) in safe_uri:
        raise ValueError("artifact_uri must be a safe relative path without traversal or forbidden symbols.")
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-DecidableCliqueUnroller",
                        "version": MODULE_VERSION,
                        "rules": [
                            {
                                "id": RULE_CLASSICAL_DECREL,
                                "shortDescription": {"text": "Classical.decRel blocks kernel decide reduction"},
                            },
                            {
                                "id": RULE_POWERSET_BOTTLENECK,
                                "shortDescription": {"text": "SimpleGraph.cliqueFinset / Finset.powerset 2^n blowup"},
                            },
                            {
                                "id": RULE_NATIVE_DECIDE_BYPASS,
                                "shortDescription": {"text": "native_decide bypasses --trust=0 kernel verification"},
                            },
                        ],
                    }
                },
                "results": [
                    {
                        "ruleId": f.rule_id,
                        "level": "warning",
                        "message": {"text": f"{f.reason} Rewrite: {f.recommended_rewrite}"},
                        "locations": [
                            {
                                "physicalLocation": {
                                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)},
                                    "region": {"startLine": f.lineno},
                                }
                            }
                        ],
                    }
                    for f in result.findings
                ],
            }
        ],
    }


def build_adj_bitmasks(n: int, edges: Iterable[Tuple[int, int]]) -> List[int]:
    """Build undirected simple graph adjacency bitmasks for vertices 0..n-1."""
    if n < 0:
        raise ValueError("Vertex count n must be non-negative.")
    masks = [0] * n
    for u, v in edges:
        if u == v or not (0 <= u < n and 0 <= v < n):
            continue
        masks[u] |= 1 << v
        masks[v] |= 1 << u
    return masks


def count_k_cliques_bitmask(n: int, masks: Sequence[int], k: int) -> Tuple[int, int]:
    """Count k-cliques via bitmask neighborhood intersection; returns (cliques_found, nodes_visited)."""
    if k <= 0:
        return (1, 1)
    if k == 1:
        return (n, n)

    nodes_visited = 0
    cliques_found = 0

    def dfs(cand_mask: int, depth: int) -> None:
        nonlocal nodes_visited, cliques_found
        if depth == 1:
            cliques_found += cand_mask.bit_count()
            nodes_visited += 1
            return
        m = cand_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            nodes_visited += 1
            higher_mask = m & masks[v]
            if higher_mask.bit_count() >= depth - 1:
                dfs(higher_mask, depth - 1)

    full_mask = (1 << n) - 1
    dfs(full_mask, k)
    return cliques_found, nodes_visited


def verify_clique_degree_bound_bitmask(
    n: int,
    masks: Sequence[int],
    k: int,
    strict_upper_scaled_sum: int,
    scale: int = 2,
) -> Dict[str, Any]:
    """Verify scale * sum_{v in C} deg(v) < strict_upper_scaled_sum over all k-cliques via bitmask DFS.

    Directly models non-clique-free extremal witnesses such as Erdos-Laskar G_23 (k=3, scale=2, bound=69).
    """
    if k < 2:
        raise ValueError("k must be >= 2 for universal clique degree-sum verification.")
    degs = [m.bit_count() for m in masks]
    nodes_visited = 0
    cliques_checked = 0
    max_scaled_sum = 0
    all_hold = True

    def dfs(cand_mask: int, depth: int, partial_deg_sum: int) -> None:
        nonlocal nodes_visited, cliques_checked, max_scaled_sum, all_hold
        if depth == 1:
            m_leaf = cand_mask
            nodes_visited += 1
            while m_leaf:
                lsb = m_leaf & -m_leaf
                w = lsb.bit_length() - 1
                m_leaf ^= lsb
                cliques_checked += 1
                scaled = scale * (partial_deg_sum + degs[w])
                if scaled > max_scaled_sum:
                    max_scaled_sum = scaled
                if scaled >= strict_upper_scaled_sum:
                    all_hold = False
            return
        m = cand_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            nodes_visited += 1
            higher_mask = m & masks[v]
            if higher_mask.bit_count() >= depth - 1:
                dfs(higher_mask, depth - 1, partial_deg_sum + degs[v])

    dfs((1 << n) - 1, k, 0)
    return {
        "cliques_checked": cliques_checked,
        "nodes_visited": nodes_visited,
        "max_scaled_deg_sum": max_scaled_sum,
        "strict_upper_bound": strict_upper_scaled_sum,
        "all_hold": all_hold,
    }


def _standalone_prelude_for_k(k: int) -> List[str]:
    base = [
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "",
        "structure DecAdjGraph (n : Nat) where",
        "  adj : Fin n -> Fin n -> Bool",
        "  symm : forall u v : Fin n, adj u v = adj v u",
        "  loopless : forall u : Fin n, adj u u = false",
        "",
        "def allFinGo (n : Nat) (p : Fin n -> Bool) : (i : Nat) -> i <= n -> Bool",
        "  | 0, _ => true",
        "  | m + 1, hi =>",
        "    if p \u27e8m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hi\u27e9 then",
        "      allFinGo n p m (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hi))",
        "    else",
        "      false",
        "",
        "def allFin (n : Nat) (p : Fin n -> Bool) : Bool :=",
        "  allFinGo n p n (Nat.le_refl n)",
        "",
        "theorem allFinGo_sound {n : Nat} (p : Fin n -> Bool) :",
        "    forall (i : Nat) (hi : i <= n),",
        "      allFinGo n p i hi = true ->",
        "      forall (j : Fin n), j.val < i -> p j = true := by",
        "  intro i",
        "  induction i with",
        "  | zero =>",
        "    intro _ _ j hj",
        "    exact False.elim (Nat.not_lt_zero j.val hj)",
        "  | succ m ih =>",
        "    intro hi hgo j hj",
        "    unfold allFinGo at hgo",
        "    cases hp : p \u27e8m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hi\u27e9 with",
        "    | false => rw [hp] at hgo; simp at hgo",
        "    | true =>",
        "      rw [hp] at hgo; simp at hgo",
        "      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with",
        "      | inl hlt => exact ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hi)) hgo j hlt",
        "      | inr heq =>",
        "        have hfin : j = \u27e8m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hi\u27e9 := Fin.ext heq",
        "        rw [hfin]; exact hp",
        "",
        "theorem allFin_sound {n : Nat} (p : Fin n -> Bool)",
        "    (h : allFin n p = true) (j : Fin n) : p j = true :=",
        "  allFinGo_sound p n (Nat.le_refl n) h j j.isLt",
        "",
    ]
    if k == 3:
        base.extend([
            "def TriangleFreeProp {n : Nat} (G : DecAdjGraph n) : Prop :=",
            "  forall a b c : Fin n, a.val < b.val -> b.val < c.val ->",
            "    Not (G.adj a b = true /\\ G.adj b c = true /\\ G.adj a c = true)",
            "",
            "def triangleFreeUnrolled {n : Nat} (G : DecAdjGraph n) : Bool :=",
            "  allFin n (fun a => allFin n (fun b =>",
            "    if a.val < b.val && G.adj a b then",
            "      allFin n (fun c => if b.val < c.val then !(G.adj b c && G.adj a c) else true)",
            "    else true))",
            "",
            "theorem triangleFree_of_unrolled {n : Nat} (G : DecAdjGraph n)",
            "    (h : triangleFreeUnrolled G = true) : TriangleFreeProp G := by",
            "  intro a b c hab hbc htri",
            "  rcases htri with \u27e8habE, hbcE, hacE\u27e9",
            "  have ha := allFin_sound _ h a",
            "  have hb := allFin_sound _ ha b",
            "  have hcond_ab : (decide (a.val < b.val) && G.adj a b) = true := by simp [hab, habE]",
            "  simp only [hcond_ab, ite_true] at hb",
            "  have hc := allFin_sound _ hb c",
            "  simp [hbc, hbcE, hacE] at hc",
            "",
            'macro "unroll_clique_free" : tactic => `(tactic| (apply triangleFree_of_unrolled; decide))',
            "",
        ])
    elif k == 4:
        base.extend([
            "def K4FreeProp {n : Nat} (G : DecAdjGraph n) : Prop :=",
            "  forall a b c d : Fin n, a.val < b.val -> b.val < c.val -> c.val < d.val ->",
            "    Not (G.adj a b = true /\\ G.adj a c = true /\\ G.adj a d = true /\\",
            "         G.adj b c = true /\\ G.adj b d = true /\\ G.adj c d = true)",
            "",
            "def k4FreeUnrolled {n : Nat} (G : DecAdjGraph n) : Bool :=",
            "  allFin n (fun a => allFin n (fun b =>",
            "    if a.val < b.val && G.adj a b then",
            "      allFin n (fun c =>",
            "        if b.val < c.val && G.adj a c && G.adj b c then",
            "          allFin n (fun d => if c.val < d.val then !(G.adj a d && G.adj b d && G.adj c d) else true)",
            "        else true)",
            "    else true))",
            "",
            "theorem k4Free_of_unrolled {n : Nat} (G : DecAdjGraph n)",
            "    (h : k4FreeUnrolled G = true) : K4FreeProp G := by",
            "  intro a b c d hab hbc hcd hk4",
            "  rcases hk4 with \u27e8habE, hacE, hadE, hbcE, hbdE, hcdE\u27e9",
            "  have ha := allFin_sound _ h a",
            "  have hb := allFin_sound _ ha b",
            "  have hcond_ab : (decide (a.val < b.val) && G.adj a b) = true := by simp [hab, habE]",
            "  simp only [hcond_ab, ite_true] at hb",
            "  have hc := allFin_sound _ hb c",
            "  have hcond_c : (decide (b.val < c.val) && G.adj a c && G.adj b c) = true := by simp [hbc, hacE, hbcE]",
            "  simp only [hcond_c, ite_true] at hc",
            "  have hd := allFin_sound _ hc d",
            "  simp [hcd, hadE, hbdE, hcdE] at hd",
            "",
            'macro "unroll_clique_free" : tactic => `(tactic| (apply k4Free_of_unrolled; decide))',
            "",
        ])
    else:
        base.extend([
            "def K5FreeProp {n : Nat} (G : DecAdjGraph n) : Prop :=",
            "  forall a b c d e : Fin n, a.val < b.val -> b.val < c.val -> c.val < d.val -> d.val < e.val ->",
            "    Not (G.adj a b = true /\\ G.adj a c = true /\\ G.adj a d = true /\\ G.adj a e = true /\\",
            "         G.adj b c = true /\\ G.adj b d = true /\\ G.adj b e = true /\\",
            "         G.adj c d = true /\\ G.adj c e = true /\\ G.adj d e = true)",
            "",
            "def k5FreeUnrolled {n : Nat} (G : DecAdjGraph n) : Bool :=",
            "  allFin n (fun a => allFin n (fun b =>",
            "    if a.val < b.val && G.adj a b then",
            "      allFin n (fun c =>",
            "        if b.val < c.val && G.adj a c && G.adj b c then",
            "          allFin n (fun d =>",
            "            if c.val < d.val && G.adj a d && G.adj b d && G.adj c d then",
            "              allFin n (fun e =>",
            "                if d.val < e.val then !(G.adj a e && G.adj b e && G.adj c e && G.adj d e) else true)",
            "            else true)",
            "        else true)",
            "    else true))",
            "",
            "theorem k5Free_of_unrolled {n : Nat} (G : DecAdjGraph n)",
            "    (h : k5FreeUnrolled G = true) : K5FreeProp G := by",
            "  intro a b c d e hab hbc hcd hde hk5",
            "  rcases hk5 with \u27e8habE, hacE, hadE, haeE, hbcE, hbdE, hbeE, hcdE, hceE, hdeE\u27e9",
            "  have ha := allFin_sound _ h a",
            "  have hb := allFin_sound _ ha b",
            "  have hcond_ab : (decide (a.val < b.val) && G.adj a b) = true := by simp [hab, habE]",
            "  simp only [hcond_ab, ite_true] at hb",
            "  have hc := allFin_sound _ hb c",
            "  have hcond_c : (decide (b.val < c.val) && G.adj a c && G.adj b c) = true := by simp [hbc, hacE, hbcE]",
            "  simp only [hcond_c, ite_true] at hc",
            "  have hd := allFin_sound _ hc d",
            "  have hcond_d : (decide (c.val < d.val) && G.adj a d && G.adj b d && G.adj c d) = true := by",
            "    simp [hcd, hadE, hbdE, hcdE]",
            "  simp only [hcond_d, ite_true] at hd",
            "  have he := allFin_sound _ hd e",
            "  simp [hde, haeE, hbeE, hceE, hdeE] at he",
            "",
            'macro "unroll_clique_free" : tactic => `(tactic| (apply k5Free_of_unrolled; decide))',
            "",
        ])
    return base


def synthesize_unrolled_lean4_module(
    graph_name: str,
    n: int,
    k: int,
    edges: Iterable[Tuple[int, int]],
    *,
    standalone: bool = False,
) -> str:
    """Synthesize a Classical-free, powerset-free, Nat.land-free Lean 4.36.0 module (k in {3,4,5})."""
    if k not in (3, 4, 5):
        raise ValueError("Synthesizer supports k in {3, 4, 5} verified soundness macros.")
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", graph_name):
        raise ValueError("graph_name must be a valid Lean identifier.")
    masks = build_adj_bitmasks(n, edges)
    mask_array_literal = ", ".join(str(m) for m in masks)
    prop_map = {3: "TriangleFreeProp", 4: "K4FreeProp", 5: "K5FreeProp"}
    prop_name = prop_map[k]

    lines: List[str] = [
        f"-- Auto-generated by ProofGate DecidableCliqueUnroller v{MODULE_VERSION} ({graph_name}, n={n}, k={k})",
    ]
    if standalone:
        lines.extend(_standalone_prelude_for_k(k))
    else:
        lines.extend([
            "set_option autoImplicit false",
            "set_option warningAsError true",
            "",
            "import ProofGateDecidableCliqueUnroller",
            "",
            "open ProofGate.DecidableCliqueUnroller",
            "",
        ])
    lines.extend([
        f"def {graph_name}Masks : Array Nat := #[{mask_array_literal}]",
        "",
        f"def {graph_name}Adj (u v : Fin {n}) : Bool :=",
        f"  Nat.testBit ({graph_name}Masks.getD u.val 0) v.val",
        "",
        f"def {graph_name}Graph : DecAdjGraph {n} where",
        f"  adj := {graph_name}Adj",
        "  symm := by decide",
        "  loopless := by decide",
        "",
        f"theorem {graph_name}_clique_free : {prop_name} {graph_name}Graph := by",
        "  unroll_clique_free",
        "",
    ])
    if standalone:
        lines.extend([
            "#print axioms allFinGo_sound",
            "#print axioms allFin_sound",
            f"#print axioms {'triangleFree_of_unrolled' if k == 3 else ('k4Free_of_unrolled' if k == 4 else 'k5Free_of_unrolled')}",
        ])
    lines.append(f"#print axioms {graph_name}_clique_free")
    return "\n".join(lines) + "\n"


def vendi_vs2_zero_preserving(
    gram: Sequence[Sequence[float]],
    tau: float = 1.0,
    trunc_k: Optional[int] = None,
) -> Dict[str, float]:
    """DEADEND-K4-V1585 compliant uncentered, zero-preserving concave-filtered Vendi VS_2 & VS_1.

    Uses trace-normalized eigenvalues p_i = lam_i / tr(K) and f_tau(p) = p / (p + tau) with tau >= 1.0.
    Also computes Ospanov-Farnia (2025) top-k truncated Vendi score and enforces fail-closed Non-PSD check.
    """
    if tau < 1.0:
        raise ValueError("DEADEND-K4-V1585 requires tau >= 1.0.")
    m = len(gram)
    if m == 0:
        return {
            "vs2_raw": 0.0,
            "vs2_filtered": 0.0,
            "vs1_filtered": 0.0,
            "vs2_truncated": 0.0,
            "rank_eps": 0.0,
        }
    for row in gram:
        if len(row) != m:
            raise ValueError("Gram matrix must be square.")
    a = [[float(gram[i][j]) for j in range(m)] for i in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            if abs(a[i][j] - a[j][i]) > 1e-7:
                raise ValueError("Gram matrix must be symmetric.")
            avg = 0.5 * (a[i][j] + a[j][i])
            a[i][j] = avg
            a[j][i] = avg

    # Cyclic symmetric Jacobi sweeps: O(sweeps * m^3)
    for _ in range(30):
        max_off = 0.0
        for p_idx in range(m):
            for q_idx in range(p_idx + 1, m):
                val = abs(a[p_idx][q_idx])
                if val > max_off:
                    max_off = val
                if val <= 1e-13:
                    continue
                diff = a[q_idx][q_idx] - a[p_idx][p_idx]
                theta = 0.5 * math.atan2(2.0 * a[p_idx][q_idx], diff)
                c = math.cos(theta)
                s = math.sin(theta)
                app, aqq, apq = a[p_idx][p_idx], a[q_idx][q_idx], a[p_idx][q_idx]
                a[p_idx][p_idx] = c * c * app - 2.0 * s * c * apq + s * s * aqq
                a[q_idx][q_idx] = s * s * app + 2.0 * s * c * apq + c * c * aqq
                a[p_idx][q_idx] = 0.0
                a[q_idx][p_idx] = 0.0
                for r in range(m):
                    if r != p_idx and r != q_idx:
                        arp, arq = a[r][p_idx], a[r][q_idx]
                        a[r][p_idx] = a[p_idx][r] = c * arp - s * arq
                        a[r][q_idx] = a[q_idx][r] = s * arp + c * arq
        if max_off < 1e-12:
            break

    raw_diag = [a[i][i] for i in range(m)]
    if min(raw_diag) < -1e-6:
        raise ValueError(f"Non-PSD Gram matrix rejected: min eigenvalue {min(raw_diag):.6e} < -1e-6")

    eigs = sorted([max(0.0, ev) for ev in raw_diag], reverse=True)
    tr = sum(eigs)
    if tr <= 1e-15:
        return {
            "vs2_raw": 0.0,
            "vs2_filtered": 0.0,
            "vs1_filtered": 0.0,
            "vs2_truncated": 0.0,
            "rank_eps": 0.0,
        }

    probs = [ev / tr for ev in eigs if ev / tr > 1e-12]
    vs2_raw = 1.0 / sum(p * p for p in probs)

    filt = [p / (p + tau) for p in probs]
    s_filt = sum(filt)
    p_tilde = [f / s_filt for f in filt]
    vs2_filtered = 1.0 / sum(pt * pt for pt in p_tilde)
    vs1_filtered = math.exp(-sum(pt * math.log(pt) for pt in p_tilde if pt > 1e-15))

    if trunc_k is not None and trunc_k >= 1:
        top_p = probs[:trunc_k]
        s_top = sum(top_p)
        p_trunc = [p / s_top for p in top_p]
        vs2_trunc = 1.0 / sum(pt * pt for pt in p_trunc)
    else:
        vs2_trunc = vs2_raw

    return {
        "vs2_raw": round(vs2_raw, 6),
        "vs2_filtered": round(vs2_filtered, 6),
        "vs1_filtered": round(vs1_filtered, 6),
        "vs2_truncated": round(vs2_trunc, 6),
        "rank_eps": float(len(probs)),
    }


def _rbf_gram(vectors: Sequence[Sequence[float]], gamma: float = 2.0) -> List[List[float]]:
    """Positive semi-definite RBF Gram matrix K_ij = exp(-gamma * ||x_i - x_j||^2)."""
    m = len(vectors)
    gram = [[0.0] * m for _ in range(m)]
    for i in range(m):
        gram[i][i] = 1.0
        for j in range(i + 1, m):
            sq = sum((vectors[i][t] - vectors[j][t]) ** 2 for t in range(len(vectors[i])))
            val = math.exp(-gamma * sq)
            gram[i][j] = val
            gram[j][i] = val
    return gram


def benchmark_witness_family() -> Dict[str, Any]:
    """Run exact bitmask DFS vs 2^n powerset & C(n,k) on 6 base + 8 extended witnesses + Vendi."""
    base_graphs: List[Tuple[str, int, int, List[Tuple[int, int]]]] = [
        ("c5", 5, 3, [(i, (i + 1) % 5) for i in range(5)]),
        (
            "circulant_r34_n8",
            8,
            3,
            [(i, j) for i in range(8) for j in range(i + 1, 8) if (j - i) % 8 in (1, 4, 7)],
        ),
        (
            "petersen_n10",
            10,
            3,
            [(i, (i + 1) % 5) for i in range(5)]
            + [(i, i + 5) for i in range(5)]
            + [(5 + i, 5 + (i + 2) % 5) for i in range(5)],
        ),
        (
            "clebsch_n16",
            16,
            3,
            [(u, v) for u in range(16) for v in range(u + 1, 16) if (u ^ v).bit_count() in (1, 4)],
        ),
        (
            "paley_p17",
            17,
            4,
            [
                (u, v)
                for u in range(17)
                for v in range(u + 1, 17)
                if (v - u) % 17 in {1, 2, 4, 8, 9, 13, 15, 16}
            ],
        ),
        (
            "bipartite_k11_12_n23",
            23,
            3,
            [(u, v) for u in range(11) for v in range(11, 23)],
        ),
    ]

    # Extended witnesses: (7) Greenwood-Gleason R(5,3)=14 (n=13, k=5) & (8) Erdos-Laskar G_23 (n=23, k=3, 63 triangles)
    cayley_r53 = [
        (u, v)
        for u in range(13)
        for v in range(u + 1, 13)
        if (v - u) % 13 not in {1, 5, 8, 12}
    ]
    erdos_laskar_23 = [(2 * i, 2 * i + 1) for i in range(7)] + [
        (u, w) for u in range(14) for w in range(14, 23)
    ]

    def _eval_graph(name: str, n: int, k: int, edges: List[Tuple[int, int]], universal_bound: Optional[int] = None) -> Tuple[Dict[str, Any], List[float]]:
        masks = build_adj_bitmasks(n, edges)
        t0 = time.perf_counter()
        if universal_bound is None:
            cliques, bitmask_nodes = count_k_cliques_bitmask(n, masks, k)
            univ_ok: Optional[bool] = None
            max_scaled_deg: Optional[int] = None
        else:
            urep = verify_clique_degree_bound_bitmask(n, masks, k, universal_bound, scale=2)
            cliques = int(urep["cliques_checked"])
            bitmask_nodes = int(urep["nodes_visited"])
            univ_ok = bool(urep["all_hold"])
            max_scaled_deg = int(urep["max_scaled_deg_sum"])
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        powerset_sz = 1 << n
        comb_sz = math.comb(n, k)
        density = (2.0 * len(edges)) / (n * (n - 1))
        degs = [m.bit_count() for m in masks]
        avg_deg = sum(degs) / n
        deg_var = sum((d - avg_deg) ** 2 for d in degs) / n
        is_regular = 1.0 if deg_var < 1e-12 else 0.0
        row: Dict[str, Any] = {
            "graph": name,
            "n": n,
            "k": k,
            "edges": len(edges),
            "cliques_found": cliques,
            "powerset_2n": powerset_sz,
            "fin_k_comb": comb_sz,
            "bitmask_nodes": bitmask_nodes,
            "speedup_vs_powerset": round(powerset_sz / max(1, bitmask_nodes), 2),
            "speedup_vs_comb": round(comb_sz / max(1, bitmask_nodes), 2),
            "elapsed_ms": round(elapsed_ms, 4),
        }
        if univ_ok is not None:
            row["universal_deg_bound_ok"] = univ_ok
            row["max_two_deg_sum"] = max_scaled_deg
        vec = [
            float(n) / 23.0,
            float(k) / 5.0,
            density,
            avg_deg / max(1.0, float(n - 1)),
            math.log2(max(2, powerset_sz // max(1, bitmask_nodes))) / 16.0,
            is_regular,
            1.0 if k >= 4 else 0.0,
            1.0 if cliques > 0 else 0.0,
        ]
        return row, vec

    rows_6: List[Dict[str, Any]] = []
    vecs_6: List[List[float]] = []
    for name, n, k, edges in base_graphs:
        r, v = _eval_graph(name, n, k, edges, universal_bound=None)
        rows_6.append(r)
        vecs_6.append(v)

    r_cay, v_cay = _eval_graph("cayley_r53_n13", 13, 5, cayley_r53, universal_bound=None)
    r_el23, v_el23 = _eval_graph("erdos_laskar_g23", 23, 3, erdos_laskar_23, universal_bound=69)

    rows_8 = rows_6 + [r_cay, r_el23]
    vecs_8 = vecs_6 + [v_cay, v_el23]

    vendi_6 = vendi_vs2_zero_preserving(_rbf_gram(vecs_6, gamma=4.0), tau=1.0, trunc_k=4)
    vendi_8 = vendi_vs2_zero_preserving(_rbf_gram(vecs_8, gamma=4.0), tau=1.0, trunc_k=4)

    stable_digest_payload = [
        {key: val for key, val in row.items() if key != "elapsed_ms"}
        for row in rows_8
    ]
    receipt_sha256 = hashlib.sha256(
        json.dumps({"rows_8": stable_digest_payload, "vendi_6": vendi_6, "vendi_8": vendi_8}, sort_keys=True).encode("utf-8")
    ).hexdigest()

    return {
        "module_version": MODULE_VERSION,
        "benchmarks": rows_6,
        "extended_benchmarks": rows_8,
        "vendi_vs2_rbf": vendi_6,
        "vendi_extended_8": vendi_8,
        "receipt_sha256": receipt_sha256,
        "cost_usd": "0.0000 USD",
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate DecidableCliqueUnroller CLI")
    parser.add_argument("--benchmark", action="store_true", help="Run 6+8 witness benchmark and Vendi evaluation")
    parser.add_argument("--audit", type=str, default="", help="Audit a Lean 4 source file for clique/Classical bottlenecks")
    parser.add_argument("--sarif", action="store_true", help="Emit SARIF v2.1.0 when used with --audit")
    parser.add_argument("--synthesize-demo", action="store_true", help="Emit standalone Lean 4.36.0 module for C_5")
    args = parser.parse_args(argv)

    if args.synthesize_demo:
        code = synthesize_unrolled_lean4_module(
            "c5Demo", 5, 3, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], standalone=True
        )
        print(code, end="")
        return 0

    if args.audit:
        p = pathlib.Path(args.audit)
        src = p.read_text(encoding="utf-8")
        res = audit_lean_clique_bottlenecks(src)
        out = export_clique_unroller_sarif_v210(res, artifact_uri=p.name) if args.sarif else res.to_dict()
        print(json.dumps(out, indent=2))
        return 0 if res.verdict == "ACCEPT" else 1

    rep = benchmark_witness_family()
    print(json.dumps(rep, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
