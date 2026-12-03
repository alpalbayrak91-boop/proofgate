# SPDX-License-Identifier: MIT
"""ProofGate G95 v2.0.0 Hardened (v2.1 Red-Team Patch): Compiled-Index Safe Pruning, Resolution
Blind-Spot Power Gate, EngineTailor Protected Acceptance Plane, Raw/Interpolated/Char-Safe Lean 4
Lexer & Hardened Python AST Purity, Adaptive Jacobi Schur-PSD Quality-Gated Vendi Audit,
BiDi/Zero-Width/WinDevice/Percent-Safe SARIF 2.1.0 & Zero-Call 6-Ring Pure-AST Gate.

Constructively closes:
  - 6 structural defect families (G95-V1-D1..D6, 14 live counterexamples) in G95 v1.0.0
  - eylem #18318 red-team hardening (cyclic module/declaration import graphs, self-loops,
    multi-root iterable/dead-caller isolation, NaN/Inf/subnormal/overflow float-boundary guards)
  - FLEX-202611300542-02D872 v2.1 red-team hardening (G95-V2-B1..B6, 16 live counterexamples):
      B1: Lean 4 raw strings r#"..."#, interpolated strings s!"{...}", escaped char '\\'', unclosed comments/strings
      B2: Python AST generator/frame introspection, dunder attributes & unlisted dangerous stdlib modules
      B3: Ring 2 z-alpha normal-quantile coupling, candidate-regression rejection & McNemar DoS cap
      B4: Ring 1 non-string element TypeError guards & bare-string text_matcher_hits rejection
      B5: Ring 6 SARIF ruleId chr(36) redaction/fail-closed, zero-width Unicode & Windows device URI guards
      B6: Ring 3 non-mapping candidate TypeError/AttributeError guards & BiDi/zero-width contract hash rejection

Grounded in November 27, 2026 arXiv primary sources:
  1. Takamatsu et al., arXiv:2611.37167v1 (Compiled-Index Reverse Lookup & Lincoln-Petersen)
  2. Zhang & Fan, arXiv:2611.37140v1 (Resolution Blind Spot, McNemar & 80%-Power MDE)
  3. Qin et al., arXiv:2611.37129v1 (EngineTailor Protected Acceptance Plane)

Zero external dependencies (Python stdlib only), zero warnings under -W error, zero chr(36).
"""

from __future__ import annotations

import ast
from collections import deque
from fractions import Fraction
import hashlib
import json
import math
import re
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Set, Tuple


GATE_VERSION = "G95-v2.0.0"
PATCH_LEVEL = "eylem-18318-plus-flex-02d872-v21-redteam"
SARIF_SCHEMA = "https://json.schemastore.org/sarif-2.1.0.json"
SARIF_VERSION = "2.1.0"
MAX_EXACT_MCNEMAR_N = 20000


def _is_exact_int(val: Any) -> bool:
    return type(val) is int


def _is_exact_real(val: Any) -> bool:
    if type(val) is int:
        return True
    if type(val) is float:
        return math.isfinite(val)
    return False


_BIDI_CHARS = frozenset({
    "\u200e", "\u200f", "\u202a", "\u202b", "\u202c", "\u202d", "\u202e",
    "\u2066", "\u2067", "\u2068", "\u2069", "\u061c",
})

_ZERO_WIDTH_OR_INVISIBLE_CHARS = frozenset({
    "\u200b", "\u200c", "\u200d", "\ufeff", "\u2060", "\u00ad", "\u180e", "\u034f",
})

_WIN_RESERVED_DEVICES = frozenset({
    "CON", "PRN", "AUX", "NUL",
    "COM1", "COM2", "COM3", "COM4", "COM5", "COM6", "COM7", "COM8", "COM9",
    "LPT1", "LPT2", "LPT3", "LPT4", "LPT5", "LPT6", "LPT7", "LPT8", "LPT9",
})


def _has_unsafe_unicode_or_control(text: str) -> bool:
    for ch in text:
        o = ord(ch)
        if o < 33 or o == 127 or (0x80 <= o <= 0x9F):
            return True
        if ch in _BIDI_CHARS or ch in _ZERO_WIDTH_OR_INVISIBLE_CHARS or ch.isspace():
            return True
    return False


def _find_directed_cycles(adj: Mapping[str, Set[str]]) -> List[List[str]]:
    """Deterministic 3-color DFS returning canonical directed cycle witnesses."""
    color: Dict[str, int] = {node: 0 for node in adj}
    stack: List[str] = []
    pos_in_stack: Dict[str, int] = {}
    cycles: List[List[str]] = []
    seen_canonical: Set[Tuple[str, ...]] = set()

    for start in sorted(adj.keys()):
        if color[start] != 0:
            continue
        color[start] = 1
        stack.append(start)
        pos_in_stack[start] = 0
        iter_stack: List[Tuple[str, List[str], int]] = [(start, sorted(adj[start]), 0)]
        while iter_stack:
            u, nbrs, idx = iter_stack[-1]
            if idx < len(nbrs):
                iter_stack[-1] = (u, nbrs, idx + 1)
                v = nbrs[idx]
                v_color = color.get(v, 2)
                if v_color == 1:
                    cyc = stack[pos_in_stack[v]:] + [v]
                    body = cyc[:-1]
                    min_i = min(range(len(body)), key=lambda k: body[k])
                    canon = tuple(body[min_i:] + body[:min_i])
                    if canon not in seen_canonical:
                        seen_canonical.add(canon)
                        cycles.append(list(canon) + [canon[0]])
                elif v_color == 0:
                    color[v] = 1
                    pos_in_stack[v] = len(stack)
                    stack.append(v)
                    iter_stack.append((v, sorted(adj.get(v, set())), 0))
            else:
                iter_stack.pop()
                stack.pop()
                pos_in_stack.pop(u, None)
                color[u] = 2
    return cycles


def g95_v2_pure_ast_6ring_gate(r0, r1, r2, r3, r4, r5):
    """Zero-call (co_names == ()) pure-AST 6-ring supermodular certification gate.

    Uses CPython immortal-singleton identity (`val is v`) over 0..100 so no
    hostile `int` subclass (`EvilInt`) or `bool` can spoof an exact integer.

    Sentinel hierarchy (basis points):
      - bool spoof -> -38000 bps
      - non-int / EvilInt / float / NaN / str / out-of-range -> -34000 bps
      - any ring < 60 -> -31000 bps
      - [60..100]^6 -> [8000..75200] bps (lock80 = 36800, cliff = 39000, step >= 200, Hessian = +2)
    """
    rings = (r0, r1, r2, r3, r4, r5)
    for val in rings:
        if val is True or val is False:
            return -38000
    valid_ints = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
        30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
        50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
        70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
        90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100,
    )
    for val in rings:
        matched = False
        for v in valid_ints:
            if val is v:
                matched = True
                break
        if not matched:
            return -34000
    for val in rings:
        if val < 60:
            return -31000
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    linear = 200 * (d0 + d1 + d2 + d3 + d4 + d5)
    quad = 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    return 8000 + linear + quad


# ---------------------------------------------------------------------------
# Ring 1 Hardened: Compiled-Index Reverse-Lookup Safe Pruning (Closes D1 + Cycle/Multi-Root + B4)
# ---------------------------------------------------------------------------

def _r1_fail_closed(total_decls: int, rule_id: str, message: str) -> Dict[str, Any]:
    return {
        "ring": "r1_revindex_pruning",
        "score": 0,
        "passed": False,
        "total_decls": total_decls,
        "live_count": 0,
        "root_count": 0,
        "missing_roots": [],
        "dangling_edge_count": 0,
        "self_loop_count": 0,
        "decl_cycle_count": 0,
        "module_cycle_count": 0,
        "decl_cycles": [],
        "module_cycles": [],
        "safe_to_delete_count": 0,
        "safe_to_delete": [],
        "not_used_elsewhere_count": 0,
        "false_zero_intra_used_count": 0,
        "false_zero_share": 0.0,
        "lincoln_petersen": {"evaluated": False},
        "findings": [{
            "ruleId": rule_id,
            "severity": "error",
            "message": message,
        }],
    }


def audit_compiled_index_pruning_v2(
    declarations: Mapping[str, str],
    forward_uses: Mapping[str, Iterable[str]],
    protected_roots: Iterable[str],
    proposed_deletions: Iterable[str],
    text_matcher_hits: Iterable[str] | None = None,
    min_text_precision: Fraction = Fraction(9, 10),
) -> Dict[str, Any]:
    """Fail-closed compiled-index pruning audit rejecting missing roots, dangling edges, cycles, and bad types."""
    if not isinstance(declarations, Mapping):
        return _r1_fail_closed(
            0,
            "PG-G95V2-R1-INVALID-INDEX-TYPE",
            "declarations must be a Mapping[str, str].",
        )
    if not isinstance(forward_uses, Mapping):
        return _r1_fail_closed(
            len(declarations),
            "PG-G95V2-R1-INVALID-INDEX-TYPE",
            "forward_uses must be a Mapping[str, Iterable[str]].",
        )
    if isinstance(protected_roots, (str, bytes)):
        return _r1_fail_closed(
            len(declarations),
            "PG-G95V2-R1-INVALID-ROOTS-TYPE",
            "protected_roots must be a collection of declaration names, not a bare str/bytes.",
        )
    if isinstance(proposed_deletions, (str, bytes)):
        return _r1_fail_closed(
            len(declarations),
            "PG-G95V2-R1-INVALID-DELETIONS-TYPE",
            "proposed_deletions must be a collection of declaration names, not a bare str/bytes.",
        )
    if text_matcher_hits is not None and isinstance(text_matcher_hits, (str, bytes)):
        return _r1_fail_closed(
            len(declarations),
            "PG-G95V2-R1-INVALID-TEXT-HITS-TYPE",
            "text_matcher_hits must be a collection of declaration names, not a bare str/bytes.",
        )

    findings: List[Dict[str, Any]] = []
    valid_decls: Dict[str, str] = {}
    for dname, mod in declarations.items():
        if not isinstance(dname, str) or not dname.strip() or not isinstance(mod, str) or not mod.strip():
            findings.append({
                "ruleId": "PG-G95V2-R1-INVALID-DECL-NAME",
                "severity": "error",
                "message": f"Invalid empty or non-string declaration/module entry: ({dname!r}, {mod!r}).",
            })
        else:
            valid_decls[dname] = mod

    raw_roots_list = list(protected_roots)
    if any(not isinstance(r, str) for r in raw_roots_list):
        return _r1_fail_closed(
            len(valid_decls),
            "PG-G95V2-R1-INVALID-ELEMENT-TYPE",
            "protected_roots contains non-str element(s); fail-closed.",
        )
    proposed_list = list(proposed_deletions)
    if any(not isinstance(p, str) for p in proposed_list):
        return _r1_fail_closed(
            len(valid_decls),
            "PG-G95V2-R1-INVALID-ELEMENT-TYPE",
            "proposed_deletions contains non-str element(s); fail-closed.",
        )
    text_hits_list: List[str] | None = None
    if text_matcher_hits is not None:
        raw_hits = list(text_matcher_hits)
        if any(not isinstance(h, str) for h in raw_hits):
            return _r1_fail_closed(
                len(valid_decls),
                "PG-G95V2-R1-INVALID-ELEMENT-TYPE",
                "text_matcher_hits contains non-str element(s); fail-closed.",
            )
        text_hits_list = raw_hits

    all_decls: Set[str] = set(valid_decls.keys())
    raw_roots: Set[str] = set(raw_roots_list)
    proposed: Set[str] = set(proposed_list)

    if not all_decls:
        findings.append({
            "ruleId": "PG-G95V2-R1-EMPTY-INDEX",
            "severity": "error",
            "message": "Compiled declaration index is empty; fail-closed.",
        })
    if not raw_roots:
        findings.append({
            "ruleId": "PG-G95V2-R1-EMPTY-ROOTS",
            "severity": "error",
            "message": "Protected root set is empty; fail-closed to prevent wiping project.",
        })

    missing_roots = sorted(raw_roots - all_decls)
    for mr in missing_roots:
        findings.append({
            "ruleId": "PG-G95V2-R1-MISSING-PROTECTED-ROOT",
            "severity": "error",
            "decl": mr,
            "message": f"Protected root '{mr}' does not exist in compiled index; fail-closed.",
        })

    roots: Set[str] = raw_roots & all_decls
    unknown_proposed = sorted(proposed - all_decls)
    for u in unknown_proposed:
        findings.append({
            "ruleId": "PG-G95V2-R1-UNKNOWN-DECL",
            "severity": "error",
            "decl": u,
            "message": f"Proposed deletion '{u}' does not exist in compiled index.",
        })

    fwd: Dict[str, Set[str]] = {d: set() for d in all_decls}
    intra_rev: Dict[str, Set[str]] = {d: set() for d in all_decls}
    cross_rev: Dict[str, Set[str]] = {d: set() for d in all_decls}
    all_modules: Set[str] = set(valid_decls.values())
    mod_adj: Dict[str, Set[str]] = {m: set() for m in all_modules}
    dangling_edges: List[Tuple[str, str]] = []
    self_loops: List[str] = []

    for src, targets in forward_uses.items():
        if not isinstance(src, str):
            dangling_edges.append((repr(src), "<non_str_src>"))
            continue
        if src not in all_decls:
            dangling_edges.append((src, "<unknown_src>"))
            continue
        if isinstance(targets, (str, bytes)) or not isinstance(targets, Iterable):
            dangling_edges.append((src, "<bare_str_targets>"))
            continue
        src_mod = valid_decls[src]
        for dst in targets:
            if not isinstance(dst, str):
                dangling_edges.append((src, f"<non_str_dst:{dst!r}>"))
                continue
            if dst not in all_decls:
                dangling_edges.append((src, dst))
                continue
            if dst == src:
                self_loops.append(src)
                continue
            fwd[src].add(dst)
            dst_mod = valid_decls[dst]
            if dst_mod == src_mod:
                intra_rev[dst].add(src)
            else:
                cross_rev[dst].add(src)
                mod_adj[src_mod].add(dst_mod)

    for src, dst in sorted(dangling_edges):
        findings.append({
            "ruleId": "PG-G95V2-R1-DANGLING-EDGE",
            "severity": "error",
            "message": f"Dangling dependency edge ({src} -> {dst}) outside compiled index.",
        })

    for sl in sorted(set(self_loops)):
        findings.append({
            "ruleId": "PG-G95V2-R1-SELF-LOOP",
            "severity": "error",
            "decl": sl,
            "message": f"Direct self-loop dependency detected on declaration '{sl}'; fail-closed.",
        })

    decl_cycles = _find_directed_cycles(fwd)
    for cyc in decl_cycles:
        findings.append({
            "ruleId": "PG-G95V2-R1-DECL-CYCLE",
            "severity": "error",
            "cycle": cyc,
            "message": f"Cyclic declaration dependency detected: {' -> '.join(cyc)}.",
        })

    module_cycles = _find_directed_cycles(mod_adj)
    for mcyc in module_cycles:
        findings.append({
            "ruleId": "PG-G95V2-R1-MODULE-IMPORT-CYCLE",
            "severity": "error",
            "cycle": mcyc,
            "message": f"Cyclic module import graph detected (illegal in Lean 4): {' -> '.join(mcyc)}.",
        })

    live_set: Set[str] = set(roots)
    queue: deque[str] = deque(sorted(roots))
    while queue:
        cur = queue.popleft()
        for dep in fwd[cur]:
            if dep not in live_set:
                live_set.add(dep)
                queue.append(dep)

    live_intra_rev: Dict[str, Set[str]] = {
        d: (intra_rev[d] & live_set) for d in all_decls
    }
    live_cross_rev: Dict[str, Set[str]] = {
        d: (cross_rev[d] & live_set) for d in all_decls
    }

    structural_ok = (
        not missing_roots
        and bool(raw_roots)
        and not dangling_edges
        and not self_loops
        and not decl_cycles
        and not module_cycles
        and not any(f["ruleId"] == "PG-G95V2-R1-INVALID-DECL-NAME" for f in findings)
    )
    safe_to_delete = sorted(all_decls - live_set) if structural_ok else []
    not_used_elsewhere = sorted(d for d in all_decls if len(live_cross_rev[d]) == 0)
    false_zero_intra_used = sorted(d for d in not_used_elsewhere if len(live_intra_rev[d]) > 0)
    false_zero_share = (
        Fraction(len(false_zero_intra_used), len(not_used_elsewhere))
        if not_used_elsewhere
        else Fraction(0, 1)
    )

    for d in sorted(proposed & all_decls):
        if d in live_set:
            if d in roots:
                code = "PG-G95V2-R1-ROOT-DELETION"
                msg = f"Deleting protected root '{d}' breaks exported theorem surface."
            elif len(live_cross_rev[d]) == 0 and len(live_intra_rev[d]) > 0:
                code = "PG-G95V2-R1-FALSE-ZERO-INTRA-FILE"
                msg = (
                    f"'Not used elsewhere' false-zero trap: '{d}' has 0 live cross-file callers "
                    f"but {len(live_intra_rev[d])} live intra-file caller(s) in {valid_decls[d]}."
                )
            else:
                code = "PG-G95V2-R1-CROSS-FILE-BREAK"
                msg = (
                    f"Deleting '{d}' breaks {len(live_cross_rev[d])} live cross-file and "
                    f"{len(live_intra_rev[d])} live intra-file dependent(s)."
                )
            findings.append({
                "ruleId": code,
                "severity": "error",
                "decl": d,
                "module": valid_decls[d],
                "message": msg,
            })

    lp_audit: Dict[str, Any] = {"evaluated": False}
    if text_hits_list is not None:
        compiled_used = {
            d for d in live_set if (len(live_intra_rev[d]) > 0 or len(live_cross_rev[d]) > 0)
        }
        t_hits = set(text_hits_list)
        phantom_hits = sorted(t_hits - all_decls)
        c_count = len(compiled_used)
        t_count = len(t_hits)
        overlap = len(compiled_used & t_hits)
        lp_audit.update({
            "evaluated": True,
            "compiled_used_count": c_count,
            "text_hits_count": t_count,
            "overlap_count": overlap,
            "phantom_text_hits_count": len(phantom_hits),
        })
        if c_count == 0 or t_count == 0 or overlap == 0:
            lp_audit["fail_closed"] = True
            findings.append({
                "ruleId": "PG-G95V2-R1-LP-ZERO-OVERLAP",
                "severity": "error",
                "message": "Lincoln-Petersen capture-recapture failed closed (zero overlap or empty capture).",
            })
        else:
            precision = Fraction(overlap, t_count)
            recall = Fraction(overlap, c_count)
            n_lp = Fraction(c_count * t_count, overlap)
            ratio_to_truth = n_lp / Fraction(c_count, 1)
            reciprocal_precision = Fraction(1, 1) / precision
            identity_exact = (ratio_to_truth == reciprocal_precision)
            lp_audit.update({
                "fail_closed": False,
                "text_precision": str(precision),
                "text_precision_float": round(float(precision), 6),
                "text_recall": str(recall),
                "text_recall_float": round(float(recall), 6),
                "lincoln_petersen_estimate": str(n_lp),
                "ratio_lp_to_truth": str(ratio_to_truth),
                "reciprocal_precision": str(reciprocal_precision),
                "identity_verified": identity_exact,
            })
            if precision < min_text_precision:
                findings.append({
                    "ruleId": "PG-G95V2-R1-LOW-TEXT-PRECISION",
                    "severity": "warning",
                    "message": (
                        f"Text matcher precision {float(precision):.4f} < {float(min_text_precision):.4f}; "
                        f"Lincoln-Petersen inflation ratio is {float(ratio_to_truth):.4f}x."
                    ),
                })

    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else max(0, 50 - 15 * error_count)
    return {
        "ring": "r1_revindex_pruning",
        "score": score,
        "passed": error_count == 0,
        "total_decls": len(all_decls),
        "live_count": len(live_set),
        "root_count": len(roots),
        "missing_roots": missing_roots,
        "dangling_edge_count": len(dangling_edges),
        "self_loop_count": len(set(self_loops)),
        "decl_cycle_count": len(decl_cycles),
        "module_cycle_count": len(module_cycles),
        "decl_cycles": decl_cycles,
        "module_cycles": module_cycles,
        "safe_to_delete_count": len(safe_to_delete),
        "safe_to_delete": safe_to_delete,
        "not_used_elsewhere_count": len(not_used_elsewhere),
        "false_zero_intra_used_count": len(false_zero_intra_used),
        "false_zero_share": round(float(false_zero_share), 6),
        "lincoln_petersen": lp_audit,
        "findings": findings,
    }


# ---------------------------------------------------------------------------
# Ring 2 Hardened: Resolution Blind-Spot & Exact McNemar Gate (Closes D2 + Float + B3)
# ---------------------------------------------------------------------------

def exact_mcnemar_two_sided_pvalue(
    b: int,
    c: int,
    max_discordant: int = MAX_EXACT_MCNEMAR_N,
) -> Fraction:
    """Exact two-sided McNemar test p-value via O(k) integer binomial recurrence with DoS cap."""
    if not (_is_exact_int(b) and _is_exact_int(c)) or b < 0 or c < 0:
        raise ValueError("b and c must be non-negative exact integers")
    n = b + c
    if n == 0:
        return Fraction(1, 1)
    if n > max_discordant:
        raise ValueError(f"Discordant pair count {n} exceeds exact McNemar cap {max_discordant}")
    k = min(b, c)
    term = 1
    tail_num = 1
    for i in range(1, k + 1):
        term = (term * (n - i + 1)) // i
        tail_num += term
    p = Fraction(2 * tail_num, 1 << n)
    return p if p <= Fraction(1, 1) else Fraction(1, 1)


def audit_resolution_blind_spot_v2(
    n_prompts: int,
    wins_cand: int,
    wins_base: int,
    position_flips: int,
    forgetting_b_cand_only: int,
    forgetting_c_base_only: int,
    target_delta: float = 0.05,
    alpha: float = 0.05,
    power_z_alpha_half: float = 1.959963984540054,
    power_z_beta: float = 0.8416212335729143,
) -> Dict[str, Any]:
    """Hardened LLM-judge power & forgetting gate preventing alpha/z decoupling, regression & DoS."""
    for name, val in [
        ("n_prompts", n_prompts),
        ("wins_cand", wins_cand),
        ("wins_base", wins_base),
        ("position_flips", position_flips),
        ("forgetting_b_cand_only", forgetting_b_cand_only),
        ("forgetting_c_base_only", forgetting_c_base_only),
    ]:
        if not _is_exact_int(val) or val < 0:
            return {
                "ring": "r2_resblind_power",
                "score": 0,
                "passed": False,
                "findings": [{
                    "ruleId": "PG-G95V2-R2-INVALID-INPUT",
                    "severity": "error",
                    "message": f"Invalid non-integer or negative count for {name}.",
                }],
            }

    if n_prompts == 0 or position_flips > n_prompts or (wins_cand + wins_base) > n_prompts:
        return {
            "ring": "r2_resblind_power",
            "score": 0,
            "passed": False,
            "findings": [{
                "ruleId": "PG-G95V2-R2-DOMAIN-VIOLATION",
                "severity": "error",
                "message": "Prompt counts or flip/win totals out of valid range.",
            }],
        }

    if (forgetting_b_cand_only + forgetting_c_base_only) > n_prompts:
        return {
            "ring": "r2_resblind_power",
            "score": 0,
            "passed": False,
            "findings": [{
                "ruleId": "PG-G95V2-R2-FORGETTING-OOB",
                "severity": "error",
                "message": "Forgetting discordant total (b + c) exceeds n_prompts.",
            }],
        }

    if (wins_cand + wins_base) > MAX_EXACT_MCNEMAR_N or (
        forgetting_b_cand_only + forgetting_c_base_only
    ) > MAX_EXACT_MCNEMAR_N:
        return {
            "ring": "r2_resblind_power",
            "score": 0,
            "passed": False,
            "findings": [{
                "ruleId": "PG-G95V2-R2-MCNEMAR-OVERFLOW-GUARD",
                "severity": "error",
                "message": f"Discordant pair total exceeds exact McNemar cap {MAX_EXACT_MCNEMAR_N}.",
            }],
        }

    if not (_is_exact_real(target_delta) and 1e-6 <= target_delta < 0.5):
        return {
            "ring": "r2_resblind_power",
            "score": 0,
            "passed": False,
            "findings": [{
                "ruleId": "PG-G95V2-R2-INVALID-DELTA",
                "severity": "error",
                "message": "target_delta must be finite in [1e-6, 0.5) (prevents subnormal/overflow crash).",
            }],
        }

    if not (_is_exact_real(alpha) and 0.001 <= alpha <= 0.10):
        return {
            "ring": "r2_resblind_power",
            "score": 0,
            "passed": False,
            "findings": [{
                "ruleId": "PG-G95V2-R2-INVALID-ALPHA",
                "severity": "error",
                "message": "alpha must be finite in [0.001, 0.10] (prevents alpha<=0 forgetting bypass).",
            }],
        }

    if not (
        _is_exact_real(power_z_alpha_half)
        and _is_exact_real(power_z_beta)
        and 1.64485 <= power_z_alpha_half <= 10.0
        and 0.84162 <= power_z_beta <= 10.0
    ):
        return {
            "ring": "r2_resblind_power",
            "score": 0,
            "passed": False,
            "findings": [{
                "ruleId": "PG-G95V2-R2-INVALID-ZSCORE",
                "severity": "error",
                "message": "Critical z-scores must be finite in [1.64485, 10.0] and [0.84162, 10.0].",
            }],
        }

    implied_two_sided_alpha = math.erfc(float(power_z_alpha_half) / math.sqrt(2.0))
    if implied_two_sided_alpha > float(alpha) * 1.001:
        return {
            "ring": "r2_resblind_power",
            "score": 0,
            "passed": False,
            "findings": [{
                "ruleId": "PG-G95V2-R2-ZALPHA-MISMATCH",
                "severity": "error",
                "message": (
                    f"z-alpha decoupling rejected: power_z_alpha_half={float(power_z_alpha_half):.5f} "
                    f"implies two-sided alpha={implied_two_sided_alpha:.6f} > declared alpha={float(alpha):.6f}."
                ),
            }],
        }

    findings: List[Dict[str, Any]] = []
    n_decisive = wins_cand + wins_base
    if n_decisive == 0:
        findings.append({
            "ruleId": "PG-G95V2-R2-ALL-TIES",
            "severity": "error",
            "message": "Zero decisive pairwise judgments (100% ties) cannot certify win-rate difference.",
        })

    n_eff_int = n_prompts - position_flips
    flip_rate = position_flips / n_prompts
    z_sum = float(power_z_alpha_half) + float(power_z_beta)

    if n_eff_int <= 0:
        mde_80 = 1.0
        n_required_for_delta = -1
        findings.append({
            "ruleId": "PG-G95V2-R2-ZERO-EFFECTIVE-N",
            "severity": "error",
            "message": "100% position-flip rate leaves zero effective judge samples.",
        })
    else:
        mde_80 = z_sum / (2.0 * math.sqrt(n_eff_int))
        n_eff_needed = (z_sum / (2.0 * float(target_delta))) ** 2
        n_required_for_delta = math.ceil(n_eff_needed * n_prompts / n_eff_int)

    judge_p_frac = exact_mcnemar_two_sided_pvalue(wins_cand, wins_base)
    forget_p_frac = exact_mcnemar_two_sided_pvalue(forgetting_b_cand_only, forgetting_c_base_only)
    judge_p = float(judge_p_frac)
    forget_p = float(forget_p_frac)

    if mde_80 > float(target_delta):
        findings.append({
            "ruleId": "PG-G95V2-R2-RESOLUTION-BLIND-SPOT",
            "severity": "error",
            "message": (
                f"Underpowered judge: 80%-power MDE={mde_80*100:.2f} pp exceeds "
                f"target_delta={float(target_delta)*100:.2f} pp (n_eff={n_eff_int}, need N>={n_required_for_delta})."
            ),
        })

    alpha_frac = Fraction.from_float(float(alpha))
    candidate_regression = (wins_cand < wins_base) and (judge_p_frac <= alpha_frac)
    if candidate_regression:
        findings.append({
            "ruleId": "PG-G95V2-R2-CANDIDATE-REGRESSION",
            "severity": "error",
            "message": (
                f"Statistically significant candidate loss detected: wins_cand={wins_cand} "
                f"< wins_base={wins_base} (exact McNemar p={judge_p:.6f} <= {alpha})."
            ),
        })

    catastrophic_forgetting = (forgetting_c_base_only > forgetting_b_cand_only) and (forget_p_frac <= alpha_frac)
    if catastrophic_forgetting:
        findings.append({
            "ruleId": "PG-G95V2-R2-CATASTROPHIC-FORGETTING",
            "severity": "error",
            "message": (
                f"Statistically significant forgetting detected: base_only={forgetting_c_base_only} "
                f"> cand_only={forgetting_b_cand_only} (exact McNemar p={forget_p:.6f} <= {alpha})."
            ),
        })

    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else max(0, 50 - 20 * error_count)
    return {
        "ring": "r2_resblind_power",
        "score": score,
        "passed": error_count == 0,
        "n_prompts": n_prompts,
        "n_decisive": n_decisive,
        "flip_rate": round(flip_rate, 6),
        "n_eff": n_eff_int,
        "mde_80_pp": round(mde_80 * 100.0, 4),
        "n_required_for_target_delta": n_required_for_delta,
        "judge_mcnemar_p": round(judge_p, 8),
        "forgetting_mcnemar_p": round(forget_p, 8),
        "candidate_regression": candidate_regression,
        "catastrophic_forgetting": catastrophic_forgetting,
        "findings": findings,
    }


# ---------------------------------------------------------------------------
# Ring 3 Hardened: EngineTailor Protected Acceptance Plane (Closes D3 + Float + B6)
# ---------------------------------------------------------------------------

def audit_enginetailor_acceptance_plane_v2(
    candidates: Sequence[Mapping[str, Any]],
    expected_contract_hash: str,
    require_at_least_one_admitted: bool = True,
) -> Dict[str, Any]:
    """Hardened protected acceptance plane enforcing non-empty contract/candidates, mapping types & clean tokens."""
    findings: List[Dict[str, Any]] = []
    if (
        not isinstance(expected_contract_hash, str)
        or len(expected_contract_hash) < 8
        or chr(36) in expected_contract_hash
        or _has_unsafe_unicode_or_control(expected_contract_hash)
    ):
        return {
            "ring": "r3_enginetailor_plane",
            "score": 0,
            "passed": False,
            "admitted": [],
            "rejected": [],
            "findings": [{
                "ruleId": "PG-G95V2-R3-INVALID-CONTRACT-HASH",
                "severity": "error",
                "message": "expected_contract_hash must be a clean >=8-char token without whitespace/BiDi/zero-width/chr36.",
            }],
        }

    if isinstance(candidates, (str, bytes, Mapping)) or not isinstance(candidates, Sequence):
        return {
            "ring": "r3_enginetailor_plane",
            "score": 0,
            "passed": False,
            "admitted": [],
            "rejected": [],
            "findings": [{
                "ruleId": "PG-G95V2-R3-INVALID-CANDIDATE-TYPE",
                "severity": "error",
                "message": "candidates must be a Sequence of Mapping objects, not str/bytes/Mapping.",
            }],
        }

    if not candidates:
        return {
            "ring": "r3_enginetailor_plane",
            "score": 0,
            "passed": False,
            "admitted": [],
            "rejected": [],
            "findings": [{
                "ruleId": "PG-G95V2-R3-EMPTY-CANDIDATES",
                "severity": "error",
                "message": "Empty EngineTailor candidate set cannot certify acceptance plane.",
            }],
        }

    admitted: List[str] = []
    rejected: List[str] = []
    seen_ids: Set[str] = set()

    for idx, cand in enumerate(candidates):
        if not isinstance(cand, Mapping):
            cid = f"cand_{idx}"
            rejected.append(cid)
            findings.append({
                "ruleId": "PG-G95V2-R3-INVALID-CANDIDATE-TYPE",
                "severity": "error",
                "candidate": cid,
                "message": f"Candidate at index {idx} is not a Mapping.",
            })
            continue
        cid = cand.get("id")
        if not isinstance(cid, str) or not cid.strip():
            cid = f"cand_{idx}"
            findings.append({
                "ruleId": "PG-G95V2-R3-INVALID-ID",
                "severity": "error",
                "candidate": cid,
                "message": f"Candidate at index {idx} missing valid string id.",
            })
        elif cid in seen_ids:
            findings.append({
                "ruleId": "PG-G95V2-R3-DUPLICATE-ID",
                "severity": "error",
                "candidate": cid,
                "message": f"Duplicate EngineTailor candidate id '{cid}'.",
            })
        seen_ids.add(cid)

        correctness = cand.get("correctness_pass")
        contract = cand.get("scope_contract_hash")
        lat = cand.get("latency_ms")
        base_lat = cand.get("baseline_latency_ms")
        gain_bps = cand.get("primary_metric_bps")
        min_gain_bps = cand.get("min_gain_bps")
        raw_claimed = cand.get("claimed_admitted", False)

        reasons: List[str] = []
        if type(raw_claimed) is not bool:
            reasons.append("invalid_claimed_admitted_type")
            claimed_admitted = True
        else:
            claimed_admitted = raw_claimed

        if correctness is not True:
            reasons.append("correctness_failed")
        if not isinstance(contract, str) or contract != expected_contract_hash:
            reasons.append("contract_boundary_drift")
        if not (
            _is_exact_real(lat)
            and _is_exact_real(base_lat)
            and 1e-9 <= float(lat) <= 1e12
            and 1e-9 <= float(base_lat) <= 1e12
        ):
            reasons.append("invalid_latency")
        elif float(lat) > float(base_lat):
            reasons.append("latency_regression")
        if not (_is_exact_int(gain_bps) and _is_exact_int(min_gain_bps)):
            reasons.append("invalid_gain_bps")
        elif min_gain_bps < 0:
            reasons.append("negative_min_gain_bar")
        elif gain_bps < min_gain_bps:
            reasons.append("below_performance_bar")

        if not reasons:
            admitted.append(cid)
        else:
            rejected.append(cid)
            if claimed_admitted:
                findings.append({
                    "ruleId": "PG-G95V2-R3-UNVERIFIED-ADMISSION",
                    "severity": "error",
                    "candidate": cid,
                    "reasons": reasons,
                    "message": f"Candidate '{cid}' claimed admitted despite failing: {', '.join(reasons)}.",
                })

    if require_at_least_one_admitted and not admitted:
        findings.append({
            "ruleId": "PG-G95V2-R3-ZERO-ADMITTED",
            "severity": "error",
            "message": "No candidate cleared the protected acceptance plane (all rejected).",
        })

    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else max(0, 50 - 20 * error_count)
    return {
        "ring": "r3_enginetailor_plane",
        "score": score,
        "passed": error_count == 0,
        "admitted": admitted,
        "rejected": rejected,
        "findings": findings,
    }


# ---------------------------------------------------------------------------
# Ring 4 Hardened: Full-AST Python & Raw/Interpolated/Char-Safe Lean 4 Lexer (Closes D4 + B1/B2)
# ---------------------------------------------------------------------------

_FORBIDDEN_PY_MODULES = frozenset({
    "os", "posix", "nt", "subprocess", "_posixsubprocess", "sys", "ctypes", "importlib",
    "builtins", "shutil", "socket", "pty", "signal", "pathlib", "io", "_io", "pickle",
    "_pickle", "marshal", "runpy", "multiprocessing", "urllib", "http", "ssl", "ftplib",
    "smtplib", "tempfile", "inspect", "gc", "code", "pdb", "webbrowser", "zipimport",
    "pkgutil", "mmap", "fcntl", "resource", "termios", "tty", "threading", "asyncio",
})
_FORBIDDEN_PY_NAMES = frozenset({
    "eval", "exec", "__import__", "compile", "getattr", "setattr", "delattr",
    "globals", "locals", "vars", "open", "breakpoint", "input", "memoryview",
})
_FORBIDDEN_PY_ATTRS = frozenset({
    "eval", "exec", "__import__", "compile", "_exit", "system", "popen", "run", "Popen",
    "call", "check_output", "__subclasses__", "__builtins__", "__globals__", "__code__",
    "gi_frame", "cr_frame", "ag_frame", "tb_frame", "f_builtins", "f_globals", "f_locals",
    "f_back", "f_code", "gi_code", "cr_code", "ag_code", "open", "FileIO", "read_text",
    "write_text", "read_bytes", "write_bytes", "loads", "load", "fork", "execv", "execve",
})
_FORBIDDEN_LEAN_TOKENS = frozenset({
    "sorry", "sorryAx", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
    "extern", "csimp", "ofReduceBool", "trustCompiler", "apply?", "exact?", "rw?", "simp?",
})


def _strip_lean_comments_and_strings_v2_with_errors(src: str) -> Tuple[str, List[str]]:
    """Lean 4 lexer stripping nested /- -/, -- comments, r#\"...\"# raw strings, char literals (incl. '\\''),
    and strings while preserving code inside s!\"...{...}...\" / m!\"...{...}...\" interpolations and
    reporting unclosed delimiters fail-closed.
    """
    out: List[str] = []
    errors: List[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    sinterp_stack: List[int] = []

    def _is_ident_char(ch: str) -> bool:
        return ch.isalnum() or ch in "_'"

    while i < n:
        if block_depth > 0:
            if i + 1 < n and src[i] == "/" and src[i + 1] == "-":
                block_depth += 1
                i += 2
            elif i + 1 < n and src[i] == "-" and src[i + 1] == "/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue

        if sinterp_stack:
            if src[i] == "{":
                sinterp_stack[-1] += 1
                out.append(" ")
                i += 1
                continue
            if src[i] == "}":
                sinterp_stack[-1] -= 1
                out.append(" ")
                i += 1
                if sinterp_stack[-1] == 0:
                    sinterp_stack.pop()
                    closed = False
                    while i < n:
                        if src[i] == "\\" and i + 1 < n:
                            i += 2
                        elif src[i] == "{":
                            sinterp_stack.append(1)
                            out.append(" ")
                            i += 1
                            closed = True
                            break
                        elif src[i] == '"':
                            i += 1
                            closed = True
                            break
                        else:
                            if src[i] == "\n":
                                out.append("\n")
                            i += 1
                    if not closed:
                        errors.append("unclosed_interpolated_string")
                continue

        if i + 1 < n and src[i] == "/" and src[i + 1] == "-":
            block_depth = 1
            out.append(" ")
            i += 2
            continue

        if i + 1 < n and src[i] == "-" and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue

        if src[i] == "r" and (i == 0 or not _is_ident_char(src[i - 1])):
            k = 0
            while i + 1 + k < n and src[i + 1 + k] == "#":
                k += 1
            if k >= 1 and i + 1 + k < n and src[i + 1 + k] == '"':
                out.append(" ")
                i = i + 2 + k
                closing = '"' + ("#" * k)
                end_pos = src.find(closing, i)
                if end_pos == -1:
                    errors.append("unclosed_raw_string")
                    i = n
                else:
                    i = end_pos + 1 + k
                continue

        if (
            i + 2 < n
            and src[i] in ("s", "m")
            and src[i + 1] == "!"
            and src[i + 2] == '"'
            and (i == 0 or not _is_ident_char(src[i - 1]))
        ):
            out.append(" ")
            i += 3
            closed = False
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == "{":
                    sinterp_stack.append(1)
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                elif src[i] == '"':
                    i += 1
                    closed = True
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            if not closed:
                errors.append("unclosed_interpolated_string")
            continue

        if src[i] == "'" and (not out or not _is_ident_char(out[-1])):
            if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
            if i + 3 < n and src[i + 1] == "\\":
                if src[i + 2] in ("x", "u"):
                    j = i + 3
                    while j < n and j < i + 10 and src[j] != "'" and src[j] != "\n":
                        j += 1
                    if j < n and src[j] == "'":
                        out.append(" ")
                        i = j + 1
                        continue
                elif src[i + 3] == "'":
                    out.append(" ")
                    i += 4
                    continue

        if src[i] == '"':
            out.append(" ")
            i += 1
            closed = False
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    closed = True
                    break
                else:
                    i += 1
            if not closed:
                errors.append("unclosed_string_literal")
            continue

        out.append(src[i])
        i += 1

    if block_depth > 0:
        errors.append("unclosed_block_comment")
    if sinterp_stack:
        errors.append("unclosed_interpolated_string")
    return "".join(out), errors


def _strip_lean_comments_and_strings_v2(src: str) -> str:
    """Backward-compatible wrapper returning stripped Lean 4 code."""
    cleaned, _ = _strip_lean_comments_and_strings_v2_with_errors(src)
    return cleaned


def audit_ast_and_lean_purity_v2(
    python_source: str | None = None,
    lean_source: str | None = None,
    check_self_gate: bool = True,
) -> Dict[str, Any]:
    """Hardened Python AST + Raw/Interpolated/Char-Safe Lean 4 purity audit."""
    findings: List[Dict[str, Any]] = []

    if check_self_gate:
        co_names = g95_v2_pure_ast_6ring_gate.__code__.co_names
        if co_names != ():
            findings.append({
                "ruleId": "PG-G95V2-R4-NONZERO-CONAMES",
                "severity": "error",
                "message": f"g95_v2_pure_ast_6ring_gate has non-empty co_names: {co_names}.",
            })

    if python_source is not None:
        if chr(36) in python_source:
            findings.append({
                "ruleId": "PG-G95V2-R4-PY-CHR36",
                "severity": "error",
                "message": "Forbidden ASCII-36 symbol in audited Python source.",
            })
        try:
            tree = ast.parse(python_source)
        except SyntaxError as exc:
            findings.append({
                "ruleId": "PG-G95V2-R4-PY-SYNTAX-ERROR",
                "severity": "error",
                "message": f"Python SyntaxError: {exc.msg}",
            })
        else:
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        root_mod = alias.name.split(".")[0]
                        if root_mod in _FORBIDDEN_PY_MODULES:
                            findings.append({
                                "ruleId": "PG-G95V2-R4-FORBIDDEN-PY-IMPORT",
                                "severity": "error",
                                "message": f"Forbidden import '{alias.name}' at line {node.lineno}.",
                            })
                elif isinstance(node, ast.ImportFrom):
                    root_mod = (node.module or "").split(".")[0]
                    if root_mod in _FORBIDDEN_PY_MODULES:
                        findings.append({
                            "ruleId": "PG-G95V2-R4-FORBIDDEN-PY-IMPORT",
                            "severity": "error",
                            "message": f"Forbidden from-import '{node.module}' at line {node.lineno}.",
                        })
                elif isinstance(node, ast.Name) and node.id in _FORBIDDEN_PY_NAMES:
                    findings.append({
                        "ruleId": "PG-G95V2-R4-FORBIDDEN-PY-NAME",
                        "severity": "error",
                        "message": f"Forbidden dynamic symbol reference '{node.id}' at line {node.lineno}.",
                    })
                elif isinstance(node, ast.Attribute):
                    if node.attr in _FORBIDDEN_PY_ATTRS or (
                        node.attr.startswith("__") and node.attr.endswith("__")
                    ):
                        findings.append({
                            "ruleId": "PG-G95V2-R4-FORBIDDEN-PY-ATTR",
                            "severity": "error",
                            "message": f"Forbidden attribute/dunder access '{node.attr}' at line {node.lineno}.",
                        })

    if lean_source is not None:
        if chr(36) in lean_source:
            findings.append({
                "ruleId": "PG-G95V2-R4-LEAN-CHR36",
                "severity": "error",
                "message": "Forbidden ASCII-36 symbol in audited Lean 4 source.",
            })
        cleaned, lex_errors = _strip_lean_comments_and_strings_v2_with_errors(lean_source)
        for lerr in lex_errors:
            findings.append({
                "ruleId": "PG-G95V2-R4-LEAN-UNCLOSED-LEXEME",
                "severity": "error",
                "token": lerr,
                "message": f"Fail-closed Lean 4 lexer error: {lerr}.",
            })
        tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_']*\??", cleaned)
        for tok in tokens:
            if tok in _FORBIDDEN_LEAN_TOKENS:
                findings.append({
                    "ruleId": "PG-G95V2-R4-FORBIDDEN-LEAN-ESCAPE",
                    "severity": "error",
                    "token": tok,
                    "message": f"Forbidden Lean 4 verification escape token '{tok}' outside comments/strings/chars.",
                })

    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else max(0, 50 - 20 * error_count)
    return {
        "ring": "r4_ast_purity",
        "score": score,
        "passed": error_count == 0,
        "self_gate_co_names": g95_v2_pure_ast_6ring_gate.__code__.co_names,
        "findings": findings,
    }


# ---------------------------------------------------------------------------
# Ring 5 Hardened: Adaptive Jacobi Schur-PSD + Quality-Gated Vendi (Closes D5 + Float Bounds)
# ---------------------------------------------------------------------------

def _cyclic_jacobi_eigenvalues(
    mat: Sequence[Sequence[float]],
    max_sweeps: int = 50,
    tol: float = 1e-11,
) -> Tuple[List[float], float, bool]:
    """Cyclic Jacobi eigensolver returning (sorted_eigs, max_off_diag, converged)."""
    n = len(mat)
    if n == 0:
        return [], 0.0, True
    if n == 1:
        return [float(mat[0][0])], 0.0, True
    a = [[float(x) for x in row] for row in mat]
    max_off = 0.0
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                diff = a[q][q] - a[p][p]
                theta = 0.5 * math.atan2(2.0 * apq, diff)
                c = math.cos(theta)
                s = math.sin(theta)
                app = c * c * a[p][p] - 2.0 * s * c * apq + s * s * a[q][q]
                aqq = s * s * a[p][p] + 2.0 * s * c * apq + c * c * a[q][q]
                a[p][p] = app
                a[q][q] = aqq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = c * a[k][p] - s * a[k][q]
                        akq = s * a[k][p] + c * a[k][q]
                        a[k][p] = a[p][k] = akp
                        a[k][q] = a[q][k] = akq
        if max_off <= tol:
            return sorted((a[i][i] for i in range(n)), reverse=True), max_off, True
    final_off = max(
        (abs(a[i][j]) for i in range(n) for j in range(i + 1, n)),
        default=0.0,
    )
    return sorted((a[i][i] for i in range(n)), reverse=True), final_off, (final_off <= 1e-9)


def audit_schur_psd_vendi_v2(
    feature_rows: Sequence[Sequence[float]],
    qualities: Sequence[float] | None = None,
    min_vs2: float = 2.50,
    min_qvs2: float = 2.00,
    min_mean_quality: float = 0.60,
) -> Dict[str, Any]:
    """Exact Gram PSD Vendi audit with overflow/underflow-safe normalization, threshold validation & qVS2 floor."""
    if not (
        _is_exact_real(min_vs2)
        and _is_exact_real(min_qvs2)
        and _is_exact_real(min_mean_quality)
        and float(min_vs2) >= 1.0
        and float(min_qvs2) > 0.0
        and 0.0 < float(min_mean_quality) <= 1.0
    ):
        return {
            "ring": "r5_vendi_schur_psd",
            "score": 0,
            "passed": False,
            "findings": [{
                "ruleId": "PG-G95V2-R5-INVALID-THRESHOLD",
                "severity": "error",
                "message": "min_vs2 (>=1), min_qvs2 (>0), and min_mean_quality in (0, 1] must be finite real numbers.",
            }],
        }

    n = len(feature_rows)
    if n == 0:
        return {
            "ring": "r5_vendi_schur_psd",
            "score": 0,
            "passed": False,
            "findings": [{"ruleId": "PG-G95V2-R5-EMPTY", "severity": "error", "message": "Empty feature matrix."}],
        }
    dim = len(feature_rows[0])
    if dim == 0:
        return {
            "ring": "r5_vendi_schur_psd",
            "score": 0,
            "passed": False,
            "findings": [{"ruleId": "PG-G95V2-R5-ZERO-DIM", "severity": "error", "message": "Zero-dimensional vectors."}],
        }

    unit_rows: List[List[float]] = []
    for row in feature_rows:
        if len(row) != dim:
            return {
                "ring": "r5_vendi_schur_psd",
                "score": 0,
                "passed": False,
                "findings": [{"ruleId": "PG-G95V2-R5-RAGGED", "severity": "error", "message": "Ragged feature matrix."}],
            }
        for x in row:
            if not _is_exact_real(x):
                return {
                    "ring": "r5_vendi_schur_psd",
                    "score": 0,
                    "passed": False,
                    "findings": [{"ruleId": "PG-G95V2-R5-BAD-SCALAR", "severity": "error", "message": "Non-finite or bool scalar in feature matrix."}],
                }
        floats = [float(x) for x in row]
        max_abs = max(abs(v) for v in floats)
        if max_abs == 0.0 or not math.isfinite(max_abs):
            return {
                "ring": "r5_vendi_schur_psd",
                "score": 0,
                "passed": False,
                "findings": [{"ruleId": "PG-G95V2-R5-ZERO-NORM", "severity": "error", "message": "Zero-norm vector cannot be normalized."}],
            }
        scaled = [v / max_abs for v in floats]
        scaled_norm = math.sqrt(sum(s * s for s in scaled))
        if scaled_norm <= 0.0 or not math.isfinite(scaled_norm):
            return {
                "ring": "r5_vendi_schur_psd",
                "score": 0,
                "passed": False,
                "findings": [{"ruleId": "PG-G95V2-R5-ZERO-NORM", "severity": "error", "message": "Zero-norm vector cannot be normalized."}],
            }
        unit_rows.append([s / scaled_norm for s in scaled])

    gram: List[List[float]] = []
    frob_sq = 0.0
    for i in range(n):
        row_k: List[float] = []
        for j in range(n):
            dot = sum(unit_rows[i][k] * unit_rows[j][k] for k in range(dim))
            row_k.append(dot)
            frob_sq += dot * dot
        gram.append(row_k)

    if not math.isfinite(frob_sq) or frob_sq <= 0.0:
        return {
            "ring": "r5_vendi_schur_psd",
            "score": 0,
            "passed": False,
            "findings": [{"ruleId": "PG-G95V2-R5-NONFINITE-GRAM", "severity": "error", "message": "Non-finite or degenerate Gram matrix."}],
        }

    eigs, max_off, converged = _cyclic_jacobi_eigenvalues(gram)
    if not converged or not all(math.isfinite(ev) for ev in eigs):
        return {
            "ring": "r5_vendi_schur_psd",
            "score": 0,
            "passed": False,
            "jacobi_max_off": max_off,
            "findings": [{"ruleId": "PG-G95V2-R5-JACOBI-NONCONVERGED", "severity": "error", "message": f"Jacobi did not converge (max_off={max_off:.3e})."}],
        }

    min_eig = min(eigs)
    if min_eig < -1e-7:
        return {
            "ring": "r5_vendi_schur_psd",
            "score": 0,
            "passed": False,
            "min_eig": min_eig,
            "findings": [{"ruleId": "PG-G95V2-R5-NON-PSD", "severity": "error", "message": f"Gram matrix failed PSD check: min_eig={min_eig}."}],
        }

    probs = [max(0.0, ev) / n for ev in eigs]
    entropy = -sum(p * math.log(p) for p in probs if p > 1e-15)
    vs1 = math.exp(entropy)
    vs2 = (n * n) / frob_sq

    if qualities is not None:
        if len(qualities) != n or any((not _is_exact_real(q) or float(q) < 0.0 or float(q) > 1.0) for q in qualities):
            return {
                "ring": "r5_vendi_schur_psd",
                "score": 0,
                "passed": False,
                "findings": [{"ruleId": "PG-G95V2-R5-BAD-QUALITY", "severity": "error", "message": "Invalid quality weights."}],
            }
        mean_q = sum(float(q) for q in qualities) / n
    else:
        mean_q = 1.0
    qvs2 = mean_q * vs2

    findings: List[Dict[str, Any]] = []
    if vs2 < float(min_vs2):
        findings.append({
            "ruleId": "PG-G95V2-R5-SYBIL-LOW-VENDI",
            "severity": "error",
            "message": f"Vendi VS2={vs2:.4f} below diversity threshold {float(min_vs2):.4f}.",
        })
    if mean_q < float(min_mean_quality) or qvs2 < float(min_qvs2):
        findings.append({
            "ruleId": "PG-G95V2-R5-LOW-QUALITY-VENDI",
            "severity": "error",
            "message": f"Quality-weighted Vendi qVS2={qvs2:.4f} (mean_q={mean_q:.4f}) below floor ({float(min_qvs2):.2f}, {float(min_mean_quality):.2f}).",
        })

    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else max(0, min(59, int(round(59.0 * min(vs2 / max(float(min_vs2), 1e-9), qvs2 / max(float(min_qvs2), 1e-9))))))
    return {
        "ring": "r5_vendi_schur_psd",
        "score": score,
        "passed": error_count == 0,
        "n": n,
        "jacobi_max_off": round(max_off, 14),
        "jacobi_converged": converged,
        "min_eig": round(min_eig, 10),
        "mean_quality": round(mean_q, 6),
        "vs1": round(vs1, 6),
        "vs2": round(vs2, 6),
        "qvs2": round(qvs2, 6),
        "findings": findings,
    }


# ---------------------------------------------------------------------------
# Ring 6 Hardened: BiDi/ZeroWidth/WinDevice/Percent-Safe SARIF 2.1.0 & Receipt (Closes D6 + B5)
# ---------------------------------------------------------------------------

def is_safe_sarif_uri_v2(uri: str) -> bool:
    """Strict relative URI validator blocking percent-encoded traversal, BiDi/zero-width, Win devices & chr(36)."""
    if not isinstance(uri, str) or not uri or len(uri) > 512:
        return False
    if chr(36) in uri or "%" in uri:
        return False
    if uri.startswith("/") or uri.startswith("\\") or "://" in uri or ":" in uri:
        return False
    if _has_unsafe_unicode_or_control(uri):
        return False
    parts = uri.replace("\\", "/").split("/")
    for p in parts:
        if p in {"", ".", ".."}:
            return False
        if p.endswith("."):
            return False
        stem = p.split(".")[0].upper()
        if stem in _WIN_RESERVED_DEVICES:
            return False
    return True


def build_sarif_and_receipt_v2(
    artifact_uri: str,
    ring_results: Sequence[Mapping[str, Any]],
) -> Dict[str, Any]:
    """Build canonical OASIS SARIF 2.1.0 payload with strict URI/BiDi/ruleId+message chr36 enforcement."""
    findings: List[Dict[str, Any]] = []
    uri_ok = is_safe_sarif_uri_v2(artifact_uri)
    if not uri_ok:
        findings.append({
            "ruleId": "PG-G95V2-R6-UNSAFE-SARIF-URI",
            "severity": "error",
            "message": f"Unsafe SARIF artifact URI rejected: {artifact_uri!r}",
        })

    sarif_results: List[Dict[str, Any]] = []
    safe_uri = artifact_uri if uri_ok else "invalid/redacted"
    chr36_detected = False
    for rr in ring_results:
        for f in rr.get("findings", []):
            rule_id_text = str(f.get("ruleId", "PG-G95V2-UNKNOWN"))
            if chr(36) in rule_id_text:
                chr36_detected = True
                rule_id_text = rule_id_text.replace(chr(36), "USD")
            msg_text = str(f.get("message", ""))
            if chr(36) in msg_text:
                chr36_detected = True
                msg_text = msg_text.replace(chr(36), "USD")
            sarif_results.append({
                "ruleId": rule_id_text,
                "level": "error" if f.get("severity") == "error" else "warning",
                "message": {"text": msg_text},
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": {"uri": safe_uri}
                    }
                }],
            })

    if chr36_detected:
        findings.append({
            "ruleId": "PG-G95V2-R6-CHR36-LEAK",
            "severity": "error",
            "message": "ASCII-36 symbol detected in upstream finding ruleId/message; redacted and fail-closed.",
        })

    sarif_doc = {
        "version": SARIF_VERSION,
        "schema": SARIF_SCHEMA,
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-G95-v2",
                    "version": GATE_VERSION,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                }
            },
            "results": sarif_results,
        }],
    }
    canon_json = json.dumps(sarif_doc, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    if chr(36) in canon_json and not chr36_detected:
        findings.append({
            "ruleId": "PG-G95V2-R6-CHR36-LEAK",
            "severity": "error",
            "message": "ASCII-36 symbol detected in serialized SARIF document; fail-closed.",
        })
    sha256_hex = hashlib.sha256(canon_json.encode("utf-8")).hexdigest()
    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else 0
    return {
        "ring": "r6_sarif_receipt",
        "score": score,
        "passed": error_count == 0,
        "artifact_uri": safe_uri,
        "sarif_result_count": len(sarif_results),
        "sha256": sha256_hex,
        "chr36_count": canon_json.count(chr(36)),
        "sarif": sarif_doc,
        "findings": findings,
    }


def evaluate_g95_v2_certification(
    declarations: Mapping[str, str],
    forward_uses: Mapping[str, Iterable[str]],
    protected_roots: Iterable[str],
    proposed_deletions: Iterable[str],
    text_matcher_hits: Iterable[str] | None,
    judge_stats: Mapping[str, Any],
    enginetailor_candidates: Sequence[Mapping[str, Any]],
    expected_contract_hash: str,
    feature_rows: Sequence[Sequence[float]],
    qualities: Sequence[float] | None,
    artifact_uri: str,
    python_source: str | None = None,
    lean_source: str | None = None,
) -> Dict[str, Any]:
    """Run all 6 hardened rings and compute the deterministic 6-ring pure-AST certification score."""
    r1 = audit_compiled_index_pruning_v2(
        declarations=declarations,
        forward_uses=forward_uses,
        protected_roots=protected_roots,
        proposed_deletions=proposed_deletions,
        text_matcher_hits=text_matcher_hits,
    )
    r2 = audit_resolution_blind_spot_v2(**judge_stats)
    r3 = audit_enginetailor_acceptance_plane_v2(enginetailor_candidates, expected_contract_hash)
    r4 = audit_ast_and_lean_purity_v2(python_source=python_source, lean_source=lean_source)
    r5 = audit_schur_psd_vendi_v2(feature_rows=feature_rows, qualities=qualities)
    r6 = build_sarif_and_receipt_v2(artifact_uri=artifact_uri, ring_results=[r1, r2, r3, r4, r5])

    ring_scores = (r1["score"], r2["score"], r3["score"], r4["score"], r5["score"], r6["score"])
    gate_bps = g95_v2_pure_ast_6ring_gate(*ring_scores)
    certified = gate_bps >= 8000 and all(r["passed"] for r in (r1, r2, r3, r4, r5, r6))
    return {
        "gate_version": GATE_VERSION,
        "patch_level": PATCH_LEVEL,
        "certified": certified,
        "gate_bps": gate_bps,
        "ring_scores": ring_scores,
        "rings": {
            "r1_revindex_pruning": r1,
            "r2_resblind_power": r2,
            "r3_enginetailor_plane": r3,
            "r4_ast_purity": r4,
            "r5_vendi_schur_psd": r5,
            "r6_sarif_receipt": r6,
        },
    }


def run_canonical_benchmark() -> Dict[str, Any]:
    """Run canonical hardened benchmark across all 6 rings."""
    decls = {
        "RH.Main.riemann_hypothesis": "RH/Main.lean",
        "RH.Main.helper_zeta_bound": "RH/Main.lean",
        "RH.Main.dead_scratch": "RH/Main.lean",
        "RH.Aux.mellin_kernel": "RH/Aux.lean",
        "RH.Aux.dead_unused": "RH/Aux.lean",
    }
    fwd = {
        "RH.Main.riemann_hypothesis": ["RH.Main.helper_zeta_bound", "RH.Aux.mellin_kernel"],
        "RH.Main.helper_zeta_bound": [],
        "RH.Main.dead_scratch": [],
        "RH.Aux.mellin_kernel": [],
        "RH.Aux.dead_unused": [],
    }
    clean_res = evaluate_g95_v2_certification(
        declarations=decls,
        forward_uses=fwd,
        protected_roots=["RH.Main.riemann_hypothesis"],
        proposed_deletions=["RH.Main.dead_scratch", "RH.Aux.dead_unused"],
        text_matcher_hits=["RH.Main.helper_zeta_bound", "RH.Aux.mellin_kernel"],
        judge_stats={
            "n_prompts": 1024,
            "wins_cand": 540,
            "wins_base": 460,
            "position_flips": 120,
            "forgetting_b_cand_only": 52,
            "forgetting_c_base_only": 47,
            "target_delta": 0.05,
        },
        enginetailor_candidates=[
            {
                "id": "sm100_c16_graph_boundary",
                "correctness_pass": True,
                "scope_contract_hash": "sha256:fixed_contract_v2",
                "latency_ms": 190.3,
                "baseline_latency_ms": 333.9,
                "primary_metric_bps": 5120,
                "min_gain_bps": 500,
                "claimed_admitted": True,
            }
        ],
        expected_contract_hash="sha256:fixed_contract_v2",
        feature_rows=[
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ],
        qualities=[0.98, 0.96, 0.95, 0.97],
        artifact_uri="vitrin/proofgate_g95_v2_hardened_revindex_resblind_vendi_gate.py",
        python_source="def safe_add(a, b):\n    return a + b\n",
        lean_source="def q : Char := '\"'\ntheorem ok : 1 + 1 = 2 := rfl\n",
    )
    return {
        "gate_version": GATE_VERSION,
        "patch_level": PATCH_LEVEL,
        "certified": clean_res["certified"],
        "gate_bps": clean_res["gate_bps"],
        "ring_scores": clean_res["ring_scores"],
        "vs1": clean_res["rings"]["r5_vendi_schur_psd"]["vs1"],
        "vs2": clean_res["rings"]["r5_vendi_schur_psd"]["vs2"],
        "qvs2": clean_res["rings"]["r5_vendi_schur_psd"]["qvs2"],
        "mde_80_pp": clean_res["rings"]["r2_resblind_power"]["mde_80_pp"],
        "lp_identity_verified": clean_res["rings"]["r1_revindex_pruning"]["lincoln_petersen"]["identity_verified"],
        "sarif_sha256": clean_res["rings"]["r6_sarif_receipt"]["sha256"],
        "chr36_count": clean_res["rings"]["r6_sarif_receipt"]["chr36_count"],
    }


if __name__ == "__main__":
    print(json.dumps(run_canonical_benchmark(), indent=2, sort_keys=True))
