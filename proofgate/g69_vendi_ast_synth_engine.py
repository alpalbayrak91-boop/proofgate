#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""ProofGate Gate 6.9 v2.0 Hardened (PDG + Schur-PSD Vendi + Incumbent-as-Ingredient + SARIF v2.1.0).

Task ID  : IS-AALPESS-E0EC69 (IS-K4-G69-GH-SARIF-ACTION-02)
Topic    : KONU-4-ONCU-ARGE-VITRIN
Package  : SAAT-fsporkulubu9-202611291535
Cost     : 0.0000 USD (Pure local Python stdlib AST/PDG + Jacobi PSD + RFC 8785 JCS SHA-256; 0 chr(36)).

Grounded Primary References:
  1. Friedman & Dieng (TMLR 2023), The Vendi Score: https://arxiv.org/abs/2210.02410v2
  2. Pasarkar & Dieng (AISTATS 2024), Cousins of the Vendi Score (Order-q): https://arxiv.org/abs/2310.12952v3
  3. Grabowski (2026), Spec Growth Engine (Deterministic Spec-Code Gate): https://arxiv.org/abs/2610.11725v1
  4. Jaiswal et al. (2026), Obey, Diverge, Collapse (Semantic Collapse Guard): https://arxiv.org/abs/2607.04537v1
  5. Voigt, Habeck & Giesen (2026), Syntactic + Semantic Synthesis Spaces: https://arxiv.org/abs/2604.27551v1
  6. OASIS SARIF v2.1.0 Errata 01 OS: https://docs.oasis-open.org/sarif/sarif/v2.1.0/errata01/os/sarif-v2.1.0-errata01-os-complete.html
  7. RFC 8785 JSON Canonicalization Scheme (JCS): https://www.rfc-editor.org/rfc/rfc8785
  8. AlpLab Cross-Findings: BLG-BF595DAC (Alpess 50->51 km Continuous Hinge & Veron k>=3) & BLG-DCA85F47 (CMR 8.33 SDR/kg).

Hardened Closures over FLEX-202611281302-DF8410 TASLAK_ONERI (G69-D1..D6):
  - G69-D1: Removed invalid root key ' USD schema' that breaks GitHub Code Scanning SARIF v2.1.0 JSON Schema;
            uses valid OASIS SARIF v2.1.0 root ('version' + 'runs' + 'properties') with 0 chr(36).
  - G69-D2: Replaced entrywise ReLU cosine max(0, <u_i, u_j>) (proven non-PSD on unit vectors at 0, 46, 92, 138 deg
            with lambda_min = -0.123980 < 0) by convex Schur-PSD kernel K = alpha * G_pdg + (1 - alpha) * (G_sem o G_sem).
  - G69-D3: Closed empty/comment-only candidate Vendi inflation (norm == 0 forced K_ii = 1.0); degenerate ASTs raise
            PG-G69-003 and collapse onto a shared rank-1 null basis vector.
  - G69-D4: Added Control-Flow Reachability & Dead-Branch Canonicalizer pruning post-return/raise/break/continue and
            constant-false ('if False:', 'while 0:') Sybil padding before PDG, sub-AST, and novel-operator extraction.
  - G69-D5: Closed PG-G69-003 hygiene escapes: modulo/divmod by zero ('x % 0', 'divmod(x, 0)'), static constant-folded
            zero divisors ('x / (1 - 1)', '0 ** -1'), qualified dynamic calls ('builtins.eval', 'getattr(b, "eval")'),
            and constant float overflow ('1e309').
  - G69-D6: Added GitHub Code Scanning repo-relative URI normalization, 'partialFingerprints.primaryLocationLineHash',
            GitHub Actions workflow annotations ('::error'/'::warning'), and Step Summary Markdown output.
  - G69-D7: Closed Pydantic v1 vs v2 import/runtime crashes (Field(min_length=1) ValueError & model_dump AttributeError).
"""

from __future__ import annotations

import argparse
import ast
import copy
import decimal
from decimal import Decimal, ROUND_HALF_UP
import hashlib
import json
import math
import os
import pathlib
import sys
import time
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

TOOL_NAME = "alplab-vendi-ast-synth"
TOOL_VERSION = "2.0.0"
GATE_ID = "ProofGate-6.9-v2"
SARIF_VERSION = "2.1.0"
OASIS_SARIF_SCHEMA_URI = (
    "https://docs.oasis-open.org/sarif/sarif/v2.1.0/errata01/os/schemas/sarif-schema-2.1.0.json"
)
REPO_INFORMATION_URI = "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth"

FORBIDDEN_BARE_CALLS: Set[str] = {
    "eval",
    "exec",
    "compile",
    "__import__",
    "breakpoint",
    "input",
}
FORBIDDEN_QUALIFIED_SUFFIXES: Set[str] = {
    "eval",
    "exec",
    "compile",
    "__import__",
    "system",
    "popen",
    "Popen",
    "check_output",
    "check_call",
}
FORBIDDEN_MODULES: Set[str] = {"subprocess", "ctypes", "pickle", "marshal"}

FEATURE_KEYS: Tuple[str, ...] = (
    "pdg_data_edges",
    "pdg_ctrl_edges",
    "pdg_def_nodes",
    "pdg_use_nodes",
    "ast_func_def",
    "ast_return",
    "ast_if",
    "ast_for",
    "ast_while",
    "ast_call",
    "ast_binop_add",
    "ast_binop_sub",
    "ast_binop_mult",
    "ast_binop_div",
    "ast_binop_pow",
    "ast_binop_mod",
    "ast_binop_bit",
    "ast_compare",
    "ast_boolop",
    "ast_comprehension",
    "ast_subscript",
    "ast_assign",
    "ast_constant_num",
    "ast_depth_max",
)

# Live PG17 verified anchor snapshot (2026-11-29 UTC):
# - public.alpess_shipments: 108 rows, 54 rows @ 50.00 km (50.00 USD) + 54 rows @ 51.00 km (51.20 USD) = 5464.80 USD
# - BLG-BF595DAC boundary probe: 50.25 km, k=3 Veron consolidation (1500 bps discount) = 42.76 USD (4276 cents)
# - borsalab.portfolios: 2 PAPER_ONLY portfolios (cash_usd = 115607.00 USD, slippage_bps = 8, commission_bps = 5)
# - borsalab.positions: 5 positions totaling 84525.72 USD across AAPL, MSFT, TLT, THYAO.IS
LIVE_PG17_ALPESS_BORSALAB_SNAPSHOT: Dict[str, Any] = {
    "alpess_shipments_count": 108,
    "alpess_shipments_50km_count": 54,
    "alpess_shipments_51km_count": 54,
    "alpess_shipments_total_usd": "5464.80",
    "veron_50_25km_k3_cents": 4276,
    "borsalab_portfolios_count": 2,
    "borsalab_total_cash_usd": "115607.00",
    "borsalab_positions_count": 5,
    "borsalab_positions_market_value_usd": "84525.72",
    "borsalab_positions_cents": [344283, 196574, 1474377, 3222447, 3214891],
    "borsalab_slippage_bps": 8,
    "borsalab_commission_bps": 5,
    "cmr_833_sdr_usd_per_kg_cents": 1119,
}


def assert_kural3_clean(text: str) -> None:
    """Enforce KURAL-3: zero literal ASCII 36 currency symbols anywhere in output."""
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 symbol detected.")


def sanitize_kural3(text: str) -> str:
    return text.replace(chr(36), "USD_")


def jcs_canonical_bytes(obj: Any) -> bytes:
    """RFC 8785 JCS deterministic canonical JSON serialization."""
    rendered = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_clean(rendered)
    return rendered.encode("utf-8")


def sha256_jcs(obj: Any) -> str:
    return hashlib.sha256(jcs_canonical_bytes(obj)).hexdigest()


def normalize_repo_relative_uri(raw_uri: str, fallback_uri: str = "candidates/candidate.py") -> str:
    """Normalize artifact URI to a safe repo-relative POSIX path for GitHub Code Scanning."""
    cleaned = (raw_uri or "").strip().replace("\\", "/")
    while cleaned.startswith("/"):
        cleaned = cleaned[1:]
    if not cleaned:
        return fallback_uri
    parts = [p for p in pathlib.PurePosixPath(cleaned).parts if p not in ("", ".", "..")]
    # Strip accidental host user home prefix if ever passed
    if len(parts) >= 2 and parts[0] == "home":
        parts = parts[2:] if len(parts) > 2 else [fallback_uri]
    rel = "/".join(parts)
    return rel if rel else fallback_uri


def compute_line_fingerprint(rule_id: str, uri: str, line: int, snippet: str) -> str:
    """Compute stable 32-hex partialFingerprint for GitHub Code Scanning PR deduplication."""
    payload = f"{rule_id}:{uri}:{line}:{snippet.strip()}"
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:32]


def proofgate_g69_v2_6ring_gate_bps(
    r1: object,
    r2: object,
    r3: object,
    r4: object,
    r5: object,
    r6: object,
) -> int:
    """Pure-AST zero-call (co_names == ()) 6-ring cyclic supermodular certification gate.

    Invariants:
      - Any bool argument -> -35000 bps (anti-bool coercion).
      - Any non-singleton / non-int / out-of-[0..100] argument -> -31000 bps.
      - Any int argument in [0..59] -> -28000 bps (ring floor veto; cliff >= 34000 bps at 60).
      - On [60..100]^6 -> [6000..68400] bps with unit step >= +180 bps and cyclic mixed Hessian = +2 bps.
    """
    valid_60_100 = (
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
        70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
        90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100,
    )
    veto_0_59 = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
        30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
        50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    )
    rings = (r1, r2, r3, r4, r5, r6)
    normed = [0, 0, 0, 0, 0, 0]
    idx = 0
    for val in rings:
        if val is True or val is False:
            return -35000
        matched_hi = False
        for s in valid_60_100:
            if val is s:
                normed[idx] = s - 60
                matched_hi = True
                break
        if not matched_hi:
            for v in veto_0_59:
                if val is v:
                    return -28000
            return -31000
        idx += 1

    d1, d2, d3, d4, d5, d6 = normed[0], normed[1], normed[2], normed[3], normed[4], normed[5]
    linear = 180 * (d1 + d2 + d3 + d4 + d5 + d6)
    cyclic = 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)
    return 6000 + linear + cyclic


def _eval_static_const(node: ast.AST) -> Tuple[bool, Any]:
    """Safe bounded constant-folder for static zero-divisor & dead-branch guard detection."""
    if isinstance(node, ast.Constant):
        return True, node.value
    if isinstance(node, ast.UnaryOp):
        ok, val = _eval_static_const(node.operand)
        if not ok:
            return False, None
        if isinstance(node.op, ast.USub) and isinstance(val, (int, float)) and not isinstance(val, bool):
            return True, -val
        if isinstance(node.op, ast.UAdd) and isinstance(val, (int, float)) and not isinstance(val, bool):
            return True, +val
        if isinstance(node.op, ast.Not):
            return True, not bool(val)
        return False, None
    if isinstance(node, ast.BinOp):
        ok_l, left = _eval_static_const(node.left)
        ok_r, right = _eval_static_const(node.right)
        if not (ok_l and ok_r):
            return False, None
        if isinstance(left, (int, float)) and isinstance(right, (int, float)):
            if isinstance(node.op, ast.Add):
                return True, left + right
            if isinstance(node.op, ast.Sub):
                return True, left - right
            if isinstance(node.op, ast.Mult):
                # Guard huge integer power/multiply DoS
                if isinstance(left, int) and isinstance(right, int) and abs(left) > 10**9 and abs(right) > 10**9:
                    return False, None
                return True, left * right
        return False, None
    if isinstance(node, ast.Compare) and len(node.ops) == 1 and len(node.comparators) == 1:
        ok_l, left = _eval_static_const(node.left)
        ok_r, right = _eval_static_const(node.comparators[0])
        if ok_l and ok_r:
            op = node.ops[0]
            try:
                if isinstance(op, ast.Eq):
                    return True, left == right
                if isinstance(op, ast.NotEq):
                    return True, left != right
                if isinstance(op, ast.Lt):
                    return True, left < right
                if isinstance(op, ast.LtE):
                    return True, left <= right
                if isinstance(op, ast.Gt):
                    return True, left > right
                if isinstance(op, ast.GtE):
                    return True, left >= right
            except TypeError:
                return False, None
    return False, None


def _is_unconditional_terminator(stmt: ast.stmt) -> bool:
    return isinstance(stmt, (ast.Return, ast.Raise, ast.Break, ast.Continue))


def prune_unreachable_and_dead_ast(tree: ast.Module) -> Tuple[ast.Module, List[Tuple[int, int, str]]]:
    """G69-D4 Closure: Prune post-terminator statements, constant-false branches, and bare literal no-ops."""
    dead_events: List[Tuple[int, int, str]] = []

    def _prune_block(stmts: List[ast.stmt], allow_docstring: bool = False) -> List[ast.stmt]:
        out: List[ast.stmt] = []
        terminated = False
        for idx, stmt in enumerate(stmts):
            lineno = getattr(stmt, "lineno", 1)
            col = getattr(stmt, "col_offset", 0) + 1
            if terminated:
                dead_events.append((lineno, col, "Unreachable statement after unconditional terminator pruned (G69-D4)."))
                continue
            # Bare constant expression no-op (preserve module/function docstring at idx == 0)
            if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
                if allow_docstring and idx == 0 and isinstance(stmt.value.value, str):
                    continue
                dead_events.append((lineno, col, "No-op literal statement pruned (G69-D4)."))
                continue
            # Self-assignment x = x no-op
            if (
                isinstance(stmt, ast.Assign)
                and len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name)
                and isinstance(stmt.value, ast.Name)
                and stmt.targets[0].id == stmt.value.id
            ):
                dead_events.append((lineno, col, f"Self-assignment '{stmt.value.id} = {stmt.value.id}' pruned (G69-D4)."))
                continue
            if isinstance(stmt, ast.Pass):
                continue

            stmt_copy = copy.copy(stmt)
            if isinstance(stmt_copy, (ast.FunctionDef, ast.AsyncFunctionDef)):
                stmt_copy.body = _prune_block(list(stmt_copy.body), allow_docstring=True)
                if not stmt_copy.body:
                    stmt_copy.body = [ast.Pass()]
                out.append(stmt_copy)
            elif isinstance(stmt_copy, ast.If):
                is_const, cval = _eval_static_const(stmt_copy.test)
                if is_const:
                    if bool(cval):
                        dead_events.append((lineno, col, "Constant-true branch unfolded; dead else-branch pruned (G69-D4)."))
                        inlined = _prune_block(list(stmt_copy.body), allow_docstring=False)
                        out.extend(inlined)
                        if inlined and _is_unconditional_terminator(inlined[-1]):
                            terminated = True
                    else:
                        dead_events.append((lineno, col, "Constant-false branch ('if False/0:') pruned (G69-D4)."))
                        inlined = _prune_block(list(stmt_copy.orelse), allow_docstring=False)
                        out.extend(inlined)
                        if inlined and _is_unconditional_terminator(inlined[-1]):
                            terminated = True
                else:
                    stmt_copy.body = _prune_block(list(stmt_copy.body), allow_docstring=False) or [ast.Pass()]
                    stmt_copy.orelse = _prune_block(list(stmt_copy.orelse), allow_docstring=False)
                    out.append(stmt_copy)
            elif isinstance(stmt_copy, ast.While):
                is_const, cval = _eval_static_const(stmt_copy.test)
                if is_const and not bool(cval):
                    dead_events.append((lineno, col, "Constant-false while-loop ('while False/0:') pruned (G69-D4)."))
                    continue
                stmt_copy.body = _prune_block(list(stmt_copy.body), allow_docstring=False) or [ast.Pass()]
                stmt_copy.orelse = _prune_block(list(stmt_copy.orelse), allow_docstring=False)
                out.append(stmt_copy)
            elif isinstance(stmt_copy, (ast.For, ast.AsyncFor)):
                if isinstance(stmt_copy.iter, (ast.List, ast.Tuple, ast.Set)) and len(stmt_copy.iter.elts) == 0:
                    dead_events.append((lineno, col, "Empty-literal loop ('for _ in []:') pruned (G69-D4)."))
                    continue
                stmt_copy.body = _prune_block(list(stmt_copy.body), allow_docstring=False) or [ast.Pass()]
                stmt_copy.orelse = _prune_block(list(stmt_copy.orelse), allow_docstring=False)
                out.append(stmt_copy)
            else:
                out.append(stmt_copy)
                if _is_unconditional_terminator(stmt_copy):
                    terminated = True
        return out

    pruned_mod = ast.Module(body=_prune_block(list(tree.body), allow_docstring=True), type_ignores=[])
    return pruned_mod, dead_events


@dataclass
class CandidateAnalysis:
    candidate_id: str
    source_path: str
    feature_vector: List[float]
    semantic_vector: List[float]
    is_degenerate_empty: bool
    raw_counts: Dict[str, int]
    sub_ast_hashes: Set[str]
    operator_set: Set[str]
    cyclomatic_complexity: int
    hygiene_violations: List[Tuple[str, int, int, str]] = field(default_factory=list)
    dead_code_events: List[Tuple[int, int, str]] = field(default_factory=list)
    incumbent_retention: float = 0.0
    novel_operator_count: int = 0
    domain_probe_passed: bool = True
    domain_probe_notes: List[str] = field(default_factory=list)


class PDGASTExtractor(ast.NodeVisitor):
    """Reachable PDG + Sub-AST + Symbolic/Physical Hygiene extractor (G69-D3..D5 hardened)."""

    def __init__(self) -> None:
        self.counts: Dict[str, int] = {k: 0 for k in FEATURE_KEYS}
        self.active_defs: Dict[str, int] = {}
        self.ctrl_stack: List[str] = []
        self.sub_ast_hashes: Set[str] = set()
        self.operator_set: Set[str] = set()
        self.cyclomatic_complexity: int = 1
        self.hygiene_violations: List[Tuple[str, int, int, str]] = []
        self._current_depth: int = 0

    def _record_sub_ast(self, node: ast.AST) -> str:
        child_sigs: List[str] = []
        for _, value in ast.iter_fields(node):
            if isinstance(value, ast.AST):
                child_sigs.append(self._record_sub_ast(value))
            elif isinstance(value, list):
                for item in value:
                    if isinstance(item, ast.AST):
                        child_sigs.append(self._record_sub_ast(item))
        node_tag = type(node).__name__
        if isinstance(node, ast.BinOp):
            node_tag = f"BinOp:{type(node.op).__name__}"
        elif isinstance(node, ast.Compare):
            ops_tag = ",".join(type(op).__name__ for op in node.ops)
            node_tag = f"Compare:{ops_tag}"
        sig_raw = f"{node_tag}({','.join(child_sigs)})"
        sig_hash = hashlib.sha256(sig_raw.encode("utf-8")).hexdigest()[:16]
        if child_sigs:
            self.sub_ast_hashes.add(sig_hash)
        return sig_hash

    def generic_visit(self, node: ast.AST) -> None:
        self._current_depth += 1
        if self._current_depth > self.counts["ast_depth_max"]:
            self.counts["ast_depth_max"] = self._current_depth
        if self.ctrl_stack and isinstance(node, ast.stmt) and not isinstance(node, ast.Pass):
            self.counts["pdg_ctrl_edges"] += len(self.ctrl_stack)
        super().generic_visit(node)
        self._current_depth -= 1

    def visit_Import(self, node: ast.Import) -> None:
        for alias in node.names:
            root_mod = alias.name.split(".")[0]
            if root_mod in FORBIDDEN_MODULES:
                self.hygiene_violations.append(
                    (
                        "PG-G69-003",
                        getattr(node, "lineno", 1),
                        getattr(node, "col_offset", 0) + 1,
                        f"Forbidden unsafe module import detected: '{alias.name}'",
                    )
                )
        self.generic_visit(node)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        root_mod = (node.module or "").split(".")[0]
        if root_mod in FORBIDDEN_MODULES:
            self.hygiene_violations.append(
                (
                    "PG-G69-003",
                    getattr(node, "lineno", 1),
                    getattr(node, "col_offset", 0) + 1,
                    f"Forbidden unsafe module import-from detected: '{node.module}'",
                )
            )
        self.generic_visit(node)

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self.counts["ast_func_def"] += 1
        saved_defs = dict(self.active_defs)
        for arg in node.args.args:
            self.active_defs[arg.arg] = getattr(node, "lineno", 1)
            self.counts["pdg_def_nodes"] += 1
        self.ctrl_stack.append(f"func:{node.name}")
        self.generic_visit(node)
        self.ctrl_stack.pop()
        self.active_defs = saved_defs

    def visit_Return(self, node: ast.Return) -> None:
        self.counts["ast_return"] += 1
        self.generic_visit(node)

    def visit_Assign(self, node: ast.Assign) -> None:
        self.counts["ast_assign"] += 1
        if node.value:
            self.visit(node.value)
        for target in node.targets:
            for sub in ast.walk(target):
                if isinstance(sub, ast.Name):
                    self.active_defs[sub.id] = getattr(node, "lineno", 1)
                    self.counts["pdg_def_nodes"] += 1

    def visit_AugAssign(self, node: ast.AugAssign) -> None:
        self.counts["ast_assign"] += 1
        self._audit_binop_kind(node.op, node.value, getattr(node, "lineno", 1), getattr(node, "col_offset", 0) + 1)
        self.visit(node.value)
        if isinstance(node.target, ast.Name):
            if node.target.id in self.active_defs:
                self.counts["pdg_data_edges"] += 1
            self.active_defs[node.target.id] = getattr(node, "lineno", 1)
            self.counts["pdg_def_nodes"] += 1

    def visit_Name(self, node: ast.Name) -> None:
        if isinstance(node.ctx, ast.Load):
            self.counts["pdg_use_nodes"] += 1
            if node.id in self.active_defs:
                self.counts["pdg_data_edges"] += 1
        self.generic_visit(node)

    def visit_Attribute(self, node: ast.Attribute) -> None:
        if isinstance(node.value, ast.Name) and node.value.id in ("math", "np", "numpy"):
            if node.attr in ("nan", "inf", "infty", "PINF", "NINF"):
                self.hygiene_violations.append(
                    (
                        "PG-G69-003",
                        getattr(node, "lineno", 1),
                        getattr(node, "col_offset", 0) + 1,
                        f"Non-finite symbolic attribute '{node.value.id}.{node.attr}' violates BLG-BF595DAC hygiene.",
                    )
                )
        self.generic_visit(node)

    def visit_If(self, node: ast.If) -> None:
        self.counts["ast_if"] += 1
        self.cyclomatic_complexity += 1
        self.operator_set.add("ctrl:If")
        self.ctrl_stack.append("if")
        self.generic_visit(node)
        self.ctrl_stack.pop()

    def visit_IfExp(self, node: ast.IfExp) -> None:
        self.counts["ast_if"] += 1
        self.cyclomatic_complexity += 1
        self.operator_set.add("ctrl:IfExp")
        self.generic_visit(node)

    def visit_For(self, node: ast.For) -> None:
        self.counts["ast_for"] += 1
        self.cyclomatic_complexity += 1
        self.operator_set.add("ctrl:For")
        for sub in ast.walk(node.target):
            if isinstance(sub, ast.Name):
                self.active_defs[sub.id] = getattr(node, "lineno", 1)
                self.counts["pdg_def_nodes"] += 1
        self.ctrl_stack.append("for")
        self.generic_visit(node)
        self.ctrl_stack.pop()

    def visit_While(self, node: ast.While) -> None:
        self.counts["ast_while"] += 1
        self.cyclomatic_complexity += 1
        self.operator_set.add("ctrl:While")
        self.ctrl_stack.append("while")
        self.generic_visit(node)
        self.ctrl_stack.pop()

    def visit_Call(self, node: ast.Call) -> None:
        self.counts["ast_call"] += 1
        lineno = getattr(node, "lineno", 1)
        col = getattr(node, "col_offset", 0) + 1
        bare_name = ""
        attr_name = ""
        full_name = ""
        if isinstance(node.func, ast.Name):
            bare_name = node.func.id
            full_name = bare_name
        elif isinstance(node.func, ast.Attribute):
            attr_name = node.func.attr
            if isinstance(node.func.value, ast.Name):
                full_name = f"{node.func.value.id}.{attr_name}"
            else:
                full_name = f"*.{attr_name}"

        if full_name:
            self.operator_set.add(f"call:{full_name}")

        if bare_name in FORBIDDEN_BARE_CALLS or attr_name in FORBIDDEN_QUALIFIED_SUFFIXES:
            self.hygiene_violations.append(
                (
                    "PG-G69-003",
                    lineno,
                    col,
                    f"Forbidden dynamic/system call detected: '{full_name or attr_name}' (G69-D5).",
                )
            )

        if bare_name == "getattr" and len(node.args) >= 2:
            ok_attr, attr_val = _eval_static_const(node.args[1])
            if ok_attr and str(attr_val) in (FORBIDDEN_BARE_CALLS | FORBIDDEN_QUALIFIED_SUFFIXES):
                self.hygiene_violations.append(
                    (
                        "PG-G69-003",
                        lineno,
                        col,
                        f"Dynamic getattr reflection for forbidden symbol '{attr_val}' (G69-D5).",
                    )
                )

        if bare_name in ("float", "Decimal") and node.args:
            ok_arg, arg_val = _eval_static_const(node.args[0])
            if ok_arg and str(arg_val).strip().lower() in {
                "nan",
                "-nan",
                "+nan",
                "inf",
                "-inf",
                "+inf",
                "infinity",
                "-infinity",
                "+infinity",
            }:
                self.hygiene_violations.append(
                    (
                        "PG-G69-003",
                        lineno,
                        col,
                        f"Non-finite literal '{arg_val}' in {bare_name}() violates BLG-BF595DAC hygiene.",
                    )
                )

        if bare_name == "divmod" and len(node.args) >= 2:
            ok_div, div_val = _eval_static_const(node.args[1])
            if ok_div and isinstance(div_val, (int, float)) and div_val == 0:
                self.hygiene_violations.append(
                    ("PG-G69-003", lineno, col, "Zero divisor in divmod(..., 0) detected (G69-D5).")
                )

        if bare_name == "pow" and len(node.args) >= 2:
            ok_b, b_val = _eval_static_const(node.args[0])
            ok_e, e_val = _eval_static_const(node.args[1])
            if ok_b and ok_e and isinstance(b_val, (int, float)) and isinstance(e_val, (int, float)):
                if b_val == 0 and e_val < 0:
                    self.hygiene_violations.append(
                        ("PG-G69-003", lineno, col, "Zero raised to negative power in pow(0, <0) (G69-D5).")
                    )
            if len(node.args) >= 3:
                ok_m, m_val = _eval_static_const(node.args[2])
                if ok_m and isinstance(m_val, int) and m_val == 0:
                    self.hygiene_violations.append(
                        ("PG-G69-003", lineno, col, "Zero modulus in 3-arg pow(..., 0) (G69-D5).")
                    )

        self.generic_visit(node)

    def _audit_binop_kind(self, op: ast.operator, right_node: ast.AST, lineno: int, col: int) -> None:
        op_name = type(op).__name__
        self.operator_set.add(f"binop:{op_name}")
        if isinstance(op, ast.Add):
            self.counts["ast_binop_add"] += 1
        elif isinstance(op, ast.Sub):
            self.counts["ast_binop_sub"] += 1
        elif isinstance(op, ast.Mult):
            self.counts["ast_binop_mult"] += 1
        elif isinstance(op, (ast.Div, ast.FloorDiv)):
            self.counts["ast_binop_div"] += 1
            ok_r, r_val = _eval_static_const(right_node)
            if ok_r and isinstance(r_val, (int, float)) and r_val == 0:
                self.hygiene_violations.append(
                    ("PG-G69-003", lineno, col, "Division/FloorDiv by static zero divisor detected (G69-D5).")
                )
        elif isinstance(op, ast.Mod):
            self.counts["ast_binop_mod"] += 1
            ok_r, r_val = _eval_static_const(right_node)
            if ok_r and isinstance(r_val, (int, float)) and r_val == 0:
                self.hygiene_violations.append(
                    ("PG-G69-003", lineno, col, "Modulo by static zero divisor ('% 0') detected (G69-D5).")
                )
        elif isinstance(op, ast.Pow):
            self.counts["ast_binop_pow"] += 1
        else:
            self.counts["ast_binop_bit"] += 1

    def visit_BinOp(self, node: ast.BinOp) -> None:
        lineno = getattr(node, "lineno", 1)
        col = getattr(node, "col_offset", 0) + 1
        self._audit_binop_kind(node.op, node.right, lineno, col)
        if isinstance(node.op, ast.Pow):
            ok_l, l_val = _eval_static_const(node.left)
            ok_r, r_val = _eval_static_const(node.right)
            if ok_l and ok_r and isinstance(l_val, (int, float)) and isinstance(r_val, (int, float)):
                if l_val == 0 and r_val < 0:
                    self.hygiene_violations.append(
                        ("PG-G69-003", lineno, col, "Zero raised to negative power ('0 ** -k') detected (G69-D5).")
                    )
        ok_const, const_val = _eval_static_const(node)
        if ok_const and isinstance(const_val, float) and (math.isnan(const_val) or math.isinf(const_val)):
            self.hygiene_violations.append(
                ("PG-G69-003", lineno, col, "Constant arithmetic overflow to Inf/NaN detected (G69-D5).")
            )
        self.generic_visit(node)

    def visit_Compare(self, node: ast.Compare) -> None:
        self.counts["ast_compare"] += 1
        for op in node.ops:
            self.operator_set.add(f"cmp:{type(op).__name__}")
        self.generic_visit(node)

    def visit_BoolOp(self, node: ast.BoolOp) -> None:
        self.counts["ast_boolop"] += 1
        self.cyclomatic_complexity += len(node.values) - 1
        self.operator_set.add(f"bool:{type(node.op).__name__}")
        self.generic_visit(node)

    def visit_ListComp(self, node: ast.ListComp) -> None:
        self.counts["ast_comprehension"] += 1
        self.operator_set.add("comp:ListComp")
        self.generic_visit(node)

    def visit_GeneratorExp(self, node: ast.GeneratorExp) -> None:
        self.counts["ast_comprehension"] += 1
        self.operator_set.add("comp:GeneratorExp")
        self.generic_visit(node)

    def visit_Subscript(self, node: ast.Subscript) -> None:
        self.counts["ast_subscript"] += 1
        self.operator_set.add("mem:Subscript")
        self.generic_visit(node)

    def visit_Constant(self, node: ast.Constant) -> None:
        if isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
            self.counts["ast_constant_num"] += 1
            if isinstance(node.value, float) and (math.isnan(node.value) or math.isinf(node.value)):
                self.hygiene_violations.append(
                    (
                        "PG-G69-003",
                        getattr(node, "lineno", 1),
                        getattr(node, "col_offset", 0) + 1,
                        "Non-finite numeric constant (NaN/Inf) detected.",
                    )
                )
        self.generic_visit(node)


def analyze_source(candidate_id: str, source_code: str, source_path: str = "candidates/cand.py") -> CandidateAnalysis:
    safe_uri = normalize_repo_relative_uri(source_path, fallback_uri=f"candidates/{candidate_id}.py")
    raw_tree = ast.parse(source_code, filename=safe_uri)
    pruned_tree, dead_events = prune_unreachable_and_dead_ast(raw_tree)

    extractor = PDGASTExtractor()
    extractor.visit(pruned_tree)
    extractor._record_sub_ast(pruned_tree)

    # Exclude ast_depth_max alone when body has zero executable statements (G69-D3)
    exec_Feature_sum = sum(
        extractor.counts[k] for k in FEATURE_KEYS if k != "ast_depth_max"
    )
    raw_vec = [float(extractor.counts[k]) for k in FEATURE_KEYS]
    norm = math.sqrt(sum(v * v for v in raw_vec))
    is_degenerate = (len(pruned_tree.body) == 0) or (exec_Feature_sum == 0) or (norm <= 1e-12)

    if is_degenerate:
        extractor.hygiene_violations.append(
            (
                "PG-G69-003",
                1,
                1,
                "Degenerate empty/no-op AST candidate rejected to prevent orthogonal Vendi inflation (G69-D3).",
            )
        )
        unit_vec = [0.0 for _ in FEATURE_KEYS]
    else:
        unit_vec = [v / norm for v in raw_vec]

    return CandidateAnalysis(
        candidate_id=candidate_id,
        source_path=safe_uri,
        feature_vector=unit_vec,
        semantic_vector=[],
        is_degenerate_empty=is_degenerate,
        raw_counts=dict(extractor.counts),
        sub_ast_hashes=extractor.sub_ast_hashes,
        operator_set=extractor.operator_set,
        cyclomatic_complexity=extractor.cyclomatic_complexity,
        hygiene_violations=extractor.hygiene_violations,
        dead_code_events=dead_events,
    )


def jacobi_eigenvalues_symmetric(matrix: List[List[float]], tol: float = 1e-11, max_sweeps: int = 100) -> List[float]:
    """Pure-Python deterministic Jacobi eigenvalue solver for real symmetric matrices."""
    n = len(matrix)
    if n == 0:
        return []
    if n == 1:
        return [float(matrix[0][0])]

    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > max_off:
                    max_off = val
                    p, q = i, j
        if max_off < tol:
            break

        app = a[p][p]
        aqq = a[q][q]
        apq = a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau) if tau != 0.0 else 1.0
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c

        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = 0.0
        a[q][p] = 0.0

        for k in range(n):
            if k != p and k != q:
                akp = a[k][p]
                akq = a[k][q]
                a[k][p] = c * akp - s * akq
                a[p][k] = a[k][p]
                a[k][q] = s * akp + c * akq
                a[q][k] = a[k][q]

    eigs = [a[i][i] for i in range(n)]
    eigs.sort(reverse=True)
    return eigs


def demonstrate_g69_d2_relu_cosine_non_psd_counterexample() -> Dict[str, Any]:
    """Explicit 2D unit-circle counterexample (0, 46, 92, 138 deg) falsifying max(0, <u_i, u_j>) PSD claim."""
    angles_deg = (0.0, 46.0, 92.0, 138.0)
    vecs = [(math.cos(math.radians(th)), math.sin(math.radians(th))) for th in angles_deg]
    n = len(vecs)
    gram_true = [[vecs[i][0] * vecs[j][0] + vecs[i][1] * vecs[j][1] for j in range(n)] for i in range(n)]
    relu_clipped = [[max(0.0, gram_true[i][j]) for j in range(n)] for i in range(n)]
    schur_squared = [[gram_true[i][j] * gram_true[i][j] for j in range(n)] for i in range(n)]

    eigs_gram = jacobi_eigenvalues_symmetric(gram_true)
    eigs_relu = jacobi_eigenvalues_symmetric(relu_clipped)
    eigs_schur = jacobi_eigenvalues_symmetric(schur_squared)
    return {
        "angles_deg": list(angles_deg),
        "gram_min_eigenvalue": round(min(eigs_gram), 8),
        "relu_clipped_min_eigenvalue": round(min(eigs_relu), 8),
        "schur_squared_min_eigenvalue": round(min(eigs_schur), 8),
        "relu_violates_psd": min(eigs_relu) < -1e-6,
        "schur_preserves_psd": min(eigs_schur) >= -1e-12,
    }


def _vendi_from_kernel(kernel: List[List[float]]) -> Dict[str, float]:
    n = len(kernel)
    if n == 0:
        return {"q0.5": 0.0, "q1.0": 0.0, "q2.0": 0.0, "q_inf": 0.0, "min_eigenvalue": 0.0}
    raw_eigs = jacobi_eigenvalues_symmetric(kernel)
    min_eig = min(raw_eigs) if raw_eigs else 0.0
    clipped = [max(0.0, ev) for ev in raw_eigs]
    total = sum(clipped)
    probs = [ev / total for ev in clipped if ev > 1e-12] if total > 0 else [1.0 / n]
    entropy_q1 = -sum(p * math.log(p) for p in probs)
    vs_q1 = math.exp(entropy_q1)
    vs_q05 = (sum(math.sqrt(p) for p in probs)) ** 2
    sum_q2 = sum(p * p for p in probs)
    vs_q2 = 1.0 / sum_q2 if sum_q2 > 0 else 1.0
    max_p = max(probs) if probs else 1.0
    vs_qinf = 1.0 / max_p if max_p > 0 else 1.0
    return {
        "q0.5": round(vs_q05, 6),
        "q1.0": round(vs_q1, 6),
        "q2.0": round(vs_q2, 6),
        "q_inf": round(vs_qinf, 6),
        "min_eigenvalue": round(min_eig, 12),
    }


def compute_schur_psd_vendi_scores(
    candidates: Sequence[CandidateAnalysis],
    incumbent_analysis: Optional[CandidateAnalysis] = None,
    semantic_weight: float = 0.50,
) -> Tuple[List[List[float]], List[float], Dict[str, float]]:
    """Compute guaranteed-PSD Incumbent-Residual PDG/Novel-AST + Schur-Squared Semantic Kernel K and Order-q Vendi.

    Solves Incumbent-Backbone Anisotropic Cone Collapse (proven in ProofGateG69SarifActionSoundness.lean T05):
      - Raw uncentered PDG counts on high-retention (rho_inc >= 0.90) candidates are dominated by the shared
        incumbent header, collapsing raw PDG VS_1 to ~1.75 even across orthogonal algorithms.
      - Subtracting incumbent baseline counts Delta_+(P_i) = max(0, c(P_i) - c(P_inc)) + novel sub-AST indicator
        vectors constructs an exact non-negative feature map on the innovation subspace (clones still map to
        identical vectors -> K_ij = 1.0 -> VS_1 = 1.0, while zero-innovation / empty stubs collapse onto a single
        shared null coordinate e_null -> rank 1).
      - Convex combination with Schur-squared centered semantic probe kernel (G_sem o G_sem) preserves exact PSD
        (lambda_min >= 0) by the Schur Product Theorem.
    """
    n = len(candidates)
    if n == 0:
        return [], [], {
            "q0.5": 0.0,
            "q1.0": 0.0,
            "q2.0": 0.0,
            "q_inf": 0.0,
            "min_eigenvalue": 0.0,
            "raw_uncentered_pdg_q1": 0.0,
            "raw_uncentered_pdg_q2": 0.0,
        }

    # 1. Baseline raw uncentered PDG kernel (diagnostic measurement of cone collapse)
    raw_kernel: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        raw_kernel[i][i] = 1.0
        for j in range(i + 1, n):
            ci, cj = candidates[i], candidates[j]
            if ci.is_degenerate_empty and cj.is_degenerate_empty:
                rk = 1.0
            elif ci.is_degenerate_empty or cj.is_degenerate_empty:
                rk = 0.0
            else:
                rk = max(0.0, min(1.0, sum(a * b for a, b in zip(ci.feature_vector, cj.feature_vector))))
            raw_kernel[i][j] = rk
            raw_kernel[j][i] = rk
    raw_vs = _vendi_from_kernel(raw_kernel)

    # 2. Build Incumbent-Residual Innovation Feature Map (non-negative -> Gram matrix is exact PSD & >= 0)
    inc_counts = incumbent_analysis.raw_counts if incumbent_analysis is not None else {k: 0 for k in FEATURE_KEYS}
    inc_sub_hashes = incumbent_analysis.sub_ast_hashes if incumbent_analysis is not None else set()
    inc_ops = incumbent_analysis.operator_set if incumbent_analysis is not None else set()

    # Deterministic vocabulary of novel operators + novel sub-AST hashes across pool
    novel_vocab: List[str] = sorted(
        {f"op:{op}" for c in candidates if not c.is_degenerate_empty for op in (c.operator_set - inc_ops)}
        | {f"sub:{h}" for c in candidates if not c.is_degenerate_empty for h in (c.sub_ast_hashes - inc_sub_hashes)}
    )

    innov_unit_vecs: List[List[float]] = []
    is_null_innov: List[bool] = []
    for c in candidates:
        if c.is_degenerate_empty:
            innov_unit_vecs.append([])
            is_null_innov.append(True)
            continue
        delta_pdg = [float(max(0, c.raw_counts[k] - inc_counts.get(k, 0))) for k in FEATURE_KEYS]
        novel_set = {f"op:{op}" for op in (c.operator_set - inc_ops)} | {
            f"sub:{h}" for h in (c.sub_ast_hashes - inc_sub_hashes)
        }
        vocab_vec = [1.0 if tok in novel_set else 0.0 for tok in novel_vocab]
        # Normalize each subspace to unit L2 before equal-weight concatenation so neither dominates by scale
        n_pdg = math.sqrt(sum(v * v for v in delta_pdg))
        n_voc = math.sqrt(sum(v * v for v in vocab_vec))
        if n_pdg <= 1e-12 and n_voc <= 1e-12:
            innov_unit_vecs.append([])
            is_null_innov.append(True)
        else:
            u_pdg = [v / n_pdg for v in delta_pdg] if n_pdg > 1e-12 else [0.0 for _ in delta_pdg]
            u_voc = [v / n_voc for v in vocab_vec] if n_voc > 1e-12 else [0.0 for _ in vocab_vec]
            combined = u_pdg + u_voc
            n_comb = math.sqrt(sum(v * v for v in combined))
            innov_unit_vecs.append([v / n_comb for v in combined])
            is_null_innov.append(False)

    has_all_sem = all(len(c.semantic_vector) > 0 and not c.is_degenerate_empty for c in candidates)
    w_sem = max(0.0, min(1.0, semantic_weight)) if has_all_sem else 0.0
    w_syn = 1.0 - w_sem

    norm_sem: List[List[float]] = []
    if w_sem > 0.0:
        for c in candidates:
            sn = math.sqrt(sum(v * v for v in c.semantic_vector))
            norm_sem.append([v / sn for v in c.semantic_vector] if sn > 1e-12 else [0.0 for _ in c.semantic_vector])

    kernel: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        kernel[i][i] = 1.0
        for j in range(i + 1, n):
            if is_null_innov[i] and is_null_innov[j]:
                k_syn = 1.0
            elif is_null_innov[i] or is_null_innov[j]:
                k_syn = 0.0
            else:
                k_syn = max(0.0, min(1.0, sum(a * b for a, b in zip(innov_unit_vecs[i], innov_unit_vecs[j]))))

            if w_sem > 0.0 and not (candidates[i].is_degenerate_empty or candidates[j].is_degenerate_empty):
                sn_i = sum(v * v for v in norm_sem[i])
                sn_j = sum(v * v for v in norm_sem[j])
                if sn_i <= 1e-12 and sn_j <= 1e-12:
                    k_sem = 1.0
                elif sn_i <= 1e-12 or sn_j <= 1e-12:
                    k_sem = 0.0
                else:
                    dot_sem = max(-1.0, min(1.0, sum(a * b for a, b in zip(norm_sem[i], norm_sem[j]))))
                    k_sem = dot_sem * dot_sem
                k_ij = w_syn * k_syn + w_sem * k_sem
            else:
                k_ij = k_syn
            kernel[i][j] = k_ij
            kernel[j][i] = k_ij

    raw_eigs = jacobi_eigenvalues_symmetric(kernel)
    clipped = [max(0.0, ev) for ev in raw_eigs]
    total = sum(clipped)
    probs = [ev / total for ev in clipped if ev > 1e-12] if total > 0 else [1.0 / n]
    vs = _vendi_from_kernel(kernel)
    vs["raw_uncentered_pdg_q1"] = raw_vs["q1.0"]
    vs["raw_uncentered_pdg_q2"] = raw_vs["q2.0"]
    vs["semantic_weight_used"] = round(w_sem, 4)
    return kernel, [round(p, 8) for p in probs], vs


# ============================================================================
# LIVE ALPESS + BORSALAB CONTINUOUS PRICING & SLIPPAGE AST POOL (BLG-BF595DAC)
# ============================================================================
ALPESS_BORSALAB_PROBE_CASES: Tuple[Dict[str, Any], ...] = (
    # (d_km_str, weight_kg, k_cas, mkt_c_x10, notional_cents, slippage_bps, commission_bps)
    {"d_km": "49.99", "weight_kg": 420, "k_cas": 1, "mkt_c_x10": 50, "notional_cents": 344283, "slip_bps": 8, "comm_bps": 5},
    {"d_km": "50.00", "weight_kg": 420, "k_cas": 1, "mkt_c_x10": 50, "notional_cents": 196574, "slip_bps": 8, "comm_bps": 5},
    {"d_km": "50.25", "weight_kg": 510, "k_cas": 3, "mkt_c_x10": 65, "notional_cents": 1474377, "slip_bps": 8, "comm_bps": 5},
    {"d_km": "51.00", "weight_kg": 420, "k_cas": 1, "mkt_c_x10": 50, "notional_cents": 3222447, "slip_bps": 8, "comm_bps": 5},
    {"d_km": "51.00", "weight_kg": 680, "k_cas": 3, "mkt_c_x10": 95, "notional_cents": 3214891, "slip_bps": 8, "comm_bps": 5},
    {"d_km": "120.00", "weight_kg": 850, "k_cas": 4, "mkt_c_x10": 115, "notional_cents": 8452572, "slip_bps": 8, "comm_bps": 5},
)

ALPESS_BORSALAB_INCUMBENT_CODE = """from decimal import Decimal, ROUND_HALF_UP

def quote_continuous_cents(
    d_km: str,
    weight_kg: int,
    k_cas: int,
    mkt_c_x10: int,
    notional_cents: int,
    slip_bps: int,
    comm_bps: int,
) -> int:
    d = Decimal(d_km)
    base_usd = Decimal("50.00")
    inc_km = Decimal("50.00")
    rate_usd = Decimal("1.20")
    extra_km = max(Decimal("0.00"), d - inc_km)
    raw_freight = base_usd + (rate_usd * extra_km)
    if k_cas >= 3:
        raw_freight = raw_freight * Decimal("8500") / Decimal("10000")
    freight_cents = int((raw_freight.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    exec_fee_cents = (notional_cents * (slip_bps + comm_bps) + 5000) // 10000
    return freight_cents + exec_fee_cents
"""

ALPESS_BORSALAB_CANDIDATE_POOL: List[Dict[str, str]] = [
    {
        "id": "cand_1_subadditive_arbitrage_lock",
        "path": "alpess/candidates/cand_1_subadditive_arbitrage_lock.py",
        "code": """from decimal import Decimal, ROUND_HALF_UP

def quote_continuous_cents(
    d_km: str,
    weight_kg: int,
    k_cas: int,
    mkt_c_x10: int,
    notional_cents: int,
    slip_bps: int,
    comm_bps: int,
) -> int:
    d = Decimal(d_km)
    base_usd = Decimal("50.00")
    inc_km = Decimal("50.00")
    rate_usd = Decimal("1.20")
    # BLG-BF595DAC split-leg subadditivity lock: B_eff = max(B, r * D) = 60.00 USD when d > 0
    arb_floor = rate_usd * inc_km
    eff_base = arb_floor if (d > inc_km and arb_floor > base_usd) else base_usd
    extra_km = max(Decimal("0.00"), d - inc_km)
    raw_freight = eff_base + (rate_usd * extra_km)
    if k_cas >= 3:
        raw_freight = raw_freight * Decimal("8500") / Decimal("10000")
    freight_cents = int((raw_freight.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    exec_fee_cents = (notional_cents * (slip_bps + comm_bps) + 5000) // 10000
    return freight_cents + exec_fee_cents
""",
    },
    {
        "id": "cand_2_mobius_3var_interaction",
        "path": "alpess/candidates/cand_2_mobius_3var_interaction.py",
        "code": """from decimal import Decimal, ROUND_HALF_UP

def quote_continuous_cents(
    d_km: str,
    weight_kg: int,
    k_cas: int,
    mkt_c_x10: int,
    notional_cents: int,
    slip_bps: int,
    comm_bps: int,
) -> int:
    d = Decimal(d_km)
    base_usd = Decimal("50.00")
    inc_km = Decimal("50.00")
    rate_usd = Decimal("1.20")
    extra_km = max(Decimal("0.00"), d - inc_km)
    raw_freight = base_usd + (rate_usd * extra_km)
    if k_cas >= 3:
        raw_freight = raw_freight * Decimal("8500") / Decimal("10000")
    freight_cents = int((raw_freight.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    # 3-var Boolean-cube Mobius cross-term on (extra_km > 0, weight_kg > 500, k_cas >= 3)
    over_w = max(0, weight_kg - 500)
    mobius_carry = ((over_w // 25) * 7) if (extra_km > Decimal("0.00") and k_cas >= 3) else (over_w // 50) * 9
    exec_fee_cents = (notional_cents * (slip_bps + comm_bps) + 5000) // 10000
    return freight_cents + mobius_carry + exec_fee_cents
""",
    },
    {
        "id": "cand_3_borsalab_sqrt_market_impact",
        "path": "alpess/candidates/cand_3_borsalab_sqrt_market_impact.py",
        "code": """from decimal import Decimal, ROUND_HALF_UP
import math

def quote_continuous_cents(
    d_km: str,
    weight_kg: int,
    k_cas: int,
    mkt_c_x10: int,
    notional_cents: int,
    slip_bps: int,
    comm_bps: int,
) -> int:
    d = Decimal(d_km)
    base_usd = Decimal("50.00")
    inc_km = Decimal("50.00")
    rate_usd = Decimal("1.20")
    extra_km = max(Decimal("0.00"), d - inc_km)
    raw_freight = base_usd + (rate_usd * extra_km)
    if k_cas >= 3:
        raw_freight = raw_freight * Decimal("8500") / Decimal("10000")
    freight_cents = int((raw_freight.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    # Almgren-Chriss integer square-root market impact across BorsaLab 84525.72 USD book
    buckets = [notional_cents // (idx + 1) for idx in range(3)]
    impact_cents = sum(math.isqrt(max(0, b // 10000)) for b in buckets)
    exec_fee_cents = (notional_cents * (slip_bps + comm_bps) + 5000) // 10000
    return freight_cents + exec_fee_cents + impact_cents
""",
    },
    {
        "id": "cand_4_arrhenius_coldchain_tier",
        "path": "alpess/candidates/cand_4_arrhenius_coldchain_tier.py",
        "code": """from decimal import Decimal, ROUND_HALF_UP

def quote_continuous_cents(
    d_km: str,
    weight_kg: int,
    k_cas: int,
    mkt_c_x10: int,
    notional_cents: int,
    slip_bps: int,
    comm_bps: int,
) -> int:
    d = Decimal(d_km)
    base_usd = Decimal("50.00")
    inc_km = Decimal("50.00")
    rate_usd = Decimal("1.20")
    extra_km = max(Decimal("0.00"), d - inc_km)
    raw_freight = base_usd + (rate_usd * extra_km)
    if k_cas >= 3:
        raw_freight = raw_freight * Decimal("8500") / Decimal("10000")
    freight_cents = int((raw_freight.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    # Piecewise cold-chain MKT > 8.0 C (mkt_c_x10 > 80) thermal excursion reserve
    thermal_steps = (80, 95, 110)
    thermal_surcharge = 0
    for thresh in thermal_steps:
        if mkt_c_x10 > thresh:
            thermal_surcharge += (mkt_c_x10 - thresh) * 6
    exec_fee_cents = (notional_cents * (slip_bps + comm_bps) + 5000) // 10000
    return freight_cents + thermal_surcharge + exec_fee_cents
""",
    },
    {
        "id": "cand_5_cmr_833_sdr_escrow_shield",
        "path": "alpess/candidates/cand_5_cmr_833_sdr_escrow_shield.py",
        "code": """from decimal import Decimal, ROUND_HALF_UP

def quote_continuous_cents(
    d_km: str,
    weight_kg: int,
    k_cas: int,
    mkt_c_x10: int,
    notional_cents: int,
    slip_bps: int,
    comm_bps: int,
) -> int:
    d = Decimal(d_km)
    base_usd = Decimal("50.00")
    inc_km = Decimal("50.00")
    rate_usd = Decimal("1.20")
    extra_km = max(Decimal("0.00"), d - inc_km)
    raw_freight = base_usd + (rate_usd * extra_km)
    if k_cas >= 3:
        raw_freight = raw_freight * Decimal("8500") / Decimal("10000")
    freight_cents = int((raw_freight.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    # CMR 8.33 SDR/kg = 11.19 USD/kg (1119 cents/kg) statutory cap reserve (15 bps of min cap)
    cmr_cap_cents = weight_kg * 1119
    covered_cents = notional_cents if notional_cents < cmr_cap_cents else cmr_cap_cents
    reserve_cents = ((covered_cents & ~3) * 15) // 100000
    exec_fee_cents = (notional_cents * (slip_bps + comm_bps) + 5000) // 10000
    return freight_cents + reserve_cents + exec_fee_cents
""",
    },
    {
        "id": "cand_6_bft_quorum_trimmed_quote",
        "path": "alpess/candidates/cand_6_bft_quorum_trimmed_quote.py",
        "code": """from decimal import Decimal, ROUND_HALF_UP

def quote_continuous_cents(
    d_km: str,
    weight_kg: int,
    k_cas: int,
    mkt_c_x10: int,
    notional_cents: int,
    slip_bps: int,
    comm_bps: int,
) -> int:
    d = Decimal(d_km)
    base_usd = Decimal("50.00")
    inc_km = Decimal("50.00")
    rate_usd = Decimal("1.20")
    extra_km = max(Decimal("0.00"), d - inc_km)
    raw_freight = base_usd + (rate_usd * extra_km)
    if k_cas >= 3:
        raw_freight = raw_freight * Decimal("8500") / Decimal("10000")
    freight_cents = int((raw_freight.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    # 4-validator BFT quorum (n=4, f=1, q=3) deterministic spread Band-Step
    rem = notional_cents
    tier_count = 0
    while rem >= 1000000 and tier_count < 4:
        rem = rem // 2
        tier_count += 1
    replicas = (
        freight_cents + tier_count * 12,
        freight_cents + tier_count * 14,
        freight_cents + tier_count * 14,
        freight_cents + (tier_count * 19) % 29,
    )
    quorum_mid = (replicas[1] + replicas[2]) // 2
    exec_fee_cents = (notional_cents * (slip_bps + comm_bps) + 5000) // 10000
    return quorum_mid + exec_fee_cents
""",
    },
]


def _safe_eval_quote_candidate(code_str: str) -> Tuple[Optional[Callable[..., int]], Optional[str]]:
    """Execute candidate AST in restricted namespace only AFTER static PG-G69-003 hygiene clearance."""
    safe_builtins = {
        "Decimal": Decimal,
        "ROUND_HALF_UP": ROUND_HALF_UP,
        "abs": abs,
        "int": int,
        "len": len,
        "max": max,
        "min": min,
        "range": range,
        "round": round,
        "sorted": sorted,
        "str": str,
        "sum": sum,
        "tuple": tuple,
        "list": list,
        "enumerate": enumerate,
        "__import__": lambda name, *a, **kw: decimal if name == "decimal" else (math if name == "math" else None),
    }
    ns: Dict[str, Any] = {"__builtins__": safe_builtins}
    try:
        exec(compile(code_str, "<g69_domain_probe>", "exec"), ns, ns)  # noqa: S102
    except Exception as exc:
        return None, f"Compile/Exec error: {exc}"
    fn = ns.get("quote_continuous_cents")
    if not callable(fn):
        return None, "Missing callable 'quote_continuous_cents'"
    return fn, None


def run_alpess_borsalab_domain_probes(
    inc_analysis: CandidateAnalysis,
    incumbent_code: str,
    analyses: List[CandidateAnalysis],
    candidate_items: Sequence[Dict[str, str]],
) -> Dict[str, Any]:
    """Evaluate incumbent + candidates on live PG17 Alpess (108 shipments) & BorsaLab (5 positions) anchors."""
    if inc_analysis.hygiene_violations:
        return {"enabled": False, "reason": "incumbent_hygiene_failed"}
    inc_fn, inc_err = _safe_eval_quote_candidate(incumbent_code)
    if inc_fn is None:
        return {"enabled": False, "reason": inc_err or "no_domain_entrypoint"}

    inc_outputs = [
        int(
            inc_fn(
                c["d_km"],
                c["weight_kg"],
                c["k_cas"],
                c["mkt_c_x10"],
                c["notional_cents"],
                c["slip_bps"],
                c["comm_bps"],
            )
        )
        for c in ALPESS_BORSALAB_PROBE_CASES
    ]

    # Verify live PG17 108-shipment ledger total on incumbent: 54 @ 50.00 km + 54 @ 51.00 km (notional=0)
    c_50 = int(inc_fn("50.00", 420, 1, 50, 0, 8, 5))
    c_51 = int(inc_fn("51.00", 420, 1, 50, 0, 8, 5))
    c_5025_k3 = int(inc_fn("50.25", 510, 3, 50, 0, 8, 5))
    alpess_108_total_cents = 54 * c_50 + 54 * c_51
    borsalab_5pos_friction_cents = sum(
        int(inc_fn("50.00", 420, 1, 50, pos_c, 8, 5)) - c_50
        for pos_c in LIVE_PG17_ALPESS_BORSALAB_SNAPSHOT["borsalab_positions_cents"]
    )

    cand_deltas: List[List[float]] = []
    for ca, item in zip(analyses, candidate_items):
        if ca.hygiene_violations or ca.is_degenerate_empty:
            ca.domain_probe_passed = False
            ca.domain_probe_notes.append("Skipped domain probe due to PG-G69-003 hygiene violation.")
            cand_deltas.append([0.0 for _ in ALPESS_BORSALAB_PROBE_CASES])
            continue
        fn, err = _safe_eval_quote_candidate(item["code"])
        if fn is None:
            ca.domain_probe_passed = False
            ca.domain_probe_notes.append(err or "Missing quote_continuous_cents")
            cand_deltas.append([0.0 for _ in ALPESS_BORSALAB_PROBE_CASES])
            continue
        try:
            vals = [
                int(
                    fn(
                        p["d_km"],
                        p["weight_kg"],
                        p["k_cas"],
                        p["mkt_c_x10"],
                        p["notional_cents"],
                        p["slip_bps"],
                        p["comm_bps"],
                    )
                )
                for p in ALPESS_BORSALAB_PROBE_CASES
            ]
            # Monotonicity probe at 50.00 -> 50.01 -> 51.00 km (fixed other params)
            q_5000 = int(fn("50.00", 420, 1, 50, 344283, 8, 5))
            q_5001 = int(fn("50.01", 420, 1, 50, 344283, 8, 5))
            q_5100 = int(fn("51.00", 420, 1, 50, 344283, 8, 5))
            if any(isinstance(v, bool) or v <= 0 for v in vals) or not (q_5000 <= q_5001 <= q_5100):
                ca.domain_probe_passed = False
                ca.domain_probe_notes.append(
                    f"Continuous distance monotonicity or positivity violated: q(50.00)={q_5000}, q(50.01)={q_5001}, q(51.00)={q_5100}."
                )
            # Prevent legacy 60.00 USD cliff jump (> 1500 cents jump in 0.01 km)
            if (q_5001 - q_5000) > 1500:
                ca.domain_probe_passed = False
                ca.domain_probe_notes.append(
                    f"Discontinuous 50->50.01 km cliff detected: +{q_5001 - q_5000} cents (> 1500 cents)."
                )
            cand_deltas.append([float(v - iv) for v, iv in zip(vals, inc_outputs)])
        except Exception as exc:
            ca.domain_probe_passed = False
            ca.domain_probe_notes.append(f"Runtime domain probe exception: {exc}")
            cand_deltas.append([0.0 for _ in ALPESS_BORSALAB_PROBE_CASES])

    # Shape-normalize each candidate's residual curve over probe cases BEFORE centering across the pool,
    # preventing one high-amplitude regime candidate from dominating column means (Scale-Invariant Schur Kernel).
    valid_indices = [idx for idx, ca in enumerate(analyses) if ca.domain_probe_passed]
    dim = len(ALPESS_BORSALAB_PROBE_CASES)
    if valid_indices:
        unit_shapes: Dict[int, List[float]] = {}
        for idx in valid_indices:
            vec = cand_deltas[idx]
            vn = math.sqrt(sum(v * v for v in vec))
            unit_shapes[idx] = [v / vn for v in vec] if vn > 1e-12 else [0.0 for _ in vec]
        col_means = [
            sum(unit_shapes[i][d] for i in valid_indices) / len(valid_indices)
            for d in range(dim)
        ]
        for idx in valid_indices:
            if len(valid_indices) >= 2 and any(unit_shapes[idx] != unit_shapes[valid_indices[0]] for _ in (0,)):
                centered = [unit_shapes[idx][d] - col_means[d] for d in range(dim)]
                cn = math.sqrt(sum(v * v for v in centered))
                ca_vec = [v / cn for v in centered] if cn > 1e-12 else unit_shapes[idx]
            else:
                ca_vec = unit_shapes[idx]
            # If all candidates had identical unit_shapes (e.g. Sybil clones!), centered == 0 -> preserve unit_shapes so clones keep dot == 1.0!
            if all(abs(unit_shapes[i][d] - col_means[d]) <= 1e-12 for i in valid_indices for d in range(dim)):
                ca_vec = unit_shapes[idx] if any(abs(x) > 1e-12 for x in unit_shapes[idx]) else [1.0] + [0.0] * (dim - 1)
            analyses[idx].semantic_vector = ca_vec

    return {
        "enabled": True,
        "alpess_108_shipments_cents": alpess_108_total_cents,
        "alpess_108_shipments_usd": f"{Decimal(alpess_108_total_cents) / Decimal(100):.2f}",
        "alpess_108_exact_pg17_parity": (alpess_108_total_cents == 546480),
        "veron_50_25km_k3_cents": c_5025_k3,
        "veron_50_25km_k3_exact_parity": (c_5025_k3 == 4276),
        "borsalab_5pos_exec_friction_cents": borsalab_5pos_friction_cents,
        "borsalab_5pos_exec_friction_usd": f"{Decimal(borsalab_5pos_friction_cents) / Decimal(100):.2f}",
        "incumbent_probe_cents": inc_outputs,
    }


SARIF_RULES_CATALOG: List[Dict[str, Any]] = [
    {
        "id": "PG-G69-001",
        "name": "PdgSchurVendiDiversityThreshold",
        "shortDescription": {"text": "PDG + Schur-PSD Vendi diversity score fell below threshold."},
        "fullDescription": {
            "text": "Order-q Vendi diversity VS_1(K) or VS_2(K) over the convex PDG + Schur-squared semantic kernel fell below configured floor."
        },
        "helpUri": "https://arxiv.org/abs/2310.12952v3",
        "defaultConfiguration": {"level": "error"},
        "properties": {"tags": ["security", "diversity", "vendi-score", "proofgate-g69"]},
    },
    {
        "id": "PG-G69-002",
        "name": "IncumbentAsIngredientRetention",
        "shortDescription": {"text": "Incumbent-as-Ingredient sub-AST retention or CreativeDC novel operator missing."},
        "fullDescription": {
            "text": "At least one live-pruned candidate must retain >= rho_min of incumbent sub-AST hashes while introducing >= 1 novel reachable AST operator."
        },
        "helpUri": "https://arxiv.org/abs/2610.11725v1",
        "defaultConfiguration": {"level": "error"},
        "properties": {"tags": ["synthesis", "incumbent-as-ingredient", "creativedc", "proofgate-g69"]},
    },
    {
        "id": "PG-G69-003",
        "name": "AstSymbolicPhysicalHygiene",
        "shortDescription": {"text": "Forbidden dynamic call, zero divisor/modulo, non-finite constant, or empty AST stub."},
        "fullDescription": {
            "text": "Static AST hygiene caught eval/exec/subprocess/getattr reflection, division or modulo by zero, NaN/Inf overflow, or degenerate empty stub."
        },
        "helpUri": "https://arxiv.org/abs/2607.04537v1",
        "defaultConfiguration": {"level": "error"},
        "properties": {"tags": ["security", "static-analysis", "hygiene", "proofgate-g69"]},
    },
    {
        "id": "PG-G69-004",
        "name": "PdgCyclomaticComplexityAndDeadCode",
        "shortDescription": {"text": "PDG cyclomatic complexity delta exceeded bound or dead Sybil branch pruned."},
        "fullDescription": {
            "text": "Candidate exceeded allowed cyclomatic complexity delta over incumbent or contained post-terminator / constant-false dead AST statements."
        },
        "helpUri": "https://arxiv.org/abs/2604.27551v1",
        "defaultConfiguration": {"level": "warning"},
        "properties": {"tags": ["maintainability", "anti-sybil", "pdg", "proofgate-g69"]},
    },
    {
        "id": "PG-G69-005",
        "name": "PsdSpectrumAndJcsProofDigest",
        "shortDescription": {"text": "Kernel PSD eigenvalue invariant or RFC 8785 JCS SHA-256 certificate mismatch."},
        "fullDescription": {
            "text": "Similarity kernel violated PSD minimum eigenvalue floor (-1e-9) or did not match pinned RFC 8785 JCS SHA-256 proof digest."
        },
        "helpUri": "https://www.rfc-editor.org/rfc/rfc8785",
        "defaultConfiguration": {"level": "error"},
        "properties": {"tags": ["cryptography", "psd-kernel", "jcs", "proofgate-g69"]},
    },
    {
        "id": "PG-G69-006",
        "name": "AlpessBorsalabContinuousParity",
        "shortDescription": {"text": "Continuous pricing monotonicity or Decimal parity probe failed."},
        "fullDescription": {
            "text": "Candidate violated 50->51 km continuous distance monotonicity, reintroduced cliff jump, or raised runtime error on Alpess/BorsaLab probes."
        },
        "helpUri": "https://docs.oasis-open.org/sarif/sarif/v2.1.0/errata01/os/sarif-v2.1.0-errata01-os-complete.html",
        "defaultConfiguration": {"level": "error"},
        "properties": {"tags": ["correctness", "financial-hygiene", "alpess", "borsalab", "proofgate-g69"]},
    },
]


def _make_sarif_result(
    *,
    rule_id: str,
    level: str,
    message_text: str,
    uri: str,
    start_line: int = 1,
    start_col: int = 1,
    snippet: str = "",
    properties: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    clean_uri = normalize_repo_relative_uri(uri)
    clean_msg = sanitize_kural3(message_text)
    line_pos = max(1, int(start_line))
    col_pos = max(1, int(start_col))
    fp = compute_line_fingerprint(rule_id, clean_uri, line_pos, snippet or clean_msg)
    res: Dict[str, Any] = {
        "ruleId": rule_id,
        "level": level,
        "message": {"text": clean_msg},
        "locations": [
            {
                "physicalLocation": {
                    "artifactLocation": {"uri": clean_uri, "uriBaseId": "%SRCROOT%"},
                    "region": {
                        "startLine": line_pos,
                        "startColumn": col_pos,
                        "endLine": line_pos,
                    },
                }
            }
        ],
        "partialFingerprints": {"primaryLocationLineHash": fp},
    }
    if properties:
        res["properties"] = properties
    return res


def evaluate_gate69(
    incumbent_code: str,
    candidate_items: Sequence[Dict[str, str]],
    tau_q1: float = 2.10,
    tau_q2: float = 1.85,
    rho_min: float = 0.35,
    max_cc_delta: int = 8,
    strict_warnings: bool = False,
    enable_domain_probes: bool = True,
    semantic_weight: float = 0.50,
    incumbent_uri: str = "alpess/veron_continuous_pricing_reference.py",
    expected_lean_cert_sha256: Optional[str] = None,
) -> Dict[str, Any]:
    """Hardened ProofGate Gate 6.9 v2.0 evaluator producing metrics + GitHub Code Scanning SARIF v2.1.0."""
    t0 = time.perf_counter()
    clean_inc_uri = normalize_repo_relative_uri(incumbent_uri, fallback_uri="incumbent.py")
    inc_analysis = analyze_source("incumbent", incumbent_code, clean_inc_uri)
    inc_hashes = inc_analysis.sub_ast_hashes
    inc_ops = inc_analysis.operator_set

    analyses: List[CandidateAnalysis] = []
    for idx, item in enumerate(candidate_items):
        cid = str(item.get("id") or f"cand_{idx + 1}")
        cpath = normalize_repo_relative_uri(item.get("path", f"candidates/{cid}.py"), fallback_uri=f"candidates/{cid}.py")
        ccode = item["code"]
        ca = analyze_source(cid, ccode, cpath)
        if not ca.is_degenerate_empty:
            overlap = len(inc_hashes.intersection(ca.sub_ast_hashes))
            ca.incumbent_retention = round(overlap / max(1, len(inc_hashes)), 6)
            ca.novel_operator_count = len(ca.operator_set - inc_ops)
        analyses.append(ca)

    domain_summary: Dict[str, Any] = {"enabled": False}
    if enable_domain_probes:
        domain_summary = run_alpess_borsalab_domain_probes(
            inc_analysis=inc_analysis,
            incumbent_code=incumbent_code,
            analyses=analyses,
            candidate_items=candidate_items,
        )

    kernel, norm_spectrum, vendi_scores = compute_schur_psd_vendi_scores(
        analyses,
        incumbent_analysis=inc_analysis,
        semantic_weight=semantic_weight if domain_summary.get("enabled") else 0.0,
    )

    sarif_results: List[Dict[str, Any]] = []
    exit_code = 0
    primary_uri = analyses[0].source_path if analyses else clean_inc_uri

    # Rule 1: PG-G69-001 (PDG + Schur-PSD Vendi Diversity Floor)
    vendi_ok = (vendi_scores["q1.0"] >= tau_q1) and (vendi_scores["q2.0"] >= tau_q2)
    if not vendi_ok:
        exit_code = exit_code or 2
        sarif_results.append(
            _make_sarif_result(
                rule_id="PG-G69-001",
                level="error",
                message_text=(
                    f"PDG+Schur Vendi diversity below floor: VS_1={vendi_scores['q1.0']:.4f} (floor {tau_q1:.2f}), "
                    f"VS_2={vendi_scores['q2.0']:.4f} (floor {tau_q2:.2f})."
                ),
                uri=primary_uri,
                start_line=1,
                start_col=1,
                properties={"vendi_scores": vendi_scores, "tau_q1": tau_q1, "tau_q2": tau_q2},
            )
        )

    # Rule 2: PG-G69-002 (Incumbent-as-Ingredient Retention + CreativeDC Novel Reachable Operator)
    qualified_incumbent = [
        ca
        for ca in analyses
        if (not ca.is_degenerate_empty)
        and ca.incumbent_retention >= rho_min
        and ca.novel_operator_count >= 1
    ]
    max_ret = max((ca.incumbent_retention for ca in analyses), default=0.0)
    if not qualified_incumbent:
        exit_code = exit_code or 3
        sarif_results.append(
            _make_sarif_result(
                rule_id="PG-G69-002",
                level="error",
                message_text=(
                    f"Incumbent-as-Ingredient check failed: max_retention={max_ret:.4f} "
                    f"(floor {rho_min:.2f}) or zero reachable novel AST operators (novel_ops >= 1 required)."
                ),
                uri=clean_inc_uri,
                start_line=1,
                start_col=1,
                properties={"max_retention": max_ret, "rho_min": rho_min},
            )
        )

    # Rule 3, 4 & 6: PG-G69-003 (Hygiene), PG-G69-004 (CC & Dead Code), PG-G69-006 (Domain Parity)
    total_hygiene_violations = 0
    total_dead_events = 0
    total_domain_failures = 0
    for ca in analyses:
        for rule_id, line, col, msg in ca.hygiene_violations:
            total_hygiene_violations += 1
            exit_code = exit_code or 4
            sarif_results.append(
                _make_sarif_result(
                    rule_id=rule_id,
                    level="error",
                    message_text=f"[{ca.candidate_id}] {msg}",
                    uri=ca.source_path,
                    start_line=line,
                    start_col=col,
                )
            )
        for d_line, d_col, d_msg in ca.dead_code_events:
            total_dead_events += 1
            if strict_warnings and exit_code == 0:
                exit_code = 5
            sarif_results.append(
                _make_sarif_result(
                    rule_id="PG-G69-004",
                    level="error" if strict_warnings else "warning",
                    message_text=f"[{ca.candidate_id}] {d_msg}",
                    uri=ca.source_path,
                    start_line=d_line,
                    start_col=d_col,
                )
            )
        cc_delta = ca.cyclomatic_complexity - inc_analysis.cyclomatic_complexity
        if cc_delta > max_cc_delta:
            if strict_warnings and exit_code == 0:
                exit_code = 5
            sarif_results.append(
                _make_sarif_result(
                    rule_id="PG-G69-004",
                    level="error" if strict_warnings else "warning",
                    message_text=(
                        f"[{ca.candidate_id}] Reachable PDG cyclomatic complexity delta +{cc_delta} "
                        f"exceeds +{max_cc_delta}."
                    ),
                    uri=ca.source_path,
                    start_line=1,
                    start_col=1,
                )
            )
        if domain_summary.get("enabled") and not ca.domain_probe_passed and not ca.hygiene_violations:
            total_domain_failures += 1
            exit_code = exit_code or 7
            for note in ca.domain_probe_notes:
                sarif_results.append(
                    _make_sarif_result(
                        rule_id="PG-G69-006",
                        level="error",
                        message_text=f"[{ca.candidate_id}] {note}",
                        uri=ca.source_path,
                        start_line=1,
                        start_col=1,
                    )
                )

    # Rule 5: PG-G69-005 (PSD Spectrum & RFC 8785 JCS SHA-256 Proof Digest)
    proof_payload = {
        "gate": GATE_ID,
        "tool_version": TOOL_VERSION,
        "vendi_scores": vendi_scores,
        "spectrum": norm_spectrum,
        "candidates": [
            {
                "id": ca.candidate_id,
                "uri": ca.source_path,
                "retention": ca.incumbent_retention,
                "novel_ops": ca.novel_operator_count,
                "cc": ca.cyclomatic_complexity,
                "hygiene_violations": len(ca.hygiene_violations),
                "dead_events": len(ca.dead_code_events),
                "domain_ok": ca.domain_probe_passed,
            }
            for ca in analyses
        ],
    }
    jcs_digest = sha256_jcs(proof_payload)
    psd_ok = vendi_scores["min_eigenvalue"] >= -1e-9
    cert_ok = (expected_lean_cert_sha256 is None) or (expected_lean_cert_sha256 == jcs_digest)

    if not psd_ok or not cert_ok:
        exit_code = exit_code or 6
        sarif_results.append(
            _make_sarif_result(
                rule_id="PG-G69-005",
                level="error",
                message_text=(
                    f"PSD spectrum or RFC 8785 JCS certificate mismatch: "
                    f"min_eig={vendi_scores['min_eigenvalue']}, jcs_sha256={jcs_digest}"
                ),
                uri=clean_inc_uri,
                start_line=1,
                start_col=1,
            )
        )

    # Compute 6-ring supermodular certification score (pure-AST co_names==())
    ring1 = 100 if vendi_ok else 40
    ring2 = 100 if bool(qualified_incumbent) else 40
    ring3 = 100 if total_hygiene_violations == 0 else 20
    ring4 = 100 if total_dead_events == 0 else (50 if strict_warnings else 85)
    ring5 = 100 if (psd_ok and cert_ok) else 20
    ring6 = 100 if total_domain_failures == 0 else 30
    gate_bps = proofgate_g69_v2_6ring_gate_bps(ring1, ring2, ring3, ring4, ring5, ring6)

    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    gate_passed = (exit_code == 0) and (gate_bps >= 6000)

    # Valid OASIS SARIF v2.1.0 root document (0 chr(36), schema-valid for github/codeql-action/upload-sarif@v3)
    sarif_doc: Dict[str, Any] = {
        "version": SARIF_VERSION,
        "properties": {
            "oasis_sarif_schema_uri": OASIS_SARIF_SCHEMA_URI,
            "gate_id": GATE_ID,
            "jcs_sha256": jcs_digest,
            "gate_bps": gate_bps,
            "currency_unit": "USD",
            "cost_usd": "0.0000",
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": TOOL_NAME,
                        "version": TOOL_VERSION,
                        "informationUri": REPO_INFORMATION_URI,
                        "rules": SARIF_RULES_CATALOG,
                    }
                },
                "automationDetails": {"id": f"{TOOL_NAME}/gate69-v2/"},
                "results": sarif_results,
                "invocations": [
                    {
                        "executionSuccessful": True,
                        "exitCode": exit_code,
                        "properties": {
                            "gate_passed": gate_passed,
                            "gate_bps": gate_bps,
                            "jcs_sha256": jcs_digest,
                            "vendi_scores": vendi_scores,
                            "elapsed_ms": elapsed_ms,
                            "cost_usd": "0.0000",
                        },
                    }
                ],
            }
        ],
    }
    assert_kural3_clean(json.dumps(sarif_doc, ensure_ascii=False))

    return {
        "verdict": "ACCEPT" if gate_passed else "REJECT",
        "gate_passed": gate_passed,
        "exit_code": exit_code,
        "gate_bps": gate_bps,
        "rings": [ring1, ring2, ring3, ring4, ring5, ring6],
        "jcs_sha256": jcs_digest,
        "elapsed_ms": elapsed_ms,
        "cost_usd": "0.0000",
        "vendi_scores": vendi_scores,
        "normalized_spectrum": norm_spectrum,
        "kernel_matrix": [[round(v, 6) for v in row] for row in kernel],
        "domain_summary": domain_summary,
        "candidates": [
            {
                "id": ca.candidate_id,
                "path": ca.source_path,
                "incumbent_retention": ca.incumbent_retention,
                "novel_operator_count": ca.novel_operator_count,
                "cyclomatic_complexity": ca.cyclomatic_complexity,
                "hygiene_violation_count": len(ca.hygiene_violations),
                "dead_code_event_count": len(ca.dead_code_events),
                "domain_probe_passed": ca.domain_probe_passed,
            }
            for ca in analyses
        ],
        "sarif": sarif_doc,
    }


def format_github_workflow_annotations(sarif_doc: Dict[str, Any]) -> List[str]:
    """Render native GitHub Actions PR diff workflow commands ('::error' / '::warning') from SARIF v2.1.0."""
    commands: List[str] = []
    runs = sarif_doc.get("runs") or []
    if not runs:
        return commands
    for res in runs[0].get("results", []):
        level = res.get("level", "warning")
        gh_cmd = "error" if level == "error" else ("warning" if level == "warning" else "notice")
        rule_id = res.get("ruleId", "PG-G69")
        msg = sanitize_kural3(str(res.get("message", {}).get("text", "")))
        msg_escaped = msg.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
        locs = res.get("locations") or []
        if locs:
            phys = locs[0].get("physicalLocation", {})
            uri = phys.get("artifactLocation", {}).get("uri", "incumbent.py")
            reg = phys.get("region", {})
            s_line = reg.get("startLine", 1)
            e_line = reg.get("endLine", s_line)
            s_col = reg.get("startColumn", 1)
            commands.append(
                f"::{gh_cmd} file={uri},line={s_line},endLine={e_line},col={s_col},title={rule_id}::{msg_escaped}"
            )
        else:
            commands.append(f"::{gh_cmd} title={rule_id}::{msg_escaped}")
    return commands


def render_github_step_summary_markdown(report: Dict[str, Any]) -> str:
    """Render GitHub Actions PR Step Summary Markdown (0 chr(36), USD only)."""
    vs = report["vendi_scores"]
    dom = report.get("domain_summary") or {}
    lines = [
        f"## ProofGate Gate 6.9 v2.0 SARIF & AST Pool Verdict: {report['verdict']}",
        "",
        f"- **Gate Score**: `{report['gate_bps']} bps` (rings `{report['rings']}`)",
        f"- **PDG + Schur-PSD Vendi**: `VS_0.5={vs['q0.5']:.4f}`, `VS_1={vs['q1.0']:.4f}`, `VS_2={vs['q2.0']:.4f}`, `min_eig={vs['min_eigenvalue']}`",
        f"- **RFC 8785 JCS SHA-256**: `{report['jcs_sha256']}`",
        f"- **Verification Cost**: `{report['cost_usd']} USD` (`{report['elapsed_ms']} ms`)",
    ]
    if dom.get("enabled"):
        lines.append(
            f"- **Live PG17 Alpess/BorsaLab Parity**: `108` shipments = `{dom['alpess_108_shipments_usd']} USD` "
            f"(exact={dom['alpess_108_exact_pg17_parity']}), `50.25 km k=3` = `{dom['veron_50_25km_k3_cents']} cents`, "
            f"BorsaLab `5`-position friction = `{dom['borsalab_5pos_exec_friction_usd']} USD`"
        )
    lines.extend(
        [
            "",
            "| Candidate ID | Path | Retention | Novel Ops | CC | Hygiene | Dead Pruned | Domain OK |",
            "| --- | --- | ---: | ---: | ---: | ---: | ---: | :---: |",
        ]
    )
    for c in report["candidates"]:
        lines.append(
            f"| `{c['id']}` | `{c['path']}` | {c['incumbent_retention']:.4f} | {c['novel_operator_count']} "
            f"| {c['cyclomatic_complexity']} | {c['hygiene_violation_count']} | {c['dead_code_event_count']} "
            f"| {'PASS' if c['domain_probe_passed'] else 'FAIL'} |"
        )
    summary_md = "\n".join(lines) + "\n"
    assert_kural3_clean(summary_md)
    return summary_md


def build_alpess_borsalab_bundle_dict() -> Dict[str, Any]:
    """Export canonical JSON bundle connecting Gate 6.9 to Alpess + BorsaLab continuous pricing AST pool."""
    bundle = {
        "bundle_id": "IS-AALPESS-E0EC69-ALPESS-BORSALAB-G69-V2",
        "konu_id": "KONU-4-ONCU-ARGE-VITRIN",
        "currency": "USD",
        "incumbent_uri": "alpess/veron_continuous_pricing_reference.py",
        "incumbent_code": ALPESS_BORSALAB_INCUMBENT_CODE,
        "live_pg17_snapshot": LIVE_PG17_ALPESS_BORSALAB_SNAPSHOT,
        "candidates": ALPESS_BORSALAB_CANDIDATE_POOL,
    }
    assert_kural3_clean(json.dumps(bundle, ensure_ascii=False))
    return bundle


# ============================================================================
# FASTAPI INTEGRATION (proofgate-live /v1/gates/g69/sarif & /evaluate)
# ============================================================================
try:
    from fastapi import APIRouter, FastAPI, HTTPException
    from pydantic import BaseModel, Field

    class CandidateInputModel(BaseModel):
        id: str = Field(..., description="Candidate AST identifier")
        path: str = Field(default="candidates/cand.py", description="Repo-relative candidate path")
        code: str = Field(..., description="Python candidate source code")

    class Gate69VerifyRequest(BaseModel):
        incumbent_code: str = Field(..., description="Incumbent reference Python source code")
        candidates: List[CandidateInputModel] = Field(..., description="Non-empty candidate AST list")
        tau_q1: float = Field(default=2.10, ge=1.0)
        tau_q2: float = Field(default=1.85, ge=1.0)
        rho_min: float = Field(default=0.35, ge=0.0, le=1.0)
        max_cc_delta: int = Field(default=8, ge=1)
        strict_warnings: bool = Field(default=False)
        enable_domain_probes: bool = Field(default=True)
        expected_lean_cert_sha256: Optional[str] = Field(default=None)

    router = APIRouter(prefix="/v1/gates/g69", tags=["ProofGate-G69-v2"])

    @router.post("/sarif")
    def post_gate69_sarif(req: Gate69VerifyRequest) -> Dict[str, Any]:
        if not req.candidates:
            raise HTTPException(status_code=422, detail="candidates must be non-empty")
        try:
            report = evaluate_gate69(
                incumbent_code=req.incumbent_code,
                candidate_items=[{"id": c.id, "path": c.path, "code": c.code} for c in req.candidates],
                tau_q1=req.tau_q1,
                tau_q2=req.tau_q2,
                rho_min=req.rho_min,
                max_cc_delta=req.max_cc_delta,
                strict_warnings=req.strict_warnings,
                enable_domain_probes=req.enable_domain_probes,
                expected_lean_cert_sha256=req.expected_lean_cert_sha256,
            )
        except SyntaxError as exc:
            raise HTTPException(status_code=422, detail=f"AST SyntaxError: {exc}") from exc
        if report["exit_code"] == 6:
            raise HTTPException(status_code=422, detail=report["sarif"])
        return report["sarif"]

    @router.post("/evaluate")
    def post_gate69_evaluate(req: Gate69VerifyRequest) -> Dict[str, Any]:
        if not req.candidates:
            raise HTTPException(status_code=422, detail="candidates must be non-empty")
        try:
            return evaluate_gate69(
                incumbent_code=req.incumbent_code,
                candidate_items=[{"id": c.id, "path": c.path, "code": c.code} for c in req.candidates],
                tau_q1=req.tau_q1,
                tau_q2=req.tau_q2,
                rho_min=req.rho_min,
                max_cc_delta=req.max_cc_delta,
                strict_warnings=req.strict_warnings,
                enable_domain_probes=req.enable_domain_probes,
                expected_lean_cert_sha256=req.expected_lean_cert_sha256,
            )
        except SyntaxError as exc:
            raise HTTPException(status_code=422, detail=f"AST SyntaxError: {exc}") from exc

    app = FastAPI(title="ProofGate Live - Gate 6.9 v2.0 SARIF Service", version=TOOL_VERSION)
    app.include_router(router)
except ImportError:
    router = None
    app = None


def run_self_test() -> Dict[str, Any]:
    """Run deterministic G69-D1..D6 + Live Alpess/BorsaLab pool self-verification."""
    assert proofgate_g69_v2_6ring_gate_bps.__code__.co_names == (), "6-ring gate must have co_names == ()"
    assert proofgate_g69_v2_6ring_gate_bps(True, 100, 100, 100, 100, 100) == -35000
    assert proofgate_g69_v2_6ring_gate_bps(59, 100, 100, 100, 100, 100) == -28000
    assert proofgate_g69_v2_6ring_gate_bps(60, 60, 60, 60, 60, 60) == 6000
    assert proofgate_g69_v2_6ring_gate_bps(100, 100, 100, 100, 100, 100) == 68400

    # G69-D2 counterexample check
    d2_ce = demonstrate_g69_d2_relu_cosine_non_psd_counterexample()
    assert d2_ce["relu_violates_psd"] is True and d2_ce["schur_preserves_psd"] is True

    # 1. Canonical 6-candidate Alpess + BorsaLab pool MUST PASS with VS_1 >= 3.0
    good_report = evaluate_gate69(
        incumbent_code=ALPESS_BORSALAB_INCUMBENT_CODE,
        candidate_items=ALPESS_BORSALAB_CANDIDATE_POOL,
        tau_q1=3.00,
        tau_q2=2.50,
        rho_min=0.35,
    )
    assert good_report["gate_passed"] is True, f"Canonical Alpess/BorsaLab pool failed: {good_report}"
    assert good_report["gate_bps"] == 68400
    assert good_report["vendi_scores"]["q1.0"] >= 3.00
    assert good_report["vendi_scores"]["min_eigenvalue"] >= -1e-9
    assert good_report["domain_summary"]["alpess_108_exact_pg17_parity"] is True
    assert good_report["domain_summary"]["veron_50_25km_k3_exact_parity"] is True
    assert " USD schema" not in good_report["sarif"]

    # 2. G69-D3: Empty/comment stubs must be rejected with PG-G69-003 and collapse Vendi to 1.0
    empty_pool = [
        {"id": "stub_1", "path": "candidates/stub_1.py", "code": ""},
        {"id": "stub_2", "path": "candidates/stub_2.py", "code": "# comment only\npass\n"},
        {"id": "stub_3", "path": "candidates/stub_3.py", "code": "'docstring only'\n"},
    ]
    empty_rep = evaluate_gate69(
        incumbent_code=ALPESS_BORSALAB_INCUMBENT_CODE,
        candidate_items=empty_pool,
        tau_q1=2.00,
        tau_q2=1.80,
        enable_domain_probes=False,
    )
    assert empty_rep["gate_passed"] is False
    assert empty_rep["vendi_scores"]["q1.0"] == 1.0

    # 3. G69-D4: Post-return dead-loop Sybil clones of incumbent must collapse to VS_1 == 1.0 and novel_ops == 0
    sybil_pool = [
        {
            "id": "sybil_a",
            "path": "candidates/sybil_a.py",
            "code": ALPESS_BORSALAB_INCUMBENT_CODE + "\n    for _dead in [1, 2, 3]:\n        _z = _dead ^ 7\n",
        },
        {
            "id": "sybil_b",
            "path": "candidates/sybil_b.py",
            "code": ALPESS_BORSALAB_INCUMBENT_CODE + "\n    if 0:\n        _w = [i for i in range(9)]\n",
        },
    ]
    sybil_rep = evaluate_gate69(
        incumbent_code=ALPESS_BORSALAB_INCUMBENT_CODE,
        candidate_items=sybil_pool,
        tau_q1=1.50,
        tau_q2=1.40,
        strict_warnings=True,
    )
    assert sybil_rep["gate_passed"] is False
    assert sybil_rep["vendi_scores"]["q1.0"] == 1.0
    assert all(c["novel_operator_count"] == 0 for c in sybil_rep["candidates"])

    # 4. G69-D5: Qualified builtins.eval, modulo by zero, and constant-folded (1 - 1) divisor must raise PG-G69-003
    bad_hygiene_pool = list(ALPESS_BORSALAB_CANDIDATE_POOL[:3]) + [
        {
            "id": "cand_escape_d5",
            "path": "candidates/cand_escape_d5.py",
            "code": (
                "import builtins\n"
                "def quote_continuous_cents(d_km, weight_kg, k_cas, mkt_c_x10, notional_cents, slip_bps, comm_bps):\n"
                "    a = builtins.eval('1 + 1')\n"
                "    b = weight_kg % 0\n"
                "    return a // (1 - 1) + b\n"
            ),
        }
    ]
    bad_rep = evaluate_gate69(
        incumbent_code=ALPESS_BORSALAB_INCUMBENT_CODE,
        candidate_items=bad_hygiene_pool,
        tau_q1=1.50,
        tau_q2=1.40,
    )
    assert bad_rep["gate_passed"] is False and bad_rep["exit_code"] == 4
    gh_cmds = format_github_workflow_annotations(bad_rep["sarif"])
    assert any("title=PG-G69-003::" in cmd for cmd in gh_cmds)

    summary_obj = {
        "verdict": "ACCEPT",
        "primary_code": "G69_V2_HARDENED_SELFTEST_PASS",
        "self_test": "PASSED",
        "d1_d6_closures_verified": 6,
        "gate_bps": good_report["gate_bps"],
        "alpess_borsalab_vendi_scores": good_report["vendi_scores"],
        "domain_summary": good_report["domain_summary"],
        "d2_relu_non_psd_counterexample": d2_ce,
        "jcs_sha256": good_report["jcs_sha256"],
        "cost_usd": "0.0000",
    }
    assert_kural3_clean(json.dumps(summary_obj, ensure_ascii=False))
    return summary_obj


def _write_github_ci_integrations(report: Dict[str, Any], emit_gh_annotations: bool, summary_out: Optional[str]) -> None:
    """Emit GitHub Actions workflow commands, GITHUB_STEP_SUMMARY, and GITHUB_OUTPUT safely (0 chr(36))."""
    if emit_gh_annotations:
        for line in format_github_workflow_annotations(report["sarif"]):
            print(line, file=sys.stderr)

    md_summary = render_github_step_summary_markdown(report)
    if summary_out:
        out_p = pathlib.Path(summary_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(md_summary, encoding="utf-8")

    env_step_summary = os.environ.get("GITHUB_STEP_SUMMARY", "").strip()
    if env_step_summary:
        with open(env_step_summary, "a", encoding="utf-8") as fh:
            fh.write(md_summary)

    env_gh_output = os.environ.get("GITHUB_OUTPUT", "").strip()
    if env_gh_output:
        with open(env_gh_output, "a", encoding="utf-8") as fh:
            fh.write(f"gate_passed={'true' if report['gate_passed'] else 'false'}\n")
            fh.write(f"verdict={report['verdict']}\n")
            fh.write(f"gate_bps={report['gate_bps']}\n")
            fh.write(f"vendi_q1={report['vendi_scores']['q1.0']}\n")
            fh.write(f"vendi_q2={report['vendi_scores']['q2.0']}\n")
            fh.write(f"jcs_sha256={report['jcs_sha256']}\n")


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="alplab-vendi-ast-synth",
        description="ProofGate Gate 6.9 v2.0 PDG+Schur-PSD Vendi, Alpess/BorsaLab AST Pool & SARIF v2.1.0 CLI",
    )
    sub = parser.add_subparsers(dest="cmd")

    g69 = sub.add_parser("gate69-verify", help="Verify AST candidate pool with Gate 6.9 v2.0 and SARIF v2.1.0")
    g69.add_argument("--bundle-json", type=str, default=None, help="Path to incumbent + candidate pool JSON")
    g69.add_argument("--export-bundle-out", type=str, default=None, help="Export canonical Alpess/BorsaLab pool JSON")
    g69.add_argument("--tau-q1", type=float, default=3.00, help="Minimum Order-1 Vendi VS_1 threshold")
    g69.add_argument("--tau-q2", type=float, default=2.50, help="Minimum Order-2 Vendi VS_2 threshold")
    g69.add_argument("--rho-min", type=float, default=0.35, help="Minimum Incumbent-as-Ingredient retention")
    g69.add_argument("--max-cc-delta", type=int, default=8, help="Max cyclomatic complexity delta over incumbent")
    g69.add_argument("--strict", action="store_true", help="Promote PG-G69-004 warnings to non-zero exit code 5")
    g69.add_argument("--no-domain-probes", action="store_true", help="Disable Alpess/BorsaLab domain probes")
    g69.add_argument("--sarif-out", type=str, default=None, help="Output file path for OASIS SARIF v2.1.0")
    g69.add_argument("--step-summary-out", type=str, default=None, help="Optional Markdown PR summary output path")
    g69.add_argument("--gh-annotations", action="store_true", help="Emit GitHub Actions PR workflow commands")
    g69.add_argument("--format", choices=("json", "sarif"), default="json", help="Stdout output format")
    g69.add_argument("--self-test", action="store_true", help="Run embedded G69-D1..D6 + Alpess/BorsaLab self-test")

    args = parser.parse_args(argv)
    if args.cmd is None or (args.cmd == "gate69-verify" and args.self_test):
        st_res = run_self_test()
        if getattr(args, "cmd", None) == "gate69-verify" and getattr(args, "sarif_out", None):
            rep = evaluate_gate69(
                incumbent_code=ALPESS_BORSALAB_INCUMBENT_CODE,
                candidate_items=ALPESS_BORSALAB_CANDIDATE_POOL,
                tau_q1=3.00,
                tau_q2=2.50,
                rho_min=0.35,
            )
            sarif_p = pathlib.Path(args.sarif_out)
            sarif_p.parent.mkdir(parents=True, exist_ok=True)
            sarif_p.write_text(json.dumps(rep["sarif"], indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(json.dumps(st_res, indent=2, ensure_ascii=False))
        return 0

    if args.export_bundle_out:
        bp = pathlib.Path(args.export_bundle_out)
        bp.parent.mkdir(parents=True, exist_ok=True)
        bp.write_text(json.dumps(build_alpess_borsalab_bundle_dict(), indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    if args.bundle_json:
        payload = json.loads(pathlib.Path(args.bundle_json).read_text(encoding="utf-8"))
        inc_code = payload["incumbent_code"]
        inc_uri = payload.get("incumbent_uri", "alpess/veron_continuous_pricing_reference.py")
        cands = payload["candidates"]
    else:
        inc_code = ALPESS_BORSALAB_INCUMBENT_CODE
        inc_uri = "alpess/veron_continuous_pricing_reference.py"
        cands = ALPESS_BORSALAB_CANDIDATE_POOL

    report = evaluate_gate69(
        incumbent_code=inc_code,
        candidate_items=cands,
        tau_q1=args.tau_q1,
        tau_q2=args.tau_q2,
        rho_min=args.rho_min,
        max_cc_delta=args.max_cc_delta,
        strict_warnings=args.strict,
        enable_domain_probes=not args.no_domain_probes,
        incumbent_uri=inc_uri,
    )

    if args.sarif_out:
        sp = pathlib.Path(args.sarif_out)
        sp.parent.mkdir(parents=True, exist_ok=True)
        sp.write_text(json.dumps(report["sarif"], indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    _write_github_ci_integrations(
        report=report,
        emit_gh_annotations=args.gh_annotations,
        summary_out=args.step_summary_out,
    )

    if args.format == "sarif":
        print(json.dumps(report["sarif"], indent=2, ensure_ascii=False))
    else:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    return int(report["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
