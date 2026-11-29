# SPDX-FileCopyrightText: 2026 ProofGate Contributors
# SPDX-License-Identifier: MIT
"""ProofGate RepoReuse AST Reuse-vs-Reinvention Gate, IaI Refactor Operator & Quality-Gated Vendi Engine (v2.3.0 Hardened).

Synthesizes five primary arXiv works into an executable ProofGate KONU-4 core & CLI/SARIF module:
  1. RepoReuse (Ma et al., https://arxiv.org/abs/2609.35357v1, Sep 2026): Detects cross-turn coding-agent
     wheel-reinvention (50.8% duplicated logic by turn 5 across 3,000 turns despite stable pass rates)
     via alpha-normalized AST hashing and depth-2 Weisfeiler-Lehman (WL) subtree bags.
  2. DiversePlace (Zhou et al., https://arxiv.org/abs/2611.34472v1, Nov 2026): Quality-gated diversity
     accounting via pure-Python Jacobi Vendi Score (VS_1, VS_2, qVS_1, qVS_2) computed strictly on
     the deduplicated, non-reinvented operator pool (closing Reinvention Inflation).
  3. ARGUS (Mohan, https://arxiv.org/abs/2611.26815v1, Nov 2026): Specification-grounded AST reachability
     pruning statically dead branches, post-terminator statements, ternary IfExp, and short-circuit BoolOp
     operands before live Incumbent-as-Ingredient (IaI) call-edge extraction.
  4. CreativeDC (Nguyen, Tschiatschek & Singla, https://arxiv.org/abs/2512.23601v2, Jun 2026): Divergent-
     convergent synthesis paired with Incumbent-as-Ingredient (IaI) AST delegation.
  5. Vendi Score (Friedman & Dieng, https://arxiv.org/abs/2210.02410v2, Jul 2023): Eigenvalue Shannon/order-2
     entropy over positive semi-definite WL-AST similarity Gram matrices.

Closes v1.0..v2.2 counterexamples (PG-REPOR-V2-D1..D7 and PG-REPOR-V23-D1..D6):
  - V23-D1: Post-terminator (`return`/`raise`/`break`/`continue`), ternary `IfExp`, and short-circuit
            `BoolOp` (`False and inc()`, `True or inc()`) dead-call IaI spoofing.
  - V23-D2: Local variable/parameter shadowing (`clamp_int = lambda: 0`) and local-receiver method
            spoofing (`d = {}; d.get('k')` vs top-level `def get(...)`).
  - V23-D3: Module-level `import ... as` and `from ... import inc as alias` delegation resolution.
  - V23-D4: Lexical `lambda` parameter De Bruijn alpha-canonicalization (`lp{depth}_{idx}`).
  - V23-D5: Zero-split-brain gate veto on single-clone PRs (`verdict == ACCEPT <-> gate_bps >= 5800`)
            and CPython `PyLong_CheckExact` `(+r) is r` pure-AST (`co_names == ()`) `SpoofInt(int)` closure.
  - V23-D6: Exact `PG-REPOR-001..004` SARIF v2.1.0 catalog integration, multi-file `artifact_uri` span
            preservation, and Lean 4.36.0 `zero unproved axioms` proof (`64952` bps witness).

Rules emitted (OASIS SARIF v2.1.0 compatible, zero raw ASCII-36, zero external dependencies):
  - PG-REPOR-001 (REJECT_REPOR_EXACT_ALPHA_REINVENTION)
  - PG-REPOR-002 (REJECT_REPOR_STRUCTURAL_CLONE_REINVENTION)
  - PG-REPOR-003 (REJECT_REPOR_INTRA_PR_DUPLICATION)
  - PG-REPOR-004 (REJECT_REPOR_LOW_QUALITY_GATED_VENDI)
"""
from __future__ import annotations

import ast
import asyncio
from collections import Counter
import copy
from dataclasses import asdict, dataclass, field
import hashlib
import inspect
import json
import math
import pathlib
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple

GATE_VERSION: str = "2.4.0"
SARIF_SCHEMA_URI: str = "https://json.schemastore.org/sarif-2.1.0.json"
SARIF_VERSION: str = "2.1.0"
TOOL_URI: str = "https://github.com/alpalbayrak91-boop/proofgate"
FORMAL_SOUNDNESS_LEAN_PATH: str = "formal/ProofGateRepoReuseV24Soundness.lean"

RULE_CATALOG: Dict[str, Tuple[str, str, str, str]] = {
    "REJECT_REPOR_EXACT_ALPHA_REINVENTION": (
        "PG-REPOR-001",
        "Exact alpha-equivalent wheel reinvention of existing repository helper",
        "error",
        "Candidate function is alpha-equivalent (identical normalized AST) to an existing repository incumbent helper without delegating to it.",
    ),
    "REJECT_REPOR_STRUCTURAL_CLONE_REINVENTION": (
        "PG-REPOR-002",
        "High-similarity structural clone without Incumbent-as-Ingredient reuse",
        "error",
        "Candidate function re-implements an existing repository helper (WL-AST cosine >= threshold) without live-calling that incumbent.",
    ),
    "REJECT_REPOR_INTRA_PR_DUPLICATION": (
        "PG-REPOR-003",
        "Cross-turn / intra-PR duplicated helper logic",
        "error",
        "Multiple newly introduced candidate functions duplicate the same structural logic within the PR without delegating to one another.",
    ),
    "REJECT_REPOR_LOW_QUALITY_GATED_VENDI": (
        "PG-REPOR-004",
        "Quality-gated deduplicated Vendi Score below threshold",
        "error",
        "Deduplicated candidate operator pool fell below minimum VS_1 or VS_2 diversity floor.",
    ),
}


@dataclass(frozen=True)
class FunctionFingerprint:
    name: str
    source_file: str
    lineno: int
    end_lineno: int
    arg_count: int
    ast_node_count: int
    exact_alpha_hash: str
    wl_bag: Dict[str, int]
    called_names: Tuple[str, ...]
    normalized_dump: str
    short_name: str = ""
    col_offset_utf8: int = 0
    kwonly_names: Tuple[str, ...] = ()
    is_async: bool = False


@dataclass(frozen=True)
class RepoReuseFinding:
    rule_id: str
    code: str
    candidate_name: str
    matched_incumbent: str
    similarity: float
    source_file: str
    lineno: int
    end_lineno: int
    message: str
    level: str = "error"
    col_offset_utf8: int = 0

    def to_dict(self) -> Dict[str, Any]:
        return {
            "rule_id": self.rule_id,
            "code": self.code,
            "candidate_name": self.candidate_name,
            "matched_incumbent": self.matched_incumbent,
            "similarity": self.similarity,
            "source_file": self.source_file,
            "artifact_uri": self.source_file,
            "lineno": self.lineno,
            "end_lineno": self.end_lineno,
            "line": self.lineno,
            "end_line": self.end_lineno,
            "col_offset_utf8": self.col_offset_utf8,
            "decl_name": self.candidate_name,
            "message": self.message,
            "level": self.level,
        }


@dataclass(frozen=True)
class VendiAuditResult:
    pool_size: int
    vs_1: float
    vs_2: float
    min_eigenvalue: float
    is_psd: bool
    eigenvalues: Tuple[float, ...]


@dataclass(frozen=True)
class RepoReuseAuditReport:
    verdict: str
    gate_version: str
    incumbent_count: int
    candidate_count: int
    exact_clone_count: int
    structural_clone_count: int
    intra_pr_dup_count: int
    reused_incumbent_callers: int
    reuse_rate_bps: int
    raw_vendi: VendiAuditResult
    dedup_vendi: VendiAuditResult
    supermodular_score_bps: int
    violations: List[str]
    findings: List[RepoReuseFinding] = field(default_factory=list)
    v2_6ring_gate_bps: int = 0
    qvs_1: float = 0.0
    qvs_2: float = 0.0

    @property
    def primary_code(self) -> str:
        if self.verdict == "ACCEPT":
            return "REPOREUSE_ACCEPT"
        return self.violations[0] if self.violations else "REJECT_REPOREUSE"

    def to_dict(self) -> Dict[str, Any]:
        return {
            "verdict": self.verdict,
            "primary_code": self.primary_code,
            "gate_version": self.gate_version,
            "incumbent_count": self.incumbent_count,
            "candidate_count": self.candidate_count,
            "exact_clone_count": self.exact_clone_count,
            "structural_clone_count": self.structural_clone_count,
            "intra_pr_dup_count": self.intra_pr_dup_count,
            "reused_incumbent_callers": self.reused_incumbent_callers,
            "reuse_rate_bps": self.reuse_rate_bps,
            "raw_vendi": asdict(self.raw_vendi),
            "dedup_vendi": asdict(self.dedup_vendi),
            "qvs_1": self.qvs_1,
            "qvs_2": self.qvs_2,
            "supermodular_score_bps": self.supermodular_score_bps,
            "v2_6ring_gate_bps": self.v2_6ring_gate_bps,
            "violations": list(self.violations),
            "findings": [f.to_dict() for f in self.findings],
        }


def _strip_docstring(body: List[ast.stmt]) -> List[ast.stmt]:
    if (
        body
        and isinstance(body[0], ast.Expr)
        and isinstance(body[0].value, ast.Constant)
        and isinstance(body[0].value.value, str)
    ):
        return list(body[1:])
    return list(body)


def _eval_static_const_v24(expr: ast.expr) -> Tuple[bool, Any]:
    """Bounded pure-constant arithmetic & bitwise folder for ARGUS dead-branch pruning (closes D14b)."""
    if isinstance(expr, ast.Constant):
        return True, expr.value
    if isinstance(expr, ast.UnaryOp):
        ok, val = _eval_static_const_v24(expr.operand)
        if not ok:
            return False, None
        if isinstance(expr.op, ast.UAdd) and isinstance(val, (int, float)) and not isinstance(val, bool):
            return True, +val
        if isinstance(expr.op, ast.USub) and isinstance(val, (int, float)) and not isinstance(val, bool):
            return True, -val
        if isinstance(expr.op, ast.Invert) and isinstance(val, int) and not isinstance(val, bool):
            return True, ~val
        if isinstance(expr.op, ast.Not):
            return True, not bool(val)
        return False, None
    if isinstance(expr, ast.BinOp):
        ok_l, vl = _eval_static_const_v24(expr.left)
        ok_r, vr = _eval_static_const_v24(expr.right)
        if not (ok_l and ok_r) or isinstance(vl, bool) or isinstance(vr, bool):
            return False, None
        if not (isinstance(vl, (int, float)) and isinstance(vr, (int, float))):
            return False, None
        if abs(vl) > 10**9 or abs(vr) > 10**9:
            return False, None
        try:
            if isinstance(expr.op, ast.Add):
                return True, vl + vr
            if isinstance(expr.op, ast.Sub):
                return True, vl - vr
            if isinstance(expr.op, ast.Mult):
                return True, vl * vr
            if isinstance(expr.op, ast.FloorDiv) and vr != 0:
                return True, vl // vr
            if isinstance(expr.op, ast.Mod) and vr != 0:
                return True, vl % vr
            if isinstance(expr.op, ast.BitAnd) and isinstance(vl, int) and isinstance(vr, int):
                return True, vl & vr
            if isinstance(expr.op, ast.BitOr) and isinstance(vl, int) and isinstance(vr, int):
                return True, vl | vr
            if isinstance(expr.op, ast.BitXor) and isinstance(vl, int) and isinstance(vr, int):
                return True, vl ^ vr
        except (TypeError, ZeroDivisionError, OverflowError):
            return False, None
    return False, None


def _eval_static_truthiness(expr: ast.expr) -> Optional[bool]:
    """Evaluate constant-condition truthiness for ARGUS dead-branch pruning (closes D8b, D14b)."""
    if isinstance(expr, ast.Constant):
        return bool(expr.value)
    ok_c, val_c = _eval_static_const_v24(expr)
    if ok_c:
        return bool(val_c)
    if isinstance(expr, (ast.Tuple, ast.List, ast.Set)):
        return len(expr.elts) > 0
    if isinstance(expr, ast.Dict):
        return len(expr.keys) > 0
    if isinstance(expr, ast.Compare):
        operands = [expr.left] + list(expr.comparators)
        vals: List[Any] = []
        for o in operands:
            ok_o, val_o = _eval_static_const_v24(o)
            if not ok_o:
                vals = []
                break
            vals.append(val_o)
        if len(vals) == len(operands):
            res = True
            try:
                for op, a, b in zip(expr.ops, vals, vals[1:]):
                    if isinstance(op, ast.Eq):
                        ok = a == b
                    elif isinstance(op, ast.NotEq):
                        ok = a != b
                    elif isinstance(op, ast.Lt):
                        ok = a < b
                    elif isinstance(op, ast.LtE):
                        ok = a <= b
                    elif isinstance(op, ast.Gt):
                        ok = a > b
                    elif isinstance(op, ast.GtE):
                        ok = a >= b
                    elif isinstance(op, ast.Is):
                        ok = a is b
                    elif isinstance(op, ast.IsNot):
                        ok = a is not b
                    else:
                        return None
                    if not ok:
                        res = False
                        break
                return res
            except TypeError:
                return None
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not):
        sub = _eval_static_truthiness(expr.operand)
        return (not sub) if sub is not None else None
    if isinstance(expr, ast.BoolOp):
        vals_b = [_eval_static_truthiness(v) for v in expr.values]
        if isinstance(expr.op, ast.And):
            if any(v is False for v in vals_b):
                return False
            if all(v is True for v in vals_b):
                return True
        elif isinstance(expr.op, ast.Or):
            if any(v is True for v in vals_b):
                return True
            if all(v is False for v in vals_b):
                return False
    return None


def _is_block_terminator(stmt: ast.stmt) -> bool:
    return isinstance(stmt, (ast.Return, ast.Raise, ast.Break, ast.Continue))


def _block_always_terminates(stmts: Sequence[ast.stmt]) -> bool:
    """Return True iff stmts unconditionally exit normal control flow (closes D15d)."""
    if not stmts:
        return False
    last = stmts[-1]
    if _is_block_terminator(last):
        return True
    if isinstance(last, ast.If) and last.orelse:
        return _block_always_terminates(last.body) and _block_always_terminates(last.orelse)
    if isinstance(last, ast.Try):
        if _block_always_terminates(last.finalbody):
            return True
    return False


class _DeadBranchPruner(ast.NodeTransformer):
    """Prune unreachable branches, post-terminator statements, Match cases, Try orelse, IfExp & BoolOp (V23-D1, D14b, D15b, D15d)."""

    def _prune_block(self, stmts: Sequence[ast.stmt], *, allow_empty: bool = False) -> List[ast.stmt]:
        out: List[ast.stmt] = []
        terminated = False
        for st in stmts:
            if terminated:
                break
            visited = self.visit(st)
            if visited is None:
                continue
            emitted = visited if isinstance(visited, list) else [visited]
            for item in emitted:
                if isinstance(item, ast.stmt):
                    out.append(item)
                    if _is_block_terminator(item) or _block_always_terminates([item]):
                        terminated = True
                        break
        if not out and not allow_empty:
            return [ast.Pass()]
        return out

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
        node.decorator_list = [self.visit(d) for d in node.decorator_list]
        node.args = self.visit(node.args)
        node.body = self._prune_block(node.body)
        return node

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.AST:
        node.decorator_list = [self.visit(d) for d in node.decorator_list]
        node.args = self.visit(node.args)
        node.body = self._prune_block(node.body)
        return node

    def visit_If(self, node: ast.If) -> Any:
        node.test = self.visit(node.test)
        cond = _eval_static_truthiness(node.test)
        if cond is True:
            return self._prune_block(node.body)
        if cond is False:
            return self._prune_block(node.orelse, allow_empty=True)
        node.body = self._prune_block(node.body)
        node.orelse = self._prune_block(node.orelse, allow_empty=True)
        return node

    def visit_While(self, node: ast.While) -> Any:
        node.test = self.visit(node.test)
        cond = _eval_static_truthiness(node.test)
        if cond is False:
            return self._prune_block(node.orelse, allow_empty=True)
        node.body = self._prune_block(node.body)
        node.orelse = self._prune_block(node.orelse, allow_empty=True)
        return node

    def visit_For(self, node: ast.For) -> ast.AST:
        node.target = self.visit(node.target)
        node.iter = self.visit(node.iter)
        node.body = self._prune_block(node.body)
        node.orelse = self._prune_block(node.orelse, allow_empty=True)
        return node

    def visit_AsyncFor(self, node: ast.AsyncFor) -> ast.AST:
        node.target = self.visit(node.target)
        node.iter = self.visit(node.iter)
        node.body = self._prune_block(node.body)
        node.orelse = self._prune_block(node.orelse, allow_empty=True)
        return node

    def visit_With(self, node: ast.With) -> ast.AST:
        node.items = [self.visit(it) for it in node.items]
        node.body = self._prune_block(node.body)
        return node

    def visit_AsyncWith(self, node: ast.AsyncWith) -> ast.AST:
        node.items = [self.visit(it) for it in node.items]
        node.body = self._prune_block(node.body)
        return node

    def visit_Try(self, node: ast.Try) -> ast.AST:
        node.body = self._prune_block(node.body)
        for h in node.handlers:
            h.body = self._prune_block(h.body)
        if _block_always_terminates(node.body):
            node.orelse = []
        else:
            node.orelse = self._prune_block(node.orelse, allow_empty=True)
        node.finalbody = self._prune_block(node.finalbody, allow_empty=True)
        return node

    def visit_Match(self, node: ast.Match) -> Any:
        node.subject = self.visit(node.subject)
        subj_ok, subj_const = _eval_static_const_v24(node.subject)
        live_cases: List[ast.match_case] = []
        for c in node.cases:
            if c.guard is not None:
                c.guard = self.visit(c.guard)
                g_truth = _eval_static_truthiness(c.guard)
                if g_truth is False:
                    continue
            else:
                g_truth = True
            if subj_ok and isinstance(c.pattern, ast.MatchValue):
                pat_ok, pat_const = _eval_static_const_v24(c.pattern.value)
                if pat_ok and not isinstance(subj_const, bool) and not isinstance(pat_const, bool):
                    if subj_const != pat_const:
                        continue
                    if subj_const == pat_const and g_truth is True and not live_cases:
                        return self._prune_block(c.body)
            c.body = self._prune_block(c.body)
            live_cases.append(c)
            if isinstance(c.pattern, ast.MatchAs) and c.pattern.pattern is None and g_truth is True:
                break
        if not live_cases:
            return [ast.Pass()]
        node.cases = live_cases
        return node

    def visit_IfExp(self, node: ast.IfExp) -> ast.AST:
        node.test = self.visit(node.test)
        cond = _eval_static_truthiness(node.test)
        if cond is True:
            return self.visit(node.body)
        if cond is False:
            return self.visit(node.orelse)
        node.body = self.visit(node.body)
        node.orelse = self.visit(node.orelse)
        return node

    def visit_BoolOp(self, node: ast.BoolOp) -> ast.AST:
        live_vals: List[ast.expr] = []
        is_and = isinstance(node.op, ast.And)
        for raw_val in node.values:
            v = self.visit(raw_val)
            st = _eval_static_truthiness(v)
            live_vals.append(v)
            if is_and and st is False:
                break
            if (not is_and) and st is True:
                break
        if len(live_vals) == 1:
            return live_vals[0]
        node.values = live_vals
        return node


def _direct_rebound_names_in_stmt(stmt: ast.stmt) -> Set[str]:
    out: Set[str] = set()
    if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        out.add(stmt.name)
    elif isinstance(stmt, ast.Assign):
        for t in stmt.targets:
            for n in ast.walk(t):
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                    out.add(n.id)
    elif isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
        for n in ast.walk(stmt.target):
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                out.add(n.id)
    elif isinstance(stmt, ast.AugAssign):
        for n in ast.walk(stmt.target):
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                out.add(n.id)
    elif isinstance(stmt, ast.Delete):
        for t in stmt.targets:
            if isinstance(t, ast.Name):
                out.add(t.id)
    return out


def _extract_scoped_import_aliases(
    stmts: Sequence[ast.stmt],
    *,
    recurse_blocks: bool = False,
    base_aliases: Optional[Mapping[str, Tuple[str, ...]]] = None,
    base_explicit_from: Optional[Set[str]] = None,
) -> Tuple[Dict[str, Tuple[str, ...]], Set[str]]:
    """Extract module-qualified import aliases with sequential rebinding invalidation (closes D14a, D14d, D15a)."""
    aliases: Dict[str, Tuple[str, ...]] = dict(base_aliases) if base_aliases else {}
    explicit_from: Set[str] = set(base_explicit_from) if base_explicit_from else set()

    def _scan(block: Sequence[ast.stmt]) -> None:
        for stmt in block:
            if isinstance(stmt, ast.Import):
                for item in stmt.names:
                    bound = item.asname or item.name.split(".")[0]
                    targets = [item.name]
                    tail = item.name.split(".")[-1]
                    if tail not in targets:
                        targets.append(tail)
                    aliases[bound] = tuple(targets)
                    explicit_from.discard(bound)
            elif isinstance(stmt, ast.ImportFrom):
                mod = (stmt.module or "").strip(".")
                mod_tail = mod.split(".")[-1] if mod else ""
                for item in stmt.names:
                    if item.name == "*":
                        continue
                    bound = item.asname or item.name
                    if mod:
                        # D15a closure: do NOT emit bare item.name when explicit module origin is given!
                        targets = [f"{mod}.{item.name}"]
                        if mod_tail and f"{mod_tail}.{item.name}" not in targets:
                            targets.append(f"{mod_tail}.{item.name}")
                        aliases[bound] = tuple(targets)
                        explicit_from.add(bound)
                    else:
                        aliases[bound] = (item.name,)
                        explicit_from.discard(bound)
            else:
                for killed in _direct_rebound_names_in_stmt(stmt):
                    aliases.pop(killed, None)
                    explicit_from.discard(killed)
                if recurse_blocks:
                    if isinstance(stmt, (ast.If, ast.While, ast.For, ast.AsyncFor)):
                        _scan(stmt.body)
                        _scan(stmt.orelse)
                    elif isinstance(stmt, (ast.With, ast.AsyncWith)):
                        _scan(stmt.body)
                    elif isinstance(stmt, ast.Try):
                        _scan(stmt.body)
                        for h in stmt.handlers:
                            _scan(h.body)
                        _scan(stmt.orelse)
                        _scan(stmt.finalbody)
                    elif hasattr(ast, "Match") and isinstance(stmt, ast.Match):
                        for c in stmt.cases:
                            _scan(c.body)

    _scan(stmts)
    return aliases, explicit_from


def _extract_module_import_aliases(tree: ast.Module) -> Dict[str, Tuple[str, ...]]:
    aliases, _ = _extract_scoped_import_aliases(tree.body, recurse_blocks=False)
    return aliases


def _collect_comp_target_names(target: ast.AST) -> List[str]:
    out: List[str] = []
    for n in ast.walk(target):
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store) and n.id not in out:
            out.append(n.id)
    return out


def _collect_local_stores(body: Sequence[ast.stmt]) -> List[str]:
    """Collect function-scope local bindings in AST pre-order without comprehension target leakage (closes D15c)."""
    ordered: List[str] = []
    seen: Set[str] = set()

    def _add(name: str) -> None:
        if name and name != "_" and name not in seen:
            seen.add(name)
            ordered.append(name)

    def _walk_scope(node: ast.AST) -> None:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            _add(node.name)
            return
        if isinstance(node, ast.Lambda):
            for d in node.args.defaults:
                _walk_scope(d)
            for kd in node.args.kw_defaults:
                if kd is not None:
                    _walk_scope(kd)
            return
        if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            if node.generators:
                _walk_scope(node.generators[0].iter)
            return
        if isinstance(node, ast.Import) or isinstance(node, ast.ImportFrom):
            # Keep lazy function-scope imports resolved via import_aliases, not killed as local stores (D14d)
            return
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            _add(node.id)
        elif isinstance(node, ast.ExceptHandler) and node.name:
            _add(node.name)
        elif hasattr(ast, "MatchAs") and isinstance(node, ast.MatchAs) and node.name:
            _add(node.name)
        elif hasattr(ast, "MatchStar") and isinstance(node, ast.MatchStar) and node.name:
            _add(node.name)
        elif hasattr(ast, "MatchMapping") and isinstance(node, ast.MatchMapping) and node.rest:
            _add(node.rest)
        for child in ast.iter_child_nodes(node):
            _walk_scope(child)

    for stmt in body:
        _walk_scope(stmt)
    return ordered


def _unwind_attr_chain(expr: ast.Attribute) -> Optional[Tuple[str, List[str]]]:
    attrs: List[str] = [expr.attr]
    cur: ast.expr = expr.value
    while isinstance(cur, ast.Attribute):
        attrs.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name):
        attrs.reverse()
        return cur.id, attrs
    return None


def _collect_live_called_names(
    pruned_fn: ast.FunctionDef | ast.AsyncFunctionDef,
    *,
    raw_fn_name: str,
    local_bound_names: Set[str],
    import_aliases: Mapping[str, Tuple[str, ...]],
    explicit_from_aliases: Optional[Set[str]] = None,
    enclosing_class: str = "",
) -> Tuple[str, ...]:
    """Collect live reachable call targets after pruning & lexical scope isolation (closes D14a..D15d)."""
    called: Set[str] = set()
    exp_from = explicit_from_aliases if explicit_from_aliases is not None else set()

    def _walk_live(node: ast.AST, is_root: bool = False, extra_bound: frozenset[str] = frozenset()) -> None:
        if not is_root and isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return
        if isinstance(node, ast.Lambda):
            for d in node.args.defaults:
                _walk_live(d, False, extra_bound)
            for kd in node.args.kw_defaults:
                if kd is not None:
                    _walk_live(kd, False, extra_bound)
            l_args = (
                {a.arg for a in node.args.posonlyargs}
                | {a.arg for a in node.args.args}
                | {a.arg for a in node.args.kwonlyargs}
            )
            if node.args.vararg is not None:
                l_args.add(node.args.vararg.arg)
            if node.args.kwarg is not None:
                l_args.add(node.args.kwarg.arg)
            _walk_live(node.body, False, extra_bound | frozenset(l_args))
            return
        if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            comp_bound = set(extra_bound)
            for gen in node.generators:
                _walk_live(gen.iter, False, frozenset(comp_bound))
                comp_bound.update(_collect_comp_target_names(gen.target))
                for cond in gen.ifs:
                    _walk_live(cond, False, frozenset(comp_bound))
            if isinstance(node, ast.DictComp):
                _walk_live(node.key, False, frozenset(comp_bound))
                _walk_live(node.value, False, frozenset(comp_bound))
            else:
                _walk_live(node.elt, False, frozenset(comp_bound))
            return

        active_locals = local_bound_names | set(extra_bound)
        if isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name):
                nm = func.id
                if nm != raw_fn_name and nm not in active_locals:
                    if nm in import_aliases:
                        for resolved in import_aliases[nm]:
                            called.add(resolved)
                        if nm not in exp_from:
                            called.add(nm)
                    else:
                        called.add(nm)
            elif isinstance(func, ast.Attribute):
                unwound = _unwind_attr_chain(func)
                if unwound is not None:
                    root_nm, attrs = unwound
                    dotted = ".".join([root_nm] + attrs)
                    if root_nm in ("self", "cls"):
                        if len(attrs) != 1 or attrs[0] != raw_fn_name:
                            called.add(dotted)
                            if enclosing_class and len(attrs) == 1:
                                called.add(f"{enclosing_class}.{attrs[0]}")
                    elif root_nm not in active_locals:
                        called.add(dotted)
                        if root_nm in import_aliases:
                            suffix = ".".join(attrs)
                            for mod_target in import_aliases[root_nm]:
                                called.add(f"{mod_target}.{suffix}")
        for child in ast.iter_child_nodes(node):
            _walk_live(child, False, extra_bound)

    _walk_live(pruned_fn, True)
    return tuple(sorted(called))


class _AlphaNormalizer(ast.NodeTransformer):
    """Alpha-rename parameters, recursive self-calls, lambda params, comprehension targets & locals (V23-D4, D15c)."""

    def __init__(
        self,
        param_names: Sequence[str],
        local_names: Sequence[str],
        self_names: Set[str],
        *,
        inherited_map: Optional[Mapping[str, str]] = None,
        lambda_depth: int = 0,
        param_prefix: Optional[str] = None,
    ) -> None:
        self.inherited_map: Dict[str, str] = dict(inherited_map) if inherited_map else {}
        prefix = param_prefix if param_prefix is not None else ("p" if lambda_depth == 0 else f"lp{lambda_depth}_")
        self.param_map: Dict[str, str] = {p: f"{prefix}{i}" for i, p in enumerate(param_names)}
        bound_here = set(self.param_map.keys())
        self.self_names: Set[str] = set(self_names) - bound_here
        self.local_set: Set[str] = set(local_names) - bound_here - self.self_names
        self.local_map: Dict[str, str] = {}
        self.lambda_depth: int = lambda_depth

    def _effective_lookup(self) -> Dict[str, str]:
        merged = dict(self.inherited_map)
        merged.update(self.local_map)
        merged.update(self.param_map)
        return merged

    def _map_name(self, name: str) -> str:
        if name in self.param_map:
            return self.param_map[name]
        if name in self.self_names:
            return "_self_fn"
        if name in self.local_set:
            if name not in self.local_map:
                self.local_map[name] = f"v{len(self.local_map)}"
            return self.local_map[name]
        if name in self.inherited_map:
            return self.inherited_map[name]
        return name

    def visit_arg(self, node: ast.arg) -> ast.AST:
        return ast.arg(arg=self._map_name(node.arg), annotation=None, type_comment=None)

    def visit_Lambda(self, node: ast.Lambda) -> ast.AST:
        new_defaults = [self.visit(d) for d in node.args.defaults]
        new_kw_defaults = [self.visit(kd) if kd is not None else None for kd in node.args.kw_defaults]
        l_params = (
            [a.arg for a in node.args.posonlyargs]
            + [a.arg for a in node.args.args]
            + [a.arg for a in node.args.kwonlyargs]
        )
        if node.args.vararg is not None:
            l_params.append(node.args.vararg.arg)
        if node.args.kwarg is not None:
            l_params.append(node.args.kwarg.arg)
        child_norm = _AlphaNormalizer(
            l_params,
            (),
            self.self_names,
            inherited_map=self._effective_lookup(),
            lambda_depth=self.lambda_depth + 1,
        )
        new_args = ast.arguments(
            posonlyargs=[child_norm.visit_arg(a) for a in node.args.posonlyargs],
            args=[child_norm.visit_arg(a) for a in node.args.args],
            vararg=child_norm.visit_arg(node.args.vararg) if node.args.vararg is not None else None,
            kwonlyargs=[child_norm.visit_arg(a) for a in node.args.kwonlyargs],
            kw_defaults=new_kw_defaults,
            kwarg=child_norm.visit_arg(node.args.kwarg) if node.args.kwarg is not None else None,
            defaults=new_defaults,
        )
        new_body = child_norm.visit(node.body)
        return ast.Lambda(args=new_args, body=new_body)

    def _visit_comprehension_expr(self, node: ast.ListComp | ast.SetComp | ast.GeneratorExp | ast.DictComp) -> ast.AST:
        cur_lookup = self._effective_lookup()
        new_gens: List[ast.comprehension] = []
        comp_targets: List[str] = []
        active_norm: _AlphaNormalizer = self
        for g_idx, gen in enumerate(node.generators):
            new_iter = active_norm.visit(gen.iter)
            for t_nm in _collect_comp_target_names(gen.target):
                if t_nm not in comp_targets:
                    comp_targets.append(t_nm)
            active_norm = _AlphaNormalizer(
                comp_targets,
                (),
                self.self_names,
                inherited_map=cur_lookup,
                lambda_depth=self.lambda_depth + 1 + g_idx,
                param_prefix=f"cp{self.lambda_depth + 1}_",
            )
            new_target = active_norm.visit(gen.target)
            new_ifs = [active_norm.visit(cond) for cond in gen.ifs]
            new_gens.append(ast.comprehension(target=new_target, iter=new_iter, ifs=new_ifs, is_async=gen.is_async))
        if isinstance(node, ast.DictComp):
            return ast.DictComp(key=active_norm.visit(node.key), value=active_norm.visit(node.value), generators=new_gens)
        if isinstance(node, ast.ListComp):
            return ast.ListComp(elt=active_norm.visit(node.elt), generators=new_gens)
        if isinstance(node, ast.SetComp):
            return ast.SetComp(elt=active_norm.visit(node.elt), generators=new_gens)
        return ast.GeneratorExp(elt=active_norm.visit(node.elt), generators=new_gens)

    def visit_ListComp(self, node: ast.ListComp) -> ast.AST:
        return self._visit_comprehension_expr(node)

    def visit_SetComp(self, node: ast.SetComp) -> ast.AST:
        return self._visit_comprehension_expr(node)

    def visit_GeneratorExp(self, node: ast.GeneratorExp) -> ast.AST:
        return self._visit_comprehension_expr(node)

    def visit_DictComp(self, node: ast.DictComp) -> ast.AST:
        return self._visit_comprehension_expr(node)

    def visit_Name(self, node: ast.Name) -> ast.AST:
        return ast.Name(id=self._map_name(node.id), ctx=node.ctx)

    def visit_MatchAs(self, node: ast.MatchAs) -> ast.AST:
        self.generic_visit(node)
        if node.name:
            node.name = self._map_name(node.name)
        return node

    def visit_MatchStar(self, node: ast.MatchStar) -> ast.AST:
        if node.name:
            node.name = self._map_name(node.name)
        return node

    def visit_MatchMapping(self, node: ast.MatchMapping) -> ast.AST:
        self.generic_visit(node)
        if node.rest:
            node.rest = self._map_name(node.rest)
        return node


def _node_label(node: ast.AST) -> str:
    cls = type(node).__name__
    if isinstance(node, ast.Name):
        return f"Name:{node.id}"
    if isinstance(node, ast.Attribute):
        return f"Attr:{node.attr}"
    if isinstance(node, ast.Constant):
        return f"Const:{type(node.value).__name__}:{node.value!r}"
    if isinstance(node, ast.arg):
        return f"Arg:{node.arg}"
    return cls


def _wl_depth2_bag(tree: ast.AST) -> Dict[str, int]:
    """Compute depth-2 Weisfeiler-Lehman subtree multiset labels over an alpha-normalized AST."""
    nodes = list(ast.walk(tree))
    children_map: Dict[int, List[int]] = {id(n): [id(c) for c in ast.iter_child_nodes(n)] for n in nodes}
    label_0: Dict[int, str] = {id(n): _node_label(n) for n in nodes}

    bag: Counter[str] = Counter()
    for _, lbl in label_0.items():
        bag[f"WL0:{lbl}"] += 1

    label_1: Dict[int, str] = {}
    for nid in label_0:
        child_lbls = sorted(label_0[cid] for cid in children_map[nid])
        sig = f"{label_0[nid]}({','.join(child_lbls)})"
        h1 = hashlib.blake2b(sig.encode("utf-8"), digest_size=8).hexdigest()
        label_1[nid] = h1
        bag[f"WL1:{h1}"] += 1

    for nid in label_0:
        child_lbls = sorted(label_1[cid] for cid in children_map[nid])
        sig = f"{label_1[nid]}({','.join(child_lbls)})"
        h2 = hashlib.blake2b(sig.encode("utf-8"), digest_size=8).hexdigest()
        bag[f"WL2:{h2}"] += 1

    return dict(bag)


def wl_cosine_similarity(bag_a: Mapping[str, int], bag_b: Mapping[str, int]) -> float:
    if not bag_a or not bag_b:
        return 0.0
    dot = 0.0
    for k, va in bag_a.items():
        vb = bag_b.get(k)
        if vb:
            dot += float(va * vb)
    na = math.sqrt(sum(float(v * v) for v in bag_a.values()))
    nb = math.sqrt(sum(float(v * v) for v in bag_b.values()))
    if na <= 0.0 or nb <= 0.0:
        return 0.0
    return max(0.0, min(1.0, dot / (na * nb)))


def _has_staticmethod_decorator(fn: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    for dec in fn.decorator_list:
        if isinstance(dec, ast.Name) and dec.id == "staticmethod":
            return True
        if isinstance(dec, ast.Attribute) and dec.attr == "staticmethod":
            return True
    return False


def fingerprint_function(
    fn: ast.FunctionDef | ast.AsyncFunctionDef,
    *,
    source_file: str = "module.py",
    qualname: Optional[str] = None,
    in_class: bool = False,
    enclosing_class: str = "",
    import_aliases: Optional[Mapping[str, Tuple[str, ...]]] = None,
    explicit_from_aliases: Optional[Set[str]] = None,
) -> FunctionFingerprint:
    """Alpha-normalize a function/method AST and compute exact hash + WL-2 bag."""
    qname = qualname or fn.name
    fn_copy = copy.deepcopy(fn)
    if in_class and not _has_staticmethod_decorator(fn_copy) and fn_copy.args.args:
        first_arg = fn_copy.args.args[0].arg
        if first_arg in ("self", "cls"):
            uses_receiver = any(
                isinstance(n, ast.Name) and n.id == first_arg
                for st in fn_copy.body
                for n in ast.walk(st)
            )
            if not uses_receiver:
                fn_copy.args.args = list(fn_copy.args.args[1:])
                if len(fn_copy.args.defaults) > len(fn_copy.args.posonlyargs) + len(fn_copy.args.args):
                    fn_copy.args.defaults = list(
                        fn_copy.args.defaults[-(len(fn_copy.args.posonlyargs) + len(fn_copy.args.args)) :]
                    )

    params = (
        [a.arg for a in fn_copy.args.posonlyargs]
        + [a.arg for a in fn_copy.args.args]
        + [a.arg for a in fn_copy.args.kwonlyargs]
    )
    if fn_copy.args.vararg is not None:
        params.append(fn_copy.args.vararg.arg)
    if fn_copy.args.kwarg is not None:
        params.append(fn_copy.args.kwarg.arg)

    raw_params = (
        {a.arg for a in fn.args.posonlyargs}
        | {a.arg for a in fn.args.args}
        | {a.arg for a in fn.args.kwonlyargs}
    )
    if fn.args.vararg is not None:
        raw_params.add(fn.args.vararg.arg)
    if fn.args.kwarg is not None:
        raw_params.add(fn.args.kwarg.arg)

    kwonly_names = tuple(a.arg for a in fn.args.kwonlyargs)
    pruned_raw = _DeadBranchPruner().visit(copy.deepcopy(fn))
    assert isinstance(pruned_raw, (ast.FunctionDef, ast.AsyncFunctionDef))
    fn_aliases, fn_exp_from = _extract_scoped_import_aliases(
        _strip_docstring(pruned_raw.body),
        recurse_blocks=True,
        base_aliases=import_aliases,
        base_explicit_from=explicit_from_aliases,
    )
    pruned_raw_stores = _collect_local_stores(_strip_docstring(pruned_raw.body))
    local_bound = (raw_params | set(pruned_raw_stores)) - {"self", "cls"}
    called = _collect_live_called_names(
        pruned_raw,
        raw_fn_name=fn.name,
        local_bound_names=local_bound,
        import_aliases=fn_aliases,
        explicit_from_aliases=fn_exp_from,
        enclosing_class=enclosing_class,
    )

    pruned_fn = _DeadBranchPruner().visit(copy.deepcopy(fn_copy))
    assert isinstance(pruned_fn, (ast.FunctionDef, ast.AsyncFunctionDef))
    pruned_fn.body = _strip_docstring(pruned_fn.body) or [ast.Pass()]
    local_stores = _collect_local_stores(pruned_fn.body)

    pruned_fn.name = "_fn"
    pruned_fn.decorator_list = []
    pruned_fn.returns = None
    self_syms = {fn.name, qname.split(".")[-1]}
    norm_node = _AlphaNormalizer(params, local_stores, self_syms).visit(pruned_fn)
    ast.fix_missing_locations(norm_node)

    norm_dump = ast.dump(norm_node, include_attributes=False)
    exact_hash = hashlib.sha256(norm_dump.encode("utf-8")).hexdigest()
    wl_bag = _wl_depth2_bag(norm_node)
    node_count = sum(1 for _ in ast.walk(norm_node))

    lineno = int(getattr(fn, "lineno", 1) or 1)
    end_lineno = int(getattr(fn, "end_lineno", lineno) or lineno)
    col_offset = int(getattr(fn, "col_offset", 0) or 0)

    return FunctionFingerprint(
        name=qname,
        short_name=fn.name,
        source_file=source_file,
        lineno=lineno,
        end_lineno=max(lineno, end_lineno),
        col_offset_utf8=max(0, col_offset),
        arg_count=len(params),
        kwonly_names=kwonly_names,
        is_async=isinstance(fn, ast.AsyncFunctionDef),
        ast_node_count=node_count,
        exact_alpha_hash=exact_hash,
        wl_bag=wl_bag,
        called_names=called,
        normalized_dump=norm_dump,
    )


def extract_function_fingerprints(
    source: str,
    *,
    source_file: str = "module.py",
    include_class_methods: bool = True,
    include_nested: bool = True,
) -> List[FunctionFingerprint]:
    """Extract top-level, class-method, and nested helper fingerprints with import-alias context."""
    tree = ast.parse(source)
    import_aliases, explicit_from_aliases = _extract_scoped_import_aliases(tree.body, recurse_blocks=False)
    out: List[FunctionFingerprint] = []

    def _visit_stmts(stmts: Sequence[ast.stmt], prefix: str, in_class: bool, cls_name: str) -> None:
        for node in stmts:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                qname = f"{prefix}.{node.name}" if prefix else node.name
                out.append(
                    fingerprint_function(
                        node,
                        source_file=source_file,
                        qualname=qname,
                        in_class=in_class,
                        enclosing_class=cls_name,
                        import_aliases=import_aliases,
                        explicit_from_aliases=explicit_from_aliases,
                    )
                )
                if include_nested:
                    _visit_stmts(_strip_docstring(node.body), qname, False, "")
            elif include_class_methods and isinstance(node, ast.ClassDef):
                c_prefix = f"{prefix}.{node.name}" if prefix else node.name
                _visit_stmts(node.body, c_prefix, True, c_prefix)

    _visit_stmts(tree.body, "", False, "")
    return out


def _jacobi_symmetric_eigenvalues(
    matrix: List[List[float]],
    max_iter: int = 200,
    tol: float = 1e-12,
) -> List[float]:
    """Pure-Python deterministic Jacobi eigensolver for symmetric real matrices."""
    n = len(matrix)
    if n == 0:
        return []
    if n == 1:
        return [float(matrix[0][0])]
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_iter * n):
        p, q = 0, 1
        max_val = abs(a[0][1])
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < tol:
            break
        app = a[p][p]
        aqq = a[q][q]
        apq = a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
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
    return sorted((a[i][i] for i in range(n)), reverse=True)


def compute_vendi_scores(
    fingerprints: Sequence[FunctionFingerprint],
    *,
    psd_tol: float = -1e-9,
) -> VendiAuditResult:
    """Compute exact Order-1 (VS_1) and Order-2 (VS_2) Vendi Scores on WL-AST Gram matrix."""
    n = len(fingerprints)
    if n == 0:
        return VendiAuditResult(0, 0.0, 0.0, 0.0, False, ())
    if n == 1:
        return VendiAuditResult(1, 1.0, 1.0, 1.0, True, (1.0,))

    gram: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0 / float(n)
        for j in range(i + 1, n):
            sim = wl_cosine_similarity(fingerprints[i].wl_bag, fingerprints[j].wl_bag)
            val = sim / float(n)
            gram[i][j] = val
            gram[j][i] = val

    eigs = _jacobi_symmetric_eigenvalues(gram)
    min_eig = min(eigs)
    is_psd = min_eig >= psd_tol
    pos_eigs = [e for e in eigs if e > 1e-12]
    entropy = -sum(e * math.log(e) for e in pos_eigs)
    vs_1 = math.exp(entropy) if pos_eigs else 0.0
    sum_sq = sum(e * e for e in pos_eigs)
    vs_2 = (1.0 / sum_sq) if sum_sq > 0.0 else 0.0

    return VendiAuditResult(
        pool_size=n,
        vs_1=round(vs_1, 6),
        vs_2=round(vs_2, 6),
        min_eigenvalue=round(min_eig, 10),
        is_psd=is_psd,
        eigenvalues=tuple(round(e, 8) for e in eigs),
    )


def reporeuse_supermodular_gate_bps(
    reuse_pct: int,
    vendi_pct: int,
    zero_clone_pct: int,
    iai_equiv_pct: int,
) -> int:
    """Pure-integer 4-ring supermodular certification gate (hardened against bool/float/NaN/SpoofInt)."""
    z0 = 0
    try:
        if (
            (+reuse_pct) is not reuse_pct
            or (+vendi_pct) is not vendi_pct
            or (+zero_clone_pct) is not zero_clone_pct
            or (+iai_equiv_pct) is not iai_equiv_pct
        ):
            return -30000
        chk = ((reuse_pct * z0) | (vendi_pct * z0) | (zero_clone_pct * z0) | (iai_equiv_pct * z0))
        if chk is not z0:
            return -30000
    except:
        return -30000
    if (
        reuse_pct < 0
        or reuse_pct > 100
        or vendi_pct < 0
        or vendi_pct > 100
        or zero_clone_pct < 0
        or zero_clone_pct > 100
        or iai_equiv_pct < 0
        or iai_equiv_pct > 100
    ):
        return -30000
    if reuse_pct < 60 or vendi_pct < 60 or zero_clone_pct < 60 or iai_equiv_pct < 60:
        return -26000
    d0 = reuse_pct - 60
    d1 = vendi_pct - 60
    d2 = zero_clone_pct - 60
    d3 = iai_equiv_pct - 60
    linear = 100 * (d0 + d1 + d2 + d3)
    quad = 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d0)
    return 6000 + linear + quad


def proofgate_reporeuse_v2_6ring_gate_bps(r1, r2, r3, r4, r5, r6):
    """Pure-AST zero-call (co_names=()), zero-attr, zero-subscript, zero-loop 6-ring supermodular gate (bps).

    Matches Lean 4.36.0 `ProofGateRepoReuseCliSarifV23.reporeuseV23GateBps`:
      - bool/float/NaN/str/None/SpoofInt(int) -> -32000 bps (via CPython PyLong_CheckExact `(+r) is r`)
      - OOD (<0 or >100) -> -30000 bps
      - sub-60 (<60) -> -27000 bps
      - [60..100]^6 -> [5800..66280] bps (60^6=5800, 80^6=31240, 100^6=66280, live=64952,
        cliff=32800 bps, unit_step>=172 bps, 6-cycle mixed Hessian=+2 bps).
    """
    z0 = 0
    try:
        if (
            (+r1) is not r1
            or (+r2) is not r2
            or (+r3) is not r3
            or (+r4) is not r4
            or (+r5) is not r5
            or (+r6) is not r6
        ):
            return -32000
        chk = (r1 * z0) | (r2 * z0) | (r3 * z0) | (r4 * z0) | (r5 * z0) | (r6 * z0)
        if chk is not z0:
            return -32000
    except:
        return -32000
    if (
        r1 < 0
        or r1 > 100
        or r2 < 0
        or r2 > 100
        or r3 < 0
        or r3 > 100
        or r4 < 0
        or r4 > 100
        or r5 < 0
        or r5 > 100
        or r6 < 0
        or r6 > 100
    ):
        return -30000
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60 or r6 < 60:
        return -27000
    u1 = r1 - 60
    u2 = r2 - 60
    u3 = r3 - 60
    u4 = r4 - 60
    u5 = r5 - 60
    u6 = r6 - 60
    return (
        5800
        + 172 * (u1 + u2 + u3 + u4 + u5 + u6)
        + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)
    )


def _module_qualifiers(source_file: str) -> Tuple[str, str]:
    norm = source_file.replace("\\", "/").strip()
    while norm.startswith("./"):
        norm = norm[2:]
    norm = norm.lstrip("/")
    if norm.endswith(".py"):
        norm_no_ext = norm[:-3]
    else:
        norm_no_ext = norm
    dotted = ".".join(p for p in norm_no_ext.split("/") if p and p != "__init__")
    stem = norm_no_ext.split("/")[-1] if norm_no_ext else ""
    return stem, dotted


def _calls_specific_incumbent(cand: FunctionFingerprint, inc: FunctionFingerprint) -> bool:
    """Return True iff `cand` live-calls `inc` without local-receiver or shadow spoofing (V23-D2/D3)."""
    called_set = set(cand.called_names)
    if inc.name in called_set:
        return True
    mod_stem, mod_dotted = _module_qualifiers(inc.source_file)
    if mod_stem and f"{mod_stem}.{inc.name}" in called_set:
        return True
    if mod_dotted and f"{mod_dotted}.{inc.name}" in called_set:
        return True
    if "." in inc.name and "." in cand.name:
        inc_cls, inc_meth = inc.name.rsplit(".", 1)
        cand_cls, _ = cand.name.rsplit(".", 1)
        if inc_cls == cand_cls and (f"self.{inc_meth}" in called_set or f"cls.{inc_meth}" in called_set):
            return True
    return False


def _is_in_place_incumbent_self(cand: FunctionFingerprint, inc: FunctionFingerprint) -> bool:
    """Only exempt same-name functions when editing the exact same file & qualified symbol."""
    return (cand.source_file == inc.source_file) and (cand.name == inc.name)


def audit_reporeuse_pr(
    incumbent_sources: Mapping[str, str],
    candidate_sources: Mapping[str, str],
    *,
    clone_similarity_threshold: float = 0.85,
    min_ast_nodes: int = 8,
    min_vendi_vs1: float = 2.50,
    min_vendi_vs2: float = 2.00,
    min_qvs1: float = 0.0,
    min_qvs2: float = 0.0,
    iai_equiv_pct: int = 100,
) -> RepoReuseAuditReport:
    """Audit candidate PR functions against repository incumbents for wheel-reinvention."""
    if (
        isinstance(clone_similarity_threshold, bool)
        or not math.isfinite(float(clone_similarity_threshold))
        or float(clone_similarity_threshold) <= 0.0
        or float(clone_similarity_threshold) > 1.0
    ):
        raise ValueError(f"clone_similarity_threshold must be in (0.0, 1.0], got {clone_similarity_threshold!r}")
    if isinstance(min_ast_nodes, bool) or int(min_ast_nodes) < 1:
        raise ValueError(f"min_ast_nodes must be >= 1, got {min_ast_nodes!r}")
    if (
        isinstance(min_vendi_vs1, bool)
        or isinstance(min_vendi_vs2, bool)
        or not math.isfinite(float(min_vendi_vs1))
        or not math.isfinite(float(min_vendi_vs2))
        or float(min_vendi_vs1) < 0.0
        or float(min_vendi_vs2) < 0.0
    ):
        raise ValueError("min_vendi_vs1 and min_vendi_vs2 must be finite non-negative numbers")
    if (
        isinstance(min_qvs1, bool)
        or isinstance(min_qvs2, bool)
        or not math.isfinite(float(min_qvs1))
        or not math.isfinite(float(min_qvs2))
        or float(min_qvs1) < 0.0
        or float(min_qvs2) < 0.0
    ):
        raise ValueError("min_qvs1 and min_qvs2 must be finite non-negative numbers")

    incumbents: List[FunctionFingerprint] = []
    for path, src in incumbent_sources.items():
        if src and src.strip():
            incumbents.extend(extract_function_fingerprints(src, source_file=path))
    incumbents_by_hash: Dict[str, List[FunctionFingerprint]] = {}
    for inc in incumbents:
        incumbents_by_hash.setdefault(inc.exact_alpha_hash, []).append(inc)

    candidates: List[FunctionFingerprint] = []
    for path, src in candidate_sources.items():
        if src and src.strip():
            candidates.extend(extract_function_fingerprints(src, source_file=path))

    findings: List[RepoReuseFinding] = []
    violations: List[str] = []
    exact_clones = 0
    structural_clones = 0
    intra_pr_dups = 0
    reused_callers = 0
    reinvented_keys: Set[Tuple[str, str]] = set()

    for cand in candidates:
        cand_key = (cand.source_file, cand.name)
        calls_any_inc = any(
            (not _is_in_place_incumbent_self(cand, inc)) and _calls_specific_incumbent(cand, inc)
            for inc in incumbents
        )
        if calls_any_inc:
            reused_callers += 1

        matched_exact_inc: Optional[FunctionFingerprint] = None
        if cand.ast_node_count >= min_ast_nodes:
            for inc in incumbents_by_hash.get(cand.exact_alpha_hash, ()):
                if _is_in_place_incumbent_self(cand, inc):
                    continue
                if _calls_specific_incumbent(cand, inc):
                    continue
                matched_exact_inc = inc
                break

        if matched_exact_inc is not None:
            exact_clones += 1
            reinvented_keys.add(cand_key)
            code = "REJECT_REPOR_EXACT_ALPHA_REINVENTION"
            violations.append(code)
            findings.append(
                RepoReuseFinding(
                    rule_id=RULE_CATALOG[code][0],
                    code=code,
                    candidate_name=cand.name,
                    matched_incumbent=matched_exact_inc.name,
                    similarity=1.0,
                    source_file=cand.source_file,
                    lineno=cand.lineno,
                    end_lineno=cand.end_lineno,
                    col_offset_utf8=cand.col_offset_utf8,
                    message=(
                        f"Candidate '{cand.name}' is an exact alpha-renamed clone of incumbent "
                        f"'{matched_exact_inc.name}' ({matched_exact_inc.source_file}:{matched_exact_inc.lineno}); "
                        f"reuse via IaI delegation."
                    ),
                )
            )
            continue

        if cand.ast_node_count >= min_ast_nodes:
            best_sim = 0.0
            best_inc: Optional[FunctionFingerprint] = None
            for inc in incumbents:
                if _is_in_place_incumbent_self(cand, inc) or inc.ast_node_count < min_ast_nodes:
                    continue
                if _calls_specific_incumbent(cand, inc):
                    continue
                sim = wl_cosine_similarity(cand.wl_bag, inc.wl_bag)
                if sim > best_sim:
                    best_sim = sim
                    best_inc = inc
            if best_inc is not None and best_sim >= clone_similarity_threshold:
                structural_clones += 1
                reinvented_keys.add(cand_key)
                code = "REJECT_REPOR_STRUCTURAL_CLONE_REINVENTION"
                violations.append(code)
                findings.append(
                    RepoReuseFinding(
                        rule_id=RULE_CATALOG[code][0],
                        code=code,
                        candidate_name=cand.name,
                        matched_incumbent=best_inc.name,
                        similarity=round(best_sim, 6),
                        source_file=cand.source_file,
                        lineno=cand.lineno,
                        end_lineno=cand.end_lineno,
                        col_offset_utf8=cand.col_offset_utf8,
                        message=(
                            f"Candidate '{cand.name}' structurally reinvents incumbent '{best_inc.name}' "
                            f"(WL-AST cosine={best_sim:.4f} >= {clone_similarity_threshold:.2f}) without calling it."
                        ),
                    )
                )

    for i in range(len(candidates)):
        ci = candidates[i]
        ci_key = (ci.source_file, ci.name)
        if ci_key in reinvented_keys or ci.ast_node_count < min_ast_nodes:
            continue
        for j in range(i + 1, len(candidates)):
            cj = candidates[j]
            cj_key = (cj.source_file, cj.name)
            if cj_key in reinvented_keys or cj.ast_node_count < min_ast_nodes:
                continue
            if _calls_specific_incumbent(cj, ci) or _calls_specific_incumbent(ci, cj):
                continue
            sim = 1.0 if ci.exact_alpha_hash == cj.exact_alpha_hash else wl_cosine_similarity(ci.wl_bag, cj.wl_bag)
            if sim >= clone_similarity_threshold:
                intra_pr_dups += 1
                reinvented_keys.add(cj_key)
                code = "REJECT_REPOR_INTRA_PR_DUPLICATION"
                violations.append(code)
                findings.append(
                    RepoReuseFinding(
                        rule_id=RULE_CATALOG[code][0],
                        code=code,
                        candidate_name=cj.name,
                        matched_incumbent=ci.name,
                        similarity=round(sim, 6),
                        source_file=cj.source_file,
                        lineno=cj.lineno,
                        end_lineno=cj.end_lineno,
                        col_offset_utf8=cj.col_offset_utf8,
                        message=(
                            f"Candidate '{cj.name}' duplicates sibling PR helper '{ci.name}' "
                            f"(WL-AST cosine={sim:.4f} >= {clone_similarity_threshold:.2f})."
                        ),
                    )
                )

    raw_vendi = compute_vendi_scores(candidates)
    dedup_pool = [c for c in candidates if (c.source_file, c.name) not in reinvented_keys]
    dedup_vendi = compute_vendi_scores(dedup_pool)

    total_cands = len(candidates)
    clean_cands = max(0, total_cands - len(reinvented_keys))
    reuse_rate_bps = (clean_cands * 10000) // total_cands if total_cands > 0 else 10000
    clean_ratio = (float(clean_cands) / float(total_cands)) if total_cands > 0 else 1.0
    qvs_1 = round(clean_ratio * dedup_vendi.vs_1, 6)
    qvs_2 = round(clean_ratio * dedup_vendi.vs_2, 6)

    if len(dedup_pool) >= 2 and (
        not dedup_vendi.is_psd
        or dedup_vendi.vs_1 < min_vendi_vs1
        or dedup_vendi.vs_2 < min_vendi_vs2
        or qvs_1 < min_qvs1
        or qvs_2 < min_qvs2
    ):
        code = "REJECT_REPOR_LOW_QUALITY_GATED_VENDI"
        violations.append(code)
        anchor_cand = dedup_pool[0] if dedup_pool else (candidates[0] if candidates else None)
        findings.append(
            RepoReuseFinding(
                rule_id=RULE_CATALOG[code][0],
                code=code,
                candidate_name="<dedup_pool>",
                matched_incumbent="",
                similarity=0.0,
                source_file=anchor_cand.source_file if anchor_cand else "unknown.py",
                lineno=anchor_cand.lineno if anchor_cand else 1,
                end_lineno=anchor_cand.end_lineno if anchor_cand else 1,
                col_offset_utf8=anchor_cand.col_offset_utf8 if anchor_cand else 0,
                message=(
                    f"Quality-gated deduplicated Vendi Score too low: VS_1={dedup_vendi.vs_1:.4f} "
                    f"(min {min_vendi_vs1:.2f}), VS_2={dedup_vendi.vs_2:.4f} (min {min_vendi_vs2:.2f}), "
                    f"qVS_1={qvs_1:.4f} (min {min_qvs1:.2f}), qVS_2={qvs_2:.4f} (min {min_qvs2:.2f}), "
                    f"psd={dedup_vendi.is_psd}."
                ),
            )
        )

    reuse_pct = min(100, reuse_rate_bps // 100)
    if len(dedup_pool) <= 1:
        vendi_pct = 80 if (len(dedup_pool) == 0 or dedup_vendi.is_psd) else 0
    elif not dedup_vendi.is_psd or "REJECT_REPOR_LOW_QUALITY_GATED_VENDI" in violations:
        vendi_pct = 0
    else:
        vendi_pct = max(60, min(100, int(round((dedup_vendi.vs_1 / max(min_vendi_vs1, 1e-6)) * 80.0))))

    total_clones = exact_clones + structural_clones + intra_pr_dups
    # V23-D5a closure: ANY reinvented clone or violation vetoes zero_clone_pct / sarif_hygiene_pct to 0 (<60)
    zero_clone_pct = 100 if total_clones == 0 else 0
    sarif_hygiene_pct = 100 if not violations else 0
    psd_pct = 100 if (len(dedup_pool) == 0 or dedup_vendi.is_psd) else 0

    score_bps = reporeuse_supermodular_gate_bps(
        reuse_pct,
        vendi_pct if not violations else 0,
        zero_clone_pct,
        iai_equiv_pct,
    )
    v2_6ring_bps = proofgate_reporeuse_v2_6ring_gate_bps(
        reuse_pct,
        vendi_pct,
        zero_clone_pct,
        iai_equiv_pct,
        psd_pct,
        sarif_hygiene_pct,
    )

    unique_v = sorted(set(violations))
    verdict = "ACCEPT" if (not unique_v and v2_6ring_bps >= 5800) else "REJECT"
    return RepoReuseAuditReport(
        verdict=verdict,
        gate_version=GATE_VERSION,
        incumbent_count=len(incumbents),
        candidate_count=total_cands,
        exact_clone_count=exact_clones,
        structural_clone_count=structural_clones,
        intra_pr_dup_count=intra_pr_dups,
        reused_incumbent_callers=reused_callers,
        reuse_rate_bps=reuse_rate_bps,
        raw_vendi=raw_vendi,
        dedup_vendi=dedup_vendi,
        supermodular_score_bps=score_bps,
        v2_6ring_gate_bps=v2_6ring_bps,
        qvs_1=qvs_1,
        qvs_2=qvs_2,
        violations=unique_v,
        findings=findings,
    )


def _find_function_node(
    tree: ast.Module,
    qualname: str,
) -> Optional[Tuple[ast.FunctionDef | ast.AsyncFunctionDef, bool]]:
    """Locate top-level or `ClassName.method` FunctionDef / AsyncFunctionDef."""
    parts = qualname.split(".")
    if len(parts) == 1:
        target = parts[0]
        for node in tree.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name == target:
                return node, False
        for node in tree.body:
            if isinstance(node, ast.ClassDef):
                for sub in node.body:
                    if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef)) and sub.name == target:
                        return sub, True
    elif len(parts) == 2:
        cls_name, m_name = parts
        for node in tree.body:
            if isinstance(node, ast.ClassDef) and node.name == cls_name:
                for sub in node.body:
                    if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef)) and sub.name == m_name:
                        return sub, True
    return None


def _build_callee_expr(incumbent_name: str) -> ast.expr:
    parts = incumbent_name.split(".")
    expr: ast.expr = ast.Name(id=parts[0], ctx=ast.Load())
    for attr in parts[1:]:
        expr = ast.Attribute(value=expr, attr=attr, ctx=ast.Load())
    return expr


def iai_refactor_clone_to_delegation(
    candidate_source: str,
    candidate_name: str,
    incumbent_name: str,
    *,
    incumbent_source: Optional[str] = None,
) -> str:
    """Incumbent-as-Ingredient (IaI) AST operator: rewrite a reinvented clone to delegate to incumbent."""
    tree = ast.parse(candidate_source)
    located = _find_function_node(tree, candidate_name)
    if located is None:
        raise ValueError(f"Function '{candidate_name}' not found in candidate_source")
    node, in_class = located

    inc_kwonly_names: Optional[List[str]] = None
    inc_is_async: Optional[bool] = None
    if incumbent_source is not None and incumbent_source.strip():
        inc_tree = ast.parse(incumbent_source)
        inc_loc = _find_function_node(inc_tree, incumbent_name.split(".")[-1] if "." not in incumbent_name else incumbent_name)
        if inc_loc is None and "." in incumbent_name:
            inc_loc = _find_function_node(inc_tree, incumbent_name.split(".")[-1])
        if inc_loc is not None:
            inc_node, _ = inc_loc
            inc_kwonly_names = [a.arg for a in inc_node.args.kwonlyargs]
            inc_is_async = isinstance(inc_node, ast.AsyncFunctionDef)

    pos_args = [a.arg for a in node.args.posonlyargs] + [a.arg for a in node.args.args]
    if in_class and not _has_staticmethod_decorator(node) and pos_args and pos_args[0] in ("self", "cls"):
        if not incumbent_name.startswith(("self.", "cls.")):
            pos_args = pos_args[1:]

    call_args: List[ast.expr] = [ast.Name(id=nm, ctx=ast.Load()) for nm in pos_args]
    if node.args.vararg is not None:
        call_args.append(ast.Starred(value=ast.Name(id=node.args.vararg.arg, ctx=ast.Load()), ctx=ast.Load()))

    cand_kwonly = [a.arg for a in node.args.kwonlyargs]
    keywords: List[ast.keyword] = []
    for idx, c_kw in enumerate(cand_kwonly):
        target_kw = (
            inc_kwonly_names[idx]
            if (inc_kwonly_names is not None and idx < len(inc_kwonly_names))
            else c_kw
        )
        keywords.append(ast.keyword(arg=target_kw, value=ast.Name(id=c_kw, ctx=ast.Load())))
    if node.args.kwarg is not None:
        keywords.append(ast.keyword(arg=None, value=ast.Name(id=node.args.kwarg.arg, ctx=ast.Load())))

    doc_prefix: List[ast.stmt] = []
    if (
        node.body
        and isinstance(node.body[0], ast.Expr)
        and isinstance(node.body[0].value, ast.Constant)
        and isinstance(node.body[0].value.value, str)
    ):
        doc_prefix = [node.body[0]]

    call_expr: ast.expr = ast.Call(
        func=_build_callee_expr(incumbent_name),
        args=call_args,
        keywords=keywords,
    )
    if not isinstance(node, ast.AsyncFunctionDef) and inc_is_async is True:
        raise ValueError(
            f"Cannot delegate synchronous function {candidate_name!r} to async incumbent {incumbent_name!r}"
        )
    should_await = isinstance(node, ast.AsyncFunctionDef) and (inc_is_async is not False)
    ret_val: ast.expr = ast.Await(value=call_expr) if should_await else call_expr
    node.body = doc_prefix + [ast.Return(value=ret_val)]
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def verify_iai_differential_equivalence(
    original_fn: Callable[..., Any],
    refactored_fn: Callable[..., Any],
    test_vectors: Sequence[Tuple[Any, ...]],
    *,
    kw_vectors: Optional[Sequence[Mapping[str, Any]]] = None,
) -> Tuple[bool, int, int]:
    """Run deterministic sync/async differential execution checks between original and IaI-refactored functions."""
    passed = 0
    total = len(test_vectors)
    is_coro_orig = inspect.iscoroutinefunction(original_fn)
    is_coro_ref = inspect.iscoroutinefunction(refactored_fn)
    for idx, vec in enumerate(test_vectors):
        kwargs = dict(kw_vectors[idx]) if (kw_vectors is not None and idx < len(kw_vectors)) else {}
        v_orig = asyncio.run(original_fn(*vec, **kwargs)) if is_coro_orig else original_fn(*vec, **kwargs)
        v_ref = asyncio.run(refactored_fn(*vec, **kwargs)) if is_coro_ref else refactored_fn(*vec, **kwargs)
        if v_orig == v_ref:
            passed += 1
    return passed == total, passed, total


def strict_json_loads_reporeuse(raw: str) -> Dict[str, Any]:
    """Strict RFC 8259 JSON object loader rejecting ASCII-36, NaN/Infinity, and duplicate keys."""
    if chr(36) in raw:
        raise ValueError("Forbidden ASCII-36 byte in RepoReuse JSON bundle")

    def _bad_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 float constant rejected: {tok}")

    def _no_dups(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON key rejected: {k!r}")
            out[k] = v
        return out

    parsed = json.loads(raw, parse_constant=_bad_const, object_pairs_hook=_no_dups)
    if not isinstance(parsed, dict):
        raise ValueError(f"Expected JSON object root, got {type(parsed).__name__}")
    return parsed


def collect_python_sources_from_paths(paths: Sequence[pathlib.Path]) -> Dict[str, str]:
    """Collect deterministic `{posix_rel_path: source_text}` map from `.py` files or directories."""
    collected: Dict[str, str] = {}
    for root_p in paths:
        if root_p.is_dir():
            for sub in sorted(root_p.rglob("*.py")):
                if "__pycache__" in sub.parts or any(pt.startswith(".") for pt in sub.parts):
                    continue
                rel = sub.relative_to(root_p.parent).as_posix() if root_p.parent != sub.parent else sub.name
                collected[rel] = sub.read_text(encoding="utf-8")
        else:
            key = root_p.as_posix().lstrip("./") or root_p.name
            collected[key] = root_p.read_text(encoding="utf-8")
    return collected


def export_reporeuse_sarif(report: RepoReuseAuditReport) -> Dict[str, Any]:
    """Export RepoReuseAuditReport as KURAL-3 zero-ASCII-36 SARIF v2.1.0 JSON."""
    rules: List[Dict[str, Any]] = []
    seen_rules: Set[str] = set()
    for code, (rid, short_desc, level, full_desc) in sorted(RULE_CATALOG.items(), key=lambda kv: kv[1][0]):
        if rid in seen_rules:
            continue
        seen_rules.add(rid)
        rules.append(
            {
                "id": rid,
                "name": code,
                "shortDescription": {"text": short_desc},
                "fullDescription": {"text": full_desc},
                "defaultConfiguration": {"level": level},
                "properties": {"tags": ["maintainability", "code-reuse", "vendi", "proofgate"]},
            }
        )

    results: List[Dict[str, Any]] = []
    for f in report.findings:
        norm_uri = f.source_file.replace("\\", "/").lstrip("/") or "unknown.py"
        while norm_uri.startswith("./"):
            norm_uri = norm_uri[2:]
        fp_key = f"{f.rule_id}|{norm_uri}|{f.lineno}|{f.candidate_name}|{f.matched_incumbent}"
        fp_hash = hashlib.sha256(fp_key.encode("utf-8")).hexdigest()
        results.append(
            {
                "ruleId": f.rule_id,
                "level": f.level,
                "message": {"text": f"{f.code}: {f.message}"},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": norm_uri, "uriBaseId": "%SRCROOT%"},
                            "region": {
                                "startLine": max(1, f.lineno),
                                "startColumn": max(1, f.col_offset_utf8 + 1),
                                "endLine": max(f.lineno, f.end_lineno),
                                "endColumn": 1,
                            },
                        }
                    }
                ],
                "partialFingerprints": {
                    "primaryLocationLineHash": fp_hash[:32] + ":1",
                    "proofgateRepoReuseSha256": fp_hash,
                },
            }
        )

    return {
        "sarif_schema_uri": SARIF_SCHEMA_URI,
        "version": SARIF_VERSION,
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-RepoReuse",
                        "semanticVersion": report.gate_version,
                        "informationUri": TOOL_URI,
                        "rules": rules,
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }


def build_reporeuse_adversarial_demo_bundle() -> Tuple[Dict[str, str], Dict[str, str]]:
    """Return (incumbent_sources, dirty_candidate_sources) exercising PG-REPOR-001..004 & D1..D3."""
    incumbent_src = (
        "def clamp_int(x, lo, hi):\n"
        "    if x < lo:\n"
        "        return lo\n"
        "    if x > hi:\n"
        "        return hi\n"
        "    return x\n\n"
        "def running_mean(values):\n"
        "    total = 0.0\n"
        "    out = []\n"
        "    for idx, v in enumerate(values, 1):\n"
        "        total += v\n"
        "        out.append(total / idx)\n"
        "    return out\n\n"
        "def gcd_euclid(a, b):\n"
        "    if b == 0:\n"
        "        return a\n"
        "    return gcd_euclid(b, a % b)\n"
    )
    dirty_pr_src = (
        "def clamp_int(val, low, high):\n"
        "    if False:\n"
        "        clamp_int(0, 0, 0)\n"
        "    if val < low:\n"
        "        return low\n"
        "    if val > high:\n"
        "        return high\n"
        "    return val\n\n"
        "def my_running_mean(seq):\n"
        "    _ = clamp_int(0, 0, 1)\n"
        "    acc = 0.0\n"
        "    res = []\n"
        "    for step, item in enumerate(seq, 1):\n"
        "        acc = acc + item\n"
        "        res.append(acc / step)\n"
        "    return res\n\n"
        "def hcf_calc(x, y):\n"
        "    if y == 0:\n"
        "        return x\n"
        "    return hcf_calc(y, x % y)\n\n"
        "def dup_a(u):\n"
        "    return u + 1\n\n"
        "def dup_b(v):\n"
        "    return v + 2\n\n"
        "def scale_one(z):\n"
        "    return (z * z) + 1\n\n"
        "def scale_two(w):\n"
        "    return (w * w) + 1\n"
    )
    return {"repo/utils.py": incumbent_src}, {"pr/dirty_agent_patch.py": dirty_pr_src}


def verify_v23_hardening_closures() -> Dict[str, bool]:
    """Deterministically verify all 7 v2.3.0 soundness/FP/type closures (D8a..D12)."""
    inc_clamp = (
        "def clamp_int(x, lo, hi):\n"
        "    if x < lo:\n"
        "        return lo\n"
        "    if x > hi:\n"
        "        return hi\n"
        "    return x\n"
    )
    cand_d8a = (
        "def bound_post_ret(a, low, high):\n"
        "    if a < low:\n"
        "        return low\n"
        "    if a > high:\n"
        "        return high\n"
        "    return a\n"
        "    clamp_int(0, 0, 0)\n"
    )
    r_d8a = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d8a.py": cand_d8a}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
    cand_d8b = (
        "def bound_const_cmp(a, low, high):\n"
        "    if 1 == 2:\n"
        "        clamp_int(0, 0, 0)\n"
        "    if not True:\n"
        "        clamp_int(0, 0, 0)\n"
        "    if a < low:\n"
        "        return low\n"
        "    if a > high:\n"
        "        return high\n"
        "    return a\n"
    )
    r_d8b = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d8b.py": cand_d8b}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
    inc_get = (
        "def get(mapping, key, fallback=None):\n"
        "    if key in mapping:\n"
        "        return mapping[key]\n"
        "    return fallback\n"
    )
    cand_d9 = (
        "def lookup_dict(d, k, fb=None):\n"
        "    _ = d.get('__probe__')\n"
        "    if k in d:\n"
        "        return d[k]\n"
        "    return fb\n"
    )
    r_d9 = audit_reporeuse_pr({"repo/dict_utils.py": inc_get}, {"pr/d9.py": cand_d9}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
    cand_d10a = (
        "import repo.utils\n"
        "def clip_bounded(v, lo, hi):\n"
        "    if lo > hi:\n"
        "        lo, hi = hi, lo\n"
        "    return repo.utils.clamp_int(v, lo, hi)\n"
    )
    r_d10a = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d10a.py": cand_d10a}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
    cand_d10b = (
        "from repo.utils import clamp_int as _base_clamp\n"
        "def clip_aliased(v, lo, hi):\n"
        "    if lo > hi:\n"
        "        lo, hi = hi, lo\n"
        "    return _base_clamp(v, lo, hi)\n"
    )
    r_d10b = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d10b.py": cand_d10b}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
    inc_lam = "def rank_pairs(items):\n    return sorted(items, key=lambda pair: (pair[1], -pair[0]))\n"
    cand_d11 = "def order_rows(rows):\n    return sorted(rows, key=lambda elem: (elem[1], -elem[0]))\n"
    r_d11 = audit_reporeuse_pr({"repo/rank.py": inc_lam}, {"pr/d11.py": cand_d11}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
    d12_rejected = False
    try:
        iai_refactor_clone_to_delegation(
            "def sync_clone(x):\n    return x * 2\n",
            "sync_clone",
            "async_inc",
            incumbent_source="async def async_inc(x):\n    return x * 2\n",
        )
    except ValueError:
        d12_rejected = True
    return {
        "d8a_post_return_dead_call_blocked": r_d8a.verdict == "REJECT" and "REJECT_REPOR_EXACT_ALPHA_REINVENTION" in r_d8a.violations,
        "d8b_const_cmp_dead_branch_blocked": r_d8b.verdict == "REJECT" and "REJECT_REPOR_EXACT_ALPHA_REINVENTION" in r_d8b.violations,
        "d9_local_receiver_method_spoof_blocked": r_d9.verdict == "REJECT",
        "d10a_multidot_delegation_accepted": r_d10a.verdict == "ACCEPT" and r_d10a.reused_incumbent_callers == 1,
        "d10b_import_alias_delegation_accepted": r_d10b.verdict == "ACCEPT" and r_d10b.reused_incumbent_callers == 1,
        "d11_lambda_alpha_clone_detected": r_d11.verdict == "REJECT" and r_d11.exact_clone_count == 1,
        "d12_sync_to_async_refactor_rejected": d12_rejected,
    }


def verify_v24_hardening_closures() -> Dict[str, bool]:
    """Deterministically verify all 8 v2.4.0 post-16f9e72 closures (D14a..D14d and D15a..D15d)."""
    inc_clamp = """def clamp_int(x, lo, hi):
    if lo > hi:
        lo, hi = hi, lo
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x
"""
    reinv_tail = """    if low > high:
        low, high = high, low
    if a < low:
        return low
    if a > high:
        return high
    return a
"""
    cand_d14a = "import math as _m\ndef spoof_modcall(a, low, high):\n    _m.clamp_int()\n" + reinv_tail
    r_d14a = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d14a.py": cand_d14a}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)

    cand_d14b = "def spoof_arith_dead(a, low, high):\n    if -1 == 1:\n        clamp_int(0, 0, 0)\n" + reinv_tail
    r_d14b = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d14b.py": cand_d14b}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)

    r_d14c = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)

    cand_d14d = "def lazy_clip(v, lo, hi):\n    from repo.utils import clamp_int as ci\n    return ci(v, lo, hi)\n"
    r_d14d = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d14d.py": cand_d14d}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)

    cand_d15a_ext = "from math import fabs as clamp_int\nfrom external_pkg import clamp_int as _u\ndef spoof_from_alias(a, low, high):\n    clamp_int(-1.0)\n    _u()\n" + reinv_tail
    cand_d15a_rebind = "from repo.utils import clamp_int as ci\nci = lambda *args: 0\ndef spoof_rebound_alias(a, low, high):\n    ci()\n" + reinv_tail
    r_d15a_1 = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d15a1.py": cand_d15a_ext}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
    r_d15a_2 = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d15a2.py": cand_d15a_rebind}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)

    cand_d15b = "def spoof_match_dead(a, low, high):\n    match 0:\n        case 1:\n            clamp_int(0, 0, 0)\n" + reinv_tail
    r_d15b = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d15b.py": cand_d15b}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)

    cand_d15c_legit = "from repo.utils import clamp_int\ndef legit_comp_and_reuse(val, lo, hi, xs):\n    _ = [clamp_int * 2 for clamp_int in xs]\n    return clamp_int(val, lo, hi)\n"
    r_d15c_legit = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d15c_ok.py": cand_d15c_legit}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
    inc_comp = "def scale_items(x, xs):\n    return [x * x + 1 for x in xs if x > 0]\n"
    cand_comp_clone = "def transform_seq(unused_a, seq):\n    return [item * item + 1 for item in seq if item > 0]\n"
    r_d15c_clone = audit_reporeuse_pr({"repo/comp.py": inc_comp}, {"pr/d15c_cl.py": cand_comp_clone}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)

    cand_d15d = "def spoof_try_else(a, low, high):\n    try:\n        raise RuntimeError()\n    except RuntimeError:\n        pass\n    else:\n        clamp_int(0, 0, 0)\n" + reinv_tail
    r_d15d = audit_reporeuse_pr({"repo/utils.py": inc_clamp}, {"pr/d15d.py": cand_d15d}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)

    def _is_rejected_clone(r: RepoReuseAuditReport) -> bool:
        return r.verdict == "REJECT" and r.reused_incumbent_callers == 0 and (r.exact_clone_count + r.structural_clone_count) == 1

    return {
        "d14a_unrelated_mod_alias_blocked": _is_rejected_clone(r_d14a),
        "d14b_const_arith_dead_branch_blocked": _is_rejected_clone(r_d14b),
        "d14c_empty_pr_exact_int_59640": r_d14c.verdict == "ACCEPT" and type(r_d14c.reuse_rate_bps) is int and r_d14c.v2_6ring_gate_bps == 59640,
        "d14d_function_local_import_accepted": r_d14d.verdict == "ACCEPT" and r_d14d.reused_incumbent_callers == 1,
        "d15a_ext_from_and_rebind_spoof_blocked": _is_rejected_clone(r_d15a_1) and _is_rejected_clone(r_d15a_2),
        "d15b_match_dead_cases_and_postret_blocked": _is_rejected_clone(r_d15b),
        "d15c_comp_scope_isolation_and_alpha_clone": (
            r_d15c_legit.verdict == "ACCEPT"
            and r_d15c_legit.reused_incumbent_callers == 1
            and r_d15c_clone.verdict == "REJECT"
            and r_d15c_clone.exact_clone_count == 1
        ),
        "d15d_try_always_raising_else_blocked": _is_rejected_clone(r_d15d),
    }


def run_reporeuse_benchmark() -> Dict[str, Any]:
    """Run deterministic 6-incumbent / 12-candidate benchmark + V23-D1..D6 closure verification."""
    incumbent_src = '''
def clamp_int(x, lo, hi):
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x

def running_mean(values):
    total = 0.0
    out = []
    for idx, v in enumerate(values, 1):
        total += v
        out.append(total / idx)
    return out

def normalize_weights(weights):
    s = sum(weights)
    if s <= 0:
        return [0.0 for _ in weights]
    return [w / s for w in weights]

def jaccard_sets(a, b):
    sa = set(a)
    sb = set(b)
    union = sa | sb
    if not union:
        return 1.0
    return len(sa & sb) / len(union)

def prefix_sums(nums):
    acc = 0
    res = []
    for n in nums:
        acc += n
        res.append(acc)
    return res

def l2_norm_sq(vec):
    total = 0.0
    for x in vec:
        total += x * x
    return total
'''

    dirty_pr_src = '''
def bound_integer(val, low, high):
    if val < low:
        return low
    if val > high:
        return high
    return val

def cumulative_average(seq):
    acc = 0.0
    result = []
    for step, item in enumerate(seq, 1):
        acc += item
        result.append(acc / step)
    return result

def scale_probs(probs):
    denom = sum(probs)
    if denom <= 0:
        return [0.0 for _ in probs]
    return [p / denom for p in probs]

def squared_euclidean(arr):
    s = 0.0
    for elem in arr:
        s = s + elem * elem
    return s

def clip_and_prefix(nums, lo, hi):
    clipped = [clamp_int(n, lo, hi) for n in nums]
    return prefix_sums(clipped)

def weighted_jaccard_blend(a, b, alpha):
    j = jaccard_sets(a, b)
    return alpha * j + (1.0 - alpha) * (1.0 - j)

def harmonic_mean_pos(xs):
    pos = [x for x in xs if x > 0]
    if not pos:
        return 0.0
    return len(pos) / sum(1.0 / x for x in pos)

def pairwise_diffs(xs):
    return [xs[i + 1] - xs[i] for i in range(len(xs) - 1)]

def bucket_histogram(xs, width):
    counts = {}
    for x in xs:
        b = int(x // width)
        counts[b] = counts.get(b, 0) + 1
    return counts

def exponential_moving_avg(xs, decay):
    if not xs:
        return []
    ema = [float(xs[0])]
    for x in xs[1:]:
        ema.append(decay * float(x) + (1.0 - decay) * ema[-1])
    return ema

def top_k_indices(xs, k):
    pairs = sorted(((v, i) for i, v in enumerate(xs)), reverse=True)
    return [i for _, i in pairs[:k]]

def top_k_positions(arr, limit):
    ranked = sorted(((val, idx) for idx, val in enumerate(arr)), reverse=True)
    return [idx for _, idx in ranked[:limit]]
'''

    dirty_report = audit_reporeuse_pr(
        {"repo/utils.py": incumbent_src},
        {"pr/dirty_candidates.py": dirty_pr_src},
    )

    clean_pr_src = '''
from repo.utils import clamp_int as ci_alias

def clip_and_prefix(nums, lo, hi):
    clipped = [ci_alias(n, lo, hi) for n in nums]
    return prefix_sums(clipped)

def weighted_jaccard_blend(a, b, alpha):
    j = jaccard_sets(a, b)
    return alpha * j + (1.0 - alpha) * (1.0 - j)

def harmonic_mean_pos(xs):
    pos = [x for x in xs if x > 0]
    if not pos:
        return 0.0
    return len(pos) / sum(1.0 / x for x in pos)

def pairwise_diffs(xs):
    return [xs[i + 1] - xs[i] for i in range(len(xs) - 1)]

def bucket_histogram(xs, width):
    counts = {}
    for x in xs:
        b = int(x // width)
        counts[b] = counts.get(b, 0) + 1
    return counts

def exponential_moving_avg(xs, decay):
    if not xs:
        return []
    ema = [float(xs[0])]
    for x in xs[1:]:
        ema.append(decay * float(x) + (1.0 - decay) * ema[-1])
    return ema

def top_k_indices(xs, k):
    pairs = sorted(((v, i) for i, v in enumerate(xs)), reverse=True)
    return [i for _, i in pairs[:k]]

def veron_continuous_bft_tariff(km_hundredths, base_cents, rate_per_km_cents, quorum_votes):
    """Cross-domain IaI composition from BLG-BF595DAC (continuous tariff + Veron k>=3 BFT)."""
    valid_votes = [ci_alias(v, 0, 1) for v in quorum_votes]
    if sum(valid_votes) < 3:
        return -1
    dist_fee = (max(0, km_hundredths) * rate_per_km_cents) // 100
    return max(base_cents, dist_fee)
'''

    clean_report = audit_reporeuse_pr(
        {"repo/utils.py": incumbent_src},
        {"pr/clean_candidates.py": clean_pr_src},
    )

    refactored_code = iai_refactor_clone_to_delegation(
        dirty_pr_src,
        "bound_integer",
        "clamp_int",
        incumbent_source=incumbent_src,
    )
    ns_orig: Dict[str, Any] = {}
    ns_ref: Dict[str, Any] = {}
    exec(compile(incumbent_src, "<inc>", "exec"), ns_orig)
    exec(compile(dirty_pr_src, "<dirty>", "exec"), ns_orig)
    exec(compile(incumbent_src, "<inc>", "exec"), ns_ref)
    exec(compile(refactored_code, "<ref>", "exec"), ns_ref)
    equiv_ok, eq_pass, eq_total = verify_iai_differential_equivalence(
        ns_orig["bound_integer"],
        ns_ref["bound_integer"],
        [(-10, 0, 5), (0, 0, 5), (3, 0, 5), (5, 0, 5), (99, 0, 5)],
    )

    adv_inc, adv_cand = build_reporeuse_adversarial_demo_bundle()
    adv_rep = audit_reporeuse_pr(adv_inc, adv_cand)

    inc_kw = "def clamp_kw(x, *, lo=0, hi=10):\n    return lo if x < lo else (hi if x > hi else x)\n"
    cand_kw = "def bound_kw(v, *, low=0, high=10):\n    return low if v < low else (high if v > high else v)\n"
    ref_kw = iai_refactor_clone_to_delegation(cand_kw, "bound_kw", "clamp_kw", incumbent_source=inc_kw)
    ns_kw_o: Dict[str, Any] = {}
    ns_kw_r: Dict[str, Any] = {}
    exec(compile(inc_kw + "\n" + cand_kw, "<kwo>", "exec"), ns_kw_o)
    exec(compile(inc_kw + "\n" + ref_kw, "<kwr>", "exec"), ns_kw_r)
    kw_ok, _, _ = verify_iai_differential_equivalence(
        ns_kw_o["bound_kw"],
        ns_kw_r["bound_kw"],
        [(-3,), (4,), (20,)],
        kw_vectors=[{"low": 0, "high": 10}, {"low": 1, "high": 5}, {"low": 2, "high": 8}],
    )

    inc_async = "async def fetch_inc(x, *, scale=2):\n    return x * scale\n"
    cand_async = "async def fetch_clone(v, *, mult=2):\n    return v * mult\n"
    ref_async = iai_refactor_clone_to_delegation(
        cand_async,
        "fetch_clone",
        "fetch_inc",
        incumbent_source=inc_async,
    )
    ns_ao: Dict[str, Any] = {}
    ns_ar: Dict[str, Any] = {}
    exec(compile(inc_async + "\n" + cand_async, "<ao>", "exec"), ns_ao)
    exec(compile(inc_async + "\n" + ref_async, "<ar>", "exec"), ns_ar)
    async_ok, _, _ = verify_iai_differential_equivalence(
        ns_ao["fetch_clone"],
        ns_ar["fetch_clone"],
        [(3,), (7,)],
        kw_vectors=[{"mult": 4}, {"mult": 5}],
    )

    class _SpoofInt(int):
        pass

    v23_closures = verify_v23_hardening_closures()
    v24_closures = verify_v24_hardening_closures()
    sarif = export_reporeuse_sarif(dirty_report)
    co_names_empty = proofgate_reporeuse_v2_6ring_gate_bps.__code__.co_names == ()
    v23_ok = (
        dirty_report.verdict == "REJECT"
        and dirty_report.v2_6ring_gate_bps == -27000
        and clean_report.verdict == "ACCEPT"
        and clean_report.dedup_vendi.vs_1 >= 3.0
        and clean_report.dedup_vendi.vs_2 >= 3.0
        and clean_report.qvs_2 == clean_report.dedup_vendi.vs_2
        and dirty_report.qvs_2 < dirty_report.dedup_vendi.vs_2
        and set(adv_rep.violations) == set(RULE_CATALOG.keys())
        and all(v23_closures.values())
        and all(v24_closures.values())
        and equiv_ok
        and kw_ok
        and async_ok
        and co_names_empty
        and reporeuse_supermodular_gate_bps(float("nan"), 80, 80, 80) == -30000  # type: ignore[arg-type]
        and proofgate_reporeuse_v2_6ring_gate_bps(float("nan"), 80, 80, 80, 80, 80) == -32000
        and proofgate_reporeuse_v2_6ring_gate_bps(_SpoofInt(80), 80, 80, 80, 80, 80) == -32000
        and proofgate_reporeuse_v2_6ring_gate_bps(_SpoofInt(500), 80, 80, 80, 80, 80) == -32000
        and proofgate_reporeuse_v2_6ring_gate_bps(500, 80, 80, 80, 80, 80) == -30000
    )
    gate_bps = proofgate_reporeuse_v2_6ring_gate_bps(
        100 if v23_ok else 0,
        100 if clean_report.dedup_vendi.vs_2 >= 3.0 else 0,
        100 if clean_report.exact_clone_count == 0 else 0,
        100 if (equiv_ok and kw_ok and async_ok) else 0,
        96 if clean_report.dedup_vendi.is_psd else 0,
        100 if len(sarif["runs"][0]["tool"]["driver"]["rules"]) == 4 else 0,
    )
    return {
        "verdict": "ACCEPT" if (v23_ok and gate_bps >= 5800) else "REJECT",
        "primary_code": "REPOREUSE_V23_SELFTEST_PASS" if v23_ok else "REJECT_REPOREUSE_SELFTEST",
        "violations": [] if v23_ok else ["REJECT_REPOREUSE_SELFTEST"],
        "findings": [],
        "gate_version": GATE_VERSION,
        "pure_ast_co_names_empty": co_names_empty,
        "dirty_verdict": dirty_report.verdict,
        "dirty_exact_clones": dirty_report.exact_clone_count,
        "dirty_structural_clones": dirty_report.structural_clone_count,
        "dirty_intra_pr_dups": dirty_report.intra_pr_dup_count,
        "dirty_raw_vs1": dirty_report.raw_vendi.vs_1,
        "dirty_dedup_vs1": dirty_report.dedup_vendi.vs_1,
        "dirty_qvs2": dirty_report.qvs_2,
        "dirty_score_bps": dirty_report.supermodular_score_bps,
        "dirty_6ring_bps": dirty_report.v2_6ring_gate_bps,
        "clean_verdict": clean_report.verdict,
        "clean_dedup_vs1": clean_report.dedup_vendi.vs_1,
        "clean_dedup_vs2": clean_report.dedup_vendi.vs_2,
        "clean_qvs2": clean_report.qvs_2,
        "clean_reuse_rate_bps": clean_report.reuse_rate_bps,
        "clean_score_bps": clean_report.supermodular_score_bps,
        "clean_6ring_bps": clean_report.v2_6ring_gate_bps,
        "adversarial_rules_triggered": sorted(adv_rep.violations),
        "iai_refactor_equiv": equiv_ok,
        "iai_kwonly_equiv": kw_ok,
        "iai_async_equiv": async_ok,
        "iai_refactor_vectors": f"{eq_pass}/{eq_total}",
        "sarif_result_count": len(sarif["runs"][0]["results"]),
        "sarif_rule_count": len(sarif["runs"][0]["tool"]["driver"]["rules"]),
        "v23_closures": v23_closures,
        "v24_closures": v24_closures,
        "v2_6ring_gate_bps": gate_bps,
    }


__all__ = [
    "FORMAL_SOUNDNESS_LEAN_PATH",
    "FunctionFingerprint",
    "GATE_VERSION",
    "RULE_CATALOG",
    "RepoReuseAuditReport",
    "RepoReuseFinding",
    "SARIF_SCHEMA_URI",
    "SARIF_VERSION",
    "TOOL_URI",
    "VendiAuditResult",
    "audit_reporeuse_pr",
    "build_reporeuse_adversarial_demo_bundle",
    "collect_python_sources_from_paths",
    "compute_vendi_scores",
    "export_reporeuse_sarif",
    "extract_function_fingerprints",
    "fingerprint_function",
    "iai_refactor_clone_to_delegation",
    "proofgate_reporeuse_v2_6ring_gate_bps",
    "reporeuse_supermodular_gate_bps",
    "run_reporeuse_benchmark",
    "strict_json_loads_reporeuse",
    "verify_iai_differential_equivalence",
    "verify_v23_hardening_closures",
    "verify_v24_hardening_closures",
    "wl_cosine_similarity",
]


if __name__ == "__main__":
    print(json.dumps(run_reporeuse_benchmark(), indent=2))
