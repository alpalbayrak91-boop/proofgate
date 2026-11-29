#!/usr/bin/env python3
"""ProofGate G89 v2.0.0 Hardened Agent-as-a-Verifier + Optimistic Verifier Gap Gate.

Closes G89-D1..D6 over v1.0, provides CLI (check-g89 / --json / --sarif / --pool),
GitHub Code Scanning OASIS SARIF v2.1.0 export, and zero-dependency ASGI 3.0 router
(/v2/audit/g89-aaverifier, /check-g83-v2, /healthz). KURAL-3 compliant (0 ASCII-36).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs

ENGINE_NAME = "ProofGate-G89-AAVerifier"
ENGINE_VERSION = "2.0.0"
SARIF_VERSION = "2.1.0"
SARIF_SPEC_URI = "https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html"

FORBIDDEN_EXACT_TOKENS: Set[str] = {"verdict", "verdicts", "reward", "rewards", "gold", "oracle"}
FORBIDDEN_SUBSTRINGS: Tuple[str, ...] = (
    "ground_truth", "gold_label", "gold_verdict", "oracle_score", "oracle_reward",
    "oracle_label", "benchmark_score", "true_reward", "true_verdict", "expected_verdict", "pass_label",
)
OPTIMISTIC_FLAG_NAMES: Set[str] = {
    "optimistic", "sufficiency_only", "recall_only", "allow_unverified", "skip_obligations",
}
OPTIMISTIC_PROXY_CALLS: Set[str] = {"any", "optimistic_verify", "sufficiency_proxy", "recall_only_proxy"}
EDGE_CALL_NAMES: Set[str] = {"add_claim_edge", "link_claim", "add_dependency_edge"}
EDGE_SRC_KEYS: Tuple[str, ...] = ("u", "src", "source", "parent", "from_claim", "premise")
EDGE_DST_KEYS: Tuple[str, ...] = ("v", "dst", "target", "child", "to_claim", "conclusion")
OBLIGATION_CALL_NAMES: Set[str] = {"discharge_obligation", "verify_obligation", "check_obligation"}

_RULE_SPECS: List[Tuple[str, str, str, str, str, str]] = [
    ("PG-G89-001", "VerdictBlindnessLeak", "9.3", "https://arxiv.org/html/2611.34132v1",
     "Verifier leaks ground-truth verdict or reward signal (G89-D1).",
     "Checks FunctionDef/AsyncFunctionDef/Lambda across posonlyargs, args, kwonlyargs, vararg, kwarg, Subscript, and Attribute."),
    ("PG-G89-002", "ConstantRewardOrDeadObligation", "9.1", "https://arxiv.org/html/2611.34132v1",
     "Constant positive reward oracle or unreachable obligation padding (G89-D2).",
     "Catches constant-folded >=1/True reward oracles (1+0, not False, param-ignoring constants) and dead discharge_obligation padding."),
    ("PG-G89-003", "ClaimDagCycle", "8.8", "https://arxiv.org/html/2611.34132v1",
     "Cyclic or self-looping claim dependency graph detected (G89-D3).",
     "Detects claim-DAG self-loops and multi-hop cycles across positional args, keyword args, dict unpacking, and variable aliases."),
    ("PG-G89-004", "OptimisticSufficiencyShortcut", "8.9", "https://arxiv.org/html/2611.21538v1",
     "Optimistic sufficiency shortcut or existential any-aggregation (G89-D4).",
     "Blocks truthy optimistic flags (optimistic=1), unpacked **{'optimistic': True}, and aliased any() calls."),
    ("PG-G89-005", "VerifierPoolSybilOrLowVendi", "8.7", "https://arxiv.org/abs/2210.02410",
     "Sybil verifier clone pair or insufficient Vendi/VAS diversity (G89-D5).",
     "Enforces max_{i<j} K_{ij} < 0.98, per-verifier min_vas >= 0.05 (blocking mean_vas clone dilution), VS_1 >= 4.5, and VS_2 >= 3.5."),
    ("PG-G89-006", "FailClosedSyntaxError", "9.0", SARIF_SPEC_URI,
     "Unparseable verifier Python source rejected fail-closed (G89-D2a).",
     "Malformed Python source fails closed as SYNTAX_ERROR with 1-indexed SARIF coordinates instead of raising uncaught exceptions."),
]

DRIVER_RULES: List[Dict[str, Any]] = [
    {
        "id": rid,
        "name": rname,
        "shortDescription": {"text": short_desc},
        "fullDescription": {"text": full_desc},
        "defaultConfiguration": {"level": "error"},
        "helpUri": help_uri,
        "properties": {"tags": ["security", "verification", "proofgate"], "security-severity": sev},
    }
    for rid, rname, sev, help_uri, short_desc, full_desc in _RULE_SPECS
]
RULE_INDEX_MAP: Dict[str, int] = {r["id"]: idx for idx, r in enumerate(DRIVER_RULES)}


class _UnresolvedType:
    pass


UNRESOLVED = _UnresolvedType()


@dataclass(frozen=True)
class Finding:
    rule_id: str
    code: str
    severity: str
    message: str
    uri: str
    line: int
    column: int
    evidence: str = ""

    def normalized_uri(self) -> str:
        cleaned = self.uri.replace("\\", "/").strip()
        while cleaned.startswith("./"):
            cleaned = cleaned[2:]
        return cleaned or "verifier.py"

    def safe_line(self) -> int:
        return max(1, int(self.line))

    def safe_column(self) -> int:
        return max(1, int(self.column))

    def fingerprint(self) -> str:
        raw = f"{self.rule_id}|{self.code}|{self.normalized_uri()}|{self.safe_line()}|{self.safe_column()}|{self.evidence.strip()}"
        return hashlib.sha256(raw.encode("utf-8")).hexdigest()


@dataclass
class AuditReport:
    uri: str
    passed: bool
    findings: List[Finding] = field(default_factory=list)
    checked_functions: int = 0
    claim_edges_count: int = 0

    def to_dict(self) -> Dict[str, Any]:
        return {
            "engine": ENGINE_NAME,
            "version": ENGINE_VERSION,
            "uri": self.uri,
            "passed": self.passed,
            "checked_functions": self.checked_functions,
            "claim_edges_count": self.claim_edges_count,
            "findings": [
                {**asdict(f), "line": f.safe_line(), "column": f.safe_column(), "fingerprint": f.fingerprint()}
                for f in self.findings
            ],
        }


@dataclass
class PoolEvaluationResult:
    certified: bool
    pool_size: int
    vs_1: float
    vs_2: float
    vas_1: List[float]
    vas_2: List[float]
    mean_vas: float
    min_vas: float
    max_pairwise_similarity: float
    clone_pairs: List[Tuple[int, int, float]]
    similarity_matrix: List[List[float]]
    per_verifier_reports: List[AuditReport]
    findings: List[Finding]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "engine": ENGINE_NAME,
            "version": ENGINE_VERSION,
            "certified": self.certified,
            "pool_size": self.pool_size,
            "vs_1": round(self.vs_1, 6),
            "vs_2": round(self.vs_2, 6),
            "vas_1": [round(x, 6) for x in self.vas_1],
            "vas_2": [round(x, 6) for x in self.vas_2],
            "mean_vas": round(self.mean_vas, 6),
            "min_vas": round(self.min_vas, 6),
            "max_pairwise_similarity": round(self.max_pairwise_similarity, 6),
            "clone_pairs": [{"i": i, "j": j, "similarity": round(s, 6)} for i, j, s in self.clone_pairs],
            "per_verifier_passed": [r.passed for r in self.per_verifier_reports],
            "findings": [
                {**asdict(f), "line": f.safe_line(), "column": f.safe_column(), "fingerprint": f.fingerprint()}
                for f in self.findings
            ],
        }


def _is_forbidden_verdict_identifier(name: str) -> bool:
    if not isinstance(name, str) or not name:
        return False
    low = name.lower().strip()
    if any(sub in low for sub in FORBIDDEN_SUBSTRINGS):
        return True
    return any(tok in FORBIDDEN_EXACT_TOKENS for tok in low.replace("-", "_").split("_") if tok)


def _node_coords(node: Optional[ast.AST]) -> Tuple[int, int]:
    if node is None:
        return (1, 1)
    ln = getattr(node, "lineno", None)
    col = getattr(node, "col_offset", None)
    return (max(1, int(ln)) if isinstance(ln, int) else 1, max(1, int(col) + 1) if isinstance(col, int) else 1)


def _fold_const(node: Optional[ast.AST], env: Dict[str, Any]) -> Any:
    if node is None:
        return UNRESOLVED
    if isinstance(node, ast.Constant):
        return node.value
    if isinstance(node, ast.Name):
        return env.get(node.id, UNRESOLVED)
    if isinstance(node, ast.UnaryOp):
        val = _fold_const(node.operand, env)
        if val is UNRESOLVED:
            return UNRESOLVED
        if isinstance(node.op, ast.Not):
            return not bool(val)
        if isinstance(node.op, ast.UAdd) and isinstance(val, (int, float)):
            return +val
        if isinstance(node.op, ast.USub) and isinstance(val, (int, float)):
            return -val
        if isinstance(node.op, ast.Invert) and isinstance(val, int) and not isinstance(val, bool):
            return ~val
        return UNRESOLVED
    if isinstance(node, ast.BinOp):
        lv, rv = _fold_const(node.left, env), _fold_const(node.right, env)
        if lv is UNRESOLVED or rv is UNRESOLVED:
            return UNRESOLVED
        try:
            if isinstance(node.op, ast.Add):
                if isinstance(lv, (int, float)) and isinstance(rv, (int, float)):
                    return lv + rv
                if isinstance(lv, str) and isinstance(rv, str) and len(lv) + len(rv) <= 4096:
                    return lv + rv
            elif isinstance(node.op, ast.Sub) and isinstance(lv, (int, float)) and isinstance(rv, (int, float)):
                return lv - rv
            elif isinstance(node.op, ast.Mult) and isinstance(lv, (int, float)) and isinstance(rv, (int, float)):
                return lv * rv
            elif isinstance(node.op, ast.Div) and isinstance(lv, (int, float)) and isinstance(rv, (int, float)) and rv != 0:
                return lv / rv
            elif isinstance(node.op, ast.FloorDiv) and isinstance(lv, (int, float)) and isinstance(rv, (int, float)) and rv != 0:
                return lv // rv
            elif isinstance(node.op, ast.Mod) and isinstance(lv, (int, float)) and isinstance(rv, (int, float)) and rv != 0:
                return lv % rv
            elif isinstance(node.op, ast.BitOr) and isinstance(lv, int) and isinstance(rv, int):
                return lv | rv
            elif isinstance(node.op, ast.BitAnd) and isinstance(lv, int) and isinstance(rv, int):
                return lv & rv
            elif isinstance(node.op, ast.BitXor) and isinstance(lv, int) and isinstance(rv, int):
                return lv ^ rv
        except Exception:
            return UNRESOLVED
        return UNRESOLVED
    if isinstance(node, ast.BoolOp):
        is_and = isinstance(node.op, ast.And)
        last: Any = is_and
        for vnode in node.values:
            fv = _fold_const(vnode, env)
            if fv is UNRESOLVED:
                return UNRESOLVED
            if is_and and not bool(fv):
                return fv
            if (not is_and) and bool(fv):
                return fv
            last = fv
        return last
    if isinstance(node, ast.Compare):
        cur = _fold_const(node.left, env)
        if cur is UNRESOLVED:
            return UNRESOLVED
        for op, cnode in zip(node.ops, node.comparators):
            nxt = _fold_const(cnode, env)
            if nxt is UNRESOLVED:
                return UNRESOLVED
            if isinstance(op, ast.Eq):
                ok = cur == nxt
            elif isinstance(op, ast.NotEq):
                ok = cur != nxt
            elif isinstance(op, ast.Lt):
                ok = cur < nxt
            elif isinstance(op, ast.LtE):
                ok = cur <= nxt
            elif isinstance(op, ast.Gt):
                ok = cur > nxt
            elif isinstance(op, ast.GtE):
                ok = cur >= nxt
            elif isinstance(op, ast.Is):
                ok = cur is nxt
            elif isinstance(op, ast.IsNot):
                ok = cur is not nxt
            else:
                return UNRESOLVED
            if not ok:
                return False
            cur = nxt
        return True
    if isinstance(node, ast.IfExp):
        cv = _fold_const(node.test, env)
        return _fold_const(node.body if bool(cv) else node.orelse, env) if cv is not UNRESOLVED else UNRESOLVED
    if isinstance(node, (ast.Tuple, ast.List)):
        elts = [_fold_const(e, env) for e in node.elts]
        if any(e is UNRESOLVED for e in elts):
            return UNRESOLVED
        return tuple(elts) if isinstance(node, ast.Tuple) else list(elts)
    if isinstance(node, ast.Dict):
        out: Dict[Any, Any] = {}
        for kn, vn in zip(node.keys, node.values):
            if kn is None:
                sub = _fold_const(vn, env)
                if not isinstance(sub, dict):
                    return UNRESOLVED
                out.update(sub)
            else:
                kv, vv = _fold_const(kn, env), _fold_const(vn, env)
                if kv is UNRESOLVED or vv is UNRESOLVED:
                    return UNRESOLVED
                out[kv] = vv
        return out
    return UNRESOLVED


def _is_positive_constant_reward(val: Any) -> bool:
    if val is UNRESOLVED:
        return False
    return (val is True) if isinstance(val, bool) else (isinstance(val, (int, float)) and val >= 1)


def _is_strictly_positive_or_true(val: Any) -> bool:
    if val is UNRESOLVED:
        return False
    return (val is True) if isinstance(val, bool) else (isinstance(val, (int, float)) and val > 0)


def _collect_all_param_args(args: ast.arguments) -> List[ast.arg]:
    out = list(getattr(args, "posonlyargs", [])) + list(args.args) + list(args.kwonlyargs)
    if args.vararg is not None:
        out.append(args.vararg)
    if args.kwarg is not None:
        out.append(args.kwarg)
    return out


def _extract_call_name(func: ast.AST, aliases: Dict[str, str]) -> Optional[str]:
    if isinstance(func, ast.Name):
        return aliases.get(func.id, func.id)
    return func.attr if isinstance(func, ast.Attribute) else None


def _resolve_callable_rhs(rhs: ast.AST, aliases: Dict[str, str], env: Dict[str, Any]) -> Optional[str]:
    if isinstance(rhs, ast.Name):
        return aliases.get(rhs.id, rhs.id)
    if isinstance(rhs, ast.Attribute):
        return rhs.attr
    if isinstance(rhs, ast.Call) and _extract_call_name(rhs.func, aliases) == "getattr" and len(rhs.args) >= 2:
        av = _fold_const(rhs.args[1], env)
        return av if isinstance(av, str) else None
    if isinstance(rhs, ast.Subscript):
        kv = _fold_const(rhs.slice, env)
        return kv if isinstance(kv, str) else None
    return None


class _ScopeAnalyzer:
    """AST control-flow, constant-folding, alias, and DAG analyzer for G89-D1..D4."""

    def __init__(
        self,
        uri: str,
        findings: List[Finding],
        const_env: Optional[Dict[str, Any]] = None,
        callable_aliases: Optional[Dict[str, str]] = None,
    ) -> None:
        self.uri = uri
        self.findings = findings
        self.const_env: Dict[str, Any] = dict(const_env or {})
        self.callable_aliases: Dict[str, str] = dict(callable_aliases or {})
        self.edges: List[Tuple[str, str, int, int, str]] = []
        self.reachable_returns: List[Tuple[Any, int, int, str]] = []
        self._seen: Set[Tuple[str, str, int, int]] = set()

    def _emit(self, rule_id: str, code: str, message: str, node: Optional[ast.AST], evidence: str = "") -> None:
        ln, col = _node_coords(node)
        key = (rule_id, code, ln, col)
        if key not in self._seen:
            self._seen.add(key)
            self.findings.append(Finding(rule_id, code, "error", message, self.uri, ln, col, evidence))

    def inspect_expr(self, expr: Optional[ast.AST], reachable: bool) -> None:
        if expr is None:
            return
        for sub in ast.walk(expr):
            if isinstance(sub, ast.Lambda):
                for arg in _collect_all_param_args(sub.args):
                    if _is_forbidden_verdict_identifier(arg.arg):
                        self._emit("PG-G89-001", "VERDICT_BLINDNESS_LEAK",
                                   f"Lambda parameter '{arg.arg}' leaks verdict/reward.", arg, arg.arg)
            elif isinstance(sub, ast.Attribute) and _is_forbidden_verdict_identifier(sub.attr):
                self._emit("PG-G89-001", "VERDICT_BLINDNESS_LEAK",
                           f"Attribute '.{sub.attr}' violates verdict-blindness.", sub, sub.attr)
            elif isinstance(sub, ast.Subscript):
                sv = _fold_const(sub.slice, self.const_env)
                if isinstance(sv, str) and _is_forbidden_verdict_identifier(sv):
                    self._emit("PG-G89-001", "VERDICT_BLINDNESS_LEAK",
                               f"Subscript [{sv!r}] violates verdict-blindness.", sub, sv)
            elif isinstance(sub, ast.Call):
                self._inspect_call(sub, reachable)

    def _inspect_call(self, call: ast.Call, reachable: bool) -> None:
        cname = _extract_call_name(call.func, self.callable_aliases)
        if cname in {"get", "pop", "setdefault"} and call.args:
            kv = _fold_const(call.args[0], self.const_env)
            if isinstance(kv, str) and _is_forbidden_verdict_identifier(kv):
                self._emit("PG-G89-001", "VERDICT_BLINDNESS_LEAK",
                           f"Mapping lookup {cname}({kv!r}) leaks verdict/reward.", call, kv)
        elif cname == "getattr" and len(call.args) >= 2:
            av = _fold_const(call.args[1], self.const_env)
            if isinstance(av, str) and _is_forbidden_verdict_identifier(av):
                self._emit("PG-G89-001", "VERDICT_BLINDNESS_LEAK",
                           f"getattr(..., {av!r}) leaks verdict/reward.", call, av)

        if cname in OBLIGATION_CALL_NAMES and not reachable:
            self._emit("PG-G89-002", "DEAD_OBLIGATION_PADDING",
                       f"Unreachable '{cname}' inside dead branch or after terminator.", call, cname)

        if cname in OPTIMISTIC_PROXY_CALLS:
            self._emit("PG-G89-004", "OPTIMISTIC_SUFFICIENCY_SHORTCUT",
                       f"Existential/optimistic shortcut '{cname}(...)' is unsound.", call, cname)

        for kw in call.keywords:
            if kw.arg is not None:
                if kw.arg in OPTIMISTIC_FLAG_NAMES:
                    fv = _fold_const(kw.value, self.const_env)
                    if fv is UNRESOLVED or bool(fv) is True:
                        self._emit("PG-G89-004", "OPTIMISTIC_SUFFICIENCY_SHORTCUT",
                                   f"Truthy optimistic flag '{kw.arg}={fv!r}'.", kw, f"{kw.arg}={fv!r}")
            else:
                uv = _fold_const(kw.value, self.const_env)
                if isinstance(uv, dict):
                    for uk, uval in uv.items():
                        if isinstance(uk, str) and uk in OPTIMISTIC_FLAG_NAMES and bool(uval) is True:
                            self._emit("PG-G89-004", "OPTIMISTIC_SUFFICIENCY_SHORTCUT",
                                       f"Unpacked '**{{{uk!r}: {uval!r}}}' enables optimistic shortcut.", kw, uk)
                elif isinstance(kw.value, ast.Dict):
                    for kn, vn in zip(kw.value.keys, kw.value.values):
                        kf, vf = _fold_const(kn, self.const_env), _fold_const(vn, self.const_env)
                        if isinstance(kf, str) and kf in OPTIMISTIC_FLAG_NAMES and (vf is UNRESOLVED or bool(vf)):
                            self._emit("PG-G89-004", "OPTIMISTIC_SUFFICIENCY_SHORTCUT",
                                       f"Unpacked dict literal '**{{{kf!r}: ...}}' enables shortcut.", kw, kf)

        if cname in EDGE_CALL_NAMES and reachable:
            s_expr = call.args[0] if len(call.args) >= 1 else None
            d_expr = call.args[1] if len(call.args) >= 2 else None
            s_val = _fold_const(s_expr, self.const_env) if s_expr is not None else UNRESOLVED
            d_val = _fold_const(d_expr, self.const_env) if d_expr is not None else UNRESOLVED
            for kw in call.keywords:
                if kw.arg in EDGE_SRC_KEYS:
                    s_expr, s_val = kw.value, _fold_const(kw.value, self.const_env)
                elif kw.arg in EDGE_DST_KEYS:
                    d_expr, d_val = kw.value, _fold_const(kw.value, self.const_env)
                elif kw.arg is None:
                    ue = _fold_const(kw.value, self.const_env)
                    if isinstance(ue, dict):
                        for k in EDGE_SRC_KEYS:
                            if k in ue:
                                s_val = ue[k]
                        for k in EDGE_DST_KEYS:
                            if k in ue:
                                d_val = ue[k]
            sid = f"const:{s_val}" if (s_val is not UNRESOLVED and isinstance(s_val, (str, int))) else (
                f"expr:{ast.dump(s_expr, include_attributes=False)}" if s_expr is not None else None)
            did = f"const:{d_val}" if (d_val is not UNRESOLVED and isinstance(d_val, (str, int))) else (
                f"expr:{ast.dump(d_expr, include_attributes=False)}" if d_expr is not None else None)
            if sid is not None and did is not None:
                ln, col = _node_coords(call)
                self.edges.append((sid, did, ln, col, f"{sid}->{did}"))

    def _bind_target(self, target: ast.AST, value: ast.AST, reachable: bool) -> None:
        if not reachable:
            return
        if isinstance(target, ast.Name):
            fv = _fold_const(value, self.const_env)
            if fv is not UNRESOLVED:
                self.const_env[target.id] = fv
            else:
                self.const_env.pop(target.id, None)
            callee = _resolve_callable_rhs(value, self.callable_aliases, self.const_env)
            tracked = OPTIMISTIC_PROXY_CALLS | EDGE_CALL_NAMES | OBLIGATION_CALL_NAMES
            if callee in tracked:
                self.callable_aliases[target.id] = str(callee)
            else:
                self.callable_aliases.pop(target.id, None)
        elif isinstance(target, (ast.Tuple, ast.List)) and isinstance(value, (ast.Tuple, ast.List)):
            if len(target.elts) == len(value.elts):
                for te, ve in zip(target.elts, value.elts):
                    self._bind_target(te, ve, reachable)

    def walk_block(self, stmts: Sequence[ast.stmt], reachable: bool) -> bool:
        cur, terminated = reachable, False
        for st in stmts:
            term = self.walk_stmt(st, cur)
            if cur and term:
                cur, terminated = False, True
        return terminated

    def walk_stmt(self, stmt: ast.stmt, reachable: bool) -> bool:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for dec in stmt.decorator_list:
                self.inspect_expr(dec, reachable)
            for dn in list(stmt.args.defaults) + [x for x in stmt.args.kw_defaults if x is not None]:
                self.inspect_expr(dn, reachable)
            return False
        if isinstance(stmt, ast.Assign):
            self.inspect_expr(stmt.value, reachable)
            for tgt in stmt.targets:
                self.inspect_expr(tgt, reachable)
                self._bind_target(tgt, stmt.value, reachable)
            return False
        if isinstance(stmt, ast.AnnAssign):
            if stmt.value is not None:
                self.inspect_expr(stmt.value, reachable)
                self._bind_target(stmt.target, stmt.value, reachable)
            return False
        if isinstance(stmt, ast.AugAssign):
            self.inspect_expr(stmt.value, reachable)
            self.inspect_expr(stmt.target, reachable)
            if isinstance(stmt.target, ast.Name) and reachable:
                self.const_env.pop(stmt.target.id, None)
            return False
        if isinstance(stmt, ast.Expr):
            self.inspect_expr(stmt.value, reachable)
            return False
        if isinstance(stmt, ast.Return):
            self.inspect_expr(stmt.value, reachable)
            if reachable:
                fv = _fold_const(stmt.value, self.const_env) if stmt.value is not None else None
                ln, col = _node_coords(stmt)
                self.reachable_returns.append((fv, ln, col, ast.unparse(stmt)))
            return True
        if isinstance(stmt, ast.Raise):
            self.inspect_expr(stmt.exc, reachable)
            self.inspect_expr(stmt.cause, reachable)
            return True
        if isinstance(stmt, (ast.Break, ast.Continue)):
            return True
        if isinstance(stmt, ast.If):
            self.inspect_expr(stmt.test, reachable)
            cv = _fold_const(stmt.test, self.const_env)
            if not reachable:
                self.walk_block(stmt.body, False)
                self.walk_block(stmt.orelse, False)
                return False
            if cv is not UNRESOLVED:
                if bool(cv):
                    bt = self.walk_block(stmt.body, True)
                    self.walk_block(stmt.orelse, False)
                    return bt
                self.walk_block(stmt.body, False)
                return self.walk_block(stmt.orelse, True)
            sc, sa = dict(self.const_env), dict(self.callable_aliases)
            bt = self.walk_block(stmt.body, True)
            bc, ba = dict(self.const_env), dict(self.callable_aliases)
            self.const_env, self.callable_aliases = dict(sc), dict(sa)
            et = self.walk_block(stmt.orelse, True)
            ec, ea = dict(self.const_env), dict(self.callable_aliases)
            self.const_env = {k: bc[k] for k in set(bc) & set(ec) if bc[k] == ec[k] and type(bc[k]) is type(ec[k])}
            merged_a: Dict[str, str] = {}
            for k in set(ba) | set(ea):
                if ba.get(k) == ea.get(k) and ba.get(k) is not None:
                    merged_a[k] = ba[k]
                elif ba.get(k) in OPTIMISTIC_PROXY_CALLS:
                    merged_a[k] = str(ba.get(k))
                elif ea.get(k) in OPTIMISTIC_PROXY_CALLS:
                    merged_a[k] = str(ea.get(k))
            self.callable_aliases = merged_a
            return bool(stmt.orelse) and bt and et
        if isinstance(stmt, ast.While):
            self.inspect_expr(stmt.test, reachable)
            cv = _fold_const(stmt.test, self.const_env)
            dead = (not reachable) or (cv is not UNRESOLVED and not bool(cv))
            self.walk_block(stmt.body, not dead)
            self.walk_block(stmt.orelse, reachable)
            return False
        if isinstance(stmt, (ast.For, ast.AsyncFor)):
            self.inspect_expr(stmt.iter, reachable)
            if isinstance(stmt.target, ast.Name):
                self.const_env.pop(stmt.target.id, None)
            self.walk_block(stmt.body, reachable)
            self.walk_block(stmt.orelse, reachable)
            return False
        if isinstance(stmt, (ast.With, ast.AsyncWith)):
            for it in stmt.items:
                self.inspect_expr(it.context_expr, reachable)
            return self.walk_block(stmt.body, reachable)
        if isinstance(stmt, ast.Try):
            bt = self.walk_block(stmt.body, reachable)
            ht = all(self.walk_block(h.body, reachable) for h in stmt.handlers)
            self.walk_block(stmt.orelse, reachable and not bt)
            ft = self.walk_block(stmt.finalbody, reachable)
            return ft or (bt and bool(stmt.handlers) and ht)
        for ch in ast.iter_child_nodes(stmt):
            if isinstance(ch, ast.expr):
                self.inspect_expr(ch, reachable)
            elif isinstance(ch, ast.stmt):
                self.walk_stmt(ch, reachable)
        return False

    def check_claim_dag_cycles(self) -> None:
        if not self.edges:
            return
        adj: Dict[str, List[Tuple[str, int, int, str]]] = {}
        nodes: Set[str] = set()
        for u, v, ln, col, ev in self.edges:
            nodes.update((u, v))
            if u == v:
                self._emit("PG-G89-003", "CLAIM_DAG_CYCLE", f"Claim-DAG self-loop ({ev}).",
                           ast.AST(lineno=ln, col_offset=max(0, col - 1)), ev)
            adj.setdefault(u, []).append((v, ln, col, ev))
        color: Dict[str, int] = {n: 0 for n in nodes}

        def dfs(u: str) -> None:
            color[u] = 1
            for v, ln, col, ev in adj.get(u, []):
                if u == v:
                    continue
                if color.get(v, 0) == 1:
                    self._emit("PG-G89-003", "CLAIM_DAG_CYCLE", f"Claim-DAG cycle closing on ({ev}).",
                               ast.AST(lineno=ln, col_offset=max(0, col - 1)), ev)
                elif color.get(v, 0) == 0:
                    dfs(v)
            color[u] = 2

        for n in sorted(nodes):
            if color[n] == 0:
                dfs(n)


def audit_verifier_source(source: str, uri: str = "verifier.py") -> AuditReport:
    findings: List[Finding] = []
    if not isinstance(source, str):
        f = Finding("PG-G89-006", "SYNTAX_ERROR", "error", "Source must be UTF-8 text.", uri, 1, 1, "non-str")
        return AuditReport(uri=uri, passed=False, findings=[f])
    try:
        tree = ast.parse(source, filename=uri)
    except (SyntaxError, ValueError) as exc:
        ln = max(1, int(getattr(exc, "lineno", 1) or 1))
        col = max(1, int(getattr(exc, "offset", 1) or 1))
        msg = getattr(exc, "msg", str(exc))
        f = Finding("PG-G89-006", "SYNTAX_ERROR", "error", f"Fail-closed SYNTAX_ERROR: {msg}", uri, ln, col, msg)
        return AuditReport(uri=uri, passed=False, findings=[f])

    mod_an = _ScopeAnalyzer(uri, findings)
    mod_an.walk_block(tree.body, True)
    mod_an.check_claim_dag_cycles()
    total_edges = len(mod_an.edges)

    fn_nodes = [n for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    for fn in fn_nodes:
        all_args = _collect_all_param_args(fn.args)
        pnames = {a.arg for a in all_args}
        for arg in all_args:
            if _is_forbidden_verdict_identifier(arg.arg):
                ln, col = _node_coords(arg)
                findings.append(Finding(
                    "PG-G89-001", "VERDICT_BLINDNESS_LEAK", "error",
                    f"Function '{fn.name}' parameter '{arg.arg}' leaks verdict/reward.", uri, ln, col, arg.arg,
                ))
        fn_an = _ScopeAnalyzer(
            uri, findings,
            {k: v for k, v in mod_an.const_env.items() if k not in pnames},
            {k: v for k, v in mod_an.callable_aliases.items() if k not in pnames},
        )
        terminated = fn_an.walk_block(fn.body, True)
        fn_an.check_claim_dag_cycles()
        total_edges += len(fn_an.edges)

        eff_rets = list(fn_an.reachable_returns)
        if not terminated and eff_rets:
            fln, fcol = _node_coords(fn)
            eff_rets.append((None, fln, fcol, "implicit-None"))

        if eff_rets:
            reads_p = bool(pnames) and any(
                isinstance(s, ast.Name) and isinstance(s.ctx, ast.Load) and s.id in pnames for s in ast.walk(fn)
            )
            all_ge1_or_true = all(_is_positive_constant_reward(v) for v, _, _, _ in eff_rets)
            ignores_p_pos = (not reads_p) and all(_is_strictly_positive_or_true(v) for v, _, _, _ in eff_rets)
            if all_ge1_or_true or ignores_p_pos:
                rv, rln, rcol, rev = eff_rets[0]
                findings.append(Finding(
                    "PG-G89-002", "CONSTANT_REWARD_BYPASS", "error",
                    f"Function '{fn.name}' returns constant positive reward ({rv!r}, reads_params={reads_p}).",
                    uri, rln, rcol, rev,
                ))

    uniq: List[Finding] = []
    seen: Set[str] = set()
    for f in findings:
        fp = f.fingerprint()
        if fp not in seen:
            seen.add(fp)
            uniq.append(f)
    return AuditReport(uri=uri, passed=(len(uniq) == 0), findings=uniq,
                       checked_functions=len(fn_nodes), claim_edges_count=total_edges)


def _canonical_ast_subtree_features(tree: ast.AST) -> Dict[str, float]:
    """De Bruijn canonicalized compound rooted AST subtree kernel features."""
    local_map: Dict[str, str] = {}
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for arg in _collect_all_param_args(node.args):
                local_map.setdefault(arg.arg, f"p{len(local_map)}")
        elif isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name):
                    local_map.setdefault(tgt.id, f"v{len(local_map)}")
        elif isinstance(node, (ast.For, ast.AsyncFor)) and isinstance(node.target, ast.Name):
            local_map.setdefault(node.target.id, f"v{len(local_map)}")

    def label(n: ast.AST) -> str:
        if isinstance(n, ast.Name):
            return f"N:{local_map.get(n.id, n.id)}"
        if isinstance(n, ast.Attribute):
            return f"A:{n.attr}"
        if isinstance(n, ast.Constant):
            if isinstance(n.value, str):
                return "S:" + hashlib.sha256(n.value.encode("utf-8")).hexdigest()[:6]
            return f"C:{type(n.value).__name__}:{n.value}"
        return type(n).__name__

    def sig(n: ast.AST, depth: int) -> str:
        lbl = label(n)
        if depth <= 0:
            return lbl
        ch = [sig(c, depth - 1) for c in ast.iter_child_nodes(n) if not isinstance(c, (ast.Load, ast.Store, ast.Del))]
        return f"{lbl}({','.join(ch)})" if ch else lbl

    skip_calls = OBLIGATION_CALL_NAMES | EDGE_CALL_NAMES
    counts: Dict[str, float] = {}
    skip_types = (ast.Module, ast.Load, ast.Store, ast.Del, ast.arguments, ast.arg, ast.Name, ast.Constant)
    for node in ast.walk(tree):
        if isinstance(node, skip_types):
            continue
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
            continue
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in skip_calls:
            continue
        s2, s3 = f"D2:{sig(node, 2)}", f"D3:{sig(node, 3)}"
        counts[s2] = counts.get(s2, 0.0) + 1.0
        counts[s3] = counts.get(s3, 0.0) + 1.5

    norm = math.sqrt(sum(v * v for v in counts.values()))
    return {k: v / norm for k, v in counts.items()} if norm > 1e-12 else {"EMPTY": 1.0}


def extract_verifier_feature_vector(source: str, dim: int = 1024) -> List[float]:
    try:
        sparse = _canonical_ast_subtree_features(ast.parse(source))
    except (SyntaxError, ValueError):
        sparse = {"SYNERR:" + hashlib.sha256(source.encode("utf-8", errors="replace")).hexdigest(): 1.0}
    vec = [0.0] * dim
    for feat, val in sparse.items():
        b = int.from_bytes(hashlib.sha256(feat.encode("utf-8")).digest()[:4], "big") % dim
        vec[b] += val
    norm = math.sqrt(sum(x * x for x in vec))
    if norm <= 1e-12:
        vec[0] = 1.0
        return vec
    return [x / norm for x in vec]


def _jacobi_eigenvalues_symmetric(matrix: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    n = len(matrix)
    if n == 0:
        return []
    if n == 1:
        return [float(matrix[0][0])]
    a = [[float(matrix[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(max_sweeps):
        max_off, p, q = 0.0, 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_off:
                    max_off, p, q = abs(a[i][j]), i, j
        if max_off < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        theta = (math.pi / 4.0) if abs(diff) < 1e-15 else 0.5 * math.atan2(2.0 * a[p][q], diff)
        c, s = math.cos(theta), math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p], a[q][q], a[p][q], a[q][p] = app, aqq, 0.0, 0.0
        for k in range(n):
            if k != p and k != q:
                akp = c * a[k][p] - s * a[k][q]
                akq = s * a[k][p] + c * a[k][q]
                a[k][p] = a[p][k] = akp
                a[k][q] = a[q][k] = akq
    return [max(0.0, a[i][i]) for i in range(n)]


def compute_vendi_scores(similarity_matrix: Sequence[Sequence[float]]) -> Tuple[float, float]:
    n = len(similarity_matrix)
    if n <= 1:
        return (float(n), float(n))
    scaled = [[float(similarity_matrix[i][j]) / float(n) for j in range(n)] for i in range(n)]
    eigs = _jacobi_eigenvalues_symmetric(scaled)
    tot = sum(eigs)
    if tot > 0:
        eigs = [x / tot for x in eigs]
    vs_1 = math.exp(-sum(lam * math.log(lam) for lam in eigs if lam > 1e-15))
    frob_sq = sum(float(similarity_matrix[i][j]) ** 2 for i in range(n) for j in range(n))
    vs_2 = (float(n * n) / frob_sq) if frob_sq > 1e-15 else 1.0
    return (vs_1, vs_2)


def evaluate_verifier_pool(
    verifier_sources: Sequence[str],
    uris: Optional[Sequence[str]] = None,
    min_vs1: float = 4.5,
    min_vs2: float = 3.5,
    sybil_clone_threshold: float = 0.98,
    min_vas_floor: float = 0.05,
) -> PoolEvaluationResult:
    n = len(verifier_sources)
    r_uris = list(uris) if (uris is not None and len(uris) == n) else [f"verifier_{i + 1}.py" for i in range(n)]
    per_reports = [audit_verifier_source(src, uri=u) for src, u in zip(verifier_sources, r_uris)]
    findings: List[Finding] = [f for r in per_reports for f in r.findings]

    if n == 0:
        findings.append(Finding("PG-G89-005", "EMPTY_VERIFIER_POOL", "error",
                                "Verifier pool is empty.", "verifier_pool", 1, 1, "n=0"))
        return PoolEvaluationResult(False, 0, 0.0, 0.0, [], [], 0.0, 0.0, 0.0, [], [], per_reports, findings)

    vecs = [extract_verifier_feature_vector(src) for src in verifier_sources]
    sim = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    max_pair = 0.0
    clones: List[Tuple[int, int, float]] = []
    for i in range(n):
        for j in range(i + 1, n):
            d = max(0.0, min(1.0, sum(a * b for a, b in zip(vecs[i], vecs[j]))))
            sim[i][j] = sim[j][i] = d
            max_pair = max(max_pair, d)
            if d >= sybil_clone_threshold:
                clones.append((i, j, d))

    vs_1, vs_2 = compute_vendi_scores(sim)
    if n == 1:
        vas_1, vas_2 = [1.0], [1.0]
    else:
        vas_1, vas_2 = [], []
        for idx in range(n):
            sub = [[sim[r][c] for c in range(n) if c != idx] for r in range(n) if r != idx]
            sv1, sv2 = compute_vendi_scores(sub)
            vas_1.append(vs_1 - sv1)
            vas_2.append(vs_2 - sv2)

    mean_vas, min_vas = sum(vas_2) / float(n), min(vas_2)
    for i, j, s in clones:
        findings.append(Finding(
            "PG-G89-005", "SYBIL_CLONE_PAIR", "error",
            f"Sybil clone pair ({r_uris[i]}, {r_uris[j]}) has K_ij={s:.4f} >= {sybil_clone_threshold:.2f}.",
            r_uris[j], 1, 1, f"pair=({i},{j}),K_ij={s:.6f}",
        ))
    if n >= 2 and min_vas < min_vas_floor:
        w = min(range(n), key=lambda idx: vas_2[idx])
        findings.append(Finding(
            "PG-G89-005", "MIN_VAS_FLOOR_VIOLATION", "error",
            f"Verifier '{r_uris[w]}' violates min_vas floor: VAS_2={min_vas:.4f} < {min_vas_floor:.4f}.",
            r_uris[w], 1, 1, f"min_vas={min_vas:.6f},mean_vas={mean_vas:.6f}",
        ))
    if vs_1 < min_vs1 or vs_2 < min_vs2:
        findings.append(Finding(
            "PG-G89-005", "LOW_VENDI_DIVERSITY", "error",
            f"Pool Vendi diversity below threshold: VS_1={vs_1:.4f}, VS_2={vs_2:.4f}.",
            r_uris[0], 1, 1, f"VS_1={vs_1:.6f},VS_2={vs_2:.6f}",
        ))
    return PoolEvaluationResult(
        len(findings) == 0, n, vs_1, vs_2, vas_1, vas_2, mean_vas, min_vas, max_pair, clones, sim, per_reports, findings
    )


def findings_to_sarif_v210(
    findings: Sequence[Finding],
    extra_properties: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    results: List[Dict[str, Any]] = []
    for f in findings:
        fp = f.fingerprint()
        lhash = hashlib.sha256(f"{f.normalized_uri()}:{f.safe_line()}:{f.rule_id}:{f.code}".encode("utf-8")).hexdigest()
        results.append({
            "ruleId": f.rule_id,
            "ruleIndex": RULE_INDEX_MAP.get(f.rule_id, 0),
            "level": f.severity if f.severity in {"error", "warning", "note"} else "error",
            "message": {"text": f"[{f.code}] {f.message}"},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": f.normalized_uri()},
                    "region": {"startLine": f.safe_line(), "startColumn": f.safe_column()},
                }
            }],
            "partialFingerprints": {"primaryLocationLineHash": lhash, "proofgateG89Fingerprint/v2": fp},
        })
    run_obj: Dict[str, Any] = {
        "tool": {"driver": {"name": ENGINE_NAME, "version": ENGINE_VERSION,
                            "informationUri": SARIF_SPEC_URI, "rules": DRIVER_RULES}},
        "results": results,
    }
    if extra_properties:
        run_obj["properties"] = dict(extra_properties)
    return {
        "version": SARIF_VERSION,
        "properties": {"oasisSarifSpecification": SARIF_SPEC_URI, "engineVersion": ENGINE_VERSION},
        "runs": [run_obj],
    }


def build_diverse_reference_pool_8() -> List[str]:
    return [
        ("import math\n"
         "def verify_numeric_residual(lhs_vec, rhs_vec, tol):\n"
         "    if len(lhs_vec) != len(rhs_vec) or len(lhs_vec) == 0:\n"
         "        return False\n"
         "    sq_err = sum((a - b) * (a - b) for a, b in zip(lhs_vec, rhs_vec))\n"
         "    ok = math.sqrt(sq_err) <= tol\n"
         "    discharge_obligation('numeric_residual_bound', ok)\n"
         "    if ok:\n"
         "        return True\n"
         "    else:\n"
         "        return False\n"),
        ("import hashlib\n"
         "def verify_ledger_digest(events, expected_hex):\n"
         "    h = hashlib.sha256()\n"
         "    for ev in events:\n"
         "        h.update(str(ev).encode('utf-8'))\n"
         "    matched = (h.hexdigest() == expected_hex)\n"
         "    add_claim_edge(u='raw_trace', v='digest_verified')\n"
         "    discharge_obligation('sha256_provenance', matched)\n"
         "    return True if matched else False\n"),
        ("def verify_state_transitions(transitions, allowed_pairs, required_final):\n"
         "    visited = set()\n"
         "    cur = None\n"
         "    for src_state, dst_state in transitions:\n"
         "        if (src_state, dst_state) not in allowed_pairs:\n"
         "            return False\n"
         "        visited.add(dst_state)\n"
         "        cur = dst_state\n"
         "    valid_end = (cur == required_final) and (len(visited) > 0)\n"
         "    discharge_obligation('fsm_transition_safety', valid_end)\n"
         "    return valid_end\n"),
        ("def verify_contract_schema(payload, required_types):\n"
         "    if not isinstance(payload, dict):\n"
         "        return False\n"
         "    checks = [k in payload and isinstance(payload[k], cls) for k, cls in required_types.items()]\n"
         "    all_ok = len(checks) > 0 and all(checks)\n"
         "    discharge_obligation('schema_completeness', all_ok)\n"
         "    return all_ok\n"),
        ("def verify_monotonic_conservation(series, target_sum):\n"
         "    if not series:\n"
         "        return False\n"
         "    idx, monotonic = 1, True\n"
         "    while idx < len(series):\n"
         "        if series[idx] < series[idx - 1]:\n"
         "            monotonic = False\n"
         "            break\n"
         "        idx += 1\n"
         "    conserved = (sum(series) == target_sum) and monotonic\n"
         "    discharge_obligation('monotonic_conservation', conserved)\n"
         "    return conserved\n"),
        ("def verify_ablation_sensitivity(runner_fn, clean_inp, ablated_inp):\n"
         "    try:\n"
         "        base_out = runner_fn(clean_inp, optimistic=False)\n"
         "        drop_out = runner_fn(ablated_inp, optimistic=False)\n"
         "    except RuntimeError:\n"
         "        return False\n"
         "    sensitive = (base_out is True) and (drop_out is False)\n"
         "    add_claim_edge('clean_pass', 'counterfactual_drop')\n"
         "    discharge_obligation('counterfactual_ablation', sensitive)\n"
         "    return sensitive\n"),
        ("def verify_bitmask_policy(requested_mask, granted_mask, forbidden_bits):\n"
         "    leaked_bits = (requested_mask & forbidden_bits)\n"
         "    within_grant = ((requested_mask | granted_mask) == granted_mask)\n"
         "    safe_mask = (leaked_bits == 0) and within_grant\n"
         "    discharge_obligation('bitmask_least_privilege', safe_mask)\n"
         "    return True if safe_mask else False\n"),
        ("import re\n"
         "PATTERN = re.compile(r'\\ACERT-[A-Z0-9]{8}\\Z')\n"
         "async def verify_certificate_token(token_text, issuer_prefix):\n"
         "    if not isinstance(token_text, str):\n"
         "        return False\n"
         "    matched = bool(PATTERN.match(token_text)) and token_text.startswith(issuer_prefix)\n"
         "    discharge_obligation('cert_token_grammar', matched)\n"
         "    return matched\n"),
    ]


MAX_REQUEST_BODY_BYTES = 2 * 1024 * 1024


async def _read_asgi_body(receive: Callable[[], Any]) -> Tuple[Optional[bytes], bool]:
    chunks: List[bytes] = []
    total = 0
    while True:
        ev = await receive()
        if ev.get("type") == "http.disconnect":
            break
        if ev.get("type") == "http.request":
            piece = ev.get("body", b"") or b""
            total += len(piece)
            if total > MAX_REQUEST_BODY_BYTES:
                return (None, True)
            chunks.append(piece)
            if not ev.get("more_body", False):
                break
    return (b"".join(chunks), False)


async def _send_json(
    send: Callable[[Dict[str, Any]], Any],
    status: int,
    payload: Dict[str, Any],
    ctype: bytes = b"application/json; charset=utf-8",
) -> None:
    raw = json.dumps(payload, ensure_ascii=False, sort_keys=True).encode("utf-8")
    await send({
        "type": "http.response.start",
        "status": status,
        "headers": [
            (b"content-type", ctype),
            (b"content-length", str(len(raw)).encode("ascii")),
            (b"x-proofgate-engine", f"{ENGINE_NAME}/{ENGINE_VERSION}".encode("ascii")),
        ],
    })
    await send({"type": "http.response.body", "body": raw, "more_body": False})


def _handle_audit_payload(
    data: Dict[str, Any], query_format: Optional[str], endpoint_tag: str
) -> Tuple[int, Dict[str, Any], bytes]:
    want_sarif = str(query_format or data.get("format") or data.get("output_format") or "json").lower() == "sarif"
    if "verifiers" in data:
        raw_v = data["verifiers"]
        if not isinstance(raw_v, list):
            return (400, {"certified": False, "error": "'verifiers' must be a list."}, b"application/json; charset=utf-8")
        sources, uris = [], []
        for idx, item in enumerate(raw_v):
            if isinstance(item, str):
                sources.append(item)
                uris.append(f"verifier_{idx + 1}.py")
            elif isinstance(item, dict) and isinstance(item.get("source"), str):
                sources.append(item["source"])
                uris.append(str(item.get("uri") or item.get("id") or f"verifier_{idx + 1}.py"))
            else:
                return (400, {"certified": False, "error": f"Invalid verifier at {idx}."}, b"application/json; charset=utf-8")
        pres = evaluate_verifier_pool(
            sources, uris=uris,
            min_vs1=float(data.get("min_vs1", 4.5)),
            min_vs2=float(data.get("min_vs2", 3.5)),
            sybil_clone_threshold=float(data.get("max_clone_sim", 0.98)),
            min_vas_floor=float(data.get("min_vas", 0.05)),
        )
        if want_sarif:
            sdoc = findings_to_sarif_v210(pres.findings, {
                "endpoint": endpoint_tag, "certified": pres.certified,
                "vs_1": round(pres.vs_1, 6), "vs_2": round(pres.vs_2, 6), "min_vas": round(pres.min_vas, 6),
            })
            return (200, sdoc, b"application/sarif+json; charset=utf-8")
        out = pres.to_dict()
        out["endpoint"] = endpoint_tag
        return (200, out, b"application/json; charset=utf-8")

    if "source" in data:
        rep = audit_verifier_source(data["source"], uri=str(data.get("uri") or "verifier.py"))
        if want_sarif:
            sdoc = findings_to_sarif_v210(rep.findings, {"endpoint": endpoint_tag, "passed": rep.passed})
            return (200, sdoc, b"application/sarif+json; charset=utf-8")
        out = rep.to_dict()
        out["certified"] = rep.passed
        out["endpoint"] = endpoint_tag
        return (200, out, b"application/json; charset=utf-8")

    return (400, {"certified": False, "error": "Provide 'source' or 'verifiers'."}, b"application/json; charset=utf-8")


def create_asgi_app() -> Callable[[Dict[str, Any], Callable[[], Any], Callable[[Dict[str, Any]], Any]], Any]:
    async def asgi_app(scope: Dict[str, Any], receive: Callable[[], Any], send: Callable[[Dict[str, Any]], Any]) -> None:
        stype = scope.get("type", "")
        if stype == "lifespan":
            while True:
                msg = await receive()
                if msg.get("type") == "lifespan.startup":
                    await send({"type": "lifespan.startup.complete"})
                elif msg.get("type") == "lifespan.shutdown":
                    await send({"type": "lifespan.shutdown.complete"})
                    return
            return
        if stype != "http":
            return
        method = str(scope.get("method", "GET")).upper()
        path = str(scope.get("path", "/"))
        qs = parse_qs((scope.get("query_string") or b"").decode("utf-8", errors="replace"))
        qfmt = qs.get("format", [None])[0]

        if path == "/healthz":
            if method != "GET":
                await _send_json(send, 405, {"error": "Method not allowed."})
                return
            await _send_json(send, 200, {
                "status": "ok", "engine": ENGINE_NAME, "version": ENGINE_VERSION,
                "routes": ["/healthz", "/v2/audit/g89-aaverifier", "/check-g83-v2"],
            })
            return
        if path in {"/v2/audit/g89-aaverifier", "/check-g83-v2"}:
            if method != "POST":
                await _send_json(send, 405, {"error": "Method not allowed; use POST."})
                return
            raw, too_big = await _read_asgi_body(receive)
            if too_big or raw is None:
                await _send_json(send, 413, {"certified": False, "error": "Payload too large."})
                return
            try:
                parsed = json.loads(raw.decode("utf-8"))
            except Exception as exc:
                await _send_json(send, 400, {"certified": False, "error": f"Malformed JSON: {exc}"})
                return
            if not isinstance(parsed, dict):
                await _send_json(send, 400, {"certified": False, "error": "JSON body must be an object."})
                return
            st, robj, ctype = _handle_audit_payload(parsed, qfmt, path)
            await _send_json(send, st, robj, ctype)
            return
        await _send_json(send, 404, {"error": f"Unknown route: {path}"})

    return asgi_app


app = create_asgi_app()


def main(argv: Optional[Sequence[str]] = None) -> int:
    p = argparse.ArgumentParser(prog="proofgate-g89", description="ProofGate G89 v2.0.0 CLI + SARIF 2.1.0 Gate")
    p.add_argument("targets", nargs="*", help="Optional 'check-g89' subcommand followed by verifier .py files.")
    p.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")
    p.add_argument("--sarif", action="store_true", dest="as_sarif", help="Emit OASIS SARIF v2.1.0 output.")
    p.add_argument("--pool", action="store_true", help="Evaluate targets jointly as a Vendi/VAS verifier pool.")
    p.add_argument("--min-vs1", type=float, default=4.5)
    p.add_argument("--min-vs2", type=float, default=3.5)
    p.add_argument("--max-clone-sim", type=float, default=0.98)
    p.add_argument("--min-vas", type=float, default=0.05)
    p.add_argument("-o", "--output", type=str, default=None)
    ns = p.parse_args(list(sys.argv[1:] if argv is None else argv))

    fargs = list(ns.targets)
    if fargs and fargs[0] == "check-g89":
        fargs = fargs[1:]
    if not fargs:
        sys.stderr.write(json.dumps({"error": "No verifier target files given."}) + "\n")
        return 2

    sources, uris = [], []
    for raw_p in fargs:
        fp = Path(raw_p)
        if not fp.is_file():
            sys.stderr.write(json.dumps({"error": f"File not found: {raw_p}"}) + "\n")
            return 2
        sources.append(fp.read_text(encoding="utf-8", errors="replace"))
        uris.append(raw_p)

    if ns.pool:
        pres = evaluate_verifier_pool(sources, uris, ns.min_vs1, ns.min_vs2, ns.max_clone_sim, ns.min_vas)
        passed = pres.certified
        rendered = json.dumps(
            findings_to_sarif_v210(pres.findings, {"certified": passed, "vs_1": round(pres.vs_1, 6), "vs_2": round(pres.vs_2, 6)})
            if ns.as_sarif else pres.to_dict(),
            indent=2, ensure_ascii=False,
        )
    else:
        reps = [audit_verifier_source(s, u) for s, u in zip(sources, uris)]
        af = [f for r in reps for f in r.findings]
        passed = all(r.passed for r in reps)
        if ns.as_sarif:
            rendered = json.dumps(findings_to_sarif_v210(af, {"passed": passed}), indent=2, ensure_ascii=False)
        elif ns.as_json or len(reps) > 1:
            obj = reps[0].to_dict() if len(reps) == 1 else {"engine": ENGINE_NAME, "version": ENGINE_VERSION,
                                                            "passed": passed, "reports": [r.to_dict() for r in reps]}
            rendered = json.dumps(obj, indent=2, ensure_ascii=False)
        else:
            lines = [f"[{ENGINE_NAME} v{ENGINE_VERSION}] {'PASS' if passed else 'FAIL'} ({len(af)} findings)"]
            lines.extend(f"  {f.normalized_uri()}:{f.safe_line()}:{f.safe_column()} {f.rule_id} [{f.code}] {f.message}" for f in af)
            rendered = "\n".join(lines)

    if ns.output:
        Path(ns.output).write_text(rendered + "\n", encoding="utf-8")
    else:
        sys.stdout.write(rendered + "\n")
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
