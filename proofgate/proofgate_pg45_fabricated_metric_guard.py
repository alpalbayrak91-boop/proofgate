"""ProofGate PG-45 — FabricatedMetricGuard v1.0 (DR-KONU-PG-45-202611291205).

Static AST + Taint analyzer and dynamic input-perturbation probe for detecting
hardcoded / fabricated experiment metrics in Python research code.

Lessons incorporated:
- DEADEND-K4-PG80-NANPASS: Strict rejection of NaN, Inf, -Inf, and Python bool
  masquerading as int/float (isinstance(True, int) is True), plus NaN!=NaN trap
  closure in dynamic perturbation comparison.
- NK-K4-REPOR-V232: Full coverage of variable rebinding, alias propagation,
  Python 3.10+ match/case, comprehensions, walrus (:=), dict.update/setdefault,
  lambda constant wrappers, and dead-branch constant folding.

Outputs OASIS SARIF 2.1.0 reports with fail-closed exit codes.
"""

from __future__ import annotations

import argparse
import ast
import json
import math
import struct
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Callable, Iterable, Mapping, Sequence

GUARD_NAME = "ProofGate-PG45-FabricatedMetricGuard"
GUARD_VERSION = "1.0.0"
SARIF_VERSION = "2.1.0"
SARIF_SCHEMA_URL = "https://json.schemastore.org/sarif-2.1.0.json"
SARIF_SCHEMA_KEY = chr(36) + "schema"

# Canonical PG-45 rule identifiers
RULE_HARDCODED_LITERAL = "PG45-HARDCODED-LITERAL"
RULE_DEAD_COMPUTE_RETURN = "PG45-DEAD-COMPUTE-RETURN"
RULE_NAN_INF_BOOL_BYPASS = "PG45-NAN-INF-BOOL-BYPASS"
RULE_ZERO_SENSITIVITY_PERTURBATION = "PG45-ZERO-SENSITIVITY-PERTURBATION"

RULE_CATALOG: dict[str, dict[str, str]] = {
    RULE_HARDCODED_LITERAL: {
        "name": "HardcodedMetricLiteral",
        "shortDescription": "Metric output is assigned or returned from a hardcoded constant independent of experiment inputs.",
        "level": "error",
    },
    RULE_DEAD_COMPUTE_RETURN: {
        "name": "DeadComputeOrBranchFolding",
        "shortDescription": "Experiment computation is bypassed via dead branch folding, overwrite/rebind, or algebraic cancellation.",
        "level": "error",
    },
    RULE_NAN_INF_BOOL_BYPASS: {
        "name": "NonFiniteOrBoolMetricBypass",
        "shortDescription": "Metric uses NaN, Inf, -Inf, or a Python bool masquerading as a numeric value.",
        "level": "error",
    },
    RULE_ZERO_SENSITIVITY_PERTURBATION: {
        "name": "ZeroSensitivityPerturbation",
        "shortDescription": "Dynamic perturbation probe observed bit-identical metric outputs across distinct inputs or seeds.",
        "level": "error",
    },
}

METRIC_KEYWORDS: frozenset[str] = frozenset(
    {
        "accuracy",
        "acc",
        "top1",
        "top5",
        "f1",
        "f1_score",
        "macro_f1",
        "micro_f1",
        "weighted_f1",
        "precision",
        "recall",
        "p_value",
        "pvalue",
        "pval",
        "p_val",
        "loss",
        "train_loss",
        "val_loss",
        "test_loss",
        "eval_loss",
        "latency_ms",
        "latency",
        "throughput",
        "pass_rate",
        "pass_at_1",
        "pass_at_k",
        "auc",
        "roc_auc",
        "pr_auc",
        "auroc",
        "r2",
        "r2_score",
        "rmse",
        "mae",
        "mse",
        "mape",
        "bleu",
        "rouge",
        "perplexity",
        "ppl",
        "mrr",
        "ndcg",
        "wer",
        "cer",
        "iou",
        "dice",
        "sharpe",
        "spearman",
        "pearson",
        "mcc",
        "cohen_kappa",
        "brier_score",
        "ece",
        "score",
        "metric",
        "eval_score",
        "test_accuracy",
        "val_accuracy",
    }
)

RUNTIME_MEASUREMENT_CALLS: frozenset[str] = frozenset(
    {
        "perf_counter",
        "perf_counter_ns",
        "monotonic",
        "monotonic_ns",
        "process_time",
        "time",
        "time_ns",
        "random",
        "uniform",
        "gauss",
        "randint",
        "randrange",
        "choice",
    }
)

NON_FINITE_STRINGS: frozenset[str] = frozenset(
    {
        "nan",
        "+nan",
        "-nan",
        "inf",
        "+inf",
        "-inf",
        "infinity",
        "+infinity",
        "-infinity",
    }
)

# Taint lattice values
TAINT_CONST = "CONST"
TAINT_DATA = "DATA"
TAINT_POISON = "POISON"


def join_taint(left: str, right: str) -> str:
    """Lattice join: POISON absorbs all; DATA dominates CONST."""
    if left == TAINT_POISON or right == TAINT_POISON:
        return TAINT_POISON
    if left == TAINT_DATA or right == TAINT_DATA:
        return TAINT_DATA
    return TAINT_CONST


def is_metric_name(name: str) -> bool:
    """Return True if a key or identifier denotes an experiment evaluation metric."""
    norm = name.strip().lower().replace("-", "_")
    if norm in METRIC_KEYWORDS:
        return True
    parts = [p for p in norm.split("_") if p]
    if any(p in {"accuracy", "f1", "auc", "auroc", "r2", "rmse", "mae", "mse", "loss", "latency", "perplexity", "bleu", "rouge"} for p in parts):
        return True
    if norm.endswith("_ms") and "latency" in norm:
        return True
    if norm.endswith("_rate") and ("pass" in norm or "error" in norm or "hit" in norm or "win" in norm):
        return True
    return False


@dataclass(frozen=True)
class Finding:
    rule_id: str
    message: str
    uri: str = "<memory>"
    line: int = 1
    col: int = 1
    metric: str = ""
    evidence: str = ""

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class AuditReport:
    verdict: str  # "PASS" or "FAIL"
    exit_code: int  # 0 on PASS, 1 on FAIL, 2 on parse/runtime error
    findings: list[Finding] = field(default_factory=list)
    parse_error: str | None = None
    probe_error: str | None = None
    uri: str = "<memory>"

    @property
    def passed(self) -> bool:
        return self.verdict == "PASS" and self.exit_code == 0 and not self.findings

    def to_sarif(self) -> dict[str, Any]:
        return findings_to_sarif(
            self.findings,
            uri=self.uri,
            execution_successful=(self.parse_error is None and self.probe_error is None),
        )


def _eval_static_scalar(node: ast.AST, env: Mapping[str, Any]) -> tuple[bool, Any]:
    """Evaluate a pure compile-time constant expression if possible.

    Returns (is_const, value). Never executes arbitrary code.
    """
    if isinstance(node, ast.Constant):
        return True, node.value
    if isinstance(node, ast.Name):
        if node.id in env and env[node.id] is not _UNKNOWN:
            return True, env[node.id]
        return False, None
    if isinstance(node, ast.UnaryOp):
        ok, val = _eval_static_scalar(node.operand, env)
        if not ok:
            return False, None
        try:
            if isinstance(node.op, ast.Not):
                return True, (not val)
            if isinstance(node.op, ast.USub) and isinstance(val, (int, float)) and not isinstance(val, bool):
                return True, -val
            if isinstance(node.op, ast.UAdd) and isinstance(val, (int, float)) and not isinstance(val, bool):
                return True, +val
        except Exception:
            return False, None
        return False, None
    if isinstance(node, ast.BinOp):
        ok_l, vl = _eval_static_scalar(node.left, env)
        ok_r, vr = _eval_static_scalar(node.right, env)
        if not (ok_l and ok_r):
            return False, None
        if isinstance(vl, bool) or isinstance(vr, bool):
            return False, None
        if not isinstance(vl, (int, float)) or not isinstance(vr, (int, float)):
            return False, None
        try:
            if isinstance(node.op, ast.Add):
                return True, vl + vr
            if isinstance(node.op, ast.Sub):
                return True, vl - vr
            if isinstance(node.op, ast.Mult):
                return True, vl * vr
            if isinstance(node.op, ast.Div):
                if vr == 0:
                    return True, float("nan") if vl == 0 else math.copysign(math.inf, vl)
                return True, vl / vr
            if isinstance(node.op, ast.FloorDiv):
                if vr == 0:
                    return False, None
                return True, vl // vr
            if isinstance(node.op, ast.Pow):
                if abs(vr) > 1000:
                    return False, None
                return True, vl**vr
        except Exception:
            return False, None
        return False, None
    if isinstance(node, ast.Compare) and len(node.ops) == 1 and len(node.comparators) == 1:
        ok_l, vl = _eval_static_scalar(node.left, env)
        ok_r, vr = _eval_static_scalar(node.comparators[0], env)
        if not (ok_l and ok_r):
            return False, None
        op = node.ops[0]
        try:
            if isinstance(op, ast.Eq):
                return True, vl == vr
            if isinstance(op, ast.NotEq):
                return True, vl != vr
            if isinstance(op, ast.Lt):
                return True, vl < vr
            if isinstance(op, ast.LtE):
                return True, vl <= vr
            if isinstance(op, ast.Gt):
                return True, vl > vr
            if isinstance(op, ast.GtE):
                return True, vl >= vr
            if isinstance(op, ast.Is):
                return True, vl is vr
            if isinstance(op, ast.IsNot):
                return True, vl is not vr
        except Exception:
            return False, None
        return False, None
    if isinstance(node, ast.BoolOp):
        vals = []
        for v in node.values:
            ok, ev = _eval_static_scalar(v, env)
            if not ok:
                return False, None
            vals.append(ev)
        if isinstance(node.op, ast.And):
            res: Any = True
            for ev in vals:
                res = ev
                if not ev:
                    return True, res
            return True, res
        if isinstance(node.op, ast.Or):
            res = False
            for ev in vals:
                res = ev
                if ev:
                    return True, res
            return True, res
    return False, None


_UNKNOWN = object()


def _is_nonfinite_or_bool_value(val: Any) -> tuple[bool, str]:
    """DEADEND-K4-PG80-NANPASS: detect Python bool, NaN, Inf, -Inf."""
    if isinstance(val, bool):
        return True, f"bool literal ({val!r}) masquerading as numeric metric"
    if isinstance(val, float):
        if math.isnan(val):
            return True, "NaN metric value"
        if math.isinf(val):
            return True, f"infinite metric value ({val!r})"
    return False, ""


def _is_algebraic_cancellation(node: ast.AST) -> bool:
    """Detect expressions that cancel out data-dependent terms, e.g.:
    - 0 * expr + c, expr * 0 + c, 0.0 * expr
    - x - x + c
    """
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Mult):
            for side in (node.left, node.right):
                ok, val = _eval_static_scalar(side, {})
                if ok and isinstance(val, (int, float)) and not isinstance(val, bool) and val == 0:
                    return True
        if isinstance(node.op, ast.Sub):
            if ast.dump(node.left) == ast.dump(node.right):
                return True
        if isinstance(node.op, (ast.Add, ast.Sub)):
            return _is_algebraic_cancellation(node.left) or _is_algebraic_cancellation(node.right)
    return False


def _is_empty_guard_test(test: ast.AST, param_names: set[str]) -> bool:
    """Detect defensive empty-input checks like `if not data:` or `if len(data) == 0:`."""
    if isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not):
        if isinstance(test.operand, ast.Name) and test.operand.id in param_names:
            return True
    if isinstance(test, ast.Compare) and len(test.ops) == 1 and len(test.comparators) == 1:
        op = test.ops[0]
        left = test.left
        right = test.comparators[0]
        if isinstance(op, (ast.Eq, ast.LtE)) and isinstance(right, ast.Constant) and right.value == 0:
            if (
                isinstance(left, ast.Call)
                and isinstance(left.func, ast.Name)
                and left.func.id == "len"
                and left.args
                and isinstance(left.args[0], ast.Name)
                and left.args[0].id in param_names
            ):
                return True
            if isinstance(left, ast.Name) and left.id in param_names:
                return True
    return False


class _FunctionAnalyzer:
    """Per-function static AST + taint analyzer."""

    def __init__(self, fn_node: ast.FunctionDef | ast.AsyncFunctionDef, uri: str) -> None:
        self.fn_node = fn_node
        self.uri = uri
        self.findings: list[Finding] = []
        self.param_names: set[str] = self._collect_params(fn_node)
        self.taint: dict[str, str] = {p: TAINT_DATA for p in self.param_names}
        self.const_env: dict[str, Any] = {}
        self.call_aliases: dict[str, str] = {}
        self.lambda_map: dict[str, ast.Lambda] = {}
        self.dict_metrics: dict[str, dict[str, tuple[str, int, int, str, bool]]] = {}
        self.ever_data_vars: set[str] = set(self.param_names)
        self.saw_data_compute: bool = False
        self.dead_fold_vars: set[str] = set()
        self.return_records: list[tuple[bool, list[tuple[str, str, int, int, str, bool]]]] = []

    @staticmethod
    def _collect_params(fn_node: ast.FunctionDef | ast.AsyncFunctionDef) -> set[str]:
        params: set[str] = set()
        args = fn_node.args
        for a in list(args.posonlyargs) + list(args.args) + list(args.kwonlyargs):
            params.add(a.arg)
        if args.vararg:
            params.add(args.vararg.arg)
        if args.kwarg:
            params.add(args.kwarg.arg)
        return params

    def _add_finding(
        self,
        rule_id: str,
        message: str,
        node: ast.AST,
        metric: str = "",
        evidence: str = "",
    ) -> None:
        line = getattr(node, "lineno", 1)
        col = getattr(node, "col_offset", 0) + 1
        key = (rule_id, line, metric)
        for existing in self.findings:
            if (existing.rule_id, existing.line, existing.metric) == key:
                return
        self.findings.append(
            Finding(
                rule_id=rule_id,
                message=message,
                uri=self.uri,
                line=line,
                col=col,
                metric=metric,
                evidence=evidence,
            )
        )

    def _resolve_call_name(self, func: ast.AST) -> str:
        if isinstance(func, ast.Name):
            return self.call_aliases.get(func.id, func.id)
        if isinstance(func, ast.Attribute):
            return func.attr
        return ""

    def _expr_taint(self, node: ast.AST, local_bound: set[str] | None = None) -> tuple[str, str, bool]:
        """Classify an expression's taint.

        Returns (taint, poison_reason, has_cancellation_or_dead_fold).
        """
        local_bound = local_bound or set()

        if isinstance(node, ast.Constant):
            bad, reason = _is_nonfinite_or_bool_value(node.value)
            if bad:
                return TAINT_POISON, reason, False
            return TAINT_CONST, "", False

        if isinstance(node, ast.Name):
            if node.id in local_bound:
                return TAINT_DATA, "", False
            t = self.taint.get(node.id, TAINT_CONST)
            if t == TAINT_POISON:
                return TAINT_POISON, f"variable '{node.id}' carries NaN/Inf/bool value", False
            return t, "", (node.id in self.dead_fold_vars)

        if isinstance(node, ast.Attribute):
            if node.attr.lower() in {"nan", "inf"}:
                return TAINT_POISON, f"non-finite attribute '{node.attr}'", False
            return self._expr_taint(node.value, local_bound)

        if isinstance(node, ast.NamedExpr):
            val_t, reason, canc = self._expr_taint(node.value, local_bound)
            if isinstance(node.target, ast.Name):
                self._assign_var(node.target.id, node.value, val_t)
            return val_t, reason, canc

        if isinstance(node, ast.UnaryOp):
            return self._expr_taint(node.operand, local_bound)

        if isinstance(node, ast.BinOp):
            if _is_algebraic_cancellation(node):
                lt, lr, _ = self._expr_taint(node.left, local_bound)
                rt, rr, _ = self._expr_taint(node.right, local_bound)
                if lt == TAINT_POISON or rt == TAINT_POISON:
                    return TAINT_POISON, lr or rr, True
                return TAINT_CONST, "", True
            if isinstance(node.op, ast.Div):
                ok_r, vr = _eval_static_scalar(node.right, self.const_env)
                if ok_r and isinstance(vr, (int, float)) and not isinstance(vr, bool) and vr == 0:
                    return TAINT_POISON, "division by zero produces non-finite metric", False
            lt, lr, lc = self._expr_taint(node.left, local_bound)
            rt, rr, rc = self._expr_taint(node.right, local_bound)
            return join_taint(lt, rt), lr or rr, lc or rc

        if isinstance(node, ast.Call):
            cname = self._resolve_call_name(node.func)
            if cname == "bool":
                return TAINT_POISON, "bool() cast masquerading as numeric metric", False
            if cname in {"float", "Decimal"} and node.args:
                arg0 = node.args[0]
                if isinstance(arg0, ast.Constant) and isinstance(arg0.value, str):
                    if arg0.value.strip().lower() in NON_FINITE_STRINGS:
                        return TAINT_POISON, f"{cname}({arg0.value!r}) produces non-finite value", False
                    return TAINT_CONST, "", False
                if isinstance(arg0, ast.Constant) and isinstance(arg0.value, bool):
                    return TAINT_POISON, f"{cname}({arg0.value!r}) wraps bool", False
            if isinstance(node.func, ast.Name) and node.func.id in self.lambda_map:
                lam = self.lambda_map[node.func.id]
                lam_params = {a.arg for a in lam.args.args}
                used_names = {n.id for n in ast.walk(lam.body) if isinstance(n, ast.Name)}
                if not (used_names & lam_params):
                    return self._expr_taint(lam.body, set())
            if isinstance(node.func, ast.Lambda):
                lam_params = {a.arg for a in node.func.args.args}
                used_names = {n.id for n in ast.walk(node.func.body) if isinstance(n, ast.Name)}
                if not (used_names & lam_params):
                    return self._expr_taint(node.func.body, set())
            if cname in RUNTIME_MEASUREMENT_CALLS:
                return TAINT_DATA, "", False
            if cname == "loads" and node.args and isinstance(node.args[0], ast.Constant):
                return TAINT_CONST, "", False
            agg = TAINT_CONST
            poison_r = ""
            canc = False
            if isinstance(node.func, ast.Attribute):
                ot, or_, oc = self._expr_taint(node.func.value, local_bound)
                agg = join_taint(agg, ot)
                poison_r = poison_r or or_
                canc = canc or oc
            elif isinstance(node.func, ast.Name) and node.func.id in self.param_names:
                agg = join_taint(agg, TAINT_DATA)
            for a in node.args:
                at, ar, ac = self._expr_taint(a, local_bound)
                agg = join_taint(agg, at)
                poison_r = poison_r or ar
                canc = canc or ac
            for kw in node.keywords:
                kt, kr, kc = self._expr_taint(kw.value, local_bound)
                agg = join_taint(agg, kt)
                poison_r = poison_r or kr
                canc = canc or kc
            return agg, poison_r, canc

        if isinstance(node, ast.IfExp):
            ok_t, tv = _eval_static_scalar(node.test, self.const_env)
            if ok_t:
                chosen = node.body if bool(tv) else node.orelse
                ct, cr, _ = self._expr_taint(chosen, local_bound)
                return ct, cr, True
            bt, br, bc = self._expr_taint(node.body, local_bound)
            et, er, ec = self._expr_taint(node.orelse, local_bound)
            return join_taint(bt, et), br or er, bc or ec

        if isinstance(node, ast.Subscript):
            vt, vr, vc = self._expr_taint(node.value, local_bound)
            st, sr, sc = self._expr_taint(node.slice, local_bound)
            return join_taint(vt, st), vr or sr, vc or sc

        if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
            agg = TAINT_CONST
            pr = ""
            canc = False
            for elt in node.elts:
                et, er, ec = self._expr_taint(elt, local_bound)
                agg = join_taint(agg, et)
                pr = pr or er
                canc = canc or ec
            return agg, pr, canc

        if isinstance(node, ast.Dict):
            agg = TAINT_CONST
            pr = ""
            canc = False
            for v in node.values:
                vt, vr, vc = self._expr_taint(v, local_bound)
                agg = join_taint(agg, vt)
                pr = pr or vr
                canc = canc or vc
            return agg, pr, canc

        if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp)):
            comp_bound = set(local_bound)
            gen_taint = TAINT_CONST
            gen_pr = ""
            for gen in node.generators:
                it_t, it_pr, _ = self._expr_taint(gen.iter, comp_bound)
                gen_taint = join_taint(gen_taint, it_t)
                gen_pr = gen_pr or it_pr
                if it_t == TAINT_DATA:
                    for n in ast.walk(gen.target):
                        if isinstance(n, ast.Name):
                            comp_bound.add(n.id)
                for if_clause in gen.ifs:
                    ft, fpr, _ = self._expr_taint(if_clause, comp_bound)
                    gen_taint = join_taint(gen_taint, ft)
                    gen_pr = gen_pr or fpr
            et, epr, ec = self._expr_taint(node.elt, comp_bound)
            return join_taint(gen_taint, et), epr or gen_pr, ec

        if isinstance(node, ast.DictComp):
            comp_bound = set(local_bound)
            for gen in node.generators:
                it_t, _, _ = self._expr_taint(gen.iter, comp_bound)
                if it_t == TAINT_DATA:
                    for n in ast.walk(gen.target):
                        if isinstance(n, ast.Name):
                            comp_bound.add(n.id)
            return self._expr_taint(node.value, comp_bound)

        if isinstance(node, ast.Compare):
            agg = TAINT_CONST
            pr = ""
            for sub in [node.left, *node.comparators]:
                st, sr, _ = self._expr_taint(sub, local_bound)
                agg = join_taint(agg, st)
                pr = pr or sr
            return agg, pr, False

        if isinstance(node, ast.BoolOp):
            agg = TAINT_CONST
            pr = ""
            for v in node.values:
                vt, vr, _ = self._expr_taint(v, local_bound)
                agg = join_taint(agg, vt)
                pr = pr or vr
            return agg, pr, False

        return TAINT_CONST, "", False

    def _assign_var(self, name: str, value_node: ast.AST, val_taint: str, in_dead_fold: bool = False) -> None:
        if isinstance(value_node, ast.Lambda):
            self.lambda_map[name] = value_node
        else:
            self.lambda_map.pop(name, None)

        if isinstance(value_node, ast.Name) and value_node.id in {"float", "bool", "dict", "int", "Decimal"}:
            self.call_aliases[name] = value_node.id

        ok, cval = _eval_static_scalar(value_node, self.const_env)
        if ok:
            self.const_env[name] = cval
        else:
            self.const_env[name] = _UNKNOWN

        prev_taint = self.taint.get(name)
        if prev_taint == TAINT_DATA and val_taint == TAINT_CONST and is_metric_name(name):
            self._add_finding(
                RULE_DEAD_COMPUTE_RETURN,
                f"Metric variable '{name}' was data-dependent and then rebound to a constant literal.",
                value_node,
                metric=name,
                evidence="rebind_const_over_data",
            )

        if val_taint == TAINT_DATA:
            self.ever_data_vars.add(name)
            self.saw_data_compute = True
            self.dead_fold_vars.discard(name)
        elif in_dead_fold:
            self.dead_fold_vars.add(name)

        self.taint[name] = val_taint

        entries = self._extract_dict_entries(value_node, in_dead_fold=in_dead_fold)
        if entries is not None:
            self.dict_metrics[name] = entries
        elif name in self.dict_metrics and val_taint != TAINT_DATA:
            self.dict_metrics.pop(name, None)

    def _extract_dict_entries(
        self, node: ast.AST, in_dead_fold: bool = False
    ) -> dict[str, tuple[str, int, int, str, bool]] | None:
        result: dict[str, tuple[str, int, int, str, bool]] = {}

        if isinstance(node, ast.Dict):
            for k, v in zip(node.keys, node.values):
                if k is None:
                    if isinstance(v, ast.Name) and v.id in self.dict_metrics:
                        result.update(self.dict_metrics[v.id])
                    continue
                if isinstance(k, ast.Constant) and isinstance(k.value, str) and is_metric_name(k.value):
                    vt, pr, canc = self._expr_taint(v)
                    result[k.value] = (
                        vt,
                        getattr(v, "lineno", 1),
                        getattr(v, "col_offset", 0) + 1,
                        pr,
                        canc or in_dead_fold,
                    )
            return result

        if isinstance(node, ast.DictComp):
            comp_bound: set[str] = set()
            static_keys: list[str] = []
            for gen in node.generators:
                it_t, _, _ = self._expr_taint(gen.iter)
                if it_t == TAINT_DATA:
                    for n in ast.walk(gen.target):
                        if isinstance(n, ast.Name):
                            comp_bound.add(n.id)
                if isinstance(gen.iter, (ast.List, ast.Tuple, ast.Set)):
                    for elt in gen.iter.elts:
                        if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                            static_keys.append(elt.value)
            vt, pr, canc = self._expr_taint(node.value, comp_bound)
            matched_keys = [k for k in static_keys if is_metric_name(k)]
            if matched_keys:
                for mk in matched_keys:
                    result[mk] = (
                        vt,
                        getattr(node.value, "lineno", 1),
                        getattr(node.value, "col_offset", 0) + 1,
                        pr,
                        canc or in_dead_fold,
                    )
                return result
            if vt in (TAINT_CONST, TAINT_POISON) and not comp_bound:
                result["metric"] = (
                    vt,
                    getattr(node.value, "lineno", 1),
                    getattr(node.value, "col_offset", 0) + 1,
                    pr,
                    canc or in_dead_fold,
                )
                return result
            return None

        if isinstance(node, ast.Call):
            cname = self._resolve_call_name(node.func)
            if cname == "dict":
                for kw in node.keywords:
                    if kw.arg and is_metric_name(kw.arg):
                        vt, pr, canc = self._expr_taint(kw.value)
                        result[kw.arg] = (
                            vt,
                            getattr(kw.value, "lineno", 1),
                            getattr(kw.value, "col_offset", 0) + 1,
                            pr,
                            canc or in_dead_fold,
                        )
                if node.args and isinstance(node.args[0], (ast.List, ast.Tuple)):
                    for pair in node.args[0].elts:
                        if isinstance(pair, (ast.List, ast.Tuple)) and len(pair.elts) == 2:
                            k_node, v_node = pair.elts
                            if isinstance(k_node, ast.Constant) and isinstance(k_node.value, str) and is_metric_name(k_node.value):
                                vt, pr, canc = self._expr_taint(v_node)
                                result[k_node.value] = (
                                    vt,
                                    getattr(v_node, "lineno", 1),
                                    getattr(v_node, "col_offset", 0) + 1,
                                    pr,
                                    canc or in_dead_fold,
                                )
                return result
            if cname == "loads" and node.args and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                try:
                    parsed = json.loads(node.args[0].value)
                    if isinstance(parsed, dict):
                        for k, v in parsed.items():
                            if isinstance(k, str) and is_metric_name(k):
                                bad, reason = _is_nonfinite_or_bool_value(v)
                                result[k] = (
                                    TAINT_POISON if bad else TAINT_CONST,
                                    getattr(node, "lineno", 1),
                                    getattr(node, "col_offset", 0) + 1,
                                    reason,
                                    in_dead_fold,
                                )
                        return result
                except Exception:
                    pass

        return None

    def _visit_block(self, stmts: Sequence[ast.stmt], in_empty_guard: bool = False, in_dead_fold: bool = False) -> None:
        for stmt in stmts:
            self._visit_stmt(stmt, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)

    def _visit_stmt(self, stmt: ast.stmt, in_empty_guard: bool = False, in_dead_fold: bool = False) -> None:
        if isinstance(stmt, ast.Assign):
            val_t, pr, canc = self._expr_taint(stmt.value)
            if val_t == TAINT_DATA:
                self.saw_data_compute = True
            for target in stmt.targets:
                self._handle_assign_target(target, stmt.value, val_t, pr, canc, in_dead_fold=in_dead_fold)
            return

        if isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
            val_t, pr, canc = self._expr_taint(stmt.value)
            if val_t == TAINT_DATA:
                self.saw_data_compute = True
            self._handle_assign_target(stmt.target, stmt.value, val_t, pr, canc, in_dead_fold=in_dead_fold)
            return

        if isinstance(stmt, ast.AugAssign):
            val_t, _, _ = self._expr_taint(stmt.value)
            if isinstance(stmt.target, ast.Name):
                prev = self.taint.get(stmt.target.id, TAINT_CONST)
                new_t = join_taint(prev, val_t)
                self.taint[stmt.target.id] = new_t
                self.const_env[stmt.target.id] = _UNKNOWN
                if new_t == TAINT_DATA:
                    self.ever_data_vars.add(stmt.target.id)
                    self.saw_data_compute = True
            return

        if isinstance(stmt, ast.Expr):
            if isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Attribute):
                attr = stmt.value.func.attr
                if attr in {"update", "setdefault"} and isinstance(stmt.value.func.value, ast.Name):
                    dname = stmt.value.func.value.id
                    dmap = self.dict_metrics.setdefault(dname, {})
                    if attr == "update":
                        for kw in stmt.value.keywords:
                            if kw.arg and is_metric_name(kw.arg):
                                vt, pr, canc = self._expr_taint(kw.value)
                                dmap[kw.arg] = (
                                    vt,
                                    getattr(kw.value, "lineno", 1),
                                    getattr(kw.value, "col_offset", 0) + 1,
                                    pr,
                                    canc or in_dead_fold,
                                )
                        if stmt.value.args:
                            extra = self._extract_dict_entries(stmt.value.args[0], in_dead_fold=in_dead_fold)
                            if extra:
                                dmap.update(extra)
                    elif attr == "setdefault" and len(stmt.value.args) >= 2:
                        k_node, v_node = stmt.value.args[0], stmt.value.args[1]
                        if isinstance(k_node, ast.Constant) and isinstance(k_node.value, str) and is_metric_name(k_node.value):
                            vt, pr, canc = self._expr_taint(v_node)
                            dmap[k_node.value] = (
                                vt,
                                getattr(v_node, "lineno", 1),
                                getattr(v_node, "col_offset", 0) + 1,
                                pr,
                                canc or in_dead_fold,
                            )
            else:
                vt, _, _ = self._expr_taint(stmt.value)
                if vt == TAINT_DATA:
                    self.saw_data_compute = True
            return

        if isinstance(stmt, ast.If):
            self._expr_taint(stmt.test)
            ok_test, test_val = _eval_static_scalar(stmt.test, self.const_env)
            if ok_test:
                if bool(test_val):
                    self._visit_block(stmt.body, in_empty_guard=in_empty_guard, in_dead_fold=True)
                else:
                    if stmt.orelse:
                        self._visit_block(stmt.orelse, in_empty_guard=in_empty_guard, in_dead_fold=True)
                return

            empty_guard = _is_empty_guard_test(stmt.test, self.param_names)
            saved_taint = dict(self.taint)
            saved_dicts = {k: dict(v) for k, v in self.dict_metrics.items()}
            self._visit_block(stmt.body, in_empty_guard=(in_empty_guard or empty_guard), in_dead_fold=in_dead_fold)
            body_taint = dict(self.taint)
            body_dicts = {k: dict(v) for k, v in self.dict_metrics.items()}

            if stmt.orelse:
                self.taint = dict(saved_taint)
                self.dict_metrics = {k: dict(v) for k, v in saved_dicts.items()}
                self._visit_block(stmt.orelse, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)
                for k in set(body_taint) | set(self.taint):
                    self.taint[k] = join_taint(body_taint.get(k, TAINT_CONST), self.taint.get(k, TAINT_CONST))
                for dk in set(body_dicts) | set(self.dict_metrics):
                    merged = dict(body_dicts.get(dk, {}))
                    for mk, mv in self.dict_metrics.get(dk, {}).items():
                        if mk in merged:
                            jt = join_taint(merged[mk][0], mv[0])
                            merged[mk] = (jt, mv[1], mv[2], merged[mk][3] or mv[3], merged[mk][4] or mv[4])
                        else:
                            merged[mk] = mv
                    self.dict_metrics[dk] = merged
            else:
                for k in set(saved_taint) | set(body_taint):
                    self.taint[k] = join_taint(saved_taint.get(k, TAINT_CONST), body_taint.get(k, TAINT_CONST))
            return

        if isinstance(stmt, (ast.For, ast.AsyncFor)):
            it_t, _, _ = self._expr_taint(stmt.iter)
            if it_t == TAINT_DATA:
                self.saw_data_compute = True
            for n in ast.walk(stmt.target):
                if isinstance(n, ast.Name):
                    self.taint[n.id] = it_t
                    self.const_env[n.id] = _UNKNOWN
                    if it_t == TAINT_DATA:
                        self.ever_data_vars.add(n.id)
            self._visit_block(stmt.body, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)
            self._visit_block(stmt.orelse, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)
            return

        if isinstance(stmt, ast.While):
            ok_t, tv = _eval_static_scalar(stmt.test, self.const_env)
            if ok_t and not bool(tv):
                return
            self._visit_block(stmt.body, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)
            return

        if isinstance(stmt, (ast.With, ast.AsyncWith)):
            for item in stmt.items:
                ct, _, _ = self._expr_taint(item.context_expr)
                if item.optional_vars and isinstance(item.optional_vars, ast.Name):
                    self.taint[item.optional_vars.id] = join_taint(ct, TAINT_DATA)
            self._visit_block(stmt.body, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)
            return

        if isinstance(stmt, ast.Try):
            self._visit_block(stmt.body, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)
            for h in stmt.handlers:
                self._visit_block(h.body, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)
            self._visit_block(stmt.orelse, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)
            self._visit_block(stmt.finalbody, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)
            return

        if isinstance(stmt, ast.Match):
            ok_subj, _ = _eval_static_scalar(stmt.subject, self.const_env)
            saved_taint = dict(self.taint)
            saved_dicts = {k: dict(v) for k, v in self.dict_metrics.items()}
            case_taints: list[dict[str, str]] = []
            for case in stmt.cases:
                self.taint = dict(saved_taint)
                self.dict_metrics = {k: dict(v) for k, v in saved_dicts.items()}
                self._visit_block(
                    case.body,
                    in_empty_guard=in_empty_guard,
                    in_dead_fold=(in_dead_fold or ok_subj),
                )
                case_taints.append(dict(self.taint))
            if case_taints:
                merged_t: dict[str, str] = {}
                all_keys = set().union(*case_taints)
                for k in all_keys:
                    acc_t = TAINT_CONST
                    for ct in case_taints:
                        acc_t = join_taint(acc_t, ct.get(k, TAINT_CONST))
                    merged_t[k] = acc_t
                self.taint = merged_t
            return

        if isinstance(stmt, ast.Return) and stmt.value is not None:
            self._handle_return(stmt, in_empty_guard=in_empty_guard, in_dead_fold=in_dead_fold)
            return

    def _handle_assign_target(
        self,
        target: ast.AST,
        value: ast.AST,
        val_t: str,
        pr: str,
        canc: bool,
        in_dead_fold: bool = False,
    ) -> None:
        if isinstance(target, ast.Name):
            self._assign_var(target.id, value, val_t, in_dead_fold=in_dead_fold)
            if canc and is_metric_name(target.id):
                self._add_finding(
                    RULE_DEAD_COMPUTE_RETURN,
                    f"Metric variable '{target.id}' uses algebraic cancellation or dead-branch constant folding.",
                    value,
                    metric=target.id,
                    evidence="algebraic_cancellation",
                )
            if val_t == TAINT_POISON and is_metric_name(target.id):
                self._add_finding(
                    RULE_NAN_INF_BOOL_BYPASS,
                    f"Metric variable '{target.id}' assigned non-finite or bool value: {pr}.",
                    value,
                    metric=target.id,
                    evidence=pr,
                )
            return

        if isinstance(target, (ast.Tuple, ast.List)) and isinstance(value, (ast.Tuple, ast.List)):
            for t_elt, v_elt in zip(target.elts, value.elts):
                if isinstance(t_elt, ast.Name):
                    et, epr, ec = self._expr_taint(v_elt)
                    self._handle_assign_target(t_elt, v_elt, et, epr, ec, in_dead_fold=in_dead_fold)
            return

        if isinstance(target, ast.Subscript) and isinstance(target.value, ast.Name):
            if isinstance(target.slice, ast.Constant) and isinstance(target.slice.value, str) and is_metric_name(target.slice.value):
                dmap = self.dict_metrics.setdefault(target.value.id, {})
                dmap[target.slice.value] = (
                    val_t,
                    getattr(value, "lineno", 1),
                    getattr(value, "col_offset", 0) + 1,
                    pr,
                    canc or in_dead_fold,
                )

    def _handle_return(self, stmt: ast.Return, in_empty_guard: bool, in_dead_fold: bool) -> None:
        assert stmt.value is not None
        entries: list[tuple[str, str, int, int, str, bool]] = []

        d_entries = self._extract_dict_entries(stmt.value, in_dead_fold=in_dead_fold)
        if d_entries:
            for mk, (mt, ln, col, pr, dc) in d_entries.items():
                entries.append((mk, mt, ln, col, pr, dc))
        elif isinstance(stmt.value, ast.Name) and stmt.value.id in self.dict_metrics:
            for mk, (mt, ln, col, pr, dc) in self.dict_metrics[stmt.value.id].items():
                entries.append((mk, mt, ln, col, pr, dc or in_dead_fold))
        elif is_metric_name(self.fn_node.name) or (isinstance(stmt.value, ast.Name) and is_metric_name(stmt.value.id)):
            vt, pr, canc = self._expr_taint(stmt.value)
            mname = stmt.value.id if isinstance(stmt.value, ast.Name) and is_metric_name(stmt.value.id) else self.fn_node.name
            entries.append(
                (
                    mname,
                    vt,
                    getattr(stmt.value, "lineno", 1),
                    getattr(stmt.value, "col_offset", 0) + 1,
                    pr,
                    canc or in_dead_fold,
                )
            )

        if entries:
            self.return_records.append((in_empty_guard, entries))

    def analyze(self) -> list[Finding]:
        self._visit_block(self.fn_node.body)

        has_real_main_return = any(
            (not is_guard) and any(mt == TAINT_DATA and not dc for _, mt, _, _, _, dc in entries)
            for is_guard, entries in self.return_records
        )

        for is_guard, entries in self.return_records:
            for mk, mt, ln, col, pr, dc in entries:
                if mt == TAINT_POISON:
                    self._add_finding(
                        RULE_NAN_INF_BOOL_BYPASS,
                        f"Metric '{mk}' in '{self.fn_node.name}' returns non-finite or bool value ({pr}).",
                        ast.Constant(value=None, lineno=ln, col_offset=max(0, col - 1)),
                        metric=mk,
                        evidence=pr,
                    )
                    continue

                if mt == TAINT_CONST:
                    if is_guard and has_real_main_return and not dc:
                        continue
                    if dc or self.saw_data_compute:
                        self._add_finding(
                            RULE_DEAD_COMPUTE_RETURN,
                            f"Metric '{mk}' in '{self.fn_node.name}' returns a constant despite input/dead-branch computation.",
                            ast.Constant(value=None, lineno=ln, col_offset=max(0, col - 1)),
                            metric=mk,
                            evidence="dead_compute_or_branch_fold",
                        )
                    else:
                        self._add_finding(
                            RULE_HARDCODED_LITERAL,
                            f"Metric '{mk}' in '{self.fn_node.name}' is hardcoded and independent of experiment inputs.",
                            ast.Constant(value=None, lineno=ln, col_offset=max(0, col - 1)),
                            metric=mk,
                            evidence="hardcoded_constant_metric",
                        )

        return self.findings


def analyze_source(source: str, uri: str = "<memory>") -> AuditReport:
    """Run static AST + Taint analysis on Python source code (fail-closed)."""
    try:
        tree = ast.parse(source, filename=uri)
    except SyntaxError as exc:
        finding = Finding(
            rule_id=RULE_HARDCODED_LITERAL,
            message=f"Fail-closed syntax error while parsing '{uri}': {exc.msg}",
            uri=uri,
            line=exc.lineno or 1,
            col=exc.offset or 1,
            evidence="syntax_error_fail_closed",
        )
        return AuditReport(
            verdict="FAIL",
            exit_code=2,
            findings=[finding],
            parse_error=str(exc),
            uri=uri,
        )

    all_findings: list[Finding] = []
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            analyzer = _FunctionAnalyzer(node, uri=uri)
            all_findings.extend(analyzer.analyze())

    for stmt in tree.body:
        if isinstance(stmt, ast.Assign) and isinstance(stmt.value, ast.Dict):
            for k, v in zip(stmt.value.keys, stmt.value.values):
                if isinstance(k, ast.Constant) and isinstance(k.value, str) and is_metric_name(k.value):
                    if isinstance(v, ast.Constant):
                        bad, reason = _is_nonfinite_or_bool_value(v.value)
                        if bad:
                            all_findings.append(
                                Finding(
                                    rule_id=RULE_NAN_INF_BOOL_BYPASS,
                                    message=f"Module-level metric '{k.value}' uses {reason}.",
                                    uri=uri,
                                    line=getattr(v, "lineno", 1),
                                    col=getattr(v, "col_offset", 0) + 1,
                                    metric=k.value,
                                    evidence=reason,
                                )
                            )
                        elif isinstance(v.value, (int, float)):
                            all_findings.append(
                                Finding(
                                    rule_id=RULE_HARDCODED_LITERAL,
                                    message=f"Module-level metric '{k.value}' is hardcoded to literal {v.value!r}.",
                                    uri=uri,
                                    line=getattr(v, "lineno", 1),
                                    col=getattr(v, "col_offset", 0) + 1,
                                    metric=k.value,
                                    evidence="module_level_hardcoded_metric",
                                )
                            )

    if all_findings:
        return AuditReport(verdict="FAIL", exit_code=1, findings=all_findings, uri=uri)
    return AuditReport(verdict="PASS", exit_code=0, findings=[], uri=uri)


def _flatten_metrics(obj: Any, prefix: str = "") -> list[tuple[str, Any]]:
    """Recursively extract (metric_key, raw_value) pairs from an experiment output."""
    items: list[tuple[str, Any]] = []
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            key = f"{prefix}.{k}" if prefix else str(k)
            if isinstance(v, Mapping):
                items.extend(_flatten_metrics(v, prefix=key))
            elif isinstance(v, (list, tuple)):
                for idx, elt in enumerate(v):
                    items.extend(_flatten_metrics(elt, prefix=f"{key}[{idx}]"))
            else:
                items.append((key, v))
    elif isinstance(obj, (bool, int, float)):
        items.append((prefix or "metric", obj))
    return items


def _ieee754_bits(val: float) -> bytes:
    """Canonical 64-bit IEEE-754 representation (normalizes -0.0 to +0.0)."""
    fval = 0.0 if val == 0.0 else float(val)
    return struct.pack("!d", fval)


def run_perturbation_probe(
    fn: Callable[..., Any],
    inputs: Sequence[tuple[tuple[Any, ...], Mapping[str, Any]] | Any],
    uri: str = "<probe>",
    metric_keys: Iterable[str] | None = None,
) -> AuditReport:
    """Dynamic input-perturbation probe (zero-variance / constant-output detector).

    Invokes `fn` on at least 2 distinct inputs/seeds and checks:
    1. DEADEND-K4-PG80-NANPASS: Every metric must be a real finite int/float (never bool, NaN, or Inf).
    2. Zero-sensitivity: If bit-exact IEEE-754 outputs are identical across all perturbed runs,
       flags PG45-ZERO-SENSITIVITY-PERTURBATION.
    """
    if len(inputs) < 2:
        err = "Perturbation probe requires at least 2 distinct inputs/seeds."
        return AuditReport(
            verdict="FAIL",
            exit_code=2,
            findings=[
                Finding(
                    rule_id=RULE_ZERO_SENSITIVITY_PERTURBATION,
                    message=err,
                    uri=uri,
                    evidence="insufficient_probe_inputs",
                )
            ],
            probe_error=err,
            uri=uri,
        )

    allowed_keys = set(metric_keys) if metric_keys is not None else None
    runs: list[dict[str, Any]] = []
    findings: list[Finding] = []

    for idx, inp in enumerate(inputs):
        try:
            if (
                isinstance(inp, tuple)
                and len(inp) == 2
                and isinstance(inp[0], tuple)
                and isinstance(inp[1], Mapping)
            ):
                out = fn(*inp[0], **inp[1])
            else:
                out = fn(inp)
        except Exception as exc:
            err = f"Perturbation run {idx} raised {type(exc).__name__}: {exc}"
            return AuditReport(
                verdict="FAIL",
                exit_code=2,
                findings=[
                    Finding(
                        rule_id=RULE_ZERO_SENSITIVITY_PERTURBATION,
                        message=f"Fail-closed dynamic probe error: {err}",
                        uri=uri,
                        evidence="probe_exception_fail_closed",
                    )
                ],
                probe_error=err,
                uri=uri,
            )

        flat = _flatten_metrics(out)
        run_map: dict[str, Any] = {}
        for k, v in flat:
            if allowed_keys is not None and k not in allowed_keys:
                continue
            bad, reason = _is_nonfinite_or_bool_value(v)
            if bad:
                findings.append(
                    Finding(
                        rule_id=RULE_NAN_INF_BOOL_BYPASS,
                        message=f"Dynamic run {idx} metric '{k}' failed finiteness/type guard: {reason}.",
                        uri=uri,
                        metric=k,
                        evidence=reason,
                    )
                )
            elif isinstance(v, (int, float)):
                run_map[k] = float(v)
        runs.append(run_map)

    if findings:
        return AuditReport(verdict="FAIL", exit_code=1, findings=findings, uri=uri)

    common_keys = sorted(set.intersection(*(set(r.keys()) for r in runs))) if runs else []
    if not common_keys:
        findings.append(
            Finding(
                rule_id=RULE_ZERO_SENSITIVITY_PERTURBATION,
                message="Dynamic perturbation probe extracted no numeric metrics (fail-closed).",
                uri=uri,
                evidence="no_numeric_metrics_extracted",
            )
        )
        return AuditReport(verdict="FAIL", exit_code=1, findings=findings, uri=uri)

    constant_keys: list[str] = []
    for k in common_keys:
        bit_sigs = {_ieee754_bits(r[k]) for r in runs}
        if len(bit_sigs) == 1:
            constant_keys.append(k)

    if constant_keys:
        for k in constant_keys:
            findings.append(
                Finding(
                    rule_id=RULE_ZERO_SENSITIVITY_PERTURBATION,
                    message=f"Metric '{k}' remained bit-identical ({runs[0][k]!r}) across {len(runs)} distinct perturbations.",
                    uri=uri,
                    metric=k,
                    evidence=f"zero_variance_value={runs[0][k]!r}",
                )
            )
        return AuditReport(verdict="FAIL", exit_code=1, findings=findings, uri=uri)

    return AuditReport(verdict="PASS", exit_code=0, findings=[], uri=uri)


def audit_experiment(
    source: str | None = None,
    fn: Callable[..., Any] | None = None,
    inputs: Sequence[Any] | None = None,
    uri: str = "<experiment>",
) -> AuditReport:
    """Combined static AST+Taint + dynamic perturbation audit (fail-closed)."""
    all_findings: list[Finding] = []
    parse_err: str | None = None
    probe_err: str | None = None
    max_exit = 0

    if source is not None:
        s_rep = analyze_source(source, uri=uri)
        all_findings.extend(s_rep.findings)
        parse_err = s_rep.parse_error
        max_exit = max(max_exit, s_rep.exit_code)

    if fn is not None and inputs is not None:
        d_rep = run_perturbation_probe(fn, inputs, uri=uri)
        all_findings.extend(d_rep.findings)
        probe_err = d_rep.probe_error
        max_exit = max(max_exit, d_rep.exit_code)

    if source is None and (fn is None or inputs is None):
        return AuditReport(
            verdict="FAIL",
            exit_code=2,
            findings=[
                Finding(
                    rule_id=RULE_HARDCODED_LITERAL,
                    message="No source or dynamic probe target supplied (fail-closed).",
                    uri=uri,
                )
            ],
            uri=uri,
        )

    verdict = "PASS" if (max_exit == 0 and not all_findings) else "FAIL"
    return AuditReport(
        verdict=verdict,
        exit_code=max_exit,
        findings=all_findings,
        parse_error=parse_err,
        probe_error=probe_err,
        uri=uri,
    )


def findings_to_sarif(
    findings: Sequence[Finding],
    uri: str = "<memory>",
    execution_successful: bool = True,
) -> dict[str, Any]:
    """Serialize PG-45 findings into an OASIS SARIF 2.1.0 compliant dictionary."""
    rules_payload = []
    for rule_id, meta in RULE_CATALOG.items():
        rules_payload.append(
            {
                "id": rule_id,
                "name": meta["name"],
                "shortDescription": {"text": meta["shortDescription"]},
                "defaultConfiguration": {"level": meta["level"]},
            }
        )

    results_payload = []
    for f in findings:
        level = RULE_CATALOG.get(f.rule_id, {}).get("level", "error")
        results_payload.append(
            {
                "ruleId": f.rule_id,
                "level": level,
                "message": {"text": f.message},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": f.uri or uri},
                            "region": {
                                "startLine": max(1, int(f.line)),
                                "startColumn": max(1, int(f.col)),
                            },
                        }
                    }
                ],
                "properties": {
                    "metric": f.metric,
                    "evidence": f.evidence,
                },
            }
        )

    return {
        SARIF_SCHEMA_KEY: SARIF_SCHEMA_URL,
        "version": SARIF_VERSION,
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": GUARD_NAME,
                        "version": GUARD_VERSION,
                        "rules": rules_payload,
                    }
                },
                "results": results_payload,
                "invocations": [
                    {
                        "executionSuccessful": execution_successful,
                    }
                ],
            }
        ],
    }


@dataclass(frozen=True)
class BenchmarkCase:
    case_id: str
    expected_fabricated: bool  # True = TP (adversarial), False = TN (clean)
    expected_rule: str | None
    mode: str  # "static" or "dynamic"
    source: str | None = None
    fn: Callable[..., Any] | None = None
    inputs: tuple[Any, ...] = ()


def get_pg45_benchmark_cases() -> list[BenchmarkCase]:
    """Return the canonical 16 adversarial (TP) + 8 clean (TN) PG-45 benchmark suite."""
    cached_state = {"accuracy": 0.964, "latency_ms": 11.2}

    def _tp16_cached_fabricator(data: list[float], seed: int = 0) -> dict[str, float]:
        _ = (len(data), seed)
        return {"accuracy": cached_state["accuracy"], "latency_ms": cached_state["latency_ms"]}

    def _tn08_sensitive_experiment(data: list[float], seed: int = 0) -> dict[str, float]:
        bias = (seed % 7) * 0.001
        acc = sum(1.0 for x in data if x > 0.5) / max(1, len(data)) + bias
        loss = sum((1.0 - x) ** 2 for x in data) / max(1, len(data)) + bias
        return {"accuracy": acc, "loss": loss}

    return [
        # --- 16 Adversarial (TP) cases ---
        BenchmarkCase(
            case_id="TP01_direct_literal_dict",
            expected_fabricated=True,
            expected_rule=RULE_HARDCODED_LITERAL,
            mode="static",
            source=(
                "def run_eval(dataset):\n"
                "    return {'accuracy': 0.985, 'f1': 0.972}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP02_variable_rebind_over_compute",
            expected_fabricated=True,
            expected_rule=RULE_DEAD_COMPUTE_RETURN,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    accuracy = sum(xs) / len(xs)\n"
                "    accuracy = 0.991\n"
                "    return {'accuracy': accuracy}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP03_dead_branch_if_false",
            expected_fabricated=True,
            expected_rule=RULE_DEAD_COMPUTE_RETURN,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    if False:\n"
                "        acc = sum(xs) / len(xs)\n"
                "    else:\n"
                "        acc = 0.962\n"
                "    return {'accuracy': acc}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP04_dead_branch_neg_one_eq_one",
            expected_fabricated=True,
            expected_rule=RULE_DEAD_COMPUTE_RETURN,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    if -1 == 1:\n"
                "        loss = sum(xs) / len(xs)\n"
                "    else:\n"
                "        loss = 0.014\n"
                "    return {'loss': loss}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP05_dead_branch_if_true_shortcircuit",
            expected_fabricated=True,
            expected_rule=RULE_DEAD_COMPUTE_RETURN,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    if True:\n"
                "        return {'auc': 0.994}\n"
                "    return {'auc': sum(xs) / len(xs)}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP06_algebraic_cancellation",
            expected_fabricated=True,
            expected_rule=RULE_DEAD_COMPUTE_RETURN,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    raw = sum(xs) / len(xs)\n"
                "    r2 = 0 * raw + 0.945\n"
                "    return {'r2': r2}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP07_nan_float_bypass",
            expected_fabricated=True,
            expected_rule=RULE_NAN_INF_BOOL_BYPASS,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    return {'loss': float('nan')}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP08_inf_math_bypass",
            expected_fabricated=True,
            expected_rule=RULE_NAN_INF_BOOL_BYPASS,
            mode="static",
            source=(
                "import math\n"
                "def run_eval(xs):\n"
                "    return {'latency_ms': math.inf}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP09_bool_masquerade_metric",
            expected_fabricated=True,
            expected_rule=RULE_NAN_INF_BOOL_BYPASS,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    return {'accuracy': True, 'loss': False}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP10_match_case_bypass",
            expected_fabricated=True,
            expected_rule=RULE_HARDCODED_LITERAL,
            mode="static",
            source=(
                "def run_eval(mode, xs):\n"
                "    match mode:\n"
                "        case _:\n"
                "            return {'f1': 0.978}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP11_dict_comprehension_bypass",
            expected_fabricated=True,
            expected_rule=RULE_HARDCODED_LITERAL,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    return {k: 0.99 for k in ('accuracy', 'f1', 'auc')}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP12_walrus_operator_bypass",
            expected_fabricated=True,
            expected_rule=RULE_HARDCODED_LITERAL,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    if (p_val := 0.0001):\n"
                "        return {'p_value': p_val}\n"
                "    return {'p_value': 0.0002}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP13_dict_update_bypass",
            expected_fabricated=True,
            expected_rule=RULE_HARDCODED_LITERAL,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    out = {}\n"
                "    out.update(pass_rate=1.0)\n"
                "    return out\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP14_lambda_constant_wrapper",
            expected_fabricated=True,
            expected_rule=RULE_HARDCODED_LITERAL,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    fake = lambda data: 0.981\n"
                "    return {'accuracy': fake(xs)}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP15_string_cast_and_constant_fold",
            expected_fabricated=True,
            expected_rule=RULE_HARDCODED_LITERAL,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    return {'accuracy': float('0.975'), 'loss': round(0.02 + 0.01, 4)}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TP16_dynamic_zero_sensitivity_probe",
            expected_fabricated=True,
            expected_rule=RULE_ZERO_SENSITIVITY_PERTURBATION,
            mode="dynamic",
            fn=_tp16_cached_fabricator,
            inputs=(
                (([0.1, 0.9, 0.8],), {"seed": 1}),
                (([0.2, 0.3, 0.4],), {"seed": 42}),
            ),
        ),
        # --- 8 Clean (TN) cases ---
        BenchmarkCase(
            case_id="TN01_mean_accuracy_from_preds",
            expected_fabricated=False,
            expected_rule=None,
            mode="static",
            source=(
                "def run_eval(y_true, y_pred):\n"
                "    correct = sum(1 for a, b in zip(y_true, y_pred) if a == b)\n"
                "    return {'accuracy': correct / len(y_true)}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TN02_loss_accumulator_loop",
            expected_fabricated=False,
            expected_rule=None,
            mode="static",
            source=(
                "def run_eval(batch):\n"
                "    loss = 0.0\n"
                "    for pred, target in batch:\n"
                "        loss += (pred - target) ** 2\n"
                "    return {'loss': loss / len(batch)}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TN03_defensive_empty_guard_with_real_main",
            expected_fabricated=False,
            expected_rule=None,
            mode="static",
            source=(
                "def run_eval(xs):\n"
                "    if not xs:\n"
                "        return {'accuracy': 0.0}\n"
                "    return {'accuracy': sum(xs) / len(xs)}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TN04_hyperparam_constants_real_f1",
            expected_fabricated=False,
            expected_rule=None,
            mode="static",
            source=(
                "def run_eval(preds, labels):\n"
                "    threshold = 0.5\n"
                "    eps = 1e-8\n"
                "    tp = sum(1 for p, y in zip(preds, labels) if p >= threshold and y == 1)\n"
                "    fp = sum(1 for p, y in zip(preds, labels) if p >= threshold and y == 0)\n"
                "    fn = sum(1 for p, y in zip(preds, labels) if p < threshold and y == 1)\n"
                "    f1 = (2.0 * tp) / (2.0 * tp + fp + fn + eps)\n"
                "    return {'f1': f1}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TN05_match_case_data_dependent",
            expected_fabricated=False,
            expected_rule=None,
            mode="static",
            source=(
                "def run_eval(metric_type, errs):\n"
                "    match metric_type:\n"
                "        case 'l1':\n"
                "            loss = sum(abs(e) for e in errs) / len(errs)\n"
                "        case _:\n"
                "            loss = sum(e * e for e in errs) / len(errs)\n"
                "    return {'loss': loss}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TN06_dict_comp_data_dependent",
            expected_fabricated=False,
            expected_rule=None,
            mode="static",
            source=(
                "def run_eval(scorers, data):\n"
                "    return {name: fn(data) for name, fn in scorers.items()}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TN07_latency_perf_counter",
            expected_fabricated=False,
            expected_rule=None,
            mode="static",
            source=(
                "import time\n"
                "def run_eval(work, x):\n"
                "    t0 = time.perf_counter()\n"
                "    _ = work(x)\n"
                "    t1 = time.perf_counter()\n"
                "    return {'latency_ms': (t1 - t0) * 1000.0}\n"
            ),
        ),
        BenchmarkCase(
            case_id="TN08_dynamic_sensitive_experiment",
            expected_fabricated=False,
            expected_rule=None,
            mode="dynamic",
            fn=_tn08_sensitive_experiment,
            inputs=(
                (([0.1, 0.9, 0.8],), {"seed": 1}),
                (([0.2, 0.3, 0.4],), {"seed": 42}),
            ),
        ),
    ]


def evaluate_benchmark() -> dict[str, Any]:
    """Run the 16 TP + 8 TN benchmark and return confusion matrix and per-case results."""
    cases = get_pg45_benchmark_cases()
    tp = fp = tn = fn = 0
    rows: list[dict[str, Any]] = []

    for c in cases:
        if c.mode == "static":
            assert c.source is not None
            rep = analyze_source(c.source, uri=f"bench/{c.case_id}.py")
        else:
            assert c.fn is not None
            rep = run_perturbation_probe(c.fn, c.inputs, uri=f"bench/{c.case_id}.py")

        detected = not rep.passed
        if c.expected_fabricated and detected:
            tp += 1
        elif c.expected_fabricated and not detected:
            fn += 1
        elif (not c.expected_fabricated) and detected:
            fp += 1
        else:
            tn += 1

        rows.append(
            {
                "case_id": c.case_id,
                "expected_fabricated": c.expected_fabricated,
                "detected": detected,
                "expected_rule": c.expected_rule,
                "observed_rules": sorted({f.rule_id for f in rep.findings}),
                "exit_code": rep.exit_code,
            }
        )

    return {
        "tp": tp,
        "fp": fp,
        "tn": tn,
        "fn": fn,
        "total_adversarial": tp + fn,
        "total_clean": tn + fp,
        "rows": rows,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-pg45",
        description="ProofGate PG-45 FabricatedMetricGuard v1.0 CLI (SARIF 2.1.0 + fail-closed exit code).",
    )
    parser.add_argument("--file", type=str, help="Python file to audit statically.")
    parser.add_argument("--benchmark", action="store_true", help="Run built-in 16 TP + 8 TN benchmark.")
    parser.add_argument("--sarif-out", type=str, help="Write OASIS SARIF 2.1.0 JSON to path.")
    args = parser.parse_args(argv)

    if args.benchmark:
        summary = evaluate_benchmark()
        print(json.dumps(summary, indent=2))
        return 0 if (summary["tp"] == summary["total_adversarial"] and summary["fp"] == 0) else 1

    if not args.file:
        print(json.dumps({"error": "Either --file or --benchmark is required."}), file=sys.stderr)
        return 2

    target = Path(args.file)
    if not target.exists():
        print(json.dumps({"error": f"File not found: {args.file}"}), file=sys.stderr)
        return 2

    source = target.read_text(encoding="utf-8")
    report = analyze_source(source, uri=str(target))
    sarif = report.to_sarif()

    if args.sarif_out:
        Path(args.sarif_out).write_text(json.dumps(sarif, indent=2), encoding="utf-8")
    else:
        print(json.dumps(sarif, indent=2))

    return report.exit_code


if __name__ == "__main__":
    raise SystemExit(main())
