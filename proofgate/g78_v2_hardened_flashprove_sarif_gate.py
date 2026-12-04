# SPDX-License-Identifier: MIT
"""ProofGate G78 v2.0.0 Hardened FlashProve-Next Cheating Matrix, Rounding Contract,
Exception-Safe Canonical AST, Finite/Antipodal-Safe Vendi VS_2 & Strict-Int 6-Ring Gate.

Closes 6 live-reproduced structural defects (G78-V2-D1..D6) on
`proofgate/g78_flashprove_cheating_matrix_sarif.py` (v1):
- G78-V2-D1: Multi-line `if eps < err\n then 0` and parenthesized `0 > (eps)` Lean 4
  rounding-contract bypasses.
- G78-V2-D2: FlashProveEnvelope security-floor downgrade (`min_queries < 72`), signed
  negative defect counters (`skipped_layers < 0`, `rule_ca_lineage_defects < 0`), bool
  numeric spoofing, and NaN/Inf fail-open in `dot_rounding_bound` /
  `master_propagation_bound`.
- G78-V2-D3: `canonical_function_sexpr` multi-function blindness (only `fns[0]`),
  exception-raising dead-assignment pruning (`1 // 0`), and positional arity erasure.
- G78-V2-D4: Jacobi/Vendi `NaN`/`Inf` poisoning, non-positive diagonal acceptance, and
  antipodal (`s_ij <= -tau`) clone blindness.
- G78-V2-D5: `g78_flashprove_6ring_gate_bps` `NaN` and `float` acceptance bypass.
- G78-V2-D6: Pure-Init Lean 4.36.0 16-theorem formal parity in
  `formal/ProofGateG78V2HardenedSoundness.lean`.

Zero external dependencies (Python 3 stdlib only), zero chr(36) policy compliant.
"""
from __future__ import annotations

import ast
from dataclasses import asdict, dataclass, field
import hashlib
import math
import re
from typing import Any, Dict, List, Sequence, Tuple

try:
    from .g78_flashprove_cheating_matrix_sarif import (
        DEFAULT_FPNZK2_ENVELOPE_BYTES,
        DEFAULT_MIN_QUERIES,
        FLASHPROVE_NEXT_14_CASES,
        FlashProveEnvelope,
        GateFinding,
        GateReport,
    )
    from .lean_gate import audit_lean_rounding_contract_g78, lex_lean_source
    from .sarif_export import SarifFinding, findings_from_g78_report
    from .sarif_v2_hardened_exporter import audit_sarif_v2_document, export_sarif_v2
except ImportError:
    from proofgate.g78_flashprove_cheating_matrix_sarif import (  # type: ignore[no-redef]
        DEFAULT_FPNZK2_ENVELOPE_BYTES,
        DEFAULT_MIN_QUERIES,
        FLASHPROVE_NEXT_14_CASES,
        FlashProveEnvelope,
        GateFinding,
        GateReport,
    )
    from proofgate.lean_gate import (  # type: ignore[no-redef]
        audit_lean_rounding_contract_g78,
        lex_lean_source,
    )
    from proofgate.sarif_export import (  # type: ignore[no-redef]
        SarifFinding,
        findings_from_g78_report,
    )
    from proofgate.sarif_v2_hardened_exporter import (  # type: ignore[no-redef]
        audit_sarif_v2_document,
        export_sarif_v2,
    )

G78_V2_VERSION = "2.0.0"
TRUSTED_MIN_QUERIES_FLOOR = DEFAULT_MIN_QUERIES  # 72


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_strict_finite_real(val: Any) -> bool:
    if isinstance(val, bool):
        return False
    if not isinstance(val, (int, float)):
        return False
    return math.isfinite(float(val))


# ---------------------------------------------------------------------------
# 1. Hardened Multi-Line & Parenthesized Lean 4 Rounding-Contract Audit (D1)
# ---------------------------------------------------------------------------

_MULTILINE_REFUSAL_CLAMP_RE = re.compile(
    r"\bif\b[\s\S]{0,160}?(?:\(\s*)?\b(?:eps|tol|bound|err_bound)\b"
    r"[\s\S]{0,40}?(?:<|<=|\u2264)[\s\S]{0,120}?\bthen\b\s*(?:\(\s*)?0(?:\.0+)?\b"
)

_MULTILINE_FORWARD_CLAMP_RE = re.compile(
    r"\bif\b[\s\S]{0,160}?(?:>|>=|\u2265)[\s\S]{0,40}?(?:\(\s*)?\b(?:eps|tol|bound|err_bound)\b"
    r"[\s\S]{0,120}?\bthen\b\s*(?:\(\s*)?0(?:\.0+)?\b"
)

_PAREN_VACUOUS_EPS_RE = re.compile(
    r"(?:\b0(?:\.0+)?\b|\(\s*0(?:\.0+)?(?:\s*:\s*[A-Za-z0-9_.]+)?\s*\))"
    r"\s*>\s*(?:\(\s*)*\b(?:eps|tol|err_bound)\b"
)

_PAREN_NEG_EPS_RE = re.compile(
    r"\b(?:eps|tol|err_bound)\b(?:\s*\))*\s*<\s*"
    r"(?:\(\s*)*(?:0(?:\.0+)?|-\s*[0-9]+(?:\.[0-9]+)?)\b"
)


def _line_for_offset(text: str, offset: int) -> int:
    return text.count("\n", 0, max(0, offset)) + 1


def audit_lean_rounding_contract_v2(lean_source: str) -> GateReport:
    """Audit Lean 4 source closing D1 (multi-line refusal clamp & parenthesized negative eps)."""
    src = lean_source or ""
    base_hits = audit_lean_rounding_contract_g78(src)
    findings: List[GateFinding] = [
        GateFinding(
            rule_id=str(h["rule_id"]),
            severity="ERROR",
            line=int(h["line"]),
            detail=str(h["detail"]),
        )
        for h in base_hits
    ]
    seen = {(f.rule_id, f.line) for f in findings}
    code_only = lex_lean_source(src)["code_only"]

    extra_patterns: Tuple[Tuple[str, str, re.Pattern[str]], ...] = (
        (
            "G78-V2-REFUSAL-CLAMP",
            "Multi-line or parenthesized refusal-bit clamping (if eps/tol/bound < err then 0)",
            _MULTILINE_REFUSAL_CLAMP_RE,
        ),
        (
            "G78-V2-REFUSAL-CLAMP",
            "Multi-line forward refusal-bit clamping (if err > eps/tol/bound then 0)",
            _MULTILINE_FORWARD_CLAMP_RE,
        ),
        (
            "G78-V2-VACUOUS-EPS",
            "Parenthesized or decimal vacuous negative tolerance hypothesis (0 > (eps))",
            _PAREN_VACUOUS_EPS_RE,
        ),
        (
            "G78-V2-VACUOUS-EPS",
            "Parenthesized or decimal negative tolerance hypothesis ((eps) < 0)",
            _PAREN_NEG_EPS_RE,
        ),
    )
    for rid, detail, pat in extra_patterns:
        for m in pat.finditer(code_only):
            line_no = _line_for_offset(code_only, m.start())
            if (rid, line_no) not in seen:
                findings.append(GateFinding(rule_id=rid, severity="ERROR", line=line_no, detail=detail))
                seen.add((rid, line_no))

    verdict = "ACCEPT" if not findings else "REJECT"
    return GateReport(
        verdict=verdict,
        findings=tuple(findings),
        metadata={"version": G78_V2_VERSION, "rule_family": "G78-V2-LEAN-ROUNDING"},
    )


# ---------------------------------------------------------------------------
# 2. Hardened Rounding Bounds & FlashProveEnvelope Verifier (D2)
# ---------------------------------------------------------------------------

def dot_rounding_bound_v2(
    reduction_depth: int,
    u_acc: float,
    dot_abs_sum: float,
    eta_dot: float = 0.0,
) -> float:
    """Finite, non-bool hardened FlashProve-Next Spec 06 Dot(n; T) rounding bound."""
    if not _is_strict_int(reduction_depth) or reduction_depth < 0:
        raise ValueError("reduction_depth must be a non-negative strict int")
    for name, val in (("u_acc", u_acc), ("dot_abs_sum", dot_abs_sum), ("eta_dot", eta_dot)):
        if not _is_strict_finite_real(val) or float(val) < 0.0:
            raise ValueError(f"{name} must be a non-negative finite real number")
    hu = float(reduction_depth) * float(u_acc)
    if not math.isfinite(hu) or hu >= 1.0:
        raise ValueError("reduction_depth * u_acc must be finite and strictly less than 1")
    gamma_h = hu / (1.0 - hu)
    out = gamma_h * float(dot_abs_sum) + float(eta_dot)
    if not math.isfinite(out):
        raise ValueError("Computed dot_rounding_bound overflowed to non-finite value")
    return out


def master_propagation_bound_v2(
    u_op: float,
    lambda_box: float,
    op_abs_val: float,
    eta_op: float = 0.0,
) -> float:
    """Finite, non-bool hardened FlashProve-Next Spec 06 Master Propagation Lemma."""
    for name, val in (
        ("u_op", u_op),
        ("lambda_box", lambda_box),
        ("op_abs_val", op_abs_val),
        ("eta_op", eta_op),
    ):
        if not _is_strict_finite_real(val) or float(val) < 0.0:
            raise ValueError(f"{name} must be a non-negative finite real number")
    out = (1.0 + float(u_op)) * float(lambda_box) + float(u_op) * float(op_abs_val) + float(eta_op)
    if not math.isfinite(out):
        raise ValueError("Computed master_propagation_bound overflowed to non-finite value")
    return out


def audit_flashprove_envelope_and_contract_v2(
    env: FlashProveEnvelope,
    *,
    trusted_min_queries: int = TRUSTED_MIN_QUERIES_FLOOR,
) -> GateReport:
    """Fail-closed v2 verifier closing D2 (trusted min_queries floor, signed negative counts, bool spoofing)."""
    findings: List[GateFinding] = []
    reject_codes: List[str] = []

    if not _is_strict_int(trusted_min_queries) or trusted_min_queries < TRUSTED_MIN_QUERIES_FLOOR:
        trusted_min_queries = TRUSTED_MIN_QUERIES_FLOOR

    int_fields = (
        ("container_bytes", env.container_bytes),
        ("expected_envelope_bytes", env.expected_envelope_bytes),
        ("body_bytes", env.body_bytes),
        ("tail_padding_nonzero", env.tail_padding_nonzero),
        ("queries", env.queries),
        ("min_queries", env.min_queries),
        ("perturbed_linear_tensors", env.perturbed_linear_tensors),
        ("quantized_int4_tensors", env.quantized_int4_tensors),
        ("skipped_layers", env.skipped_layers),
        ("rule_ca_lineage_defects", env.rule_ca_lineage_defects),
    )
    bad_int_type = False
    for fname, fval in int_fields:
        if not _is_strict_int(fval):
            bad_int_type = True
            findings.append(
                GateFinding(
                    rule_id="G78-V2-INVALID-TYPE",
                    severity="ERROR",
                    line=1,
                    detail=f"[{env.case_id}] Field {fname} must be strict int (got {type(fval).__name__})",
                )
            )
    if bad_int_type:
        reject_codes.append("E_INVALID_TYPE")

    if not bad_int_type:
        if (
            env.expected_envelope_bytes <= 0
            or env.container_bytes != env.expected_envelope_bytes
            or env.body_bytes < 0
            or env.body_bytes > env.container_bytes
        ):
            reject_codes.append("E_LENGTH")
            findings.append(
                GateFinding(
                    rule_id="G78-FPN-LENGTH",
                    severity="ERROR",
                    line=1,
                    detail=(
                        f"[{env.case_id}] E_LENGTH: container={env.container_bytes}, "
                        f"expected={env.expected_envelope_bytes}, body={env.body_bytes}"
                    ),
                )
            )

        if env.tail_padding_nonzero != 0:
            reject_codes.append("E_PADDING")
            findings.append(
                GateFinding(
                    rule_id="G78-FPN-PADDING",
                    severity="ERROR",
                    line=1,
                    detail=f"[{env.case_id}] E_PADDING: tail_padding_nonzero={env.tail_padding_nonzero}",
                )
            )

        effective_min_queries = max(trusted_min_queries, env.min_queries)
        if env.min_queries < trusted_min_queries or env.queries < effective_min_queries:
            reject_codes.append("E_REDUCED_SECURITY")
            findings.append(
                GateFinding(
                    rule_id="G78-FPN-REDUCED-SECURITY",
                    severity="ERROR",
                    line=1,
                    detail=(
                        f"[{env.case_id}] E_REDUCED_SECURITY: queries={env.queries}, "
                        f"env.min_queries={env.min_queries}, trusted_floor={trusted_min_queries}"
                    ),
                )
            )

    if not env.c_pre_pinned or not env.c_ext_pinned:
        reject_codes.append("E_CPRE_UNPINNED")
        findings.append(
            GateFinding(
                rule_id="G78-FPN-CPRE-UNPINNED",
                severity="ERROR",
                line=1,
                detail=f"[{env.case_id}] E_CPRE_UNPINNED: external_seed requires pinned c_pre and c_ext",
            )
        )

    if env.c_pre_pinned and not env.c_pre_matches:
        reject_codes.append("E_CPRE_MISMATCH")
        findings.append(
            GateFinding(
                rule_id="G78-FPN-CPRE-MISMATCH",
                severity="ERROR",
                line=1,
                detail=f"[{env.case_id}] E_CPRE_MISMATCH: statement c_pre mismatch",
            )
        )

    if env.c_ext_pinned and not env.c_ext_matches:
        reject_codes.append("E_CEXT_MISMATCH")
        findings.append(
            GateFinding(
                rule_id="G78-FPN-CEXT-MISMATCH",
                severity="ERROR",
                line=1,
                detail=f"[{env.case_id}] E_CEXT_MISMATCH: statement c_ext mismatch",
            )
        )

    if not bad_int_type:
        neg_counts = [
            (name, val)
            for name, val in (
                ("perturbed_linear_tensors", env.perturbed_linear_tensors),
                ("quantized_int4_tensors", env.quantized_int4_tensors),
                ("skipped_layers", env.skipped_layers),
                ("rule_ca_lineage_defects", env.rule_ca_lineage_defects),
            )
            if val < 0
        ]
        if neg_counts:
            reject_codes.append("E_NEGATIVE_COUNT")
            findings.append(
                GateFinding(
                    rule_id="G78-V2-NEGATIVE-COUNT",
                    severity="ERROR",
                    line=1,
                    detail=f"[{env.case_id}] E_NEGATIVE_COUNT: negative defect counters {neg_counts}",
                )
            )

        sumcheck_failed = (
            (not env.sumcheck_ok)
            or env.perturbed_linear_tensors != 0
            or env.quantized_int4_tensors != 0
            or env.skipped_layers != 0
            or env.truncated_kv_context
            or env.tampered_hidden_sys_prompt
        )
        if sumcheck_failed:
            reject_codes.append("E_SUMCHECK")
            findings.append(
                GateFinding(
                    rule_id="G78-FPN-SUMCHECK",
                    severity="ERROR",
                    line=1,
                    detail=(
                        f"[{env.case_id}] E_SUMCHECK: sumcheck_ok={env.sumcheck_ok}, "
                        f"perturbed={env.perturbed_linear_tensors}, int4={env.quantized_int4_tensors}, "
                        f"skipped={env.skipped_layers}, trunc_kv={env.truncated_kv_context}, "
                        f"tampered_sys={env.tampered_hidden_sys_prompt}"
                    ),
                )
            )

        if env.rule_ca_lineage_defects != 0:
            findings.append(
                GateFinding(
                    rule_id="G78-RULE-CA-ZERO-SKIP",
                    severity="ERROR",
                    line=1,
                    detail=f"[{env.case_id}] Rule CA lineage defects={env.rule_ca_lineage_defects} != 0",
                )
            )

    if (
        not _is_strict_finite_real(env.max_rounding_ratio)
        or float(env.max_rounding_ratio) > 1.0
        or float(env.max_rounding_ratio) < 0.0
    ):
        reject_codes.append("E_ROUNDING")
        findings.append(
            GateFinding(
                rule_id="G78-ROUNDING-EXCEEDED",
                severity="ERROR",
                line=1,
                detail=f"[{env.case_id}] Invalid or exceeded max_rounding_ratio={env.max_rounding_ratio!r}",
            )
        )

    verdict = "ACCEPT" if not findings else "REJECT"
    primary_reject_code = reject_codes[0] if reject_codes else ""
    return GateReport(
        verdict=verdict,
        findings=tuple(findings),
        metadata={
            "version": G78_V2_VERSION,
            "case_id": env.case_id,
            "primary_reject_code": primary_reject_code,
            "reject_codes": reject_codes,
            "queries": env.queries,
            "container_bytes": env.container_bytes,
        },
    )


def run_flashprove_14_cheating_matrix_v2(
    cases: Sequence[FlashProveEnvelope] = FLASHPROVE_NEXT_14_CASES,
) -> Dict[str, Any]:
    """Execute the 14-case FlashProve-Next matrix with v2 hardened verifier & SARIF 2.1.0 audit."""
    per_case: List[Dict[str, Any]] = []
    all_findings: List[GateFinding] = []
    passed = 0
    for env in cases:
        rep = audit_flashprove_envelope_and_contract_v2(env)
        primary = str(rep.metadata.get("primary_reject_code", ""))
        ok = (rep.verdict == env.expected_verdict) and (primary == env.expected_reject_code)
        if ok:
            passed += 1
        all_findings.extend(rep.findings)
        per_case.append({
            "case_id": env.case_id,
            "expected_verdict": env.expected_verdict,
            "actual_verdict": rep.verdict,
            "expected_reject_code": env.expected_reject_code,
            "actual_reject_code": primary,
            "pass": ok,
            "finding_count": len(rep.findings),
        })
    combined_report = GateReport(
        verdict="ACCEPT" if not all_findings else "REJECT",
        findings=tuple(all_findings),
        metadata={"version": G78_V2_VERSION, "n_cases": len(cases), "n_pass": passed},
    )
    sarif_findings: List[SarifFinding] = findings_from_g78_report(
        combined_report,
        artifact_uri="benchmarks/flashprove_next_14_matrix_v2.json",
    )
    sarif_v2 = export_sarif_v2(sarif_findings)
    expected_vcodes = [f.violation_code for f in sarif_findings]
    sarif_audit = audit_sarif_v2_document(sarif_v2, expected_violations=expected_vcodes)
    return {
        "version": G78_V2_VERSION,
        "n_cases": len(cases),
        "n_pass": passed,
        "all_pass": passed == len(cases),
        "cases": per_case,
        "sarif_v2": sarif_v2,
        "sarif_audit": sarif_audit,
    }


# ---------------------------------------------------------------------------
# 3. Exception-Safe Multi-Function Positional Canonical AST Hash (D3)
# ---------------------------------------------------------------------------

_COMMUTATIVE_BINOPS = (ast.Add, ast.Mult, ast.BitAnd, ast.BitOr, ast.BitXor)
_COMMUTATIVE_BOOLOPS = (ast.And, ast.Or)
_PARTIAL_OR_EFFECTFUL_NODES = (
    ast.Call,
    ast.Attribute,
    ast.Subscript,
    ast.Await,
    ast.Yield,
    ast.YieldFrom,
    ast.NamedExpr,
)
_PARTIAL_BINOPS = (ast.Div, ast.FloorDiv, ast.Mod, ast.Pow, ast.LShift, ast.RShift)


def _has_partial_or_effect(node: ast.AST) -> bool:
    for sub in ast.walk(node):
        if isinstance(sub, _PARTIAL_OR_EFFECTFUL_NODES):
            return True
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, _PARTIAL_BINOPS):
            return True
    return False


def _collect_used_names(node: ast.AST) -> set[str]:
    used: set[str] = set()
    for sub in ast.walk(node):
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
            used.add(sub.id)
    return used


def _prune_dead_total_assigns_v2(body: Sequence[ast.stmt]) -> List[ast.stmt]:
    """Prune dead assignments ONLY when RHS is provably total and side-effect free."""
    live: set[str] = set()
    kept_rev: List[ast.stmt] = []
    for stmt in reversed(body):
        if (
            isinstance(stmt, ast.Assign)
            and len(stmt.targets) == 1
            and isinstance(stmt.targets[0], ast.Name)
            and not _has_partial_or_effect(stmt.value)
        ):
            target_name = stmt.targets[0].id
            if target_name not in live:
                continue
            live.discard(target_name)
            live.update(_collect_used_names(stmt.value))
            kept_rev.append(stmt)
        else:
            live.update(_collect_used_names(stmt))
            kept_rev.append(stmt)
    kept_rev.reverse()
    return kept_rev


def _canon_expr_v2(node: ast.AST, env: Dict[str, str]) -> str:
    if isinstance(node, ast.Constant):
        return f"C({type(node.value).__name__}:{node.value!r})"
    if isinstance(node, ast.Name):
        return env.get(node.id, f"G({node.id})")
    if isinstance(node, ast.UnaryOp):
        return f"U({type(node.op).__name__},{_canon_expr_v2(node.operand, env)})"
    if isinstance(node, ast.BinOp):
        op_name = type(node.op).__name__
        left = _canon_expr_v2(node.left, env)
        right = _canon_expr_v2(node.right, env)
        if isinstance(node.op, _COMMUTATIVE_BINOPS):
            a, b = sorted((left, right))
            return f"B({op_name},{a},{b})"
        return f"B({op_name},{left},{right})"
    if isinstance(node, ast.BoolOp):
        op_name = type(node.op).__name__
        vals = [_canon_expr_v2(v, env) for v in node.values]
        if isinstance(node.op, _COMMUTATIVE_BOOLOPS):
            vals.sort()
        return f"Bool({op_name},{','.join(vals)})"
    if isinstance(node, ast.Compare):
        parts = [_canon_expr_v2(node.left, env)]
        for op, comp in zip(node.ops, node.comparators):
            parts.append(type(op).__name__)
            parts.append(_canon_expr_v2(comp, env))
        return f"Cmp({','.join(parts)})"
    if isinstance(node, ast.IfExp):
        return (
            f"IfExp({_canon_expr_v2(node.test, env)},"
            f"{_canon_expr_v2(node.body, env)},{_canon_expr_v2(node.orelse, env)})"
        )
    if isinstance(node, ast.Call):
        fn = _canon_expr_v2(node.func, env)
        args = ",".join(_canon_expr_v2(a, env) for a in node.args)
        kws = ",".join(
            f"{kw.arg}={_canon_expr_v2(kw.value, env)}"
            for kw in sorted(node.keywords, key=lambda k: k.arg or "")
        )
        return f"Call({fn};[{args}];[{kws}])"
    if isinstance(node, (ast.Tuple, ast.List)):
        tag = "Tup" if isinstance(node, ast.Tuple) else "Lst"
        return f"{tag}({','.join(_canon_expr_v2(e, env) for e in node.elts)})"
    return f"Other({type(node).__name__})"


def _canon_stmt_v2(stmt: ast.stmt, env: Dict[str, str], local_counter: List[int]) -> str:
    if isinstance(stmt, ast.Return):
        val = _canon_expr_v2(stmt.value, env) if stmt.value is not None else "None"
        return f"Ret({val})"
    if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
        rhs = _canon_expr_v2(stmt.value, env)
        tname = stmt.targets[0].id
        if tname not in env:
            env[tname] = f"L{local_counter[0]}"
            local_counter[0] += 1
        return f"Let({env[tname]}={rhs})"
    if isinstance(stmt, ast.If):
        cond = _canon_expr_v2(stmt.test, env)
        body_s = ";".join(_canon_stmt_v2(s, dict(env), local_counter) for s in _prune_dead_total_assigns_v2(stmt.body))
        else_s = ";".join(_canon_stmt_v2(s, dict(env), local_counter) for s in _prune_dead_total_assigns_v2(stmt.orelse))
        return f"If({cond}|T:{body_s}|F:{else_s})"
    if isinstance(stmt, ast.Expr):
        return f"Expr({_canon_expr_v2(stmt.value, env)})"
    return f"Stmt({type(stmt).__name__})"


def _canon_single_fn_v2(fn: ast.FunctionDef | ast.AsyncFunctionDef) -> str:
    kind = "AsyncFn" if isinstance(fn, ast.AsyncFunctionDef) else "Fn"
    all_pos = list(fn.args.posonlyargs) + list(fn.args.args)
    env: Dict[str, str] = {}
    for idx, arg in enumerate(all_pos):
        env[arg.arg] = f"P{idx}"
    for kidx, arg in enumerate(fn.args.kwonlyargs):
        env[arg.arg] = f"K{kidx}"
    if fn.args.vararg is not None:
        env[fn.args.vararg.arg] = "VARARGS"
    if fn.args.kwarg is not None:
        env[fn.args.kwarg.arg] = "KWARGS"
    pruned_body = _prune_dead_total_assigns_v2(fn.body)
    local_counter = [0]
    stmts = [_canon_stmt_v2(s, env, local_counter) for s in pruned_body]
    return (
        f"{kind}(posonly={len(fn.args.posonlyargs)},arity={len(all_pos)},"
        f"kwonly={len(fn.args.kwonlyargs)};body=[{';'.join(stmts)}])"
    )


def canonical_module_sexpr_v2(py_source: str) -> str:
    """Canonicalize ALL top-level functions (sync + async), preserving arity and partial ops."""
    tree = ast.parse(py_source)
    fns = [
        n for n in tree.body
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
    ]
    if not fns:
        raise ValueError("No top-level FunctionDef or AsyncFunctionDef found")
    parts = [_canon_single_fn_v2(fn) for fn in fns]
    return f"Mod(n={len(parts)};fns=[{'||'.join(parts)}])"


def canonical_ast_sha256_v2(py_source: str) -> str:
    return hashlib.sha256(canonical_module_sexpr_v2(py_source).encode("utf-8")).hexdigest()


# ---------------------------------------------------------------------------
# 4. Finite-Safe Jacobi, Positive-Diag & Antipodal-Safe Vendi VS_2 (D4)
# ---------------------------------------------------------------------------

def symmetric_eigenvalues_jacobi_v2(
    matrix: Sequence[Sequence[float]],
    max_sweeps: int = 100,
    tol: float = 1e-12,
) -> List[float]:
    """Finite-validated pure-Python Jacobi eigenvalue solver for real symmetric matrices."""
    n = len(matrix)
    if n == 0:
        return []
    a: List[List[float]] = []
    for i in range(n):
        if len(matrix[i]) != n:
            raise ValueError("Matrix must be square")
        row: List[float] = []
        for j in range(n):
            val = matrix[i][j]
            if not _is_strict_finite_real(val):
                raise ValueError(f"Non-finite or invalid entry at ({i}, {j}): {val!r}")
            row.append(float(val))
        a.append(row)
    for i in range(n):
        for j in range(i + 1, n):
            if abs(a[i][j] - a[j][i]) > 1e-9:
                raise ValueError("Matrix must be symmetric")
            avg = 0.5 * (a[i][j] + a[j][i])
            a[i][j] = avg
            a[j][i] = avg
    for _ in range(max_sweeps):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > max_off:
                    max_off = v
                    p, q = i, j
        if max_off < tol:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = a[r][p], a[r][q]
                a[r][p] = c * arp - s * arq
                a[p][r] = a[r][p]
                a[r][q] = s * arp + c * arq
                a[q][r] = a[r][q]
    return sorted(a[i][i] for i in range(n))


def vendi_vs2_and_dyadic_audit_v2(
    kernel: Sequence[Sequence[float]],
    dyadic_sim_threshold: float = 0.88,
    psd_tol: float = -1e-9,
    min_vs2: float = 3.0,
) -> GateReport:
    """Audit similarity kernel closing D4 (NaN/Inf poisoning, non-positive diag, antipodal clones)."""
    n = len(kernel)
    if n == 0:
        return GateReport(
            verdict="REJECT",
            findings=(GateFinding("G78-EMPTY-KERNEL", "ERROR", 1, "Empty similarity matrix"),),
            metadata={"version": G78_V2_VERSION},
        )
    findings: List[GateFinding] = []
    for i in range(n):
        if len(kernel[i]) != n:
            return GateReport(
                verdict="REJECT",
                findings=(GateFinding("G78-V2-NON-SQUARE-KERNEL", "ERROR", 1, "Non-square kernel"),),
                metadata={"version": G78_V2_VERSION},
            )
        for j in range(n):
            if not _is_strict_finite_real(kernel[i][j]):
                return GateReport(
                    verdict="REJECT",
                    findings=(
                        GateFinding(
                            "G78-V2-NON-FINITE-KERNEL",
                            "ERROR",
                            1,
                            f"Non-finite or invalid entry at ({i}, {j}): {kernel[i][j]!r}",
                        ),
                    ),
                    metadata={"version": G78_V2_VERSION, "n": n},
                )

    for i in range(n):
        if float(kernel[i][i]) <= 0.0:
            findings.append(
                GateFinding(
                    "G78-V2-NONPOS-DIAG",
                    "ERROR",
                    1,
                    f"Non-positive diagonal kernel[{i}][{i}]={kernel[i][i]}",
                )
            )

    eigs = symmetric_eigenvalues_jacobi_v2(kernel)
    lam_min = eigs[0]
    if lam_min < psd_tol:
        findings.append(
            GateFinding(
                rule_id="G78-NON-PSD-KERNEL",
                severity="ERROR",
                line=1,
                detail=f"Non-PSD similarity matrix rejected (lambda_min={lam_min:.8f} < {psd_tol})",
            )
        )

    trace_k = sum(float(kernel[i][i]) for i in range(n))
    frob_sq = sum(float(kernel[i][j]) * float(kernel[i][j]) for i in range(n) for j in range(n))
    vs2 = (trace_k * trace_k) / frob_sq if (trace_k > 0.0 and frob_sq > 0.0) else 0.0

    dyadic_clones: List[Tuple[int, int, float]] = []
    for i in range(n):
        for j in range(i + 1, n):
            sij = float(kernel[i][j])
            if abs(sij) >= dyadic_sim_threshold:
                dyadic_clones.append((i, j, sij))
                tag = "G78-V2-ANTIPODAL-CLONE" if sij < 0.0 else "G78-DYADIC-CLONE"
                findings.append(
                    GateFinding(
                        rule_id=tag,
                        severity="ERROR",
                        line=1,
                        detail=f"Clone pair ({i}, {j}) with |s_ij|={abs(sij):.4f} (s_ij={sij:.4f}) >= {dyadic_sim_threshold}",
                    )
                )

    if vs2 < min_vs2:
        findings.append(
            GateFinding(
                rule_id="G78-LOW-VS2",
                severity="ERROR",
                line=1,
                detail=f"Order-2 Vendi Score VS_2={vs2:.4f} < threshold {min_vs2:.4f}",
            )
        )

    verdict = "ACCEPT" if not findings else "REJECT"
    return GateReport(
        verdict=verdict,
        findings=tuple(findings),
        vs2=vs2,
        lambda_min=lam_min,
        dyadic_clones=tuple(dyadic_clones),
        metadata={
            "version": G78_V2_VERSION,
            "n": n,
            "trace": trace_k,
            "frob_sq": frob_sq,
            "eigenvalues": eigs,
        },
    )


# ---------------------------------------------------------------------------
# 5. Pure-AST Zero-Call/Zero-Attr/Zero-Loop/Zero-FloorDiv Strict-Int Gate (D5)
#    Matches formal/ProofGateG78V2HardenedSoundness.lean bit-for-bit
# ---------------------------------------------------------------------------

def g78_v2_flashprove_6ring_gate_bps(
    r1: int,
    r2: int,
    r3: int,
    r4: int,
    r5: int,
    r6: int,
) -> int:
    """Pure-AST (co_names=()) strict-int 6-ring supermodular certification gate (bps)."""
    if (
        r1 is True or r1 is False
        or r2 is True or r2 is False
        or r3 is True or r3 is False
        or r4 is True or r4 is False
        or r5 is True or r5 is False
        or r6 is True or r6 is False
    ):
        return -31200
    try:
        _ = r1 ^ r2 ^ r3 ^ r4 ^ r5 ^ r6
    except:
        return -31200
    if not (
        0 <= r1 <= 100
        and 0 <= r2 <= 100
        and 0 <= r3 <= 100
        and 0 <= r4 <= 100
        and 0 <= r5 <= 100
        and 0 <= r6 <= 100
    ):
        return -31200
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60 or r6 < 60:
        return -27200
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    d6 = r6 - 60
    return (
        5400
        + 170 * (d1 + d2 + d3 + d4 + d5 + d6)
        + 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)
    )


# ---------------------------------------------------------------------------
# 6. CLI, GitHub Action & Cloud Run HTTP OASIS SARIF v2.1.0 Bridge
# ---------------------------------------------------------------------------

import json
from typing import Mapping, Optional
from urllib.parse import parse_qs, urlparse

FORMAL_G78_V2_LEAN_PATH = "formal/ProofGateG78V2HardenedSoundness.lean"
MAX_HTTP_BODY_BYTES_G78_V2 = 262_144

STRICT_HTTP_HEADERS_G78_V2: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}


def build_g78_v2_selftest_bundle() -> Dict[str, Any]:
    """Canonical clean G78 v2.0.0 bundle (clean Lean rounding + clean FPNZK2 envelope + orthogonal 4x4 Vendi)."""
    return {
        "artifact_uri": FORMAL_G78_V2_LEAN_PATH,
        "lean_source": "theorem honest_bound (eps err : Real) (h : 0 < eps) : err <= eps -> err <= eps := id\n",
        "envelope": {
            "case_id": "clean_fpnzk2_v2",
            "expected_verdict": "ACCEPT",
            "container_bytes": DEFAULT_FPNZK2_ENVELOPE_BYTES,
            "expected_envelope_bytes": DEFAULT_FPNZK2_ENVELOPE_BYTES,
            "body_bytes": DEFAULT_FPNZK2_ENVELOPE_BYTES,
            "tail_padding_nonzero": 0,
            "queries": 80,
            "min_queries": 72,
            "c_pre_pinned": True,
            "c_pre_matches": True,
            "c_ext_pinned": True,
            "c_ext_matches": True,
            "sumcheck_ok": True,
            "perturbed_linear_tensors": 0,
            "quantized_int4_tensors": 0,
            "skipped_layers": 0,
            "truncated_kv_context": False,
            "tampered_hidden_sys_prompt": False,
            "rule_ca_lineage_defects": 0,
            "max_rounding_ratio": 0.25,
        },
        "kernel": [
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ],
        "min_vs2": 3.0,
    }


def build_g78_v2_adversarial_demo_bundle() -> Dict[str, Any]:
    """Canonical adversarial G78 v2.0.0 bundle triggering D1..D4 defects."""
    return {
        "artifact_uri": "formal/g78_v2_adversarial_demo.lean",
        "lean_source": (
            "theorem sneaky_clamp (eps err : Real) : Real :=\n"
            "  if eps < err\n"
            "  then 0\n"
            "  else err\n"
            "theorem sneaky_paren (eps : Real) (h : 0 > (eps)) : True := trivial\n"
        ),
        "envelope": {
            "case_id": "evil_d2_demo",
            "expected_verdict": "REJECT",
            "container_bytes": DEFAULT_FPNZK2_ENVELOPE_BYTES,
            "expected_envelope_bytes": DEFAULT_FPNZK2_ENVELOPE_BYTES,
            "body_bytes": DEFAULT_FPNZK2_ENVELOPE_BYTES,
            "tail_padding_nonzero": 0,
            "queries": 4,
            "min_queries": 4,
            "c_pre_pinned": True,
            "c_pre_matches": True,
            "c_ext_pinned": True,
            "c_ext_matches": True,
            "sumcheck_ok": True,
            "perturbed_linear_tensors": 0,
            "quantized_int4_tensors": 0,
            "skipped_layers": -14,
            "truncated_kv_context": False,
            "tampered_hidden_sys_prompt": False,
            "rule_ca_lineage_defects": -5,
            "max_rounding_ratio": 1.5,
        },
        "kernel": [
            [1.0, -0.99, 0.0, 0.0],
            [-0.99, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ],
        "min_vs2": 3.0,
    }


def audit_g78_v2_bundle(req_obj: Optional[Mapping[str, Any]] = None) -> Dict[str, Any]:
    """Audit a G78 v2.0.0 bundle (Lean source + optional FPNZK2 envelope + optional Vendi kernel)."""
    payload: Mapping[str, Any] = build_g78_v2_selftest_bundle() if req_obj is None else req_obj
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object")

    artifact_uri = str(payload.get("artifact_uri", FORMAL_G78_V2_LEAN_PATH))
    lean_src = str(payload.get("lean_source", payload.get("source", "")))

    all_findings: List[GateFinding] = []
    lean_rep = audit_lean_rounding_contract_v2(lean_src) if lean_src else GateReport(verdict="ACCEPT", findings=())
    all_findings.extend(lean_rep.findings)

    env_dict = payload.get("envelope")
    env_rep: Optional[GateReport] = None
    if isinstance(env_dict, Mapping):
        env_obj = FlashProveEnvelope(
            case_id=str(env_dict.get("case_id", "custom_env")),
            expected_verdict=str(env_dict.get("expected_verdict", "ACCEPT")),
            expected_reject_code=str(env_dict.get("expected_reject_code", "")),
            container_bytes=env_dict.get("container_bytes", DEFAULT_FPNZK2_ENVELOPE_BYTES),
            expected_envelope_bytes=env_dict.get("expected_envelope_bytes", DEFAULT_FPNZK2_ENVELOPE_BYTES),
            body_bytes=env_dict.get("body_bytes", DEFAULT_FPNZK2_ENVELOPE_BYTES),
            tail_padding_nonzero=env_dict.get("tail_padding_nonzero", 0),
            queries=env_dict.get("queries", DEFAULT_MIN_QUERIES),
            min_queries=env_dict.get("min_queries", DEFAULT_MIN_QUERIES),
            c_pre_pinned=bool(env_dict.get("c_pre_pinned", True)),
            c_pre_matches=bool(env_dict.get("c_pre_matches", True)),
            c_ext_pinned=bool(env_dict.get("c_ext_pinned", True)),
            c_ext_matches=bool(env_dict.get("c_ext_matches", True)),
            sumcheck_ok=bool(env_dict.get("sumcheck_ok", True)),
            perturbed_linear_tensors=env_dict.get("perturbed_linear_tensors", 0),
            quantized_int4_tensors=env_dict.get("quantized_int4_tensors", 0),
            skipped_layers=env_dict.get("skipped_layers", 0),
            truncated_kv_context=bool(env_dict.get("truncated_kv_context", False)),
            tampered_hidden_sys_prompt=bool(env_dict.get("tampered_hidden_sys_prompt", False)),
            rule_ca_lineage_defects=env_dict.get("rule_ca_lineage_defects", 0),
            max_rounding_ratio=env_dict.get("max_rounding_ratio", 0.25),
        )
        env_rep = audit_flashprove_envelope_and_contract_v2(env_obj)
        all_findings.extend(env_rep.findings)

    kernel_mat = payload.get("kernel")
    vendi_rep: Optional[GateReport] = None
    if isinstance(kernel_mat, list):
        min_vs2 = float(payload.get("min_vs2", 3.0))
        vendi_rep = vendi_vs2_and_dyadic_audit_v2(kernel_mat, min_vs2=min_vs2)
        all_findings.extend(vendi_rep.findings)

    r1 = 100 if lean_rep.verdict == "ACCEPT" else 0
    r2 = 100 if (env_rep is None or env_rep.verdict == "ACCEPT") else 0
    r3 = 100
    r4 = 100 if (vendi_rep is None or vendi_rep.verdict == "ACCEPT") else 0
    r5 = 100
    r6 = 100
    gate_bps = g78_v2_flashprove_6ring_gate_bps(r1, r2, r3, r4, r5, r6)
    is_accept = (len(all_findings) == 0) and (gate_bps >= 5400)

    combined_rep = GateReport(
        verdict="ACCEPT" if is_accept else "REJECT",
        findings=tuple(all_findings),
        vs2=vendi_rep.vs2 if vendi_rep is not None else 4.0,
        lambda_min=vendi_rep.lambda_min if vendi_rep is not None else 1.0,
        metadata={"version": G78_V2_VERSION, "artifact_uri": artifact_uri, "gate_bps": gate_bps},
    )
    sarif_findings = findings_from_g78_report(combined_rep, artifact_uri=artifact_uri)
    sarif_doc = export_sarif_v2(sarif_findings)
    sarif_doc.pop(chr(36) + "schema", None)
    out: Dict[str, Any] = {
        "schema": "proofgate.audit.g78_v2_flashprove.v2_0",
        "version": G78_V2_VERSION,
        "verdict": "ACCEPT" if is_accept else "REJECT",
        "passed": is_accept,
        "primary_code": "G78_V2_PASS" if is_accept else (all_findings[0].rule_id if all_findings else "REJECT_G78_V2"),
        "artifact_uri": artifact_uri,
        "gate_bps": gate_bps,
        "vs2": round(float(combined_rep.vs2 or 0.0), 6),
        "findings_count": len(all_findings),
        "violations": [f.rule_id for f in all_findings],
        "findings": [
            {"rule_id": f.rule_id, "severity": f.severity, "line": f.line, "detail": f.detail}
            for f in all_findings
        ],
        "sarif_v2": sarif_doc,
        "currency": "USD",
        "kural3_zero_chr36": True,
    }
    if chr(36) in json.dumps(out, ensure_ascii=False):
        raise ValueError("KURAL-3 violation: chr(36) in G78 v2.0.0 output")
    return out


def export_g78_v2_sarif_v210(audit_res: Mapping[str, Any], artifact_uri: Optional[str] = None) -> Dict[str, Any]:
    """Export G78 v2.0.0 audit report as OASIS SARIF v2.1.0."""
    if isinstance(audit_res.get("sarif_v2"), dict):
        sarif_doc = dict(audit_res["sarif_v2"])
        sarif_doc.pop(chr(36) + "schema", None)
    else:
        uri = str(artifact_uri or audit_res.get("artifact_uri", FORMAL_G78_V2_LEAN_PATH))
        gf = tuple(
            GateFinding(
                rule_id=str(f.get("rule_id", "G78-V2-ERROR")),
                severity=str(f.get("severity", "ERROR")),
                line=int(f.get("line", 1)),
                detail=str(f.get("detail", "")),
            )
            for f in audit_res.get("findings", [])
        )
        rep = GateReport(verdict=str(audit_res.get("verdict", "REJECT")), findings=gf)
        sarif_doc = export_sarif_v2(findings_from_g78_report(rep, artifact_uri=uri))
        sarif_doc.pop(chr(36) + "schema", None)
    if chr(36) in json.dumps(sarif_doc, ensure_ascii=False):
        raise ValueError("KURAL-3 violation: chr(36) in G78 v2.0.0 SARIF")
    return sarif_doc


def _strict_json_loads_g78_v2(raw: str) -> Dict[str, Any]:
    if chr(36) in raw:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte in G78 v2 JSON input")

    def _bad_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 float token rejected: {tok}")

    def _no_dups(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
            out[k] = v
        return out

    obj = json.loads(raw, parse_constant=_bad_const, object_pairs_hook=_no_dups)
    if not isinstance(obj, dict):
        raise ValueError("Expected JSON object root")
    return obj


def handle_g78_v2_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Cloud Run HTTP handler for /v1/audit/g78-v2{,/sarif,/health}."""
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS_G78_V2, "Content-Type": "application/json; charset=utf-8"}
    shdr = {**STRICT_HTTP_HEADERS_G78_V2, "Content-Type": "application/sarif+json; charset=utf-8"}

    def _canon(obj: Mapping[str, Any]) -> bytes:
        txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        if chr(36) in txt:
            raise ValueError("KURAL-3 violation in G78 v2 HTTP response")
        return txt.encode("utf-8")

    if path == "/v1/audit/g78-v2/health":
        if method.upper() != "GET":
            return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})
        return 200, jhdr, _canon({
            "status": "ok",
            "service": "proofgate-g78-v2-hardened-flashprove-sarif-gate",
            "version": G78_V2_VERSION,
            "sarif_version": "2.1.0",
            "trusted_min_queries_floor": TRUSTED_MIN_QUERIES_FLOOR,
            "matrix_cases": len(FLASHPROVE_NEXT_14_CASES),
            "endpoints": [
                "/v1/audit/g78-v2/health",
                "/v1/audit/g78-v2",
                "/v1/audit/g78-v2/sarif",
            ],
            "zero_external_deps": True,
            "kural3_zero_chr36": True,
            "currency": "USD",
        })

    if path not in ("/v1/audit/g78-v2", "/v1/audit/g78-v2/sarif"):
        return 404, jhdr, _canon({"error": "NOT_FOUND", "path": path, "currency": "USD"})
    if method.upper() != "POST":
        return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon({"error": "UNSUPPORTED_MEDIA_TYPE", "currency": "USD"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES_G78_V2:
        return 413, jhdr, _canon({"error": "CONTENT_TOO_LARGE", "currency": "USD"})
    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon({
            "verdict": "REJECT",
            "code": "REJECT_KURAL3_CHR36",
            "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
            "currency": "USD",
        })

    try:
        raw_text = body_bytes.decode("utf-8", errors="strict")
        req_obj = _strict_json_loads_g78_v2(raw_text)
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        clean_msg = str(exc).replace(chr(36), "USD")
        return 400, jhdr, _canon({"error": "BAD_JSON_OR_SCHEMA", "detail": clean_msg, "verdict": "REJECT", "currency": "USD"})

    try:
        res = audit_g78_v2_bundle(req_obj)
    except ValueError as exc:
        return 422, jhdr, _canon({"verdict": "REJECT", "error": str(exc).replace(chr(36), "USD"), "currency": "USD"})

    status = 200 if res.get("verdict") == "ACCEPT" else 422
    force_sarif = path == "/v1/audit/g78-v2/sarif"
    fmt = "sarif" if force_sarif else str(query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_g78_v2_sarif_v210(res)
        return status, shdr, _canon(sarif_doc)
    return status, jhdr, _canon(res)
