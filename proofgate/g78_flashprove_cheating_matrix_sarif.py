# SPDX-License-Identifier: MIT
"""ProofGate G78: FlashProve-Next 14-Case Cheating Matrix, Rounding Contract, Dyadic-Safe Vendi VS_2 & SARIF 2.1.0 Bridge.

Grounded in:
- FlashProve-Next (Liang Song, arXiv:2611.33741v1, 2026-11-25;
  https://github.com/s-JoL/FlashProve-Next): 14-case cheating matrix
  (benchmarks/prover/results/qwen3_06b_cheating_matrix_rtx6000d.json),
  per-operator local rounding contracts & Rule CA consumer-lineage billing
  (specs/06-tolerance-and-cheats.md).
- Vendi Score (Friedman & Dieng, arXiv:2210.02410) & Vendi Attribution (VAS_2).
- AlpLab closures:
  * DEADEND-K4-RAW-AST-UNPARSE-AND-SHORT-TIME-HEAT-BLINDNESS-20261128
  * DEADEND-K4-TVG-V30-VAS2-DYADIC-POSITIVE-PARADOX-20261128

Zero external dependencies (Python 3 stdlib only), zero chr(36) policy compliant.
"""
from __future__ import annotations

import ast
from dataclasses import asdict, dataclass, field
import hashlib
import math
import re
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:
    from .lean_gate import audit_lean_rounding_contract_g78
    from .sarif_export import SarifFinding, export_sarif, findings_from_g78_report
    from .sarif_v2_hardened_exporter import audit_sarif_v2_document, export_sarif_v2
except ImportError:
    from proofgate.lean_gate import audit_lean_rounding_contract_g78  # type: ignore[no-redef]
    from proofgate.sarif_export import SarifFinding, export_sarif, findings_from_g78_report  # type: ignore[no-redef]
    from proofgate.sarif_v2_hardened_exporter import audit_sarif_v2_document, export_sarif_v2  # type: ignore[no-redef]


@dataclass(frozen=True)
class GateFinding:
    rule_id: str
    severity: str
    line: int
    detail: str


@dataclass(frozen=True)
class GateReport:
    verdict: str  # ACCEPT | REJECT
    findings: Tuple[GateFinding, ...]
    canonical_ast_sha256: str = ""
    vs2: float = 0.0
    lambda_min: float = 0.0
    dyadic_clones: Tuple[Tuple[int, int, float], ...] = ()
    metadata: Dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


# ---------------------------------------------------------------------------
# 1. Hardened Lean 4 Rounding-Contract Audit (adds flipped-operand checks)
# ---------------------------------------------------------------------------

_EXTRA_FLIPPED_LEAN_RULES: Tuple[Tuple[str, str, re.Pattern[str]], ...] = (
    (
        "G78-REFUSAL-CLAMP",
        "Flipped silent refusal-bit clamping (if eps/tol/bound < err then 0) hides rounding errors",
        re.compile(r"\bif\b[^\n]*?\b(?:eps|tol|bound)\s*(?:<|<=|\u2264)[^\n]*?\bthen\s+0\b"),
    ),
    (
        "G78-VACUOUS-EPS",
        "Flipped vacuous negative tolerance hypothesis (0 > eps/tol/err_bound)",
        re.compile(r"\b0\s*>\s*(?:eps|tol|err_bound)\b"),
    ),
)


def audit_lean_rounding_contract(lean_source: str) -> GateReport:
    """Audit Lean 4 source using proofgate.lean_gate G78 lexer + flipped-operand hardening."""
    base_hits = audit_lean_rounding_contract_g78(lean_source)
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
    try:
        from .lean_gate import lex_lean_source
    except ImportError:
        from proofgate.lean_gate import lex_lean_source  # type: ignore[no-redef]
    code_only = lex_lean_source(lean_source or "")["code_only"]
    for line_no, raw_line in enumerate(code_only.splitlines(), start=1):
        if not raw_line.strip():
            continue
        for rid, detail, pat in _EXTRA_FLIPPED_LEAN_RULES:
            if (rid, line_no) not in seen and pat.search(raw_line):
                findings.append(GateFinding(rule_id=rid, severity="ERROR", line=line_no, detail=detail))
                seen.add((rid, line_no))
    verdict = "ACCEPT" if not findings else "REJECT"
    return GateReport(verdict=verdict, findings=tuple(findings))


# ---------------------------------------------------------------------------
# 2. FlashProve-Next 14-Case Cheating Matrix & Per-Operator Rounding Contracts
#    Grounded in s-JoL/FlashProve-Next (arXiv:2611.33741v1)
# ---------------------------------------------------------------------------

DEFAULT_FPNZK2_ENVELOPE_BYTES = 8_388_608  # 8 MiB
DEFAULT_MIN_QUERIES = 72


@dataclass(frozen=True)
class FlashProveEnvelope:
    case_id: str
    expected_verdict: str  # ACCEPT | REJECT
    expected_reject_code: str = ""  # e.g. E_SUMCHECK, E_CPRE_MISMATCH, E_LENGTH
    container_bytes: int = DEFAULT_FPNZK2_ENVELOPE_BYTES
    expected_envelope_bytes: int = DEFAULT_FPNZK2_ENVELOPE_BYTES
    body_bytes: int = 3_630_194
    tail_padding_nonzero: int = 0
    queries: int = 100
    min_queries: int = DEFAULT_MIN_QUERIES
    c_pre_pinned: bool = True
    c_pre_matches: bool = True
    c_ext_pinned: bool = True
    c_ext_matches: bool = True
    sumcheck_ok: bool = True
    perturbed_linear_tensors: int = 0
    quantized_int4_tensors: int = 0
    skipped_layers: int = 0
    truncated_kv_context: bool = False
    tampered_hidden_sys_prompt: bool = False
    rule_ca_lineage_defects: int = 0
    max_rounding_ratio: float = 0.994


# Exact 14-case cheating matrix from:
# https://github.com/s-JoL/FlashProve-Next/blob/main/benchmarks/prover/results/qwen3_06b_cheating_matrix_rtx6000d.json
FLASHPROVE_NEXT_14_CASES: Tuple[FlashProveEnvelope, ...] = (
    FlashProveEnvelope(
        case_id="1_honest_extseed_fpnzk2",
        expected_verdict="ACCEPT",
        expected_reject_code="",
        queries=100,
        container_bytes=8_388_608,
        body_bytes=3_630_194,
    ),
    FlashProveEnvelope(
        case_id="2_real_perturbed_weights_model",
        expected_verdict="REJECT",
        expected_reject_code="E_SUMCHECK",
        sumcheck_ok=False,
        perturbed_linear_tensors=196,
    ),
    FlashProveEnvelope(
        case_id="3_real_int4_quantized_model",
        expected_verdict="REJECT",
        expected_reject_code="E_SUMCHECK",
        sumcheck_ok=False,
        quantized_int4_tensors=196,
    ),
    FlashProveEnvelope(
        case_id="4_skipped_layers",
        expected_verdict="REJECT",
        expected_reject_code="E_SUMCHECK",
        sumcheck_ok=False,
        skipped_layers=14,
        rule_ca_lineage_defects=14,
    ),
    FlashProveEnvelope(
        case_id="5_truncated_kv_context",
        expected_verdict="REJECT",
        expected_reject_code="E_SUMCHECK",
        sumcheck_ok=False,
        truncated_kv_context=True,
    ),
    FlashProveEnvelope(
        case_id="6_tampered_hidden_sys_prompt",
        expected_verdict="REJECT",
        expected_reject_code="E_SUMCHECK",
        sumcheck_ok=False,
        tampered_hidden_sys_prompt=True,
    ),
    FlashProveEnvelope(
        case_id="7_tampered_visible_reply",
        expected_verdict="REJECT",
        expected_reject_code="E_CPRE_MISMATCH",
        c_pre_matches=False,
    ),
    FlashProveEnvelope(
        case_id="8_replay_tampered_st_prev",
        expected_verdict="REJECT",
        expected_reject_code="E_CPRE_MISMATCH",
        c_pre_matches=False,
    ),
    FlashProveEnvelope(
        case_id="9a_missing_cpre_pin",
        expected_verdict="REJECT",
        expected_reject_code="E_CPRE_UNPINNED",
        c_pre_pinned=False,
        c_ext_pinned=False,
    ),
    FlashProveEnvelope(
        case_id="9b_swapped_cpre_pin",
        expected_verdict="REJECT",
        expected_reject_code="E_CPRE_MISMATCH",
        c_pre_matches=False,
    ),
    FlashProveEnvelope(
        case_id="9c_swapped_cext_pin",
        expected_verdict="REJECT",
        expected_reject_code="E_CEXT_MISMATCH",
        c_ext_matches=False,
    ),
    FlashProveEnvelope(
        case_id="9d_fpnzk2_nonzero_padding",
        expected_verdict="REJECT",
        expected_reject_code="E_PADDING",
        tail_padding_nonzero=1,
    ),
    FlashProveEnvelope(
        case_id="9e_downgraded_queries_4",
        expected_verdict="REJECT",
        expected_reject_code="E_REDUCED_SECURITY",
        queries=4,
    ),
    FlashProveEnvelope(
        case_id="9f_fpnzk2_wrong_envelope_size",
        expected_verdict="REJECT",
        expected_reject_code="E_LENGTH",
        container_bytes=4_194_304,
    ),
)


def dot_rounding_bound(
    reduction_depth: int,
    u_acc: float,
    dot_abs_sum: float,
    eta_dot: float = 0.0,
) -> float:
    """FlashProve-Next Spec 06 Sec 1.1 Dot(n; T) rounding bound: gamma_h * <|a|, |b|> + eta_dot."""
    if reduction_depth < 0 or u_acc < 0.0 or dot_abs_sum < 0.0 or eta_dot < 0.0:
        raise ValueError("Rounding-contract parameters must be non-negative")
    hu = float(reduction_depth) * float(u_acc)
    if hu >= 1.0:
        raise ValueError("Reduction depth * u_acc must be strictly less than 1")
    gamma_h = hu / (1.0 - hu)
    return gamma_h * float(dot_abs_sum) + float(eta_dot)


def master_propagation_bound(
    u_op: float,
    lambda_box: float,
    op_abs_val: float,
    eta_op: float = 0.0,
) -> float:
    """FlashProve-Next Spec 06 Sec 2.2 Master Propagation Lemma: (1+u)*Lambda + u*|o(x)| + eta."""
    if u_op < 0.0 or lambda_box < 0.0 or op_abs_val < 0.0 or eta_op < 0.0:
        raise ValueError("Master propagation parameters must be non-negative")
    return (1.0 + float(u_op)) * float(lambda_box) + float(u_op) * float(op_abs_val) + float(eta_op)


def audit_flashprove_envelope_and_contract(env: FlashProveEnvelope) -> GateReport:
    """Fail-closed verifier for FlashProve-Next FPNZK2 envelopes, 14-case cheats, Rule CA, and rounding contracts."""
    findings: List[GateFinding] = []
    reject_codes: List[str] = []

    if env.container_bytes != env.expected_envelope_bytes or env.body_bytes > env.container_bytes or env.body_bytes < 0:
        reject_codes.append("E_LENGTH")
        findings.append(
            GateFinding(
                rule_id="G78-FPN-LENGTH",
                severity="ERROR",
                line=1,
                detail=(
                    f"[{env.case_id}] E_LENGTH: FPNZK2 envelope size {env.container_bytes} != "
                    f"trusted profile size {env.expected_envelope_bytes} (body={env.body_bytes})"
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
                detail=f"[{env.case_id}] E_PADDING: non-zero byte count ({env.tail_padding_nonzero}) in FPNZK2 tail padding",
            )
        )

    if env.queries < env.min_queries:
        reject_codes.append("E_REDUCED_SECURITY")
        findings.append(
            GateFinding(
                rule_id="G78-FPN-REDUCED-SECURITY",
                severity="ERROR",
                line=1,
                detail=f"[{env.case_id}] E_REDUCED_SECURITY: queries={env.queries} < min_queries={env.min_queries}",
            )
        )

    if not env.c_pre_pinned or not env.c_ext_pinned:
        reject_codes.append("E_CPRE_UNPINNED")
        findings.append(
            GateFinding(
                rule_id="G78-FPN-CPRE-UNPINNED",
                severity="ERROR",
                line=1,
                detail=f"[{env.case_id}] E_CPRE_UNPINNED: external_seed verification requires pre-recorded expected_c_pre and expected_c_ext",
            )
        )

    if env.c_pre_pinned and not env.c_pre_matches:
        reject_codes.append("E_CPRE_MISMATCH")
        findings.append(
            GateFinding(
                rule_id="G78-FPN-CPRE-MISMATCH",
                severity="ERROR",
                line=1,
                detail=f"[{env.case_id}] E_CPRE_MISMATCH: statement c_pre differs from committed base core / pre-recorded commitment",
            )
        )

    if env.c_ext_pinned and not env.c_ext_matches:
        reject_codes.append("E_CEXT_MISMATCH")
        findings.append(
            GateFinding(
                rule_id="G78-FPN-CEXT-MISMATCH",
                severity="ERROR",
                line=1,
                detail=f"[{env.case_id}] E_CEXT_MISMATCH: statement c_ext differs from released external seed",
            )
        )

    sumcheck_failed = (
        (not env.sumcheck_ok)
        or env.perturbed_linear_tensors > 0
        or env.quantized_int4_tensors > 0
        or env.skipped_layers > 0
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
                    f"[{env.case_id}] E_SUMCHECK: sumcheck round mismatch "
                    f"(perturbed={env.perturbed_linear_tensors}, int4={env.quantized_int4_tensors}, "
                    f"skipped={env.skipped_layers}, trunc_kv={env.truncated_kv_context}, "
                    f"tampered_sys={env.tampered_hidden_sys_prompt})"
                ),
            )
        )

    if env.rule_ca_lineage_defects > 0:
        findings.append(
            GateFinding(
                rule_id="G78-RULE-CA-ZERO-SKIP",
                severity="ERROR",
                line=1,
                detail=f"[{env.case_id}] Rule CA depth-h lineage billing flagged {env.rule_ca_lineage_defects} defective sublayers",
            )
        )

    if not math.isfinite(env.max_rounding_ratio) or env.max_rounding_ratio > 1.0 or env.max_rounding_ratio < 0.0:
        findings.append(
            GateFinding(
                rule_id="G78-ROUNDING-EXCEEDED",
                severity="ERROR",
                line=1,
                detail=f"[{env.case_id}] Per-operator rounding contract exceeded: max(|e|/r)={env.max_rounding_ratio}",
            )
        )

    verdict = "ACCEPT" if not findings else "REJECT"
    primary_reject_code = reject_codes[0] if reject_codes else ""
    return GateReport(
        verdict=verdict,
        findings=tuple(findings),
        metadata={
            "case_id": env.case_id,
            "primary_reject_code": primary_reject_code,
            "reject_codes": reject_codes,
            "queries": env.queries,
            "container_bytes": env.container_bytes,
        },
    )


def run_flashprove_14_cheating_matrix(
    cases: Sequence[FlashProveEnvelope] = FLASHPROVE_NEXT_14_CASES,
) -> Dict[str, Any]:
    """Execute the 14-case FlashProve-Next cheating matrix and verify 100% verdict + reject-code parity."""
    per_case: List[Dict[str, Any]] = []
    all_findings: List[GateFinding] = []
    passed = 0
    for env in cases:
        rep = audit_flashprove_envelope_and_contract(env)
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
        metadata={"n_cases": len(cases), "n_pass": passed},
    )
    sarif_findings = findings_from_g78_report(
        combined_report,
        artifact_uri="benchmarks/flashprove_next_14_matrix.json",
    )
    sarif_v2 = export_sarif_v2(sarif_findings)
    expected_vcodes = [f.violation_code for f in sarif_findings]
    sarif_audit = audit_sarif_v2_document(sarif_v2, expected_violations=expected_vcodes)
    return {
        "n_cases": len(cases),
        "n_pass": passed,
        "all_pass": passed == len(cases),
        "cases": per_case,
        "sarif_v2": sarif_v2,
        "sarif_audit": sarif_audit,
    }


def export_g78_sarif_v2(
    report: GateReport,
    *,
    artifact_uri: str,
    source: str = "",
) -> Dict[str, Any]:
    """Export any G78 GateReport (Lean, FlashProve 14-matrix, or Vendi VS_2) to hardened SARIF 2.1.0."""
    sf: List[SarifFinding] = findings_from_g78_report(report, artifact_uri=artifact_uri, source=source)
    return export_sarif_v2(sf)


# ---------------------------------------------------------------------------
# 3. Canonical Positional-De-Bruijn + Dead-Binding-Pruned Python AST Hash
#    (Closes DEADEND-K4-RAW-AST-UNPARSE-AND-SHORT-TIME-HEAT-BLINDNESS-20261128)
# ---------------------------------------------------------------------------

_COMMUTATIVE_BINOPS = (ast.Add, ast.Mult, ast.BitAnd, ast.BitOr, ast.BitXor)
_COMMUTATIVE_BOOLOPS = (ast.And, ast.Or)


def _collect_used_names(node: ast.AST) -> set[str]:
    used: set[str] = set()
    for sub in ast.walk(node):
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
            used.add(sub.id)
    return used


def _prune_dead_assigns(body: Sequence[ast.stmt]) -> List[ast.stmt]:
    live: set[str] = set()
    kept_rev: List[ast.stmt] = []
    for stmt in reversed(body):
        if (
            isinstance(stmt, ast.Assign)
            and len(stmt.targets) == 1
            and isinstance(stmt.targets[0], ast.Name)
            and not any(isinstance(n, ast.Call) for n in ast.walk(stmt.value))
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


def _canon_expr(node: ast.AST, env: Dict[str, str]) -> str:
    if isinstance(node, ast.Constant):
        return f"C({type(node.value).__name__}:{node.value!r})"
    if isinstance(node, ast.Name):
        return env.get(node.id, f"G({node.id})")
    if isinstance(node, ast.UnaryOp):
        return f"U({type(node.op).__name__},{_canon_expr(node.operand, env)})"
    if isinstance(node, ast.BinOp):
        op_name = type(node.op).__name__
        left = _canon_expr(node.left, env)
        right = _canon_expr(node.right, env)
        if isinstance(node.op, _COMMUTATIVE_BINOPS):
            a, b = sorted((left, right))
            return f"B({op_name},{a},{b})"
        return f"B({op_name},{left},{right})"
    if isinstance(node, ast.BoolOp):
        op_name = type(node.op).__name__
        vals = [_canon_expr(v, env) for v in node.values]
        if isinstance(node.op, _COMMUTATIVE_BOOLOPS):
            vals.sort()
        return f"Bool({op_name},{','.join(vals)})"
    if isinstance(node, ast.Compare):
        parts = [_canon_expr(node.left, env)]
        for op, comp in zip(node.ops, node.comparators):
            parts.append(type(op).__name__)
            parts.append(_canon_expr(comp, env))
        return f"Cmp({','.join(parts)})"
    if isinstance(node, ast.IfExp):
        return (
            f"IfExp({_canon_expr(node.test, env)},"
            f"{_canon_expr(node.body, env)},{_canon_expr(node.orelse, env)})"
        )
    if isinstance(node, ast.Call):
        fn = _canon_expr(node.func, env)
        args = ",".join(_canon_expr(a, env) for a in node.args)
        kws = ",".join(
            f"{kw.arg}={_canon_expr(kw.value, env)}"
            for kw in sorted(node.keywords, key=lambda k: k.arg or "")
        )
        return f"Call({fn};[{args}];[{kws}])"
    if isinstance(node, (ast.Tuple, ast.List)):
        tag = "Tup" if isinstance(node, ast.Tuple) else "Lst"
        return f"{tag}({','.join(_canon_expr(e, env) for e in node.elts)})"
    return f"Other({type(node).__name__})"


def _canon_stmt(stmt: ast.stmt, env: Dict[str, str], local_counter: List[int]) -> str:
    if isinstance(stmt, ast.Return):
        val = _canon_expr(stmt.value, env) if stmt.value is not None else "None"
        return f"Ret({val})"
    if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
        rhs = _canon_expr(stmt.value, env)
        tname = stmt.targets[0].id
        if tname not in env:
            env[tname] = f"L{local_counter[0]}"
            local_counter[0] += 1
        return f"Let({env[tname]}={rhs})"
    if isinstance(stmt, ast.If):
        cond = _canon_expr(stmt.test, env)
        body_s = ";".join(_canon_stmt(s, dict(env), local_counter) for s in _prune_dead_assigns(stmt.body))
        else_s = ";".join(_canon_stmt(s, dict(env), local_counter) for s in _prune_dead_assigns(stmt.orelse))
        return f"If({cond}|T:{body_s}|F:{else_s})"
    if isinstance(stmt, ast.Expr):
        return f"Expr({_canon_expr(stmt.value, env)})"
    return f"Stmt({type(stmt).__name__})"


def canonical_function_sexpr(py_source: str) -> str:
    """Canonicalize a Python function preserving positional parameter order."""
    tree = ast.parse(py_source)
    fns = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if not fns:
        raise ValueError("No top-level FunctionDef found")
    fn = fns[0]
    pruned_body = _prune_dead_assigns(fn.body)
    used_in_body: set[str] = set()
    for s in pruned_body:
        used_in_body.update(_collect_used_names(s))
    env: Dict[str, str] = {}
    pos_idx = 0
    for arg in fn.args.args:
        if arg.arg in used_in_body:
            env[arg.arg] = f"P{pos_idx}"
            pos_idx += 1
    local_counter = [0]
    stmts = [_canon_stmt(s, env, local_counter) for s in pruned_body]
    return f"Fn(arity={pos_idx};body=[{';'.join(stmts)}])"


def canonical_ast_sha256(py_source: str) -> str:
    return hashlib.sha256(canonical_function_sexpr(py_source).encode("utf-8")).hexdigest()


# ---------------------------------------------------------------------------
# 4. Exact Symmetric Jacobi Eigenvalues, PSD Guard & Dyadic-Safe Vendi VS_2
# ---------------------------------------------------------------------------

def symmetric_eigenvalues_jacobi(
    matrix: Sequence[Sequence[float]],
    max_sweeps: int = 100,
    tol: float = 1e-12,
) -> List[float]:
    """Pure-Python Jacobi eigenvalue solver for real symmetric matrices."""
    n = len(matrix)
    if n == 0:
        return []
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        if len(matrix[i]) != n:
            raise ValueError("Matrix must be square")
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


def vendi_vs2_and_dyadic_audit(
    kernel: Sequence[Sequence[float]],
    dyadic_sim_threshold: float = 0.88,
    psd_tol: float = -1e-9,
    min_vs2: float = 3.0,
) -> GateReport:
    """Audit a similarity kernel for PSD validity, zero-preserving VS_2, and dyadic clones."""
    n = len(kernel)
    if n == 0:
        return GateReport(
            verdict="REJECT",
            findings=(GateFinding("G78-EMPTY-KERNEL", "ERROR", 1, "Empty similarity matrix"),),
        )
    eigs = symmetric_eigenvalues_jacobi(kernel)
    lam_min = eigs[0]
    findings: List[GateFinding] = []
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
            if sij >= dyadic_sim_threshold:
                dyadic_clones.append((i, j, sij))
                findings.append(
                    GateFinding(
                        rule_id="G78-DYADIC-CLONE",
                        severity="ERROR",
                        line=1,
                        detail=f"Dyadic clone pair ({i}, {j}) with similarity {sij:.4f} >= {dyadic_sim_threshold}",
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
        metadata={"n": n, "trace": trace_k, "frob_sq": frob_sq, "eigenvalues": eigs},
    )


def compute_exact_vas2(kernel: Sequence[Sequence[float]]) -> List[float]:
    """Exact O(N^2) leave-one-out order-2 Vendi Attribution Score VAS_2(i)."""
    n = len(kernel)
    if n <= 1:
        return [0.0] * n
    tr_full = sum(float(kernel[i][i]) for i in range(n))
    frob_full = sum(float(kernel[i][j]) ** 2 for i in range(n) for j in range(n))
    vs2_full = (tr_full * tr_full) / frob_full
    vas: List[float] = []
    for i in range(n):
        row_sq = sum(float(kernel[i][j]) ** 2 for j in range(n))
        dii = float(kernel[i][i])
        tr_minus = tr_full - dii
        frob_minus = frob_full - 2.0 * row_sq + dii * dii
        vs2_minus = (tr_minus * tr_minus) / frob_minus if frob_minus > 0 else 0.0
        vas.append(vs2_full - vs2_minus)
    return vas


# ---------------------------------------------------------------------------
# 5. Pure-AST Zero-Call/Zero-Attr/Zero-Loop/Zero-FloorDiv 6-Ring Gate (bps)
#    Matches formal/ProofGateG78FlashProve14MatrixSoundness.lean bit-for-bit
# ---------------------------------------------------------------------------

def g78_flashprove_6ring_gate_bps(
    r1: int,
    r2: int,
    r3: int,
    r4: int,
    r5: int,
    r6: int,
) -> int:
    """Pure-AST 6-ring supermodular certification gate (bps) for G78 FlashProve-Next."""
    if (
        r1 is True or r1 is False
        or r2 is True or r2 is False
        or r3 is True or r3 is False
        or r4 is True or r4 is False
        or r5 is True or r5 is False
        or r6 is True or r6 is False
    ):
        return -31200
    if (
        r1 < 0 or r1 > 100
        or r2 < 0 or r2 > 100
        or r3 < 0 or r3 > 100
        or r4 < 0 or r4 > 100
        or r5 < 0 or r5 > 100
        or r6 < 0 or r6 > 100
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
