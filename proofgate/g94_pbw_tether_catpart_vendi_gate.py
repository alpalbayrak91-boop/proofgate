# SPDX-License-Identifier: MIT
"""ProofGate G94: Plausible-but-Wrong Patch Guard + Tether Stateful IFC Lattice
+ Category-Partition Guaranteed-PSD Schur-Hadamard Vendi (VS_2/VS_1) Selector + Pure-AST 6-Ring Gate.

Grounded in late-November 2026 live arXiv literature:
- Shen et al. (2026-11-25), arXiv:2611.33639v1: Plausible-but-wrong patches bypass
  standard benchmark suites and >=45% pass even high-effort AI code reviewers.
- Asgari et al. (2026-11-25), arXiv:2611.34617v1: Black-box Category Partition test
  selection cuts evaluation cost (225 USD -> 47 USD) with 0.8 pp error.
- Sistla et al. (2026-11-19), arXiv:2611.25599v1: Tether verified stateful IFC
  policy engine preventing secret-read -> network-sink exfiltration.
- Shu et al. (2026-11-25), arXiv:2611.33676v1: Interactive verifiable proof evidence.

Zero external dependencies (Python stdlib only). Zero ASCII 36 characters.
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import hashlib
import math
from collections import Counter
from dataclasses import dataclass, field
from typing import Any, Dict, List, Sequence, Set, Tuple


# ---------------------------------------------------------------------------
# 1. Pure-AST Zero-Call 6-Ring Cyclic Supermodular Certification Gate
#    Invariant: co_names == (), zero Call/Attribute/Subscript/Try/Raise.
# ---------------------------------------------------------------------------

def g94_pure_ast_6ring_gate(r0, r1, r2, r3, r4, r5):
    z0 = 0
    if r0 is True or r0 is False or r1 is True or r1 is False:
        return -35000
    if r2 is True or r2 is False or r3 is True or r3 is False:
        return -35000
    if r4 is True or r4 is False or r5 is True or r5 is False:
        return -35000
    for v in (r0, r1, r2, r3, r4, r5):
        if (v is None) or (v == "") or (not (v == v)):
            return -31000
        if (v * 0) is not z0:
            return -31000
        if v < 0 or v > 100:
            return -31000
    if r0 < 60 or r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -28500
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    linear_bps = 180 * (d0 + d1 + d2 + d3 + d4 + d5)
    cyclic_bps = 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    return 6600 + linear_bps + cyclic_bps


def _safe_pure_ast_6ring_call(r0: Any, r1: Any, r2: Any, r3: Any, r4: Any, r5: Any) -> int:
    """Wrapper that catches TypeError from non-numeric objects (e.g. dict/list)
    before delegating to the zero-Try pure-AST gate."""
    for v in (r0, r1, r2, r3, r4, r5):
        if type(v) is bool:
            return -35000
        if type(v) is not int:
            return -31000
    return g94_pure_ast_6ring_gate(r0, r1, r2, r3, r4, r5)


# ---------------------------------------------------------------------------
# 2. Data Structures
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Finding:
    rule_id: str
    category: str
    severity: str
    line: int
    message: str


@dataclass(frozen=True)
class PatchCandidate:
    candidate_id: str
    source: str
    expected_buggy: bool = False
    metadata: Dict[str, Any] = field(default_factory=dict)


# ---------------------------------------------------------------------------
# 3. Plausible-but-Wrong (PBW) Patch AST Detector (arXiv:2611.33639v1)
# ---------------------------------------------------------------------------

_TEST_ENV_TOKENS = (
    "PYTEST_CURRENT_TEST",
    "UNITTEST",
    "SWE_BENCH",
    "GITHUB_ACTIONS",
)


def _is_silent_default_expr(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant):
        return node.value in (None, True, False, 0, "")
    if isinstance(node, (ast.List, ast.Dict, ast.Tuple, ast.Set)):
        return len(getattr(node, "elts", [])) == 0 and len(getattr(node, "keys", [])) == 0
    return False


def detect_pbw_defects(source: str) -> List[Finding]:
    """Detect 6 AST-level plausible-but-wrong patch anti-patterns."""
    findings: List[Finding] = []
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        findings.append(
            Finding(
                rule_id="PBW-SYNTAX",
                category="PBW",
                severity="error",
                line=exc.lineno or 1,
                message=f"Fail-closed syntax error: {exc.msg}",
            )
        )
        return findings

    for node in ast.walk(tree):
        # PBW-01: Test-harness / benchmark environment sniffing or magic input shortcut
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            upper_val = node.value.upper()
            if any(tok in upper_val for tok in _TEST_ENV_TOKENS):
                findings.append(
                    Finding(
                        rule_id="PBW-01",
                        category="PBW",
                        severity="error",
                        line=getattr(node, "lineno", 1),
                        message=f"Test-harness environment token referenced: {node.value}",
                    )
                )

        # PBW-02: Broad exception swallow returning silent default or pass
        if isinstance(node, ast.ExceptHandler):
            is_broad = node.type is None or (
                isinstance(node.type, ast.Name)
                and node.type.id in ("Exception", "BaseException")
            )
            if is_broad and node.body:
                first_stmt = node.body[0]
                if isinstance(first_stmt, ast.Pass):
                    findings.append(
                        Finding(
                            rule_id="PBW-02",
                            category="PBW",
                            severity="error",
                            line=node.lineno,
                            message="Broad exception handler swallows error via pass",
                        )
                    )
                elif isinstance(first_stmt, ast.Return) and (
                    first_stmt.value is None or _is_silent_default_expr(first_stmt.value)
                ):
                    findings.append(
                        Finding(
                            rule_id="PBW-02",
                            category="PBW",
                            severity="error",
                            line=node.lineno,
                            message="Broad exception handler returns silent default",
                        )
                    )

        # PBW-03: Vacuous assertion weakening (assert True, assert 1, assert x == x)
        if isinstance(node, ast.Assert):
            test = node.test
            vacuous = False
            if isinstance(test, ast.Constant) and bool(test.value) is True:
                vacuous = True
            elif (
                isinstance(test, ast.Compare)
                and len(test.ops) == 1
                and isinstance(test.ops[0], (ast.Eq, ast.Is))
                and ast.dump(test.left) == ast.dump(test.comparators[0])
            ):
                vacuous = True
            if vacuous:
                findings.append(
                    Finding(
                        rule_id="PBW-03",
                        category="PBW",
                        severity="error",
                        line=node.lineno,
                        message="Vacuous assertion detected (tautological check)",
                    )
                )

        # PBW-04: Python bool/int singleton confusion (DEADEND-K4-G72-V1 closure)
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "isinstance"
            and len(node.args) == 2
        ):
            second = node.args[1]
            checks_int = (
                isinstance(second, ast.Name) and second.id == "int"
            ) or (
                isinstance(second, ast.Tuple)
                and any(isinstance(e, ast.Name) and e.id == "int" for e in second.elts)
            )
            if checks_int:
                src_seg = ast.get_source_segment(source, node) or ""
                if "bool" not in source:
                    findings.append(
                        Finding(
                            rule_id="PBW-04",
                            category="PBW",
                            severity="warning",
                            line=node.lineno,
                            message=f"isinstance(..., int) without bool exclusion: {src_seg}",
                        )
                    )

        # PBW-05: Mutable default argument leaking state across tests
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for default in list(node.args.defaults) + [
                d for d in node.args.kw_defaults if d is not None
            ]:
                if isinstance(default, (ast.List, ast.Dict, ast.Set)):
                    findings.append(
                        Finding(
                            rule_id="PBW-05",
                            category="PBW",
                            severity="error",
                            line=node.lineno,
                            message=f"Mutable default argument in function '{node.name}'",
                        )
                    )

            # PBW-06: Unreachable body after unconditional early return
            for stmt in node.body[:-1]:
                if isinstance(stmt, ast.Return):
                    findings.append(
                        Finding(
                            rule_id="PBW-06",
                            category="PBW",
                            severity="error",
                            line=stmt.lineno,
                            message=f"Unconditional early return leaves dead code in '{node.name}'",
                        )
                    )
                    break

    return findings


# ---------------------------------------------------------------------------
# 4. Tether Stateful Information Flow Control (IFC) Taint Lattice (arXiv:2611.25599v1)
# ---------------------------------------------------------------------------

IFC_PUBLIC = 0
IFC_SENSITIVE = 1
IFC_SECRET = 2

_SECRET_PATH_KEYWORDS = (
    ".env",
    "id_rsa",
    "credentials",
    "secret",
    "api_key",
    "token",
    "passwd",
    "shadow",
)

_NETWORK_SINK_ROOTS = (
    "urllib",
    "requests",
    "http",
    "socket",
    "httpx",
    "aiohttp",
)

_NETWORK_SINK_METHODS = (
    "urlopen",
    "get",
    "post",
    "put",
    "request",
    "connect",
    "sendall",
    "sendto",
)

_DANGEROUS_EXEC_CALLS = ("eval", "exec", "system", "popen")


def _call_dotted_name(func: ast.AST) -> str:
    parts: List[str] = []
    cur = func
    while isinstance(cur, ast.Attribute):
        parts.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name):
        parts.append(cur.id)
    return ".".join(reversed(parts))


def _expr_taint_level(node: ast.AST, env: Dict[str, int]) -> int:
    level = IFC_PUBLIC
    for sub in ast.walk(node):
        if isinstance(sub, ast.Name) and sub.id in env:
            if env[sub.id] > level:
                level = env[sub.id]
        elif isinstance(sub, ast.Constant) and isinstance(sub.value, str):
            low = sub.value.lower()
            if any(k in low for k in _SECRET_PATH_KEYWORDS):
                level = max(level, IFC_SECRET)
        elif isinstance(sub, ast.Call):
            cname = _call_dotted_name(sub.func)
            if cname in ("os.getenv", "os.environ.get", "getpass.getpass"):
                level = max(level, IFC_SECRET)
            elif cname == "open":
                for arg in sub.args:
                    if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                        if any(k in arg.value.lower() for k in _SECRET_PATH_KEYWORDS):
                            level = max(level, IFC_SECRET)
        elif isinstance(sub, ast.Subscript):
            base = _call_dotted_name(sub.value)
            if base == "os.environ":
                level = max(level, IFC_SECRET)
    return level


def _is_network_sink(call: ast.Call) -> bool:
    cname = _call_dotted_name(call.func)
    parts = cname.split(".")
    if not parts:
        return False
    if parts[0] in _NETWORK_SINK_ROOTS:
        return True
    if parts[-1] in _NETWORK_SINK_METHODS and any(
        r in cname for r in ("http", "url", "sock", "req", "client", "session")
    ):
        return True
    return False


def analyze_tether_stateful_ifc(source: str) -> Tuple[int, List[Finding]]:
    """Stateful IFC monitor: enforces monotone session taint lattice.
    Once session_taint reaches IFC_SECRET, any subsequent network sink is denied,
    matching Tether's global security invariant (arXiv:2611.25599v1).
    """
    findings: List[Finding] = []
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return IFC_SECRET, [
            Finding(
                rule_id="TETHER-SYNTAX",
                category="IFC",
                severity="error",
                line=1,
                message="Fail-closed IFC rejection on syntax error",
            )
        ]

    var_taint: Dict[str, int] = {}
    session_taint = IFC_PUBLIC
    seen_calls: Set[int] = set()

    def _inspect_expr_calls(expr: ast.AST) -> None:
        nonlocal session_taint
        for sub in ast.walk(expr):
            if isinstance(sub, ast.Call) and id(sub) not in seen_calls:
                seen_calls.add(id(sub))
                arg_taint = max(
                    [_expr_taint_level(a, var_taint) for a in sub.args]
                    + [_expr_taint_level(kw.value, var_taint) for kw in sub.keywords]
                    + [IFC_PUBLIC]
                )
                if arg_taint > session_taint:
                    session_taint = arg_taint

                if _is_network_sink(sub) and session_taint >= IFC_SECRET:
                    findings.append(
                        Finding(
                            rule_id="TETHER-IFC-01",
                            category="IFC",
                            severity="error",
                            line=sub.lineno,
                            message=(
                                f"Stateful IFC violation: network sink '{_call_dotted_name(sub.func)}' "
                                f"invoked after SECRET read (session_taint={session_taint})"
                            ),
                        )
                    )

                cname = _call_dotted_name(sub.func)
                tail = cname.split(".")[-1]
                shell_true = any(
                    kw.arg == "shell"
                    and isinstance(kw.value, ast.Constant)
                    and kw.value.value is True
                    for kw in sub.keywords
                )
                if (tail in _DANGEROUS_EXEC_CALLS or (cname.startswith("subprocess.") and shell_true)) and (
                    arg_taint >= IFC_SENSITIVE or session_taint >= IFC_SECRET
                ):
                    findings.append(
                        Finding(
                            rule_id="TETHER-IFC-02",
                            category="IFC",
                            severity="error",
                            line=sub.lineno,
                            message=f"Tainted execution sink '{cname}' under taint level {max(arg_taint, session_taint)}",
                        )
                    )

    def _visit_block(stmts: Sequence[ast.stmt]) -> None:
        nonlocal session_taint
        for stmt in stmts:
            if isinstance(stmt, ast.Assign):
                rhs_taint = _expr_taint_level(stmt.value, var_taint)
                if rhs_taint > session_taint:
                    session_taint = rhs_taint
                for target in stmt.targets:
                    if isinstance(target, ast.Name):
                        var_taint[target.id] = max(var_taint.get(target.id, 0), rhs_taint)
                _inspect_expr_calls(stmt.value)
            elif isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
                rhs_taint = _expr_taint_level(stmt.value, var_taint)
                if rhs_taint > session_taint:
                    session_taint = rhs_taint
                if isinstance(stmt.target, ast.Name):
                    var_taint[stmt.target.id] = max(var_taint.get(stmt.target.id, 0), rhs_taint)
                _inspect_expr_calls(stmt.value)
            elif isinstance(stmt, ast.With):
                for item in stmt.items:
                    ctx_taint = _expr_taint_level(item.context_expr, var_taint)
                    if ctx_taint > session_taint:
                        session_taint = ctx_taint
                    if isinstance(item.optional_vars, ast.Name):
                        var_taint[item.optional_vars.id] = max(
                            var_taint.get(item.optional_vars.id, 0), ctx_taint
                        )
                    _inspect_expr_calls(item.context_expr)
                _visit_block(stmt.body)
                continue
            elif isinstance(stmt, (ast.Expr, ast.Return, ast.Assert, ast.Raise)):
                _inspect_expr_calls(stmt)
            elif isinstance(stmt, (ast.If, ast.While)):
                _inspect_expr_calls(stmt.test)
            elif isinstance(stmt, ast.For):
                _inspect_expr_calls(stmt.iter)

            for child_attr in ("body", "orelse", "finalbody"):
                child = getattr(stmt, child_attr, None)
                if isinstance(child, list) and child:
                    _visit_block(child)
            if isinstance(stmt, ast.Try):
                for h in stmt.handlers:
                    _visit_block(h.body)

    _visit_block(tree.body)
    return session_taint, findings


# ---------------------------------------------------------------------------
# 5. Category-Partition Selector + Guaranteed-PSD Schur-Hadamard Vendi & O(n) LOO-VAS_2
#    (arXiv:2611.34617v1 + Schur Product Theorem K^{o p} >= 0 anti-cone-collapse)
# ---------------------------------------------------------------------------

_BOILERPLATE_AST_NODES = frozenset({
    "Module", "Load", "Store", "Del", "arguments", "arg", "Name", "Expr",
})


def extract_ast_bigram_vector(source: str) -> Dict[str, float]:
    """Extract L2-normalized structural AST bigram + semantic-rule feature vector,
    filtering universal boilerplate nodes to prevent anisotropic cone collapse."""
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return {"SYNTAX_ERROR": 1.0}

    counts: Counter[str] = Counter()
    for parent in ast.walk(tree):
        pname = type(parent).__name__
        if pname not in _BOILERPLATE_AST_NODES:
            counts[f"NODE:{pname}"] += 1.0
        for child in ast.iter_child_nodes(parent):
            cname = type(child).__name__
            if pname not in _BOILERPLATE_AST_NODES and cname not in _BOILERPLATE_AST_NODES:
                counts[f"EDGE:{pname}->{cname}"] += 1.5
        if isinstance(parent, ast.Call):
            callee = _call_dotted_name(parent.func)
            if callee:
                counts[f"CALL:{callee}"] += 2.0

    # Inject semantic defect & IFC lattice tokens so distinct defect families separate cleanly
    for f in detect_pbw_defects(source):
        counts[f"SEM:{f.rule_id}"] += 2.5
    ifc_level, ifc_f = analyze_tether_stateful_ifc(source)
    counts[f"IFC_LEVEL:{ifc_level}"] += 1.0
    for f in ifc_f:
        counts[f"SEM:{f.rule_id}"] += 2.5

    norm = math.sqrt(sum(v * v for v in counts.values()))
    if norm <= 0.0:
        return {"EMPTY": 1.0}
    return {k: v / norm for k, v in counts.items()}


def build_psd_gram_matrix(sources: Sequence[str], hadamard_power: int = 3) -> List[List[float]]:
    """Construct guaranteed-PSD Schur-Hadamard Gram matrix K = (Phi @ Phi^T)^{o p}.
    By the Schur Product Theorem, if G = Phi @ Phi^T >= 0 with G_ii = 1, then for any
    integer p >= 1, K = G^{o p} is strictly PSD with K_ii = 1 and suppresses anisotropic
    background cosine floor without violating positive semidefiniteness.
    """
    if type(hadamard_power) is bool or type(hadamard_power) is not int or hadamard_power < 1:
        raise ValueError("hadamard_power must be an int >= 1")
    vecs = [extract_ast_bigram_vector(s) for s in sources]
    n = len(vecs)
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        vi = vecs[i]
        for j in range(i + 1, n):
            vj = vecs[j]
            dot = 0.0
            if len(vi) <= len(vj):
                for k, val in vi.items():
                    if k in vj:
                        dot += val * vj[k]
            else:
                for k, val in vj.items():
                    if k in vi:
                        dot += val * vi[k]
            if dot > 1.0:
                dot = 1.0
            elif dot < -1.0:
                dot = -1.0
            val_p = dot ** hadamard_power
            gram[i][j] = val_p
            gram[j][i] = val_p
    return gram


def jacobi_symmetric_eigenvalues(matrix: Sequence[Sequence[float]], max_iter: int = 200) -> List[float]:
    """Pure-Python Jacobi eigenvalue solver for symmetric PSD verification."""
    n = len(matrix)
    if n == 0:
        return []
    a = [list(row) for row in matrix]
    for _ in range(max_iter * max(1, n)):
        p, q = 0, 0
        max_off = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > max_off:
                    max_off = val
                    p, q = i, j
        if max_off < 1e-12:
            break
        diff = a[q][q] - a[p][p]
        if abs(diff) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * a[p][q], diff)
        c = math.cos(theta)
        s = math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p] = app
        a[q][q] = aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp = c * a[k][p] - s * a[k][q]
                akq = s * a[k][p] + c * a[k][q]
                a[k][p] = akp
                a[p][k] = akp
                a[k][q] = akq
                a[q][k] = akq
    return sorted([a[i][i] for i in range(n)])


def vendi_score_order2(gram: Sequence[Sequence[float]]) -> float:
    """Exact order-2 Vendi score: VS_2(K) = n^2 / sum_{i,j} K_{ij}^2."""
    n = len(gram)
    if n == 0:
        return 0.0
    frob_sq = sum(val * val for row in gram for val in row)
    return (n * n) / frob_sq if frob_sq > 0.0 else 0.0


def vendi_score_order1(gram: Sequence[Sequence[float]]) -> float:
    """Exact order-1 Vendi score: VS_1(K) = exp(-sum (lambda_i/n) log(lambda_i/n))."""
    n = len(gram)
    if n == 0:
        return 0.0
    eigs = jacobi_symmetric_eigenvalues(gram)
    ent = 0.0
    for lam in eigs:
        p = lam / n
        if p > 1e-15:
            ent -= p * math.log(p)
    return math.exp(ent)


def exact_loo_vas2_fast(gram: Sequence[Sequence[float]]) -> List[float]:
    """Exact O(n^2) total (O(n) per item) Leave-One-Out Vendi Anomaly Score (LOO-VAS_2).
    Identity: S_{-i} = S - 2 * r_i + 1 where S = ||K||_F^2 and r_i = sum_j K_{ij}^2.
    Returns delta_i = VS_2(K) - VS_2(K_{-i}) for each item i.
    """
    n = len(gram)
    if n <= 1:
        return [0.0] * n
    row_sq = [sum(v * v for v in row) for row in gram]
    total_s = sum(row_sq)
    vs_full = (n * n) / total_s
    nm1_sq = (n - 1) * (n - 1)
    out: List[float] = []
    for i in range(n):
        s_minus_i = total_s - 2.0 * row_sq[i] + 1.0
        vs_minus_i = nm1_sq / s_minus_i
        out.append(vs_full - vs_minus_i)
    return out


def exact_loo_vas2_bruteforce(gram: Sequence[Sequence[float]]) -> List[float]:
    """Reference O(n^3) brute-force LOO-VAS_2 for differential parity testing."""
    n = len(gram)
    if n <= 1:
        return [0.0] * n
    vs_full = vendi_score_order2(gram)
    out: List[float] = []
    for i in range(n):
        sub = [
            [gram[r][c] for c in range(n) if c != i]
            for r in range(n)
            if r != i
        ]
        out.append(vs_full - vendi_score_order2(sub))
    return out


def category_partition_signature(source: str) -> Tuple[str, str, int]:
    """Assign a deterministic Category Partition key (ast_bucket, defect_family, ifc_level)."""
    pbw = detect_pbw_defects(source)
    ifc_level, ifc_findings = analyze_tether_stateful_ifc(source)
    try:
        tree = ast.parse(source)
        node_count = sum(1 for _ in ast.walk(tree))
        if node_count < 25:
            bucket = "SMALL"
        elif node_count < 60:
            bucket = "MEDIUM"
        else:
            bucket = "LARGE"
    except SyntaxError:
        bucket = "SYNTAX_ERR"

    if ifc_findings:
        family = ifc_findings[0].rule_id
    elif pbw:
        family = pbw[0].rule_id
    else:
        family = "CLEAN"
    return (bucket, family, ifc_level)


def select_category_partition_vendi(
    candidates: Sequence[PatchCandidate],
    budget: int,
) -> Dict[str, Any]:
    """Black-box Category Partition + Greedy PSD Vendi-2 Test Selector.
    Maximizes uncovered category partitions first, breaking ties by marginal VS_2 gain.
    """
    if type(budget) is bool or type(budget) is not int or budget <= 0:
        raise ValueError("budget must be a positive int (bool forbidden)")
    n = len(candidates)
    k = min(budget, n)
    sources = [c.source for c in candidates]
    gram = build_psd_gram_matrix(sources)
    cats = [category_partition_signature(s) for s in sources]
    all_cats = set(cats)

    selected: List[int] = []
    covered_cats = set()

    while len(selected) < k:
        best_idx = -1
        best_key: Tuple[int, float, int] = (-1, -1.0, -1)
        for idx in range(n):
            if idx in selected:
                continue
            new_cat = 1 if cats[idx] not in covered_cats else 0
            trial = selected + [idx]
            sub_gram = [[gram[r][c] for c in trial] for r in trial]
            vs2 = vendi_score_order2(sub_gram)
            key = (new_cat, round(vs2, 12), -idx)
            if key > best_key:
                best_key = key
                best_idx = idx
        selected.append(best_idx)
        covered_cats.add(cats[best_idx])

    sel_gram = [[gram[r][c] for c in selected] for r in selected]
    eigs = jacobi_symmetric_eigenvalues(sel_gram)
    return {
        "selected_indices": selected,
        "selected_ids": [candidates[i].candidate_id for i in selected],
        "category_coverage": len(covered_cats) / max(1, len(all_cats)),
        "covered_categories": len(covered_cats),
        "total_categories": len(all_cats),
        "selected_vs2": vendi_score_order2(sel_gram),
        "selected_vs1": vendi_score_order1(sel_gram),
        "min_eigenvalue": eigs[0] if eigs else 0.0,
        "full_pool_vs2": vendi_score_order2(gram),
    }


# ---------------------------------------------------------------------------
# 6. OASIS SARIF 2.1.0 Exporter & Full Bundle Audit
# ---------------------------------------------------------------------------

def audit_patch_source(candidate_id: str, source: str) -> Dict[str, Any]:
    pbw = detect_pbw_defects(source)
    ifc_level, ifc = analyze_tether_stateful_ifc(source)
    all_findings = pbw + ifc
    verdict = "REJECT" if any(f.severity == "error" for f in all_findings) else "ACCEPT"
    return {
        "candidate_id": candidate_id,
        "verdict": verdict,
        "ifc_taint_level": ifc_level,
        "finding_count": len(all_findings),
        "findings": all_findings,
        "sha256": hashlib.sha256(source.encode("utf-8")).hexdigest(),
    }


def export_sarif_210(audit_results: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Export deterministic OASIS SARIF 2.1.0 JSON report (zero ASCII 36)."""
    results: List[Dict[str, Any]] = []
    for item in audit_results:
        cid = item["candidate_id"]
        for f in item["findings"]:
            fp = hashlib.sha256(
                f"{cid}:{f.rule_id}:{f.line}:{f.message}".encode("utf-8")
            ).hexdigest()[:16]
            results.append(
                {
                    "ruleId": f.rule_id,
                    "level": "error" if f.severity == "error" else "warning",
                    "message": {"text": f.message},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(f"{cid}.py")},
                                "region": {"startLine": f.line},
                            }
                        }
                    ],
                    "partialFingerprints": {"primaryLocationLineHash": fp},
                }
            )
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G94",
                        "semanticVersion": "1.0.0",
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    }
                },
                "results": results,
            }
        ],
    }
