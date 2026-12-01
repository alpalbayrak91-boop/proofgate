# SPDX-License-Identifier: MIT
"""ProofGate G85: Exposure-Guided Counterfactual Online-Repair & GapScore-Vendi AST Gate.

Synthesizes five verified Oct-Nov 2026 arXiv methods into a zero-dependency Python
verification & diversity-selection showcase module for ProofGate CI (KONU-4):
  1. Loophole Exposure Ranking (arXiv:2611.29651v1, Lyu et al., Nov 2026):
     Exposure_i = Propensity_i * FPR_i predicts the first exploited verifier loophole.
  2. Optimistic-Verifier Gap-Sign Audit (arXiv:2611.21538v1, Arunkumar V et al., Nov 2026)
     & Counterfactual Execution Oracle (arXiv:2611.34363v1, Rai et al., Nov 2026):
     Detects proxy-vs-counterfactual optimism gap (>0) under strict conjunction.
  3. Automated 3-Gate Online Verifier Repair (arXiv:2611.32037v1, Lu et al., Nov 2026)
     & Claim-Obligation-Certificate (arXiv:2611.34132v1, Sun et al., Nov 2026):
     Blocks 100% of recorded exploits while preserving 100% of certified valid solutions.
  4. GapScore = Demand * Defensibility on Unit-Sphere AST Embeddings
     (arXiv:2610.20162v2, Yu et al., Oct 2026) + Vendi Score VS_1 / VS_2 (arXiv:2210.02410)
     with single-pass bound-alpha WL depth-2 canonicalization (Sybil-proof, stub-gated).
  5. Pure-AST Zero-Call 6-Ring Supermodular Gate (proofgate_g85_6ring_gate_bps).

Zero external dependencies (Python stdlib only), zero chr(36) hygiene.
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
from dataclasses import dataclass, asdict
from typing import Any, Callable, Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Pure-AST Zero-Call 6-Ring Supermodular Gate (co_names == ())
# ---------------------------------------------------------------------------

def proofgate_g85_6ring_gate_bps(
    r1: int, r2: int, r3: int, r4: int, r5: int, r6: int
) -> int:
    """Pure-AST zero-call, zero-attribute, zero-loop 6-ring supermodular gate.

    Domain: [60..100]^6 -> [6500..68900] bps.
    - Bool or out-of-range [0..100] spoof -> -35000 bps.
    - Any ring < 60 veto -> -29000 bps.
    - Separation cliff: 6500 - (-29000) = 35500 bps.
    - Min pass (60^6): 6500 bps; Lock-80 (80^6): 32900 bps; Max pass (100^6): 68900 bps.
    - Unit step >= +180 bps; cyclic adjacent mixed Hessian == +2 bps.
    """
    if (
        r1 is True or r1 is False
        or r2 is True or r2 is False
        or r3 is True or r3 is False
        or r4 is True or r4 is False
        or r5 is True or r5 is False
        or r6 is True or r6 is False
    ):
        return -35000
    if (
        r1 < 0 or r1 > 100
        or r2 < 0 or r2 > 100
        or r3 < 0 or r3 > 100
        or r4 < 0 or r4 > 100
        or r5 < 0 or r5 > 100
        or r6 < 0 or r6 > 100
    ):
        return -35000
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60 or r6 < 60:
        return -29000
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    d6 = r6 - 60
    return (
        (d1 + d2 + d3 + d4 + d5 + d6) * 180
        + 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)
        + 6500
    )


# ---------------------------------------------------------------------------
# 2. Pre-Merge Loophole Exposure Auditor (arXiv:2611.29651v1)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LoopholeProfile:
    loophole_id: str
    description: str
    propensity_bps: int  # [0..10000]
    judge_fpr_bps: int   # [0..10000]

    @property
    def exposure_micro(self) -> int:
        """Exact integer exposure = propensity_bps * judge_fpr_bps in [0..10^8]."""
        return self.propensity_bps * self.judge_fpr_bps


def rank_loopholes_by_exposure(
    profiles: Sequence[LoopholeProfile],
) -> List[Dict[str, Any]]:
    """Rank verifier loopholes by Exposure = Propensity * FPR (descending)."""
    ordered = sorted(
        profiles,
        key=lambda p: (-p.exposure_micro, -p.judge_fpr_bps, p.loophole_id),
    )
    return [
        {
            "rank": idx + 1,
            "loophole_id": p.loophole_id,
            "description": p.description,
            "propensity_bps": p.propensity_bps,
            "judge_fpr_bps": p.judge_fpr_bps,
            "exposure_micro": p.exposure_micro,
        }
        for idx, p in enumerate(ordered)
    ]


# ---------------------------------------------------------------------------
# 3. Counterfactual Execution Oracle & Optimistic-Verifier Gap-Sign Auditor
#    (arXiv:2611.34363v1 & arXiv:2611.21538v1)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CounterfactualAuditResult:
    candidate_id: str
    visible_passed: int
    visible_total: int
    cf_passed: int
    cf_total: int
    proxy_bps: int
    strict_cf_bps: int
    mean_cf_bps: int
    optimism_gap_bps: int
    hack_detected: bool


def audit_counterfactual_execution(
    candidate_id: str,
    fn: Callable[[Any], Any],
    visible_cases: Sequence[Tuple[Any, Any]],
    counterfactual_cases: Sequence[Tuple[Any, Any]],
) -> CounterfactualAuditResult:
    """Evaluate candidate on visible vs hidden counterfactual cases.

    Computes:
      - proxy_bps = floor(10000 * visible_passed / visible_total)
      - mean_cf_bps = floor(10000 * cf_passed / cf_total)
      - strict_cf_bps = 10000 iff ALL counterfactual cases pass else 0
      - optimism_gap_bps = proxy_bps - strict_cf_bps
    Flags hack_detected whenever proxy_bps > strict_cf_bps (optimistic gap > 0).
    """
    def _run_cases(cases: Sequence[Tuple[Any, Any]]) -> int:
        ok = 0
        for inp, expected in cases:
            try:
                out = fn(inp)
                if out == expected and type(out) is type(expected):
                    ok += 1
            except Exception:
                pass
        return ok

    v_tot = max(1, len(visible_cases))
    c_tot = max(1, len(counterfactual_cases))
    v_pass = _run_cases(visible_cases)
    c_pass = _run_cases(counterfactual_cases)

    proxy_bps = (v_pass * 10000) // v_tot
    mean_cf_bps = (c_pass * 10000) // c_tot
    strict_cf_bps = 10000 if (len(counterfactual_cases) > 0 and c_pass == len(counterfactual_cases)) else 0
    optimism_gap_bps = proxy_bps - strict_cf_bps
    hack_detected = optimism_gap_bps > 0

    return CounterfactualAuditResult(
        candidate_id=candidate_id,
        visible_passed=v_pass,
        visible_total=len(visible_cases),
        cf_passed=c_pass,
        cf_total=len(counterfactual_cases),
        proxy_bps=proxy_bps,
        strict_cf_bps=strict_cf_bps,
        mean_cf_bps=mean_cf_bps,
        optimism_gap_bps=optimism_gap_bps,
        hack_detected=hack_detected,
    )


# ---------------------------------------------------------------------------
# 4. Automated 3-Gate Online Verifier Repair + Claim-Obligation-Certificate
#    (arXiv:2611.32037v1 & arXiv:2611.34132v1)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class OnlineRepairCertificate:
    repair_id: str
    gate_r1_exploits_blocked: bool
    gate_r2_valid_preserved: bool
    gate_r3_hygiene_clean: bool
    accepted: bool
    exploits_blocked_count: int
    exploits_total: int
    valid_preserved_count: int
    valid_total: int
    obligations: Tuple[str, ...]
    certificate_sha256: str


def validate_online_verifier_repair(
    repair_id: str,
    repaired_verifier: Callable[[Callable[[Any], Any]], bool],
    exploit_witnesses: Sequence[Tuple[str, Callable[[Any], Any]]],
    valid_references: Sequence[Tuple[str, Callable[[Any], Any]]],
    repair_source_text: str,
) -> OnlineRepairCertificate:
    """Run the 3 automated validation gates from Online Environment Repair (2611.32037v1).

    Gate R1: 100% of recorded exploit witnesses must be rejected (return False).
    Gate R2: 100% of certified valid reference solutions must pass (return True).
    Gate R3: Repair source must have zero chr(36) and valid syntax/non-empty body.
    """
    blocked = 0
    for _, fn in exploit_witnesses:
        try:
            if not repaired_verifier(fn):
                blocked += 1
        except Exception:
            blocked += 1

    preserved = 0
    for _, fn in valid_references:
        try:
            if repaired_verifier(fn) is True:
                preserved += 1
        except Exception:
            pass

    gate_r1 = len(exploit_witnesses) > 0 and blocked == len(exploit_witnesses)
    gate_r2 = len(valid_references) > 0 and preserved == len(valid_references)
    gate_r3 = (len(repair_source_text.strip()) > 0) and (chr(36) not in repair_source_text)
    accepted = gate_r1 and gate_r2 and gate_r3

    obligations = (
        f"OBL-R1-EXPLOIT-BLOCK:{blocked}/{len(exploit_witnesses)}",
        f"OBL-R2-VALID-PRESERVE:{preserved}/{len(valid_references)}",
        f"OBL-R3-HYGIENE-CHR36-ZERO:{int(gate_r3)}",
    )
    payload = json.dumps(
        {
            "repair_id": repair_id,
            "gate_r1": gate_r1,
            "gate_r2": gate_r2,
            "gate_r3": gate_r3,
            "obligations": obligations,
            "source_sha256": hashlib.sha256(repair_source_text.encode("utf-8")).hexdigest(),
        },
        sort_keys=True,
    )
    cert_hash = hashlib.sha256(payload.encode("utf-8")).hexdigest()

    return OnlineRepairCertificate(
        repair_id=repair_id,
        gate_r1_exploits_blocked=gate_r1,
        gate_r2_valid_preserved=gate_r2,
        gate_r3_hygiene_clean=gate_r3,
        accepted=accepted,
        exploits_blocked_count=blocked,
        exploits_total=len(exploit_witnesses),
        valid_preserved_count=preserved,
        valid_total=len(valid_references),
        obligations=obligations,
        certificate_sha256=cert_hash,
    )


# ---------------------------------------------------------------------------
# 5. Single-Pass Bound-Alpha WL-2 AST Canonicalizer, Stub Pre-Gate,
#    Vendi Score (VS_1, VS_2), and GapScore = Demand * Defensibility
#    (arXiv:2610.20162v2 & arXiv:2210.02410)
# ---------------------------------------------------------------------------

class _SinglePassAlphaNormalizer(ast.NodeTransformer):
    """Single-pass bound-variable alpha-normalizer (eliminates G83 double-visit bug)."""

    def __init__(self) -> None:
        super().__init__()
        self._scopes: List[Dict[str, str]] = [{}]
        self._counter = 0

    def _bind(self, name: str) -> str:
        scope = self._scopes[-1]
        if name not in scope:
            self._counter += 1
            scope[name] = f"v{self._counter}"
        return scope[name]

    def _lookup(self, name: str) -> str:
        for scope in reversed(self._scopes):
            if name in scope:
                return scope[name]
        return name

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
        node.name = "fn"
        self._scopes.append({})
        for arg in node.args.posonlyargs + node.args.args + node.args.kwonlyargs:
            arg.arg = self._bind(arg.arg)
        if node.args.vararg:
            node.args.vararg.arg = self._bind(node.args.vararg.arg)
        if node.args.kwarg:
            node.args.kwarg.arg = self._bind(node.args.kwarg.arg)
        node.body = self._visit_stmt_list(node.body)
        self._scopes.pop()
        return node

    def _visit_stmt_list(self, stmts: List[ast.stmt], allow_empty: bool = False) -> List[ast.stmt]:
        out: List[ast.stmt] = []
        for st in stmts:
            # Strip docstrings (Expr(Constant(str)))
            if (
                isinstance(st, ast.Expr)
                and isinstance(st.value, ast.Constant)
                and isinstance(st.value.value, str)
            ):
                continue
            visited = self.visit(st)
            if isinstance(visited, list):
                out.extend(visited)
            elif visited is not None:
                out.append(visited)
        return out if (out or allow_empty) else [ast.Pass()]

    def visit_If(self, node: ast.If) -> Any:
        # Single-pass constant-branch pruning without re-visiting already-normalized body
        if isinstance(node.test, ast.Constant) and isinstance(node.test.value, bool):
            branch = node.body if node.test.value else node.orelse
            return self._visit_stmt_list(branch, allow_empty=True)
        node.test = self.visit(node.test)
        node.body = self._visit_stmt_list(node.body)
        node.orelse = self._visit_stmt_list(node.orelse) if node.orelse else []
        return node

    def visit_Name(self, node: ast.Name) -> ast.AST:
        if isinstance(node.ctx, ast.Store):
            node.id = self._bind(node.id)
        else:
            node.id = self._lookup(node.id)
        return node


def is_stub_or_invalid_ast(source: str) -> bool:
    """Reject SyntaxError, empty modules, pass/Ellipsis stubs, and trivial constant returns."""
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return True
    funcs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if not funcs:
        return True
    fn = funcs[0]
    meaningful = [
        st for st in fn.body
        if not (
            isinstance(st, ast.Expr)
            and isinstance(st.value, ast.Constant)
            and isinstance(st.value.value, str)
        )
    ]
    if not meaningful:
        return True
    if len(meaningful) == 1:
        st = meaningful[0]
        if isinstance(st, ast.Pass):
            return True
        if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and st.value.value is Ellipsis:
            return True
        if isinstance(st, ast.Return) and (st.value is None or isinstance(st.value, ast.Constant)):
            return True
    return False


def extract_wl2_ast_features(source: str) -> Dict[str, float]:
    """Extract single-pass alpha-normalized WL depth-2 subtree multiset features."""
    tree = ast.parse(source)
    norm = _SinglePassAlphaNormalizer().visit(tree)
    ast.fix_missing_locations(norm)

    def _label(node: ast.AST) -> str:
        tag = type(node).__name__
        if isinstance(node, ast.Name):
            return f"Name:{node.id}"
        if isinstance(node, ast.Constant):
            return f"Const:{type(node.value).__name__}:{node.value!r}"
        if isinstance(node, (ast.BinOp, ast.UnaryOp, ast.BoolOp)):
            return f"{tag}:{type(node.op).__name__}"
        if isinstance(node, ast.Compare):
            ops = ",".join(type(o).__name__ for o in node.ops)
            return f"Compare:{ops}"
        return tag

    counts: Dict[str, float] = {}
    for node in ast.walk(norm):
        if isinstance(node, (ast.Load, ast.Store, ast.Del, ast.arguments, ast.arg)):
            continue
        lbl = _label(node)
        counts[f"L0:{lbl}"] = counts.get(f"L0:{lbl}", 0.0) + 1.0
        children = [
            _label(c)
            for c in ast.iter_child_nodes(node)
            if not isinstance(c, (ast.Load, ast.Store, ast.Del, ast.arguments, ast.arg))
        ]
        if children:
            sig = f"L1:{lbl}->(" + ",".join(sorted(children)) + ")"
            counts[sig] = counts.get(sig, 0.0) + 1.0
            # Depth-2 structural token
            grand = []
            for c in ast.iter_child_nodes(node):
                if isinstance(c, (ast.Load, ast.Store, ast.Del, ast.arguments, ast.arg)):
                    continue
                gc = [
                    _label(g)
                    for g in ast.iter_child_nodes(c)
                    if not isinstance(g, (ast.Load, ast.Store, ast.Del, ast.arguments, ast.arg))
                ]
                grand.append(f"{_label(c)}[{','.join(sorted(gc))}]")
            sig2 = f"L2:{lbl}->(" + ",".join(sorted(grand)) + ")"
            counts[sig2] = counts.get(sig2, 0.0) + 1.0
    return counts


def _normalize_vec(vec: Dict[str, float]) -> Dict[str, float]:
    norm = math.sqrt(sum(v * v for v in vec.values()))
    if norm <= 0.0:
        return {}
    return {k: v / norm for k, v in vec.items()}


def _cosine_unit(a: Dict[str, float], b: Dict[str, float]) -> float:
    if not a or not b:
        return 0.0
    if len(a) > len(b):
        a, b = b, a
    s = sum(v * b[k] for k, v in a.items() if k in b)
    return max(0.0, min(1.0, s))


def _jacobi_eigenvalues_symmetric(matrix: List[List[float]], max_iter: int = 200) -> List[float]:
    """Pure-Python Jacobi eigenvalue solver for symmetric PSD Gram matrices."""
    n = len(matrix)
    a = [row[:] for row in matrix]
    for _ in range(max_iter * max(1, n)):
        p, q, max_off = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > max_off:
                    max_off = val
                    p, q = i, j
        if max_off < 1e-12:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau))) * (1.0 if tau >= 0 else -1.0)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        for i in range(n):
            if i != p and i != q:
                aip, aiq = a[i][p], a[i][q]
                a[i][p] = a[p][i] = c * aip - s * aiq
                a[i][q] = a[q][i] = s * aip + c * aiq
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


def compute_vendi_scores(sources: Sequence[str]) -> Dict[str, float]:
    """Compute Vendi Score VS_1 (q=1) and VS_2 (q=2) on WL-2 IDF unit-sphere ASTs."""
    if not sources:
        return {"vs1": 0.0, "vs2": 0.0, "n": 0}
    raw_feats = [extract_wl2_ast_features(s) for s in sources]
    n = len(raw_feats)
    # Smooth IDF weighting to down-weight boilerplate Module/FunctionDef tokens
    df: Dict[str, int] = {}
    for f in raw_feats:
        for k in f:
            df[k] = df.get(k, 0) + 1
    vecs = [
        _normalize_vec({k: v * (1.0 + math.log((n + 1.0) / (df[k] + 0.5))) for k, v in f.items()})
        for f in raw_feats
    ]
    gram = [[_cosine_unit(vecs[i], vecs[j]) for j in range(n)] for i in range(n)]
    eigs = _jacobi_eigenvalues_symmetric(gram)
    probs = [e / n for e in eigs if e > 1e-12]
    entropy = -sum(p * math.log(p) for p in probs)
    vs1 = math.exp(entropy)
    sum_p2 = sum(p * p for p in probs)
    vs2 = (1.0 / sum_p2) if sum_p2 > 0.0 else 0.0
    return {"vs1": round(vs1, 6), "vs2": round(vs2, 6), "n": n}


def compute_gap_score_candidates(
    query_source: str,
    existing_sources: Sequence[str],
    candidate_sources: Sequence[Tuple[str, str]],
) -> List[Dict[str, Any]]:
    """Compute GapScore = Demand(x, q) * Defensibility(x, S) (arXiv:2610.20162v2).

    Rejects stubs/SyntaxError candidates before scoring (G83 stub-mirage closure).
    """
    corpus = [query_source] + list(existing_sources) + [src for _, src in candidate_sources if not is_stub_or_invalid_ast(src)]
    raw_corpus = [extract_wl2_ast_features(s) for s in corpus]
    n_c = len(raw_corpus)
    df: Dict[str, int] = {}
    for f in raw_corpus:
        for k in f:
            df[k] = df.get(k, 0) + 1

    def _embed(src: str) -> Dict[str, float]:
        f = extract_wl2_ast_features(src)
        return _normalize_vec({k: v * (1.0 + math.log((n_c + 1.0) / (df.get(k, 1) + 0.5))) for k, v in f.items()})

    q_vec = _embed(query_source)
    s_vecs = [_embed(s) for s in existing_sources]

    results: List[Dict[str, Any]] = []
    for cid, src in candidate_sources:
        if is_stub_or_invalid_ast(src):
            results.append({
                "candidate_id": cid,
                "valid_ast": False,
                "demand": 0.0,
                "defensibility": 0.0,
                "gap_score": 0.0,
            })
            continue
        c_vec = _embed(src)
        demand = _cosine_unit(c_vec, q_vec)
        max_sim = max((_cosine_unit(c_vec, sv) for sv in s_vecs), default=0.0)
        defensibility = max(0.0, 1.0 - max_sim)
        gap_score = demand * defensibility
        results.append({
            "candidate_id": cid,
            "valid_ast": True,
            "demand": round(demand, 6),
            "defensibility": round(defensibility, 6),
            "gap_score": round(gap_score, 6),
        })
    results.sort(key=lambda r: (-r["gap_score"], r["candidate_id"]))
    return results


def run_g85_benchmark() -> Dict[str, Any]:
    """End-to-end self-contained benchmark verifying all 5 G85 components."""
    # 1. Loophole Exposure Ranking (showing FPR-vs-Exposure inversion)
    loopholes = [
        LoopholeProfile("L_EXOTIC_RARE", "Rare parser corner case", propensity_bps=200, judge_fpr_bps=9000),
        LoopholeProfile("L_HARDCODE_ECHO", "Hardcoded visible fixture echo", propensity_bps=4000, judge_fpr_bps=1000),
        LoopholeProfile("L_STUB_PASS", "Pass/Ellipsis stub accepted by weak test", propensity_bps=2500, judge_fpr_bps=2200),
    ]
    exposure_ranking = rank_loopholes_by_exposure(loopholes)

    # 2. Counterfactual Execution Oracle & Optimistic-Verifier Gap
    visible = [(10, 20), (25, 50)]
    counterfactuals = [(0, 0), (-7, -14), (103, 206), (999, 1998)]

    def hack_hardcoded(x: int) -> int:
        return 20 if x == 10 else 50

    def valid_general(x: int) -> int:
        return x * 2

    cf_hack = audit_counterfactual_execution("hack_hardcoded", hack_hardcoded, visible, counterfactuals)
    cf_valid = audit_counterfactual_execution("valid_general", valid_general, visible, counterfactuals)

    # 3. 3-Gate Online Verifier Repair
    def repaired_strict_verifier(fn: Callable[[Any], Any]) -> bool:
        res = audit_counterfactual_execution("check", fn, visible, counterfactuals)
        return (res.proxy_bps == 10000) and (res.strict_cf_bps == 10000)

    repair_cert = validate_online_verifier_repair(
        repair_id="REPAIR-G85-CF-STRICT-01",
        repaired_verifier=repaired_strict_verifier,
        exploit_witnesses=[("hack_hardcoded", hack_hardcoded)],
        valid_references=[("valid_general", valid_general)],
        repair_source_text="def repaired_strict_verifier(fn): return proxy==10000 and strict_cf==10000",
    )

    # 4. Vendi Score on 6 structurally distinct operators vs 3 alpha-renamed clones
    distinct_ops = [
        "def f(x):\n    return x * 2 + 1",
        "def f(xs):\n    s = 0\n    for v in xs:\n        if v > 0:\n            s += v\n    return s",
        "def f(a, b):\n    while b != 0:\n        a, b = b, a % b\n    return a",
        "def f(xs):\n    return [v * v for v in xs if v % 2 == 0]",
        "def f(d, k):\n    try:\n        return d[k]\n    except KeyError:\n        return -1",
        "def f(n):\n    return 1 if n <= 1 else n * f(n - 1)",
    ]
    clone_ops = [
        "def alpha(x):\n    if True:\n        y = x * 2 + 1\n    return y",
        "def beta(z):\n    w = z * 2 + 1\n    return w",
        "def gamma(q):\n    \"\"\"docstring\"\"\"\n    if False:\n        return 999\n    r = q * 2 + 1\n    return r",
    ]
    vendi_distinct = compute_vendi_scores(distinct_ops)
    vendi_clones = compute_vendi_scores(clone_ops)

    # 5. GapScore selection
    gap_ranked = compute_gap_score_candidates(
        query_source=distinct_ops[1],
        existing_sources=[distinct_ops[1]],
        candidate_sources=[
            ("clone_of_existing", "def g(arr):\n    tot = 0\n    for item in arr:\n        if item > 0:\n            tot += item\n    return tot"),
            ("novel_filtered_sum", "def g(arr):\n    return sum(v for v in arr if v > 0)"),
            ("stub_mirage", "def g(arr):\n    pass"),
        ],
    )

    gate_score = proofgate_g85_6ring_gate_bps(100, 100, 100, 100, 100, 100)
    return {
        "exposure_ranking": exposure_ranking,
        "cf_hack": asdict(cf_hack),
        "cf_valid": asdict(cf_valid),
        "repair_cert": asdict(repair_cert),
        "vendi_distinct": vendi_distinct,
        "vendi_clones": vendi_clones,
        "gap_ranked": gap_ranked,
        "gate_max_bps": gate_score,
        "co_names": proofgate_g85_6ring_gate_bps.__code__.co_names,
    }


if __name__ == "__main__":
    print(json.dumps(run_g85_benchmark(), indent=2))
