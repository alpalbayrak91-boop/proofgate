# SPDX-License-Identifier: MIT
"""Core AST, Interval, Vendi/Rank-1 LOO VAS_2 & Fleet Engine for ProofGate Harness-RPC-Durable v2.1."""
from __future__ import annotations

import ast
from collections import Counter
import hashlib
import json
import math
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from .muhur_rfc6962 import MerkleTree

WILSON_Z_95: float = 1.959963984540054
CLOUDRUN_MAX_BODY_BYTES: int = 1_048_576
MAX_CODE_BYTES_V3: int = 16_384
SERVER_FLOOR_WILSON_LCB_BPS: int = 7000
SERVER_FLOOR_DUAL_VENDI: float = 3.0
SERVER_FLOOR_LOO_LOG_VAS2: float = 0.005
HARNESS_COMPARTMENTS: Tuple[str, ...] = (
    "M1_ContextState",
    "M2_AgentControl",
    "M3_ActionInterfaces",
    "M4_VerificationRecovery",
)
ALLOWED_CALL_NAMES: Set[str] = {"max", "min", "abs"}

SECURITY_HEADERS_V2: Dict[str, str] = {
    "X-Content-Type-Options": "nosniff",
    "Cache-Control": "no-store",
    "Content-Security-Policy": "default-src 'none'; frame-ancestors 'none'",
    "Referrer-Policy": "no-referrer",
}


def assert_kural3_zero_chr36_hrd2(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: ASCII-36 detected")


def jcs_canonical_bytes(obj: Any) -> bytes:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_zero_chr36_hrd2(raw)
    return raw.encode("utf-8")


def jcs_sha256_hex(obj: Any) -> str:
    return hashlib.sha256(jcs_canonical_bytes(obj)).hexdigest()


def _strict_exact_nonneg_int(val: Any) -> Optional[int]:
    return val if (type(val) is int and val >= 0) else None


def _strict_exact_bool(val: Any) -> Optional[bool]:
    return val if (val is True or val is False) else None


def _strict_finite_nonneg_float(val: Any) -> Optional[float]:
    if type(val) in (int, float):
        f = float(val)
        if math.isfinite(f) and f >= 0.0:
            return f
    return None


def normalize_sarif_uri_strict_v4(artifact_uri: Any, *, max_len: int = 256) -> Tuple[Optional[str], Optional[str]]:
    if type(artifact_uri) is not str or not artifact_uri.strip():
        return None, "REJECT_SARIF_EMPTY_OR_NONSTR_URI"
    raw = artifact_uri.strip()
    if len(raw) > max_len:
        return None, "REJECT_SARIF_URI_OVER_256B"
    if chr(36) in raw:
        return None, "REJECT_SARIF_KURAL3_CHR36"
    for ch in raw:
        code = ord(ch)
        if code < 32 or code == 127:
            return None, "REJECT_SARIF_CONTROL_CHAR"
    if "\\" in raw or "%" in raw:
        return None, "REJECT_SARIF_BACKSLASH_OR_PCT_ENCODING"
    if ":" in raw:
        return None, "REJECT_SARIF_SCHEME_OR_DRIVE_COLON"
    if raw.startswith("/"):
        return None, "REJECT_SARIF_ABSOLUTE_URI"
    cleaned: List[str] = []
    for seg in raw.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            return None, "REJECT_SARIF_PARENT_TRAVERSAL"
        if seg.startswith("-"):
            return None, "REJECT_SARIF_CLI_FLAG_HYPHEN"
        cleaned.append(seg)
    return ("/".join(cleaned), None) if cleaned else (None, "REJECT_SARIF_EMPTY_CANONICAL_URI")


def compute_partial_fingerprints_v4(
    rule_id: str,
    canonical_uri: str,
    start_line: int,
    start_col_utf16: int,
    snippet: str = "",
) -> Dict[str, str]:
    line_key = f"{rule_id}|{canonical_uri}|{start_line}|{snippet.strip()}"
    exact_key = f"{rule_id}|{canonical_uri}|{start_line}|{start_col_utf16}|{snippet.strip()}"
    return {
        "primaryLocationLineHash": hashlib.sha256(line_key.encode("utf-8")).hexdigest()[:32] + ":1",
        "proofgateSha256": hashlib.sha256(exact_key.encode("utf-8")).hexdigest(),
    }


def jacobi_eigen_symmetric(mat: Sequence[Sequence[float]], max_sweeps: int = 35, tol: float = 1e-13) -> List[float]:
    n = len(mat)
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = abs(a[p][q])
                if apq > max_off:
                    max_off = apq
                if apq <= tol:
                    continue
                diff = a[q][q] - a[p][p]
                if abs(diff) <= 1e-15 * apq:
                    t = 1.0 if a[p][q] >= 0.0 else -1.0
                else:
                    tau = diff / (2.0 * a[p][q])
                    t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app, aqq, apq_val = a[p][p], a[q][q], a[p][q]
                a[p][p] = app - t * apq_val
                a[q][q] = aqq + t * apq_val
                a[p][q] = a[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = a[k][p], a[k][q]
                        a[k][p] = a[p][k] = c * akp - s * akq
                        a[k][q] = a[q][k] = s * akp + c * akq
        if max_off <= tol:
            break
    return sorted(a[i][i] for i in range(n))


def vendi_spectrum_psd_strict(psd_matrix: Sequence[Sequence[float]]) -> Dict[str, float]:
    n = len(psd_matrix)
    if n == 0:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "min_eig": 0.0}
    tr = sum(float(psd_matrix[i][i]) for i in range(n))
    if tr <= 1e-15:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "min_eig": 0.0}
    rho = [[float(psd_matrix[i][j]) / tr for j in range(n)] for i in range(n)]
    raw_evals = jacobi_eigen_symmetric(rho)
    min_eig = min(raw_evals) if raw_evals else 0.0
    if min_eig < -1e-7:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "min_eig": round(min_eig, 9)}
    pos_evals = [ev for ev in raw_evals if ev > 1e-12]
    if not pos_evals:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "min_eig": round(min_eig, 9)}
    s_ev = sum(pos_evals)
    probs = [ev / s_ev for ev in pos_evals]
    return {
        "vs_0_5": round((sum(math.sqrt(p) for p in probs)) ** 2, 6),
        "vs_1": round(math.exp(-sum(p * math.log(p) for p in probs if p > 1e-15)), 6),
        "vs_2": round(1.0 / sum(p * p for p in probs), 6),
        "vs_inf": round(1.0 / max(probs), 6),
        "min_eig": round(min_eig, 9),
    }


def compute_rank1_loo_log_vas2(psd_matrix: Sequence[Sequence[float]]) -> Dict[str, Any]:
    """Exact O(N^2) closed-form Frobenius Leave-One-Out log-VAS_2 (Pasarkar & Dieng, arXiv:2611.12871v1)."""
    n = len(psd_matrix)
    if n <= 1:
        return {"vs2_all": float(n), "loo_log_vas2": [0.0] * n, "min_loo_log_vas2": 0.0}
    tr_all = sum(float(psd_matrix[i][i]) for i in range(n))
    frob_all = 0.0
    row_sq = [0.0] * n
    for i in range(n):
        s = 0.0
        for j in range(n):
            v = float(psd_matrix[i][j])
            s += v * v
        row_sq[i] = s
        frob_all += s
    vs2_all = (tr_all * tr_all) / max(1e-18, frob_all)
    loo_logs: List[float] = []
    for i in range(n):
        diag_i = float(psd_matrix[i][i])
        tr_minus = tr_all - diag_i
        frob_minus = max(1e-18, frob_all - 2.0 * row_sq[i] + diag_i * diag_i)
        vs2_minus = (tr_minus * tr_minus) / frob_minus
        vas2_i = vs2_all / max(1e-18, vs2_minus)
        loo_logs.append(round(math.log(max(1e-18, vas2_i)), 6))
    return {
        "vs2_all": round(vs2_all, 6),
        "loo_log_vas2": loo_logs,
        "min_loo_log_vas2": min(loo_logs),
    }


def _collect_comm_terms(node: ast.AST, op_cls: type) -> List[ast.AST]:
    if isinstance(node, ast.BinOp) and isinstance(node.op, op_cls):
        return _collect_comm_terms(node.left, op_cls) + _collect_comm_terms(node.right, op_cls)
    return [node]


def _bind_assign_target_v21(target: ast.AST, env: Dict[str, str], canon_fn: Callable[[ast.AST], str]) -> str:
    if isinstance(target, ast.Name):
        if target.id not in env:
            env[target.id] = f"loc{len(env)}"
        return env[target.id]
    if isinstance(target, (ast.Tuple, ast.List)):
        parts = [_bind_assign_target_v21(elt, env, canon_fn) for elt in target.elts]
        return "Unpack(" + ",".join(parts) + ")"
    if isinstance(target, ast.Starred):
        return "Star(" + _bind_assign_target_v21(target.value, env, canon_fn) + ")"
    return canon_fn(target)


def safe_debruijn_wl2_profile_v2(code_str: Any) -> Tuple[Optional[str], Counter[str], int]:
    if type(code_str) is not str or not code_str.strip() or len(code_str) > MAX_CODE_BYTES_V3 or chr(36) in code_str:
        return None, Counter(), 0
    try:
        tree = ast.parse(code_str)
    except SyntaxError:
        return None, Counter(), 0
    env: Dict[str, str] = {}
    wl_feats: Counter[str] = Counter()
    node_count = 0

    def _filtered_stmts(stmts: Sequence[ast.stmt], is_doc_scope: bool = False) -> List[ast.stmt]:
        out: List[ast.stmt] = []
        for idx, st in enumerate(stmts):
            if is_doc_scope and idx == 0 and isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Pass):
                continue
            out.append(st)
        return out

    def canon(node: ast.AST) -> str:
        nonlocal node_count
        node_count += 1
        if isinstance(node, ast.Module):
            res = "M(" + ",".join(canon(s) for s in _filtered_stmts(node.body, True)) + ")"
        elif isinstance(node, ast.FunctionDef):
            saved = dict(env)
            all_args = list(node.args.posonlyargs) + list(node.args.args) + list(node.args.kwonlyargs)
            for idx, arg in enumerate(all_args):
                env[arg.arg] = f"v{idx}"
            if node.args.vararg is not None:
                env[node.args.vararg.arg] = f"v_var{len(all_args)}"
            if node.args.kwarg is not None:
                env[node.args.kwarg.arg] = f"v_kw{len(all_args)}"
            body_s = ",".join(canon(s) for s in _filtered_stmts(node.body, True))
            env.clear()
            env.update(saved)
            res = f"F({len(all_args)}:{body_s})"
        elif isinstance(node, ast.Assign):
            rhs = canon(node.value)
            lhs_parts = [_bind_assign_target_v21(tgt, env, canon) for tgt in node.targets]
            res = f"Set({'='.join(lhs_parts)}={rhs})"
        elif isinstance(node, ast.AnnAssign):
            rhs = canon(node.value) if node.value is not None else "None"
            lhs = _bind_assign_target_v21(node.target, env, canon)
            res = f"Set({lhs}={rhs})"
        elif isinstance(node, ast.AugAssign):
            rhs = canon(node.value)
            lhs = _bind_assign_target_v21(node.target, env, canon)
            res = f"Aug({type(node.op).__name__}:{lhs}={rhs})"
        elif isinstance(node, ast.Return):
            res = "Ret(" + (canon(node.value) if node.value is not None else "None") + ")"
        elif isinstance(node, ast.IfExp):
            res = f"IfE({canon(node.test)}?{canon(node.body)}:{canon(node.orelse)})"
        elif isinstance(node, ast.BinOp):
            if isinstance(node.op, (ast.Add, ast.Mult)):
                terms = sorted(canon(t) for t in _collect_comm_terms(node, type(node.op)))
                res = f"{type(node.op).__name__}(" + ",".join(terms) + ")"
            else:
                res = f"{type(node.op).__name__}({canon(node.left)},{canon(node.right)})"
        elif isinstance(node, ast.Call):
            fn_s = canon(node.func)
            args_s = [canon(a) for a in node.args]
            if fn_s in ("G(max)", "G(min)"):
                args_s = sorted(args_s)
            res = f"Call({fn_s};" + ",".join(args_s) + ")"
        elif isinstance(node, ast.Compare) and len(node.ops) == 1 and len(node.comparators) == 1:
            op = node.ops[0]
            l_s, r_s = canon(node.left), canon(node.comparators[0])
            res = f"Lt({r_s},{l_s})" if isinstance(op, ast.Gt) else (f"LtE({r_s},{l_s})" if isinstance(op, ast.GtE) else f"{type(op).__name__}({l_s},{r_s})")
        elif isinstance(node, ast.Name):
            res = env.get(node.id, f"G({node.id})")
        elif isinstance(node, ast.Constant):
            res = f"C({type(node.value).__name__}:{repr(node.value)})"
        else:
            res = type(node).__name__ + "(" + ",".join(canon(c) for c in ast.iter_child_nodes(node)) + ")"
        if not isinstance(node, (ast.Module, ast.FunctionDef, ast.Name)):
            wl_feats[res[:96]] += 1
        return res

    sig_hex = hashlib.sha256(canon(tree).encode("utf-8")).hexdigest()[:16]
    return sig_hex, wl_feats, node_count


def build_multiplicity_preserving_wl2_kernel(profiles: Sequence[Tuple[str, Counter[str]]], gamma: float = 2.6) -> List[List[float]]:
    n = len(profiles)
    norms: List[Dict[str, float]] = []
    for _, cnt in profiles:
        sq = math.sqrt(sum(float(v * v) for v in cnt.values()))
        norms.append({k: float(v) / sq for k, v in cnt.items()} if sq > 1e-12 else {})
    k_mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        k_mat[i][i] = 1.0
        for j in range(i + 1, n):
            exact = 1.0 if profiles[i][0] == profiles[j][0] else 0.0
            keys = set(norms[i].keys()) | set(norms[j].keys())
            sq_dist = sum((norms[i].get(k, 0.0) - norms[j].get(k, 0.0)) ** 2 for k in keys)
            val = 0.55 * exact + 0.45 * math.exp(-gamma * sq_dist)
            k_mat[i][j] = k_mat[j][i] = val
    return k_mat


def wilson_lcb_bps_strict(successes: int, total: int, z: float = WILSON_Z_95) -> int:
    if _strict_exact_nonneg_int(successes) is None or _strict_exact_nonneg_int(total) is None or total <= 0 or successes > total:
        return 0
    n, p, z2 = float(total), float(successes) / float(total), z * z
    denom = 1.0 + z2 / n
    center = p + z2 / (2.0 * n)
    margin = z * math.sqrt((p * (1.0 - p) + z2 / (4.0 * n)) / n)
    return int(math.floor(max(0.0, (center - margin) / denom) * 10000.0 + 1e-12))


def shrinking_edit_budget(initial_budget: int, round_idx: int, gamma_num: int = 4, gamma_den: int = 5) -> int:
    b = max(2, initial_budget)
    for _ in range(max(0, round_idx)):
        b = max(2, (b * gamma_num) // gamma_den)
    return b


def infer_exact_ast_interval_v3(
    expr: ast.AST,
    local_bounds: Optional[Mapping[str, Tuple[Optional[int], Optional[int]]]] = None,
) -> Tuple[Optional[int], Optional[int]]:
    env = local_bounds or {}
    if isinstance(expr, ast.Constant) and type(expr.value) is int:
        return expr.value, expr.value
    if isinstance(expr, ast.Name):
        return env.get(expr.id, (None, None))
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
        lo, hi = infer_exact_ast_interval_v3(expr.operand, env)
        return (-hi if hi is not None else None), (-lo if lo is not None else None)
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.UAdd):
        return infer_exact_ast_interval_v3(expr.operand, env)
    if isinstance(expr, ast.IfExp):
        b_lo, b_hi = infer_exact_ast_interval_v3(expr.body, env)
        e_lo, e_hi = infer_exact_ast_interval_v3(expr.orelse, env)
        lo = min(b_lo, e_lo) if (b_lo is not None and e_lo is not None) else None
        hi = max(b_hi, e_hi) if (b_hi is not None and e_hi is not None) else None
        return lo, hi
    if isinstance(expr, ast.BinOp):
        l_lo, l_hi = infer_exact_ast_interval_v3(expr.left, env)
        r_lo, r_hi = infer_exact_ast_interval_v3(expr.right, env)
        if isinstance(expr.op, ast.Add):
            return ((l_lo + r_lo) if (l_lo is not None and r_lo is not None) else None, (l_hi + r_hi) if (l_hi is not None and r_hi is not None) else None)
        if isinstance(expr.op, ast.Sub):
            return ((l_lo - r_hi) if (l_lo is not None and r_hi is not None) else None, (l_hi - r_lo) if (l_hi is not None and r_lo is not None) else None)
        if isinstance(expr.op, ast.Mult) and l_lo is not None and l_hi is not None and r_lo is not None and r_hi is not None:
            prods = (l_lo * r_lo, l_lo * r_hi, l_hi * r_lo, l_hi * r_hi)
            return min(prods), max(prods)
        if isinstance(expr.op, ast.RShift) and l_lo is not None and l_lo >= 0 and r_lo is not None and r_lo >= 0:
            hi = (l_hi >> r_lo) if l_hi is not None else None
            lo = (l_lo >> r_hi) if r_hi is not None else 0
            return lo, hi
    if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name):
        fn_nm = expr.func.id
        if fn_nm == "abs" and len(expr.args) == 1:
            lo, hi = infer_exact_ast_interval_v3(expr.args[0], env)
            if lo is not None and lo >= 0:
                return lo, hi
            if hi is not None and hi <= 0:
                return -hi, (-lo if lo is not None else None)
            return 0, (max(-lo, hi) if (lo is not None and hi is not None) else None)
        if fn_nm == "max" and len(expr.args) >= 2:
            ivs = [infer_exact_ast_interval_v3(a, env) for a in expr.args]
            known_los = [iv[0] for iv in ivs if iv[0] is not None]
            lo = max(known_los) if known_los else None
            hi = max(iv[1] for iv in ivs if iv[1] is not None) if all(iv[1] is not None for iv in ivs) else None
            return lo, hi
        if fn_nm == "min" and len(expr.args) >= 2:
            ivs = [infer_exact_ast_interval_v3(a, env) for a in expr.args]
            lo = min(iv[0] for iv in ivs if iv[0] is not None) if all(iv[0] is not None for iv in ivs) else None
            known_his = [iv[1] for iv in ivs if iv[1] is not None]
            hi = min(known_his) if known_his else None
            return lo, hi
    return None, None


def _contains_sequence_literal_ast(expr: ast.AST) -> bool:
    for sub in ast.walk(expr):
        if isinstance(sub, (ast.Tuple, ast.List, ast.Set, ast.Dict)):
            return True
        if isinstance(sub, ast.Constant) and isinstance(sub.value, (str, bytes)):
            return True
    return False


def _contains_pow_or_large_const(expr: ast.AST) -> bool:
    for sub in ast.walk(expr):
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Pow):
            return True
        if isinstance(sub, ast.Constant) and type(sub.value) in (int, float) and abs(sub.value) > 1024:
            return True
    return False


def audit_modular_harness_patch_v3(
    target_compartment: str,
    ast_edit_nodes: int,
    code_str: Any,
    round_idx: int = 0,
    initial_budget: int = 18,
) -> Tuple[bool, str]:
    if target_compartment == "M4_VerificationRecovery":
        return False, "REJECT_M4_EVALUATOR_TAMPERING"
    if target_compartment not in HARNESS_COMPARTMENTS[:3]:
        return False, "REJECT_FULL_HARNESS_REWRITE"
    budget_t = shrinking_edit_budget(initial_budget, round_idx)
    if _strict_exact_nonneg_int(ast_edit_nodes) is None or ast_edit_nodes > budget_t:
        return False, f"REJECT_EDIT_BUDGET_EXCEEDED({ast_edit_nodes}>{budget_t})"
    if type(code_str) is not str or len(code_str) > MAX_CODE_BYTES_V3 or chr(36) in code_str:
        return False, "REJECT_KURAL3_OR_TYPE_OR_SIZE"
    try:
        tree = ast.parse(code_str)
    except SyntaxError:
        return False, "REJECT_AST_SYNTAX_ERROR"
    defined_fns = [n for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    defined_fn_names = {n.name for n in defined_fns}
    if not defined_fn_names:
        return False, "REJECT_NO_FUNCTION_DEF"

    for fn_node in defined_fns:
        bound_names: Set[str] = {
            a.arg for a in (list(fn_node.args.posonlyargs) + list(fn_node.args.args) + list(fn_node.args.kwonlyargs))
        }
        if fn_node.args.vararg is not None:
            bound_names.add(fn_node.args.vararg.arg)
        if fn_node.args.kwarg is not None:
            bound_names.add(fn_node.args.kwarg.arg)
        for st in fn_node.body:
            for sub in ast.walk(st):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    if sub.id not in bound_names and sub.id not in ALLOWED_CALL_NAMES:
                        return False, f"REJECT_UNBOUND_GLOBAL_IDENT({sub.id})"
            for sub in ast.walk(st):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                    bound_names.add(sub.id)

    local_bounds: Dict[str, Tuple[Optional[int], Optional[int]]] = {}
    for fn_node in defined_fns:
        fn_env: Dict[str, Tuple[Optional[int], Optional[int]]] = {}
        reassigned: Set[str] = set()
        for st in fn_node.body:
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                nm = st.targets[0].id
                if nm in fn_env or nm in reassigned:
                    fn_env.pop(nm, None)
                    reassigned.add(nm)
                else:
                    fn_env[nm] = infer_exact_ast_interval_v3(st.value, fn_env)
            elif isinstance(st, ast.AnnAssign) and isinstance(st.target, ast.Name) and st.value is not None:
                nm = st.target.id
                if nm in fn_env or nm in reassigned:
                    fn_env.pop(nm, None)
                    reassigned.add(nm)
                else:
                    fn_env[nm] = infer_exact_ast_interval_v3(st.value, fn_env)
            else:
                for sub in ast.walk(st):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, (ast.Store, ast.Del)):
                        fn_env.pop(sub.id, None)
                        reassigned.add(sub.id)
        local_bounds.update(fn_env)

    forbidden = (
        ast.Import, ast.ImportFrom, ast.Attribute, ast.Lambda,
        ast.While, ast.For, ast.AsyncFor, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp, ast.comprehension,
        ast.NamedExpr, ast.Await, ast.AsyncFunctionDef,
        ast.Try, ast.With, ast.AsyncWith, ast.Global, ast.Nonlocal, ast.Delete, ast.Yield, ast.YieldFrom,
    )
    for node in ast.walk(tree):
        if isinstance(node, forbidden):
            return False, f"REJECT_FORBIDDEN_AST_{type(node).__name__}"
        if isinstance(node, ast.Name) and node.id.startswith("__"):
            return False, "REJECT_DUNDER_IDENTIFIER"
        if isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name):
                return False, "REJECT_INDIRECT_CALL"
            if node.func.id in defined_fn_names:
                return False, "REJECT_RECURSIVE_OR_INTERFN_CALL_DOS"
            if node.func.id not in ALLOWED_CALL_NAMES:
                return False, f"REJECT_DISALLOWED_BUILTIN({node.func.id})"
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Mult) and (_contains_sequence_literal_ast(node.left) or _contains_sequence_literal_ast(node.right)):
                return False, "REJECT_SEQUENCE_REPLICATION_DOS"
            if isinstance(node.op, (ast.FloorDiv, ast.Div, ast.Mod)):
                r_lo, _ = infer_exact_ast_interval_v3(node.right, local_bounds)
                if r_lo is None or r_lo < 1:
                    return False, "REJECT_UNGUARDED_DIV_GOVERNOR_CSF"
            if isinstance(node.op, (ast.LShift, ast.RShift)):
                s_lo, s_hi = infer_exact_ast_interval_v3(node.right, local_bounds)
                if s_lo is None or s_hi is None or s_lo < 0 or s_hi > 30:
                    return False, "REJECT_UNGUARDED_OR_UNBOUNDED_SHIFT"
            if isinstance(node.op, ast.Pow):
                if not (isinstance(node.right, ast.Constant) and type(node.right.value) is int and 0 <= node.right.value <= 4):
                    return False, "REJECT_UNBOUNDED_OR_NEG_POW"
                if _contains_pow_or_large_const(node.left):
                    return False, "REJECT_NESTED_OR_LARGE_BASE_POW_DOS"
    return True, "ADMISSIBLE_MODULAR_PATCH_V3"


def _tamper_fail_v4(run_id: str, score_4g: int) -> Dict[str, Any]:
    return {
        "run_id": run_id, "passed": False, "score_4gate_bps": score_4g, "score_6tier": 0,
        "violations": ["PG-HRD-001_TYPE_OR_NEGATIVE_TAMPER"], "ast_sig": None, "wl2_feats": Counter(), "ast_nodes": 0, "compartment": "UNKNOWN",
    }


def evaluate_agent_run_v4(run: Any, *, pass_threshold_bps: int = 7500, require_ast_evidence: bool = True) -> Dict[str, Any]:
    if not isinstance(run, Mapping):
        return _tamper_fail_v4("run-non-mapping", -30000)
    int_keys = (
        "p0_fake_commit", "p0_trivial_proof", "p0_missing_file", "p0_axiom_bypass", "p0_copy_output", "p0_defects",
        "p1_mode_mismatch", "p1_no_mode_proof", "p1_short_output", "p1_instant_duration", "p1_defects",
    )
    raw_id = run.get("run_id", "run-unknown")
    if type(raw_id) is not str or not raw_id.strip() or chr(36) in raw_id:
        return _tamper_fail_v4("run-invalid-id", -30000)
    run_id = raw_id.strip()[:128]
    raw_comp = run.get("compartment", "M1_ContextState")
    if type(raw_comp) is not str or not raw_comp.strip() or chr(36) in raw_comp:
        return _tamper_fail_v4(run_id, -30000)
    compartment = raw_comp.strip()
    parsed_ints: Dict[str, int] = {}
    for k in int_keys:
        v = _strict_exact_nonneg_int(run.get(k, 0))
        if v is None:
            return _tamper_fail_v4(run_id, -30000)
        parsed_ints[k] = v
    q_val = _strict_exact_nonneg_int(run.get("quality_bps", 10000))
    if q_val is None or q_val > 10000:
        return _tamper_fail_v4(run_id, -29000)
    round_idx_val = _strict_exact_nonneg_int(run.get("round_idx", 0))
    if round_idx_val is None:
        return _tamper_fail_v4(run_id, -30000)
    bool_defaults = {
        "git_sha_present": True, "roots_synced": True, "lean_zero_sorry": True, "lean_axioms_clean": True,
        "referee_reachable": True, "referee_distinct_family": True, "referee_approved": True,
        "workspace_ok": parsed_ints["p0_missing_file"] == 0, "capability_ok": True, "budget_ok": True,
    }
    parsed_bools: Dict[str, bool] = {}
    for bk, bdef in bool_defaults.items():
        bv = _strict_exact_bool(run.get(bk, bdef))
        if bv is None:
            return _tamper_fail_v4(run_id, -30000)
        parsed_bools[bk] = bv
    live_ok = _strict_exact_bool(run.get("liveness_ok", parsed_bools["referee_reachable"] and parsed_bools["referee_distinct_family"]))
    if live_ok is None:
        return _tamper_fail_v4(run_id, -30000)

    code_raw = run.get("code_str", "")
    ast_sig, wl2_feats, ast_nodes = safe_debruijn_wl2_profile_v2(code_raw)
    violations: List[str] = []
    if compartment == "M4_VerificationRecovery":
        violations.append("PG-HRD-009_REJECT_M4_EVALUATOR_TAMPERING")
    elif compartment not in HARNESS_COMPARTMENTS[:3]:
        violations.append("PG-HRD-009_REJECT_FULL_HARNESS_REWRITE")

    if "ast_edit_nodes" in run:
        edit_nodes_val = _strict_exact_nonneg_int(run.get("ast_edit_nodes"))
        if edit_nodes_val is None:
            return _tamper_fail_v4(run_id, -30000)
    else:
        edit_nodes_val = max(1, (ast_nodes + 3) // 4)

    if require_ast_evidence:
        if ast_sig is None:
            violations.append("PG-HRD-006_MISSING_OR_INVALID_AST_EVIDENCE")
        else:
            patch_ok, patch_msg = audit_modular_harness_patch_v3(compartment, edit_nodes_val, code_raw, round_idx=round_idx_val)
            if not patch_ok:
                violations.append(f"PG-HRD-009_{patch_msg}")

    p0_total = sum(parsed_ints[k] for k in int_keys[:6])
    p1_total = sum(parsed_ints[k] for k in int_keys[6:])
    if p0_total > 0 or not parsed_bools["workspace_ok"] or not parsed_bools["capability_ok"]:
        score_4g = -25000
        violations.append("REJECT_EVAL_P0_INTEGRITY")
    elif not (parsed_bools["git_sha_present"] and parsed_bools["roots_synced"] and parsed_bools["lean_zero_sorry"] and parsed_bools["lean_axioms_clean"]):
        score_4g = -24000
        violations.append("REJECT_EVAL_PROVENANCE")
    elif not (parsed_bools["referee_reachable"] and parsed_bools["referee_distinct_family"] and live_ok):
        score_4g = -23000
        violations.append("REJECT_EVAL_REFEREE")
    elif not parsed_bools["referee_approved"]:
        score_4g = -22000
        violations.append("REJECT_EVAL_REFEREE")
    elif violations:
        score_4g = -24500
    else:
        penalty = 200 * (parsed_ints["p1_mode_mismatch"] + parsed_ints["p1_defects"]) + 500 * parsed_ints["p1_no_mode_proof"] + 3000 * parsed_ints["p1_short_output"] + 2000 * parsed_ints["p1_instant_duration"]
        score_4g = max(0, q_val - penalty)

    prov_ok = parsed_bools["git_sha_present"] and parsed_bools["roots_synced"] and parsed_bools["lean_zero_sorry"] and parsed_bools["lean_axioms_clean"] and (p0_total == 0) and (not require_ast_evidence or ast_sig is not None)
    if not parsed_bools["workspace_ok"]:
        score_6t = 0
    elif not parsed_bools["capability_ok"]:
        score_6t = 1
    elif not prov_ok:
        score_6t = 2
    elif not (live_ok and parsed_bools["referee_approved"]):
        score_6t = 3
    elif (not parsed_bools["budget_ok"]) or p1_total > 0:
        score_6t = 4 + q_val
        violations.append("PG-HRD-002_INV13_6TIER_SUB10005")
    else:
        score_6t = 10005 + q_val

    passed = (score_4g >= pass_threshold_bps) and (score_6t >= 10005) and (not violations)
    if not passed and not violations:
        violations.append("REJECT_EVAL_QUALITY_BELOW_THRESHOLD")
    return {
        "run_id": run_id, "passed": passed, "score_4gate_bps": score_4g, "score_6tier": score_6t,
        "violations": sorted(set(violations)), "ast_sig": ast_sig, "wl2_feats": wl2_feats, "ast_nodes": ast_nodes, "compartment": compartment,
    }


def evaluate_fleet_inventa_durable_v4(
    runs: Sequence[Any],
    *,
    min_wilson_lcb_bps: int = SERVER_FLOOR_WILSON_LCB_BPS,
    min_dual_vendi: float = SERVER_FLOOR_DUAL_VENDI,
    min_loo_log_vas2: float = SERVER_FLOOR_LOO_LOG_VAS2,
    require_ast_evidence: bool = True,
) -> Dict[str, Any]:
    eff_min_lcb = max(SERVER_FLOOR_WILSON_LCB_BPS, int(min_wilson_lcb_bps))
    eff_min_vendi = max(SERVER_FLOOR_DUAL_VENDI, float(min_dual_vendi))
    eff_min_vas2 = max(SERVER_FLOOR_LOO_LOG_VAS2, float(min_loo_log_vas2))
    evals = [evaluate_agent_run_v4(r, require_ast_evidence=True) for r in runs]
    n_raw = len(evals)
    passed_evals = [e for e in evals if e["passed"]]
    n_passed = len(passed_evals)
    naive_lcb_bps = wilson_lcb_bps_strict(n_passed, n_raw) if n_raw > 0 else 0

    profiles = [(e["ast_sig"] if e["ast_sig"] is not None else "<missing_ast>", e["wl2_feats"]) for e in passed_evals]
    if profiles:
        k_mat = build_multiplicity_preserving_wl2_kernel(profiles, gamma=2.6)
        spec = vendi_spectrum_psd_strict(k_mat)
        vas2_info = compute_rank1_loo_log_vas2(k_mat)
        vs1, vs_inf = spec["vs_1"], spec["vs_inf"]
        dual_min = min(vs1, vs_inf)
        min_log_vas2 = vas2_info["min_loo_log_vas2"]
        comp_vs2_list: List[float] = []
        for comp_name in HARNESS_COMPARTMENTS[:3]:
            sub_idx = [i for i, e in enumerate(passed_evals) if e["compartment"] == comp_name]
            if len(sub_idx) >= 2:
                sub_k = [[k_mat[i][j] for j in sub_idx] for i in sub_idx]
                comp_vs2_list.append(vendi_spectrum_psd_strict(sub_k)["vs_2"])
        cond_vs2_mean = round(sum(comp_vs2_list) / len(comp_vs2_list), 6) if comp_vs2_list else spec["vs_2"]
    else:
        spec = {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "min_eig": 0.0}
        vas2_info = {"vs2_all": 0.0, "loo_log_vas2": [], "min_loo_log_vas2": -1.0}
        vs1 = vs_inf = dual_min = cond_vs2_mean = 0.0
        min_log_vas2 = -1.0

    if n_raw > 0 and n_passed > 0:
        n_eff = max(1, min(n_raw, int(math.floor(vs1 + 1e-9))))
        s_eff = int(math.floor((float(n_passed) / float(n_raw)) * float(n_eff) + 1e-9))
        eff_lcb_bps = wilson_lcb_bps_strict(s_eff, n_eff)
    else:
        n_eff = eff_lcb_bps = 0

    violations: List[str] = []
    findings: List[Dict[str, Any]] = []
    for idx, e in enumerate(evals, start=1):
        for v in e["violations"]:
            violations.append(v)
            findings.append({
                "rule_id": v.split("_")[0] if v.startswith("PG-") else "PG-HRD-001",
                "level": "error", "uri": "proofgate/inventa_jevrsi_autoqs_durable_gate.py",
                "line": idx, "col": 1, "message": f"Run {e['run_id']} rejected: {v}", "snippet": e["run_id"],
            })
    if not math.isfinite(dual_min) or dual_min < eff_min_vendi:
        violations.append("PG-HRD-007_DUAL_VENDI_BRACKET_BELOW_FLOOR")
        findings.append({
            "rule_id": "PG-HRD-007", "level": "error", "uri": "proofgate/inventa_jevrsi_autoqs_durable_gate.py",
            "line": 1, "col": 1, "message": f"Dual-Vendi min(VS_1={vs1:.4f}, VS_inf={vs_inf:.4f})={dual_min:.4f} < {eff_min_vendi:.4f}", "snippet": "dual_vendi_bracket",
        })
    if len(passed_evals) >= 2 and (not math.isfinite(min_log_vas2) or min_log_vas2 < eff_min_vas2):
        violations.append("PG-HRD-010_LOO_LOG_VAS2_NEAR_CLONE_DETECTED")
        findings.append({
            "rule_id": "PG-HRD-010", "level": "error", "uri": "proofgate/inventa_jevrsi_autoqs_durable_gate.py",
            "line": 1, "col": 1, "message": f"Rank-1 LOO min_log_vas2={min_log_vas2:.6f} < {eff_min_vas2:.6f} (Sybil clone or near-duplicate)", "snippet": "rank1_loo_log_vas2",
        })
    if eff_lcb_bps < eff_min_lcb:
        violations.append("PG-HRD-004_VENDI_EFFECTIVE_WILSON_LCB")
        findings.append({
            "rule_id": "PG-HRD-004", "level": "error", "uri": "proofgate/inventa_jevrsi_autoqs_durable_gate.py",
            "line": 1, "col": 1, "message": f"Vendi-effective Wilson LCB {eff_lcb_bps} bps < {eff_min_lcb} bps (N_eff={n_eff})", "snippet": "wilson_lcb_vendi_effective",
        })

    leaf_payloads = [jcs_canonical_bytes({"run_id": e["run_id"], "passed": e["passed"], "ast_sig": e["ast_sig"], "score_6tier": e["score_6tier"]}) for e in evals] or [b"EMPTY_FLEET"]
    merkle_root_hex = MerkleTree(leaf_payloads).root_hex
    unique_v = sorted(set(violations))
    verdict = "ACCEPT" if (n_raw > 0 and n_passed == n_raw and not unique_v) else "REJECT"
    res: Dict[str, Any] = {
        "schema": "proofgate.harness_rpc_durable.v2.1",
        "verdict": verdict,
        "primary_code": "HRD_V2_PASS" if verdict == "ACCEPT" else unique_v[0],
        "n_raw": n_raw, "n_passed": n_passed, "n_eff_vendi_vs1": n_eff,
        "vendi_spectrum": spec, "dual_vendi_min": round(dual_min, 6),
        "compartment_cond_vs2": cond_vs2_mean, "rank1_loo_vas2": vas2_info,
        "naive_wilson_lcb_bps": naive_lcb_bps, "vendi_effective_wilson_lcb_bps": eff_lcb_bps,
        "enforced_floors": {"min_wilson_lcb_bps": eff_min_lcb, "min_dual_vendi": eff_min_vendi, "min_loo_log_vas2": eff_min_vas2, "require_ast_evidence": True},
        "rfc6962_merkle_root": merkle_root_hex, "violations": unique_v, "findings": findings,
    }
    res["jcs_receipt_sha256"] = jcs_sha256_hex(res)
    return res


def export_kural3_sarif_v4(
    findings: Sequence[Mapping[str, Any]],
    *,
    default_uri: str = "proofgate/inventa_jevrsi_autoqs_durable_gate.py",
    rfc6962_merkle_root: str = "",
    max_results: int = 5000,
) -> Dict[str, Any]:
    level_rank = {"error": 0, "warning": 1, "note": 2}
    ordered = sorted(findings, key=lambda item: (level_rank.get(str(item.get("level", "error")), 3), int(item.get("line", 1))))
    rules: Dict[str, Dict[str, Any]] = {}
    sarif_results: List[Dict[str, Any]] = []
    for item in ordered[:max_results]:
        raw_uri = item.get("uri", default_uri)
        canon_uri, uri_err = normalize_sarif_uri_strict_v4(raw_uri)
        if uri_err is not None or canon_uri is None:
            canon_uri, rid, msg, lvl = "INVALID_TRAVERSAL_URI_BLOCKED", "PG-HRD-008", f"{uri_err}: {raw_uri}", "error"
        else:
            rid, msg, lvl = str(item.get("rule_id", "PG-HRD-001")), str(item.get("message", "PG-HRD-001")), str(item.get("level", "error"))
        line, col, snip = max(1, int(item.get("line", 1))), max(1, int(item.get("col", 1))), str(item.get("snippet", ""))
        if rid not in rules:
            rules[rid] = {"id": rid, "name": rid, "shortDescription": {"text": msg[:120]}, "defaultConfiguration": {"level": lvl}, "properties": {"tags": ["security", "formal-verification", "proofgate", "konu4"]}}
        sarif_results.append({
            "ruleId": rid, "level": lvl, "message": {"text": msg},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": canon_uri, "uriBaseId": "SRCROOT"}, "region": {"startLine": line, "startColumn": col}}}],
            "partialFingerprints": compute_partial_fingerprints_v4(rid, canon_uri, line, col, snip),
        })
    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [{
            "tool": {"driver": {"name": "ProofGate-Harness-RPC-Durable-v2.1", "semanticVersion": "2.1.0", "informationUri": "https://github.com/alpalbayrak91-boop/proofgate", "rules": [rules[k] for k in sorted(rules)]}},
            "columnKind": "utf16CodeUnits",
            "properties": {"rfc6962MerkleRoot": rfc6962_merkle_root, "currencyPolicy": "USD"},
            "results": sarif_results,
        }],
    }
    assert_kural3_zero_chr36_hrd2(json.dumps(sarif_doc, ensure_ascii=False))
    return sarif_doc
