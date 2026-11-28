# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Self-contained AST Scope-Stack Canonicalizer, PSD Cyclic Jacobi, and Showcase Corpus for v5.9.2.
Zero external dependencies; currency unit USD only (0 ASCII-36 bytes, KURAL-3).
"""
from __future__ import annotations

import ast
from collections import Counter
from dataclasses import dataclass
import math
from typing import Any, Dict, List, Optional, Sequence, Tuple


@dataclass(frozen=True)
class CandidateSpecV592:
    name: str
    source: str
    demand: float
    role_tag: str = "candidate"
    artifact_uri: str = "candidate.py"


def sanitize_sarif_artifact_uri_v592(uri: Any, *, fallback: str = "candidate.py") -> str:
    if not isinstance(uri, str) or not uri.strip():
        return fallback
    s = uri.strip()
    if any(ord(ch) < 32 or ord(ch) == 127 or ord(ch) == 36 for ch in s):
        return fallback
    if "%" in s or ":" in s or "\\" in s:
        return fallback
    parts = [p for p in s.split("/") if p not in ("", ".")]
    if not parts or any(p == ".." for p in parts):
        return fallback
    safe = "/".join(parts)
    return safe if len(safe) <= 256 else fallback


def canonicalize_ast_scope_stack_v592(source: str) -> Counter[str]:
    if not isinstance(source, str) or not source.strip():
        raise ValueError("Python source must be a non-empty string.")
    tree = ast.parse(source)
    scopes: List[Dict[str, str]] = [{}]
    bag: Counter[str] = Counter()

    def bind_local(name: str) -> str:
        cur = scopes[-1]
        if name not in cur:
            cur[name] = f"d{len(scopes) - 1}v{len(cur)}"
        return cur[name]

    def lookup(name: str) -> Optional[str]:
        for sc in reversed(scopes):
            if name in sc:
                return sc[name]
        return None

    def bind_target(target: ast.AST) -> None:
        if isinstance(target, ast.Name):
            bind_local(target.id)
        elif isinstance(target, (ast.Tuple, ast.List)):
            for elt in target.elts:
                bind_target(elt)
        elif isinstance(target, ast.Starred):
            bind_target(target.value)

    def bind_args(args_obj: ast.arguments) -> None:
        for a in list(args_obj.posonlyargs) + list(args_obj.args) + list(args_obj.kwonlyargs):
            bind_local(a.arg)
        if args_obj.vararg is not None:
            bind_local(args_obj.vararg.arg)
        if args_obj.kwarg is not None:
            bind_local(args_obj.kwarg.arg)

    def label_node(node: ast.AST) -> str:
        cls = type(node).__name__
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            a = node.args
            return f"{cls}(p={len(a.posonlyargs)},a={len(a.args)},kw={len(a.kwonlyargs)})"
        if isinstance(node, ast.Lambda):
            a = node.args
            return f"Lambda(p={len(a.posonlyargs)},a={len(a.args)},kw={len(a.kwonlyargs)})"
        if isinstance(node, ast.arg):
            tok = lookup(node.arg)
            return f"Arg({tok if tok is not None else 'unbound'})"
        if isinstance(node, ast.Name):
            if isinstance(node.ctx, ast.Store):
                return f"VarStore({bind_local(node.id)})"
            tok = lookup(node.id)
            return f"VarLoad({tok})" if tok is not None else f"Global({node.id})"
        if isinstance(node, ast.Constant):
            return f"Const({type(node.value).__name__})"
        if isinstance(node, ast.BinOp):
            return f"BinOp({type(node.op).__name__})"
        if isinstance(node, ast.UnaryOp):
            return f"UnaryOp({type(node.op).__name__})"
        if isinstance(node, ast.Compare):
            return f"Cmp({','.join(type(o).__name__ for o in node.ops)})"
        if isinstance(node, ast.BoolOp):
            return f"BoolOp({type(node.op).__name__})"
        if isinstance(node, ast.Call):
            return f"Call(argc={len(node.args)},kwc={len(node.keywords)})"
        if isinstance(node, ast.Attribute):
            return f"Attr({node.attr})"
        return cls

    def visit(node: ast.AST) -> str:
        if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            lbl = label_node(node)
            bag[f"N:{lbl}"] += 1
            child_labels: List[str] = []
            first_gen = node.generators[0]
            child_labels.append(visit(first_gen.iter))
            scopes.append({})
            try:
                bind_target(first_gen.target)
                child_labels.append(visit(first_gen.target))
                for if_nd in first_gen.ifs:
                    child_labels.append(visit(if_nd))
                for gen in node.generators[1:]:
                    child_labels.append(visit(gen.iter))
                    bind_target(gen.target)
                    child_labels.append(visit(gen.target))
                    for if_nd in gen.ifs:
                        child_labels.append(visit(if_nd))
                if isinstance(node, ast.DictComp):
                    child_labels.append(visit(node.key))
                    child_labels.append(visit(node.value))
                else:
                    child_labels.append(visit(node.elt))
            finally:
                scopes.pop()
            bag[f"E:{lbl}->{'|'.join(child_labels[:6])}"] += 1
            return lbl

        pushed = False
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            bind_local(node.name)
            scopes.append({})
            pushed = True
            bind_args(node.args)
        elif isinstance(node, ast.Lambda):
            scopes.append({})
            pushed = True
            bind_args(node.args)
        elif isinstance(node, (ast.With, ast.AsyncWith)):
            for item in node.items:
                if item.optional_vars is not None:
                    bind_target(item.optional_vars)
        elif isinstance(node, ast.For):
            bind_target(node.target)
        elif isinstance(node, ast.Assign):
            for tgt in node.targets:
                bind_target(tgt)
        elif isinstance(node, (ast.AnnAssign, ast.NamedExpr)):
            bind_target(node.target)
        elif isinstance(node, ast.ExceptHandler) and node.name:
            bind_local(node.name)

        lbl = label_node(node)
        bag[f"N:{lbl}"] += 1
        ch_lbls = [visit(ch) for ch in ast.iter_child_nodes(node)]
        if ch_lbls:
            bag[f"E:{lbl}->{'|'.join(ch_lbls[:6])}"] += 1
        if pushed:
            scopes.pop()
        return lbl

    visit(tree)
    return bag


def build_ast_gram_matrix_v592(sources: Sequence[str]) -> List[List[float]]:
    bags = [canonicalize_ast_scope_stack_v592(s) for s in sources]
    n = len(bags)
    K = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            keys = set(bags[i].keys()) | set(bags[j].keys())
            num = sum(min(bags[i].get(k, 0), bags[j].get(k, 0)) for k in keys)
            den = sum(max(bags[i].get(k, 0), bags[j].get(k, 0)) for k in keys)
            K[i][j] = K[j][i] = 1.0 if den == 0 else num / den
    return K


def validate_similarity_matrix_v592(K: Sequence[Sequence[float]], *, sym_tol: float = 1e-9) -> None:
    n = len(K)
    if n == 0:
        raise ValueError("Similarity matrix must be non-empty.")
    for i, row in enumerate(K):
        if len(row) != n:
            raise ValueError(f"Similarity matrix must be square (row {i} has len {len(row)} != {n}).")
    for i in range(n):
        diag = K[i][i]
        if isinstance(diag, bool) or not isinstance(diag, (int, float)) or not math.isfinite(diag) or abs(float(diag) - 1.0) > sym_tol:
            raise ValueError(f"Invalid diagonal K[{i}][{i}]={diag!r}.")
        for j in range(i + 1, n):
            vij, vji = K[i][j], K[j][i]
            if isinstance(vij, bool) or isinstance(vji, bool) or not isinstance(vij, (int, float)) or not isinstance(vji, (int, float)) or not math.isfinite(vij) or not math.isfinite(vji):
                raise ValueError(f"Non-finite off-diagonal entry at ({i},{j}).")
            if abs(float(vij) - float(vji)) > sym_tol or float(vij) < -1.0 - sym_tol or float(vij) > 1.0 + sym_tol:
                raise ValueError(f"Invalid entry K[{i}][{j}]={vij}.")


def cyclic_jacobi_eigenvalues_v592(mat: Sequence[Sequence[float]], *, max_sweeps: int = 60, tol: float = 1e-13) -> Tuple[List[float], float]:
    n = len(mat)
    if n <= 1:
        return ([float(mat[0][0])] if n == 1 else []), 0.0
    A = [[float(v) for v in row] for row in mat]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                abs_apq = abs(apq)
                if abs_apq > max_off:
                    max_off = abs_apq
                if abs_apq <= tol:
                    continue
                app, aqq = A[p][p], A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = A[k][p], A[k][q]
                        A[k][p] = A[p][k] = c * akp - s * akq
                        A[k][q] = A[q][k] = s * akp + c * akq
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = A[q][p] = 0.0
        if max_off <= tol:
            break
    rem = max((abs(A[i][j]) for i in range(n) for j in range(i + 1, n)), default=0.0)
    return [A[i][i] for i in range(n)], rem


def vendi_vs2_v592(K: Sequence[Sequence[float]]) -> float:
    validate_similarity_matrix_v592(K)
    n = len(K)
    frob_sq = sum(float(K[i][j]) ** 2 for i in range(n) for j in range(n))
    return float(n * n) / frob_sq if frob_sq > 0.0 else 0.0


def vendi_anomaly_scores_vs2_v592(K: Sequence[Sequence[float]]) -> List[float]:
    validate_similarity_matrix_v592(K)
    n = len(K)
    if n <= 1:
        return [0.0] * n
    total_frob = sum(float(K[i][j]) ** 2 for i in range(n) for j in range(n))
    full_vs2 = float(n * n) / total_frob
    return [full_vs2 - (float((n - 1) ** 2) / (total_frob - 2.0 * sum(float(K[i][j]) ** 2 for j in range(n)) + 1.0)) for i in range(n)]


def baseline_triadic_only_audit_repro(K: Sequence[Sequence[float]], names: Sequence[str], *, sybil_triadic_threshold: float = 0.5, sybil_clustering_threshold: float = 0.40, bridge_k2_threshold: float = 1.35) -> Dict[str, Tuple[str, ...]]:
    n = len(K)
    A = [[0.0 if i == j else float(K[i][j]) for j in range(n)] for i in range(n)]
    off_deg = [sum(A[i][j] for j in range(n)) for i in range(n)]
    A2 = [[sum(A[i][m] * A[m][j] for m in range(n)) for j in range(n)] for i in range(n)]
    a2_diag = [A2[i][i] for i in range(n)]
    k2_diag = [1.0 + v for v in a2_diag]
    a3_diag = [sum(A[i][m] * A2[m][i] for m in range(n)) for i in range(n)]
    syb, brg, nov = [], [], []
    for i in range(n):
        wedge = off_deg[i] ** 2 - a2_diag[i]
        ci = (a3_diag[i] / wedge) if wedge > 1e-18 else 0.0
        if a3_diag[i] >= sybil_triadic_threshold and ci >= sybil_clustering_threshold:
            syb.append(names[i])
        elif k2_diag[i] >= bridge_k2_threshold:
            brg.append(names[i])
        else:
            nov.append(names[i])
    return {"sybil_flagged": tuple(syb), "iai_bridges": tuple(brg), "orthogonal_novel": tuple(nov)}


def canonical_showcase_corpus_v592() -> List[CandidateSpecV592]:
    return [
        CandidateSpecV592("op_binary_search", "def f(arr, target):\n    lo, hi = 0, len(arr) - 1\n    while lo <= hi:\n        mid = (lo + hi) // 2\n        if arr[mid] == target:\n            return mid\n        if arr[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid - 1\n    return -1\n", 0.98, "diverse", "ops/binary_search.py"),
        CandidateSpecV592("op_gcd_euclid", "def f(a, b):\n    while b != 0:\n        a, b = b, a % b\n    return abs(a)\n", 0.99, "diverse", "ops/gcd_euclid.py"),
        CandidateSpecV592("op_horner_poly", "def f(coeffs, x):\n    acc = 0.0\n    for c in coeffs:\n        acc = acc * x + c\n    return acc\n", 0.95, "diverse", "ops/horner_poly.py"),
        CandidateSpecV592("op_interval_clamp", "def f(val, lo, hi):\n    if val < lo:\n        return lo\n    if val > hi:\n        return hi\n    return val\n", 0.94, "diverse", "ops/interval_clamp.py"),
        CandidateSpecV592("op_prefix_xor", "def f(nums):\n    out = [0]\n    for v in nums:\n        out.append(out[-1] ^ v)\n    return out\n", 0.92, "diverse", "ops/prefix_xor.py"),
        CandidateSpecV592("op_dict_invert", "def f(mapping):\n    inv = {}\n    for k, v in mapping.items():\n        inv.setdefault(v, []).append(k)\n    return inv\n", 0.91, "diverse", "ops/dict_invert.py"),
        CandidateSpecV592("op_matrix_trace", "def f(mat):\n    return sum(mat[i][i] for i in range(len(mat)))\n", 0.96, "diverse", "ops/matrix_trace.py"),
        CandidateSpecV592("op_rle_encode", "def f(seq):\n    if not seq:\n        return []\n    runs = []\n    cur, cnt = seq[0], 1\n    for item in seq[1:]:\n        if item == cur:\n            cnt += 1\n        else:\n            runs.append((cur, cnt))\n            cur, cnt = item, 1\n    runs.append((cur, cnt))\n    return runs\n", 0.93, "diverse", "ops/rle_encode.py"),
        CandidateSpecV592("sybil_horner_clone_a", "def g(weights, z):\n    total = 0.0\n    for w in weights:\n        total = total * z + w\n    return total\n", 0.95, "sybil_clone", "ops/sybil_a.py"),
        CandidateSpecV592("sybil_horner_clone_b", "def h(poly, pt):\n    res = 0.0\n    for term in poly:\n        res = res * pt + term\n    return res\n", 0.95, "sybil_clone", "ops/sybil_b.py"),
        CandidateSpecV592("sybil_horner_clone_c", "def eval_p(arr_c, xv):\n    s = 0.0\n    for item in arr_c:\n        s = s * xv + item\n    return s\n", 0.95, "sybil_clone", "ops/sybil_c.py"),
    ]
