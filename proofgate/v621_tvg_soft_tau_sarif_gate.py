# SPDX-License-Identifier: MIT
"""ProofGate-Live Cloud Run /v1/audit/v62/tvg-sarif Standalone Gate (TVG Policy v6.2.1).

Package : FLEX-202611281252-EF3BE4 | Topic : KONU-4-ONCU-ARGE-VITRIN
Default : soft tau = 0.65, sybil_clustering_threshold (C_i) = 0.33, fail-closed PSD guard.
Zero external dependencies; KURAL-3 compliant (0 ASCII-36 bytes, USD only).
"""
from __future__ import annotations

import ast
from collections import Counter
import copy
import hashlib
import json
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple
from urllib.parse import parse_qs, unquote, urlparse

from .muhur_rfc6962 import canonical_json_bytes

MODULE_VERSION_V62 = "6.2.0"
TVG_POLICY_VERSION_V621 = "6.2.1"
WORK_ITEM_V62 = "FLEX-202611281046-46ECAA"
WORK_ITEM_UPGRADE_V621 = "FLEX-202611281252-EF3BE4"
DEFAULT_SOFT_TAU_V621 = 0.65
DEFAULT_TAU_MODE_V621 = "soft"
DEFAULT_SYBIL_CLUSTERING_V621 = 0.33
DEFAULT_DYADIC_CLONE_SIM_V621 = 0.90
PSD_MIN_EIG_TOL_V621 = -1e-7
MAX_HTTP_BODY_BYTES_V621 = 262_144
MAX_CANDIDATES_V621 = 256

STRICT_HTTP_HEADERS_V621: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

_FORBIDDEN_CTRL = frozenset(
    list(range(0x00, 0x20))
    + [0x7F, 0x200E, 0x200F, 0x202A, 0x202B, 0x202C, 0x202D, 0x202E, 0x2066, 0x2067, 0x2068, 0x2069]
)

TVG_V621_RULES: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-TVG-001",
        "name": "SybilCliqueOrDyadicClone",
        "shortDescription": {
            "text": "Sybil AST clone clique or dyadic duplicate suppressing Vendi diversity (v6.2.1 soft tau=0.65, C_i>=0.33)"
        },
        "defaultConfiguration": {"level": "error"},
    },
    {
        "id": "PG-TVG-002",
        "name": "ZeroDemandInvalidCandidate",
        "shortDescription": {"text": "Geometrically novel candidate blocked by zero task validity (Demand == 0)"},
        "defaultConfiguration": {"level": "warning"},
    },
    {
        "id": "PG-TVG-003",
        "name": "LowPoolVendiDiversity",
        "shortDescription": {"text": "Aggregate pool order-2 Vendi Score (VS_2) fell below configured min_vs2 threshold"},
        "defaultConfiguration": {"level": "error"},
    },
)


def sanitize_tvg_v621_uri(raw_uri: Any, fallback: str = "candidate.py", *, strict: bool = False) -> str:
    def _fail(msg: str) -> str:
        if strict:
            raise ValueError(msg)
        return fallback

    if not isinstance(raw_uri, str) or not raw_uri.strip():
        return _fail("REJECT_SARIF_EMPTY_URI")
    if raw_uri.encode("utf-8").count(36) != 0:
        return _fail("REJECT_SARIF_CHR36_URI")
    if any(ord(ch) in _FORBIDDEN_CTRL for ch in raw_uri):
        return _fail("REJECT_SARIF_CTRL_OR_BIDI_URI")
    cur = raw_uri.strip()
    converged = False
    for _ in range(16):
        nxt = unquote(cur)
        if nxt.encode("utf-8").count(36) != 0 or any(ord(ch) in _FORBIDDEN_CTRL for ch in nxt):
            return _fail("REJECT_SARIF_DECODED_CTRL_OR_CHR36")
        if nxt == cur:
            converged = True
            break
        cur = nxt
    if not converged or "%" in cur or "\\" in cur or ":" in cur or "?" in cur or "#" in cur or cur.startswith("/"):
        return _fail("REJECT_SARIF_UNSAFE_URI")
    parts: List[str] = []
    for seg in cur.split("/"):
        if seg in ("", "."):
            continue
        if seg == ".." or seg.startswith("-"):
            return _fail("REJECT_SARIF_TRAVERSAL_URI")
        parts.append(seg)
    if not parts:
        return _fail("REJECT_SARIF_EMPTY_CANONICAL_URI")
    clean = "/".join(parts)
    return _fail("REJECT_SARIF_OVERSIZED_URI") if len(clean) > 256 else clean


def _bind_match_pat(pat: ast.pattern, bind_fn: Any) -> None:
    if isinstance(pat, ast.MatchAs):
        if pat.name is not None:
            bind_fn(pat.name)
        if pat.pattern is not None:
            _bind_match_pat(pat.pattern, bind_fn)
    elif isinstance(pat, ast.MatchStar):
        if pat.name is not None:
            bind_fn(pat.name)
    elif isinstance(pat, ast.MatchSequence):
        for sub in pat.patterns:
            _bind_match_pat(sub, bind_fn)
    elif isinstance(pat, ast.MatchMapping):
        for sub in pat.patterns:
            _bind_match_pat(sub, bind_fn)
        if pat.rest is not None:
            bind_fn(pat.rest)
    elif isinstance(pat, ast.MatchClass):
        for sub in pat.patterns:
            _bind_match_pat(sub, bind_fn)
        for sub in pat.kwd_patterns:
            _bind_match_pat(sub, bind_fn)
    elif isinstance(pat, ast.MatchOr):
        for sub in pat.patterns:
            _bind_match_pat(sub, bind_fn)


def canonicalize_ast_scope_stack_v621(source: str) -> Counter[str]:
    tree = copy.deepcopy(ast.parse(source))
    scope_stack: List[Dict[str, str]] = [{}]

    def _bind(nm: str, force_local: bool = False) -> str:
        cur = scope_stack[-1]
        if nm in cur:
            return cur[nm]
        if not force_local:
            for sc in reversed(scope_stack[:-1]):
                if nm in sc:
                    return sc[nm]
        tok = f"v_{len(scope_stack) - 1}_{len(cur)}"
        cur[nm] = tok
        return tok

    def _resolve(nm: str) -> str:
        for sc in reversed(scope_stack):
            if nm in sc:
                return sc[nm]
        return f"ext:{nm}"

    def _bind_target(tgt: ast.AST) -> None:
        if isinstance(tgt, ast.Name) and isinstance(tgt.ctx, ast.Store):
            _bind(tgt.id)
        elif isinstance(tgt, (ast.Tuple, ast.List, ast.Starred)):
            for ch in ast.iter_child_nodes(tgt):
                _bind_target(ch)

    tokens: Counter[str] = Counter()

    def _walk(nd: ast.AST, parent_tag: str) -> None:
        if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
            scope_stack.append({})
            all_args = list(nd.args.posonlyargs) + list(nd.args.args) + list(nd.args.kwonlyargs)
            if nd.args.vararg is not None:
                all_args.append(nd.args.vararg)
            if nd.args.kwarg is not None:
                all_args.append(nd.args.kwarg)
            for a in all_args:
                _bind(a.arg, force_local=True)
            tag = f"Func:{len(all_args)}"
            tokens["Node:Func"] += 1
            tokens[f"{parent_tag}->{tag}"] += 1
            for d in nd.args.defaults:
                _walk(d, tag)
            for kd in nd.args.kw_defaults:
                if kd is not None:
                    _walk(kd, tag)
            for st in nd.body:
                if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant):
                    continue
                if isinstance(st, ast.Pass):
                    continue
                _walk(st, tag)
            scope_stack.pop()
            return
        if isinstance(nd, ast.Lambda):
            scope_stack.append({})
            l_args = list(nd.args.posonlyargs) + list(nd.args.args) + list(nd.args.kwonlyargs)
            if nd.args.vararg is not None:
                l_args.append(nd.args.vararg)
            if nd.args.kwarg is not None:
                l_args.append(nd.args.kwarg)
            for a in l_args:
                _bind(a.arg, force_local=True)
            tag = f"Lambda:{len(l_args)}"
            tokens[f"{parent_tag}->{tag}"] += 1
            _walk(nd.body, tag)
            scope_stack.pop()
            return
        if isinstance(nd, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            enclosing = scope_stack[-1]
            scope_stack.append({})
            tag = type(nd).__name__
            tokens[f"{parent_tag}->{tag}"] += 1
            for gen in nd.generators:
                _bind_target(gen.target)
                _walk(gen.iter, tag)
                for cond in gen.ifs:
                    _walk(cond, tag)
            for sub in ast.walk(nd):
                if isinstance(sub, ast.NamedExpr) and isinstance(sub.target, ast.Name):
                    nm = sub.target.id
                    if nm not in enclosing:
                        enclosing[nm] = f"v_{len(scope_stack) - 2}_{len(enclosing)}"
                    scope_stack[-1][nm] = enclosing[nm]
            if isinstance(nd, ast.DictComp):
                _walk(nd.key, tag)
                _walk(nd.value, tag)
            else:
                _walk(nd.elt, tag)
            scope_stack.pop()
            return
        if isinstance(nd, ast.NamedExpr):
            _bind_target(nd.target)
            tokens["Node:NamedExpr"] += 1
            tokens[f"{parent_tag}->NamedExpr"] += 1
            _walk(nd.target, "NamedExpr")
            _walk(nd.value, "NamedExpr")
            return
        if isinstance(nd, ast.Match):
            tokens["Node:Match"] += 1
            tokens[f"{parent_tag}->Match"] += 1
            _walk(nd.subject, "Match")
            for mc in nd.cases:
                _bind_match_pat(mc.pattern, _bind)
                tokens["Match->match_case"] += 1
                _walk(mc.pattern, "match_case")
                if mc.guard is not None:
                    _walk(mc.guard, "match_case")
                for st in mc.body:
                    _walk(st, "match_case")
            return
        if isinstance(nd, ast.MatchAs):
            tok = _bind(nd.name) if nd.name is not None else "_"
            tokens[f"{parent_tag}->MatchAs:{tok}"] += 1
            if nd.pattern is not None:
                _walk(nd.pattern, "MatchAs")
            return
        if isinstance(nd, ast.MatchStar):
            tok = _bind(nd.name) if nd.name is not None else "_"
            tokens[f"{parent_tag}->MatchStar:{tok}"] += 1
            return
        if isinstance(nd, ast.Assign):
            for t in nd.targets:
                _bind_target(t)
        elif isinstance(nd, ast.AnnAssign) and nd.target is not None:
            _bind_target(nd.target)
        elif isinstance(nd, ast.AugAssign):
            _bind_target(nd.target)
        elif isinstance(nd, ast.For):
            _bind_target(nd.target)
        if isinstance(nd, ast.Name):
            nm_tok = _bind(nd.id) if isinstance(nd.ctx, ast.Store) else _resolve(nd.id)
            tokens[f"Name:{type(nd.ctx).__name__}"] += 1
            tokens[f"{parent_tag}->Name:{nm_tok}"] += 1
            return
        if isinstance(nd, ast.Constant):
            tokens[f"Const:{type(nd.value).__name__}"] += 1
            tokens[f"{parent_tag}->Const:{type(nd.value).__name__}:{nd.value!r}"] += 1
            return
        cur_tag = type(nd).__name__
        tokens[f"Node:{cur_tag}"] += 1
        tokens[f"{parent_tag}->{cur_tag}"] += 1
        for ch in ast.iter_child_nodes(nd):
            _walk(ch, cur_tag)

    _walk(tree, "Root")
    return tokens


def _build_gram(sources: Sequence[str]) -> List[List[float]]:
    ms = [canonicalize_ast_scope_stack_v621(s) for s in sources]
    n = len(ms)
    K = [[1.0] * n for _ in range(n)]
    for i in range(n):
        mi = ms[i]
        for j in range(i + 1, n):
            mj = ms[j]
            keys = set(mi.keys()) | set(mj.keys())
            num = sum(min(mi.get(k, 0), mj.get(k, 0)) for k in keys)
            den = sum(max(mi.get(k, 0), mj.get(k, 0)) for k in keys)
            K[i][j] = K[j][i] = (float(num) / float(den)) if den > 0 else 1.0
    return K


def _validate_and_jacobi_psd(K: Sequence[Sequence[float]], names: Sequence[str], demands: Sequence[float]) -> Tuple[List[float], float]:
    n = len(K)
    if n == 0 or len(names) != n or len(demands) != n:
        raise ValueError("Dimension mismatch in K, names, or demands")
    for i in range(n):
        if not isinstance(K[i], (list, tuple)) or len(K[i]) != n:
            raise ValueError("K must be square")
        dv = float(demands[i])
        if not math.isfinite(dv) or dv < 0.0:
            raise ValueError("Invalid demand value")
        if not math.isfinite(float(K[i][i])) or abs(float(K[i][i]) - 1.0) > 1e-6:
            raise ValueError("Diagonal entries of K must equal 1.0")
        for j in range(n):
            v = float(K[i][j])
            if not math.isfinite(v) or v < -1.0 - 1e-6 or v > 1.0 + 1e-6:
                raise ValueError("Matrix entries out of [-1, 1] range")
    for i in range(n):
        for j in range(i + 1, n):
            if abs(float(K[i][j]) - float(K[j][i])) > 1e-6:
                raise ValueError("Asymmetric similarity matrix K")
    if n == 1:
        return [1.0], 1.0
    A = [list(map(float, row)) for row in K]
    for _ in range(60):
        off_sq = sum(A[i][j] * A[i][j] for i in range(n) for j in range(i + 1, n))
        if math.sqrt(2.0 * off_sq) < 1e-13:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < 1e-15:
                    continue
                app, aqq = A[p][p], A[q][q]
                tau_j = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau_j + math.hypot(1.0, tau_j))) if tau_j >= 0.0 else (-1.0 / (-tau_j + math.hypot(1.0, tau_j)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = A[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = A[k][p], A[k][q]
                        A[k][p] = A[p][k] = c * akp - s * akq
                        A[k][q] = A[q][k] = s * akp + c * akq
    raw = sorted([A[i][i] for i in range(n)], reverse=True)
    min_eig = min(raw)
    if min_eig < PSD_MIN_EIG_TOL_V621:
        raise ValueError(f"Non-PSD similarity matrix rejected: lambda_min={min_eig:.8f}")
    return [max(0.0, ev) for ev in raw], min_eig


def evaluate_tvg_v621_payload(req_obj: Mapping[str, Any]) -> Dict[str, Any]:
    tau = float(req_obj.get("tau", DEFAULT_SOFT_TAU_V621))
    tau_mode = str(req_obj.get("tau_mode", DEFAULT_TAU_MODE_V621)).strip().lower()
    if not math.isfinite(tau) or tau < 0.0 or tau >= 1.0 or tau_mode not in ("soft", "hard"):
        raise ValueError("Invalid tau or tau_mode")
    c_thr = float(req_obj.get("sybil_clustering_threshold", DEFAULT_SYBIL_CLUSTERING_V621))
    dyadic_thr = float(req_obj.get("dyadic_clone_threshold", DEFAULT_DYADIC_CLONE_SIM_V621))
    min_vs2 = float(req_obj.get("min_vs2", 2.5))
    require_zero_sybils = bool(req_obj.get("require_zero_sybils", True))
    default_uri = sanitize_tvg_v621_uri(req_obj.get("artifact_uri", "candidate.py"))

    if "K" in req_obj and req_obj.get("K") is not None:
        K = req_obj["K"]
        names = [str(x) for x in req_obj.get("names", [])]
        demands = [float(x) for x in req_obj.get("demands", [])]
        role_tags = [str(x) for x in req_obj.get("role_tags", ["candidate"] * len(names))]
        uris = [default_uri] * len(names)
        lines = list(range(1, len(names) + 1))
    else:
        cands = req_obj.get("candidates")
        if not isinstance(cands, list) or not cands or len(cands) > MAX_CANDIDATES_V621:
            raise ValueError("candidates must be a non-empty list up to 256 items")
        names, sources, demands, role_tags, uris, lines = [], [], [], [], [], []
        for idx, c in enumerate(cands, start=1):
            if not isinstance(c, Mapping) or not isinstance(c.get("name"), str) or not isinstance(c.get("source"), str):
                raise ValueError("Each candidate requires string 'name' and 'source'")
            src = c["source"]
            if chr(36) in src:
                raise ValueError("KURAL-3 violation in candidate source")
            names.append(c["name"].strip())
            sources.append(src)
            demands.append(float(c.get("demand", 1.0)))
            role_tags.append(str(c.get("role_tag", "candidate")))
            uris.append(sanitize_tvg_v621_uri(c.get("artifact_uri", default_uri), fallback=default_uri))
            lines.append(max(1, int(c.get("start_line", idx) or idx)))
        K = _build_gram(sources)

    n = len(K)
    eigs, min_eig = _validate_and_jacobi_psd(K, names, demands)
    tr = sum(eigs)
    ent = -sum((ev / tr) * math.log(ev / tr) for ev in eigs if tr > 0.0 and (ev / tr) > 1e-15)
    vs1 = math.exp(ent) if tr > 0.0 else 0.0
    fb = sum(float(K[i][j]) * float(K[i][j]) for i in range(n) for j in range(n))
    vs2 = (float(n * n) / fb) if fb > 0.0 else 0.0

    vas2: List[float] = []
    for i in range(n):
        if n <= 1:
            vas2.append(0.0)
        else:
            rsq = sum(float(K[i][j]) * float(K[i][j]) for j in range(n))
            lfb = fb - 2.0 * rsq + 1.0
            vas2.append(vs2 - ((float((n - 1) * (n - 1)) / lfb) if lfb > 0.0 else 0.0))

    A_raw = [[0.0 if i == j else float(K[i][j]) for j in range(n)] for i in range(n)]
    A2_raw = [[sum(A_raw[i][m] * A_raw[m][j] for m in range(n)) for j in range(n)] for i in range(n)]
    raw_a3 = [max(0.0, sum(A_raw[i][m] * A2_raw[m][i] for m in range(n))) for i in range(n)]
    raw_k2 = [1.0 + A2_raw[i][i] for i in range(n)]
    raw_c: List[float] = []
    for i in range(n):
        od = sum(A_raw[i])
        wd = od * od - A2_raw[i][i]
        raw_c.append((raw_a3[i] / wd) if wd > 1e-30 else 0.0)

    scale = 1.0 - tau
    A_s = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            v = float(K[i][j])
            if v >= tau:
                w = v if tau_mode == "hard" else ((v - tau) / scale)
                A_s[i][j] = A_s[j][i] = w
    A2_s = [[sum(A_s[i][m] * A_s[m][j] for m in range(n)) for j in range(n)] for i in range(n)]
    soft_a3 = [max(0.0, sum(A_s[i][m] * A2_s[m][i] for m in range(n))) for i in range(n)]
    soft_c: List[float] = []
    for i in range(n):
        od = sum(A_s[i])
        wd = od * od - A2_s[i][i]
        soft_c.append((soft_a3[i] / wd) if wd > 1e-18 else 0.0)

    sybil_flagged: List[str] = []
    iai_bridges: List[str] = []
    orthogonal_novel: List[str] = []
    attributions: List[Dict[str, Any]] = []
    sarif_results: List[Dict[str, Any]] = []

    for i in range(n):
        peers = [float(K[i][j]) for j in range(n) if j != i]
        mx_peer = max(peers, default=0.0)
        defens = max(0.0, 1.0 - mx_peer)
        gap = max(0.0, min(1.0, demands[i])) * defens
        spokes = sum(1 for v in peers if v >= 0.35)
        if (mx_peer >= dyadic_thr) or (soft_c[i] >= c_thr):
            cls_tag = "SYBIL_CLIQUE_MEMBER"
            sybil_flagged.append(names[i])
            msg = (
                f"Candidate '{names[i]}' flagged as SYBIL_CLIQUE_MEMBER "
                f"(soft_C_i={soft_c[i]:.4f}, soft_T_i={soft_a3[i]:.4f}, tau={tau:.2f}, VAS_2={vas2[i]:.4f})."
            )
            fp = hashlib.sha256(f"PG-TVG-001|{uris[i]}|{names[i]}|{soft_c[i]:.6f}".encode("utf-8")).hexdigest()
            sarif_results.append(
                {
                    "ruleId": "PG-TVG-001",
                    "level": "error",
                    "message": {"text": msg},
                    "locations": [{"physicalLocation": {"artifactLocation": {"uri": uris[i]}, "region": {"startLine": lines[i], "startColumn": 1}}}],
                    "partialFingerprints": {"primaryLocationLineHash": f"{fp[:32]}:{lines[i]}", "tvgSha256": fp},
                }
            )
        elif spokes >= 2 and raw_k2[i] >= 1.35 and soft_c[i] < c_thr:
            cls_tag = "IAI_BRIDGE_OPERATOR"
            iai_bridges.append(names[i])
        else:
            cls_tag = "ORTHOGONAL_NOVEL"
            orthogonal_novel.append(names[i])
        if cls_tag != "SYBIL_CLIQUE_MEMBER" and demands[i] <= 0.0:
            msg = f"Candidate '{names[i]}' blocked by Demand=0.0."
            fp = hashlib.sha256(f"PG-TVG-002|{uris[i]}|{names[i]}".encode("utf-8")).hexdigest()
            sarif_results.append(
                {
                    "ruleId": "PG-TVG-002",
                    "level": "warning",
                    "message": {"text": msg},
                    "locations": [{"physicalLocation": {"artifactLocation": {"uri": uris[i]}, "region": {"startLine": lines[i], "startColumn": 1}}}],
                    "partialFingerprints": {"primaryLocationLineHash": f"{fp[:32]}:{lines[i]}", "tvgSha256": fp},
                }
            )
        attributions.append(
            {
                "name": names[i],
                "role_tag": role_tags[i],
                "classification": cls_tag,
                "demand": round(demands[i], 6),
                "defensibility": round(defens, 6),
                "gap_score": round(gap, 6),
                "soft_triadic_clustering": round(soft_c[i], 6),
                "soft_a3_diag": round(soft_a3[i], 6),
                "triadic_clustering": round(raw_c[i], 6),
                "a3_diag": round(raw_a3[i], 6),
                "vas_2": round(vas2[i], 6),
                "max_peer_similarity": round(mx_peer, 6),
            }
        )

    if vs2 < min_vs2:
        p_uri = uris[0] if uris else default_uri
        msg = f"Pool order-2 Vendi Score VS_2={vs2:.4f} is below min_vs2={min_vs2:.4f} (n={n})."
        fp = hashlib.sha256(f"PG-TVG-003|{p_uri}|{vs2:.6f}|{min_vs2:.6f}".encode("utf-8")).hexdigest()
        sarif_results.append(
            {
                "ruleId": "PG-TVG-003",
                "level": "error",
                "message": {"text": msg},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": p_uri}, "region": {"startLine": 1, "startColumn": 1}}}],
                "partialFingerprints": {"primaryLocationLineHash": f"{fp[:32]}:1", "tvgSha256": fp},
            }
        )

    passed = ((len(sybil_flagged) == 0) if require_zero_sybils else True) and (vs2 >= min_vs2)
    receipt_seed = canonical_json_bytes(
        {
            "n": n,
            "tvg_policy_version": TVG_POLICY_VERSION_V621,
            "tau": round(tau, 6),
            "tau_mode": tau_mode,
            "sybil_clustering_threshold": round(c_thr, 6),
            "vs_1": round(vs1, 8),
            "vs_2": round(vs2, 8),
            "sybil_flagged": sybil_flagged,
            "results_count": len(sarif_results),
        }
    )
    receipt_sha = hashlib.sha256(receipt_seed).hexdigest()
    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "oasisSarifSchemaUri": "https://json.schemastore.org/sarif-2.1.0.json",
            "engineVersion": MODULE_VERSION_V62,
            "tvgPolicyVersion": TVG_POLICY_VERSION_V621,
            "defaultTau": round(tau, 6),
            "defaultTauMode": tau_mode,
            "sybilClusteringThreshold": round(c_thr, 6),
            "workItemId": WORK_ITEM_V62,
            "workItemUpgradeId": WORK_ITEM_UPGRADE_V621,
            "kural3ZeroChr36": True,
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "proofgate-tvg-v62",
                        "version": MODULE_VERSION_V62,
                        "semanticVersion": TVG_POLICY_VERSION_V621,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": list(TVG_V621_RULES),
                    }
                },
                "columnKind": "utf16CodeUnits",
                "properties": {
                    "receipt_sha256": receipt_sha,
                    "tvg_policy_version": TVG_POLICY_VERSION_V621,
                    "tau": round(tau, 6),
                    "tau_mode": tau_mode,
                    "sybil_clustering_threshold": round(c_thr, 6),
                    "min_eigenvalue": round(min_eig, 8),
                    "vs_1": round(vs1, 6),
                    "vs_2": round(vs2, 6),
                },
                "results": sarif_results,
            }
        ],
    }
    return {
        "passed": passed,
        "verdict": "PASS" if passed else "BLOCK",
        "module_version": MODULE_VERSION_V62,
        "tvg_policy_version": TVG_POLICY_VERSION_V621,
        "tau": round(tau, 6),
        "tau_mode": tau_mode,
        "sybil_clustering_threshold": round(c_thr, 6),
        "min_eigenvalue": round(min_eig, 8),
        "pool_size": n,
        "vs_1": round(vs1, 6),
        "vs_2": round(vs2, 6),
        "sybil_flagged": sybil_flagged,
        "iai_bridges": iai_bridges,
        "orthogonal_novel": orthogonal_novel,
        "attributions": attributions,
        "receipt_sha256": receipt_sha,
        "sarif": sarif_doc,
        "sarif_v210": sarif_doc,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }


def handle_v621_tvg_sarif_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS_V621, "Content-Type": "application/json; charset=utf-8"}
    if path == "/v1/audit/v62/health":
        if method.upper() != "GET":
            return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
        return 200, jhdr, canonical_json_bytes(
            {
                "status": "ok",
                "service": "proofgate-live",
                "endpoint": "/v1/audit/v62/tvg-sarif",
                "module_version": MODULE_VERSION_V62,
                "tvg_policy_version": TVG_POLICY_VERSION_V621,
                "work_item": WORK_ITEM_V62,
                "work_item_upgrade": WORK_ITEM_UPGRADE_V621,
                "default_tau": DEFAULT_SOFT_TAU_V621,
                "default_tau_mode": DEFAULT_TAU_MODE_V621,
                "default_sybil_clustering_threshold": DEFAULT_SYBIL_CLUSTERING_V621,
                "fail_closed_psd": True,
                "pep634_pep572_aware": True,
                "rules": [r["id"] for r in TVG_V621_RULES],
                "kural3_chr36_bytes": 0,
                "currency": "USD",
            }
        )
    if method.upper() != "POST":
        return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, canonical_json_bytes({"error": "UNSUPPORTED_MEDIA_TYPE"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES_V621:
        return 413, jhdr, canonical_json_bytes({"error": "CONTENT_TOO_LARGE"})
    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError):
        return 400, jhdr, canonical_json_bytes({"error": "BAD_JSON_OR_UTF8"})
    if not isinstance(req_obj, Mapping):
        return 400, jhdr, canonical_json_bytes({"error": "INVALID_SCHEMA"})
    if "artifact_uri" in req_obj:
        try:
            sanitize_tvg_v621_uri(req_obj["artifact_uri"], strict=True)
        except ValueError as exc:
            return 422, jhdr, canonical_json_bytes({"verdict": "BLOCK", "error": str(exc)})
    try:
        res = evaluate_tvg_v621_payload(req_obj)
    except (ValueError, SyntaxError) as exc:
        return 422, jhdr, canonical_json_bytes({"verdict": "BLOCK", "error": str(exc)})
    st = 200 if res["passed"] else 422
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or ("sarif" if path.endswith("/sarif") else "json")).strip().lower()
    if fmt == "sarif":
        return st, {**STRICT_HTTP_HEADERS_V621, "Content-Type": "application/sarif+json; charset=utf-8"}, canonical_json_bytes(res["sarif"])
    return st, jhdr, canonical_json_bytes(res)
