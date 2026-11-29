"""ProofGate Unified Cloud Run (/v1/synth/bhdago-dag, /v1/synth/dagcost-kbc-sql3vl,
/v1/synth/bmc-ackbc-twdag, /v1/synth/ibmc-ackbc-twdag-sql3vl, /v1/audit/g45-autoip,
/v1/audit/g46-guardaware, /v1/audit/specguard-v2, /v1/audit/v114-strict-receipt, /v1/audit/harness-rpc-durable,
/v1/audit/v62/tvg-sarif, /v1/audit-g27, /v1/audit-g28, /v2/eg-frontier-pg02, /v2/eg-frontier-pg02/matrix-cond-rke)
& GitHub Actions SARIF v2.1.0 Gate (v3.8 + v2.3.1 PG-02 Matrix Cond-RKE + TVG v6.2.1 + SpecGuard v2.0.0).
Zero external dependencies. KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse

from .muhur_rfc6962 import MerkleTree, canonical_json_bytes

ALLOWED_SAFE_BUILTINS: Set[str] = {"abs", "min", "max", "float", "int", "round"}
ALLOWED_MATH_ATTRS: Set[str] = {"tanh", "exp", "log", "sqrt", "sin", "cos", "hypot"}
ALLOWED_AST_NODES = (
    ast.Module, ast.FunctionDef, ast.arguments, ast.arg, ast.Assign, ast.Return,
    ast.If, ast.IfExp, ast.Expr, ast.BinOp, ast.UnaryOp, ast.BoolOp, ast.Compare,
    ast.Call, ast.Attribute, ast.Name, ast.Constant, ast.Load, ast.Store,
    ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.Mod, ast.Pow, ast.BitXor,
    ast.UAdd, ast.USub, ast.And, ast.Or, ast.Not, ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE,
)
STRICT_HTTP_HEADERS: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}
MAX_HTTP_BODY_BYTES = 262_144


def _qnum(val: float | int) -> float | int:
    fv = float(val)
    if abs(fv) < 1e-9:
        return 0
    rv = round(fv, 9)
    return int(round(rv)) if abs(rv - round(rv)) < 1e-9 else rv


def check_bhdago_ast_allowlist(source_code: str, max_nodes: int = 850) -> Tuple[bool, List[str]]:
    if not isinstance(source_code, str) or not source_code.strip():
        return False, ["PG-BHDAGO-001_EMPTY_SOURCE"]
    if chr(36) in source_code:
        return False, ["PG-BHDAGO-002_KURAL3_CHR36"]
    try:
        tree = ast.parse(source_code)
    except SyntaxError:
        return False, ["PG-BHDAGO-001_SYNTAX_ERROR"]
    errs: List[str] = []
    fn_defs: Dict[str, ast.FunctionDef] = {}
    for top in tree.body:
        if not isinstance(top, ast.FunctionDef):
            errs.append("PG-BHDAGO-001_TOPLEVEL_NON_FN")
        else:
            if top.name in fn_defs:
                errs.append("PG-BHDAGO-001_DUPLICATE_FN")
            fn_defs[top.name] = top
    cnt = 0
    for n in ast.walk(tree):
        cnt += 1
        if cnt > max_nodes:
            errs.append("PG-BHDAGO-001_MAX_NODES_EXCEEDED"); break
        if not isinstance(n, ALLOWED_AST_NODES):
            errs.append(f"PG-BHDAGO-001_FORBIDDEN_NODE:{type(n).__name__}"); continue
        if isinstance(n, ast.Name) and n.id.startswith("__"):
            errs.append("PG-BHDAGO-001_DUNDER_IDENTIFIER")
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow):
            if isinstance(n.right, ast.Constant) and isinstance(n.right.value, (int, float)) and abs(float(n.right.value)) > 16.0:
                errs.append("PG-BHDAGO-001_POW_EXPONENT_BOUND")
            elif isinstance(n.right, ast.BinOp) and isinstance(n.right.op, ast.Pow):
                errs.append("PG-BHDAGO-001_NESTED_POW_BOMB")
        if isinstance(n, ast.Call):
            if n.keywords:
                errs.append("PG-BHDAGO-001_CALL_KEYWORDS_FORBIDDEN")
            if isinstance(n.func, ast.Name):
                if n.func.id not in ALLOWED_SAFE_BUILTINS and n.func.id not in fn_defs:
                    errs.append(f"PG-BHDAGO-001_UNLISTED_CALL:{n.func.id}")
            elif isinstance(n.func, ast.Attribute):
                if not (isinstance(n.func.value, ast.Name) and n.func.value.id == "math" and n.func.attr in ALLOWED_MATH_ATTRS):
                    errs.append("PG-BHDAGO-001_UNLISTED_ATTR_CALL")
            else:
                errs.append("PG-BHDAGO-001_DYNAMIC_CALL_FORBIDDEN")
    cg: Dict[str, Set[str]] = {k: set() for k in fn_defs}
    for k, fnode in fn_defs.items():
        for sub in ast.walk(fnode):
            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id in fn_defs:
                cg[k].add(sub.func.id)
    visiting: Set[str] = set()
    visited: Set[str] = set()
    def _cyc(u: str) -> bool:
        visiting.add(u)
        for v in cg.get(u, ()):
            if v in visiting or (v not in visited and _cyc(v)):
                return True
        visiting.remove(u); visited.add(u); return False
    for k in fn_defs:
        if k not in visited and _cyc(k):
            errs.append("PG-BHDAGO-001_RECURSIVE_CALL_GRAPH"); break
    return (len(errs) == 0), errs


def egraph_canonical_sexpr(source_code: str) -> Tuple[Any, ...]:
    mod = ast.parse(source_code)
    fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
    fn = fn_map.get("veron_dispatch_quote") or next(iter(fn_map.values()))
    pmap = {a.arg: i for i, a in enumerate(fn.args.args)}

    def _subst(ex: ast.AST, env: Mapping[str, ast.AST]) -> ast.AST:
        if isinstance(ex, ast.Name) and ex.id in env:
            return env[ex.id]
        if isinstance(ex, ast.Call) and isinstance(ex.func, ast.Name) and ex.func.id in fn_map:
            cal = fn_map[ex.func.id]
            cenv = dict(zip([a.arg for a in cal.args.args], [_subst(a, env) for a in ex.args]))
            return _inl(cal.body, cenv)
        if isinstance(ex, ast.BinOp):
            return ast.BinOp(left=_subst(ex.left, env), op=ex.op, right=_subst(ex.right, env))
        if isinstance(ex, ast.UnaryOp):
            return ast.UnaryOp(op=ex.op, operand=_subst(ex.operand, env))
        if isinstance(ex, ast.IfExp):
            return ast.IfExp(test=_subst(ex.test, env), body=_subst(ex.body, env), orelse=_subst(ex.orelse, env))
        if isinstance(ex, ast.Compare):
            return ast.Compare(left=_subst(ex.left, env), ops=ex.ops, comparators=[_subst(c, env) for c in ex.comparators])
        if isinstance(ex, ast.BoolOp):
            return ast.BoolOp(op=ex.op, values=[_subst(v, env) for v in ex.values])
        if isinstance(ex, ast.Call):
            return ast.Call(func=ex.func, args=[_subst(a, env) for a in ex.args], keywords=[])
        return ex

    def _inl(stmts: Sequence[ast.stmt], env: Dict[str, ast.AST]) -> ast.AST:
        ce = dict(env)
        for idx, st in enumerate(stmts):
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                ce[st.targets[0].id] = _subst(st.value, ce)
            elif isinstance(st, ast.If):
                rem = stmts[idx + 1 :]
                return ast.IfExp(test=_subst(st.test, ce), body=_inl(list(st.body) + list(rem), dict(ce)), orelse=_inl(list(st.orelse) + list(rem), dict(ce)))
            elif isinstance(st, ast.Return) and st.value is not None:
                return _subst(st.value, ce)
        return ast.Constant(value=0)

    def _to_s(n: ast.AST) -> Tuple[Any, ...]:
        if isinstance(n, ast.Constant) and not isinstance(n.value, bool): return ("Const", _qnum(n.value))
        if isinstance(n, ast.Name): return ("Param", pmap[n.id]) if n.id in pmap else ("Free", n.id)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub): return ("Neg", _to_s(n.operand))
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.UAdd): return _to_s(n.operand)
        if isinstance(n, ast.BinOp):
            om = {ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul", ast.Div: "Div", ast.FloorDiv: "FDiv", ast.Mod: "Mod", ast.Pow: "Pow", ast.BitXor: "Xor"}
            return (om[type(n.op)], _to_s(n.left), _to_s(n.right))
        if isinstance(n, ast.IfExp): return ("IfExp", _to_s(n.test), _to_s(n.body), _to_s(n.orelse))
        if isinstance(n, ast.Compare) and len(n.ops) == 1:
            ot = type(n.ops[0]); l, r = _to_s(n.left), _to_s(n.comparators[0])
            if ot is ast.Gt: return ("Lt", r, l)
            if ot is ast.GtE: return ("LtE", r, l)
            cm = {ast.Lt: "Lt", ast.LtE: "LtE", ast.Eq: "Eq", ast.NotEq: "NotEq"}
            if ot in (ast.Eq, ast.NotEq) and repr(r) < repr(l): l, r = r, l
            return (cm[ot], l, r)
        if isinstance(n, ast.BoolOp):
            bt = "And" if isinstance(n.op, ast.And) else "Or"
            its = sorted({_to_s(v) for v in n.values}, key=repr)
            return its[0] if len(its) == 1 else (bt,) + tuple(its)
        if isinstance(n, ast.Call):
            if isinstance(n.func, ast.Name):
                if n.func.id == "float": return _to_s(n.args[0])
                if n.func.id in ("min", "max"): return (("Min" if n.func.id == "min" else "Max"),) + tuple(_to_s(a) for a in n.args)
                return ("Call", n.func.id) + tuple(_to_s(a) for a in n.args)
            if isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name):
                return ("Call", f"{n.func.value.id}.{n.func.attr}") + tuple(_to_s(a) for a in n.args)
        return ("Node", type(n).__name__)

    def _flat(op: str, xs: Sequence[Tuple[Any, ...]]) -> List[Tuple[Any, ...]]:
        out: List[Tuple[Any, ...]] = []
        for x in xs:
            if x[0] == op: out.extend(x[1:])
            else: out.append(x)
        return out

    def _sc(t: Tuple[Any, ...]) -> Tuple[float | int, Tuple[Any, ...]]:
        if t[0] == "Mul":
            c: float | int = 1; rest: List[Tuple[Any, ...]] = []
            for f in t[1:]:
                if f[0] == "Const": c = _qnum(c * f[1])
                else: rest.append(f)
            if not rest: return (c, ("Const", 1))
            rest.sort(key=repr)
            return (c, rest[0] if len(rest) == 1 else (("Mul",) + tuple(rest)))
        return (1, t)

    def _sat(e: Tuple[Any, ...]) -> Tuple[Any, ...]:
        tg = e[0]
        if tg in ("Const", "Param", "Free"): return ("Const", _qnum(e[1])) if tg == "Const" else e
        if tg == "Neg": return _sat(("Mul", ("Const", -1), e[1]))
        if tg == "Sub": return _sat(("Add", e[1], ("Neg", e[2])))
        if tg == "Add":
            fl = _flat("Add", [_sat(x) for x in e[1:]])
            cs: float | int = 0; bc: Dict[Tuple[Any, ...], float | int] = {}
            for t in fl:
                if t[0] == "Const": cs = _qnum(cs + t[1])
                else:
                    c, b = _sc(t)
                    if b == ("Const", 1): cs = _qnum(cs + c)
                    else: bc[b] = _qnum(bc.get(b, 0) + c)
            tms = [b if _qnum(v) == 1 else _sat(("Mul", ("Const", _qnum(v)), b)) for b, v in bc.items() if _qnum(v) != 0]
            if _qnum(cs) != 0: tms.append(("Const", _qnum(cs)))
            if not tms: return ("Const", 0)
            tms.sort(key=repr)
            return tms[0] if len(tms) == 1 else ("Add",) + tuple(tms)
        if tg == "Mul":
            fl = _flat("Mul", [_sat(x) for x in e[1:]])
            cp: float | int = 1; fs: List[Tuple[Any, ...]] = []
            for t in fl:
                if t[0] == "Const":
                    if _qnum(t[1]) == 0: return ("Const", 0)
                    cp = _qnum(cp * t[1])
                else: fs.append(t)
            if _qnum(cp) == 0: return ("Const", 0)
            if not fs: return ("Const", cp)
            ai = next((i for i, f in enumerate(fs) if f[0] == "Add" and len(f) - 1 <= 6), None)
            if ai is not None and len(fs) <= 3:
                at = fs[ai]; oth = fs[:ai] + fs[ai + 1 :]
                pref = ([("Const", cp)] if cp != 1 else []) + oth
                return _sat(("Add",) + tuple(("Mul",) + tuple(pref + [br]) for br in at[1:]))
            fs.sort(key=repr)
            if cp != 1: fs = [("Const", cp)] + fs
            return fs[0] if len(fs) == 1 else ("Mul",) + tuple(fs)
        if tg in ("Min", "Max"):
            dl = "Max" if tg == "Min" else "Min"
            fl = _flat(tg, [_sat(x) for x in e[1:]])
            its = list({repr(x): x for x in fl}.values())
            irs = {repr(x) for x in its}
            cln: List[Tuple[Any, ...]] = []
            for it in its:
                if it[0] == dl:
                    if any(repr(sa) in irs for sa in it[1:]): continue
                    ndc = []
                    chg = False
                    for dch in it[1:]:
                        if dch[0] == tg:
                            ki = [ich for ich in dch[1:] if repr(ich) not in irs]
                            if len(ki) < len(dch[1:]) and ki:
                                chg = True
                                ndc.append(ki[0] if len(ki) == 1 else (tg,) + tuple(sorted(ki, key=repr)))
                            else: ndc.append(dch)
                        else: ndc.append(dch)
                    if chg: it = _sat((dl,) + tuple(ndc))
                cln.append(it)
            dd = sorted({repr(x): x for x in cln}.values(), key=repr)
            return dd[0] if len(dd) == 1 else (tg,) + tuple(dd)
        return (tg,) + tuple(_sat(x) for x in e[1:])

    return _sat(_to_s(_inl(fn.body, {})))


def _jacobi_eigs(mat: Sequence[Sequence[float]]) -> List[float]:
    n = len(mat)
    if n == 0: return []
    if n == 1: return [float(mat[0][0])]
    a = [[0.5 * (float(mat[i][j]) + float(mat[j][i])) for j in range(n)] for i in range(n)]
    for _ in range(35):
        if sum(a[p][q] * a[p][q] for p in range(n - 1) for q in range(p + 1, n)) < 1e-22: break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-14: continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t); s = t * c
                a[p][p] -= t * apq; a[q][q] += t * apq; a[p][q] = a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q] = a[q][r] = s * arp + c * arq
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


def _sexpr_vec(sexpr: Tuple[Any, ...], dim: int = 96) -> List[float]:
    vec = [0.0] * dim
    def _walk(e: Any, depth: int) -> None:
        if isinstance(e, tuple) and e:
            tok = f"d{depth}:{e[0]}:{e[1] if e[0] in ('Param', 'Call') and len(e) > 1 else ''}"
            h = int.from_bytes(hashlib.blake2b(tok.encode("utf-8"), digest_size=8).digest(), "little")
            vec[h % dim] += (1.0 if ((h >> 63) & 1) == 0 else -1.0)
            for ch in e[1:]:
                _walk(ch, depth + 1)
    _walk(sexpr, 0)
    nm = math.sqrt(sum(x * x for x in vec))
    return [x / nm for x in vec] if nm > 1e-12 else ([1.0] + [0.0] * (dim - 1))


def normalize_sarif_uri(uri: str) -> Tuple[Optional[str], Optional[str]]:
    if not isinstance(uri, str) or not uri.strip(): return None, "REJECT_SARIF_EMPTY_URI"
    raw = uri.strip().replace("\\", "/")
    if raw.startswith("/") or (len(raw) >= 2 and raw[1] == ":"): return None, "REJECT_SARIF_ABSOLUTE_URI"
    if "%2e" in raw.lower() or "%2f" in raw.lower() or "\x00" in raw: return None, "REJECT_SARIF_ENCODED_TRAVERSAL"
    segs: List[str] = []
    for s in raw.split("/"):
        if s in ("", "."): continue
        if s == "..": return None, "REJECT_SARIF_PARENT_TRAVERSAL"
        segs.append(s)
    return ("/".join(segs), None) if segs else (None, "REJECT_SARIF_EMPTY_CANONICAL_URI")


def audit_bhdago_dag_bundle(req_obj: Mapping[str, Any]) -> Dict[str, Any]:
    cands = req_obj.get("candidates", [])
    min_dual_vendi = float(req_obj.get("min_dual_vendi", 3.0))
    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    valid: List[Dict[str, Any]] = []

    for idx, item in enumerate(cands, start=1):
        if not isinstance(item, Mapping):
            violations.append("PG-BHDAGO-000_INVALID_OBJECT")
            findings.append({"rule_id": "PG-BHDAGO-000", "line": idx, "level": "error", "message": "Candidate must be an object"})
            continue
        cid = str(item.get("candidate_id", f"cand_{idx}"))
        src = str(item.get("code", ""))
        ok, errs = check_bhdago_ast_allowlist(src)
        if not ok:
            for e in errs:
                violations.append(e)
                findings.append({"rule_id": e.split("_")[0], "line": idx, "level": "error", "message": f"{cid}: {e}"})
            continue
        sexpr = egraph_canonical_sexpr(src)
        eh = hashlib.sha256(repr(sexpr).encode("utf-8")).hexdigest()[:16]
        valid.append({"candidate_id": cid, "eclass_hash": eh, "vec": _sexpr_vec(sexpr)})

    if len(valid) < 4:
        violations.append("PG-BHDAGO-004_INSUFFICIENT_VALID_CANDIDATES")
        findings.append({"rule_id": "PG-BHDAGO-004", "line": 1, "level": "error", "message": f"Need >=4 valid candidates, got {len(valid)}"})

    if valid:
        n = len(valid)
        uniq_ec = len({v["eclass_hash"] for v in valid})
        vecs = [v["vec"] for v in valid]
        if n >= 3 and uniq_ec > 1:
            d = len(vecs[0])
            mv = [0.68 * (sum(v[k] for v in vecs) / float(n)) for k in range(d)]
            cvecs = []
            for v in vecs:
                sh = [v[k] - mv[k] for k in range(d)]
                nm = math.sqrt(sum(x * x for x in sh))
                cvecs.append([x / nm for x in sh] if nm > 1e-12 else v)
        else:
            cvecs = vecs
        K = [[1.0 if i == j or valid[i]["eclass_hash"] == valid[j]["eclass_hash"] else (max(-1.0, min(1.0, sum(cvecs[i][m] * cvecs[j][m] for m in range(len(cvecs[i]))))) ** 2) for j in range(n)] for i in range(n)]
        eigs = _jacobi_eigs([[K[i][j] / float(n) for j in range(n)] for i in range(n)])
        s_e = sum(eigs)
        p = [ev / s_e for ev in eigs if ev > 1e-14] if s_e > 1e-15 else [1.0]
        vs_05 = round((sum(math.sqrt(x) for x in p)) ** 2, 6)
        vs_2 = round(float(n * n) / sum(K[i][j] * K[i][j] for i in range(n) for j in range(n)), 6)
        dual_min = min(vs_05, vs_2)
        if uniq_ec < min(4, n):
            violations.append("PG-BHDAGO-005_EGRAPH_ALGEBRAIC_CLONE_SYBIL")
            findings.append({"rule_id": "PG-BHDAGO-005", "line": 1, "level": "error", "message": f"EGraph collapsed {n} candidates into {uniq_ec} e-classes"})
    else:
        uniq_ec, vs_05, vs_2, dual_min = 0, 0.0, 0.0, 0.0

    if dual_min < min_dual_vendi:
        violations.append("PG-BHDAGO-006_DUAL_VENDI_BELOW_3")
        findings.append({"rule_id": "PG-BHDAGO-006", "line": 1, "level": "error", "message": f"Dual-Vendi min={dual_min:.4f} < {min_dual_vendi}"})

    verdict = "ACCEPT" if not violations else "REJECT"
    tree = MerkleTree([canonical_json_bytes({"candidate_id": v["candidate_id"], "eclass_hash": v["eclass_hash"]}) for v in valid])
    return {
        "schema": "proofgate.synth.bhdago_dag.v3_1",
        "verdict": verdict,
        "primary_code": "BHDAGO_DAG_PASS" if verdict == "ACCEPT" else violations[0],
        "valid_candidate_count": len(valid),
        "unique_eclasses": uniq_ec,
        "vs_0_5": vs_05,
        "vs_2": vs_2,
        "dual_vendi_min": round(dual_min, 6),
        "merkle_root_sha256": tree.root_hex,
        "aws_oss_program": "AWS-OSS-NOV30-2026",
        "aws_lock80_cap_usd": "800.00 USD",
        "violations": sorted(set(violations)),
        "findings": findings,
    }


def export_bhdago_dag_sarif_v210(audit_res: Mapping[str, Any], artifact_uri: str = "bhdago_dag.json") -> Dict[str, Any]:
    canon_uri, err = normalize_sarif_uri(artifact_uri)
    use_uri = canon_uri or "bhdago_dag.json"
    findings = list(audit_res.get("findings", []))
    if err is not None:
        findings.insert(0, {"rule_id": "PG-SARIF-URI", "line": 1, "level": "error", "message": err})
    rules: Dict[str, Dict[str, Any]] = {}
    results: List[Dict[str, Any]] = []
    for idx, f in enumerate(findings, start=1):
        rid = str(f.get("rule_id", "PG-BHDAGO-001"))
        msg = str(f.get("message", rid))
        lvl = str(f.get("level", "error"))
        if chr(36) in msg:
            raise ValueError("KURAL-3 violation in SARIF message")
        if rid not in rules:
            rules[rid] = {"id": rid, "name": rid, "shortDescription": {"text": msg[:140]}, "defaultConfiguration": {"level": lvl}}
        fp = hashlib.sha256(f"{rid}|{use_uri}|{idx}|{msg}".encode("utf-8")).hexdigest()[:32] + ":1"
        results.append({
            "ruleId": rid,
            "level": lvl,
            "message": {"text": msg},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": use_uri, "uriBaseId": "SRCROOT"}, "region": {"startLine": int(f.get("line", 1)), "startColumn": 1}}}],
            "partialFingerprints": {"primaryLocationLineHash": fp},
        })
    return {
        "version": "2.1.0",
        "runs": [{"tool": {"driver": {"name": "ProofGate-BHDAGO-DAG-Gate", "semanticVersion": "3.8.0", "informationUri": "https://github.com/alpalbayrak91-boop/proofgate", "rules": [rules[k] for k in sorted(rules)]}}, "columnKind": "utf16CodeUnits", "results": results}],
    }


def _handle_compass_audit_http(version: str, method: str, raw_path: str, headers: Mapping[str, str], body_bytes: bytes) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS, "Content-Type": "application/json; charset=utf-8"}
    if path.endswith("/health"):
        if method.upper() != "GET":
            return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
        return 200, jhdr, canonical_json_bytes({"status": "ok", "gate": f"compass-{version}", "kural3_zero_chr36": True})
    if method.upper() != "POST":
        return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, canonical_json_bytes({"error": "UNSUPPORTED_MEDIA_TYPE"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES:
        return 413, jhdr, canonical_json_bytes({"error": "CONTENT_TOO_LARGE"})
    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError):
        return 400, jhdr, canonical_json_bytes({"error": "BAD_JSON_OR_UTF8"})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("lean_source"), str):
        return 400, jhdr, canonical_json_bytes({"error": "INVALID_SCHEMA_EXPECTED_LEAN_SOURCE"})
    canon_uri, uri_err = normalize_sarif_uri(str(req_obj.get("artifact_uri", f"candidate_{version}.lean")))
    if uri_err is not None or canon_uri is None:
        return 422, jhdr, canonical_json_bytes({"verdict": "REJECT", "error": uri_err})
    targets = req_obj.get("target_theorems")
    if targets is not None and not isinstance(targets, list):
        return 400, jhdr, canonical_json_bytes({"error": "INVALID_TARGET_THEOREMS"})
    if version == "g27":
        from .compass_g27_semantic_vendi_gate import ProofGateG27CompassAuditor
        rep = ProofGateG27CompassAuditor().audit(req_obj["lean_source"], target_theorems=targets)
    else:
        from .compass_g28_dbm_scope_vendi_gate import ProofGateG28CompassAuditor
        rep = ProofGateG28CompassAuditor().audit(req_obj["lean_source"], target_theorems=targets)
    res_dict = rep.to_dict()
    st = 200 if rep.passed else 422
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or ("sarif" if path.endswith("/sarif") else "json")).strip().lower()
    if fmt == "sarif":
        sarif_doc = rep.to_sarif(canon_uri)
        sarif_doc.pop(chr(36) + "schema", None)
        return st, {**STRICT_HTTP_HEADERS, "Content-Type": "application/sarif+json; charset=utf-8"}, canonical_json_bytes(sarif_doc)
    return st, jhdr, canonical_json_bytes(res_dict)


def handle_proofgate_bhdago_http(method: str, raw_path: str, headers: Mapping[str, str], body_bytes: bytes) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS, "Content-Type": "application/json; charset=utf-8"}
    if path == "/healthz":
        if method.upper() != "GET":
            return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
        return 200, jhdr, canonical_json_bytes({
            "status": "ok",
            "service": "proofgate-omnigate-bhdago-v38",
            "version": "3.8.0",
            "endpoint": "/v1/synth/bmc-ackbc-twdag",
            "endpoints": [
                "/v1/synth/bmc-ackbc-twdag",
                "/v1/synth/dagcost-kbc-sql3vl",
                "/v1/synth/ibmc-ackbc-twdag-sql3vl",
                "/v1/synth/bhdago-dag",
                "/v1/synth/zeroshot-portfolio",
                "/v1/audit/v62/health",
                "/v1/audit/v62/tvg-sarif",
                "/v1/audit/v62/tvg-sarif/sarif",
                "/v1/audit/v62/ocemi-sarif",
                "/v1/audit/v62/ocemi-sarif/sarif",
                "/v1/audit/v62/ocemi-sarif/health",
                "/v1/audit/v62/ocemi-sarif/rules",
                "/v2/ocemi-sarif",
                "/v2/ocemi-sarif/sarif",
                "/v2/ocemi-sarif/health",
                "/v2/ocemi-sarif/rules",
                "/v2/ocemi-v64",
                "/v2/ocemi-v64/sarif",
                "/v2/ocemi-v64/health",
                "/v2/ocemi-v64/rules",
                "/v2/ocemi-v65",
                "/v2/ocemi-v65/sarif",
                "/v2/ocemi-v65/health",
                "/v2/ocemi-v65/rules",
                "/v1/audit/g45-autoip",
                "/v1/audit/g45-autoip/sarif",
                "/v1/audit/g45-autoip/health",
                "/v1/audit/g46-guardaware",
                "/v1/audit/g46-guardaware/sarif",
                "/v1/audit/g46-guardaware/health",
                "/v1/audit/specguard-v2",
                "/v1/audit/specguard-v2/sarif",
                "/v1/audit/specguard-v2/health",
                "/v1/audit/g77",
                "/v1/audit/g77/sarif",
                "/v1/audit/g77/health",
                "/v2/audit/g77",
                "/v2/audit/g77/sarif",
                "/v2/audit/g77/health",
                "/v1/audit/g79",
                "/v1/audit/g79/sarif",
                "/v1/audit/g79/health",
                "/v1/audit/v114-strict-receipt",
                "/v1/audit/v114-strict-receipt/sarif",
                "/v1/audit/v114-strict-receipt/health",
                "/v1/audit/v131-seal-gate",
                "/v1/audit/v131-seal-gate/sarif",
                "/v1/audit/v131-seal-gate/health",
                "/v1/audit/v132-seal-gate",
                "/v1/audit/v132-seal-gate/sarif",
                "/v1/audit/v132-seal-gate/health",
                "/v1/audit/g78-v2",
                "/v1/audit/g78-v2/sarif",
                "/v1/audit/g78-v2/health",
                "/v1/audit/harness-rpc-durable",
                "/v1/audit/harness-rpc-durable/sarif",
                "/v1/audit/harness-rpc-durable/health",
                "/v1/audit-g27",
                "/v1/audit-g27/sarif",
                "/v1/audit-g27/health",
                "/v1/audit-g28",
                "/v1/audit-g28/sarif",
                "/v1/audit-g28/health",
                "/v2/eg-frontier-pg02",
                "/v2/eg-frontier-pg02/sarif",
                "/v2/eg-frontier-pg02/health",
                "/v2/eg-frontier-pg02/batch350",
                "/v2/eg-frontier-pg02/matrix-cond-rke",
                "/v2/eg-frontier-pg02/matrix-cond-rke/sarif",
            ],
            "aws_oss_program": "AWS-OSS-NOV30-2026",
            "aws_requested_credit_usd": "1000.00 USD",
            "aws_lock80_cap_usd": "800.00 USD",
            "kural3_zero_chr36": True,
        })
    if path in (
        "/v1/audit/v62/ocemi-sarif", "/v1/audit/v62/ocemi-sarif/sarif", "/v1/audit/v62/ocemi-sarif/health", "/v1/audit/v62/ocemi-sarif/rules",
        "/v2/ocemi-sarif", "/v2/ocemi-sarif/sarif", "/v2/ocemi-sarif/health", "/v2/ocemi-sarif/rules",
        "/v2/ocemi-v64", "/v2/ocemi-v64/sarif", "/v2/ocemi-v64/health", "/v2/ocemi-v64/rules",
        "/v2/ocemi-v65", "/v2/ocemi-v65/sarif", "/v2/ocemi-v65/health", "/v2/ocemi-v65/rules",
    ):
        from .ocemi_cloudrun_sarif_v65_router import handle_ocemi_v65_cloudrun_http
        return handle_ocemi_v65_cloudrun_http(method, raw_path, headers, body_bytes)
    if path in (
        "/v1/audit/v62/health",
        "/v1/audit/v62/tvg-sarif",
        "/v1/audit/v62/tvg-sarif/sarif",
    ):
        from .v621_tvg_soft_tau_sarif_gate import handle_v621_tvg_sarif_http
        return handle_v621_tvg_sarif_http(method, raw_path, headers, body_bytes)
    if path in (
        "/v2/eg-frontier-pg02",
        "/v2/eg-frontier-pg02/sarif",
        "/v2/eg-frontier-pg02/health",
        "/v2/eg-frontier-pg02/batch350",
        "/v2/eg-frontier-pg02/matrix-cond-rke",
        "/v2/eg-frontier-pg02/matrix-cond-rke/sarif",
    ):
        from .eg_frontier_pg02_v230_cloudrun_eval import handle_eg_frontier_pg02_v230_http
        return handle_eg_frontier_pg02_v230_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/audit-g27", "/v1/audit-g27/sarif", "/v1/audit-g27/health", "/v1/audit/compass-g27", "/v1/audit/compass-g27/sarif", "/v1/audit/compass-g27/health"):
        return _handle_compass_audit_http("g27", method, raw_path, headers, body_bytes)
    if path in ("/v1/audit-g28", "/v1/audit-g28/sarif", "/v1/audit-g28/health", "/v1/audit/compass-g28", "/v1/audit/compass-g28/sarif", "/v1/audit/compass-g28/health"):
        return _handle_compass_audit_http("g28", method, raw_path, headers, body_bytes)
    if path in ("/v1/audit/harness-rpc-durable", "/v1/audit/harness-rpc-durable/sarif", "/v1/audit/harness-rpc-durable/health"):
        from .harness_rpc_durable_gate import handle_harness_rpc_durable_http
        return handle_harness_rpc_durable_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/audit/g45-autoip", "/v1/audit/g45-autoip/sarif", "/v1/audit/g45-autoip/health"):
        from .g45_autoip_refmix_sarif_gate import handle_g45_autoip_http
        return handle_g45_autoip_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/audit/g46-guardaware", "/v1/audit/g46-guardaware/sarif", "/v1/audit/g46-guardaware/health"):
        from .g46_v47_hardened_guardaware_schurvendi_gate import handle_g46_v47_guardaware_http
        return handle_g46_v47_guardaware_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/audit/g77", "/v1/audit/g77/sarif", "/v1/audit/g77/health"):
        from .g77_semanteq_auxspec_eg_vendi_gate import handle_g77_http
        return handle_g77_http(method, raw_path, headers, body_bytes)
    if path in ("/v2/audit/g77", "/v2/audit/g77/sarif", "/v2/audit/g77/health"):
        from .g77_v20_hardened_semanteq_auxspec_eg_vendi_gate import handle_g77_v2_http
        return handle_g77_v2_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/audit/g79", "/v1/audit/g79/sarif", "/v1/audit/g79/health"):
        from .g79_proof_dissimilarity_vendi_gate import handle_g79_http
        return handle_g79_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/audit/specguard-v2", "/v1/audit/specguard-v2/sarif", "/v1/audit/specguard-v2/health"):
        from .specguard_v2_hardened_preexec_conflict_gate import handle_specguard_v2_http
        return handle_specguard_v2_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/audit/v114-strict-receipt", "/v1/audit/v114-strict-receipt/sarif", "/v1/audit/v114-strict-receipt/health"):
        from .v114_arrow_alias_offset_ne_subtype_strict_receipt_gate import handle_v114_strict_receipt_http
        return handle_v114_strict_receipt_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/audit/v132-seal-gate", "/v1/audit/v132-seal-gate/sarif", "/v1/audit/v132-seal-gate/health"):
        from .v132_hadd_alias_sumfin_binderless_order_rawinterp_gate import handle_v132_seal_gate_http
        return handle_v132_seal_gate_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/audit/v131-seal-gate", "/v1/audit/v131-seal-gate/sarif", "/v1/audit/v131-seal-gate/health"):
        from .v131_attrinst_aliasvoid_curried_gcdmod_sinterp_seal_gate import handle_v131_seal_gate_http
        return handle_v131_seal_gate_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/audit/g78-v2", "/v1/audit/g78-v2/sarif", "/v1/audit/g78-v2/health"):
        from .g78_v2_hardened_flashprove_sarif_gate import handle_g78_v2_http
        return handle_g78_v2_http(method, raw_path, headers, body_bytes)
    if path == "/v1/synth/zeroshot-portfolio":
        from .zeroshot_portfolio_v22_gate import handle_zeroshot_portfolio_http
        return handle_zeroshot_portfolio_http(method, raw_path, headers, body_bytes)
    if path in ("/v1/synth/bmc-ackbc-twdag", "/v1/synth/dagcost-kbc-sql3vl", "/v1/synth/ibmc-ackbc-twdag-sql3vl"):
        from .dagcost_kbc_sql3vl_gate import handle_proofgate_dagcost_http
        return handle_proofgate_dagcost_http(method, raw_path, headers, body_bytes)
    if path != "/v1/synth/bhdago-dag":
        return 404, jhdr, canonical_json_bytes({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, canonical_json_bytes({"error": "UNSUPPORTED_MEDIA_TYPE"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES:
        return 413, jhdr, canonical_json_bytes({"error": "CONTENT_TOO_LARGE"})
    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError):
        return 400, jhdr, canonical_json_bytes({"error": "BAD_JSON_OR_UTF8"})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("candidates"), list):
        return 400, jhdr, canonical_json_bytes({"error": "INVALID_SCHEMA"})
    canon_uri, uri_err = normalize_sarif_uri(str(req_obj.get("artifact_uri", "bhdago_dag.json")))
    if uri_err is not None or canon_uri is None:
        return 422, jhdr, canonical_json_bytes({"verdict": "REJECT", "error": uri_err})
    res = audit_bhdago_dag_bundle(req_obj)
    st = 200 if res["verdict"] == "ACCEPT" else 422
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_bhdago_dag_sarif_v210(res, artifact_uri=canon_uri)
        return st, {**STRICT_HTTP_HEADERS, "Content-Type": "application/sarif+json; charset=utf-8"}, canonical_json_bytes(sarif_doc)
    return st, jhdr, canonical_json_bytes(res)


class ProofGateBhdagoHTTPHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None: return  # noqa: A002
    def _dispatch(self, method: str) -> None:
        try:
            cl = max(0, int(self.headers.get("Content-Length", "0")))
        except ValueError:
            self.send_response(400); self.end_headers(); return
        max_read = 524_289 if self.path.startswith("/v2/eg-frontier-pg02") else (MAX_HTTP_BODY_BYTES + 1)
        body = self.rfile.read(min(cl, max_read)) if cl > 0 else b""
        st, hdrs, payload = handle_proofgate_bhdago_http(method, self.path, dict(self.headers.items()), body)
        self.send_response(st)
        for k, v in hdrs.items(): self.send_header(k, v)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)
    def do_GET(self) -> None: self._dispatch("GET")  # noqa: A002
    def do_POST(self) -> None: self._dispatch("POST")  # noqa: A002


def serve_proofgate_bhdago_cloudrun(host: str = "0.0.0.0", port: int = 8080) -> None:
    ThreadingHTTPServer((host, port), ProofGateBhdagoHTTPHandler).serve_forever()
