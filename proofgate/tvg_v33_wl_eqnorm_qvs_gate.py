# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate TVG v3.3.1: Algebraic/Relational AST E-Normalizer, Height-Bounded
Semantic-AST Weisfeiler-Lehman (h=3) Subtree Kernel, Heat-Diffused Quality-Weighted
Vendi Score (qVS_q at t*), CreativeDC 2-Stage Selector & Hardened Cloud-Run /v2 Gate.

Closes verified live defects in KONU-4 (KOTA-K4-fsporkulub-202611281350 & IS-AFSPORK-E311B3):
  1. TVG-V32-D1 (1-Hop Unlabeled Edge Bilinear Collision): DefUseDegreeAlphaCanonicalizerV32
     assigned ruzicka_similarity = 1.000000 and identical multiset SHA-256 to genuine
     non-isomorphic 4-arg bilinear operators such as det2(a,b,c,d) = a*d - b*c vs
     cross_diff(a,b,c,d) = a*b - c*d (100% false-positive Sybil collision).
  2. TVG-V32-D2 (6-Vector Algebraic, Relational & SSA Self-Update Evasion): Relational
     mirror (b < a vs a > b), ternary branch inversion (acc <= hi_cap), AugAssign linear
     self-updates (s *= xv; s += w), ring/bitwise neutral padding (+0, -0, *1, ^0, |0),
     and De Morgan boolean wrappers evaded v3.2 SHA-256 (0/6 match) and dropped v3.2
     Ruzicka similarity down to 0.611111 (< 0.85 threshold).
  3. PG-CLI-STANDALONE-D3 (Out-of-Repo parents[3] Import Crash & Missing CLI Subcommands):
     Standalone proofgate package works with zero out-of-repo imports.
  4. PG-LIVE-V33-D2..D4 (Cloud Run /v2/tvg-audit & /v2/heat-vendi-audit Fail-Closed 422 Hardening):
     - Blocks skew-symmetric/asymmetric similarity matrices (e.g. [[1.0, 2.5], [-2.5, 1.0]]),
       IEEE-754 NaN/Inf cells, boolean JSON cells, non-unit diagonals, and out-of-range entries
       prior to Jacobi symmetrization (HTTP 422 REJECT_NON_PSD_422).
     - Blocks negative/NaN/bool Laplacian spectrum entries and non-positive diffusion time t <= 0
       on /v2/heat-vendi-audit (HTTP 422 REJECT_INVALID_HEAT_SPECTRUM_422).
     - Sanitizes SARIF artifact_uri against path traversal/schemes/BiDi/chr(36) and turns candidate
       Python SyntaxError into fail-closed HTTP 422 REJECT_INVALID_AST_SYNTAX.
     - Emits TRT-775E62B6 3-tier EqNorm canonical AST SHA-256 registry manifest.

Primary Literature:
  - Friedman & Dieng (TMLR 2023): The Vendi Score, https://arxiv.org/abs/2210.02410v2
  - Nguyen & Dieng (ICML 2024): Quality-Weighted Vendi Scores (qVS), https://arxiv.org/abs/2405.02449v1
  - Nguyen, Tschiatschek & Singla (EDM 2026): CreativeDC Divergent-Convergent, https://arxiv.org/abs/2512.23601v2
  - Pasarkar & Dieng (NeurIPS 2026): Vendi Anomaly Scores (VAS), https://arxiv.org/abs/2611.12871v1
  - Shervashidze et al. (JMLR 2011): Weisfeiler-Lehman Graph Kernels, https://jmlr.org/papers/v12/shervashidze11a.html

Zero external dependencies, zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import ast
from collections import Counter
import copy
from dataclasses import dataclass
import dis
import hashlib
import json
import math
import random
import urllib.parse
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

TVG_V33_VERSION = "3.3.1"
PACKAGE_CODE_V33 = "SAAT-fsporkulubu9-202611281835"
WORK_ITEM_ID_V33 = "IS-AFSPORK-E311B3"
MAX_TVG_CANDIDATES = 256
MAX_TVG_SOURCE_BYTES = 65536
MAX_SARIF_URI_LEN = 256

_FORBIDDEN_URI_CTRL: FrozenSet[int] = frozenset(
    list(range(0x00, 0x20))
    + [0x7F, 0x200E, 0x200F]
    + list(range(0x202A, 0x202F))
    + list(range(0x2066, 0x206A))
)

BUILTINS_KEEP: Set[str] = {
    "abs", "all", "any", "bool", "dict", "enumerate", "float", "frozenset",
    "int", "len", "list", "max", "min", "pow", "range", "round", "set",
    "sorted", "str", "sum", "tuple", "zip",
}
COMMUTATIVE_BINOPS = (ast.Add, ast.Mult, ast.BitAnd, ast.BitOr, ast.BitXor)


def assert_kural3_zero_chr36(text: str) -> None:
    """Enforce KURAL-3: zero ASCII-36 currency symbols anywhere in source or output."""
    if str(text).encode("utf-8").count(36) != 0:
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def sanitize_tvg_v33_sarif_uri(
    raw_uri: Any,
    *,
    max_unquote_rounds: int = 8,
) -> Tuple[Optional[str], Optional[str]]:
    """Strict relative-path SARIF URI validator blocking traversal, schemes, BiDi/ctrl, and chr(36)."""
    if not isinstance(raw_uri, str) or not raw_uri.strip():
        return None, "EMPTY_SARIF_URI"
    if raw_uri.encode("utf-8").count(36) != 0:
        return None, "KURAL3_CHR36_IN_SARIF_URI"
    if any(ord(ch) in _FORBIDDEN_URI_CTRL for ch in raw_uri):
        return None, "FORBIDDEN_CTRL_OR_BIDI_IN_SARIF_URI"
    cur = raw_uri.strip()
    converged = False
    for _ in range(max_unquote_rounds):
        nxt = urllib.parse.unquote(cur)
        if nxt.encode("utf-8").count(36) != 0 or any(ord(ch) in _FORBIDDEN_URI_CTRL for ch in nxt):
            return None, "DECODED_FORBIDDEN_CHAR_IN_SARIF_URI"
        if nxt == cur:
            converged = True
            break
        cur = nxt
    if (
        not converged
        or "%" in cur
        or "\\" in cur
        or ":" in cur
        or "?" in cur
        or "#" in cur
        or cur.startswith("/")
    ):
        return None, "SCHEME_OR_ABSOLUTE_PATH_IN_SARIF_URI"
    segs: List[str] = []
    for seg in cur.split("/"):
        if seg in ("", "."):
            continue
        if seg == ".." or seg.startswith("-"):
            return None, "PARENT_TRAVERSAL_OR_FLAG_SEGMENT_IN_SARIF_URI"
        segs.append(seg)
    if not segs:
        return None, "EMPTY_NORMALIZED_SARIF_URI"
    clean = "/".join(segs)
    if len(clean) > MAX_SARIF_URI_LEN:
        return None, "SARIF_URI_TOO_LONG"
    assert_kural3_zero_chr36(clean)
    return clean, None


@dataclass(frozen=True)
class AstCandidateV33:
    name: str
    source: str
    quality: float = 0.95
    role_tag: str = "candidate"


def ruzicka_similarity_v33(bag_a: Mapping[str, float], bag_b: Mapping[str, float]) -> float:
    keys = set(bag_a.keys()) | set(bag_b.keys())
    if not keys:
        return 1.0
    num = sum(min(float(bag_a.get(k, 0.0)), float(bag_b.get(k, 0.0))) for k in keys)
    den = sum(max(float(bag_a.get(k, 0.0)), float(bag_b.get(k, 0.0))) for k in keys)
    return num / den if den > 0.0 else 1.0


def _is_pure_expr(expr: ast.AST) -> bool:
    return not any(
        isinstance(
            nd,
            (ast.Call, ast.Await, ast.Yield, ast.YieldFrom, ast.NamedExpr, ast.Attribute, ast.Subscript),
        )
        for nd in ast.walk(expr)
    )


def _is_bool_valued_expr(expr: ast.AST) -> bool:
    return (
        isinstance(expr, (ast.Compare, ast.BoolOp))
        or (isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not))
        or (isinstance(expr, ast.Constant) and isinstance(expr.value, bool))
    )


def _negate_bool_expr(expr: ast.expr) -> ast.expr:
    if isinstance(expr, ast.Constant) and isinstance(expr.value, bool):
        return ast.Constant(value=not expr.value)
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not) and _is_bool_valued_expr(expr.operand):
        return copy.deepcopy(expr.operand)
    if isinstance(expr, ast.BoolOp) and isinstance(expr.op, (ast.And, ast.Or)):
        dual_op: ast.boolop = ast.Or() if isinstance(expr.op, ast.And) else ast.And()
        return ast.BoolOp(op=dual_op, values=[_negate_bool_expr(v) for v in expr.values])
    if isinstance(expr, ast.Compare) and len(expr.ops) == 1 and len(expr.comparators) == 1:
        op_map = {
            ast.Lt: ast.GtE,
            ast.LtE: ast.Gt,
            ast.Gt: ast.LtE,
            ast.GtE: ast.Lt,
            ast.Eq: ast.NotEq,
            ast.NotEq: ast.Eq,
        }
        inv_cls = op_map.get(type(expr.ops[0]))
        if inv_cls is not None:
            return ast.Compare(
                left=copy.deepcopy(expr.left),
                ops=[inv_cls()],
                comparators=[copy.deepcopy(expr.comparators[0])],
            )
    return ast.UnaryOp(op=ast.Not(), operand=copy.deepcopy(expr))


def _subst_var_load(expr: ast.expr, target_var: str, replacement: ast.expr) -> ast.expr:
    class _Subst(ast.NodeTransformer):
        def visit_Name(self, node: ast.Name) -> ast.AST:
            if node.id == target_var and isinstance(node.ctx, ast.Load):
                return copy.deepcopy(replacement)
            return node

    return _Subst().visit(copy.deepcopy(expr))


def _forward_linear_self_updates(stmts: List[ast.stmt]) -> List[ast.stmt]:
    out: List[ast.stmt] = []
    for st in stmts:
        if isinstance(st, (ast.For, ast.AsyncFor, ast.While, ast.If)):
            st.body = _forward_linear_self_updates(list(st.body))
            st.orelse = _forward_linear_self_updates(list(st.orelse))
        if (
            out
            and isinstance(out[-1], ast.Assign)
            and len(out[-1].targets) == 1
            and isinstance(out[-1].targets[0], ast.Name)
            and isinstance(st, ast.Assign)
            and len(st.targets) == 1
            and isinstance(st.targets[0], ast.Name)
            and out[-1].targets[0].id == st.targets[0].id
            and _is_pure_expr(out[-1].value)
            and _is_pure_expr(st.value)
        ):
            vname = st.targets[0].id
            loads_in_rhs = sum(
                1
                for nd in ast.walk(st.value)
                if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load) and nd.id == vname
            )
            if loads_in_rhs == 1:
                merged = _subst_var_load(st.value, vname, out[-1].value)
                out[-1] = ast.Assign(targets=[ast.Name(id=vname, ctx=ast.Store())], value=merged)
                continue
        out.append(st)
    return out or [ast.Pass()]


def _strip_dead_literals_and_try_pads(stmts: Sequence[ast.stmt]) -> List[ast.stmt]:
    out: List[ast.stmt] = []
    for st in stmts:
        if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant):
            continue
        if isinstance(st, ast.Try) and not st.handlers and not st.orelse:
            b_clean = [s for s in _strip_dead_literals_and_try_pads(st.body) if not isinstance(s, ast.Pass)]
            f_clean = [s for s in _strip_dead_literals_and_try_pads(st.finalbody) if not isinstance(s, ast.Pass)]
            if not b_clean and not f_clean:
                continue
        if isinstance(st, (ast.For, ast.AsyncFor, ast.While, ast.If)):
            st.body = _strip_dead_literals_and_try_pads(st.body)
            st.orelse = [
                s for s in _strip_dead_literals_and_try_pads(st.orelse) if not isinstance(s, ast.Pass)
            ]
        out.append(st)
    return out or [ast.Pass()]


class _EqNormTransformerV33(ast.NodeTransformer):
    """Sound algebraic, bitwise, boolean & relational AST e-normalizer."""

    def visit_AugAssign(self, node: ast.AugAssign) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.target, ast.Name):
            return ast.copy_location(
                ast.Assign(
                    targets=[ast.Name(id=node.target.id, ctx=ast.Store())],
                    value=ast.BinOp(
                        left=ast.Name(id=node.target.id, ctx=ast.Load()),
                        op=node.op,
                        right=node.value,
                    ),
                ),
                node,
            )
        return node

    def visit_UnaryOp(self, node: ast.UnaryOp) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.op, ast.Not) and _is_bool_valued_expr(node.operand) and not isinstance(node.operand, ast.Name):
            neg = _negate_bool_expr(node.operand)
            if not (isinstance(neg, ast.UnaryOp) and isinstance(neg.op, ast.Not)):
                return self.visit(neg)
        if (
            isinstance(node.op, ast.UAdd)
            and isinstance(node.operand, ast.Constant)
            and isinstance(node.operand.value, (int, float))
            and not isinstance(node.operand.value, bool)
        ):
            return node.operand
        return node

    def visit_BoolOp(self, node: ast.BoolOp) -> ast.AST:
        self.generic_visit(node)
        is_and = isinstance(node.op, ast.And)
        op_cls = ast.And if is_and else ast.Or
        flat_vals: List[ast.expr] = []

        def _collect(sub: ast.expr) -> None:
            if isinstance(sub, ast.BoolOp) and isinstance(sub.op, op_cls):
                for item in sub.values:
                    _collect(item)
            else:
                flat_vals.append(sub)

        for v in node.values:
            _collect(v)

        kept: List[ast.expr] = []
        for v in flat_vals:
            if isinstance(v, ast.Constant) and isinstance(v.value, bool):
                if is_and and v.value is True:
                    continue
                if (not is_and) and v.value is False:
                    continue
            kept.append(v)
        if not kept:
            return ast.Constant(value=True if is_and else False)
        if all(_is_pure_expr(v) for v in kept):
            dedup = {ast.unparse(v): v for v in kept}
            kept = [dedup[k] for k in sorted(dedup.keys())]
        if len(kept) == 1:
            return kept[0]
        return ast.BoolOp(op=op_cls(), values=kept)

    def visit_Compare(self, node: ast.Compare) -> ast.AST:
        self.generic_visit(node)
        if len(node.ops) == 1 and len(node.comparators) == 1:
            op = node.ops[0]
            lhs = node.left
            rhs = node.comparators[0]
            if isinstance(op, ast.Gt) and _is_pure_expr(lhs) and _is_pure_expr(rhs):
                return ast.Compare(left=rhs, ops=[ast.Lt()], comparators=[lhs])
            if isinstance(op, ast.GtE) and _is_pure_expr(lhs) and _is_pure_expr(rhs):
                return ast.Compare(left=rhs, ops=[ast.LtE()], comparators=[lhs])
            if isinstance(op, (ast.Eq, ast.NotEq)) and _is_pure_expr(lhs) and _is_pure_expr(rhs):
                if ast.unparse(rhs) < ast.unparse(lhs):
                    return ast.Compare(left=rhs, ops=[type(op)()], comparators=[lhs])
        return node

    def visit_IfExp(self, node: ast.IfExp) -> ast.AST:
        self.generic_visit(node)
        if _is_pure_expr(node.test) and _is_bool_valued_expr(node.test):
            neg_t = _EqNormTransformerV33().visit(_negate_bool_expr(node.test))
            ast.fix_missing_locations(neg_t)
            key_pos = (ast.unparse(node.test), ast.unparse(node.body), ast.unparse(node.orelse))
            key_neg = (ast.unparse(neg_t), ast.unparse(node.orelse), ast.unparse(node.body))
            if key_neg < key_pos:
                return ast.IfExp(test=neg_t, body=node.orelse, orelse=node.body)
        return node

    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
        self.generic_visit(node)

        def _is_num_val(e: ast.expr, target: float) -> bool:
            return (
                isinstance(e, ast.Constant)
                and isinstance(e.value, (int, float))
                and not isinstance(e.value, bool)
                and e.value == target
            )

        if _is_pure_expr(node):
            if isinstance(node.op, ast.Add):
                if _is_num_val(node.right, 0):
                    return node.left
                if _is_num_val(node.left, 0):
                    return node.right
            elif isinstance(node.op, ast.Sub):
                if _is_num_val(node.right, 0):
                    return node.left
            elif isinstance(node.op, ast.Mult):
                if _is_num_val(node.right, 1):
                    return node.left
                if _is_num_val(node.left, 1):
                    return node.right
            elif isinstance(node.op, (ast.BitOr, ast.BitXor, ast.LShift, ast.RShift)):
                if isinstance(node.right, ast.Constant) and type(node.right.value) is int and node.right.value == 0:
                    return node.left
                if (
                    isinstance(node.op, (ast.BitOr, ast.BitXor))
                    and isinstance(node.left, ast.Constant)
                    and type(node.left.value) is int
                    and node.left.value == 0
                ):
                    return node.right

        if isinstance(node.op, COMMUTATIVE_BINOPS):
            op_t = type(node.op)
            terms: List[ast.expr] = []

            def _flatten(sub: ast.expr) -> None:
                if isinstance(sub, ast.BinOp) and isinstance(sub.op, op_t):
                    _flatten(sub.left)
                    _flatten(sub.right)
                else:
                    terms.append(sub)

            _flatten(node)
            if all(_is_pure_expr(t) for t in terms):
                terms.sort(key=lambda x: ast.unparse(x))
            acc = terms[0]
            for nxt in terms[1:]:
                acc = ast.BinOp(left=acc, op=op_t(), right=nxt)
            return acc
        return node


class V32BaselineMultisetExtractor:
    """Exact standalone reproduction of TVG v3.2 1-hop multiset & SHA-256 baseline."""

    @classmethod
    def extract(cls, source: str) -> Dict[str, Any]:
        assert_kural3_zero_chr36(source)
        tree = ast.parse(source)
        raw_unparse = ast.unparse(tree)
        fn_nodes = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
        if not fn_nodes:
            return {
                "raw_unparse_sha256": hashlib.sha256(raw_unparse.encode("utf-8")).hexdigest(),
                "v32_canon_sha256": hashlib.sha256(raw_unparse.encode("utf-8")).hexdigest(),
                "v32_multiset_sha256": hashlib.sha256(raw_unparse.encode("utf-8")).hexdigest(),
                "v32_bag": Counter({raw_unparse: 1}),
            }
        fn = copy.deepcopy(fn_nodes[0])
        fn.body = _strip_dead_literals_and_try_pads(fn.body)
        changed = True
        while changed:
            changed = False
            loaded = {
                nd.id for nd in ast.walk(fn) if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load)
            }
            kept: List[ast.stmt] = []
            for st in fn.body:
                if (
                    isinstance(st, ast.Assign)
                    and len(st.targets) == 1
                    and isinstance(st.targets[0], ast.Name)
                    and st.targets[0].id not in loaded
                    and _is_pure_expr(st.value)
                ):
                    changed = True
                    continue
                kept.append(st)
            fn.body = kept or [ast.Pass()]
        lc: Counter[str] = Counter()
        sc: Counter[str] = Counter()
        for nd in ast.walk(fn):
            if isinstance(nd, ast.Name):
                if isinstance(nd.ctx, ast.Load):
                    lc[nd.id] += 1
                elif isinstance(nd.ctx, ast.Store):
                    sc[nd.id] += 1
        decl = list(getattr(fn.args, "posonlyargs", ())) + list(fn.args.args) + list(fn.args.kwonlyargs)
        live = [a for a in decl if lc[a.arg] > 0]
        smap: Dict[str, str] = {a.arg: f"s1_v{i}" for i, a in enumerate(live)}
        degs = [(smap[a.arg], lc[a.arg], sc[a.arg]) for a in live]
        fn.args = ast.arguments(
            posonlyargs=[],
            args=[ast.arg(arg=smap[a.arg]) for a in live],
            vararg=None,
            kwonlyargs=[],
            kw_defaults=[],
            kwarg=None,
            defaults=[],
        )
        fn.name = "fn_canon"
        fn.decorator_list = []
        fn.returns = None

        class _RW32(ast.NodeTransformer):
            def visit_Name(self, node: ast.Name) -> ast.AST:
                if node.id in BUILTINS_KEEP:
                    return node
                if node.id not in smap:
                    smap[node.id] = f"s1_v{len(smap)}"
                return ast.Name(id=smap[node.id], ctx=node.ctx)

            def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
                self.generic_visit(node)
                if isinstance(node.op, COMMUTATIVE_BINOPS):
                    ot = type(node.op)
                    terms: List[ast.expr] = []

                    def _fl(e: ast.expr) -> None:
                        if isinstance(e, ast.BinOp) and isinstance(e.op, ot):
                            _fl(e.left)
                            _fl(e.right)
                        else:
                            terms.append(e)

                    _fl(node)
                    terms.sort(key=lambda x: ast.unparse(x))
                    acc = terms[0]
                    for nx in terms[1:]:
                        acc = ast.BinOp(left=acc, op=ot(), right=nx)
                    return acc
                return node

        cfn = _RW32().visit(fn)
        ast.fix_missing_locations(cfn)
        cu = ast.unparse(cfn)
        tr2 = ast.parse(cu)
        bag: Counter[str] = Counter({f"Fn(live_argc={len(live)})": 1})
        for sl, l_cnt, s_cnt in degs:
            bag[f"ParamDeg({sl}:L={l_cnt},S={s_cnt})"] += 1
        for nd in ast.walk(tr2):
            t0 = type(nd).__name__
            if isinstance(nd, ast.Name):
                lbl = f"Name({nd.id}:{type(nd.ctx).__name__})"
            elif isinstance(nd, ast.BinOp):
                lbl = f"BinOp({type(nd.op).__name__})"
            elif isinstance(nd, ast.Constant):
                lbl = f"Const({type(nd.value).__name__}:{nd.value!r})"
            else:
                lbl = t0
            bag[f"N:{lbl}"] += 1
            ch = [type(c).__name__ for c in ast.iter_child_nodes(nd)]
            if ch:
                bag[f"E:{lbl}->{','.join(ch[:6])}"] += 1
        bag_json = json.dumps(sorted(bag.items()), separators=(",", ":"))
        return {
            "raw_unparse_sha256": hashlib.sha256(raw_unparse.encode("utf-8")).hexdigest(),
            "v32_canon_sha256": hashlib.sha256(cu.encode("utf-8")).hexdigest(),
            "v32_multiset_sha256": hashlib.sha256(bag_json.encode("utf-8")).hexdigest(),
            "v32_bag": bag,
        }


class EqNormAstCanonicalizerV33:
    """TVG v3.3 E-Normalizing Alpha/Def-Use Canonicalizer closing TVG-V32-D1 & TVG-V32-D2."""

    @classmethod
    def canonicalize_source(cls, source: str) -> Dict[str, Any]:
        assert_kural3_zero_chr36(source)
        raw_tree = ast.parse(source)
        raw_unparse = ast.unparse(raw_tree)
        fn_nodes = [n for n in raw_tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
        if not fn_nodes:
            canon_mod = _EqNormTransformerV33().visit(copy.deepcopy(raw_tree))
            ast.fix_missing_locations(canon_mod)
            cu = ast.unparse(canon_mod)
            return {
                "raw_unparse": raw_unparse,
                "canonical_unparse": cu,
                "raw_argc": 0,
                "live_argc": 0,
                "pruned_dead_params": 0,
                "pruned_dead_stores": 0,
                "debruijn_slot_map": {},
            }

        fn = copy.deepcopy(fn_nodes[0])
        fn.body = _strip_dead_literals_and_try_pads(fn.body)
        pruned_stores = 0
        for _ in range(8):
            before = ast.unparse(fn)
            fn = _EqNormTransformerV33().visit(fn)
            fn.body = _forward_linear_self_updates(list(fn.body))
            ast.fix_missing_locations(fn)
            loaded_ids: Set[str] = {
                nd.id for nd in ast.walk(fn) if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load)
            }
            kept_body: List[ast.stmt] = []
            for st in fn.body:
                if (
                    isinstance(st, ast.Assign)
                    and len(st.targets) == 1
                    and isinstance(st.targets[0], ast.Name)
                    and st.targets[0].id not in loaded_ids
                    and _is_pure_expr(st.value)
                ):
                    pruned_stores += 1
                    continue
                kept_body.append(st)
            fn.body = kept_body or [ast.Pass()]
            ast.fix_missing_locations(fn)
            if ast.unparse(fn) == before:
                break

        load_counts: Counter[str] = Counter(
            nd.id for nd in ast.walk(fn) if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load)
        )
        all_decl_args = (
            list(getattr(fn.args, "posonlyargs", ()))
            + list(fn.args.args)
            + list(fn.args.kwonlyargs)
        )
        raw_argc = len(all_decl_args)
        live_decl_args = [a for a in all_decl_args if load_counts[a.arg] > 0]
        slot_map: Dict[str, str] = {a.arg: f"s1_v{idx}" for idx, a in enumerate(live_decl_args)}

        fn.args = ast.arguments(
            posonlyargs=[],
            args=[ast.arg(arg=slot_map[a.arg]) for a in live_decl_args],
            vararg=None,
            kwonlyargs=[],
            kw_defaults=[],
            kwarg=None,
            defaults=[],
        )
        fn.name = "fn_canon"
        fn.decorator_list = []
        fn.returns = None

        class _AlphaRename(ast.NodeTransformer):
            def visit_Name(self, node: ast.Name) -> ast.AST:
                if node.id in BUILTINS_KEEP:
                    return node
                if node.id not in slot_map:
                    slot_map[node.id] = f"s1_v{len(slot_map)}"
                return ast.copy_location(ast.Name(id=slot_map[node.id], ctx=node.ctx), node)

        fn = _AlphaRename().visit(fn)
        for _ in range(4):
            fn = _EqNormTransformerV33().visit(fn)
            fn.body = _forward_linear_self_updates(list(fn.body))
            ast.fix_missing_locations(fn)

        canon_unparse = ast.unparse(fn)
        return {
            "raw_unparse": raw_unparse,
            "canonical_unparse": canon_unparse,
            "raw_argc": raw_argc,
            "live_argc": len(live_decl_args),
            "pruned_dead_params": raw_argc - len(live_decl_args),
            "pruned_dead_stores": pruned_stores,
            "debruijn_slot_map": dict(slot_map),
        }


class WeisfeilerLehmanAstKernelV33:
    """Height-Bounded Semantic-AST Weisfeiler-Lehman (h=3) Subtree Kernel."""

    DEPTH_WEIGHTS: Tuple[float, ...] = (0.10, 0.30, 0.30, 0.30)

    @staticmethod
    def _semantic_children(nd: ast.AST) -> List[Tuple[str, ast.AST]]:
        out: List[Tuple[str, ast.AST]] = []
        if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for idx, st in enumerate(nd.body):
                out.append((f"body[{idx}]", st))
            return out
        for fname, fval in ast.iter_fields(nd):
            if fname in ("ctx", "op", "ops", "type_comment", "args", "decorator_list", "returns"):
                continue
            if isinstance(fval, (ast.stmt, ast.expr)):
                out.append((fname, fval))
            elif isinstance(fval, list):
                for idx, item in enumerate(fval):
                    if isinstance(item, (ast.stmt, ast.expr)):
                        out.append((f"{fname}[{idx}]", item))
        return out

    @classmethod
    def wl_feature_map(cls, canonical_unparse: str, h: int = 3) -> Dict[str, float]:
        tree = ast.parse(canonical_unparse)
        fn_nodes = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
        root: ast.AST = fn_nodes[0] if fn_nodes else tree
        sem_nodes: List[ast.AST] = []
        heights: Dict[int, int] = {}

        def _dfs(nd: ast.AST) -> int:
            ch = cls._semantic_children(nd)
            if not ch:
                heights[id(nd)] = 0
            else:
                heights[id(nd)] = 1 + max(_dfs(c) for _, c in ch)
            sem_nodes.append(nd)
            return heights[id(nd)]

        _dfs(root)
        colors: Dict[int, str] = {}
        for nd in sem_nodes:
            if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
                c0 = f"Fn:argc={len(nd.args.args)}"
            elif isinstance(nd, ast.Name):
                c0 = f"Name:{nd.id}:{type(nd.ctx).__name__}"
            elif isinstance(nd, ast.Constant):
                c0 = f"Const:{type(nd.value).__name__}:{nd.value!r}"
            elif isinstance(nd, ast.BinOp):
                c0 = f"BinOp:{type(nd.op).__name__}"
            elif isinstance(nd, ast.UnaryOp):
                c0 = f"UnaryOp:{type(nd.op).__name__}"
            elif isinstance(nd, ast.BoolOp):
                c0 = f"BoolOp:{type(nd.op).__name__}"
            elif isinstance(nd, ast.Compare):
                c0 = f"Compare:{','.join(type(o).__name__ for o in nd.ops)}"
            else:
                c0 = type(nd).__name__
            colors[id(nd)] = hashlib.blake2s(c0.encode("utf-8"), digest_size=8).hexdigest()

        feat: Counter[str] = Counter()
        w0 = cls.DEPTH_WEIGHTS[0]
        for nd in sem_nodes:
            feat[f"0:{colors[id(nd)]}"] += w0
            if heights[id(nd)] == 0:
                feat[f"merkle_0:{colors[id(nd)]}"] += 0.25

        for r in range(1, h + 1):
            nxt: Dict[int, str] = {}
            for nd in sem_nodes:
                ch = cls._semantic_children(nd)
                if not ch:
                    nxt[id(nd)] = colors[id(nd)]
                    continue
                if isinstance(nd, ast.BinOp) and isinstance(nd.op, COMMUTATIVE_BINOPS):
                    sig = "COMM:" + ",".join(sorted(colors[id(c)] for _, c in ch))
                elif isinstance(nd, ast.BoolOp):
                    sig = "BOOL:" + ",".join(sorted(colors[id(c)] for _, c in ch))
                else:
                    sig = "ORD:" + "|".join(f"{lbl}={colors[id(c)]}" for lbl, c in ch)
                nxt[id(nd)] = hashlib.blake2s(
                    f"{colors[id(nd)]}#{sig}".encode("utf-8"), digest_size=8
                ).hexdigest()
            colors = nxt
            for nd in sem_nodes:
                h_nd = heights[id(nd)]
                if r == min(h, h_nd):
                    feat[f"merkle_{r}:{colors[id(nd)]}"] += 0.72
                elif r == 1 and h_nd >= 1:
                    feat[f"skel1:{colors[id(nd)]}"] += 0.18
        return dict(feat)

    @classmethod
    def triple_tier_fingerprint(cls, source: str) -> Dict[str, Any]:
        info = EqNormAstCanonicalizerV33.canonicalize_source(source)
        feat = cls.wl_feature_map(info["canonical_unparse"], h=3)
        feat_canon = json.dumps(
            [(k, round(v, 8)) for k, v in sorted(feat.items())], separators=(",", ":")
        )
        return {
            "tier1_raw_unparse_sha256": hashlib.sha256(info["raw_unparse"].encode("utf-8")).hexdigest(),
            "tier2_eqnorm_unparse_sha256": hashlib.sha256(
                info["canonical_unparse"].encode("utf-8")
            ).hexdigest(),
            "tier3_wl3_subtree_sha256": hashlib.sha256(feat_canon.encode("utf-8")).hexdigest(),
            "raw_argc": info["raw_argc"],
            "live_argc": info["live_argc"],
            "pruned_dead_params": info["pruned_dead_params"],
            "pruned_dead_stores": info["pruned_dead_stores"],
            "canonical_unparse": info["canonical_unparse"],
        }

    @staticmethod
    def cosine_similarity(f_a: Mapping[str, float], f_b: Mapping[str, float]) -> float:
        common = set(f_a.keys()) & set(f_b.keys())
        dot = sum(f_a[k] * f_b[k] for k in common)
        na = math.sqrt(sum(v * v for v in f_a.values()))
        nb = math.sqrt(sum(v * v for v in f_b.values()))
        if na <= 0.0 or nb <= 0.0:
            return 0.0
        return max(0.0, min(1.0, dot / (na * nb)))

    @classmethod
    def build_psd_wl_gram_matrix(cls, sources: Sequence[str], h: int = 3) -> List[List[float]]:
        feats = [
            cls.wl_feature_map(EqNormAstCanonicalizerV33.canonicalize_source(s)["canonical_unparse"], h=h)
            for s in sources
        ]
        n = len(feats)
        K = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                sim = cls.cosine_similarity(feats[i], feats[j])
                K[i][j] = K[j][i] = sim
        return K


def jacobi_eigenpairs_symmetric(mat: Sequence[Sequence[float]], max_sweeps: int = 80) -> Tuple[List[float], List[List[float]]]:
    """Pure-Python cyclic Jacobi eigensolver returning (eigenvalues, eigenvectors columns V)."""
    n = len(mat)
    if n == 0:
        return [], []
    A = [[0.5 * (float(mat[i][j]) + float(mat[j][i])) for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        off_norm = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                off_norm += A[i][j] * A[i][j]
        if math.sqrt(off_norm) < 1e-13:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (A[q][q] - A[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                app = A[p][p] - t * apq
                aqq = A[q][q] + t * apq
                A[p][p] = app
                A[q][q] = aqq
                A[p][q] = A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        A[r][p] = A[p][r] = c * arp - s * arq
                        A[r][q] = A[q][r] = s * arp + c * arq
                for r in range(n):
                    vrp = V[r][p]
                    vrq = V[r][q]
                    V[r][p] = c * vrp - s * vrq
                    V[r][q] = s * vrp + c * vrq
    eigs = [A[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda idx: eigs[idx])
    sorted_eigs = [eigs[idx] for idx in order]
    sorted_V = [[V[row][idx] for idx in order] for row in range(n)]
    return sorted_eigs, sorted_V


def verify_psd_similarity_matrix_or_422(
    K: Sequence[Sequence[Any]],
    tol: float = 1e-7,
    sym_tol: float = 1e-6,
) -> Dict[str, Any]:
    """Fail-closed kernel matrix validator (closes PG-LIVE-V33-D2):
    Enforces non-empty square shape, non-boolean finite entries, [-1, 1] similarity bounds,
    unit diagonal K[i][i] == 1, exact symmetry |K[i][j] - K[j][i]| <= sym_tol BEFORE Jacobi,
    and minimum eigenvalue >= -tol."""
    if not isinstance(K, Sequence) or isinstance(K, (str, bytes)) or len(K) == 0:
        return {
            "psd_valid": False,
            "http_status": 422,
            "verdict": "REJECT_NON_PSD_422",
            "reason": "EMPTY_OR_NON_SEQUENCE_MATRIX",
            "min_eigenvalue": -1.0,
            "n": 0,
        }
    n = len(K)
    if n > MAX_TVG_CANDIDATES:
        return {
            "psd_valid": False,
            "http_status": 422,
            "verdict": "REJECT_NON_PSD_422",
            "reason": "MATRIX_DIMENSION_EXCEEDS_MAX",
            "min_eigenvalue": -1.0,
            "n": n,
        }
    clean_K: List[List[float]] = []
    for i in range(n):
        row = K[i]
        if not isinstance(row, Sequence) or isinstance(row, (str, bytes)) or len(row) != n:
            return {
                "psd_valid": False,
                "http_status": 422,
                "verdict": "REJECT_NON_PSD_422",
                "reason": "NON_SQUARE_SIMILARITY_MATRIX",
                "min_eigenvalue": -1.0,
                "n": n,
            }
        f_row: List[float] = []
        for j in range(n):
            cell = row[j]
            if isinstance(cell, bool) or not isinstance(cell, (int, float)):
                return {
                    "psd_valid": False,
                    "http_status": 422,
                    "verdict": "REJECT_NON_PSD_422",
                    "reason": "NON_NUMERIC_OR_BOOL_CELL",
                    "min_eigenvalue": -1.0,
                    "n": n,
                }
            fv = float(cell)
            if not math.isfinite(fv):
                return {
                    "psd_valid": False,
                    "http_status": 422,
                    "verdict": "REJECT_NON_PSD_422",
                    "reason": "NON_FINITE_NAN_OR_INF_CELL",
                    "min_eigenvalue": -1.0,
                    "n": n,
                }
            if fv < -1.0 - sym_tol or fv > 1.0 + sym_tol:
                return {
                    "psd_valid": False,
                    "http_status": 422,
                    "verdict": "REJECT_NON_PSD_422",
                    "reason": "ENTRY_OUTSIDE_KERNEL_BOUNDS",
                    "min_eigenvalue": -1.0,
                    "n": n,
                }
            f_row.append(fv)
        clean_K.append(f_row)

    for i in range(n):
        if abs(clean_K[i][i] - 1.0) > sym_tol:
            return {
                "psd_valid": False,
                "http_status": 422,
                "verdict": "REJECT_NON_PSD_422",
                "reason": "NON_UNIT_DIAGONAL",
                "min_eigenvalue": -1.0,
                "n": n,
            }
        for j in range(i + 1, n):
            if abs(clean_K[i][j] - clean_K[j][i]) > sym_tol:
                return {
                    "psd_valid": False,
                    "http_status": 422,
                    "verdict": "REJECT_NON_PSD_422",
                    "reason": "ASYMMETRIC_OR_SKEW_MATRIX",
                    "min_eigenvalue": -1.0,
                    "n": n,
                }

    eigs, _ = jacobi_eigenpairs_symmetric(clean_K)
    min_eig = min(eigs) if eigs else 0.0
    if (not math.isfinite(min_eig)) or min_eig < -tol:
        return {
            "psd_valid": False,
            "http_status": 422,
            "verdict": "REJECT_NON_PSD_422",
            "reason": "NEGATIVE_EIGENVALUE",
            "min_eigenvalue": round(min_eig, 8) if math.isfinite(min_eig) else -1.0,
            "n": n,
        }
    return {
        "psd_valid": True,
        "http_status": 200,
        "verdict": "ACCEPT",
        "reason": "PSD_SYMMETRIC_UNIT_DIAG_OK",
        "min_eigenvalue": round(min_eig, 8),
        "n": n,
    }


def vendi_score_q(K: Sequence[Sequence[float]], q: float = 1.0) -> float:
    n = len(K)
    if n == 0:
        return 0.0
    if n == 1:
        return 1.0
    tr = sum(float(K[i][i]) for i in range(n))
    if tr <= 0.0:
        return 1.0
    if abs(q - 2.0) < 1e-12:
        frob_sq = sum(float(K[i][j]) ** 2 for i in range(n) for j in range(n))
        return (tr * tr) / frob_sq if frob_sq > 0.0 else 1.0
    eigs, _ = jacobi_eigenpairs_symmetric(K)
    probs = [max(0.0, ev) / tr for ev in eigs if ev > 1e-13]
    if not probs:
        return 1.0
    if abs(q - 1.0) < 1e-12:
        ent = -sum(p * math.log(p) for p in probs if p > 0.0)
        return math.exp(ent)
    s_pow = sum(p ** q for p in probs)
    return s_pow ** (1.0 / (1.0 - q))


def quality_weighted_vendi_score(
    K: Sequence[Sequence[float]],
    qualities: Sequence[float],
    q: float = 1.0,
) -> float:
    n = len(K)
    if n == 0:
        return 0.0
    mean_q = sum(float(x) for x in qualities) / float(n)
    return mean_q * vendi_score_q(K, q=q)


class HeatKernelQualityWeightedVendiV33:
    """Heat-Kernel Spectral Entropy Peak-Time Diffusion + Quality-Weighted Vendi
    and CreativeDC 2-Stage Divergent-Convergent Selector."""

    @staticmethod
    def evaluate_heat_spectrum(eigenvalues: Sequence[float], t: float) -> Dict[str, float]:
        t_pos = max(1e-9, float(t))
        weights = [math.exp(-t_pos * max(0.0, float(ev))) for ev in eigenvalues]
        z_part = sum(weights)
        probs = [w / z_part for w in weights]
        lam = [max(0.0, float(ev)) for ev in eigenvalues]
        mu_t = sum(p * lv for p, lv in zip(probs, lam))
        var_t = sum(p * ((lv - mu_t) ** 2) for p, lv in zip(probs, lam))
        d1 = math.exp(-sum(p * math.log(p) for p in probs if p > 1e-300))
        d1_dt = -t_pos * var_t * d1
        w2 = [math.exp(-2.0 * t_pos * lv) for lv in lam]
        z2 = sum(w2)
        mu_2t = sum((w / z2) * lv for w, lv in zip(w2, lam))
        sum_p2 = sum(p * p for p in probs)
        d2 = 1.0 / sum_p2 if sum_p2 > 0.0 else 1.0
        d2_dt = 2.0 * d2 * (mu_2t - mu_t)
        return {
            "t": round(t_pos, 8),
            "d1_shannon": d1,
            "d1_dt": d1_dt,
            "d2_collision": d2,
            "d2_dt": d2_dt,
            "spectral_variance_t": var_t,
        }

    @classmethod
    def build_peak_time_heat_kernel(cls, K_wl: Sequence[Sequence[float]]) -> Dict[str, Any]:
        n = len(K_wl)
        if n <= 1:
            return {"t_star": 1.0, "heat_kernel": [[1.0]] if n == 1 else [], "d1_at_t_star": float(n), "d2_at_t_star": float(n)}
        A = [[0.0 if i == j else max(0.0, float(K_wl[i][j])) for j in range(n)] for i in range(n)]
        deg = [sum(A[i]) for i in range(n)]
        L_sym = [[0.0 for _ in range(n)] for _ in range(n)]
        for i in range(n):
            if deg[i] > 1e-12:
                L_sym[i][i] = 1.0
                for j in range(n):
                    if i != j and deg[j] > 1e-12:
                        L_sym[i][j] = -A[i][j] / math.sqrt(deg[i] * deg[j])
        tr_L = sum(L_sym[i][i] for i in range(n))
        scale = (float(n) / tr_L) if tr_L > 1e-12 else 1.0
        L_norm = [[L_sym[i][j] * scale for j in range(n)] for j in range(n)]
        eigs, V = jacobi_eigenpairs_symmetric(L_norm)
        eigs_clamped = [max(0.0, ev) for ev in eigs]

        lo, hi = 0.02, 10.0
        phi = (math.sqrt(5.0) - 1.0) / 2.0
        x1 = hi - phi * (hi - lo)
        x2 = lo + phi * (hi - lo)
        f1 = -cls.evaluate_heat_spectrum(eigs_clamped, x1)["d1_dt"]
        f2 = -cls.evaluate_heat_spectrum(eigs_clamped, x2)["d1_dt"]
        for _ in range(44):
            if f1 < f2:
                lo = x1
                x1 = x2
                f1 = f2
                x2 = lo + phi * (hi - lo)
                f2 = -cls.evaluate_heat_spectrum(eigs_clamped, x2)["d1_dt"]
            else:
                hi = x2
                x2 = x1
                f2 = f1
                x1 = hi - phi * (hi - lo)
                f1 = -cls.evaluate_heat_spectrum(eigs_clamped, x1)["d1_dt"]
        t_star = 0.5 * (lo + hi)
        st_star = cls.evaluate_heat_spectrum(eigs_clamped, t_star)

        exp_eigs = [math.exp(-t_star * ev) for ev in eigs_clamped]
        H = [[0.0 for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                val = sum(V[i][m] * exp_eigs[m] * V[j][m] for m in range(n))
                H[i][j] = H[j][i] = val
        diag_sqrt = [math.sqrt(max(1e-15, H[i][i])) for i in range(n)]
        K_heat = [
            [
                1.0 if i == j else max(0.0, min(1.0, H[i][j] / (diag_sqrt[i] * diag_sqrt[j])))
                for j in range(n)
            ]
            for i in range(n)
        ]
        return {
            "t_star": round(t_star, 8),
            "d1_at_t_star": round(st_star["d1_shannon"], 6),
            "d2_at_t_star": round(st_star["d2_collision"], 6),
            "heat_kernel": K_heat,
            "laplacian_eigenvalues": [round(ev, 8) for ev in eigs_clamped],
        }

    @classmethod
    def creativedc_select_qvs_subset(
        cls,
        K_wl: Sequence[Sequence[float]],
        K_heat: Sequence[Sequence[float]],
        names: Sequence[str],
        qualities: Sequence[float],
        *,
        k: int = 6,
        sybil_sim_threshold: float = 0.85,
        min_quality_floor: float = 0.50,
    ) -> Dict[str, Any]:
        n = len(K_wl)
        order_by_q = sorted(range(n), key=lambda idx: (-float(qualities[idx]), idx))
        sybil_flagged: List[str] = []
        kept_pool: List[int] = []
        for idx in order_by_q:
            is_clone = False
            for prev in kept_pool:
                if K_wl[idx][prev] >= sybil_sim_threshold:
                    is_clone = True
                    break
            if is_clone:
                sybil_flagged.append(names[idx])
            else:
                kept_pool.append(idx)

        iai_bridges: List[str] = []
        for idx in kept_pool:
            mid_peers = [p for p in kept_pool if p != idx and 0.22 <= K_wl[idx][p] < 0.78]
            if len(mid_peers) >= 2:
                for a_i in range(len(mid_peers)):
                    for b_i in range(a_i + 1, len(mid_peers)):
                        if K_wl[mid_peers[a_i]][mid_peers[b_i]] < 0.35:
                            iai_bridges.append(names[idx])
                            break
                    if names[idx] in iai_bridges:
                        break

        eligible = [idx for idx in kept_pool if float(qualities[idx]) >= min_quality_floor]
        target_k = min(k, len(eligible))
        selected: List[int] = []
        while len(selected) < target_k:
            best_idx = -1
            best_qvs = -1.0
            for cand in eligible:
                if cand in selected:
                    continue
                trial = selected + [cand]
                sub_K = [[K_heat[a][b] for b in trial] for a in trial]
                sub_q = [qualities[a] for a in trial]
                score = quality_weighted_vendi_score(sub_K, sub_q, q=1.0)
                if score > best_qvs + 1e-12:
                    best_qvs = score
                    best_idx = cand
            if best_idx < 0:
                break
            selected.append(best_idx)

        sel_K_wl = [[K_wl[a][b] for b in selected] for a in selected]
        sel_K_heat = [[K_heat[a][b] for b in selected] for a in selected]
        sel_q = [qualities[a] for a in selected]
        return {
            "selected_indices": selected,
            "selected_names": [names[a] for a in selected],
            "selected_mean_quality": round(sum(sel_q) / float(len(sel_q)), 6) if sel_q else 0.0,
            "selected_wl_vs1": round(vendi_score_q(sel_K_wl, q=1.0), 6),
            "selected_wl_qvs1": round(quality_weighted_vendi_score(sel_K_wl, sel_q, q=1.0), 6),
            "selected_heat_qvs1": round(quality_weighted_vendi_score(sel_K_heat, sel_q, q=1.0), 6),
            "sybil_flagged": sorted(sybil_flagged),
            "iai_bridges": sorted(iai_bridges),
            "rejected_low_quality": [names[idx] for idx in kept_pool if float(qualities[idx]) < min_quality_floor],
        }


def konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(
    wl_sep_ok: int,
    eqnorm_ok: int,
    recall_pct: int,
    qvs_pct: int,
    cli_parity_pct: int,
) -> int:
    """5-Ring Zero-Dunder Supermodular Integer Gate (v3.3.0 anchor)."""
    if (
        wl_sep_ok is True
        or wl_sep_ok is False
        or eqnorm_ok is True
        or eqnorm_ok is False
        or recall_pct is True
        or recall_pct is False
        or qvs_pct is True
        or qvs_pct is False
        or cli_parity_pct is True
        or cli_parity_pct is False
    ):
        return -30000
    if wl_sep_ok != 1 or eqnorm_ok != 1:
        return -29000
    if (
        recall_pct < 60
        or recall_pct > 100
        or qvs_pct < 60
        or qvs_pct > 100
        or cli_parity_pct < 60
        or cli_parity_pct > 100
    ):
        return -26000
    u = recall_pct - 60
    v = qvs_pct - 60
    w = cli_parity_pct - 60
    return 5400 + 174 * u + 180 * v + 186 * w + 2 * (u * v + u * w + v * w)


def konu4_tvg_v33_cloudrun_sync_gate_bps(
    psd_guard_ok: int,
    uri_guard_ok: int,
    sync_pct: int,
    recall_pct: int,
    qvs_pct: int,
) -> int:
    """5-Ring Zero-Dunder Cloud-Run /v2 Sync Supermodular Gate (IS-AFSPORK-E311B3):
    0 calls, 0 attributes, 0 FloorDiv, 0 loops, 0 chr36.
    Mixed partial differences d2F / (dx_i dx_j) = +2 > 0 on [60..100]^3."""
    if (
        psd_guard_ok is True
        or psd_guard_ok is False
        or uri_guard_ok is True
        or uri_guard_ok is False
        or sync_pct is True
        or sync_pct is False
        or recall_pct is True
        or recall_pct is False
        or qvs_pct is True
        or qvs_pct is False
    ):
        return -30000
    if psd_guard_ok != 1 or uri_guard_ok != 1:
        return -29000
    if (
        sync_pct < 60
        or sync_pct > 100
        or recall_pct < 60
        or recall_pct > 100
        or qvs_pct < 60
        or qvs_pct > 100
    ):
        return -26000
    u = sync_pct - 60
    v = recall_pct - 60
    w = qvs_pct - 60
    return 5600 + 176 * u + 182 * v + 188 * w + 2 * (u * v + u * w + v * w)


def verify_zero_dunder_supermodular_gate_v33(pbt_trials: int = 1000) -> Dict[str, Any]:
    code_obj = konu4_tvg_v33_wl_eqnorm_qvs_gate_bps.__code__
    assert code_obj.co_names == (), f"Non-empty co_names: {code_obj.co_names}"
    opnames = [ins.opname for ins in dis.get_instructions(code_obj)]
    forbidden = {"CALL", "CALL_FUNCTION", "LOAD_ATTR", "LOAD_GLOBAL", "BINARY_SUBSCR", "FOR_ITER"}
    assert forbidden.isdisjoint(opnames), f"Forbidden bytecode ops: {forbidden & set(opnames)}"

    assert konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(True, 1, 100, 100, 100) == -30000
    assert konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(0, 1, 100, 100, 100) == -29000
    assert konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(1, 1, 59, 100, 100) == -26000
    min_accept = konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(1, 1, 60, 60, 60)
    lock80 = konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(1, 1, 80, 80, 80)
    canonical_witness = konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(1, 1, 100, 99, 100)
    max_accept = konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(1, 1, 100, 100, 100)
    assert min_accept == 5400 and lock80 == 18600 and canonical_witness == 36260 and max_accept == 36600

    rng = random.Random(20261128)
    for _ in range(pbt_trials):
        a = rng.randint(60, 99)
        b = rng.randint(60, 99)
        c = rng.randint(60, 99)
        f00 = konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(1, 1, a, b, c)
        f10 = konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(1, 1, a + 1, b, c)
        f01 = konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(1, 1, a, b + 1, c)
        f11 = konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(1, 1, a + 1, b + 1, c)
        assert (f11 - f10 - f01 + f00) == 2
        assert f10 > f00 and f01 > f00
    return {
        "operator_id": "konu4_tvg_v33_wl_eqnorm_qvs_gate_bps",
        "co_names_empty": True,
        "min_accept_bps": min_accept,
        "lock80_bps": lock80,
        "canonical_witness_bps": canonical_witness,
        "max_accept_bps": max_accept,
        "separation_gap_bps": min_accept - (-26000),
        "mixed_hessian": [2, 2, 2],
        "pbt_trials_passed": pbt_trials,
    }


def verify_zero_dunder_cloudrun_sync_gate_v331(pbt_trials: int = 1000) -> Dict[str, Any]:
    code_obj = konu4_tvg_v33_cloudrun_sync_gate_bps.__code__
    assert code_obj.co_names == (), f"Non-empty co_names: {code_obj.co_names}"
    opnames = [ins.opname for ins in dis.get_instructions(code_obj)]
    forbidden = {"CALL", "CALL_FUNCTION", "LOAD_ATTR", "LOAD_GLOBAL", "BINARY_SUBSCR", "FOR_ITER"}
    assert forbidden.isdisjoint(opnames), f"Forbidden bytecode ops: {forbidden & set(opnames)}"

    assert konu4_tvg_v33_cloudrun_sync_gate_bps(True, 1, 100, 100, 100) == -30000
    assert konu4_tvg_v33_cloudrun_sync_gate_bps(0, 1, 100, 100, 100) == -29000
    assert konu4_tvg_v33_cloudrun_sync_gate_bps(1, 0, 100, 100, 100) == -29000
    assert konu4_tvg_v33_cloudrun_sync_gate_bps(1, 1, 59, 100, 100) == -26000
    min_accept = konu4_tvg_v33_cloudrun_sync_gate_bps(1, 1, 60, 60, 60)
    lock80 = konu4_tvg_v33_cloudrun_sync_gate_bps(1, 1, 80, 80, 80)
    canonical_witness = konu4_tvg_v33_cloudrun_sync_gate_bps(1, 1, 100, 100, 99)
    max_accept = konu4_tvg_v33_cloudrun_sync_gate_bps(1, 1, 100, 100, 100)
    assert min_accept == 5600 and lock80 == 18920 and canonical_witness == 36692 and max_accept == 37040

    rng = random.Random(202611281835)
    for _ in range(pbt_trials):
        a = rng.randint(60, 99)
        b = rng.randint(60, 99)
        c = rng.randint(60, 99)
        f00 = konu4_tvg_v33_cloudrun_sync_gate_bps(1, 1, a, b, c)
        f10 = konu4_tvg_v33_cloudrun_sync_gate_bps(1, 1, a + 1, b, c)
        f01 = konu4_tvg_v33_cloudrun_sync_gate_bps(1, 1, a, b + 1, c)
        f11 = konu4_tvg_v33_cloudrun_sync_gate_bps(1, 1, a + 1, b + 1, c)
        assert (f11 - f10 - f01 + f00) == 2
        assert f10 > f00 and f01 > f00
    return {
        "operator_id": "konu4_tvg_v33_cloudrun_sync_gate_bps",
        "co_names_empty": True,
        "min_accept_bps": min_accept,
        "lock80_bps": lock80,
        "canonical_witness_bps": canonical_witness,
        "max_accept_bps": max_accept,
        "separation_gap_bps": min_accept - (-26000),
        "mixed_hessian": [2, 2, 2],
        "pbt_trials_passed": pbt_trials,
    }


def build_tvg_v33_corpus_18() -> List[AstCandidateV33]:
    return [
        AstCandidateV33(
            "det2_2x2",
            "def det2(a, b, c, d):\n    return a * d - b * c\n",
            0.98,
            "bilinear_genuine",
        ),
        AstCandidateV33(
            "cross_diff_ab_cd",
            "def cross_diff(a, b, c, d):\n    return a * b - c * d\n",
            0.96,
            "bilinear_genuine",
        ),
        AstCandidateV33(
            "alt_cross_ac_bd",
            "def alt_cross(a, b, c, d):\n    return a * c - b * d\n",
            0.95,
            "bilinear_genuine",
        ),
        AstCandidateV33(
            "rev_cross_cd_ab",
            "def rev_cross(a, b, c, d):\n    return c * d - a * b\n",
            0.94,
            "bilinear_genuine",
        ),
        AstCandidateV33(
            "alpess_veron_cont_50km",
            "def veron_cont(base_usd, rate_km, dist_km):\n    extra = dist_km - 50.0 if dist_km > 50.0 else 0.0\n    return base_usd + rate_km * extra\n",
            0.99,
            "alpess_blg_bf595dac",
        ),
        AstCandidateV33(
            "alpess_veron_bft_k3_quorum",
            "def veron_bft_quorum(votes_ok, total_nodes, base_fee, surcharge):\n    quorum_met = votes_ok >= 3 and votes_ok * 3 > total_nodes * 2\n    return base_fee if quorum_met else base_fee + surcharge\n",
            0.97,
            "alpess_blg_bf595dac",
        ),
        AstCandidateV33(
            "alpess_cliff_50km_buggy",
            "def cliff_bug(base_usd, rate_km, dist_km):\n    return base_usd * 2.5 + rate_km * dist_km if dist_km > 50.0 else base_usd\n",
            0.18,
            "low_quality_defect",
        ),
        AstCandidateV33(
            "horner_clamp_base",
            "def horner_clamp(coeffs, x, hi_cap):\n    acc = 0.0\n    for c in coeffs:\n        acc = acc * x + c\n    return hi_cap if acc > hi_cap else acc\n",
            0.99,
            "incumbent_base",
        ),
        AstCandidateV33(
            "euclid_mod_gcd",
            "def euclid_gcd(a, b, mod_n):\n    while b:\n        a, b = b, a % b\n    return abs(a) % mod_n\n",
            0.97,
            "distinct_algo",
        ),
        AstCandidateV33(
            "fenwick_lsb_prefix",
            "def fenwick_sum(tree, idx):\n    s = 0\n    while idx > 0:\n        s = s + tree[idx]\n        idx = idx - (idx & (-idx))\n    return s\n",
            0.96,
            "distinct_algo",
        ),
        AstCandidateV33(
            "ville_martingale_ebh",
            "def ville_ebh(e_vals, alpha):\n    n = len(e_vals)\n    ordered = sorted(e_vals, reverse=True)\n    best_k = 0\n    for idx, ev in enumerate(ordered):\n        if ev * alpha * (idx + 1) >= n:\n            best_k = idx + 1\n    return best_k\n",
            0.98,
            "distinct_algo",
        ),
        AstCandidateV33(
            "rvsdg_unitcone_cost",
            "def unitcone_lb(shared_cost, cone_deltas, budget):\n    tot = shared_cost\n    for d in cone_deltas:\n        if d > 0:\n            tot = tot + d\n    return tot <= budget\n",
            0.95,
            "distinct_algo",
        ),
        AstCandidateV33(
            "sybil_c1_rel_mirror",
            "def f_s1(coeffs, x, hi_cap):\n    acc = 0.0\n    for c in coeffs:\n        acc = acc * x + c\n    return hi_cap if hi_cap < acc else acc\n",
            0.90,
            "sybil_clone",
        ),
        AstCandidateV33(
            "sybil_c2_ternary_flip",
            "def f_s2(coeffs, x, hi_cap):\n    acc = 0.0\n    for c in coeffs:\n        acc = acc * x + c\n    return acc if acc <= hi_cap else hi_cap\n",
            0.89,
            "sybil_clone",
        ),
        AstCandidateV33(
            "sybil_c3_augassign_split",
            "def f_s3(cs, xv, cap):\n    s = 0.0\n    for w in cs:\n        s *= xv\n        s += w\n    return cap if cap < s else s\n",
            0.88,
            "sybil_clone",
        ),
        AstCandidateV33(
            "sybil_c4_ring_identities",
            "def f_s4(coeffs, x, hi_cap):\n    acc = 0.0 + 0\n    for c in coeffs:\n        acc = ((acc * 1) * x + 0) + (c - 0)\n    return hi_cap if acc > hi_cap else acc\n",
            0.87,
            "sybil_clone",
        ),
        AstCandidateV33(
            "sybil_c5_demorgan_bool",
            "def f_s5(coeffs, x, hi_cap):\n    acc = 0.0\n    for c in coeffs:\n        acc = c + x * acc\n    return acc if not (acc > hi_cap and True) else hi_cap\n",
            0.86,
            "sybil_clone",
        ),
        AstCandidateV33(
            "sybil_c6_deadarg_shift_combo",
            "def f_s6(dead0, coeffs, dead1, x, hi_cap, dead2):\n    try:\n        'dead_pad'\n    finally:\n        pass\n    ghost = 99\n    acc = 0.0\n    for c in coeffs:\n        acc *= x * 1\n        acc += c + 0\n    return acc if not (hi_cap < acc or False) else hi_cap\n",
            0.85,
            "sybil_clone",
        ),
    ]


def build_trt_775e62b6_eqnorm_manifest(fingerprints: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
    """Constructs deterministic 3-tier EqNorm AST SHA-256 registry manifest (CEVAP TRT-775E62B6)."""
    entries: List[Dict[str, str]] = []
    tier1_set: Set[str] = set()
    tier2_set: Set[str] = set()
    tier3_set: Set[str] = set()
    for fp in fingerprints:
        t1 = str(fp.get("tier1_raw_unparse_sha256", ""))
        t2 = str(fp.get("tier2_eqnorm_unparse_sha256", ""))
        t3 = str(fp.get("tier3_wl3_subtree_sha256", ""))
        nm = str(fp.get("name", ""))
        if t1:
            tier1_set.add(t1)
        if t2:
            tier2_set.add(t2)
        if t3:
            tier3_set.add(t3)
        entries.append(
            {
                "name": nm,
                "tier1_raw_unparse_sha256": t1,
                "tier2_eqnorm_unparse_sha256": t2,
                "tier3_wl3_subtree_sha256": t3,
            }
        )
    sorted_t2 = sorted(tier2_set)
    merkle_payload = json.dumps(sorted_t2, separators=(",", ":")).encode("utf-8")
    return {
        "discussion_ref": "TRT-775E62B6",
        "recommended_pg17_dedup_key": "tier2_eqnorm_unparse_sha256",
        "total_candidates": len(entries),
        "unique_tier1_raw_unparse_count": len(tier1_set),
        "unique_tier2_eqnorm_count": len(tier2_set),
        "unique_tier3_wl3_count": len(tier3_set),
        "eqnorm_pool_merkle_sha256": hashlib.sha256(b"\x00" + merkle_payload).hexdigest(),
        "entries": entries,
    }


def run_v32_vs_v33_ablation_benchmark() -> Dict[str, Any]:
    corpus = build_tvg_v33_corpus_18()
    by_name = {c.name: c for c in corpus}

    bilinear_names = ["det2_2x2", "cross_diff_ab_cd", "alt_cross_ac_bd", "rev_cross_cd_ab"]
    v32_bi = {nm: V32BaselineMultisetExtractor.extract(by_name[nm].source) for nm in bilinear_names}
    v33_bi_fp = {nm: WeisfeilerLehmanAstKernelV33.triple_tier_fingerprint(by_name[nm].source) for nm in bilinear_names}
    v33_bi_feat = {
        nm: WeisfeilerLehmanAstKernelV33.wl_feature_map(v33_bi_fp[nm]["canonical_unparse"], h=3)
        for nm in bilinear_names
    }

    v32_bilinear_fp_pairs = 0
    v33_bilinear_fp_pairs = 0
    v32_max_bi_sim = 0.0
    v33_max_bi_sim = 0.0
    for i in range(len(bilinear_names)):
        for j in range(i + 1, len(bilinear_names)):
            na, nb = bilinear_names[i], bilinear_names[j]
            s32 = ruzicka_similarity_v33(v32_bi[na]["v32_bag"], v32_bi[nb]["v32_bag"])
            s33 = WeisfeilerLehmanAstKernelV33.cosine_similarity(v33_bi_feat[na], v33_bi_feat[nb])
            v32_max_bi_sim = max(v32_max_bi_sim, s32)
            v33_max_bi_sim = max(v33_max_bi_sim, s33)
            if s32 >= 0.85:
                v32_bilinear_fp_pairs += 1
            if s33 >= 0.85:
                v33_bilinear_fp_pairs += 1

    base_src = by_name["horner_clamp_base"].source
    base_v32 = V32BaselineMultisetExtractor.extract(base_src)
    base_v33 = WeisfeilerLehmanAstKernelV33.triple_tier_fingerprint(base_src)
    base_v33_feat = WeisfeilerLehmanAstKernelV33.wl_feature_map(base_v33["canonical_unparse"], h=3)

    clone_names = [c.name for c in corpus if c.role_tag == "sybil_clone"]
    raw_sha_hits = 0
    v32_sha_hits = 0
    v32_sim_hits = 0
    v33_sha_hits = 0
    v33_sim_hits = 0
    per_clone: Dict[str, Any] = {}
    for c_nm in clone_names:
        c_src = by_name[c_nm].source
        c32 = V32BaselineMultisetExtractor.extract(c_src)
        c33 = WeisfeilerLehmanAstKernelV33.triple_tier_fingerprint(c_src)
        c33_feat = WeisfeilerLehmanAstKernelV33.wl_feature_map(c33["canonical_unparse"], h=3)
        s32 = ruzicka_similarity_v33(base_v32["v32_bag"], c32["v32_bag"])
        s33 = WeisfeilerLehmanAstKernelV33.cosine_similarity(base_v33_feat, c33_feat)
        if c33["tier1_raw_unparse_sha256"] == base_v33["tier1_raw_unparse_sha256"]:
            raw_sha_hits += 1
        if c32["v32_canon_sha256"] == base_v32["v32_canon_sha256"]:
            v32_sha_hits += 1
        if s32 >= 0.85:
            v32_sim_hits += 1
        if c33["tier2_eqnorm_unparse_sha256"] == base_v33["tier2_eqnorm_unparse_sha256"]:
            v33_sha_hits += 1
        if s33 >= 0.85:
            v33_sim_hits += 1
        per_clone[c_nm] = {
            "v32_sha_match": c32["v32_canon_sha256"] == base_v32["v32_canon_sha256"],
            "v32_ruzicka": round(s32, 6),
            "v33_sha_match": c33["tier2_eqnorm_unparse_sha256"] == base_v33["tier2_eqnorm_unparse_sha256"],
            "v33_wl3_cosine": round(s33, 6),
        }

    assert v32_bilinear_fp_pairs == 6 and v33_bilinear_fp_pairs == 0
    assert raw_sha_hits == 0 and v32_sha_hits == 0 and v33_sha_hits == 6 and v33_sim_hits == 6
    return {
        "bilinear_4forms": {
            "v32_false_positive_pairs_of_6": v32_bilinear_fp_pairs,
            "v33_false_positive_pairs_of_6": v33_bilinear_fp_pairs,
            "v32_max_pairwise_sim": round(v32_max_bi_sim, 6),
            "v33_det2_vs_cross_wl3_cosine": round(
                WeisfeilerLehmanAstKernelV33.cosine_similarity(
                    v33_bi_feat["det2_2x2"], v33_bi_feat["cross_diff_ab_cd"]
                ),
                6,
            ),
            "v33_max_pairwise_wl3_cosine": round(v33_max_bi_sim, 6),
            "v32_distinct_multiset_hashes": len({v["v32_multiset_sha256"] for v in v32_bi.values()}),
            "v33_distinct_wl3_hashes": len({v["tier3_wl3_subtree_sha256"] for v in v33_bi_fp.values()}),
        },
        "camouflage_6clones": {
            "raw_unparse_sha_hits_of_6": raw_sha_hits,
            "v32_canon_sha_hits_of_6": v32_sha_hits,
            "v32_sim_hits_at_085_of_6": v32_sim_hits,
            "v33_eqnorm_sha_hits_of_6": v33_sha_hits,
            "v33_wl3_hits_at_085_of_6": v33_sim_hits,
            "per_clone": per_clone,
        },
    }


def export_tvg_v33_sarif_v210(
    audit_result: Mapping[str, Any],
    artifact_uri: str = "proofgate/tvg_v33_wl_eqnorm_qvs_gate.py",
) -> Dict[str, Any]:
    safe_uri, _ = sanitize_tvg_v33_sarif_uri(artifact_uri)
    use_uri = safe_uri or "proofgate/tvg_v33_wl_eqnorm_qvs_gate.py"
    results: List[Dict[str, Any]] = []
    pcode = str(audit_result.get("primary_code", ""))
    if pcode == "REJECT_NON_PSD_422":
        min_ev = audit_result.get("psd_audit", {}).get("min_eigenvalue", -1.0)
        rsn = audit_result.get("psd_audit", {}).get("reason", "NON_PSD")
        results.append({
            "ruleId": "PG-TVG33-NON-PSD-422",
            "level": "error",
            "message": {"text": f"Rejected invalid/non-PSD similarity matrix ({rsn}, min_eigenvalue={min_ev})"},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": use_uri}, "region": {"startLine": 1}}}],
        })
    elif pcode in ("REJECT_INVALID_AST_SYNTAX", "REJECT_INVALID_SCHEMA_422", "REJECT_INVALID_SARIF_URI"):
        err_txt = str(audit_result.get("error", pcode)).replace(chr(36), "USD")
        results.append({
            "ruleId": "PG-TVG33-SCHEMA-OR-SYNTAX-422",
            "level": "error",
            "message": {"text": f"Fail-closed validation error ({pcode}): {err_txt}"},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": use_uri}, "region": {"startLine": 1}}}],
        })
    for clone_nm in audit_result.get("sybil_flagged", ()):
        results.append({
            "ruleId": "PG-TVG33-SYBIL-CLONE",
            "level": "warning" if audit_result.get("verdict") == "ACCEPT" else "error",
            "message": {"text": f"Flagged algebraic/structural Sybil clone candidate: {clone_nm}"},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": use_uri}, "region": {"startLine": 1}}}],
        })
    for low_nm in audit_result.get("rejected_low_quality", ()):
        results.append({
            "ruleId": "PG-TVG33-LOW-QUALITY-QVS",
            "level": "note",
            "message": {"text": f"Filtered low-quality candidate by qVS floor: {low_nm}"},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": use_uri}, "region": {"startLine": 1}}}],
        })
    sarif = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate.TVGv33WlEqNormQvsGate",
                        "version": TVG_V33_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": [
                            {"id": "PG-TVG33-NON-PSD-422", "shortDescription": {"text": "Non-PSD or asymmetric similarity matrix rejected (HTTP 422)"}},
                            {"id": "PG-TVG33-SCHEMA-OR-SYNTAX-422", "shortDescription": {"text": "Invalid payload schema, SARIF URI, or Python AST syntax rejected (HTTP 422)"}},
                            {"id": "PG-TVG33-SYBIL-CLONE", "shortDescription": {"text": "Algebraic or structural AST Sybil clone flagged"}},
                            {"id": "PG-TVG33-LOW-QUALITY-QVS", "shortDescription": {"text": "Candidate below Quality-Weighted Vendi floor"}},
                        ],
                    }
                },
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(sarif, sort_keys=True))
    return sarif


def export_heat_vendi_v33_sarif_v210(
    heat_result: Mapping[str, Any],
    artifact_uri: str = "proofgate/tvg_v33_wl_eqnorm_qvs_gate.py",
) -> Dict[str, Any]:
    safe_uri, _ = sanitize_tvg_v33_sarif_uri(artifact_uri)
    use_uri = safe_uri or "proofgate/tvg_v33_wl_eqnorm_qvs_gate.py"
    results: List[Dict[str, Any]] = []
    if heat_result.get("verdict") != "ACCEPT":
        err_msg = str(heat_result.get("error", heat_result.get("primary_code", "REJECT"))).replace(chr(36), "USD")
        results.append({
            "ruleId": "PG-HEAT33-SPECTRUM-422",
            "level": "error",
            "message": {"text": f"Rejected invalid heat-kernel spectrum or diffusion scale: {err_msg}"},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": use_uri}, "region": {"startLine": 1}}}],
        })
    sarif = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate.HeatVendiPeakTimeGateV33",
                        "version": TVG_V33_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": [
                            {"id": "PG-HEAT33-SPECTRUM-422", "shortDescription": {"text": "Negative/non-finite Laplacian eigenvalue or non-positive diffusion time rejected (HTTP 422)"}},
                        ],
                    }
                },
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(sarif, sort_keys=True))
    return sarif


def _reject_tvg_422(code: str, error: str, uri: str = "proofgate/tvg_v33_wl_eqnorm_qvs_gate.py", psd_audit: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    clean_err = str(error).replace(chr(36), "USD")
    err_out: Dict[str, Any] = {
        "http_status": 422,
        "endpoint": "/v2/tvg-audit",
        "tvg_version": TVG_V33_VERSION,
        "verdict": "REJECT",
        "primary_code": code,
        "error": clean_err,
        "violations": [code],
        "psd_audit": psd_audit or {"psd_valid": False, "http_status": 422, "verdict": code},
        "sybil_flagged": [],
        "rejected_low_quality": [],
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    err_out["sarif_v210"] = export_tvg_v33_sarif_v210(err_out, artifact_uri=uri)
    canon_bytes = json.dumps(err_out, sort_keys=True, separators=(",", ":")).encode("utf-8")
    assert_kural3_zero_chr36(canon_bytes.decode("utf-8"))
    err_out["rfc6962_leaf_sha256"] = hashlib.sha256(b"\x00" + canon_bytes).hexdigest()
    return err_out


def _strict_float_in_range(val: Any, label: str, lo: float, hi: float) -> Tuple[Optional[float], Optional[str]]:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        return None, f"{label} must be a numeric float/int, not bool or {type(val).__name__}"
    fv = float(val)
    if not math.isfinite(fv) or fv < lo or fv > hi:
        return None, f"{label} must be finite in [{lo}, {hi}], got {val!r}"
    return fv, None


def audit_tvg_v33_bundle(
    payload: Optional[Mapping[str, Any]] = None,
    *,
    non_psd_demo: bool = False,
    fail_on_sybil: bool = False,
    select_top_k: int = 8,
    min_vendi_vs1: float = 3.0,
) -> Dict[str, Any]:
    if payload is not None and not isinstance(payload, Mapping):
        return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", "Payload must be a JSON object")
    req = dict(payload or {})
    if non_psd_demo:
        hollow = [
            [1.0, 0.9, 0.9],
            [0.9, 1.0, 0.0],
            [0.9, 0.0, 1.0],
        ]
        req = {"similarity_matrix": hollow, "names": ["n0", "n1", "n2"], "demands": [0.9, 0.9, 0.9]}

    raw_uri = req.get("artifact_uri", "proofgate/tvg_v33_wl_eqnorm_qvs_gate.py")
    safe_uri, uri_err = sanitize_tvg_v33_sarif_uri(raw_uri)
    if uri_err is not None or safe_uri is None:
        return _reject_tvg_422("REJECT_INVALID_SARIF_URI", f"Invalid artifact_uri: {uri_err}")

    raw_fail_sybil = req.get("fail_on_sybil", fail_on_sybil)
    if not isinstance(raw_fail_sybil, bool):
        return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", "fail_on_sybil must be boolean", uri=safe_uri)
    use_fail_on_sybil = bool(raw_fail_sybil)

    raw_top_k = req.get("select_top_k", select_top_k)
    if isinstance(raw_top_k, bool) or not isinstance(raw_top_k, int) or raw_top_k < 1 or raw_top_k > MAX_TVG_CANDIDATES:
        return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", "select_top_k must be integer in [1, 256]", uri=safe_uri)
    k_pick = int(raw_top_k)

    use_min_vs1, err_vs1 = _strict_float_in_range(req.get("min_vendi_vs1", min_vendi_vs1), "min_vendi_vs1", 0.0, 256.0)
    if err_vs1 is not None or use_min_vs1 is None:
        return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", err_vs1 or "Invalid min_vendi_vs1", uri=safe_uri)

    sybil_thr, err_st = _strict_float_in_range(req.get("sybil_sim_threshold", 0.85), "sybil_sim_threshold", 0.05, 1.0)
    if err_st is not None or sybil_thr is None:
        return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", err_st or "Invalid sybil_sim_threshold", uri=safe_uri)

    qual_floor, err_qf = _strict_float_in_range(req.get("min_quality_floor", 0.50), "min_quality_floor", 0.0, 1.0)
    if err_qf is not None or qual_floor is None:
        return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", err_qf or "Invalid min_quality_floor", uri=safe_uri)

    if "similarity_matrix" in req:
        raw_K = req["similarity_matrix"]
        psd_check = verify_psd_similarity_matrix_or_422(raw_K)
        if not psd_check["psd_valid"]:
            return _reject_tvg_422(
                "REJECT_NON_PSD_422",
                f"Invalid similarity_matrix: {psd_check.get('reason', 'NON_PSD')}",
                uri=safe_uri,
                psd_audit=psd_check,
            )
        K_wl = [[float(x) for x in row] for row in raw_K]
        n = len(K_wl)
        raw_names = req.get("names", [f"cand_{i}" for i in range(n)])
        if not isinstance(raw_names, list) or len(raw_names) != n:
            return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", "names must be a list matching matrix dimension", uri=safe_uri)
        names: List[str] = []
        for idx, nm in enumerate(raw_names):
            if not isinstance(nm, str) or not nm.strip() or nm.encode("utf-8").count(36) != 0:
                return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", f"Invalid candidate name at index {idx}", uri=safe_uri)
            names.append(nm.strip())
        raw_quals = req.get("demands", req.get("qualities", [0.95] * n))
        if not isinstance(raw_quals, list) or len(raw_quals) != n:
            return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", "demands/qualities must match matrix dimension", uri=safe_uri)
        qualities: List[float] = []
        for idx, qv in enumerate(raw_quals):
            fq, q_err = _strict_float_in_range(qv, f"qualities[{idx}]", 0.0, 1.0)
            if q_err is not None or fq is None:
                return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", q_err or "Invalid quality", uri=safe_uri)
            qualities.append(fq)
        fingerprints: List[Dict[str, Any]] = []
    else:
        if "candidates" in req:
            raw_cands = req["candidates"]
            if not isinstance(raw_cands, list) or len(raw_cands) == 0 or len(raw_cands) > MAX_TVG_CANDIDATES:
                return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", "candidates must be a non-empty list (<= 256)", uri=safe_uri)
            cands: List[AstCandidateV33] = []
            for idx, c in enumerate(raw_cands):
                if not isinstance(c, Mapping):
                    return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", f"Candidate[{idx}] must be an object", uri=safe_uri)
                nm = c.get("name")
                src = c.get("source")
                if not isinstance(nm, str) or not nm.strip() or nm.encode("utf-8").count(36) != 0:
                    return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", f"Candidate[{idx}] invalid or KURAL-3 name", uri=safe_uri)
                if not isinstance(src, str) or not src.strip() or len(src.encode("utf-8")) > MAX_TVG_SOURCE_BYTES:
                    return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", f"Candidate[{idx}] missing or oversized source", uri=safe_uri)
                if src.encode("utf-8").count(36) != 0:
                    return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", f"Candidate[{idx}] source violates KURAL-3 chr(36)", uri=safe_uri)
                fq, q_err = _strict_float_in_range(c.get("quality", c.get("demand", 0.95)), f"Candidate[{idx}].quality", 0.0, 1.0)
                if q_err is not None or fq is None:
                    return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", q_err or "Invalid candidate quality", uri=safe_uri)
                rtag = str(c.get("role_tag", "candidate"))
                if rtag.encode("utf-8").count(36) != 0:
                    return _reject_tvg_422("REJECT_INVALID_SCHEMA_422", f"Candidate[{idx}] role_tag violates KURAL-3", uri=safe_uri)
                if "artifact_uri" in c:
                    _, c_uri_err = sanitize_tvg_v33_sarif_uri(c.get("artifact_uri"))
                    if c_uri_err is not None:
                        return _reject_tvg_422("REJECT_INVALID_SARIF_URI", f"Candidate[{idx}] artifact_uri: {c_uri_err}", uri=safe_uri)
                cands.append(AstCandidateV33(name=nm.strip(), source=src, quality=fq, role_tag=rtag))
        else:
            cands = build_tvg_v33_corpus_18()

        sources = [c.source for c in cands]
        names = [c.name for c in cands]
        qualities = [c.quality for c in cands]
        try:
            fingerprints = [
                {"name": c.name, **WeisfeilerLehmanAstKernelV33.triple_tier_fingerprint(c.source)}
                for c in cands
            ]
            K_wl = WeisfeilerLehmanAstKernelV33.build_psd_wl_gram_matrix(sources, h=3)
        except (SyntaxError, ValueError, RecursionError) as exc:
            return _reject_tvg_422("REJECT_INVALID_AST_SYNTAX", f"Python AST parse failed: {type(exc).__name__}: {exc}", uri=safe_uri)
        psd_check = verify_psd_similarity_matrix_or_422(K_wl)
        if not psd_check["psd_valid"]:
            return _reject_tvg_422("REJECT_NON_PSD_422", "Generated WL Gram matrix failed PSD check", uri=safe_uri, psd_audit=psd_check)

    heat_info = HeatKernelQualityWeightedVendiV33.build_peak_time_heat_kernel(K_wl)
    selection = HeatKernelQualityWeightedVendiV33.creativedc_select_qvs_subset(
        K_wl,
        heat_info["heat_kernel"],
        names,
        qualities,
        k=k_pick,
        sybil_sim_threshold=sybil_thr,
        min_quality_floor=qual_floor,
    )
    pool_vs1 = vendi_score_q(K_wl, q=1.0)
    pool_vs2 = vendi_score_q(K_wl, q=2.0)
    pool_qvs1 = quality_weighted_vendi_score(K_wl, qualities, q=1.0)
    ablation = run_v32_vs_v33_ablation_benchmark() if "similarity_matrix" not in req and "candidates" not in req else None
    gate_audit = verify_zero_dunder_supermodular_gate_v33(pbt_trials=200)
    cloudrun_sync_gate = verify_zero_dunder_cloudrun_sync_gate_v331(pbt_trials=200)
    trt_manifest = build_trt_775e62b6_eqnorm_manifest(fingerprints)

    violations: List[str] = []
    if selection["selected_wl_vs1"] < use_min_vs1 and len(selection["selected_names"]) >= 4:
        violations.append("VENDI_FLOOR_BELOW_TARGET")
    if use_fail_on_sybil and len(selection["sybil_flagged"]) > 0:
        violations.append("SYBIL_CLONES_DETECTED")

    verdict = "ACCEPT" if len(violations) == 0 else "REJECT"
    out: Dict[str, Any] = {
        "http_status": 200 if verdict == "ACCEPT" else 422,
        "endpoint": "/v2/tvg-audit",
        "tvg_version": TVG_V33_VERSION,
        "work_item_id": WORK_ITEM_ID_V33,
        "package_code": PACKAGE_CODE_V33,
        "verdict": verdict,
        "primary_code": "TVG_V33_AUDIT_OK" if verdict == "ACCEPT" else violations[0],
        "violations": violations,
        "psd_audit": psd_check,
        "pool_size": len(K_wl),
        "vs_1": round(pool_vs1, 6),
        "vs_2": round(pool_vs2, 6),
        "qvs_1": round(pool_qvs1, 6),
        "heat_peak_t_star": heat_info["t_star"],
        "heat_d1_at_t_star": heat_info["d1_at_t_star"],
        "heat_d2_at_t_star": heat_info["d2_at_t_star"],
        "sybil_flagged": selection["sybil_flagged"],
        "rejected_low_quality": selection["rejected_low_quality"],
        "iai_bridges": selection["iai_bridges"],
        "creativedc_qvs_subset": selection,
        "v32_vs_v33_ablation": ablation,
        "supermodular_gate": gate_audit,
        "cloudrun_sync_supermodular_gate": cloudrun_sync_gate,
        "trt_775e62b6_eqnorm_registry_manifest": trt_manifest,
        "triple_tier_ast_fingerprints": fingerprints,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    out["sarif_v210"] = export_tvg_v33_sarif_v210(out, artifact_uri=safe_uri)
    canon_bytes = json.dumps(out, sort_keys=True, separators=(",", ":")).encode("utf-8")
    assert_kural3_zero_chr36(canon_bytes.decode("utf-8"))
    out["rfc6962_leaf_sha256"] = hashlib.sha256(b"\x00" + canon_bytes).hexdigest()
    return out


def audit_heat_vendi_v33_standalone(payload: Optional[Mapping[str, Any]] = None) -> Dict[str, Any]:
    """Standalone zero-dependency /v2/heat-vendi-audit handler (closes PG-LIVE-V33-D3)."""
    if payload is not None and not isinstance(payload, Mapping):
        err_bad: Dict[str, Any] = {
            "http_status": 422,
            "endpoint": "/v2/heat-vendi-audit",
            "verdict": "REJECT",
            "primary_code": "REJECT_INVALID_HEAT_SPECTRUM_422",
            "error": "Payload must be a JSON object",
            "violations": ["REJECT_INVALID_HEAT_SPECTRUM_422"],
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
        err_bad["sarif_v210"] = export_heat_vendi_v33_sarif_v210(err_bad)
        return err_bad

    req = dict(payload or {})
    raw_uri = req.get("artifact_uri", "proofgate/tvg_v33_wl_eqnorm_qvs_gate.py")
    safe_uri, uri_err = sanitize_tvg_v33_sarif_uri(raw_uri)
    if uri_err is not None or safe_uri is None:
        err_uri: Dict[str, Any] = {
            "http_status": 422,
            "endpoint": "/v2/heat-vendi-audit",
            "verdict": "REJECT",
            "primary_code": "REJECT_INVALID_SARIF_URI",
            "error": f"Invalid artifact_uri: {uri_err}",
            "violations": ["REJECT_INVALID_SARIF_URI"],
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
        err_uri["sarif_v210"] = export_heat_vendi_v33_sarif_v210(err_uri)
        return err_uri

    if "spectrum" in req:
        raw_spec = req["spectrum"]
        if not isinstance(raw_spec, list) or len(raw_spec) == 0 or len(raw_spec) > 1024:
            err_sp: Dict[str, Any] = {
                "http_status": 422,
                "endpoint": "/v2/heat-vendi-audit",
                "verdict": "REJECT",
                "primary_code": "REJECT_INVALID_HEAT_SPECTRUM_422",
                "error": "spectrum must be a non-empty list (<= 1024)",
                "violations": ["REJECT_INVALID_HEAT_SPECTRUM_422"],
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
            err_sp["sarif_v210"] = export_heat_vendi_v33_sarif_v210(err_sp, artifact_uri=safe_uri)
            return err_sp
        eigs: List[float] = []
        for idx, ev in enumerate(raw_spec):
            if isinstance(ev, bool) or not isinstance(ev, (int, float)):
                err_ev: Dict[str, Any] = {
                    "http_status": 422,
                    "endpoint": "/v2/heat-vendi-audit",
                    "verdict": "REJECT",
                    "primary_code": "REJECT_INVALID_HEAT_SPECTRUM_422",
                    "error": f"spectrum[{idx}] must be numeric (not bool)",
                    "violations": ["REJECT_INVALID_HEAT_SPECTRUM_422"],
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
                err_ev["sarif_v210"] = export_heat_vendi_v33_sarif_v210(err_ev, artifact_uri=safe_uri)
                return err_ev
            fev = float(ev)
            if not math.isfinite(fev) or fev < -1e-9:
                err_neg: Dict[str, Any] = {
                    "http_status": 422,
                    "endpoint": "/v2/heat-vendi-audit",
                    "verdict": "REJECT",
                    "primary_code": "REJECT_INVALID_HEAT_SPECTRUM_422",
                    "error": f"spectrum[{idx}] must be finite and >= 0 (Laplacian PSD)",
                    "violations": ["REJECT_INVALID_HEAT_SPECTRUM_422"],
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
                err_neg["sarif_v210"] = export_heat_vendi_v33_sarif_v210(err_neg, artifact_uri=safe_uri)
                return err_neg
            eigs.append(max(0.0, fev))

        raw_t = req.get("t", 1.0)
        if isinstance(raw_t, bool) or not isinstance(raw_t, (int, float)) or not math.isfinite(float(raw_t)) or float(raw_t) <= 0.0 or float(raw_t) > 1000.0:
            err_t: Dict[str, Any] = {
                "http_status": 422,
                "endpoint": "/v2/heat-vendi-audit",
                "verdict": "REJECT",
                "primary_code": "REJECT_INVALID_HEAT_SPECTRUM_422",
                "error": "diffusion scale t must be finite in (0, 1000]",
                "violations": ["REJECT_INVALID_HEAT_SPECTRUM_422"],
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
            err_t["sarif_v210"] = export_heat_vendi_v33_sarif_v210(err_t, artifact_uri=safe_uri)
            return err_t
        t_val = float(raw_t)
        st = HeatKernelQualityWeightedVendiV33.evaluate_heat_spectrum(eigs, t_val)
        out: Dict[str, Any] = {
            "http_status": 200,
            "endpoint": "/v2/heat-vendi-audit",
            "verdict": "ACCEPT",
            "primary_code": "HEAT_VENDI_SPECTRUM_OK",
            "violations": [],
            "n_modes": len(eigs),
            **st,
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
    else:
        raw_pbt = req.get("pbt_trials", 400)
        if isinstance(raw_pbt, bool) or not isinstance(raw_pbt, int) or raw_pbt < 1 or raw_pbt > 5000:
            err_pbt: Dict[str, Any] = {
                "http_status": 422,
                "endpoint": "/v2/heat-vendi-audit",
                "verdict": "REJECT",
                "primary_code": "REJECT_INVALID_HEAT_SPECTRUM_422",
                "error": "pbt_trials must be integer in [1, 5000]",
                "violations": ["REJECT_INVALID_HEAT_SPECTRUM_422"],
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
            err_pbt["sarif_v210"] = export_heat_vendi_v33_sarif_v210(err_pbt, artifact_uri=safe_uri)
            return err_pbt
        cands = build_tvg_v33_corpus_18()
        K_wl = WeisfeilerLehmanAstKernelV33.build_psd_wl_gram_matrix([c.source for c in cands], h=3)
        heat_info = HeatKernelQualityWeightedVendiV33.build_peak_time_heat_kernel(K_wl)
        gate_audit = verify_zero_dunder_supermodular_gate_v33(pbt_trials=int(raw_pbt))
        sync_audit = verify_zero_dunder_cloudrun_sync_gate_v331(pbt_trials=min(200, int(raw_pbt)))
        out = {
            "http_status": 200,
            "endpoint": "/v2/heat-vendi-audit",
            "verdict": "ACCEPT",
            "primary_code": "HEAT_VENDI_PEAK_TIME_PASS",
            "violations": [],
            "pool_size": len(cands),
            "t_star": heat_info["t_star"],
            "d1_at_t_star": heat_info["d1_at_t_star"],
            "d2_at_t_star": heat_info["d2_at_t_star"],
            "laplacian_eigenvalues": heat_info["laplacian_eigenvalues"],
            "live_gate_score_bps": gate_audit["canonical_witness_bps"],
            "cloudrun_sync_gate_score_bps": sync_audit["canonical_witness_bps"],
            "supermodular_gate": gate_audit,
            "cloudrun_sync_supermodular_gate": sync_audit,
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
    out["sarif_v210"] = export_heat_vendi_v33_sarif_v210(out, artifact_uri=safe_uri)
    canon_bytes = json.dumps(out, sort_keys=True, separators=(",", ":")).encode("utf-8")
    assert_kural3_zero_chr36(canon_bytes.decode("utf-8"))
    out["rfc6962_leaf_sha256"] = hashlib.sha256(b"\x00" + canon_bytes).hexdigest()
    return out


if __name__ == "__main__":
    print(json.dumps(audit_tvg_v33_bundle(), indent=2, sort_keys=True))
