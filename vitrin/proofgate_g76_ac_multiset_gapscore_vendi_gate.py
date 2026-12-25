# SPDX-License-Identifier: MIT
"""ProofGate G76 (v0.76.2): Hardened Confluent Bottom-Up AC-Multiset E-Graph Canonicalizer,
Fail-Closed GapScore (Demand x Defensibility) Evolutionary Selector, PSD-Verified Vendi VS_2 /
Exact O(N) VAS_2, Lean 4 Kernel-vs-Native Trust-Boundary Gate, and Zero-Call 6-Ring Gate.

Hardened in v0.76.1 (closing 5 live red-team defects G76-D1..D5 found in v0.76.0):
- G76-D1: NaN/Inf/bool-hijack in score_gap_candidates (min(1.0, nan)==1.0) -> fail-closed.
- G76-D2: Lean 4 char-literal '"' blinding, s!"{...}" interpolation blinding, r#"..."# raw strings,
          noncomputable/scoped/local axiom, csimp, and Lean.ofReduceNat -> full Lean 4 lexer.
- G76-D3: Dead ast.AnnAssign, standalone constant Expr, Pass, and trivial try/finally wrappers
          defeating AC-multiset clone dedup -> normalized and pruned.
- G76-D4: Non-PSD matrix silent acceptance & zero-diagonal ZeroDivisionError in vendi_vs2 /
          exact_loo_vas2_linear -> pure-Python pivoted LDL^T PSD verification.
- G76-D5: Boolean AC identity/absorber laws (AC_LAND/AC_LOR) & bool-int collision -> folded.

Hardened in v0.76.2 (closing 5 live red-team defects G76-D6..D10 found in v0.76.1):
- G76-D6: ReLU-clamped cosine_similarity_matrix (max(0.0, raw)) broke PSD on signed unit vectors
          (e.g. 4 circle vectors at 0/35/70/105 deg, pivot -0.103948) -> exact PSD Gram/shifted/squared.
- G76-D7: ast.If dropped body/orelse (false hash collisions) and failed to prune static if False/True
          branches -> recursive block canonicalizer + pure-AST static truthiness pruning.
- G76-D8: Lean 4 trust boundary bypassed by @[attr] axiom, same-line '; axiom', and f!"{by sorry}"
          format interpolation -> attribute/semicolon-aware axiom rule + f! lexer + {{ escape handling.
- G76-D9: ast.For and ast.While erased loop target/iter/test/body/orelse -> full recursive loop
          canonicalization + ast.AugAssign support.
- G76-D10: Added zero-call (co_names == ()) 6-ring cyclic supermodular certification gate
          evaluate_g76_six_ring_gate with exact Lean 4.36.0 --trust=0 integer parity.

Zero external dependencies (Python 3 stdlib only). Zero ASCII-36 bytes.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import hashlib
import json
import math
import re
from collections import Counter
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

MODULE_VERSION = "0.76.2"


# ---------------------------------------------------------------------------
# 0. Zero-Call Pure-AST 6-Ring Cyclic Supermodular Certification Gate (G76-D10)
# ---------------------------------------------------------------------------

def evaluate_g76_six_ring_gate(
    r_ac_canon: int,
    r_ctrl_flow: int,
    r_psd_kernel: int,
    r_vas2_parity: int,
    r_gap_score: int,
    r_lean_trust: int,
) -> int:
    """Pure-AST zero-call (co_names == ()) 6-ring C_6 cyclic supermodular gate (bps).

    Sentinel contract (1-to-1 with formal/ProofGateG76AcMultisetGapScoreSoundness.lean):
    - bool input -> -35000 bps
    - non-int (float/complex/str/None) or out-of-range (<0 or >100) -> -31000 bps
    - sub-floor (<60 on any ring) -> -28500 bps
    - passing [60..100]^6 -> [3600..82800] bps (lock80=38400, cliff=32100, H_mix=+2)
    """
    zero = 0
    try:
        if (
            r_ac_canon is True or r_ac_canon is False
            or r_ctrl_flow is True or r_ctrl_flow is False
            or r_psd_kernel is True or r_psd_kernel is False
            or r_vas2_parity is True or r_vas2_parity is False
            or r_gap_score is True or r_gap_score is False
            or r_lean_trust is True or r_lean_trust is False
        ):
            return -35000
        if (
            (r_ac_canon - r_ac_canon) is not zero
            or (r_ctrl_flow - r_ctrl_flow) is not zero
            or (r_psd_kernel - r_psd_kernel) is not zero
            or (r_vas2_parity - r_vas2_parity) is not zero
            or (r_gap_score - r_gap_score) is not zero
            or (r_lean_trust - r_lean_trust) is not zero
        ):
            return -31000
        if (
            r_ac_canon < 0 or r_ac_canon > 100
            or r_ctrl_flow < 0 or r_ctrl_flow > 100
            or r_psd_kernel < 0 or r_psd_kernel > 100
            or r_vas2_parity < 0 or r_vas2_parity > 100
            or r_gap_score < 0 or r_gap_score > 100
            or r_lean_trust < 0 or r_lean_trust > 100
        ):
            return -31000
    except:
        return -31000
    if (
        r_ac_canon < 60
        or r_ctrl_flow < 60
        or r_psd_kernel < 60
        or r_vas2_parity < 60
        or r_gap_score < 60
        or r_lean_trust < 60
    ):
        return -28500
    return (
        10 * (r_ac_canon + r_ctrl_flow + r_psd_kernel + r_vas2_parity + r_gap_score + r_lean_trust)
        + 2 * (
            r_ac_canon * r_ctrl_flow
            + r_ctrl_flow * r_psd_kernel
            + r_psd_kernel * r_vas2_parity
            + r_vas2_parity * r_gap_score
            + r_gap_score * r_lean_trust
            + r_lean_trust * r_ac_canon
        )
        - 43200
    )


# ---------------------------------------------------------------------------
# 1. Confluent Bottom-Up AC-Multiset AST Canonicalizer (Hardened v0.76.2)
# ---------------------------------------------------------------------------

AC_BINOP_TAGS = {
    ast.Add: "AC_ADD",
    ast.Mult: "AC_MUL",
    ast.BitAnd: "AC_BAND",
    ast.BitOr: "AC_BOR",
    ast.BitXor: "AC_BXOR",
}

NON_AC_BINOP_TAGS = {
    ast.Sub: "SUB",
    ast.Div: "DIV",
    ast.FloorDiv: "FDIV",
    ast.Mod: "MOD",
    ast.Pow: "POW",
    ast.LShift: "LSH",
    ast.RShift: "RSH",
}

AC_BOOLOP_TAGS = {
    ast.And: "AC_LAND",
    ast.Or: "AC_LOR",
}

AC_IDENTITIES = {
    "AC_ADD": 0,
    "AC_MUL": 1,
    "AC_BOR": 0,
    "AC_BXOR": 0,
}

AC_ABSORBERS = {
    "AC_MUL": 0,
    "AC_BAND": 0,
}

AC_BOOL_IDENTITIES = {
    "AC_LAND": "BOOL(1)",
    "AC_LOR": "BOOL(0)",
}

AC_BOOL_ABSORBERS = {
    "AC_LAND": "BOOL(0)",
    "AC_LOR": "BOOL(1)",
}


def _parse_num_token(tok: str) -> Optional[float]:
    if tok.startswith("INT(") and tok.endswith(")"):
        return int(tok[4:-1])
    if tok.startswith("FLT(") and tok.endswith(")"):
        val = float(tok[4:-1])
        return val if math.isfinite(val) else None
    return None


def _split_top_level_csv(body: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    start = 0
    for i, ch in enumerate(body):
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(body[start:i])
            start = i + 1
    parts.append(body[start:])
    return parts


def _fold_ac_constants(tag: str, nums: List[float]) -> Optional[float]:
    if not nums:
        return None
    if any(type(n) is bool or not math.isfinite(float(n)) for n in nums):
        return None
    if tag == "AC_ADD":
        val: float = sum(nums)
    elif tag == "AC_MUL":
        val = 1
        for n in nums:
            val *= n
    elif tag == "AC_BAND" and all(type(n) is int for n in nums):
        iv = int(nums[0])
        for n in nums[1:]:
            iv &= int(n)
        return iv
    elif tag == "AC_BOR" and all(type(n) is int for n in nums):
        iv = 0
        for n in nums:
            iv |= int(n)
        return iv
    elif tag == "AC_BXOR" and all(type(n) is int for n in nums):
        iv = 0
        for n in nums:
            iv ^= int(n)
        return iv
    else:
        return None
    if not math.isfinite(float(val)):
        return None
    if isinstance(val, float) and val.is_integer():
        return int(val)
    if type(val) is int:
        return val
    return val


def _eval_static_truthiness(node: ast.AST) -> Optional[bool]:
    """Pure-AST static truthiness evaluator for dead-branch pruning (G76-D7)."""
    if isinstance(node, ast.Constant):
        if isinstance(node.value, (bool, int, float, str, bytes)) or node.value is None:
            return bool(node.value)
        return None
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        sub = _eval_static_truthiness(node.operand)
        return None if sub is None else (not sub)
    if isinstance(node, ast.BoolOp):
        vals = [_eval_static_truthiness(v) for v in node.values]
        if isinstance(node.op, ast.And):
            if any(v is False for v in vals):
                return False
            if all(v is True for v in vals):
                return True
            return None
        if isinstance(node.op, ast.Or):
            if any(v is True for v in vals):
                return True
            if all(v is False for v in vals):
                return False
            return None
    return None


@dataclass(frozen=True)
class AcCanonicalResult:
    canonical_sexpr: str
    canonical_sha256: str
    raw_unparse_sha256: str
    ac_flattens: int
    dead_stmts_pruned: int
    multiset_signature: Tuple[str, ...]


class _AcExprCanonicalizer:
    """Bottom-up confluent AC-multiset canonicalizer.

    Normalizing children first exposes nested same-tag AC nodes hidden beneath
    identity wrappers such as `(v + (w + t)) * 1` and boolean identity wrappers
    such as `(x and True) or False`. Strictly preserves positional parameter
    indexing (P0, P1, ...).
    """

    def __init__(self, param_map: Dict[str, str], local_map: Dict[str, str]) -> None:
        self.param_map = param_map
        self.local_map = local_map
        self.ac_flattens = 0
        self.op_tokens: List[str] = []

    def _canon_ac_group(self, tag: str, raw_children: Sequence[ast.AST]) -> str:
        norm_children: List[str] = []
        prefix = f"{tag}["
        for child in raw_children:
            c_str = self.canon_expr(child)
            if c_str.startswith(prefix) and c_str.endswith("]"):
                self.ac_flattens += 1
                norm_children.extend(_split_top_level_csv(c_str[len(prefix) : -1]))
            else:
                norm_children.append(c_str)

        if tag in AC_BOOL_ABSORBERS:
            absorber_tok = AC_BOOL_ABSORBERS[tag]
            ident_tok = AC_BOOL_IDENTITIES[tag]
            if absorber_tok in norm_children:
                return absorber_tok
            filtered = [item for item in norm_children if item != ident_tok]
            if not filtered:
                return ident_tok
            if len(filtered) == 1:
                return filtered[0]
            filtered.sort()
            self.op_tokens.append(f"{tag}:arity={len(filtered)}")
            return f"{tag}[{','.join(filtered)}]"

        nums: List[float] = []
        sym_exprs: List[str] = []
        for item in norm_children:
            num_val = _parse_num_token(item)
            if num_val is not None:
                nums.append(num_val)
            else:
                sym_exprs.append(item)

        folded = _fold_ac_constants(tag, nums)
        if tag in AC_ABSORBERS and folded is not None and type(folded) is not bool and folded == AC_ABSORBERS[tag]:
            return f"INT({AC_ABSORBERS[tag]})"
        if folded is not None:
            if not (sym_exprs and tag in AC_IDENTITIES and type(folded) is not bool and folded == AC_IDENTITIES[tag]):
                c_tok = f"INT({folded})" if type(folded) is int else f"FLT({folded:.8g})"
                sym_exprs.append(c_tok)
        if not sym_exprs:
            return f"INT({AC_IDENTITIES.get(tag, 0)})"
        if len(sym_exprs) == 1:
            return sym_exprs[0]

        sym_exprs.sort()
        self.op_tokens.append(f"{tag}:arity={len(sym_exprs)}")
        return f"{tag}[{','.join(sym_exprs)}]"

    def canon_expr(self, node: ast.AST) -> str:
        if isinstance(node, ast.Constant):
            if type(node.value) is bool:
                return f"BOOL({int(node.value)})"
            if type(node.value) is int:
                return f"INT({node.value})"
            if type(node.value) is float:
                if not math.isfinite(node.value):
                    return f"NONFINITE({node.value})"
                if node.value == 0.0:
                    return "INT(0)"
                return f"INT({int(node.value)})" if node.value.is_integer() else f"FLT({node.value:.8g})"
            return f"CONST({type(node.value).__name__}:{repr(node.value)})"

        if isinstance(node, ast.Name):
            if node.id in self.param_map:
                return self.param_map[node.id]
            if node.id in self.local_map:
                return self.local_map[node.id]
            self.op_tokens.append(f"FREE:{node.id}")
            return f"FREE({node.id})"

        if isinstance(node, ast.UnaryOp):
            op_name = type(node.op).__name__.upper()
            sub = self.canon_expr(node.operand)
            self.op_tokens.append(f"UN:{op_name}")
            return f"UN({op_name},{sub})"

        if isinstance(node, ast.BinOp):
            op_type = type(node.op)
            if op_type in AC_BINOP_TAGS:
                return self._canon_ac_group(AC_BINOP_TAGS[op_type], (node.left, node.right))
            tag = NON_AC_BINOP_TAGS.get(op_type, op_type.__name__.upper())
            left_s = self.canon_expr(node.left)
            right_s = self.canon_expr(node.right)
            self.op_tokens.append(f"NONAC:{tag}")
            return f"{tag}({left_s},{right_s})"

        if isinstance(node, ast.BoolOp):
            op_type = type(node.op)
            tag = AC_BOOLOP_TAGS[op_type]
            return self._canon_ac_group(tag, node.values)

        if isinstance(node, ast.Compare):
            left_s = self.canon_expr(node.left)
            ops_s = ",".join(type(o).__name__.upper() for o in node.ops)
            comps_s = ",".join(self.canon_expr(c) for c in node.comparators)
            self.op_tokens.append(f"CMP:{ops_s}")
            return f"CMP({left_s};[{ops_s}];[{comps_s}])"

        if isinstance(node, ast.IfExp):
            t_s = self.canon_expr(node.test)
            b_s = self.canon_expr(node.body)
            o_s = self.canon_expr(node.orelse)
            self.op_tokens.append("IFEXP")
            return f"IFEXP({t_s},{b_s},{o_s})"

        if isinstance(node, ast.Call):
            fn_s = self.canon_expr(node.func)
            args_s = ",".join(self.canon_expr(a) for a in node.args)
            kw_s = ",".join(
                f"{k.arg}={self.canon_expr(k.value)}"
                for k in sorted(node.keywords, key=lambda kv: kv.arg or "")
            )
            self.op_tokens.append(f"CALL:{fn_s}")
            return f"CALL({fn_s};[{args_s}];[{kw_s}])"

        if isinstance(node, (ast.Tuple, ast.List)):
            kind = "TUP" if isinstance(node, ast.Tuple) else "LST"
            elems = ",".join(self.canon_expr(e) for e in node.elts)
            self.op_tokens.append(f"{kind}:{len(node.elts)}")
            return f"{kind}({elems})"

        if isinstance(node, ast.Subscript):
            v_s = self.canon_expr(node.value)
            sl_s = self.canon_expr(node.slice)
            self.op_tokens.append("SUBSCRIPT")
            return f"SUBSCRIPT({v_s},{sl_s})"

        self.op_tokens.append(type(node).__name__.upper())
        return type(node).__name__.upper()


def _collect_used_names(node: ast.AST) -> set[str]:
    used: set[str] = set()
    for sub in ast.walk(node):
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
            used.add(sub.id)
    return used


def _is_noop_stmt(stmt: ast.stmt) -> bool:
    if isinstance(stmt, ast.Pass):
        return True
    if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
        return True
    return False


def _unwrap_dead_blocks(stmts: Sequence[ast.stmt]) -> Tuple[List[ast.stmt], int]:
    """Recursively strips standalone constant expressions, pass statements,
    trivial try/finally wrappers, and statically dead if/while branches (G76-D3, G76-D7)."""
    out: List[ast.stmt] = []
    pruned = 0
    for stmt in stmts:
        if _is_noop_stmt(stmt):
            pruned += 1
            continue
        if (
            isinstance(stmt, ast.Try)
            and not stmt.handlers
            and not stmt.orelse
            and all(_is_noop_stmt(f) for f in stmt.finalbody)
        ):
            pruned += len(stmt.finalbody) + 1
            inner, inner_pruned = _unwrap_dead_blocks(stmt.body)
            out.extend(inner)
            pruned += inner_pruned
            continue
        if isinstance(stmt, ast.If):
            static_val = _eval_static_truthiness(stmt.test)
            if static_val is False:
                pruned += 1 + len(stmt.body)
                inner, inner_pruned = _unwrap_dead_blocks(stmt.orelse)
                out.extend(inner)
                pruned += inner_pruned
                continue
            if static_val is True:
                pruned += 1 + len(stmt.orelse)
                inner, inner_pruned = _unwrap_dead_blocks(stmt.body)
                out.extend(inner)
                pruned += inner_pruned
                continue
        if isinstance(stmt, ast.While):
            static_val = _eval_static_truthiness(stmt.test)
            if static_val is False:
                pruned += 1 + len(stmt.body)
                inner, inner_pruned = _unwrap_dead_blocks(stmt.orelse)
                out.extend(inner)
                pruned += inner_pruned
                continue
        out.append(stmt)
    return out, pruned


def _bind_target(target: ast.AST, param_map: Dict[str, str], local_map: Dict[str, str]) -> str:
    if isinstance(target, ast.Name):
        if target.id in param_map:
            return param_map[target.id]
        if target.id not in local_map:
            local_map[target.id] = f"L{len(local_map)}"
        return local_map[target.id]
    if isinstance(target, (ast.Tuple, ast.List)):
        elems = ",".join(_bind_target(e, param_map, local_map) for e in target.elts)
        return f"TUP({elems})"
    return type(target).__name__.upper()


def _canonicalize_stmt_block(
    stmts: Sequence[ast.stmt],
    canon: _AcExprCanonicalizer,
    param_map: Dict[str, str],
    local_map: Dict[str, str],
) -> Tuple[List[str], int]:
    """Recursively canonicalizes statement blocks including If/For/While/AugAssign (G76-D7, G76-D9)."""
    unwrapped, pruned = _unwrap_dead_blocks(stmts)
    stmt_strs: List[str] = []
    for stmt in unwrapped:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            val_s = canon.canon_expr(stmt.value)
            lhs = _bind_target(stmt.targets[0], param_map, local_map)
            stmt_strs.append(f"LET({lhs}={val_s})")
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
            val_s = canon.canon_expr(stmt.value)
            lhs = _bind_target(stmt.target, param_map, local_map)
            stmt_strs.append(f"LET({lhs}={val_s})")
        elif isinstance(stmt, ast.AugAssign):
            op_type = type(stmt.op)
            op_tag = AC_BINOP_TAGS.get(op_type, NON_AC_BINOP_TAGS.get(op_type, op_type.__name__.upper()))
            val_s = canon.canon_expr(stmt.value)
            lhs = _bind_target(stmt.target, param_map, local_map)
            canon.op_tokens.append(f"AUG:{op_tag}")
            stmt_strs.append(f"AUG({lhs},{op_tag},{val_s})")
        elif isinstance(stmt, ast.Return):
            ret_s = "NONE" if stmt.value is None else canon.canon_expr(stmt.value)
            stmt_strs.append(f"RET({ret_s})")
        elif isinstance(stmt, ast.If):
            t_s = canon.canon_expr(stmt.test)
            then_strs, p1 = _canonicalize_stmt_block(stmt.body, canon, param_map, local_map)
            else_strs, p2 = _canonicalize_stmt_block(stmt.orelse, canon, param_map, local_map)
            pruned += p1 + p2
            canon.op_tokens.append("CTRL:IF")
            stmt_strs.append(f"IF({t_s};THEN[{';'.join(then_strs)}];ELSE[{';'.join(else_strs)}])")
        elif isinstance(stmt, ast.For):
            iter_s = canon.canon_expr(stmt.iter)
            tgt_s = _bind_target(stmt.target, param_map, local_map)
            body_strs, p1 = _canonicalize_stmt_block(stmt.body, canon, param_map, local_map)
            else_strs, p2 = _canonicalize_stmt_block(stmt.orelse, canon, param_map, local_map)
            pruned += p1 + p2
            canon.op_tokens.append("CTRL:FOR")
            stmt_strs.append(f"FOR({tgt_s};{iter_s};BODY[{';'.join(body_strs)}];ELSE[{';'.join(else_strs)}])")
        elif isinstance(stmt, ast.While):
            t_s = canon.canon_expr(stmt.test)
            body_strs, p1 = _canonicalize_stmt_block(stmt.body, canon, param_map, local_map)
            else_strs, p2 = _canonicalize_stmt_block(stmt.orelse, canon, param_map, local_map)
            pruned += p1 + p2
            canon.op_tokens.append("CTRL:WHILE")
            stmt_strs.append(f"WHILE({t_s};BODY[{';'.join(body_strs)}];ELSE[{';'.join(else_strs)}])")
        elif isinstance(stmt, ast.Expr):
            stmt_strs.append(f"EXPR({canon.canon_expr(stmt.value)})")
        else:
            canon.op_tokens.append(f"STMT:{type(stmt).__name__.upper()}")
            stmt_strs.append(type(stmt).__name__.upper())
    return stmt_strs, pruned


def canonicalize_python_ac(source: str) -> AcCanonicalResult:
    """Canonicalizes a Python function or expression modulo bottom-up confluent
    AC-multiset flattening, constant folding, positional parameter De Bruijn
    indexing, static dead-branch/try-finally unwrapping, recursive If/For/While
    block canonicalization, and dead-local/AnnAssign pruning."""
    tree = ast.parse(source)
    raw_unparse_sha256 = hashlib.sha256(ast.unparse(tree).encode("utf-8")).hexdigest()

    fn_node: Optional[ast.FunctionDef] = None
    for stmt in tree.body:
        if isinstance(stmt, ast.FunctionDef):
            fn_node = stmt
            break

    if fn_node is None:
        canon = _AcExprCanonicalizer({}, {})
        exprs = []
        for stmt in tree.body:
            if isinstance(stmt, ast.Expr):
                exprs.append(canon.canon_expr(stmt.value))
        sexpr = "MOD[" + ";".join(exprs) + "]"
        sig = tuple(sorted(canon.op_tokens)) or ("LEAF_ONLY",)
        return AcCanonicalResult(
            canonical_sexpr=sexpr,
            canonical_sha256=hashlib.sha256(sexpr.encode("utf-8")).hexdigest(),
            raw_unparse_sha256=raw_unparse_sha256,
            ac_flattens=canon.ac_flattens,
            dead_stmts_pruned=0,
            multiset_signature=sig,
        )

    param_names = [a.arg for a in fn_node.args.args]
    param_map = {name: f"P{idx}" for idx, name in enumerate(param_names)}

    body_stmts, dead_pruned = _unwrap_dead_blocks(fn_node.body)

    live: set[str] = set()
    kept_rev: List[ast.stmt] = []

    for stmt in reversed(body_stmts):
        if isinstance(stmt, ast.Return):
            if stmt.value is not None:
                live |= _collect_used_names(stmt.value)
            kept_rev.append(stmt)
        elif isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            target_id = stmt.targets[0].id
            if target_id in live:
                live.discard(target_id)
                live |= _collect_used_names(stmt.value)
                kept_rev.append(stmt)
            else:
                dead_pruned += 1
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
            target_id = stmt.target.id
            if target_id in live and stmt.value is not None:
                live.discard(target_id)
                live |= _collect_used_names(stmt.value)
                kept_rev.append(stmt)
            else:
                dead_pruned += 1
        else:
            live |= _collect_used_names(stmt)
            kept_rev.append(stmt)

    kept = list(reversed(kept_rev))

    local_map: Dict[str, str] = {}
    canon = _AcExprCanonicalizer(param_map, local_map)
    stmt_strs, nested_pruned = _canonicalize_stmt_block(kept, canon, param_map, local_map)
    dead_pruned += nested_pruned

    sexpr = f"FN(arity={len(param_names)};{';'.join(stmt_strs)})"
    sig = tuple(sorted(canon.op_tokens)) or ("LEAF_ONLY",)
    return AcCanonicalResult(
        canonical_sexpr=sexpr,
        canonical_sha256=hashlib.sha256(sexpr.encode("utf-8")).hexdigest(),
        raw_unparse_sha256=raw_unparse_sha256,
        ac_flattens=canon.ac_flattens,
        dead_stmts_pruned=dead_pruned,
        multiset_signature=sig,
    )


# ---------------------------------------------------------------------------
# 2. Fail-Closed PSD Vendi VS_2, Exact O(N) LOO VAS_2 & GapScore (G76-D6)
# ---------------------------------------------------------------------------

def _is_finite_number(x: object) -> bool:
    if type(x) is bool:
        return False
    if not isinstance(x, (int, float)):
        return False
    return math.isfinite(float(x))


def _is_finite_vec(vec: Sequence[float]) -> bool:
    if not vec:
        return False
    return all(_is_finite_number(v) for v in vec)


def _normalize_vec(vec: Sequence[float]) -> Tuple[float, ...]:
    if not _is_finite_vec(vec):
        raise ValueError("Vector must be non-empty and contain only finite non-bool numbers")
    norm = math.sqrt(sum(float(v) * float(v) for v in vec))
    if not math.isfinite(norm) or norm <= 1e-15:
        return tuple(0.0 for _ in vec)
    return tuple(float(v) / norm for v in vec)


def _dot(a: Sequence[float], b: Sequence[float]) -> float:
    return sum(float(x) * float(y) for x, y in zip(a, b))


def cosine_similarity_matrix(
    embeddings: Sequence[Sequence[float]],
    *, 
    mode: str = "gram",
) -> List[List[float]]:
    """PSD-preserving cosine similarity matrix (G76-D6 fix).

    Modes:
    - 'gram' (default): K_ij = u_i . u_j in [-1, 1] (exact Gram matrix U U^T, always PSD).
      For non-negative embeddings (e.g. bag-of-tokens), K_ij is automatically in [0, 1].
    - 'shifted': K_ij = (1 + u_i . u_j) / 2 in [0, 1] (convex combination of J and U U^T, always PSD).
    - 'squared': K_ij = (u_i . u_j)^2 in [0, 1] (Hadamard square of U U^T, always PSD by Schur).
    """
    if mode not in ("gram", "shifted", "squared"):
        raise ValueError(f"Unsupported cosine similarity kernel mode: {mode}")
    normed = [_normalize_vec(v) for v in embeddings]
    n = len(normed)
    mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = 1.0
        for j in range(i + 1, n):
            raw = _dot(normed[i], normed[j])
            clamped = max(-1.0, min(1.0, raw)) if math.isfinite(raw) else 0.0
            if mode == "gram":
                s = clamped
            elif mode == "shifted":
                s = 0.5 * (1.0 + clamped)
            else:
                s = clamped * clamped
            mat[i][j] = s
            mat[j][i] = s
    return mat


def validate_psd_kernel(
    sim_matrix: Sequence[Sequence[float]],
    tol: float = 1e-9,
    require_unit_diag: bool = True,
) -> None:
    """Fail-closed pure-Python verification that sim_matrix is finite, symmetric,
    unit-diagonal (optional), and Positive Semidefinite via pivoted LDL^T (G76-D4 fix)."""
    n = len(sim_matrix)
    if n == 0:
        return
    mat: List[List[float]] = []
    for i in range(n):
        row = sim_matrix[i]
        if len(row) != n:
            raise ValueError(f"Similarity matrix is not square at row {i}")
        frow: List[float] = []
        for j, val in enumerate(row):
            if not _is_finite_number(val):
                raise ValueError(f"Non-finite or bool entry at ({i}, {j})")
            fv = float(val)
            if fv < -1.0 - tol or fv > 1.0 + tol:
                raise ValueError(f"Similarity entry out of [-1, 1] at ({i}, {j}): {fv}")
            frow.append(fv)
        mat.append(frow)
    for i in range(n):
        if require_unit_diag and abs(mat[i][i] - 1.0) > tol:
            raise ValueError(f"Unit diagonal violated at ({i}, {i}): {mat[i][i]}")
        for j in range(i + 1, n):
            if abs(mat[i][j] - mat[j][i]) > tol:
                raise ValueError(f"Asymmetric similarity matrix at ({i}, {j})")

    work = [row[:] for row in mat]
    for k in range(n):
        piv_idx = k
        piv_val = work[k][k]
        for i in range(k + 1, n):
            if work[i][i] > piv_val:
                piv_val = work[i][i]
                piv_idx = i
        if piv_val < -tol:
            raise ValueError(f"Similarity matrix is NOT PSD (negative pivot {piv_val:.6g})")
        if piv_val <= tol:
            for i in range(k, n):
                for j in range(k, n):
                    if abs(work[i][j]) > 1e-6:
                        raise ValueError(
                            f"Similarity matrix is NOT PSD (residual {work[i][j]:.6g} with zero pivot)"
                        )
            break
        if piv_idx != k:
            work[k], work[piv_idx] = work[piv_idx], work[k]
            for r in range(n):
                work[r][k], work[r][piv_idx] = work[r][piv_idx], work[r][k]
        inv_p = 1.0 / piv_val
        for i in range(k + 1, n):
            factor = work[i][k] * inv_p
            for j in range(i, n):
                val = work[i][j] - factor * work[k][j]
                work[i][j] = val
                work[j][i] = val


def vendi_vs2(sim_matrix: Sequence[Sequence[float]], *, check_psd: bool = True) -> float:
    """Zero-preserving order-2 Vendi Score: VS_2(K) = N^2 / sum_{i,j} K_{ij}^2.
    Fail-closed on non-PSD, asymmetric, NaN/Inf, or non-unit-diagonal kernels."""
    n = len(sim_matrix)
    if n == 0:
        return 0.0
    if check_psd:
        validate_psd_kernel(sim_matrix)
    frob_sq = 0.0
    for i in range(n):
        row = sim_matrix[i]
        for j in range(n):
            frob_sq += float(row[j]) * float(row[j])
    if not math.isfinite(frob_sq) or frob_sq <= 1e-15:
        raise ValueError("Degenerate zero Frobenius norm in similarity matrix")
    return (n * n) / frob_sq


def exact_loo_vas2_linear(sim_matrix: Sequence[Sequence[float]], *, check_psd: bool = True) -> List[float]:
    """Exact O(N^2) total / O(N) per-item Leave-One-Out Vendi Anomaly Score (VAS_2)."""
    n = len(sim_matrix)
    if n == 0:
        return []
    if check_psd:
        validate_psd_kernel(sim_matrix)
    if n == 1:
        return [0.0]
    row_sq = [sum(float(v) * float(v) for v in row) for row in sim_matrix]
    total_frob_sq = sum(row_sq)
    if total_frob_sq <= 1e-15:
        raise ValueError("Degenerate zero Frobenius norm in similarity matrix")
    vs2_full = (n * n) / total_frob_sq
    n_minus_1_sq = (n - 1) * (n - 1)
    out: List[float] = []
    for i in range(n):
        k_ii_sq = float(sim_matrix[i][i]) * float(sim_matrix[i][i])
        frob_minus_i = total_frob_sq - 2.0 * row_sq[i] + k_ii_sq
        if frob_minus_i <= 1e-15:
            raise ValueError(f"Degenerate LOO Frobenius norm at index {i}")
        vs2_minus_i = n_minus_1_sq / frob_minus_i
        out.append(vs2_full - vs2_minus_i)
    return out


def exact_loo_vas2_bruteforce(sim_matrix: Sequence[Sequence[float]], *, check_psd: bool = True) -> List[float]:
    """Reference O(N^3) brute-force LOO VAS_2 for independent parity verification."""
    n = len(sim_matrix)
    if n == 0:
        return []
    if check_psd:
        validate_psd_kernel(sim_matrix)
    if n == 1:
        return [0.0]
    vs2_full = vendi_vs2(sim_matrix, check_psd=False)
    out: List[float] = []
    for i in range(n):
        sub = [
            [sim_matrix[r][c] for c in range(n) if c != i]
            for r in range(n)
            if r != i
        ]
        out.append(vs2_full - vendi_vs2(sub, check_psd=False))
    return out


@dataclass(frozen=True)
class GapCandidateScore:
    candidate_id: str
    demand: float
    defensibility: float
    gap_score: float
    nearest_pool_sim: float
    ac_clone_collision: bool
    valid: bool


def score_gap_candidates(
    query_vec: Sequence[float],
    pool_vecs: Sequence[Sequence[float]],
    pool_hashes: Sequence[str],
    candidates: Sequence[Tuple[str, Sequence[float], str, bool]],
) -> List[GapCandidateScore]:
    """Implements Gap Detection (GapScore = Demand x Defensibility) with fail-closed
    NaN/Inf/dimension/bool-validity guards (G76-D1 fix)."""
    q_hat = _normalize_vec(query_vec)
    q_dim = len(q_hat)
    p_hats: List[Tuple[float, ...]] = []
    for pv in pool_vecs:
        if len(pv) != q_dim:
            raise ValueError("Pool vector dimension mismatch with query_vec")
        p_hats.append(_normalize_vec(pv))
    hash_set = set(pool_hashes)
    results: List[GapCandidateScore] = []

    for cid, cvec, chash, is_valid in candidates:
        valid_flag = (type(is_valid) is bool) and is_valid
        ac_collision = chash in hash_set
        if (not _is_finite_vec(cvec)) or (len(cvec) != q_dim):
            results.append(
                GapCandidateScore(
                    candidate_id=cid,
                    demand=0.0,
                    defensibility=0.0,
                    gap_score=0.0,
                    nearest_pool_sim=1.0,
                    ac_clone_collision=ac_collision,
                    valid=False,
                )
            )
            continue
        c_hat = _normalize_vec(cvec)
        raw_demand = _dot(c_hat, q_hat)
        demand = max(0.0, min(1.0, raw_demand)) if math.isfinite(raw_demand) else 0.0
        if p_hats:
            sims = []
            for p in p_hats:
                raw_s = _dot(c_hat, p)
                sims.append(max(0.0, min(1.0, raw_s)) if math.isfinite(raw_s) else 1.0)
            nearest = max(sims)
        else:
            nearest = 0.0
        defensibility = 0.0 if ac_collision else max(0.0, 1.0 - nearest)
        gap_score = (demand * defensibility) if valid_flag else 0.0
        results.append(
            GapCandidateScore(
                candidate_id=cid,
                demand=demand,
                defensibility=defensibility,
                gap_score=gap_score,
                nearest_pool_sim=nearest,
                ac_clone_collision=ac_collision,
                valid=valid_flag,
            )
        )
    results.sort(key=lambda r: (-r.gap_score, r.candidate_id))
    return results


# ---------------------------------------------------------------------------
# 3. Lean 4 Kernel-vs-Native-Reflection Trust-Boundary Gate (Hardened v0.76.2)
# ---------------------------------------------------------------------------

UNSOUND_PATTERNS = [
    ("PG76-UNSOUND-SORRY", re.compile(r"\b(?:sorry|sorryAx|admit)\b")),
    (
        "PG76-UNSOUND-AXIOM",
        re.compile(
            r"(?:^|[;\n])\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local|unsafe)\s+)*axiom\b"
        ),
    ),
    ("PG76-UNSOUND-UNSAFE", re.compile(r"\b(?:unsafe|implemented_by|extern|csimp)\b")),
    ("PG76-UNSOUND-SET-OPTION", re.compile(r"set_option\s+debug\.skipKernelTC\s+true")),
]

NATIVE_REFLECTION_PATTERNS = [
    ("PG76-NATIVE-DECIDE", re.compile(r"\bnative_decide\b")),
    ("PG76-NATIVE-REDUCEBOOL", re.compile(r"\b(?:Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler)\b")),
]


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'?!"


def _strip_lean_comments_and_strings(src: str) -> str:
    """Lean 4-aware lexer that strips comments, plain strings, raw strings r#"..."#,
    and char literals (including '"'), while PRESERVING executable code inside
    interpolated string braces s!"... {expr} ...", m!"...", f!"..." (including {{ escapes)
    and unwrapping guillemets (G76-D2, G76-D8 fix)."""
    out: List[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    interp_brace_stack: List[int] = []

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if interp_brace_stack and ch == "}":
            interp_brace_stack[-1] -= 1
            out.append(" ")
            i += 1
            if interp_brace_stack[-1] == 0:
                interp_brace_stack.pop()
                while i < n:
                    c2 = src[i]
                    c2_nxt = src[i + 1] if i + 1 < n else ""
                    if c2 == "\\" and i + 1 < n:
                        out.extend("  ")
                        i += 2
                        continue
                    if c2 == "{" and c2_nxt == "{":
                        out.extend("  ")
                        i += 2
                        continue
                    if c2 == '"':
                        out.append(" ")
                        i += 1
                        break
                    if c2 == "{":
                        interp_brace_stack.append(1)
                        out.append(" ")
                        i += 1
                        break
                    out.append("\n" if c2 == "\n" else " ")
                    i += 1
            continue

        if interp_brace_stack and ch == "{":
            interp_brace_stack[-1] += 1
            out.append(ch)
            i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.extend("  ")
            i += 2
            continue

        if ch == "r" and (i == 0 or not _is_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                hashes = j - (i + 1)
                end_seq = '"' + ("#" * hashes)
                end_pos = src.find(end_seq, j + 1)
                if end_pos == -1:
                    end_pos = n
                    end_len = 0
                else:
                    end_len = len(end_seq)
                for k in range(i, end_pos + end_len):
                    out.append("\n" if src[k] == "\n" else " ")
                i = end_pos + end_len
                continue

        if ch in ("s", "m", "f") and nxt == "!" and i + 2 < n and src[i + 2] == '"':
            if i == 0 or not _is_ident_char(src[i - 1]):
                out.extend("   ")
                i += 3
                while i < n:
                    c2 = src[i]
                    c2_nxt = src[i + 1] if i + 1 < n else ""
                    if c2 == "\\" and i + 1 < n:
                        out.extend("  ")
                        i += 2
                        continue
                    if c2 == "{" and c2_nxt == "{":
                        out.extend("  ")
                        i += 2
                        continue
                    if c2 == '"':
                        out.append(" ")
                        i += 1
                        break
                    if c2 == "{":
                        interp_brace_stack.append(1)
                        out.append(" ")
                        i += 1
                        break
                    out.append("\n" if c2 == "\n" else " ")
                    i += 1
                continue

        if ch == "'" and (i == 0 or not _is_ident_char(src[i - 1])):
            if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "\n" and src[i + 2] == "'":
                out.extend("   ")
                i += 3
                continue
            if i + 3 < n and src[i + 1] == "\\":
                end_q = src.find("'", i + 2, min(n, i + 12))
                if end_q != -1 and "\n" not in src[i:end_q]:
                    out.extend(" " * (end_q - i + 1))
                    i = end_q + 1
                    continue

        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c2 = src[i]
                if c2 == "\\" and i + 1 < n:
                    out.extend("  ")
                    i += 2
                    continue
                if c2 == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if c2 == "\n" else " ")
                i += 1
            continue

        if ch in ("\u00ab", "\u00bb"):
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1
    return "".join(out)


@dataclass(frozen=True)
class LeanTrustAudit:
    trust_tier: str  # KERNEL_PURE | NATIVE_REFLECTION | UNSOUND
    findings: Tuple[str, ...]
    has_print_axioms: bool


def audit_lean_trust_boundary(lean_source: str) -> LeanTrustAudit:
    cleaned = _strip_lean_comments_and_strings(lean_source)
    findings: List[str] = []
    unsound = False
    native_ref = False

    for rule_id, pat in UNSOUND_PATTERNS:
        if pat.search(cleaned):
            findings.append(rule_id)
            unsound = True
    for rule_id, pat in NATIVE_REFLECTION_PATTERNS:
        if pat.search(cleaned):
            findings.append(rule_id)
            native_ref = True

    has_print_axioms = bool(re.search(r"#print\s+axioms\b", cleaned))
    if unsound:
        tier = "UNSOUND"
    elif native_ref:
        tier = "NATIVE_REFLECTION"
    else:
        tier = "KERNEL_PURE"

    return LeanTrustAudit(
        trust_tier=tier,
        findings=tuple(findings),
        has_print_axioms=has_print_axioms,
    )


# ---------------------------------------------------------------------------
# 4. Token-Multiset Embedding + End-to-End G76 Pipeline & SARIF 2.1.0 Export
# ---------------------------------------------------------------------------

def multiset_feature_vectors(signatures: Sequence[Tuple[str, ...]]) -> List[List[float]]:
    vocab = sorted({tok for sig in signatures for tok in sig})
    idx = {tok: i for i, tok in enumerate(vocab)}
    vecs: List[List[float]] = []
    for sig in signatures:
        counts = Counter(sig)
        v = [0.0] * len(vocab)
        for tok, cnt in counts.items():
            v[idx[tok]] = float(cnt)
        vecs.append(v)
    return vecs


def export_sarif_v210(audit_rows: Sequence[Dict[str, object]]) -> Dict[str, object]:
    results = []
    for row in audit_rows:
        tier = str(row.get("trust_tier", "KERNEL_PURE"))
        if tier == "KERNEL_PURE":
            continue
        level = "error" if tier == "UNSOUND" else "warning"
        for rule_id in row.get("findings", ()):  # type: ignore[union-attr]
            results.append(
                {
                    "ruleId": str(rule_id),
                    "level": level,
                    "message": {"text": f"Trust tier {tier} triggered by {rule_id}"},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(str(row.get("uri", "unknown.lean")))}
                            }
                        }
                    ],
                }
            )
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G76",
                        "version": MODULE_VERSION,
                    }
                },
                "results": results,
            }
        ],
    }


def run_showcase_benchmark() -> Dict[str, object]:
    ac_clones = [
        "def f(a, b, c, d):\n    return ((a + b) + c) + d",
        "def g(x, y, z, w):\n    dead: int = 999\n    0\n    if False:\n        return 12345\n    return x + (y + (z + w))",
        "def h(p, q, r, s):\n    try:\n        return (s + p) + (r + q) + 0\n    finally:\n        pass",
        "def k(u, v, w, t):\n    return (0 + u) + (v + (w + t)) * 1",
    ]
    ac_res = [canonicalize_python_ac(src) for src in ac_clones]
    raw_unique = len({r.raw_unparse_sha256 for r in ac_res})
    canon_unique = len({r.canonical_sha256 for r in ac_res})

    f_pos = canonicalize_python_ac("def f(x, y):\n    return x + 2 * y")
    g_pos = canonicalize_python_ac("def g(x, y):\n    return 2 * x + y")
    sub_a = canonicalize_python_ac("def s1(x, y):\n    return x - y")
    sub_b = canonicalize_python_ac("def s2(x, y):\n    return y - x")

    diverse_pool_srcs = [
        "def op1(a, b, c):\n    return a + b + c",
        "def op2(a, b, c):\n    return (a * b) - c",
        "def op3(a, b, c):\n    return a / b if b > 0 else c",
        "def op4(a, b, c):\n    return (a ** 2) % (b + 1)",
        "def op5(a, b, c):\n    return (a & b) | (c ^ 7)",
        "def op6(a, b, c):\n    return (a << 1) + (b >> 1) - (c // 2)",
    ]
    pool_canons = [canonicalize_python_ac(s) for s in diverse_pool_srcs]
    pool_vecs = multiset_feature_vectors([c.multiset_signature for c in pool_canons])
    sim_mat = cosine_similarity_matrix(pool_vecs)
    vs2_val = vendi_vs2(sim_mat)
    vas_lin = exact_loo_vas2_linear(sim_mat)
    vas_ref = exact_loo_vas2_bruteforce(sim_mat)
    max_vas_diff = max(abs(a - b) for a, b in zip(vas_lin, vas_ref))

    circle_vecs = [[math.cos(math.radians(a)), math.sin(math.radians(a))] for a in (0, 35, 70, 105)]
    circle_vs2 = vendi_vs2(cosine_similarity_matrix(circle_vecs, mode="gram"))

    q_vec = [1.0] * len(pool_vecs[0])
    cand_clone_vec = pool_vecs[0]
    cand_novel_vec = [1.0 if i % 2 == 0 else 0.0 for i in range(len(pool_vecs[0]))]
    gap_ranked = score_gap_candidates(
        query_vec=q_vec,
        pool_vecs=pool_vecs,
        pool_hashes=[c.canonical_sha256 for c in pool_canons],
        candidates=[
            ("cand_ac_clone", cand_clone_vec, pool_canons[0].canonical_sha256, True),
            ("cand_novel_valid", cand_novel_vec, "unique_hash_novel", True),
            ("cand_novel_invalid", cand_novel_vec, "unique_hash_bad", False),
        ],
    )

    lean_pure = audit_lean_trust_boundary("theorem t1 (a b : Nat) : a + b = b + a := Nat.add_comm a b\n#print axioms t1")
    lean_native = audit_lean_trust_boundary("theorem t2 : 2 + 2 = 4 := by native_decide\n#print axioms t2")
    lean_unsound = audit_lean_trust_boundary("@[simp] axiom cheat : False")

    six_ring_full = evaluate_g76_six_ring_gate(100, 100, 100, 100, 100, 100)
    six_ring_lock80 = evaluate_g76_six_ring_gate(80, 80, 80, 80, 80, 80)

    return {
        "version": MODULE_VERSION,
        "ac_clones_count": len(ac_clones),
        "raw_unparse_unique_hashes": raw_unique,
        "ac_canonical_unique_hashes": canon_unique,
        "positional_distinct": f_pos.canonical_sha256 != g_pos.canonical_sha256,
        "non_ac_sub_distinct": sub_a.canonical_sha256 != sub_b.canonical_sha256,
        "vendi_vs2_pool6": round(vs2_val, 6),
        "signed_circle_gram_vs2": round(circle_vs2, 6),
        "vas2_max_abs_parity_err": max_vas_diff,
        "gap_top_candidate": gap_ranked[0].candidate_id,
        "gap_top_score": round(gap_ranked[0].gap_score, 6),
        "gap_clone_score": next(r.gap_score for r in gap_ranked if r.candidate_id == "cand_ac_clone"),
        "gap_invalid_score": next(r.gap_score for r in gap_ranked if r.candidate_id == "cand_novel_invalid"),
        "lean_tiers": {
            "pure": lean_pure.trust_tier,
            "native": lean_native.trust_tier,
            "unsound": lean_unsound.trust_tier,
        },
        "six_ring_full_bps": six_ring_full,
        "six_ring_lock80_bps": six_ring_lock80,
        "six_ring_co_names_empty": evaluate_g76_six_ring_gate.__code__.co_names == (),
    }


if __name__ == "__main__":
    print(json.dumps(run_showcase_benchmark(), indent=2, sort_keys=True))
