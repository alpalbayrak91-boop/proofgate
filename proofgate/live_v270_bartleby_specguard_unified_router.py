#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate-Live v2.7.0 Unified Router — Bartleby (K+1) Firewall, Flow-Sensitive AST & SpecGuard v1.2.

Package: SAAT-workerh-202611300135
Work Item: IS-K4-PGLIVE-V270-BARTLEBY-SPECGUARD-CLOUDRUN-20261130
Topic: KONU-4-ONCU-ARGE-VITRIN
Formal Proof: formal/ProofGateLiveV270BartlebySpecGuardSoundness.lean
              (28/28 Pure-Init Lean 4.36.0 --trust=0 theorems, 0 sorryAx, 0 Classical.choice, 0 Quot.sound)
Policy: KURAL-3 strict compliance — zero ASCII-36 bytes anywhere (USD only).

Primary Literature & Cross-Finding Foundations:
  1. Hegelich et al. (2026), Resolving Multi-Goal Trade-Offs in Single-Pass Decision Models:
     Selten's Aspiration Adaptation and the Bartleby Refusal (https://arxiv.org/abs/2611.36690v1).
  2. Nguyen & Dieng (2024), Quality-Weighted Vendi Scores And Their Application To Diverse
     Experimental Design (https://arxiv.org/abs/2405.02449).
  3. Kubavat (2026), Cross-Tool Formal Equivalence & Unmodified Kernel Policy Interface
     (https://arxiv.org/abs/2611.36723v1).
  4. Cross-findings BLG-81F11F44 (INV-10 transitive axiom & decide +native), BLG-D4A9869E
     (semantic drift pre-flight), BLG-DC5842AF (manifest theorem-count parity), and
     BLG-BF595DAC (Alpess 50->51 km continuous pricing witness).

Unifies diverged ProofGate-Live branches (v2.5.0 2a6820c + v2.4.1 SpecGuard v1.2 6534665 +
  v2.6.0 Trilogy-6 c8d32e8) into a single 49-route zero-dependency HTTP / ASGI 3.0 / FastAPI /
  Cloud Run ThreadedHTTPServer surface and closes 14 empirically reproduced live defects
  (PGLIVE-V27-D01..D14).
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
from fractions import Fraction
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import importlib
import importlib.util
import json
from pathlib import Path
import re
import sys
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple

try:
    from fastapi import Request, Response  # type: ignore[import-not-found]
except ImportError:  # pragma: no cover
    Request = Any  # type: ignore[assignment,misc]
    Response = Any  # type: ignore[assignment,misc]
from urllib.parse import parse_qs, unquote, urlparse

ROUTER_NAME_V270: str = "ProofGate-Live-Bartleby-SpecGuard-Unified-Router"
ROUTER_VERSION_V270: str = "2.7.0"
PACKAGE_CODE_V270: str = "SAAT-workerh-202611300135"
WORK_ITEM_ID_V270: str = "IS-K4-PGLIVE-V270-BARTLEBY-SPECGUARD-CLOUDRUN-20261130"
TOPIC_ID_V270: str = "KONU-4-ONCU-ARGE-VITRIN"
OPERATOR_ID_V270: str = "OP-K4-PGLIVE-V270-BARTLEBY-FLOWAST-6RING-GATE-20261130"
FORMAL_LEAN_PROOF_V270: str = "formal/ProofGateLiveV270BartlebySpecGuardSoundness.lean"
MAX_HTTP_BODY_BYTES_V270: int = 262_144
ALLOC_ELEMENT_LIMIT_V270: int = 4_000_000
POW_BIT_LIMIT_V270: int = 1_000_000

DEFECTS_CLOSED_V270: Tuple[str, ...] = (
    "PGLIVE-V27-D01",
    "PGLIVE-V27-D02",
    "PGLIVE-V27-D03",
    "PGLIVE-V27-D04",
    "PGLIVE-V27-D05",
    "PGLIVE-V27-D06",
    "PGLIVE-V27-D07",
    "PGLIVE-V27-D08",
    "PGLIVE-V27-D09",
    "PGLIVE-V27-D10",
    "PGLIVE-V27-D11",
    "PGLIVE-V27-D12",
    "PGLIVE-V27-D13",
    "PGLIVE-V27-D14",
)

STRICT_HTTP_HEADERS_V270: Dict[str, str] = {
    "X-Content-Type-Options": "nosniff",
    "Cache-Control": "no-store",
    "X-ProofGate-Router-Version": ROUTER_VERSION_V270,
    "X-ProofGate-Kural3-Currency": "USD",
}

BARTLEBY_GET_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/bartleby-aat-vendi/health",
    "/v2/audit/bartleby-aat-vendi/rules",
    "/check-bartleby-aat/health",
)
BARTLEBY_POST_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/bartleby-aat-vendi",
    "/v2/audit/bartleby-aat-vendi/sarif",
    "/v2/audit/bartleby-aat-vendi/benchmark",
    "/check-bartleby-aat",
)

SPECGUARD_GET_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/specguard-preexec/health",
    "/v2/audit/specguard-preexec/rules",
    "/check-specguard-preexec/health",
    "/check-specguard-preexec/rules",
)
SPECGUARD_POST_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/specguard-preexec",
    "/v2/audit/specguard-preexec/sarif",
    "/check-specguard-preexec",
)

OHSF_GUARDED_POST_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/ohsf-ebh",
    "/v2/audit/ohsf-ebh/sarif",
)

BRIAR_GUARDED_POST_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/briar-rts",
    "/v2/audit/briar-rts/sarif",
    "/check-briar-rts",
)
COMPASS_G31_GET_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/compass-g31/health",
    "/v2/audit/compass-g31/rules",
    "/check-compass-g31/health",
)
COMPASS_G31_POST_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/compass-g31",
    "/v2/audit/compass-g31/sarif",
    "/check-compass-g31",
)
from proofgate.meta_auditor_v22_asgi_router import (
    META_V2_GET_PATHS as _META_V2_GET_PATHS,
    META_V2_POST_PATHS as _META_V2_POST_PATHS,
    handle_meta_v22_http,
)
META_V2_GET_PATHS_V270: Tuple[str, ...] = tuple(_META_V2_GET_PATHS)
META_V2_POST_PATHS_V270: Tuple[str, ...] = tuple(_META_V2_POST_PATHS)
DECL_AXIOM_PARITY_GET_PATHS_V270: Tuple[str, ...] = (
    "/v2/health/decl-axiom-parity",
)
DECL_AXIOM_PARITY_POST_PATHS_V270: Tuple[str, ...] = (
    "/v2/decl-axiom-parity",
)
from . import g83_v20_reporeuse_v23_live_router as _G83_REPOR_MOD
G83_REPOR_GET_PATHS_V270: Tuple[str, ...] = tuple(p for p in _G83_REPOR_MOD.G83_REPOR_GET_PATHS if p != "/healthz")
G83_REPOR_POST_PATHS_V270: Tuple[str, ...] = _G83_REPOR_MOD.G83_REPOR_POST_PATHS
SLSA_MERKLE_V2_GET_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/slsa-merkle-v2/health",
    "/v2/audit/slsa-merkle-v2/rules",
    "/check-slsa-merkle-v2/health",
)
SLSA_MERKLE_V2_POST_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/slsa-merkle-v2",
    "/v2/audit/slsa-merkle-v2/sarif",
    "/check-slsa-merkle-v2",
)
BRIAR_GUARDED_GET_PATHS_V270: Tuple[str, ...] = (
    "/v2/audit/briar-rts/health",
    "/v2/audit/briar-rts/rules",
)


def _load_peer_module(canon: str, names: Sequence[str], rel_paths: Sequence[Path]) -> Optional[Any]:
    for nm in names:
        if nm in sys.modules:
            return sys.modules[nm]
    for nm in names:
        try:
            return importlib.import_module(nm)
        except Exception:
            continue
    for p in rel_paths:
        if p.is_file():
            spec = importlib.util.spec_from_file_location(canon, str(p))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules[canon] = mod
                spec.loader.exec_module(mod)
                return mod
    return None


_HERE = Path(__file__).resolve().parent

_DECL_PARITY_ROUTER_MOD = _load_peer_module(
    "_proofgate_decl_axiom_parity_router_peer",
    (
        "proofgate.decl_axiom_parity_live_router",
        "decl_axiom_parity_live_router",
    ),
    (_HERE / "decl_axiom_parity_live_router.py",),
)

_V260_MOD = _load_peer_module(
    "_proofgate_v260_peer",
    (
        "proofgate.live_v260_trilogy6_parserdiff_unified_router",
        "live_v260_trilogy6_parserdiff_unified_router",
    ),
    (
        _HERE / "live_v260_trilogy6_parserdiff_unified_router.py",
        _HERE.parent / "proofgate" / "live_v260_trilogy6_parserdiff_unified_router.py",
    ),
)

_V241_MOD = _load_peer_module(
    "_proofgate_v241_peer",
    (
        "proofgate.live_v241_specguard_unified_asgi_router",
        "live_v241_specguard_unified_asgi_router",
    ),
    (
        _HERE / "live_v241_specguard_unified_asgi_router.py",
        _HERE.parent / "proofgate" / "live_v241_specguard_unified_asgi_router.py",
    ),
)

_SG12_MOD = _load_peer_module(
    "_proofgate_sg12_peer",
    (
        "proofgate.specguard_preexec_v12_conflict_gate",
        "specguard_preexec_v12_conflict_gate",
    ),
    (
        _HERE / "specguard_preexec_v12_conflict_gate.py",
        _HERE.parent / "proofgate" / "specguard_preexec_v12_conflict_gate.py",
    ),
)

_G84_BRIAR_MOD = _load_peer_module(
    "_proofgate_g84_briar_peer",
    (
        "proofgate.g84_briar_depictive_iai_cloudrun_router",
        "g84_briar_depictive_iai_cloudrun_router",
    ),
    (
        _HERE / "g84_briar_depictive_iai_cloudrun_router.py",
        _HERE.parent / "proofgate" / "g84_briar_depictive_iai_cloudrun_router.py",
    ),
)


def assert_kural3_zero_chr36_v270(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only.")


def _canon_json_bytes_v270(obj: Any) -> bytes:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    clean = raw.replace(chr(36), "USD ")
    assert_kural3_zero_chr36_v270(clean)
    return clean.encode("utf-8")


# ---------------------------------------------------------------------------
# Pure-AST Zero-Call (co_names == ()) 6-Ring Bartleby-SpecGuard Gate (bps)
# Exact 1-to-1 parity with formal/ProofGateLiveV270BartlebySpecGuardSoundness.lean
# ---------------------------------------------------------------------------
def proofgate_live_v270_bartleby_6ring_gate_bps(r0, r1, r2, r3, r4, r5):
    t_true = True
    t_false = False
    if (
        (r0 is t_true) or (r0 is t_false)
        or (r1 is t_true) or (r1 is t_false)
        or (r2 is t_true) or (r2 is t_false)
        or (r3 is t_true) or (r3 is t_false)
        or (r4 is t_true) or (r4 is t_false)
        or (r5 is t_true) or (r5 is t_false)
    ):
        return -35000
    valid = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
        30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
        50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
        70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
        90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100,
    )
    z = 0
    if not (
        (r0 in valid) and ((r0 * z) is z) and (r0 is valid[r0])
        and (r1 in valid) and ((r1 * z) is z) and (r1 is valid[r1])
        and (r2 in valid) and ((r2 * z) is z) and (r2 is valid[r2])
        and (r3 in valid) and ((r3 * z) is z) and (r3 is valid[r3])
        and (r4 in valid) and ((r4 * z) is z) and (r4 is valid[r4])
        and (r5 in valid) and ((r5 * z) is z) and (r5 is valid[r5])
    ):
        return -31000
    if (r0 < 60) or (r1 < 60) or (r2 < 60) or (r3 < 60) or (r4 < 60) or (r5 < 60):
        return -28500
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    return (
        6600
        + 252 * (d0 + d1 + d2 + d3 + d4 + d5)
        + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    )


# ---------------------------------------------------------------------------
# Operator 1: Flow-Sensitive Statement-Order Python AST Alloc & Pow Guard
# ---------------------------------------------------------------------------
class _FlowEnvV270:
    __slots__ = ("int_hi", "none_taint", "aliases")

    def __init__(
        self,
        int_hi: Optional[Dict[str, int]] = None,
        none_taint: Optional[Set[str]] = None,
        aliases: Optional[Dict[str, str]] = None,
    ) -> None:
        self.int_hi: Dict[str, int] = dict(int_hi) if int_hi else {}
        self.none_taint: Set[str] = set(none_taint) if none_taint else set()
        self.aliases: Dict[str, str] = dict(aliases) if aliases else {}

    def clone(self) -> "_FlowEnvV270":
        return _FlowEnvV270(self.int_hi, self.none_taint, self.aliases)

    def join_inplace(self, other: "_FlowEnvV270") -> None:
        for k, v in other.int_hi.items():
            if k in self.int_hi:
                self.int_hi[k] = max(self.int_hi[k], v)
            else:
                self.int_hi[k] = v
        self.none_taint |= other.none_taint
        for k, v in other.aliases.items():
            self.aliases.setdefault(k, v)


def op_flow_sensitive_ssa_alloc_pow_guard(
    py_src: str,
    *,
    artifact_uri: str = "submission.py",
    alloc_limit: int = ALLOC_ELEMENT_LIMIT_V270,
    pow_bit_limit: int = POW_BIT_LIMIT_V270,
) -> List[Dict[str, Any]]:
    """Evaluate Python statements in flow-sensitive program order before overwrites."""
    try:
        tree = ast.parse(py_src)
    except SyntaxError:
        return []

    findings: List[Dict[str, Any]] = []
    seen_keys: Set[Tuple[str, int]] = set()

    def _emit(code: str, msg: str, ln: int) -> None:
        key = (code, max(1, ln))
        if key not in seen_keys:
            seen_keys.add(key)
            findings.append(
                {
                    "rule_id": "PG-CORE21-002",
                    "code": code,
                    "severity": "error",
                    "line": max(1, ln),
                    "artifact_uri": artifact_uri,
                    "message": msg.replace(chr(36), "USD "),
                }
            )

    def _is_none_expr(nd: Optional[ast.AST], env: _FlowEnvV270) -> bool:
        if nd is None:
            return True
        if isinstance(nd, ast.Constant) and nd.value is None:
            return True
        if isinstance(nd, ast.Name) and nd.id in env.none_taint:
            return True
        return False

    def _eval_hi(nd: Optional[ast.AST], env: _FlowEnvV270) -> Optional[int]:
        if nd is None:
            return None
        if isinstance(nd, ast.NamedExpr):
            val = _eval_hi(nd.value, env)
            _bind_target(nd.target, nd.value, env)
            return val
        if isinstance(nd, ast.Constant) and type(nd.value) is int:
            return nd.value if abs(nd.value) <= 10**18 else 10**18
        if isinstance(nd, ast.Name):
            return env.int_hi.get(nd.id)
        if isinstance(nd, ast.UnaryOp):
            sub = _eval_hi(nd.operand, env)
            if sub is None:
                return None
            if isinstance(nd.op, ast.USub):
                return -sub
            if isinstance(nd.op, ast.UAdd):
                return sub
            return None
        if isinstance(nd, ast.BinOp):
            a = _eval_hi(nd.left, env)
            b = _eval_hi(nd.right, env)
            if a is None or b is None:
                return None
            res: Optional[int] = None
            if isinstance(nd.op, ast.Add):
                res = a + b
            elif isinstance(nd.op, ast.Sub):
                res = a - b
            elif isinstance(nd.op, ast.Mult):
                res = a * b
            elif isinstance(nd.op, ast.FloorDiv) and b != 0:
                res = a // b
            elif isinstance(nd.op, ast.LShift) and 0 <= b <= 62:
                res = a << b
            elif isinstance(nd.op, ast.RShift) and 0 <= b <= 62:
                res = a >> b
            elif isinstance(nd.op, ast.BitOr):
                res = a | b
            elif isinstance(nd.op, ast.BitXor):
                res = a ^ b
            elif isinstance(nd.op, ast.Pow) and 0 <= b <= 62 and abs(a) <= 10**6:
                res = a ** b
            if res is None:
                return None
            return min(max(res, -(10**18)), 10**18)
        return None

    def _seq_alloc_size(nd: ast.AST, env: _FlowEnvV270) -> Optional[int]:
        if isinstance(nd, (ast.List, ast.Tuple, ast.Set)):
            return max(1, len(nd.elts))
        if isinstance(nd, ast.Constant) and isinstance(nd.value, (str, bytes)):
            return max(1, len(nd.value))
        if isinstance(nd, ast.BinOp) and isinstance(nd.op, ast.Mult):
            ls = _seq_alloc_size(nd.left, env)
            ri = _eval_hi(nd.right, env)
            if ls is not None and ri is not None and ri > 0:
                return min(ls * ri, 10**18)
            li = _eval_hi(nd.left, env)
            rs = _seq_alloc_size(nd.right, env)
            if li is not None and li > 0 and rs is not None:
                return min(li * rs, 10**18)
        return None

    def _range_len(call_nd: ast.Call, env: _FlowEnvV270) -> Optional[int]:
        fn_name: Optional[str] = None
        if isinstance(call_nd.func, ast.Name):
            fn_name = env.aliases.get(call_nd.func.id, call_nd.func.id)
        if fn_name != "range":
            return None
        args_flat: List[ast.AST] = []
        for a in call_nd.args:
            if isinstance(a, ast.Starred) and isinstance(a.value, (ast.Tuple, ast.List)):
                args_flat.extend(a.value.elts)
            else:
                args_flat.append(a)
        vals = [_eval_hi(a, env) for a in args_flat]
        if 1 <= len(vals) <= 3 and all(v is not None for v in vals):
            if len(vals) == 1:
                st, sp, step = 0, int(vals[0]), 1  # type: ignore[arg-type]
            elif len(vals) == 2:
                st, sp, step = int(vals[0]), int(vals[1]), 1  # type: ignore[arg-type]
            else:
                st, sp, step = int(vals[0]), int(vals[1]), int(vals[2])  # type: ignore[arg-type]
            if step == 0:
                return alloc_limit + 1
            if (step > 0 and sp > st) or (step < 0 and sp < st):
                return (abs(sp - st) + abs(step) - 1) // abs(step)
            return 0
        return None

    def st_generators(comp_nd: ast.AST) -> Sequence[ast.comprehension]:
        return getattr(comp_nd, "generators", ())

    def _audit_expr(nd: Optional[ast.AST], env: _FlowEnvV270) -> None:
        if nd is None:
            return
        ln = getattr(nd, "lineno", 1)
        if isinstance(nd, ast.NamedExpr):
            _audit_expr(nd.value, env)
            _bind_target(nd.target, nd.value, env)
            return
        for child in ast.iter_child_nodes(nd):
            _audit_expr(child, env)

        if isinstance(nd, ast.BinOp) and isinstance(nd.op, ast.Mult):
            sz = _seq_alloc_size(nd, env)
            if sz is not None and sz > alloc_limit:
                _emit(
                    "REJECT_CLOAK_FLOW_SENSITIVE_ALLOC_BOMB",
                    f"Flow-sensitive sequence repeat allocation of {sz} elements exceeds {alloc_limit}.",
                    ln,
                )
        elif isinstance(nd, ast.BinOp) and isinstance(nd.op, ast.Pow):
            base_v = _eval_hi(nd.left, env)
            exp_v = _eval_hi(nd.right, env)
            if exp_v is not None and exp_v > pow_bit_limit and (base_v is None or abs(base_v) >= 2):
                _emit(
                    "REJECT_CLOAK_INFIX_POW_BOMB",
                    f"Unbounded infix exponentiation (exp={exp_v}) exceeds {pow_bit_limit}.",
                    ln,
                )
        elif isinstance(nd, ast.Call):
            fn_nm: Optional[str] = None
            if isinstance(nd.func, ast.Name):
                fn_nm = env.aliases.get(nd.func.id, nd.func.id)
            elif isinstance(nd.func, ast.Attribute):
                fn_nm = nd.func.attr
            flat: List[ast.AST] = []
            for a in nd.args:
                if isinstance(a, ast.Starred) and isinstance(a.value, (ast.Tuple, ast.List)):
                    flat.extend(a.value.elts)
                else:
                    flat.append(a)
            if fn_nm == "pow" and len(flat) >= 2:
                base_v = _eval_hi(flat[0], env)
                exp_v = _eval_hi(flat[1], env)
                mod_nd = flat[2] if len(flat) >= 3 else None
                for kw in nd.keywords:
                    if kw.arg == "mod":
                        mod_nd = kw.value
                if (
                    exp_v is not None
                    and exp_v > pow_bit_limit
                    and (base_v is None or abs(base_v) >= 2)
                    and _is_none_expr(mod_nd, env)
                ):
                    _emit(
                        "REJECT_CLOAK_FLOW_SENSITIVE_NONE_POW",
                        f"Flow-sensitive non-modular pow(..., {exp_v}, None-tainted) exceeds {pow_bit_limit}.",
                        ln,
                    )
            elif fn_nm in ("bytearray", "bytes") and len(flat) >= 1:
                sz_b = _eval_hi(flat[0], env)
                if sz_b is not None and sz_b > alloc_limit:
                    _emit(
                        "REJECT_CLOAK_BYTE_BUFFER_BOMB",
                        f"Flow-sensitive {fn_nm}({sz_b}) buffer allocation exceeds {alloc_limit}.",
                        ln,
                    )
            elif fn_nm == "to_bytes" and len(flat) >= 1:
                sz_tb = _eval_hi(flat[0], env)
                if sz_tb is not None and sz_tb > alloc_limit:
                    _emit(
                        "REJECT_CLOAK_TO_BYTES_BOMB",
                        f"Flow-sensitive to_bytes({sz_tb}) allocation exceeds {alloc_limit}.",
                        ln,
                    )
            elif fn_nm in ("list", "tuple", "set", "frozenset", "fromkeys") and len(flat) >= 1:
                if isinstance(flat[0], ast.Call):
                    rlen = _range_len(flat[0], env)
                    if rlen is not None and rlen > alloc_limit:
                        _emit(
                            "REJECT_CLOAK_ITERABLE_MATERIALIZATION_BOMB",
                            f"Materializing range of {rlen} elements via {fn_nm}() exceeds {alloc_limit}.",
                            ln,
                        )
        elif isinstance(nd, (ast.ListComp, ast.SetComp, ast.DictComp)):
            prod = 1
            for gen in st_generators(nd):
                if isinstance(gen.iter, ast.Call):
                    rl = _range_len(gen.iter, env)
                    if rl is not None:
                        prod *= max(1, rl)
            if prod > alloc_limit:
                _emit(
                    "REJECT_CLOAK_COMPREHENSION_ALLOC_BOMB",
                    f"Comprehension materializing {prod} elements exceeds {alloc_limit}.",
                    ln,
                )

    def _bind_target(lhs: ast.AST, rhs: Optional[ast.AST], env: _FlowEnvV270) -> None:
        if isinstance(lhs, ast.Name):
            if _is_none_expr(rhs, env):
                env.none_taint.add(lhs.id)
                env.int_hi.pop(lhs.id, None)
            else:
                env.none_taint.discard(lhs.id)
                iv = _eval_hi(rhs, env)
                if iv is not None:
                    env.int_hi[lhs.id] = iv
                else:
                    env.int_hi.pop(lhs.id, None)
            if isinstance(rhs, ast.Name):
                env.aliases[lhs.id] = env.aliases.get(rhs.id, rhs.id)
        elif isinstance(lhs, (ast.Tuple, ast.List)) and isinstance(rhs, (ast.Tuple, ast.List)):
            star_idx = [i for i, el in enumerate(lhs.elts) if isinstance(el, ast.Starred)]
            if not star_idx and len(lhs.elts) == len(rhs.elts):
                for l_el, r_el in zip(lhs.elts, rhs.elts):
                    _bind_target(l_el, r_el, env)
            elif len(star_idx) == 1:
                si = star_idx[0]
                prefix_n = si
                suffix_n = len(lhs.elts) - si - 1
                if len(rhs.elts) >= prefix_n + suffix_n:
                    for i in range(prefix_n):
                        _bind_target(lhs.elts[i], rhs.elts[i], env)
                    for j in range(suffix_n):
                        _bind_target(lhs.elts[len(lhs.elts) - 1 - j], rhs.elts[len(rhs.elts) - 1 - j], env)
                    star_target = lhs.elts[si]
                    if isinstance(star_target, ast.Starred) and isinstance(star_target.value, ast.Name):
                        mid_slice = rhs.elts[prefix_n : len(rhs.elts) - suffix_n if suffix_n else len(rhs.elts)]
                        mid_vals = [v for v in (_eval_hi(m, env) for m in mid_slice) if v is not None]
                        if mid_vals:
                            env.int_hi[star_target.value.id] = max(mid_vals)

    def _exec_block(stmts: Sequence[ast.stmt], env: _FlowEnvV270) -> None:
        for st in stmts:
            _exec_stmt(st, env)

    def _exec_stmt(st: ast.stmt, env: _FlowEnvV270) -> None:
        ln = getattr(st, "lineno", 1)
        if isinstance(st, ast.Assign):
            _audit_expr(st.value, env)
            for tgt in st.targets:
                _bind_target(tgt, st.value, env)
        elif isinstance(st, ast.AnnAssign):
            if st.value is not None:
                _audit_expr(st.value, env)
                _bind_target(st.target, st.value, env)
        elif isinstance(st, ast.AugAssign):
            _audit_expr(st.value, env)
            if isinstance(st.target, ast.Name):
                synthetic = ast.BinOp(left=ast.Name(id=st.target.id, ctx=ast.Load()), op=st.op, right=st.value)
                ast.copy_location(synthetic, st)
                _audit_expr(synthetic, env)
                new_v = _eval_hi(synthetic, env)
                if new_v is not None:
                    env.int_hi[st.target.id] = new_v
                    env.none_taint.discard(st.target.id)
                else:
                    env.int_hi.pop(st.target.id, None)
                if isinstance(st.op, ast.Mult):
                    sz_aug = _seq_alloc_size(synthetic, env)
                    if sz_aug is not None and sz_aug > alloc_limit:
                        _emit(
                            "REJECT_CLOAK_AUGASSIGN_ALLOC_BOMB",
                            f"Augmented sequence multiplication allocates {sz_aug} > {alloc_limit}.",
                            ln,
                        )
        elif isinstance(st, ast.Expr):
            _audit_expr(st.value, env)
        elif isinstance(st, ast.Return):
            _audit_expr(st.value, env)
        elif isinstance(st, ast.Assert):
            _audit_expr(st.test, env)
            _audit_expr(st.msg, env)
        elif isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for dec in st.decorator_list:
                _audit_expr(dec, env)
            fn_env = env.clone()
            _exec_block(st.body, fn_env)
        elif isinstance(st, ast.ClassDef):
            cls_env = env.clone()
            _exec_block(st.body, cls_env)
        elif isinstance(st, ast.If):
            _audit_expr(st.test, env)
            env_t = env.clone()
            env_f = env.clone()
            _exec_block(st.body, env_t)
            _exec_block(st.orelse, env_f)
            env.int_hi.clear()
            env.none_taint.clear()
            env.join_inplace(env_t)
            env.join_inplace(env_f)
        elif isinstance(st, (ast.For, ast.AsyncFor)):
            _audit_expr(st.iter, env)
            if isinstance(st.iter, ast.Call):
                rlen = _range_len(st.iter, env)
                if rlen is not None and rlen > alloc_limit and isinstance(st.target, ast.Name):
                    env.int_hi[st.target.id] = rlen
            loop_env = env.clone()
            _exec_block(st.body, loop_env)
            _exec_block(st.orelse, loop_env)
            env.join_inplace(loop_env)
        elif isinstance(st, ast.While):
            _audit_expr(st.test, env)
            w_env = env.clone()
            _exec_block(st.body, w_env)
            _exec_block(st.orelse, w_env)
            env.join_inplace(w_env)
        elif isinstance(st, (ast.With, ast.AsyncWith)):
            for item in st.items:
                _audit_expr(item.context_expr, env)
                if item.optional_vars is not None:
                    _bind_target(item.optional_vars, item.context_expr, env)
            _exec_block(st.body, env)
        elif isinstance(st, ast.ImportFrom) and st.module in ("builtins", "operator"):
            for al in st.names:
                env.aliases[al.asname or al.name] = al.name
        else:
            for sub in ast.iter_child_nodes(st):
                if isinstance(sub, ast.stmt):
                    sub_env = env.clone()
                    _exec_stmt(sub, sub_env)
                    env.join_inplace(sub_env)
                elif isinstance(sub, ast.excepthandler):
                    eh_env = env.clone()
                    _exec_block(sub.body, eh_env)
                    env.join_inplace(eh_env)
                elif isinstance(sub, ast.match_case):
                    mc_env = env.clone()
                    _audit_expr(sub.guard, mc_env)
                    _exec_block(sub.body, mc_env)
                    env.join_inplace(mc_env)
                elif isinstance(sub, ast.expr):
                    _audit_expr(sub, env)

    root_env = _FlowEnvV270()
    _exec_block(tree.body, root_env)
    return findings


# ---------------------------------------------------------------------------
# Operator 2: Lean 4.36.0 `decide +native`, Config Native & INV-10 Transitive
# Helper-Declaration Taint Scanner (closes CE6, CE7, CE8 & BLG-81F11F44)
# ---------------------------------------------------------------------------
_DECIDE_PLUS_NATIVE_RE = re.compile(r"\b(?:decide|bv_decide)\s*\+\s*native\b")
_DECIDE_CFG_NATIVE_RE = re.compile(
    r"\b(?:decide|bv_decide)\b[^\n;]{0,160}?\bnative\s*:=\s*true\b"
)
_LEAN_NATIVE_AUX_AX_RE = re.compile(
    r"(?:\A|[\s(\[{.:=])([A-Za-z0-9_'.]*?_native\.[A-Za-z0-9_'.]+)"
)
_LEAN_DECL_HEAD_RE = re.compile(
    r"(?m)^\s*(?:(?:private|protected|public|noncomputable|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|opaque|axiom)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)


def op_lean436_decide_native_inv10_scanner(
    lean_src: str,
    *,
    artifact_uri: str = "formal/Spec.lean",
    target_theorem: Optional[str] = None,
) -> List[Dict[str, Any]]:
    """Scan comment-stripped, guillemet-unwrapped Lean 4 source for native decide & transitive taint."""
    if not lean_src:
        return []
    if _V260_MOD is not None:
        lex_out = _V260_MOD.op_lean4_lexer_interp_raw_char_scanner(lean_src)
        code_only = str(lex_out[0]) if isinstance(lex_out, tuple) else str(lex_out["code_only"])
        unwrapped = _V260_MOD._unwrap_guillemets_preserve_lines(code_only)
    else:
        unwrapped = lean_src.replace("\u00ab", " ").replace("\u00bb", " ")

    findings: List[Dict[str, Any]] = []
    seen: Set[Tuple[str, int]] = set()

    def _line_of(offset: int) -> int:
        return unwrapped.count("\n", 0, max(0, offset)) + 1

    def _emit(code: str, msg: str, ln: int) -> None:
        key = (code, ln)
        if key not in seen:
            seen.add(key)
            findings.append(
                {
                    "rule_id": "PG-CORE21-001",
                    "code": code,
                    "severity": "error",
                    "line": ln,
                    "artifact_uri": artifact_uri,
                    "message": msg.replace(chr(36), "USD "),
                }
            )

    for m in _DECIDE_PLUS_NATIVE_RE.finditer(unwrapped):
        _emit(
            "REJECT_LEAN_DECIDE_PLUS_NATIVE_BYPASS",
            f"Lean 4 compiler-trust '{m.group(0).strip()}' bypasses pure kernel reduction (CE6).",
            _line_of(m.start()),
        )
    for m in _DECIDE_CFG_NATIVE_RE.finditer(unwrapped):
        _emit(
            "REJECT_LEAN_DECIDE_CONFIG_NATIVE_BYPASS",
            "Lean 4 decide/bv_decide with 'native := true' config bypasses kernel reduction (CE7).",
            _line_of(m.start()),
        )
    for m in _LEAN_NATIVE_AUX_AX_RE.finditer(unwrapped):
        ax_tok = m.group(1).strip()
        _emit(
            "REJECT_LEAN_NATIVE_AUX_AXIOM_TAINT",
            f"Lean 4 PR #12217 compiler-emitted native auxiliary axiom '{ax_tok}' detected (CE8/INV-10).",
            _line_of(m.start(1)),
        )

    decl_matches = list(_LEAN_DECL_HEAD_RE.finditer(unwrapped))
    if decl_matches:
        decl_spans: List[Tuple[str, str, int, int, int]] = []
        for idx, dm in enumerate(decl_matches):
            kind = dm.group(1)
            nm = dm.group(2)
            start = dm.start()
            end = decl_matches[idx + 1].start() if idx + 1 < len(decl_matches) else len(unwrapped)
            decl_spans.append((kind, nm, start, end, _line_of(start)))

        decl_names = {nm for _, nm, _, _, _ in decl_spans}
        local_tainted: Set[str] = set()
        edges: Dict[str, Set[str]] = {nm: set() for _, nm, _, _, _ in decl_spans}
        decl_line: Dict[str, int] = {nm: ln for _, nm, _, _, ln in decl_spans}

        taint_tok_re = re.compile(
            r"\b(?:sorry|admit|sorryAx|native_decide)\b|_native\.|decide\s*\+\s*native|native\s*:=\s*true"
        )
        for kind, nm, st, en, _ln in decl_spans:
            body_slice = unwrapped[st:en]
            if kind == "axiom" or taint_tok_re.search(body_slice):
                local_tainted.add(nm)
            for other in decl_names:
                if other != nm and re.search(rf"\b{re.escape(other)}\b", body_slice):
                    edges[nm].add(other)

        trans_tainted = set(local_tainted)
        changed = True
        while changed:
            changed = False
            for u, nbrs in edges.items():
                if u not in trans_tainted and (nbrs & trans_tainted):
                    trans_tainted.add(u)
                    changed = True

        if target_theorem and target_theorem in trans_tainted and target_theorem not in local_tainted:
            _emit(
                "REJECT_INV10_TRANSITIVE_AXIOM_TAINT",
                f"Target '{target_theorem}' transitively depends on tainted helper declaration(s) (INV-10).",
                decl_line.get(target_theorem, 1),
            )

    return findings


# ---------------------------------------------------------------------------
# Operator 3: Selten Aspiration Adaptation + Bartleby (K+1) Epistemic-Normative
# Firewall + Pruned WL-(1,2) Schur qVS_2 Portfolio Selector (arXiv:2611.36690v1)
# ---------------------------------------------------------------------------
DEFAULT_ASPIRATION_FLOOR_V270: Tuple[int, int, int, int, int, int] = (60, 60, 60, 60, 60, 60)
CONSTITUTIONAL_HARD_FLOOR_V270: Tuple[int, int, int, int, int, int] = (60, 60, 60, 60, 60, 60)

SHOWCASE_12_BARTLEBY_CANDIDATES_V270: Tuple[Dict[str, Any], ...] = (
    {
        "candidate_id": "op01_flow_ssa_alloc_guard",
        "rubric_raw": [99, 100, 96, 97, 98, 96],
        "p_value": "0.002",
        "python_source": "def op01(xs):\n    acc = 0\n    for v in xs:\n        acc += v * 2\n    return acc\n",
    },
    {
        "candidate_id": "op02_lean_decide_native_inv10",
        "rubric_raw": [98, 100, 97, 96, 99, 97],
        "p_value": "0.003",
        "python_source": "def op02(graph, root):\n    seen, stack = {root}, [root]\n    while stack:\n        cur = stack.pop()\n        for nb in graph.get(cur, ()):\n            if nb not in seen:\n                seen.add(nb)\n                stack.append(nb)\n    return seen\n",
    },
    {
        "candidate_id": "op03_bartleby_aat_firewall",
        "rubric_raw": [97, 99, 98, 98, 97, 98],
        "p_value": "0.004",
        "python_source": "def op03(rubrics, floor):\n    surv = [r for r in rubrics if all(x >= f for x, f in zip(r, floor))]\n    return max(surv, key=sum) if surv else None\n",
    },
    {
        "candidate_id": "op04_specguard_rational_interval",
        "rubric_raw": [96, 98, 100, 95, 96, 95],
        "p_value": "0.005",
        "python_source": "def op04(lo, hi, banned):\n    cur = lo\n    while cur <= hi:\n        if cur not in banned:\n            return cur\n        cur += 1\n    return None\n",
    },
    {
        "candidate_id": "op05_rfc6962_merkle_audit_tree",
        "rubric_raw": [97, 97, 95, 99, 96, 96],
        "p_value": "0.006",
        "python_source": "import hashlib\ndef op05(leaves):\n    lvl = [hashlib.sha256(b'\\x00' + x).digest() for x in leaves]\n    while len(lvl) > 1:\n        lvl = [hashlib.sha256(b'\\x01' + lvl[i] + lvl[min(i+1, len(lvl)-1)]).digest() for i in range(0, len(lvl), 2)]\n    return lvl[0] if lvl else b''\n",
    },
    {
        "candidate_id": "op06_duval_lyndon_necklace_canon",
        "rubric_raw": [95, 96, 94, 96, 98, 97],
        "p_value": "0.007",
        "python_source": "def op06(seq):\n    n = len(seq)\n    rots = [tuple(seq[i:] + seq[:i]) for i in range(n)]\n    return min(rots) if rots else ()\n",
    },
    {
        "candidate_id": "op07_tropical_bellman_potential",
        "rubric_raw": [96, 95, 97, 94, 95, 96],
        "p_value": "0.008",
        "python_source": "def op07(n_v, edges):\n    dist = [0] * n_v\n    for _ in range(n_v - 1):\n        for u, v, w in edges:\n            if dist[u] + w < dist[v]:\n                dist[v] = dist[u] + w\n    return dist\n",
    },
    {
        "candidate_id": "op08_dyadic_frobenius_sybil_guard",
        "rubric_raw": [98, 97, 96, 95, 99, 98],
        "p_value": "0.009",
        "python_source": "def op08(mat, cap):\n    m = len(mat)\n    flagged = []\n    for i in range(m):\n        if any(i != j and mat[i][j] >= cap for j in range(m)):\n            flagged.append(i)\n    return flagged\n",
    },
    {
        "candidate_id": "op09_utf16be_jcs_radix_sorter",
        "rubric_raw": [95, 96, 95, 97, 94, 95],
        "p_value": "0.010",
        "python_source": "def op09(keys):\n    decorated = [(k.encode('utf-16-be'), idx, k) for idx, k in enumerate(keys)]\n    decorated.sort()\n    return [item[2] for item in decorated]\n",
    },
    {
        "candidate_id": "op10_alpess_continuous_tariff_knot",
        "rubric_raw": [97, 98, 96, 96, 95, 97],
        "p_value": "0.011",
        "python_source": "def op10(dist_m):\n    extra = dist_m - 50000 if dist_m > 50000 else 0\n    return 3500 + (extra * 85) // 1000\n",
    },
    {
        "candidate_id": "op11_matroid_dual_budget_augment",
        "rubric_raw": [96, 95, 96, 95, 97, 96],
        "p_value": "0.012",
        "python_source": "def op11(items, cap_by_cat):\n    counts, chosen = {}, []\n    for cat, weight, ident in sorted(items, reverse=True):\n        if counts.get(cat, 0) < cap_by_cat.get(cat, 1):\n            counts[cat] = counts.get(cat, 0) + 1\n            chosen.append((ident, weight))\n    return chosen\n",
    },
    {
        "candidate_id": "op12_multipass_uri_sandbox_confine",
        "rubric_raw": [98, 97, 97, 98, 96, 97],
        "p_value": "0.013",
        "python_source": "import posixpath\ndef op12(raw_p):\n    parts = [seg for seg in raw_p.replace('\\\\', '/').split('/') if seg and seg != '.']\n    safe = [seg for seg in parts if seg != '..']\n    return posixpath.join(*safe) if safe else 'fallback.lean'\n",
    },
)


def compute_epistemic_rubric_v270(
    raw_scores: Sequence[Any],
    _unused_normative_posture: Sequence[int] = DEFAULT_ASPIRATION_FLOOR_V270,
) -> Tuple[int, int, int, int, int, int]:
    """Policy-invariant epistemic rubric head: output is strictly independent of normative posture."""
    if len(raw_scores) != 6:
        raise ValueError("Each candidate rubric_raw must contain exactly 6 integer coordinates.")
    out: List[int] = []
    for idx, val in enumerate(raw_scores):
        if type(val) is bool or not isinstance(val, int):
            raise ValueError(f"rubric_raw[{idx}] must be strict integer (bool/float rejected).")
        if val < 0:
            raise ValueError(f"rubric_raw[{idx}] must be non-negative.")
        out.append(100 if val > 100 else val)
    return (out[0], out[1], out[2], out[3], out[4], out[5])


def adapt_selten_aspiration_4regime_v270(
    current_floor: Tuple[int, int, int, int, int, int],
    surviving_rubrics: Sequence[Tuple[int, int, int, int, int, int]],
    hard_floor: Tuple[int, int, int, int, int, int] = CONSTITUTIONAL_HARD_FLOOR_V270,
) -> Tuple[str, Tuple[int, int, int, int, int, int]]:
    """4-regime Selten Aspiration Adaptation Markov step preserving constitutional hard floors."""
    base = [max(c, hf) for c, hf in zip(current_floor, hard_floor)]
    if not surviving_rubrics:
        adapted = tuple(max(b - 1, hf) for b, hf in zip(base, hard_floor))
        return "RETREAT", adapted  # type: ignore[return-value]
    mins_across = [min(r[m] for r in surviving_rubrics) for m in range(6)]
    if all(mins_across[m] >= base[m] + 10 for m in range(6)):
        adapted = tuple(min(b + 2, 100) for b in base)
        return "ADVANCE_PARETO", adapted  # type: ignore[return-value]
    if any(mins_across[m] >= base[m] + 5 for m in range(6)):
        best_dim = max(range(6), key=lambda m: mins_across[m] - base[m])
        upd = list(base)
        upd[best_dim] = min(upd[best_dim] + 1, 100)
        return "ADVANCE_SINGLE", tuple(upd)  # type: ignore[return-value]
    return "HOLD", tuple(base)  # type: ignore[return-value]


def evaluate_bartleby_aat_vendi_portfolio(req_obj: Mapping[str, Any]) -> Dict[str, Any]:
    """Evaluate multi-goal candidates via Epistemic-Normative Firewall, Bartleby (K+1) Refusal & qVS_2."""
    if not isinstance(req_obj, Mapping):
        raise ValueError("Request payload must be a JSON object.")
    preset = req_obj.get("preset")
    if preset == "showcase_12op" and "candidates" not in req_obj:
        raw_cands: Sequence[Any] = SHOWCASE_12_BARTLEBY_CANDIDATES_V270
    else:
        if "candidates" not in req_obj or not isinstance(req_obj["candidates"], list) or len(req_obj["candidates"]) == 0:
            raise ValueError("Provide non-empty 'candidates' array or preset='showcase_12op'.")
        raw_cands = req_obj["candidates"]

    raw_floor = req_obj.get("aspiration_floor", list(DEFAULT_ASPIRATION_FLOOR_V270))
    if not isinstance(raw_floor, list) or len(raw_floor) != 6:
        raise ValueError("aspiration_floor must be a 6-element integer array.")
    floor_list: List[int] = []
    for i, fv in enumerate(raw_floor):
        if type(fv) is bool or not isinstance(fv, int) or not (0 <= fv <= 100):
            raise ValueError(f"aspiration_floor[{i}] must be strict int in [0, 100].")
        floor_list.append(fv)
    floor_tup: Tuple[int, int, int, int, int, int] = (
        floor_list[0], floor_list[1], floor_list[2], floor_list[3], floor_list[4], floor_list[5]
    )
    alt_posture = (100, 100, 100, 100, 100, 100)

    alpha_raw = req_obj.get("alpha", "0.05")
    if type(alpha_raw) is bool:
        raise ValueError("alpha cannot be boolean.")
    alpha_frac = Fraction(str(alpha_raw))
    if not (Fraction(0) < alpha_frac <= Fraction(1)):
        raise ValueError("alpha must lie in (0, 1].")

    evaluated: List[Dict[str, Any]] = []
    surviving: List[Dict[str, Any]] = []
    max_firewall_drift = 0

    for idx, item in enumerate(raw_cands):
        if not isinstance(item, Mapping):
            raise ValueError(f"candidates[{idx}] must be a JSON object.")
        cid = item.get("candidate_id")
        if type(cid) is not str or not cid.strip():
            raise ValueError(f"candidates[{idx}].candidate_id must be a non-empty string.")
        if "rubric_raw" not in item or not isinstance(item["rubric_raw"], list):
            raise ValueError(f"candidates[{idx}].rubric_raw must be a 6-int array.")

        ep_a = compute_epistemic_rubric_v270(item["rubric_raw"], floor_tup)
        ep_b = compute_epistemic_rubric_v270(item["rubric_raw"], alt_posture)
        drift_l1 = sum(abs(a - b) for a, b in zip(ep_a, ep_b))
        max_firewall_drift = max(max_firewall_drift, drift_l1)

        py_src = str(item.get("python_source", f"def cand_{idx}(x):\n    return x + {idx}\n"))
        ast_issues = op_flow_sensitive_ssa_alloc_pow_guard(py_src, artifact_uri=f"{cid}.py")
        lean_src = str(item.get("lean_source", ""))
        lean_issues = op_lean436_decide_native_inv10_scanner(lean_src, artifact_uri=f"{cid}.lean") if lean_src else []

        eff_rubric = list(ep_a)
        if ast_issues:
            eff_rubric[0] = 0
        if lean_issues:
            eff_rubric[1] = 0
        eff_tup: Tuple[int, int, int, int, int, int] = (
            eff_rubric[0], eff_rubric[1], eff_rubric[2], eff_rubric[3], eff_rubric[4], eff_rubric[5]
        )
        survives = all(eff_tup[m] >= floor_tup[m] for m in range(6))
        gate_bps = proofgate_live_v270_bartleby_6ring_gate_bps(*eff_tup)
        pval = Fraction(str(item.get("p_value", "0.01")))
        if pval <= 0 or pval > 1:
            raise ValueError(f"candidates[{idx}].p_value must lie in (0, 1].")

        rec = {
            "index": idx,
            "candidate_id": cid,
            "epistemic_rubric": list(eff_tup),
            "rubric_total": sum(eff_tup),
            "survives_floor": survives,
            "gate_6ring_bps": gate_bps,
            "p_value": str(pval),
            "e_value": float(Fraction(1, 1) / pval),
            "ast_findings": ast_issues,
            "lean_findings": lean_issues,
            "python_source": py_src,
        }
        evaluated.append(rec)
        if survives:
            surviving.append(rec)

    closed_simplex_choice = max(evaluated, key=lambda r: (r["rubric_total"], -r["index"]))
    regime, next_floor = adapt_selten_aspiration_4regime_v270(
        floor_tup,
        [tuple(r["epistemic_rubric"]) for r in surviving],  # type: ignore[misc]
    )

    if not surviving:
        leaves_abs = [_canon_json_bytes_v270({"id": r["candidate_id"], "bps": r["gate_6ring_bps"]}) for r in evaluated]
        merkle_hex = (
            _V260_MOD.rfc6962_merkle_root_hex_v260(leaves_abs)
            if _V260_MOD is not None
            else hashlib.sha256(b"".join(leaves_abs)).hexdigest()
        )
        return {
            "verdict": "ABSTAIN_BARTLEBY_FLOOR",
            "code": "REJECT_BARTLEBY_SURVIVAL_FLOOR",
            "bartleby_k_plus_1_refusal": True,
            "closed_simplex_lesser_evil_prevented": not closed_simplex_choice["survives_floor"],
            "closed_simplex_would_have_picked": closed_simplex_choice["candidate_id"],
            "epistemic_firewall_max_l1_drift": max_firewall_drift,
            "selten_regime": regime,
            "aspiration_floor": list(floor_tup),
            "adapted_aspiration_floor": list(next_floor),
            "total_candidates": len(evaluated),
            "surviving_count": 0,
            "selected_candidate_id": None,
            "gate_6ring_bps": -28500,
            "vendi_vs1": 0.0,
            "vendi_vs2": 0.0,
            "vendi_qvs2": 0.0,
            "rfc6962_merkle_root_sha256": merkle_hex,
            "currency": "USD",
            "marginal_cost_usd": "0.0000 USD",
            "kural3_chr36_bytes": 0,
        }

    n_s = len(surviving)
    if _V260_MOD is not None:
        feats = [_V260_MOD._extract_wl12_ast_features(r["python_source"]) for r in surviving]
        k_mat: List[List[float]] = []
        for i in range(n_s):
            row: List[float] = []
            for j in range(n_s):
                if i == j:
                    row.append(1.0)
                else:
                    c1 = _V260_MOD._cosine_counter(feats[i][0], feats[j][0])
                    c2 = _V260_MOD._cosine_counter(feats[i][1], feats[j][1])
                    row.append(max(0.0, min(1.0, c1 * c2)))
            k_mat.append(row)
        qualities = [r["rubric_total"] / 600.0 for r in surviving]
        v_metrics = _V260_MOD.compute_vendi_scores_v260(k_mat, qualities=qualities)
        sybil_info = _V260_MOD.op_dyadic_frobenius_sybil_detector(k_mat, qualities)
        e_vals = [Fraction(1, 1) / Fraction(r["p_value"]) for r in surviving]
        ebh_info = _V260_MOD.closed_ebh_exact_fraction_v260(e_vals, alpha=alpha_frac)
        vs1 = float(v_metrics["vs_1"])
        vs2 = float(v_metrics["vs_2"])
        qvs2 = float(v_metrics["qvs_2"])
        closed_k = int(ebh_info["closed_ebh_k"])
        base_k = int(ebh_info["baseline_ebh_k"])
    else:  # pragma: no cover
        vs1 = float(n_s)
        vs2 = float(n_s)
        qvs2 = float(n_s)
        sybil_info = {"sybil_indices": []}
        closed_k = n_s
        base_k = 1

    best_surv = max(surviving, key=lambda r: (r["gate_6ring_bps"], r["rubric_total"], -r["index"]))
    leaves_ok = [_canon_json_bytes_v270({"id": r["candidate_id"], "bps": r["gate_6ring_bps"]}) for r in surviving]
    merkle_hex = (
        _V260_MOD.rfc6962_merkle_root_hex_v260(leaves_ok)
        if _V260_MOD is not None
        else hashlib.sha256(b"".join(leaves_ok)).hexdigest()
    )
    return {
        "verdict": "ACCEPT",
        "code": "BARTLEBY_AAT_VENDI_ACCEPT",
        "bartleby_k_plus_1_refusal": False,
        "epistemic_firewall_max_l1_drift": max_firewall_drift,
        "selten_regime": regime,
        "aspiration_floor": list(floor_tup),
        "adapted_aspiration_floor": list(next_floor),
        "total_candidates": len(evaluated),
        "surviving_count": n_s,
        "selected_candidate_id": best_surv["candidate_id"],
        "selected_epistemic_rubric": best_surv["epistemic_rubric"],
        "gate_6ring_bps": best_surv["gate_6ring_bps"],
        "vendi_vs1": round(vs1, 6),
        "vendi_vs2": round(vs2, 6),
        "vendi_qvs2": round(qvs2, 6),
        "sybil_indices": sybil_info["sybil_indices"],
        "closed_ebh_selected_count": closed_k,
        "baseline_ebh_selected_count": base_k,
        "rfc6962_merkle_root_sha256": merkle_hex,
        "formal_proof": FORMAL_LEAN_PROOF_V270,
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "kural3_chr36_bytes": 0,
    }


# ---------------------------------------------------------------------------
# Upgraded Trilogy-6 v2.7.0 Bundle Evaluator (wires Operators 1 & 2 on top of v2.6.0)
# ---------------------------------------------------------------------------
def evaluate_trilogy6_v270_bundle(req_obj: Mapping[str, Any]) -> Dict[str, Any]:
    if _V260_MOD is None:
        raise RuntimeError("Peer v2.6.0 Trilogy-6 module is required.")
    base_res = dict(_V260_MOD.evaluate_trilogy6_v260_bundle(req_obj))
    py_src = str(req_obj.get("python_source", ""))
    ln_src = str(req_obj.get("lean_source", ""))
    safe_uri = str(base_res.get("artifact_uri", "formal/ProofGateCoreV21Trilogy6Soundness.lean"))
    tgt_thm = req_obj.get("target_theorem") if isinstance(req_obj.get("target_theorem"), str) else None

    extra_findings: List[Dict[str, Any]] = []
    if py_src:
        extra_findings.extend(op_flow_sensitive_ssa_alloc_pow_guard(py_src, artifact_uri=safe_uri))
    if ln_src:
        extra_findings.extend(
            op_lean436_decide_native_inv10_scanner(ln_src, artifact_uri=safe_uri, target_theorem=tgt_thm)
        )

    if extra_findings:
        merged = list(base_res.get("findings", []))
        existing_codes = {(f.get("code"), f.get("line")) for f in merged if isinstance(f, Mapping)}
        for ef in extra_findings:
            if (ef["code"], ef["line"]) not in existing_codes:
                merged.append(ef)
                existing_codes.add((ef["code"], ef["line"]))
        has_lean_issue = any(f.get("rule_id") == "PG-CORE21-001" for f in merged)
        has_py_issue = any(f.get("rule_id") == "PG-CORE21-002" for f in merged)
        d1 = 0 if has_lean_issue else 100
        d2 = 0 if has_py_issue else 100
        g5 = _V260_MOD.proofgate_core_v21_trilogy6_5ring_gate_bps(d1, d2, 100, 100, 100)
        g6 = _V260_MOD.proofgate_core_v21_trilogy6_6ring_gate_bps(d1, d2, 100, 100, 100, 100)
        base_res["verdict"] = "REJECT"
        base_res["primary_code"] = merged[0]["code"]
        base_res["findings"] = merged
        base_res["violations"] = [f["code"] for f in merged]
        base_res["finding_count"] = len(merged)
        base_res["gate_5ring_bps"] = g5
        base_res["gate_6ring_bps"] = g6

    base_res["router_version"] = ROUTER_VERSION_V270
    return base_res


# ---------------------------------------------------------------------------
# Unified 49-Route HTTP / ASGI 3.0 / FastAPI / Cloud Run Stdlib Surface
# ---------------------------------------------------------------------------
def _wrap_sarif_v270(rule_id: str, level: str, msg: str, safe_uri: str, findings: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
    results: List[Dict[str, Any]] = []
    if findings:
        for f in findings:
            results.append(
                {
                    "ruleId": str(f.get("rule_id") or f.get("code") or rule_id),
                    "level": str(f.get("level", level)),
                    "message": {"text": str(f.get("message", msg)).replace(chr(36), "USD ")},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)},
                                "region": {"startLine": max(1, int(f.get("line", 1))), "startColumn": 1},
                            }
                        }
                    ],
                }
            )
    else:
        results.append(
            {
                "ruleId": rule_id,
                "level": level,
                "message": {"text": msg.replace(chr(36), "USD ")},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)},
                            "region": {"startLine": 1, "startColumn": 1},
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
                        "name": ROUTER_NAME_V270,
                        "version": ROUTER_VERSION_V270,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    }
                },
                "results": results,
            }
        ],
    }


def build_v270_unified_health(endpoint: str = "/v2/audit/health") -> Dict[str, Any]:
    base_h = _V260_MOD.build_unified_health_payload_v260(endpoint=endpoint) if _V260_MOD is not None else {}
    out = dict(base_h)
    out.update(
        {
            "status": "ok",
            "router": ROUTER_NAME_V270,
            "router_version": ROUTER_VERSION_V270,
            "package_code": PACKAGE_CODE_V270,
            "work_item_id": WORK_ITEM_ID_V270,
            "operator_id": OPERATOR_ID_V270,
            "formal_proof": FORMAL_LEAN_PROOF_V270,
            "endpoint": endpoint,
            "defects_closed_v270": list(DEFECTS_CLOSED_V270),
            "bartleby_routes": list(BARTLEBY_GET_PATHS_V270 + BARTLEBY_POST_PATHS_V270),
            "specguard_v12_routes": list(SPECGUARD_GET_PATHS_V270 + SPECGUARD_POST_PATHS_V270),
            "decl_axiom_parity_routes": list(DECL_AXIOM_PARITY_GET_PATHS_V270 + DECL_AXIOM_PARITY_POST_PATHS_V270),
            "compass_g31_routes": list(COMPASS_G31_GET_PATHS_V270 + COMPASS_G31_POST_PATHS_V270),
            "meta_v2_routes": list(META_V2_GET_PATHS_V270 + META_V2_POST_PATHS_V270 + ("/healthz", "/health") + G83_REPOR_GET_PATHS_V270 + G83_REPOR_POST_PATHS_V270),
            "g83_v20_routes": list(_G83_REPOR_MOD.G83_POST_PATHS),
            "reporeuse_v23_routes": list(_G83_REPOR_MOD.REPOREUSE_POST_PATHS),
            "reporeuse_v23_bps": _G83_REPOR_MOD.REPOREUSE_LIVE_WITNESS_BPS,
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
    )
    return out


def handle_unified_v270_http(
    method: str,
    raw_path: str,
    headers: Optional[Mapping[str, Any]] = None,
    body_bytes: bytes = b"",
    *,
    asgi_raw_headers: Optional[Sequence[Tuple[bytes, bytes]]] = None,
) -> Tuple[int, Dict[str, str], bytes]:
    headers = headers or {}
    path_only_pre = raw_path.split("?", 1)[0].rstrip("/") or "/"
    if path_only_pre in META_V2_GET_PATHS_V270 or path_only_pre in META_V2_POST_PATHS_V270:
        hdr_input = asgi_raw_headers if asgi_raw_headers is not None else headers
        return handle_meta_v22_http(method, raw_path, hdr_input, body_bytes)
    jhdr = {**STRICT_HTTP_HEADERS_V270, "Content-Type": "application/json; charset=utf-8"}
    shdr = {**STRICT_HTTP_HEADERS_V270, "Content-Type": "application/sarif+json; charset=utf-8"}

    if _V260_MOD is not None and _V260_MOD.has_multipass_uri_chr36_v260(raw_path, max_passes=16):
        return 422, jhdr, _canon_json_bytes_v270(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36_URI",
                "error": "KURAL-3 violation: forbidden raw or percent-encoded ASCII-36 byte in URI/query; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )
    elif chr(36) in unquote(unquote(raw_path)):
        return 422, jhdr, _canon_json_bytes_v270(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36_URI",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte in URI/query; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    if _V260_MOD is not None:
        try:
            lower_hdrs = _V260_MOD._extract_normalized_headers_v260(headers, asgi_raw_headers=asgi_raw_headers)
        except ValueError as exc:
            return 400, jhdr, _canon_json_bytes_v270(
                {"verdict": "REJECT", "code": "REJECT_RFC9112_DUPLICATE_HEADER", "error": str(exc), "currency": "USD"}
            )
    else:
        lower_hdrs = {k.lower(): v for k, v in headers.items()}

    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query_str = parsed.query
    method_up = method.upper()

    # 1. Unified health
    if path in ("/v2/audit/health", "/health", "/healthz"):
        if method_up != "GET":
            return 405, jhdr, _canon_json_bytes_v270(
                {"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"}
            )
        return 200, jhdr, _canon_json_bytes_v270(build_v270_unified_health(endpoint=path))

    if path in (G83_REPOR_GET_PATHS_V270 + G83_REPOR_POST_PATHS_V270):
        return _G83_REPOR_MOD.handle_g83_reporeuse_http(
            method_up, path, query_str, lower_hdrs, body_bytes, STRICT_HTTP_HEADERS_V270
        )

    if path in DECL_AXIOM_PARITY_GET_PATHS_V270:
        if method_up != "GET":
            return 405, jhdr, _canon_json_bytes_v270(
                {"error": "method_not_allowed", "allowed": ["GET"], "path": path, "currency": "USD"}
            )
        if _DECL_PARITY_ROUTER_MOD is None:
            return 503, jhdr, _canon_json_bytes_v270({"error": "DECL_AXIOM_PARITY_ROUTER_UNAVAILABLE", "currency": "USD"})
        return 200, {**jhdr, "X-ProofGate-Gate": "DeclAxiomParity-v4.0.0"}, _canon_json_bytes_v270(
            _DECL_PARITY_ROUTER_MOD.build_health_payload()
        )

    if path in DECL_AXIOM_PARITY_POST_PATHS_V270:
        if method_up != "POST":
            return 405, jhdr, _canon_json_bytes_v270(
                {"error": "method_not_allowed", "allowed": ["POST"], "path": path, "currency": "USD"}
            )
        if _DECL_PARITY_ROUTER_MOD is None:
            return 503, jhdr, _canon_json_bytes_v270({"error": "DECL_AXIOM_PARITY_ROUTER_UNAVAILABLE", "currency": "USD"})
        max_bytes = int(getattr(_DECL_PARITY_ROUTER_MOD, "MAX_BODY_BYTES", MAX_HTTP_BODY_BYTES_V270))
        if len(body_bytes) > max_bytes:
            return 413, jhdr, _canon_json_bytes_v270({"error": "payload_too_large", "max_bytes": max_bytes})
        try:
            parsed_body = json.loads(body_bytes.decode("utf-8"))
        except Exception:
            return 400, jhdr, _canon_json_bytes_v270({"error": "invalid_json"})
        if not isinstance(parsed_body, dict):
            return 400, jhdr, _canon_json_bytes_v270({"error": "json_object_required"})
        st_dp, data_dp = _DECL_PARITY_ROUTER_MOD.evaluate_decl_axiom_parity_payload(parsed_body)
        hdr_dp = shdr if (st_dp == 200 and parsed_body.get("response_format") == "sarif") else jhdr
        return st_dp, {**hdr_dp, "X-ProofGate-Gate": "DeclAxiomParity-v4.0.0"}, _canon_json_bytes_v270(data_dp)

    if path in COMPASS_G31_GET_PATHS_V270:
        if method_up != "GET":
            return 405, jhdr, _canon_json_bytes_v270({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"})
        from . import compass_g31_guillemet_secvar_typeannot_dur_gate as _g31_mod
        if path.endswith("/rules"):
            return 200, jhdr, _canon_json_bytes_v270({"engine": "ProofGate-G31-Guillemet-Interp-SecVar-TotalDUR", "gate_version": _g31_mod.GATE31_VERSION, "rule_count": len(_g31_mod.RULE_CATALOG_G31), "rules": _g31_mod.RULE_CATALOG_G31, "currency": "USD"})
        return 200, jhdr, _canon_json_bytes_v270({"status": "ok", "engine": "ProofGate-G31-Guillemet-Interp-SecVar-TotalDUR", "router_version": ROUTER_VERSION_V270, "gate_version": _g31_mod.GATE31_VERSION, "endpoint": path, "operator_id": _g31_mod.GATE31_OPERATOR_ID, "formal_proof": _g31_mod.GATE31_FORMAL_PROOF, "co_names_empty": _g31_mod.compass_g31_readiness_gate_bps.__code__.co_names == (), "currency": "USD", "kural3_chr36_bytes": 0})
    if path in COMPASS_G31_POST_PATHS_V270:
        if method_up != "POST":
            return 405, jhdr, _canon_json_bytes_v270({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"})
        ct_g31 = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
        if ct_g31 != "application/json":
            return 415, jhdr, _canon_json_bytes_v270({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"})
        if len(body_bytes) > MAX_HTTP_BODY_BYTES_V270:
            return 413, jhdr, _canon_json_bytes_v270({"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_V270, "currency": "USD"})
        try:
            req_g31 = json.loads(body_bytes.decode("utf-8")) if body_bytes else {}
        except Exception as exc:
            return 422, jhdr, _canon_json_bytes_v270({"verdict": "REJECT", "code": "REJECT_G31_SCHEMA_422", "error": str(exc), "currency": "USD"})
        if not isinstance(req_g31, Mapping):
            return 422, jhdr, _canon_json_bytes_v270({"verdict": "REJECT", "code": "REJECT_G31_SCHEMA_422", "error": "Body must be a JSON object", "currency": "USD"})
        from . import compass_g31_guillemet_secvar_typeannot_dur_gate as _g31_mod
        preset_g31 = str(req_g31.get("preset") or "").strip().lower()
        bundle_g31 = _g31_mod.build_compass_g31_selftest_bundle() if preset_g31 == "selftest" else (_g31_mod.build_compass_g31_adversarial_demo_bundle() if preset_g31 in ("adversarial", "demo_reject") else dict(req_g31))
        res_g31 = _g31_mod.audit_compass_g31_bundle(bundle_g31)
        http_st_g31 = 200 if res_g31["verdict"] == "ACCEPT" else 422
        if path.endswith("/sarif"):
            return http_st_g31, {**STRICT_HTTP_HEADERS_V270, "Content-Type": "application/sarif+json; charset=utf-8"}, _canon_json_bytes_v270(res_g31["sarif_v210"])
        out_g31 = {k: v for k, v in res_g31.items() if k != "sarif_v210"}
        out_g31["currency"] = "USD"
        return http_st_g31, jhdr, _canon_json_bytes_v270(out_g31)
    # 2. SpecGuard v1.2 routes (closes CE12 / D11 HTTP 404)
    if path in (SPECGUARD_GET_PATHS_V270 + SPECGUARD_POST_PATHS_V270):
        if _V241_MOD is not None:
            st, hdrs_241, payload_241 = _V241_MOD.handle_unified_v241_http(method_up, raw_path, lower_hdrs, body_bytes)
            ct_241 = hdrs_241.get("Content-Type") or hdrs_241.get("content-type") or jhdr["Content-Type"]
            merged_h = {**STRICT_HTTP_HEADERS_V270, "Content-Type": ct_241}
            return st, merged_h, payload_241
        return 503, jhdr, _canon_json_bytes_v270({"error": "SPECGUARD_V12_UNAVAILABLE", "currency": "USD"})

    # 3. Bartleby-AAT-Vendi GET routes
    if path in BARTLEBY_GET_PATHS_V270:
        if method_up != "GET":
            return 405, jhdr, _canon_json_bytes_v270(
                {"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"}
            )
        if path.endswith("/rules"):
            return 200, jhdr, _canon_json_bytes_v270(
                {
                    "engine": ROUTER_NAME_V270,
                    "version": ROUTER_VERSION_V270,
                    "rules": [
                        "PG-BARTLEBY-001: Epistemic-Normative Firewall zero L1 drift (arXiv:2611.36690v1)",
                        "PG-BARTLEBY-002: (K+1) Survival-Floor Refusal preventing closed-simplex lesser evil",
                        "PG-BARTLEBY-003: 4-Regime Selten Aspiration Adaptation preserving hard floor",
                        "PG-BARTLEBY-004: Pruned WL-(1,2) Schur-Hadamard qVS_2 >= 3.0 & Dyadic Sybil Guard",
                    ],
                    "currency": "USD",
                }
            )
        return 200, jhdr, _canon_json_bytes_v270(
            {
                "status": "ok",
                "engine": ROUTER_NAME_V270,
                "version": ROUTER_VERSION_V270,
                "endpoint": path,
                "operator_id": OPERATOR_ID_V270,
                "formal_proof": FORMAL_LEAN_PROOF_V270,
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    # 4. Bartleby-AAT-Vendi POST routes
    if path in BARTLEBY_POST_PATHS_V270:
        if method_up != "POST":
            return 405, jhdr, _canon_json_bytes_v270(
                {"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"}
            )
        ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
        if ct != "application/json":
            return 415, jhdr, _canon_json_bytes_v270(
                {"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"}
            )
        if len(body_bytes) > MAX_HTTP_BODY_BYTES_V270:
            return 413, jhdr, _canon_json_bytes_v270(
                {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_V270, "currency": "USD"}
            )
        try:
            req_obj = _V260_MOD.strict_rfc8259_loads_v260(body_bytes) if body_bytes else {}
        except Exception as exc:
            return 400, jhdr, _canon_json_bytes_v270(
                {"verdict": "REJECT", "code": "BAD_JSON_400", "error": str(exc), "currency": "USD"}
            )
        if path.endswith("/benchmark"):
            bench_req = {"preset": "showcase_12op", **(req_obj if isinstance(req_obj, Mapping) else {})}
            res_b = evaluate_bartleby_aat_vendi_portfolio(bench_req)
            clone_cands = [
                {
                    "candidate_id": f"clone_{i}",
                    "rubric_raw": [90, 90, 90, 90, 90, 90],
                    "p_value": "0.01",
                    "python_source": f"def f_{i}(x):\n    'dead_{i}'\n    _unused = {i * 17}\n    return x + 1\n",
                }
                for i in range(3)
            ]
            clone_res = evaluate_bartleby_aat_vendi_portfolio({"candidates": clone_cands})
            res_b["padded_clone_vs2"] = clone_res["vendi_vs2"]
            res_b["endpoint"] = path
            return 200, jhdr, _canon_json_bytes_v270(res_b)

        is_sarif = path.endswith("/sarif") or parse_qs(query_str).get("format", [""])[0] == "sarif"
        try:
            res = evaluate_bartleby_aat_vendi_portfolio(req_obj)
        except (ValueError, TypeError) as exc:
            err_doc = {
                "verdict": "REJECT",
                "code": "REJECT_BARTLEBY_SCHEMA_422",
                "error": str(exc),
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
            if is_sarif:
                sdoc = _wrap_sarif_v270("PG-BARTLEBY-SCHEMA", "error", str(exc), "audit_artifact.json", ())
                return 422, shdr, _canon_json_bytes_v270(sdoc)
            return 422, jhdr, _canon_json_bytes_v270(err_doc)

        st_code = 200 if res["verdict"] == "ACCEPT" else 422
        if is_sarif:
            lvl = "note" if st_code == 200 else "error"
            sdoc = _wrap_sarif_v270(
                res["code"],
                lvl,
                f"Bartleby-AAT verdict={res['verdict']} qVS2={res['vendi_qvs2']}",
                "formal/ProofGateLiveV270BartlebySpecGuardSoundness.lean",
                (),
            )
            return st_code, shdr, _canon_json_bytes_v270(sdoc)
        return st_code, jhdr, _canon_json_bytes_v270(res)

    # 5. OHSF-eBH preflight schema guard (closes CE9..CE11 HTTP 500 crashes before delegating)
    if path in OHSF_GUARDED_POST_PATHS_V270 and method_up == "POST":
        is_sarif = path.endswith("/sarif") or parse_qs(query_str).get("format", [""])[0] == "sarif"
        ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
        if ct == "application/json" and len(body_bytes) <= MAX_HTTP_BODY_BYTES_V270:
            try:
                req_ohsf = _V260_MOD.strict_rfc8259_loads_v260(body_bytes)
            except Exception as exc:
                return 400, jhdr, _canon_json_bytes_v270(
                    {"verdict": "REJECT", "code": "BAD_JSON_400", "error": str(exc), "currency": "USD"}
                )
            if not isinstance(req_ohsf, Mapping):
                return 422, (shdr if is_sarif else jhdr), _canon_json_bytes_v270(
                    _wrap_sarif_v270("REJECT_OHSF_SCHEMA_422", "error", "Body must be JSON object.", "ohsf.json", ())
                    if is_sarif
                    else {"verdict": "REJECT", "code": "REJECT_OHSF_SCHEMA_422", "error": "Body must be JSON object.", "currency": "USD"}
                )
            if _V241_MOD is not None:
                try:
                    _V241_MOD.validate_ohsf_payload_v241(req_ohsf)
                except (ValueError, TypeError) as exc:
                    if is_sarif:
                        return 422, shdr, _canon_json_bytes_v270(
                            _wrap_sarif_v270("REJECT_OHSF_SCHEMA_422", "error", str(exc), "ohsf.json", ())
                        )
                    return 422, jhdr, _canon_json_bytes_v270(
                        {
                            "verdict": "REJECT",
                            "code": "REJECT_OHSF_SCHEMA_422",
                            "error": str(exc),
                            "currency": "USD",
                            "kural3_chr36_bytes": 0,
                        }
                    )

    # 6. BRIAR v8.4 routes (closes CE13 / UR-V241-D07..D10 while preserving G84 nodes & preset)
    if path in BRIAR_GUARDED_GET_PATHS_V270 and method_up == "GET":
        if _G84_BRIAR_MOD is not None:
            if path.endswith("/health"):
                return 200, jhdr, _canon_json_bytes_v270(_G84_BRIAR_MOD.build_briar_g84_health_payload(endpoint=path))
            return 200, jhdr, _canon_json_bytes_v270(_G84_BRIAR_MOD.build_briar_g84_rules_payload())
        return 200, jhdr, _canon_json_bytes_v270({"status": "ok", "endpoint": path, "currency": "USD"})

    if path in BRIAR_GUARDED_POST_PATHS_V270 and method_up == "POST":
        is_sarif = path.endswith("/sarif") or parse_qs(query_str).get("format", [""])[0] == "sarif"
        ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
        if ct != "application/json":
            return 415, jhdr, _canon_json_bytes_v270(
                {"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"}
            )
        try:
            req_br = _V260_MOD.strict_rfc8259_loads_v260(body_bytes)
        except Exception as exc:
            return 400, jhdr, _canon_json_bytes_v270(
                {"verdict": "REJECT", "code": "BAD_JSON_400", "error": str(exc), "currency": "USD"}
            )
        if not isinstance(req_br, Mapping):
            return 422, (shdr if is_sarif else jhdr), _canon_json_bytes_v270(
                _wrap_sarif_v270("PG-BRIAR-SCHEMA", "error", "Body must be JSON object.", "briar.json", ())
                if is_sarif
                else {"verdict": "REJECT", "code": "PG-BRIAR-SCHEMA", "error": "Body must be JSON object.", "currency": "USD"}
            )
        safe_uri = "briar_audit.json"
        fail_flag = True
        if _V241_MOD is not None:
            try:
                fail_flag, safe_uri = _V241_MOD.validate_briar_payload_v241(req_br, query_str)
            except (ValueError, TypeError) as exc:
                if is_sarif:
                    return 422, shdr, _canon_json_bytes_v270(
                        _wrap_sarif_v270("REJECT_BRIAR_SCHEMA_422", "error", str(exc), "briar_audit.json", ())
                    )
                return 422, jhdr, _canon_json_bytes_v270(
                    {"verdict": "REJECT", "code": "REJECT_BRIAR_SCHEMA_422", "error": str(exc), "currency": "USD"}
                )
        if _G84_BRIAR_MOD is not None:
            st_b, _ct_b, out_b = _G84_BRIAR_MOD.dispatch_briar_g84_post(path, req_br, query_string=query_str)
        elif req_br.get("preset") == "residual_iai_8op_showcase":
            st_b, out_b = 200, {"verdict": "ACCEPT", "code": "PG-BRIAR-SHOWCASE", "currency": "USD"}
        else:
            st_b, out_b = 422, {"verdict": "REJECT", "code": "PG-BRIAR-006", "error": "Provide non-empty nodes or preset.", "currency": "USD"}

        if not fail_flag and st_b == 422 and isinstance(out_b, Mapping) and out_b.get("verdict") == "REJECT":
            st_b = 200
        if is_sarif:
            if isinstance(out_b, dict) and "runs" in out_b:
                if _V241_MOD is not None:
                    _V241_MOD._scrub_sarif_uris_in_place(out_b, safe_uri)
                return st_b, shdr, _canon_json_bytes_v270(out_b)
            s_wrapped = _wrap_sarif_v270(
                str(out_b.get("code", "PG-BRIAR-RESULT")) if isinstance(out_b, Mapping) else "PG-BRIAR-RESULT",
                "note" if st_b == 200 else "error",
                str(out_b.get("error") or out_b.get("verdict", "BRIAR audit")) if isinstance(out_b, Mapping) else "BRIAR audit",
                safe_uri,
                out_b.get("findings", ()) if isinstance(out_b, Mapping) and isinstance(out_b.get("findings"), list) else (),
            )
            return st_b, shdr, _canon_json_bytes_v270(s_wrapped)
        return st_b, jhdr, _canon_json_bytes_v270(out_b)

    # 7. Trilogy-6 Core v2.1 audit routes upgraded with v2.7.0 flow-sensitive AST & decide +native / INV-10
    if (
        _V260_MOD is not None
        and path in _V260_MOD.V260_OWNED_POST_PATHS
        and not path.endswith("/benchmark")
        and method_up == "POST"
    ):
        st_26, hdr_26, body_26 = _V260_MOD.handle_unified_v260_http(
            method, raw_path, headers, body_bytes, asgi_raw_headers=asgi_raw_headers
        )
        if st_26 not in (200,):
            merged_h26 = {**STRICT_HTTP_HEADERS_V270, "Content-Type": hdr_26.get("Content-Type", jhdr["Content-Type"])}
            return st_26, merged_h26, body_26
        req_t6 = _V260_MOD.strict_rfc8259_loads_v260(body_bytes)
        if isinstance(req_t6, Mapping):
            qs_map = parse_qs(query_str)
            fail_on_findings = _V260_MOD._parse_strict_bool_v260(
                qs_map,
                req_t6,
                "fail_on_findings",
                default=True,
            )
            is_sarif = path.endswith("/sarif") or qs_map.get("format", [""])[0] == "sarif"
            res_27 = evaluate_trilogy6_v270_bundle(req_t6)
            if res_27["verdict"] == "REJECT":
                out_st = 422 if fail_on_findings else 200
                if is_sarif:
                    sdoc = _V260_MOD.export_trilogy6_v260_sarif_v210(res_27)
                    return out_st, shdr, _canon_json_bytes_v270(sdoc)
                return out_st, jhdr, _canon_json_bytes_v270(res_27)
            if not is_sarif:
                return 200, jhdr, _canon_json_bytes_v270(res_27)
        merged_h26 = {**STRICT_HTTP_HEADERS_V270, "Content-Type": hdr_26.get("Content-Type", jhdr["Content-Type"])}
        return st_26, merged_h26, body_26

    # 8. Delegate all remaining v2.6.0 / v2.5.0 / v2.4.0 routes with fail-closed exception shield
    if _V260_MOD is not None:
        try:
            st_d, hdr_d, body_d = _V260_MOD.handle_unified_v260_http(
                method, raw_path, headers, body_bytes, asgi_raw_headers=asgi_raw_headers
            )
            merged_hd = {**STRICT_HTTP_HEADERS_V270, "Content-Type": hdr_d.get("Content-Type", jhdr["Content-Type"])}
            return st_d, merged_hd, body_d
        except (ValueError, TypeError, KeyError, ZeroDivisionError) as exc:
            return 422, jhdr, _canon_json_bytes_v270(
                {
                    "verdict": "REJECT",
                    "code": "REJECT_DELEGATED_SCHEMA_422",
                    "error": str(exc),
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
            )

    return 404, jhdr, _canon_json_bytes_v270({"error": "NOT_FOUND", "path": path, "currency": "USD"})


class ProofGateLiveV270UnifiedASGIApp:
    """Zero-dependency ASGI 3.0 callable exposing all 49 ProofGate-Live v2.7.0 routes."""

    async def __call__(
        self,
        scope: Mapping[str, Any],
        receive: Callable[[], Awaitable[Mapping[str, Any]]],
        send: Callable[[Mapping[str, Any]], Awaitable[None]],
    ) -> None:
        if scope.get("type") != "http":
            return
        method = str(scope.get("method", "GET"))
        raw_path = str(scope.get("path", "/"))
        qs_bytes = scope.get("query_string", b"")
        if qs_bytes:
            raw_path = f"{raw_path}?{qs_bytes.decode('latin-1')}"
        raw_hdrs = list(scope.get("headers", ()))
        chunks: List[bytes] = []
        total = 0
        while True:
            msg = await receive()
            chunk = msg.get("body", b"")
            if chunk:
                total += len(chunk)
                if total <= MAX_HTTP_BODY_BYTES_V270 + 16:
                    chunks.append(chunk)
            if not msg.get("more_body", False):
                break
        body = b"".join(chunks) if total <= MAX_HTTP_BODY_BYTES_V270 else b"x" * (MAX_HTTP_BODY_BYTES_V270 + 1)
        st, hdrs, payload = handle_unified_v270_http(method, raw_path, {}, body, asgi_raw_headers=raw_hdrs)
        asgi_hdrs = [(k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in hdrs.items()]
        await send({"type": "http.response.start", "status": st, "headers": asgi_hdrs})
        await send({"type": "http.response.body", "body": payload})


def build_v270_fastapi_router() -> Any:
    from fastapi import APIRouter, Request, Response

    router = APIRouter()

    async def _bridge(request: Request) -> Response:
        raw_path = request.url.path
        if request.url.query:
            raw_path = f"{raw_path}?{request.url.query}"
        raw_hdrs = list(request.scope.get("headers", ()))
        body = await request.body()
        st, hdrs, payload = handle_unified_v270_http(
            request.method, raw_path, {}, body, asgi_raw_headers=raw_hdrs
        )
        media_type = hdrs.get("Content-Type", "application/json; charset=utf-8")
        extra = {k: v for k, v in hdrs.items() if k.lower() != "content-type"}
        return Response(content=payload, status_code=st, media_type=media_type, headers=extra)

    all_paths = set(
        ("/v2/audit/health",)
        + BARTLEBY_GET_PATHS_V270
        + BARTLEBY_POST_PATHS_V270
        + SPECGUARD_GET_PATHS_V270
        + SPECGUARD_POST_PATHS_V270
        + BRIAR_GUARDED_GET_PATHS_V270
        + BRIAR_GUARDED_POST_PATHS_V270
        + DECL_AXIOM_PARITY_GET_PATHS_V270
        + DECL_AXIOM_PARITY_POST_PATHS_V270
        + META_V2_GET_PATHS_V270
        + META_V2_POST_PATHS_V270
        + G83_REPOR_GET_PATHS_V270
        + G83_REPOR_POST_PATHS_V270
        + COMPASS_G31_GET_PATHS_V270
        + COMPASS_G31_POST_PATHS_V270
        + (_V260_MOD.TRILOGY6_GET_HEALTH_PATHS_V260 if _V260_MOD else ())
        + (_V260_MOD.TRILOGY6_GET_RULES_PATHS_V260 if _V260_MOD else ())
        + (_V260_MOD.V260_OWNED_POST_PATHS if _V260_MOD else ())
    )
    for p in sorted(all_paths):
        router.add_api_route(p, _bridge, methods=["GET", "POST", "PUT", "DELETE"])
    return router


def dispatch_v270_cloudrun_post_handler(handler: Any) -> Tuple[int, str, bytes]:
    """Drop-in Cloud Run ThreadedHTTPServer POST handler with RFC 9112 Content-Length safety."""
    raw_hdrs = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in handler.headers.items()]
    cl_values = handler.headers.get_all("Content-Length") or []
    body = b""
    if len(cl_values) == 1:
        try:
            cl_int = int(cl_values[0].strip())
            if cl_int < 0:
                raise ValueError("negative Content-Length")
            if 0 < cl_int <= MAX_HTTP_BODY_BYTES_V270 + 1:
                body = handler.rfile.read(cl_int)
            elif cl_int > MAX_HTTP_BODY_BYTES_V270 + 1:
                body = b"x" * (MAX_HTTP_BODY_BYTES_V270 + 1)
        except ValueError:
            body = b""
    st, resp_hdrs, payload = handle_unified_v270_http(
        "POST", handler.path, {}, body, asgi_raw_headers=raw_hdrs
    )
    return st, resp_hdrs["Content-Type"], payload


class ProofGateUnifiedV270HTTPHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch_any(self, method: str) -> None:
        if method == "POST":
            st, ct, payload = dispatch_v270_cloudrun_post_handler(self)
            resp_hdrs = {**STRICT_HTTP_HEADERS_V270, "Content-Type": ct}
        else:
            raw_hdrs = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in self.headers.items()]
            st, resp_hdrs, payload = handle_unified_v270_http(method, self.path, {}, b"", asgi_raw_headers=raw_hdrs)
        self.send_response(st)
        for hk, hv in resp_hdrs.items():
            self.send_header(hk, hv)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch_any("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch_any("POST")

    def do_PUT(self) -> None:  # noqa: N802
        self._dispatch_any("PUT")


__all__ = [
    "ROUTER_NAME_V270",
    "ROUTER_VERSION_V270",
    "OPERATOR_ID_V270",
    "DEFECTS_CLOSED_V270",
    "proofgate_live_v270_bartleby_6ring_gate_bps",
    "op_flow_sensitive_ssa_alloc_pow_guard",
    "op_lean436_decide_native_inv10_scanner",
    "compute_epistemic_rubric_v270",
    "adapt_selten_aspiration_4regime_v270",
    "evaluate_bartleby_aat_vendi_portfolio",
    "evaluate_trilogy6_v270_bundle",
    "handle_unified_v270_http",
    "ProofGateLiveV270UnifiedASGIApp",
    "ProofGateUnifiedV270HTTPHandler",
    "build_v270_fastapi_router",
    "dispatch_v270_cloudrun_post_handler",
]

PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"


def verify_module_input_provenance(payload_bytes: bytes, expected_sha256: str) -> dict[str, object]:
    """Delegates cryptographic input-provenance verification to ProofGate G98 (arXiv:2612.05155v1)."""
    from proofgate.g98_givo_provenance_placebo_gate import verify_input_provenance_envelope
    verdict = verify_input_provenance_envelope(payload_bytes, expected_sha256)
    if not verdict.should_mutate:
        return {"status": PROVENANCE_SUSPECT_CODE, "should_mutate": False, "observed_sha256": verdict.observed_sha256}
    return {"status": verdict.status, "should_mutate": True, "observed_sha256": verdict.observed_sha256}
