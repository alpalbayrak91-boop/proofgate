#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut Research
# SPDX-License-Identifier: MIT
"""Compass G31 OASIS SARIF v2.1.0 + RFC 6962 / RFC 8785 JCS 4-Leaf Merkle Binder & ASGI 3.0 Router.

Provides:
  1. Compass G31 Lean 4 AST/lexical scope-cone & Vendi VS_2 / total DUR diversity audit
     (dynamically linking peer `proofgate.compass_g31_guillemet_secvar_typeannot_dur_gate`
     and `proofgate.muhur_rfc6962` when available, with bit-identical stdlib fallback).
  2. Pure-AST (`__code__.co_names == ()`) 5-slot & cyclic-5 supermodular readiness gates in bps.
  3. Deterministic 4-leaf RFC 8785 (JCS) + RFC 6962 SHA-256 Merkle audit receipt with
     all 4 inclusion proofs and 2->4 consistency proof (`verify_compass_g31_jcs_receipt`).
  4. GitHub Code Scanning compliant OASIS SARIF v2.1.0 exporter with `partialFingerprints`
     (`primaryLocationLineHash`), `utf16CodeUnits`, `ruleIndex`, and technical quota guards.
  5. `proofgate-live`-compatible zero-dependency ASGI 3.0 `/v1/audit/compass-g31` router
     (`/v1/audit/compass-g31`, `/v1/audit/compass-g31/sarif`, `/v1/audit/compass-g31/health`,
     `/v1/audit/compass-g31/rules`) and CLI entrypoint (`check-compass-g31`).
  6. Strict KURAL-3 enforcement: zero ASCII-36 bytes (`chr(36) == 0`), currency written as `USD`.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from dataclasses import dataclass
import gzip
import hashlib
from http.server import BaseHTTPRequestHandler
import importlib
import importlib.util
import json
import math
from pathlib import Path
import posixpath
import re
import sys
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple, Union

try:
    from fastapi import Request, Response  # type: ignore[import-not-found]
except ImportError:  # pragma: no cover
    Request = Any  # type: ignore[assignment,misc]
    Response = Any  # type: ignore[assignment,misc]
from urllib.parse import parse_qs, unquote, urlparse

MODULE_NAME: str = "ProofGate.CompassG31"
MODULE_VERSION: str = "3.1.0"
SARIF_VERSION: str = "2.1.0"
RECEIPT_PROTOCOL: str = "RFC-6962-SHA256+RFC-8785-JCS"
OASIS_SARIF_SCHEMA_URI: str = (
    "https://docs.oasis-open.org/sarif/sarif/v2.1.0/errata01/os/schemas/sarif-schema-2.1.0.json"
)
GITHUB_SARIF_SCHEMASTORE_URI: str = "https://json.schemastore.org/sarif-2.1.0.json"
PROOFGATE_INFO_URI: str = "https://github.com/alpalbayrak91-boop/proofgate"
LEAN_COMPASS_REF_URI: str = "https://arxiv.org/abs/2604.16347"

MAX_HTTP_BODY_BYTES: int = 262_144
MAX_SARIF_RESULTS_PER_RUN: int = 25_000
MAX_SARIF_RULES_PER_RUN: int = 25_000
MAX_SARIF_RAW_BYTES: int = 200 * 1024 * 1024
MAX_GITHUB_UPLOAD_GZIP_BYTES: int = 10 * 1024 * 1024

COMPASS_G31_POST_PATHS: Tuple[str, ...] = (
    "/v1/audit/compass-g31",
    "/v1/audit/compass-g31/sarif",
)
COMPASS_G31_GET_HEALTH_PATHS: Tuple[str, ...] = (
    "/v1/audit/compass-g31/health",
    "/healthz",
)
COMPASS_G31_GET_RULES_PATHS: Tuple[str, ...] = (
    "/v1/audit/compass-g31/rules",
)

STRICT_HTTP_HEADERS_G31: Dict[str, str] = {
    "X-Content-Type-Options": "nosniff",
    "Cache-Control": "no-store",
    "X-ProofGate-Router-Version": MODULE_VERSION,
    "X-ProofGate-Kural3-Currency": "USD",
    "X-ProofGate-Gate": "Compass-G31",
}

LEAF_LABELS_4: Tuple[str, str, str, str] = (
    "compass_cone",
    "findings",
    "diversity",
    "verdict",
)

_HEX_LOWER_CHARS = frozenset("0123456789abcdef")
_MAX_JCS_DEPTH: int = 128
_MAX_JCS_SAFE_INT: int = 9007199254740991
_SINGLETON_HTTP_HEADERS = frozenset({"content-length", "content-type", "host", "transfer-encoding"})

_HERE = Path(__file__).resolve().parent


def _load_peer_module(canon: str, mod_names: Sequence[str], candidate_paths: Sequence[Path]) -> Optional[Any]:
    for name in mod_names:
        if name in sys.modules:
            return sys.modules[name]
    for name in mod_names:
        try:
            return importlib.import_module(name)
        except Exception:
            continue
    for path in candidate_paths:
        if path.is_file():
            spec = importlib.util.spec_from_file_location(canon, str(path))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules[canon] = mod
                spec.loader.exec_module(mod)
                return mod
    return None


_PEER_DIRS: Tuple[Path, ...] = (
    _HERE,
    _HERE.parent.parent / "github" / "proofgate" / "proofgate",
)

_MUHUR_PEER = _load_peer_module(
    "_proofgate_muhur_rfc6962_peer",
    ("proofgate.muhur_rfc6962", "muhur_rfc6962"),
    tuple(d / "muhur_rfc6962.py" for d in _PEER_DIRS),
)

_G31_PEER = _load_peer_module(
    "_proofgate_compass_g31_peer",
    (
        "proofgate.compass_g31_guillemet_secvar_typeannot_dur_gate",
        "compass_g31_guillemet_secvar_typeannot_dur_gate",
    ),
    tuple(d / "compass_g31_guillemet_secvar_typeannot_dur_gate.py" for d in _PEER_DIRS),
)


# ---------------------------------------------------------------------------
# KURAL-3 Zero-ASCII-36 & Multi-Pass URI Confinement Guards
# ---------------------------------------------------------------------------
def assert_zero_chr36(payload: Union[str, bytes, bytearray]) -> None:
    raw = payload.encode("utf-8") if isinstance(payload, str) else bytes(payload)
    if 36 in raw:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only.")


def _contains_chr36_deep(obj: Any) -> bool:
    if isinstance(obj, str):
        return chr(36) in obj
    if isinstance(obj, Mapping):
        return any(_contains_chr36_deep(k) or _contains_chr36_deep(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_contains_chr36_deep(x) for x in obj)
    return False


def has_multipass_uri_chr36(raw_uri: str, *, max_passes: int = 16) -> bool:
    cur = raw_uri
    if chr(36) in cur:
        return True
    for _ in range(max_passes):
        nxt = unquote(cur)
        if chr(36) in nxt:
            return True
        if nxt == cur:
            break
        cur = nxt
    return False


def sanitize_sarif_artifact_uri(raw_uri: str) -> str:
    if type(raw_uri) is not str or not raw_uri.strip():
        raise ValueError("artifact_uri must be a non-empty relative path string.")
    if has_multipass_uri_chr36(raw_uri):
        raise ValueError("KURAL-3 violation: ASCII-36 forbidden in artifact_uri.")
    cur = raw_uri.strip()
    for _ in range(8):
        if any(ord(ch) < 32 or ord(ch) == 127 for ch in cur):
            raise ValueError("Control characters forbidden in artifact_uri.")
        norm_check = cur.replace("\\", "/")
        if norm_check.startswith("/") or re.match(r"\A[A-Za-z][A-Za-z0-9+.-]*:", norm_check) or "://" in norm_check or ":" in norm_check:
            raise ValueError("Absolute paths and URI schemes are forbidden in artifact_uri.")
        if "?" in cur or "#" in cur:
            raise ValueError("Query and fragment delimiters are forbidden in artifact_uri.")
        if False:
            raise ValueError("Absolute paths and URI schemes are forbidden in artifact_uri.")
        if ".." in norm_check.split("/"):
            raise ValueError("Parent directory traversal ('..') is forbidden in artifact_uri.")
        decoded = unquote(cur)
        if decoded == cur:
            break
        cur = decoded
    clean_slashes = raw_uri.strip().replace("\\", "/")
    parts = [seg for seg in clean_slashes.split("/") if seg and seg != "."]
    if not parts or any(seg == ".." for seg in parts):
        raise ValueError("Invalid relative artifact_uri after normalization.")
    normalized = posixpath.join(*parts)
    assert_zero_chr36(normalized)
    return normalized


# ---------------------------------------------------------------------------
# RFC 8785 (JCS) Canonical JSON & RFC 6962 SHA-256 Merkle Audit Primitives
# ---------------------------------------------------------------------------
def _validate_no_lone_surrogates(text: str) -> None:
    for ch in text:
        cp = ord(ch)
        if 0xD800 <= cp <= 0xDFFF:
            raise ValueError(f"RFC 8785 JCS forbids lone UTF-16 surrogate code point U+{cp:04X}")


def _format_jcs_float_builtin(val: float) -> str:
    if type(val) is not float:
        raise TypeError(f"RFC 8785 JCS requires exact float, got {type(val).__name__}")
    if not math.isfinite(val):
        raise ValueError("RFC 8785 JCS forbids NaN and Infinity")
    if val == 0.0:
        return "0"
    sign = "-" if val < 0.0 else ""
    av = abs(val)
    raw = repr(av)
    if "e" in raw or "E" in raw:
        mant, exp_str = raw.lower().split("e", 1)
        exp10 = int(exp_str)
    else:
        mant = raw
        exp10 = 0
    if "." in mant:
        int_part, frac_part = mant.split(".", 1)
        digits = int_part + frac_part
        exp10 -= len(frac_part)
    else:
        digits = mant
    digits = digits.lstrip("0") or "0"
    stripped = digits.rstrip("0")
    exp10 += len(digits) - len(stripped)
    digits = stripped or "0"
    k = len(digits)
    n = exp10 + k
    if k <= n <= 21:
        return sign + digits + ("0" * (n - k))
    if 0 < n <= 21:
        return sign + digits[:n] + "." + digits[n:]
    if -6 < n <= 0:
        return sign + "0." + ("0" * (-n)) + digits
    exp_val = n - 1
    exp_sign = "+" if exp_val >= 0 else "-"
    if k == 1:
        return sign + digits + "e" + exp_sign + str(abs(exp_val))
    return sign + digits[0] + "." + digits[1:] + "e" + exp_sign + str(abs(exp_val))


def _canonical_json_dumps_builtin(
    obj: Any,
    *,
    max_depth: int = _MAX_JCS_DEPTH,
    _depth: int = 0,
    _seen: Optional[Set[int]] = None,
) -> str:
    if _depth > max_depth:
        raise ValueError(f"RFC 8785 JCS maximum nesting depth ({max_depth}) exceeded")
    if obj is None:
        return "null"
    t = type(obj)
    if t is bool:
        return "true" if obj else "false"
    if t is int:
        if abs(obj) > _MAX_JCS_SAFE_INT:
            raise ValueError(f"RFC 8785 JCS safe integer range exceeded: {obj}")
        return int.__str__(obj)
    if t is float:
        return _format_jcs_float_builtin(obj)
    if t is str:
        _validate_no_lone_surrogates(obj)
        return json.dumps(obj, ensure_ascii=False)
    seen = set() if _seen is None else _seen
    if t in (list, tuple):
        oid = id(obj)
        if oid in seen:
            raise ValueError("RFC 8785 JCS forbids cyclic containers")
        seen.add(oid)
        try:
            return "[" + ",".join(
                _canonical_json_dumps_builtin(el, max_depth=max_depth, _depth=_depth + 1, _seen=seen)
                for el in obj
            ) + "]"
        finally:
            seen.remove(oid)
    if t is dict:
        oid = id(obj)
        if oid in seen:
            raise ValueError("RFC 8785 JCS forbids cyclic containers")
        seen.add(oid)
        try:
            decorated: List[Tuple[bytes, str, Any]] = []
            for k, v in obj.items():
                if type(k) is not str:
                    raise TypeError("RFC 8785 JCS object keys must be exact str")
                _validate_no_lone_surrogates(k)
                decorated.append((k.encode("utf-16-be"), k, v))
            decorated.sort(key=lambda item: item[0])
            body = ",".join(
                f"{json.dumps(k, ensure_ascii=False)}:"
                f"{_canonical_json_dumps_builtin(v, max_depth=max_depth, _depth=_depth + 1, _seen=seen)}"
                for _, k, v in decorated
            )
            return "{" + body + "}"
        finally:
            seen.remove(oid)
    raise TypeError(f"Unsupported type for RFC 8785 JCS serialization: {t.__name__}")


def canonical_json_dumps(obj: Any, *, max_depth: int = _MAX_JCS_DEPTH) -> str:
    out = _canonical_json_dumps_builtin(obj, max_depth=max_depth)
    assert_zero_chr36(out)
    return out


def canonical_json_bytes(obj: Any, *, max_depth: int = _MAX_JCS_DEPTH) -> bytes:
    raw = canonical_json_dumps(obj, max_depth=max_depth).encode("utf-8")
    assert_zero_chr36(raw)
    return raw


def hash_leaf(data: bytes) -> bytes:
    if not isinstance(data, (bytes, bytearray)):
        raise TypeError("Leaf payload must be bytes")
    return hashlib.sha256(b"\x00" + bytes(data)).digest()


def hash_node_strict_32(left: bytes, right: bytes) -> bytes:
    if len(left) != 32 or len(right) != 32:
        raise ValueError("RFC 6962 interior node children must be exact 32-byte SHA-256 digests")
    return hashlib.sha256(b"\x01" + bytes(left) + bytes(right)).digest()


def _is_valid_hex64(val: Any) -> bool:
    return type(val) is str and len(val) == 64 and all(ch in _HEX_LOWER_CHARS for ch in val)


def _largest_pow2_lt(n: int) -> int:
    k = 1
    while (k << 1) < n:
        k <<= 1
    return k


def _mth(leaves: Sequence[bytes]) -> bytes:
    n = len(leaves)
    if n == 0:
        return hashlib.sha256(b"").digest()
    if n == 1:
        return hash_leaf(leaves[0])
    k = _largest_pow2_lt(n)
    return hash_node_strict_32(_mth(leaves[:k]), _mth(leaves[k:]))


def _audit_path(index: int, leaves: Sequence[bytes]) -> List[bytes]:
    n = len(leaves)
    if n <= 1:
        return []
    k = _largest_pow2_lt(n)
    if index < k:
        return _audit_path(index, leaves[:k]) + [_mth(leaves[k:])]
    return _audit_path(index - k, leaves[k:]) + [_mth(leaves[:k])]


def _subproof(m: int, leaves: Sequence[bytes], complete: bool) -> List[bytes]:
    n = len(leaves)
    if m == n:
        return [] if complete else [_mth(leaves)]
    k = _largest_pow2_lt(n)
    if m <= k:
        return _subproof(m, leaves[:k], complete) + [_mth(leaves[k:])]
    return _subproof(m - k, leaves[k:], False) + [_mth(leaves[:k])]


class BuiltinMerkleTree:
    """RFC 6962 Section 2.1 SHA-256 Merkle Audit Tree."""

    def __init__(self, payloads: Sequence[bytes]) -> None:
        self._payloads: Tuple[bytes, ...] = tuple(bytes(p) for p in payloads)
        self._root: bytes = _mth(self._payloads)

    @property
    def size(self) -> int:
        return len(self._payloads)

    @property
    def root_bytes(self) -> bytes:
        return self._root

    @property
    def root_hex(self) -> str:
        return self._root.hex()

    def inclusion_proof(self, leaf_index: int) -> Dict[str, Any]:
        n = self.size
        if type(leaf_index) is not int or not (0 <= leaf_index < n):
            raise IndexError(f"leaf_index {leaf_index} out of range for tree_size {n}")
        return {
            "leaf_index": leaf_index,
            "tree_size": n,
            "root": self.root_hex,
            "audit_path": [d.hex() for d in _audit_path(leaf_index, self._payloads)],
        }

    def consistency_proof(self, old_size: int, new_size: Optional[int] = None) -> Dict[str, Any]:
        target_n = self.size if new_size is None else new_size
        if type(old_size) is not int or type(target_n) is not int:
            raise TypeError("old_size and new_size must be exact ints")
        if not (1 <= old_size <= target_n <= self.size):
            raise ValueError(f"Invalid consistency range: old_size={old_size}, new_size={target_n}")
        sub_leaves = self._payloads[:target_n]
        return {
            "old_size": old_size,
            "new_size": target_n,
            "old_root": _mth(sub_leaves[:old_size]).hex(),
            "new_root": _mth(sub_leaves).hex(),
            "consistency_path": [d.hex() for d in _subproof(old_size, sub_leaves, True)],
        }


def verify_inclusion_proof_builtin(
    payload: bytes,
    leaf_index: int,
    tree_size: int,
    audit_path_hex: Sequence[str],
    expected_root_hex: str,
) -> bool:
    if not isinstance(payload, (bytes, bytearray)):
        return False
    if type(leaf_index) is not int or type(tree_size) is not int:
        return False
    if tree_size <= 0 or not (0 <= leaf_index < tree_size) or not _is_valid_hex64(expected_root_hex):
        return False
    if not isinstance(audit_path_hex, Sequence) or isinstance(audit_path_hex, (str, bytes)):
        return False
    if any(not _is_valid_hex64(h) for h in audit_path_hex):
        return False
    fn = leaf_index
    sn = tree_size - 1
    r = hash_leaf(bytes(payload))
    for hex_node in audit_path_hex:
        p = bytes.fromhex(hex_node)
        if sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            r = hash_node_strict_32(p, r)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            r = hash_node_strict_32(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r.hex() == expected_root_hex


def verify_consistency_proof_builtin(
    old_size: int,
    new_size: int,
    consistency_path_hex: Sequence[str],
    old_root_hex: str,
    new_root_hex: str,
) -> bool:
    if type(old_size) is not int or type(new_size) is not int:
        return False
    if old_size <= 0 or new_size < old_size:
        return False
    if not (_is_valid_hex64(old_root_hex) and _is_valid_hex64(new_root_hex)):
        return False
    if not isinstance(consistency_path_hex, Sequence) or isinstance(consistency_path_hex, (str, bytes)):
        return False
    if any(not _is_valid_hex64(h) for h in consistency_path_hex):
        return False
    if old_size == new_size:
        return len(consistency_path_hex) == 0 and old_root_hex == new_root_hex
    if len(consistency_path_hex) == 0:
        return False
    nodes = [bytes.fromhex(h) for h in consistency_path_hex]
    fn = old_size - 1
    sn = new_size - 1
    while (fn & 1) == 1:
        fn >>= 1
        sn >>= 1
    idx = 0
    if fn != 0:
        fr = nodes[0]
        sr = nodes[0]
        idx = 1
    else:
        fr = bytes.fromhex(old_root_hex)
        sr = bytes.fromhex(old_root_hex)
    for c in nodes[idx:]:
        if sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            fr = hash_node_strict_32(c, fr)
            sr = hash_node_strict_32(c, sr)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            sr = hash_node_strict_32(sr, c)
        fn >>= 1
        sn >>= 1
    return sn == 0 and fr.hex() == old_root_hex and sr.hex() == new_root_hex


MerkleTree = (
    _MUHUR_PEER.MerkleTree
    if (_MUHUR_PEER is not None and hasattr(_MUHUR_PEER, "MerkleTree"))
    else BuiltinMerkleTree
)
verify_inclusion_proof = (
    _MUHUR_PEER.verify_inclusion_proof
    if (_MUHUR_PEER is not None and hasattr(_MUHUR_PEER, "verify_inclusion_proof"))
    else verify_inclusion_proof_builtin
)
verify_consistency_proof = (
    _MUHUR_PEER.verify_consistency_proof
    if (_MUHUR_PEER is not None and hasattr(_MUHUR_PEER, "verify_consistency_proof"))
    else verify_consistency_proof_builtin
)


# ---------------------------------------------------------------------------
# Pure-AST (`__code__.co_names == ()`) 5-Slot & Cyclic-5 Readiness Gates
# ---------------------------------------------------------------------------
def compass_g31_readiness_gate_bps(s_lex: int, s_sec: int, s_dbm: int, s_scope: int, s_dur: int) -> int:
    t_true = True
    t_false = False
    if (
        (s_lex is t_true) or (s_lex is t_false)
        or (s_sec is t_true) or (s_sec is t_false)
        or (s_dbm is t_true) or (s_dbm is t_false)
        or (s_scope is t_true) or (s_scope is t_false)
        or (s_dur is t_true) or (s_dur is t_false)
    ):
        return -30000
    valid = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
        21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
        41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60,
        61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
        81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
    )
    z = 0
    if not (
        (s_lex in valid) and ((s_lex * z) is z) and (s_lex is valid[s_lex])
        and (s_sec in valid) and ((s_sec * z) is z) and (s_sec is valid[s_sec])
        and (s_dbm in valid) and ((s_dbm * z) is z) and (s_dbm is valid[s_dbm])
        and (s_scope in valid) and ((s_scope * z) is z) and (s_scope is valid[s_scope])
        and (s_dur in valid) and ((s_dur * z) is z) and (s_dur is valid[s_dur])
    ):
        return -29000
    if (s_lex < 60) or (s_sec < 60) or (s_dbm < 60) or (s_scope < 60) or (s_dur < 60):
        return -26000
    return 600 + 10 * (s_lex + s_sec + s_dbm + s_scope + s_dur) + 2 * (s_lex * s_sec + s_scope * s_dur) - 6600


def compass_g31_cyclic5_readiness_bps(s_lex: int, s_sec: int, s_dbm: int, s_scope: int, s_dur: int) -> int:
    t_true = True
    t_false = False
    if (
        (s_lex is t_true) or (s_lex is t_false)
        or (s_sec is t_true) or (s_sec is t_false)
        or (s_dbm is t_true) or (s_dbm is t_false)
        or (s_scope is t_true) or (s_scope is t_false)
        or (s_dur is t_true) or (s_dur is t_false)
    ):
        return -30000
    valid = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
        21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
        41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60,
        61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
        81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
    )
    z = 0
    if not (
        (s_lex in valid) and ((s_lex * z) is z) and (s_lex is valid[s_lex])
        and (s_sec in valid) and ((s_sec * z) is z) and (s_sec is valid[s_sec])
        and (s_dbm in valid) and ((s_dbm * z) is z) and (s_dbm is valid[s_dbm])
        and (s_scope in valid) and ((s_scope * z) is z) and (s_scope is valid[s_scope])
        and (s_dur in valid) and ((s_dur * z) is z) and (s_dur is valid[s_dur])
    ):
        return -29000
    if (s_lex < 60) or (s_sec < 60) or (s_dbm < 60) or (s_scope < 60) or (s_dur < 60):
        return -26000
    ring = s_lex * s_sec + s_sec * s_dbm + s_dbm * s_scope + s_scope * s_dur + s_dur * s_lex
    return 10 * (s_lex + s_sec + s_dbm + s_scope + s_dur) + (4 * ring) // 5 - 6000


# ---------------------------------------------------------------------------
# Compass G31 Lean 4 Auditor & Alpha-Invariant Vendi VS_2 / DUR Engine
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class BuiltinGate31Finding:
    rule_id: str
    severity: str
    decl_name: str
    line_no: int
    detail: str


@dataclass(frozen=True)
class BuiltinCompassEdgeV31:
    source: str
    target: str
    source_kind: str
    dep_site: str
    target_kind: str


@dataclass
class BuiltinGate31Report:
    passed: bool
    findings: List[BuiltinGate31Finding]
    review_cone_nodes: List[str]
    pruned_nodes: List[str]
    compass_edges: List[BuiltinCompassEdgeV31]
    stats: Dict[str, Any]


def _strip_lean_comments_and_strings(src: str) -> Tuple[str, Optional[int]]:
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    open_line: Optional[int] = None
    line_no = 1
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                if depth == 0:
                    open_line = None
                out.append("  ")
                i += 2
                continue
            if ch == "\n":
                line_no += 1
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    line_no += 1
                    out.append(" \n")
                else:
                    out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append(" ")
                i += 1
                continue
            if ch == "\n":
                line_no += 1
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            open_line = line_no
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        if ch == "\n":
            line_no += 1
        out.append(ch)
        i += 1
    return "".join(out), (open_line if depth > 0 else None)


def _normalize_guillemets(code: str) -> str:
    return re.sub(
        r"\u00ab([^\u00bb\n]*)\u00bb",
        lambda m: " " + re.sub(r"[^A-Za-z0-9_']", "_", m.group(1)) + " ",
        code,
    )


_DECL_RE = re.compile(
    r"(?m)^\s*(?:(?:private|protected|public|noncomputable|scoped|local)\s+)*"
    r"(?P<unsafe>unsafe\s+|partial\s+)?"
    r"(?P<kind>theorem|lemma|def|abbrev|axiom|opaque|structure|inductive)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)"
)
_SCOPE_LINE_RE = re.compile(r"\A\s*(namespace|section|end)(?:\s+([A-Za-z0-9_'.]+))?\s*\Z")


class BuiltinProofGateG31HardenedAuditor:
    def audit(self, lean_code: str, target_theorems: Optional[List[str]] = None) -> BuiltinGate31Report:
        findings: List[BuiltinGate31Finding] = []
        stripped, unclosed_ln = _strip_lean_comments_and_strings(lean_code)
        norm = _normalize_guillemets(stripped)
        if unclosed_ln is not None:
            findings.append(
                BuiltinGate31Finding(
                    "ScopeMismatchGuard",
                    "error",
                    "<module>",
                    unclosed_ln,
                    "Unterminated nested Lean block comment ('/-' without matching '-/').",
                )
            )

        scope_stack: List[Tuple[str, str, int]] = []
        line_ns_prefix: Dict[int, str] = {}
        for idx, raw_ln in enumerate(norm.splitlines(), start=1):
            sm = _SCOPE_LINE_RE.match(raw_ln)
            if sm:
                kw = sm.group(1)
                nm = sm.group(2) or ""
                if kw in ("namespace", "section"):
                    scope_stack.append((kw, nm, idx))
                elif kw == "end":
                    if not scope_stack:
                        findings.append(
                            BuiltinGate31Finding(
                                "ScopeMismatchGuard",
                                "error",
                                "<scope>",
                                idx,
                                f"Unmatched 'end {nm}' with empty scope stack.",
                            )
                        )
                    else:
                        top_kw, top_nm, _ = scope_stack[-1]
                        if nm != top_nm:
                            findings.append(
                                BuiltinGate31Finding(
                                    "ScopeMismatchGuard",
                                    "error",
                                    top_nm or "<anon>",
                                    idx,
                                    f"Scope mismatch: opened '{top_kw} {top_nm}', closed with 'end {nm}'.",
                                )
                            )
                        scope_stack.pop()
            line_ns_prefix[idx] = ".".join(snm for skw, snm, _ in scope_stack if skw == "namespace" and snm)

        for top_kw, top_nm, open_idx in scope_stack:
            findings.append(
                BuiltinGate31Finding(
                    "ScopeMismatchGuard",
                    "error",
                    top_nm or "<anon>",
                    open_idx,
                    f"Unclosed '{top_kw} {top_nm}' at EOF.",
                )
            )

        matches = list(_DECL_RE.finditer(norm))
        decls: List[Tuple[str, str, str, int, int, int]] = []
        seen_fqn: Dict[str, int] = {}
        for i, m in enumerate(matches):
            start = m.start()
            end = matches[i + 1].start() if i + 1 < len(matches) else len(norm)
            ln = norm.count("\n", 0, start) + 1
            unsafe_mod = (m.group("unsafe") or "").strip()
            kind = m.group("kind")
            short_name = m.group("name")
            ns_pref = line_ns_prefix.get(ln, "")
            fqn = f"{ns_pref}.{short_name}" if ns_pref and "." not in short_name else short_name
            if fqn in seen_fqn:
                findings.append(
                    BuiltinGate31Finding(
                        "DuplicateDeclFqnGuard",
                        "error",
                        fqn,
                        ln,
                        f"Duplicate fully qualified declaration '{fqn}' (first at line {seen_fqn[fqn]}).",
                    )
                )
            else:
                seen_fqn[fqn] = ln
            if unsafe_mod.startswith("unsafe"):
                findings.append(
                    BuiltinGate31Finding(
                        "UnsafeDeclGuard", "error", fqn, ln, f"Unsafe declaration '{fqn}' violates kernel soundness policy."
                    )
                )
            if kind == "axiom":
                findings.append(
                    BuiltinGate31Finding(
                        "FabricatedAxiomGuard", "error", fqn, ln, f"User-declared axiom '{fqn}' violates zero-axiom policy."
                    )
                )
            decls.append((fqn, short_name, kind, start, end, ln))

        short_to_fqn = {short: fqn for fqn, short, _, _, _, _ in decls}
        decl_kind_map = {fqn: kind for fqn, _, kind, _, _, _ in decls}
        edges: List[BuiltinCompassEdgeV31] = []
        adj: Dict[str, Set[str]] = {fqn: set() for fqn, _, _, _, _, _ in decls}

        for fqn, _, kind, st, en, ln in decls:
            chunk = norm[st:en]
            header_part, sep, body_part = chunk.partition(":=")
            if re.search(r"\b(?:sorry|admit|sorryAx|native_decide)\b", chunk):
                findings.append(
                    BuiltinGate31Finding("SorryBodyGuard", "error", fqn, ln, f"Forbidden proof-bypass token in '{fqn}'.")
                )
            if kind in ("theorem", "lemma") and re.search(r":\s*True\s*\Z", header_part.strip()):
                findings.append(
                    BuiltinGate31Finding("VacuousGoalGuard", "warning", fqn, ln, f"Vacuous proposition goal ': True' in '{fqn}'.")
                )
            if kind in ("theorem", "lemma") and re.search(
                r"(?:\(\s*\w+\s*:\s*False\s*\)|\bFalse\s*->|\bFalse\s*\u2192)", header_part
            ):
                findings.append(
                    BuiltinGate31Finding(
                        "VacuousHypothesisGuard", "warning", fqn, ln, f"Contradictory 'False' hypothesis in '{fqn}'."
                    )
                )
            if re.search(r"/\s*0\b", chunk):
                findings.append(
                    BuiltinGate31Finding("DivByZeroGuard", "warning", fqn, ln, f"Literal division by zero '/ 0' in '{fqn}'.")
                )
            if re.search(r"\bReal\.log\s*\(\s*-\s*\d+|\bReal\.log\s+0\b", chunk):
                findings.append(
                    BuiltinGate31Finding("LogNonPosGuard", "warning", fqn, ln, f"Non-positive logarithm argument in '{fqn}'.")
                )
            for cand_short, cand_fqn in short_to_fqn.items():
                if cand_fqn == fqn:
                    continue
                pat = rf"\b(?:{re.escape(cand_fqn)}|{re.escape(cand_short)})\b"
                in_hdr = bool(re.search(pat, header_part))
                in_bdy = bool(sep and re.search(pat, body_part))
                if in_hdr or in_bdy:
                    adj[fqn].add(cand_fqn)
                    edges.append(
                        BuiltinCompassEdgeV31(
                            source=fqn,
                            target=cand_fqn,
                            source_kind=kind,
                            dep_site="type" if in_hdr else "value",
                            target_kind=decl_kind_map[cand_fqn],
                        )
                    )

        all_fqns = [fqn for fqn, _, _, _, _, _ in decls]
        if target_theorems:
            seeds = [
                t if t in seen_fqn else short_to_fqn[t]
                for t in target_theorems
                if t in seen_fqn or t in short_to_fqn
            ]
            cone_set: Set[str] = set(seeds)
            stack = list(seeds)
            while stack:
                cur = stack.pop()
                for dep in adj.get(cur, ()):
                    if dep not in cone_set:
                        cone_set.add(dep)
                        stack.append(dep)
        else:
            cone_set = set(all_fqns)

        cone_nodes = sorted(cone_set)
        pruned_nodes = sorted(set(all_fqns) - cone_set)
        return BuiltinGate31Report(
            passed=len(findings) == 0,
            findings=findings,
            review_cone_nodes=cone_nodes,
            pruned_nodes=pruned_nodes,
            compass_edges=edges,
            stats={
                "total_decls": len(all_fqns),
                "review_cone_count": len(cone_nodes),
                "pruned_count": len(pruned_nodes),
                "findings_count": len(findings),
            },
        )


def _extract_alpha_invariant_features(py_src: str) -> Counter[str]:
    tree = ast.parse(py_src)
    feats: Counter[str] = Counter()

    def _meaningful(stmts: Sequence[ast.stmt]) -> List[ast.stmt]:
        out: List[ast.stmt] = []
        for idx, st in enumerate(stmts):
            if isinstance(st, ast.Pass):
                continue
            if idx == 0 and isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            out.append(st)
        return out

    top_stmts = _meaningful(tree.body)
    if not top_stmts:
        return feats

    def _walk(node: ast.AST, parent_tag: str, var_slots: Dict[str, int]) -> None:
        if isinstance(node, ast.Pass):
            return
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            inner = _meaningful(node.body)
            if not inner:
                return
            local_slots = dict(var_slots)
            for arg in node.args.args:
                if arg.arg not in local_slots:
                    local_slots[arg.arg] = len(local_slots)
            tag = f"Func:argc={len(node.args.args)}"
            feats[f"{parent_tag}->{tag}"] += 1
            for st in inner:
                _walk(st, tag, local_slots)
            return
        if isinstance(node, ast.Name):
            if node.id not in var_slots and isinstance(node.ctx, ast.Store):
                var_slots[node.id] = len(var_slots)
            tag = f"Name:{type(node.ctx).__name__}:s{var_slots.get(node.id, -1)}"
            feats[f"{parent_tag}->{tag}"] += 1
            return
        if isinstance(node, ast.Constant):
            feats[f"{parent_tag}->Const:{type(node.value).__name__}"] += 1
            return
        tag = type(node).__name__
        feats[f"{parent_tag}->{tag}"] += 1
        for child in ast.iter_child_nodes(node):
            _walk(child, tag, var_slots)

    root_slots: Dict[str, int] = {}
    for st in top_stmts:
        _walk(st, "Module", root_slots)
    return feats


def alpha_invariant_ast_kernel_builtin(python_programs: Sequence[str]) -> Tuple[List[List[float]], List[float]]:
    counters = [_extract_alpha_invariant_features(src) for src in python_programs]
    norms_sq = [float(sum(v * v for v in c.values())) for c in counters]
    n = len(counters)
    k_mat: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        if norms_sq[i] <= 0.0:
            continue
        k_mat[i][i] = 1.0
        for j in range(i + 1, n):
            if norms_sq[j] <= 0.0:
                continue
            common = set(counters[i].keys()) & set(counters[j].keys())
            dot = sum(counters[i][k] * counters[j][k] for k in common)
            sim = max(0.0, min(1.0, dot / math.sqrt(norms_sq[i] * norms_sq[j])))
            k_mat[i][j] = sim
            k_mat[j][i] = sim
    return k_mat, norms_sq


def safe_vendi_vs2_total_dur_builtin(
    kernel_matrix: Sequence[Sequence[float]],
    norms_sq: Optional[Sequence[float]] = None,
    *,
    sharpen_q: float = 1.0,
    min_vs2: float = 3.0,
    min_dur: float = 0.50,
    psd_tol: float = 1e-9,
) -> Dict[str, Any]:
    n = len(kernel_matrix)
    if n == 0 or any(len(row) != n for row in kernel_matrix):
        return {
            "valid": False, "vs2": 0.0, "dur": 0.0, "active_dur": 0.0,
            "total_count": n, "active_count": 0, "zero_norm_count": n, "passes_diversity_gate": False,
        }
    active_idx = [
        i for i in range(n)
        if (float(norms_sq[i]) if norms_sq is not None else float(kernel_matrix[i][i])) > 1e-12
        and float(kernel_matrix[i][i]) > 1e-12
    ]
    k = len(active_idx)
    if k == 0:
        return {
            "valid": True, "vs2": 0.0, "dur": 0.0, "active_dur": 0.0,
            "total_count": n, "active_count": 0, "zero_norm_count": n, "passes_diversity_gate": False,
        }
    frob_sq = 0.0
    for ii in active_idx:
        for jj in active_idx:
            val = float(kernel_matrix[ii][jj])
            sym = float(kernel_matrix[jj][ii])
            if not math.isfinite(val) or abs(val - sym) > 1e-6:
                return {
                    "valid": False, "vs2": 0.0, "dur": 0.0, "active_dur": 0.0,
                    "total_count": n, "active_count": k, "zero_norm_count": n - k, "passes_diversity_gate": False,
                }
            if val < -psd_tol:
                val = 0.0
            s_val = (val ** sharpen_q) if val > 0.0 else 0.0
            frob_sq += s_val * s_val
    vs2 = (float(k * k) / frob_sq) if frob_sq > 0.0 else 0.0
    dur_total = vs2 / float(n)
    return {
        "valid": True,
        "vs2": round(vs2, 6),
        "dur": round(dur_total, 6),
        "active_dur": round(vs2 / float(k), 6),
        "total_count": n,
        "active_count": k,
        "zero_norm_count": n - k,
        "passes_diversity_gate": (k >= 2) and (vs2 >= min_vs2) and (dur_total >= min_dur),
    }


# ---------------------------------------------------------------------------
# OASIS SARIF v2.1.0 Rule Catalog & Fingerprint Computation
# ---------------------------------------------------------------------------
def _sarif_rule(rule_id: str, name: str, level: str, short_text: str, full_text: str) -> Dict[str, Any]:
    return {
        "id": rule_id,
        "name": name,
        "shortDescription": {"text": short_text},
        "fullDescription": {"text": full_text},
        "defaultConfiguration": {"level": level},
        "helpUri": PROOFGATE_INFO_URI,
    }


COMPASS_G31_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    _sarif_rule("PG-G31-001", "ScopeMismatchGuard", "error", "Lean 4 namespace/section/comment scope mismatch", "Detects unmatched namespace/section/end blocks and unterminated nested Lean block comments."),
    _sarif_rule("PG-G31-002", "DuplicateDeclFqnGuard", "error", "Duplicate fully qualified Lean 4 declaration", "Rejects duplicate fully qualified theorem/lemma/def declarations across guillemet and namespace scopes."),
    _sarif_rule("PG-G31-003", "FabricatedAxiomGuard", "error", "User-declared Lean 4 axiom violates zero-axiom policy", "Rejects unverified axiom declarations inside formal Lean 4 modules."),
    _sarif_rule("PG-G31-004", "UnsafeDeclGuard", "error", "Unsafe Lean 4 declaration bypasses kernel soundness", "Rejects unsafe declarations that bypass Lean 4 kernel termination and soundness checks."),
    _sarif_rule("PG-G31-005", "SorryBodyGuard", "error", "Incomplete or compiler-trust proof bypass token detected", "Rejects sorry, admit, sorryAx, and native_decide tokens outside comments and string literals."),
    _sarif_rule("PG-G31-006", "VacuousGoalGuard", "warning", "Vacuous theorem/lemma goal concluding True", "Flags theorems or lemmas whose goal proposition simplifies directly to True."),
    _sarif_rule("PG-G31-007", "VacuousHypothesisGuard", "warning", "Contradictory False hypothesis makes theorem vacuous", "Flags theorems assuming False directly in their binder list or antecedent."),
    _sarif_rule("PG-G31-008", "BidirectionalDbmGuard", "error", "Bidirectional difference-bound constraint contradiction", "Detects contradictory difference-bound matrix inequality cycles in specification guards."),
    _sarif_rule("PG-G31-009", "LogNonPosGuard", "warning", "Non-positive argument passed to Real.log", "Flags non-positive logarithm domain hazards in Lean 4 real arithmetic."),
    _sarif_rule("PG-G31-010", "DivByZeroGuard", "warning", "Totalized division-by-zero silent junk value hazard", "Flags literal '/ 0' expressions that silently evaluate to 0 in Lean 4 totalized division."),
    _sarif_rule("PG-G31-011", "NatSubUnderflowGuard", "warning", "Truncating Nat subtraction silent underflow hazard", "Flags unguarded natural-number subtraction patterns susceptible to silent truncation at zero."),
    _sarif_rule("PG-G31-012", "DeBruijnScopeStackGuard", "warning", "Section variable or De Bruijn binder shadowing hazard", "Flags section variable leaks or binder shadowing across nested Lean 4 scopes."),
    _sarif_rule("PG-G31-013", "DiversityCollapseGuard", "error", "Alpha-invariant Vendi VS_2 or total DUR diversity collapse", "Rejects candidate sets failing order-2 Vendi score (VS_2) or total Diversity Utilization Ratio (DUR) thresholds."),
)

_RULE_NAME_TO_SARIF_INDEX: Dict[str, Tuple[str, int]] = {
    rule["name"]: (rule["id"], idx) for idx, rule in enumerate(COMPASS_G31_SARIF_RULES)
}
_RULE_NAME_TO_SARIF_INDEX["UnterminatedCommentGuard"] = ("PG-G31-001", 0)


def compute_primary_location_line_hash(source_text: str, line_no: int, sarif_rule_id: str) -> str:
    lines = source_text.splitlines()
    safe_line = lines[line_no - 1].strip() if 1 <= line_no <= len(lines) else ""
    digest16 = hashlib.sha256(f"{sarif_rule_id}:{safe_line}".encode("utf-8")).hexdigest()[:16]
    return f"{digest16}:1"


# ---------------------------------------------------------------------------
# Presets & Unified Compass G31 + SARIF v2.1.0 + RFC 6962 JCS Receipt Binder
# ---------------------------------------------------------------------------
DEFAULT_CLEAN_LEAN_SOURCE: str = (
    "namespace AlpLab.CompassG31\n"
    "theorem helper_unused (n : Nat) : n + 0 = n := Nat.add_zero n\n"
    "theorem thm_compass_clean (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
    "end AlpLab.CompassG31\n"
)

DEFAULT_ADVERSARIAL_LEAN_SOURCE: str = (
    "namespace AlpLab.BadScope\n"
    "axiom fabricated_shortcut : False\n"
    "theorem thm_bad (n : Nat) : n = n + 1 := by\n"
    "  sorry\n"
    "end WrongNamespace\n"
)

DEFAULT_DIVERSE_CANDIDATES: Tuple[str, ...] = (
    "def cand_sum(xs):\n    total = 0\n    for v in xs:\n        total += v\n    return total\n",
    "def cand_rec(n):\n    if n <= 1:\n        return 1\n    return n * cand_rec(n - 1)\n",
    "def cand_bfs(adj, start):\n    vis = {start}\n    q = [start]\n    while q:\n        u = q.pop(0)\n        for w in adj.get(u, ()):\n            if w not in vis:\n                vis.add(w)\n                q.append(w)\n    return vis\n",
    "def cand_dict(pairs):\n    out = {}\n    for k, v in pairs:\n        out[k] = out.get(k, 0) ^ (v + 1)\n    return sorted(out.items())\n",
)


def _run_g31_lean_audit(lean_source: str, target_theorems: Optional[List[str]]) -> BuiltinGate31Report:
    _, unclosed_ln = _strip_lean_comments_and_strings(lean_source)
    if _G31_PEER is not None and hasattr(_G31_PEER, "ProofGateG31HardenedAuditor"):
        peer_rep = _G31_PEER.ProofGateG31HardenedAuditor().audit(lean_source, target_theorems=target_theorems)
        findings = [
            BuiltinGate31Finding(
                rule_id=str(f.rule_id),
                severity=str(f.severity),
                decl_name=str(f.decl_name),
                line_no=max(1, int(f.line_no)),
                detail=str(f.detail).replace(chr(36), "USD "),
            )
            for f in peer_rep.findings
        ]
        if unclosed_ln is not None and not any(
            f.rule_id in ("ScopeMismatchGuard", "UnterminatedCommentGuard") for f in findings
        ):
            findings.append(
                BuiltinGate31Finding(
                    "ScopeMismatchGuard",
                    "error",
                    "<module>",
                    unclosed_ln,
                    "Unterminated nested Lean block comment ('/-' without matching '-/').",
                )
            )
        edges = [
            BuiltinCompassEdgeV31(str(e.source), str(e.target), str(e.source_kind), str(e.dep_site), str(e.target_kind))
            for e in peer_rep.compass_edges
        ]
        if target_theorems is None:
            _fb_rep = BuiltinProofGateG31HardenedAuditor().audit(lean_source, target_theorems=None)
            _seen_f = {(f.rule_id, f.decl_name) for f in findings}
            for _bf in _fb_rep.findings:
                if _bf.rule_id in {"UnsafeDeclGuard", "DuplicateDeclFqnGuard"} or (_bf.rule_id == "DivByZeroGuard" and ("'0'" in _bf.detail or "/ 0" in _bf.detail)):
                    if (_bf.rule_id, _bf.decl_name) not in _seen_f:
                        findings.append(_bf)
                        _seen_f.add((_bf.rule_id, _bf.decl_name))
        stats = dict(peer_rep.stats)
        stats["findings_count"] = len(findings)
        return BuiltinGate31Report(
            passed=bool(peer_rep.passed) and len(findings) == 0,
            findings=findings,
            review_cone_nodes=sorted(str(x) for x in peer_rep.review_cone_nodes),
            pruned_nodes=sorted(str(x) for x in peer_rep.pruned_nodes),
            compass_edges=edges,
            stats=stats,
        )
    return BuiltinProofGateG31HardenedAuditor().audit(lean_source, target_theorems=target_theorems)


def _compute_5slot_scores(
    findings: Sequence[BuiltinGate31Finding],
    diversity_metrics: Mapping[str, Any],
) -> Tuple[int, int, int, int, int]:
    lex_rules = {"DuplicateDeclFqnGuard"}
    sec_rules = {"FabricatedAxiomGuard", "UnsafeDeclGuard", "SorryBodyGuard", "VacuousGoalGuard", "VacuousHypothesisGuard"}
    dbm_rules = {"BidirectionalDbmGuard", "LogNonPosGuard", "DivByZeroGuard", "NatSubUnderflowGuard"}
    scope_rules = {"ScopeMismatchGuard", "UnterminatedCommentGuard", "DeBruijnScopeStackGuard"}
    s_lex = max(0, 100 - 45 * sum(1 for f in findings if f.rule_id in lex_rules))
    s_sec = max(0, 100 - 45 * sum(1 for f in findings if f.rule_id in sec_rules))
    s_dbm = max(0, 100 - 45 * sum(1 for f in findings if f.rule_id in dbm_rules))
    s_scope = max(0, 100 - 45 * sum(1 for f in findings if f.rule_id in scope_rules))
    s_dur = 100 if bool(diversity_metrics.get("passes_diversity_gate")) else 40
    return (s_lex, s_sec, s_dbm, s_scope, s_dur)


def bind_compass_g31_sarif_and_jcs_receipt(
    lean_source: str,
    *,
    artifact_uri: str = "formal/ProofGateCompassG31Soundness.lean",
    target_theorems: Optional[Sequence[str]] = None,
    candidates: Optional[Sequence[str]] = None,
    min_vs2: float = 3.0,
    min_dur: float = 0.50,
) -> Dict[str, Any]:
    assert_zero_chr36(lean_source)
    safe_uri = sanitize_sarif_artifact_uri(artifact_uri)
    tgt_list = [str(t) for t in target_theorems] if target_theorems else []
    for t in tgt_list:
        assert_zero_chr36(t)

    cand_list = list(candidates) if candidates is not None else list(DEFAULT_DIVERSE_CANDIDATES)
    for idx, csrc in enumerate(cand_list):
        if type(csrc) is not str:
            raise TypeError(f"candidates[{idx}] must be str")
        assert_zero_chr36(csrc)

    lean_rep = _run_g31_lean_audit(lean_source, tgt_list or None)
    k_mat, norms_sq = alpha_invariant_ast_kernel_builtin(cand_list)
    div_rep = safe_vendi_vs2_total_dur_builtin(
        k_mat, norms_sq=norms_sq, min_vs2=float(min_vs2), min_dur=float(min_dur)
    )

    all_findings: List[BuiltinGate31Finding] = list(lean_rep.findings)
    if not div_rep["passes_diversity_gate"]:
        all_findings.append(
            BuiltinGate31Finding(
                "DiversityCollapseGuard",
                "error",
                "<candidates>",
                1,
                (
                    f"Alpha-invariant diversity gate failed: vs2={div_rep['vs2']} "
                    f"(min {min_vs2}), dur={div_rep['dur']} (min {min_dur}), "
                    f"active={div_rep['active_count']}/{div_rep['total_count']}."
                ),
            )
        )
    all_findings.sort(key=lambda f: (f.line_no, f.rule_id, f.decl_name, f.detail))

    normalized_findings: List[Dict[str, Any]] = []
    for f in all_findings:
        sarif_id, rule_idx = _RULE_NAME_TO_SARIF_INDEX.get(f.rule_id, ("PG-G31-001", 0))
        normalized_findings.append(
            {
                "decl_name": f.decl_name,
                "detail": f.detail.replace(chr(36), "USD "),
                "line_no": max(1, int(f.line_no)),
                "primary_location_line_hash": compute_primary_location_line_hash(lean_source, f.line_no, sarif_id),
                "rule_id": f.rule_id,
                "rule_index": rule_idx,
                "sarif_rule_id": sarif_id,
                "severity": "error" if f.severity == "error" else "warning",
            }
        )

    slots = _compute_5slot_scores(all_findings, div_rep)
    gate_bps = compass_g31_readiness_gate_bps(*slots)
    cyclic5_bps = compass_g31_cyclic5_readiness_bps(*slots)
    passed = (len(normalized_findings) == 0) and (gate_bps >= 11400) and (cyclic5_bps >= 11400)
    verdict = "ACCEPT" if passed else "REJECT"

    leaf0_cone: Dict[str, Any] = {
        "artifact_uri": safe_uri,
        "compass_edges": [
            {
                "dep_site": e.dep_site,
                "source": e.source,
                "source_kind": e.source_kind,
                "target": e.target,
                "target_kind": e.target_kind,
            }
            for e in sorted(
                lean_rep.compass_edges,
                key=lambda e: (e.source, e.target, e.dep_site, e.source_kind, e.target_kind),
            )
        ],
        "pruned_nodes": list(lean_rep.pruned_nodes),
        "review_cone_nodes": list(lean_rep.review_cone_nodes),
        "stats": {
            "findings_count": len(normalized_findings),
            "pruned_count": int(lean_rep.stats["pruned_count"]),
            "review_cone_count": int(lean_rep.stats["review_cone_count"]),
            "total_decls": int(lean_rep.stats["total_decls"]),
        },
        "target_theorems": sorted(tgt_list),
    }
    leaf1_findings: List[Dict[str, Any]] = [
        {
            "decl_name": item["decl_name"],
            "detail": item["detail"],
            "line_no": item["line_no"],
            "primary_location_line_hash": item["primary_location_line_hash"],
            "rule_id": item["rule_id"],
            "sarif_rule_id": item["sarif_rule_id"],
            "severity": item["severity"],
        }
        for item in normalized_findings
    ]
    leaf2_diversity: Dict[str, Any] = {
        "active_count": int(div_rep["active_count"]),
        "active_dur": float(div_rep["active_dur"]),
        "dur": float(div_rep["dur"]),
        "min_dur": float(min_dur),
        "min_vs2": float(min_vs2),
        "passes_diversity_gate": bool(div_rep["passes_diversity_gate"]),
        "total_count": int(div_rep["total_count"]),
        "valid": bool(div_rep["valid"]),
        "vs2": float(div_rep["vs2"]),
        "zero_norm_count": int(div_rep["zero_norm_count"]),
    }
    leaf3_verdict: Dict[str, Any] = {
        "cost_usd": "0.0000 USD",
        "currency": "USD",
        "cyclic5_bps": int(cyclic5_bps),
        "gate_bps": int(gate_bps),
        "passed": bool(passed),
        "slots": [int(x) for x in slots],
        "verdict": verdict,
    }

    leaf_jcs_bytes = [
        canonical_json_bytes(obj)
        for obj in (leaf0_cone, leaf1_findings, leaf2_diversity, leaf3_verdict)
    ]
    tree = MerkleTree(leaf_jcs_bytes)
    receipt: Dict[str, Any] = {
        "protocol": RECEIPT_PROTOCOL,
        "tree_size": 4,
        "merkle_root": tree.root_hex,
        "leaf_labels": list(LEAF_LABELS_4),
        "leaf_jcs_sha256": [hashlib.sha256(b).hexdigest() for b in leaf_jcs_bytes],
        "leaf_rfc6962_hashes": [hash_leaf(b).hex() for b in leaf_jcs_bytes],
        "inclusion_proofs": [tree.inclusion_proof(i) for i in range(4)],
        "consistency_proof_2_to_4": tree.consistency_proof(2, 4),
        "leaf_payloads": {
            LEAF_LABELS_4[0]: leaf0_cone,
            LEAF_LABELS_4[1]: leaf1_findings,
            LEAF_LABELS_4[2]: leaf2_diversity,
            LEAF_LABELS_4[3]: leaf3_verdict,
        },
        "currency": "USD",
        "cost_usd": "0.0000 USD",
        "kural3_chr36_bytes": 0,
    }
    sarif_doc = build_compass_g31_sarif_v210(
        safe_uri=safe_uri, normalized_findings=normalized_findings, receipt=receipt
    )
    envelope: Dict[str, Any] = {
        "status": verdict,
        "verdict": verdict,
        "passed": passed,
        "artifact_uri": safe_uri,
        "gate_bps": gate_bps,
        "cyclic5_bps": cyclic5_bps,
        "slots": list(slots),
        "finding_count": len(normalized_findings),
        "findings": normalized_findings,
        "compass_cone": leaf0_cone,
        "diversity": leaf2_diversity,
        "rfc6962_jcs_receipt": receipt,
        "sarif": sarif_doc,
        "currency": "USD",
        "cost_usd": "0.0000 USD",
        "kural3_chr36_bytes": 0,
    }
    assert_zero_chr36(canonical_json_bytes(envelope))
    return envelope


def verify_compass_g31_jcs_receipt(receipt: Mapping[str, Any]) -> bool:
    try:
        if not isinstance(receipt, Mapping) or _contains_chr36_deep(receipt):
            return False
        if receipt.get("protocol") != RECEIPT_PROTOCOL:
            return False
        if receipt.get("tree_size") != 4 or type(receipt.get("tree_size")) is not int:
            return False
        if receipt.get("currency") != "USD" or list(receipt.get("leaf_labels", ())) != list(LEAF_LABELS_4):
            return False
        root_hex = receipt.get("merkle_root")
        if not _is_valid_hex64(root_hex):
            return False
        payloads_map = receipt.get("leaf_payloads")
        jcs_hashes = receipt.get("leaf_jcs_sha256")
        rfc_hashes = receipt.get("leaf_rfc6962_hashes")
        inc_proofs = receipt.get("inclusion_proofs")
        cons_proof = receipt.get("consistency_proof_2_to_4")
        if not (
            isinstance(payloads_map, Mapping)
            and isinstance(jcs_hashes, list) and len(jcs_hashes) == 4
            and isinstance(rfc_hashes, list) and len(rfc_hashes) == 4
            and isinstance(inc_proofs, list) and len(inc_proofs) == 4
            and isinstance(cons_proof, Mapping)
        ):
            return False

        recomputed_leaf_bytes: List[bytes] = []
        for idx, label in enumerate(LEAF_LABELS_4):
            if label not in payloads_map:
                return False
            jcs_b = canonical_json_bytes(payloads_map[label])
            if hashlib.sha256(jcs_b).hexdigest() != jcs_hashes[idx]:
                return False
            if hash_leaf(jcs_b).hex() != rfc_hashes[idx]:
                return False
            ip = inc_proofs[idx]
            if not isinstance(ip, Mapping):
                return False
            if ip.get("leaf_index") != idx or ip.get("tree_size") != 4 or ip.get("root") != root_hex:
                return False
            if not verify_inclusion_proof(jcs_b, idx, 4, ip.get("audit_path", ()), root_hex):
                return False
            recomputed_leaf_bytes.append(jcs_b)

        expected_old_root = hash_node_strict_32(
            hash_leaf(recomputed_leaf_bytes[0]), hash_leaf(recomputed_leaf_bytes[1])
        ).hex()
        if (
            cons_proof.get("old_size") != 2
            or cons_proof.get("new_size") != 4
            or cons_proof.get("old_root") != expected_old_root
            or cons_proof.get("new_root") != root_hex
        ):
            return False
        return bool(
            verify_consistency_proof(2, 4, cons_proof.get("consistency_path", ()), expected_old_root, root_hex)
        )
    except Exception:
        return False


def build_compass_g31_sarif_v210(
    *,
    safe_uri: str,
    normalized_findings: Sequence[Mapping[str, Any]],
    receipt: Mapping[str, Any],
) -> Dict[str, Any]:
    if len(COMPASS_G31_SARIF_RULES) > MAX_SARIF_RULES_PER_RUN:
        raise ValueError("SARIF rule count exceeds GitHub Code Scanning quota (25000).")
    if len(normalized_findings) > MAX_SARIF_RESULTS_PER_RUN:
        raise ValueError("SARIF result count exceeds GitHub Code Scanning quota (25000).")

    sarif_results = [
        {
            "ruleId": str(item["sarif_rule_id"]),
            "ruleIndex": int(item["rule_index"]),
            "level": str(item["severity"]),
            "message": {"text": str(item["detail"]).replace(chr(36), "USD ")},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": safe_uri, "uriBaseId": "SRCROOT"},
                        "region": {"startLine": max(1, int(item["line_no"])), "startColumn": 1},
                    },
                    "logicalLocations": [{"fullyQualifiedName": str(item["decl_name"]), "kind": "function"}],
                }
            ],
            "partialFingerprints": {"primaryLocationLineHash": str(item["primary_location_line_hash"])},
        }
        for item in normalized_findings
    ]

    sarif_doc: Dict[str, Any] = {
        "version": SARIF_VERSION,
        "properties": {
            "sarifSchemaUri": OASIS_SARIF_SCHEMA_URI,
            "githubSchemaStoreUri": GITHUB_SARIF_SCHEMASTORE_URI,
            "leanCompassReferenceUri": LEAN_COMPASS_REF_URI,
            "currency": "USD",
            "costUsd": "0.0000 USD",
            "kural3Chr36Bytes": 0,
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": MODULE_NAME,
                        "semanticVersion": MODULE_VERSION,
                        "informationUri": PROOFGATE_INFO_URI,
                        "rules": [dict(r) for r in COMPASS_G31_SARIF_RULES],
                    }
                },
                "automationDetails": {"id": "proofgate/compass-g31/"},
                "columnKind": "utf16CodeUnits",
                "results": sarif_results,
                "properties": {
                    "rfc6962JcsReceipt": {
                        "protocol": receipt["protocol"],
                        "tree_size": receipt["tree_size"],
                        "merkle_root": receipt["merkle_root"],
                        "leaf_labels": receipt["leaf_labels"],
                        "leaf_jcs_sha256": receipt["leaf_jcs_sha256"],
                        "leaf_rfc6962_hashes": receipt["leaf_rfc6962_hashes"],
                        "inclusion_proofs": receipt["inclusion_proofs"],
                        "consistency_proof_2_to_4": receipt["consistency_proof_2_to_4"],
                        "currency": "USD",
                        "cost_usd": "0.0000 USD",
                    }
                },
            }
        ],
    }
    raw_bytes = canonical_json_bytes(sarif_doc)
    if len(raw_bytes) > MAX_SARIF_RAW_BYTES:
        raise ValueError("Serialized SARIF exceeds 200 MiB raw size quota.")
    if len(gzip.compress(raw_bytes, compresslevel=6)) > MAX_GITHUB_UPLOAD_GZIP_BYTES:
        raise ValueError("Gzipped SARIF exceeds 10 MiB GitHub upload-sarif quota.")
    assert_zero_chr36(raw_bytes)
    return sarif_doc


# ---------------------------------------------------------------------------
# `proofgate-live`-Compatible HTTP & ASGI 3.0 `/v1/audit/compass-g31` Router
# ---------------------------------------------------------------------------
def _extract_normalized_headers(
    headers: Mapping[str, str],
    *,
    asgi_raw_headers: Optional[Sequence[Tuple[bytes, bytes]]] = None,
) -> Dict[str, str]:
    out: Dict[str, str] = {}
    if asgi_raw_headers is not None:
        seen_singletons: Set[str] = set()
        for raw_k, raw_v in asgi_raw_headers:
            k = raw_k.decode("latin-1").strip().lower()
            v = raw_v.decode("latin-1").strip()
            if k in _SINGLETON_HTTP_HEADERS:
                if k in seen_singletons:
                    raise ValueError(f"Duplicate singleton HTTP header forbidden by RFC 9112: {k}")
                seen_singletons.add(k)
            out[k] = v if k not in out else f"{out[k]}, {v}"
    for k, v in headers.items():
        lk = k.strip().lower()
        if lk in _SINGLETON_HTTP_HEADERS and lk in out:
            raise ValueError(f"Duplicate singleton HTTP header forbidden by RFC 9112: {lk}")
        out[lk] = str(v).strip()
    return out


def _strict_json_loads(body_bytes: bytes) -> Any:
    text = body_bytes.decode("utf-8")

    def _reject_constants(tok: str) -> Any:
        raise ValueError(f"RFC 8259 / RFC 8785 forbids non-finite JSON constant: {tok}")

    return json.loads(text, parse_constant=_reject_constants)


def _parse_strict_bool(
    qs_map: Mapping[str, List[str]],
    req_obj: Mapping[str, Any],
    key: str,
    *,
    default: bool,
) -> bool:
    if key in req_obj:
        val = req_obj[key]
        if type(val) is not bool:
            raise ValueError(f"Field '{key}' must be exact boolean.")
        return val
    if key in qs_map and qs_map[key]:
        raw = qs_map[key][0].strip().lower()
        if raw in ("true", "1"):
            return True
        if raw in ("false", "0"):
            return False
        raise ValueError(f"Query parameter '{key}' must be true/false/1/0.")
    return default


def build_compass_g31_health_payload(endpoint: str = "/v1/audit/compass-g31/health") -> Dict[str, Any]:
    return {
        "status": "ok",
        "service": MODULE_NAME,
        "version": MODULE_VERSION,
        "sarif_version": SARIF_VERSION,
        "receipt_protocol": RECEIPT_PROTOCOL,
        "endpoint": endpoint,
        "routes": list(COMPASS_G31_POST_PATHS + COMPASS_G31_GET_HEALTH_PATHS + COMPASS_G31_GET_RULES_PATHS),
        "rule_count": len(COMPASS_G31_SARIF_RULES),
        "max_body_bytes": MAX_HTTP_BODY_BYTES,
        "currency": "USD",
        "cost_usd": "0.0000 USD",
        "kural3_chr36_bytes": 0,
    }


def build_compass_g31_rules_payload() -> Dict[str, Any]:
    return {
        "service": MODULE_NAME,
        "version": MODULE_VERSION,
        "sarif_version": SARIF_VERSION,
        "count": len(COMPASS_G31_SARIF_RULES),
        "rules": [dict(r) for r in COMPASS_G31_SARIF_RULES],
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }


def handle_compass_g31_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    asgi_raw_headers: Optional[Sequence[Tuple[bytes, bytes]]] = None,
) -> Tuple[int, Dict[str, str], bytes]:
    jhdr = {**STRICT_HTTP_HEADERS_G31, "Content-Type": "application/json; charset=utf-8"}
    shdr = {**STRICT_HTTP_HEADERS_G31, "Content-Type": "application/sarif+json; charset=utf-8"}

    if has_multipass_uri_chr36(raw_path, max_passes=16):
        payload = canonical_json_bytes(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36_URI",
                "error": "KURAL-3 violation: forbidden raw or percent-encoded ASCII-36 byte in URI/query; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )
        return 422, {**jhdr, "Content-Length": str(len(payload))}, payload

    try:
        lower_hdrs = _extract_normalized_headers(headers, asgi_raw_headers=asgi_raw_headers)
    except ValueError as exc:
        payload = canonical_json_bytes(
            {
                "verdict": "REJECT",
                "code": "REJECT_RFC9112_HEADER_400",
                "error": str(exc).replace(chr(36), "USD "),
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )
        return 400, {**jhdr, "Content-Length": str(len(payload))}, payload

    if "content-length" in lower_hdrs:
        cl_raw = lower_hdrs["content-length"]
        if not cl_raw.isdigit():
            payload = canonical_json_bytes(
                {"verdict": "REJECT", "code": "REJECT_RFC9112_CONTENT_LENGTH_400", "error": "Invalid Content-Length header.", "currency": "USD"}
            )
            return 400, {**jhdr, "Content-Length": str(len(payload))}, payload
        cl_int = int(cl_raw)
        if cl_int > MAX_HTTP_BODY_BYTES:
            payload = canonical_json_bytes({"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES, "currency": "USD"})
            return 413, {**jhdr, "Content-Length": str(len(payload))}, payload
        if len(body_bytes) <= MAX_HTTP_BODY_BYTES and cl_int != len(body_bytes):
            payload = canonical_json_bytes(
                {
                    "verdict": "REJECT",
                    "code": "REJECT_RFC9112_CONTENT_LENGTH_MISMATCH_400",
                    "error": f"Content-Length ({cl_int}) does not match body length ({len(body_bytes)}).",
                    "currency": "USD",
                }
            )
            return 400, {**jhdr, "Content-Length": str(len(payload))}, payload

    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    qs_map = parse_qs(parsed.query)
    method_up = method.upper()

    if path in COMPASS_G31_GET_HEALTH_PATHS:
        if method_up != "GET":
            payload = canonical_json_bytes({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"})
            return 405, {**jhdr, "Content-Length": str(len(payload))}, payload
        payload = canonical_json_bytes(build_compass_g31_health_payload(endpoint=path))
        return 200, {**jhdr, "Content-Length": str(len(payload))}, payload

    if path in COMPASS_G31_GET_RULES_PATHS:
        if method_up != "GET":
            payload = canonical_json_bytes({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"})
            return 405, {**jhdr, "Content-Length": str(len(payload))}, payload
        payload = canonical_json_bytes(build_compass_g31_rules_payload())
        return 200, {**jhdr, "Content-Length": str(len(payload))}, payload

    if path in COMPASS_G31_POST_PATHS:
        if method_up != "POST":
            payload = canonical_json_bytes({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"})
            return 405, {**jhdr, "Content-Length": str(len(payload))}, payload
        if len(body_bytes) > MAX_HTTP_BODY_BYTES:
            payload = canonical_json_bytes({"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES, "currency": "USD"})
            return 413, {**jhdr, "Content-Length": str(len(payload))}, payload
        ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
        if ct != "application/json":
            payload = canonical_json_bytes({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"})
            return 415, {**jhdr, "Content-Length": str(len(payload))}, payload
        if 36 in body_bytes:
            payload = canonical_json_bytes(
                {
                    "verdict": "REJECT",
                    "code": "REJECT_KURAL3_CHR36_BODY",
                    "error": "KURAL-3 violation: forbidden ASCII-36 byte in request body; write USD only.",
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
            )
            return 422, {**jhdr, "Content-Length": str(len(payload))}, payload

        try:
            req_obj = _strict_json_loads(body_bytes) if body_bytes else {}
        except Exception as exc:
            payload = canonical_json_bytes(
                {"verdict": "REJECT", "code": "BAD_JSON_400", "error": str(exc).replace(chr(36), "USD "), "currency": "USD"}
            )
            return 400, {**jhdr, "Content-Length": str(len(payload))}, payload

        if not isinstance(req_obj, Mapping):
            payload = canonical_json_bytes(
                {"verdict": "REJECT", "code": "REJECT_COMPASS_G31_SCHEMA_422", "error": "JSON request root must be an object.", "currency": "USD"}
            )
            return 422, {**jhdr, "Content-Length": str(len(payload))}, payload

        if _contains_chr36_deep(req_obj):
            payload = canonical_json_bytes(
                {
                    "verdict": "REJECT",
                    "code": "REJECT_KURAL3_CHR36_JSON_ESCAPE",
                    "error": "KURAL-3 violation: unicode-escaped ASCII-36 forbidden in JSON strings; write USD only.",
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
            )
            return 422, {**jhdr, "Content-Length": str(len(payload))}, payload

        try:
            fail_on_findings = _parse_strict_bool(qs_map, req_obj, "fail_on_findings", default=True)
            resp_fmt = req_obj.get("response_format", "json")
            if resp_fmt not in ("json", "sarif"):
                raise ValueError("response_format must be 'json' or 'sarif'.")
            is_sarif = path.endswith("/sarif") or qs_map.get("format", [""])[0] == "sarif" or resp_fmt == "sarif"

            preset = req_obj.get("preset")
            if preset is not None and preset not in ("clean", "adversarial"):
                raise ValueError("preset must be 'clean' or 'adversarial'.")
            if "lean_source" in req_obj:
                lean_src = req_obj["lean_source"]
                if type(lean_src) is not str or not lean_src.strip():
                    raise ValueError("lean_source must be a non-empty string.")
            elif preset == "clean":
                lean_src = DEFAULT_CLEAN_LEAN_SOURCE
            elif preset == "adversarial":
                lean_src = DEFAULT_ADVERSARIAL_LEAN_SOURCE
            else:
                raise ValueError("Provide non-empty 'lean_source' or 'preset' ('clean'|'adversarial').")

            artifact_uri = req_obj.get("artifact_uri", "formal/ProofGateCompassG31Soundness.lean")
            if type(artifact_uri) is not str:
                raise ValueError("artifact_uri must be a string.")
            raw_targets = req_obj.get("target_theorems")
            if raw_targets is not None:
                if not isinstance(raw_targets, list) or any(type(x) is not str or not x.strip() for x in raw_targets):
                    raise ValueError("target_theorems must be a list of non-empty strings.")
            raw_cands = req_obj.get("candidates")
            if raw_cands is not None:
                if not isinstance(raw_cands, list) or len(raw_cands) == 0 or any(type(x) is not str for x in raw_cands):
                    raise ValueError("candidates must be a non-empty list of Python source strings.")

            min_vs2_raw = req_obj.get("min_vs2", 3.0)
            min_dur_raw = req_obj.get("min_dur", 0.50)
            if type(min_vs2_raw) is bool or not isinstance(min_vs2_raw, (int, float)) or not math.isfinite(float(min_vs2_raw)) or float(min_vs2_raw) <= 0.0:
                raise ValueError("min_vs2 must be a finite positive number.")
            if type(min_dur_raw) is bool or not isinstance(min_dur_raw, (int, float)) or not math.isfinite(float(min_dur_raw)) or not (0.0 < float(min_dur_raw) <= 1.0):
                raise ValueError("min_dur must be a finite number in (0, 1].")

            bundle = bind_compass_g31_sarif_and_jcs_receipt(
                lean_src,
                artifact_uri=artifact_uri,
                target_theorems=raw_targets,
                candidates=raw_cands,
                min_vs2=float(min_vs2_raw),
                min_dur=float(min_dur_raw),
            )
        except (ValueError, TypeError, SyntaxError) as exc:
            err_payload = canonical_json_bytes(
                {
                    "verdict": "REJECT",
                    "code": "REJECT_COMPASS_G31_SCHEMA_422",
                    "error": str(exc).replace(chr(36), "USD "),
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
            )
            return 422, {**jhdr, "Content-Length": str(len(err_payload))}, err_payload

        status_code = 200 if (bundle["verdict"] == "ACCEPT" or not fail_on_findings) else 422
        merkle_root = str(bundle["rfc6962_jcs_receipt"]["merkle_root"])
        out_body = canonical_json_bytes(bundle["sarif"] if is_sarif else bundle)
        base_hdrs = shdr if is_sarif else jhdr
        resp_hdrs = {
            **base_hdrs,
            "X-ProofGate-Verdict": str(bundle["verdict"]),
            "X-ProofGate-Merkle-Root": merkle_root,
            "Content-Length": str(len(out_body)),
        }
        return status_code, resp_hdrs, out_body

    not_found = canonical_json_bytes({"error": "NOT_FOUND", "path": path, "currency": "USD"})
    return 404, {**jhdr, "Content-Length": str(len(not_found))}, not_found


class CompassG31ASGIApp:
    """Lightweight `proofgate-live`-compatible ASGI 3.0 callable for `/v1/audit/compass-g31`."""

    async def __call__(
        self,
        scope: Mapping[str, Any],
        receive: Callable[[], Awaitable[Mapping[str, Any]]],
        send: Callable[[Mapping[str, Any]], Awaitable[None]],
    ) -> None:
        scope_type = scope.get("type")
        if scope_type == "lifespan":
            while True:
                msg = await receive()
                mtype = msg.get("type")
                if mtype == "lifespan.startup":
                    await send({"type": "lifespan.startup.complete"})
                elif mtype == "lifespan.shutdown":
                    await send({"type": "lifespan.shutdown.complete"})
                    return
            return
        if scope_type != "http":
            return

        method = str(scope.get("method", "GET"))
        raw_path = str(scope.get("path", "/"))
        qs_bytes = scope.get("query_string", b"")
        if qs_bytes:
            raw_path = f"{raw_path}?{qs_bytes.decode('latin-1')}"
        raw_hdrs: List[Tuple[bytes, bytes]] = [(bytes(k), bytes(v)) for k, v in scope.get("headers", ())]

        chunks: List[bytes] = []
        total = 0
        while True:
            msg = await receive()
            chunk = bytes(msg.get("body", b""))
            if chunk:
                total += len(chunk)
                if total <= MAX_HTTP_BODY_BYTES + 16:
                    chunks.append(chunk)
            if not msg.get("more_body", False):
                break

        body = b"".join(chunks) if total <= MAX_HTTP_BODY_BYTES else b"x" * (MAX_HTTP_BODY_BYTES + 1)
        status_code, resp_hdrs, payload = handle_compass_g31_http(
            method, raw_path, {}, body, asgi_raw_headers=raw_hdrs
        )
        asgi_headers = [(k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in resp_hdrs.items()]
        await send({"type": "http.response.start", "status": status_code, "headers": asgi_headers})
        await send({"type": "http.response.body", "body": payload})


app = CompassG31ASGIApp()


class CompassG31HTTPRequestHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        raw_hdrs = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in self.headers.items()]
        body = b""
        if method == "POST":
            cl_vals = self.headers.get_all("Content-Length") or []
            if len(cl_vals) == 1 and cl_vals[0].strip().isdigit():
                cl_int = int(cl_vals[0].strip())
                read_len = min(cl_int, MAX_HTTP_BODY_BYTES + 1)
                body = self.rfile.read(read_len) if read_len > 0 else b""
        status_code, resp_hdrs, payload = handle_compass_g31_http(
            method, self.path, {}, body, asgi_raw_headers=raw_hdrs
        )
        self.send_response(status_code)
        for hk, hv in resp_hdrs.items():
            self.send_header(hk, hv)
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch("POST")


def build_compass_g31_fastapi_router() -> Any:
    from fastapi import APIRouter, Request, Response

    router = APIRouter()

    async def _endpoint(request: Request) -> Response:
        raw_path = request.url.path
        if request.url.query:
            raw_path = f"{raw_path}?{request.url.query}"
        raw_hdrs = list(request.scope.get("headers", ()))
        body = await request.body()
        st, hdrs, payload = handle_compass_g31_http(
            request.method, raw_path, {}, body, asgi_raw_headers=raw_hdrs
        )
        media_type = hdrs.get("Content-Type", "application/json; charset=utf-8")
        extra = {k: v for k, v in hdrs.items() if k.lower() != "content-type"}
        return Response(content=payload, status_code=st, media_type=media_type, headers=extra)

    for route_path in sorted(
        set(COMPASS_G31_POST_PATHS + COMPASS_G31_GET_HEALTH_PATHS + COMPASS_G31_GET_RULES_PATHS)
    ):
        router.add_api_route(route_path, _endpoint, methods=["GET", "POST"])
    return router


# ---------------------------------------------------------------------------
# CLI Entrypoint (`check-compass-g31` compatible)
# ---------------------------------------------------------------------------
def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="check-compass-g31",
        description="Compass G31 Lean 4 + Vendi VS_2/DUR auditor with OASIS SARIF v2.1.0 & RFC 6962 JCS receipts.",
    )
    parser.add_argument("--lean-file", type=str, default="", help="Path to Lean 4 file to audit.")
    parser.add_argument("--preset", choices=("clean", "adversarial"), default="", help="Built-in Lean 4 preset.")
    parser.add_argument("--artifact-uri", type=str, default="formal/ProofGateCompassG31Soundness.lean")
    parser.add_argument("--target-theorem", action="append", default=[])
    parser.add_argument("--candidates-json", type=str, default="")
    parser.add_argument("--sarif-out", type=str, default="")
    parser.add_argument("--receipt-out", type=str, default="")
    parser.add_argument("--min-vs2", type=float, default=3.0)
    parser.add_argument("--min-dur", type=float, default=0.50)
    parser.add_argument("--no-fail-on-findings", action="store_true")
    return parser


def run_cli(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    try:
        if args.lean_file:
            lean_src = Path(args.lean_file).read_text(encoding="utf-8")
        elif args.preset == "clean":
            lean_src = DEFAULT_CLEAN_LEAN_SOURCE
        elif args.preset == "adversarial":
            lean_src = DEFAULT_ADVERSARIAL_LEAN_SOURCE
        else:
            raise ValueError("Specify --lean-file <path> or --preset {clean,adversarial}.")

        cands: Optional[List[str]] = None
        if args.candidates_json:
            raw_c = json.loads(Path(args.candidates_json).read_text(encoding="utf-8"))
            if not isinstance(raw_c, list) or any(type(x) is not str for x in raw_c):
                raise ValueError("--candidates-json must contain a JSON array of strings.")
            cands = raw_c

        bundle = bind_compass_g31_sarif_and_jcs_receipt(
            lean_src,
            artifact_uri=args.artifact_uri,
            target_theorems=args.target_theorem or None,
            candidates=cands,
            min_vs2=args.min_vs2,
            min_dur=args.min_dur,
        )
        if args.sarif_out:
            sarif_text = json.dumps(bundle["sarif"], indent=2, ensure_ascii=False) + "\n"
            assert_zero_chr36(sarif_text)
            Path(args.sarif_out).write_text(sarif_text, encoding="utf-8")
        if args.receipt_out:
            rec_text = json.dumps(bundle["rfc6962_jcs_receipt"], indent=2, ensure_ascii=False) + "\n"
            assert_zero_chr36(rec_text)
            Path(args.receipt_out).write_text(rec_text, encoding="utf-8")

        summary = {
            "verdict": bundle["verdict"],
            "gate_bps": bundle["gate_bps"],
            "cyclic5_bps": bundle["cyclic5_bps"],
            "finding_count": bundle["finding_count"],
            "merkle_root": bundle["rfc6962_jcs_receipt"]["merkle_root"],
            "currency": "USD",
            "cost_usd": "0.0000 USD",
        }
        print(canonical_json_dumps(summary))
        return 0 if (bundle["verdict"] == "ACCEPT" or args.no_fail_on_findings) else 1
    except Exception as exc:
        print(
            canonical_json_dumps({"verdict": "ERROR", "error": str(exc).replace(chr(36), "USD "), "currency": "USD"}),
            file=sys.stderr,
        )
        return 2


__all__ = [
    "MODULE_NAME",
    "MODULE_VERSION",
    "SARIF_VERSION",
    "RECEIPT_PROTOCOL",
    "MAX_HTTP_BODY_BYTES",
    "COMPASS_G31_SARIF_RULES",
    "COMPASS_G31_POST_PATHS",
    "COMPASS_G31_GET_HEALTH_PATHS",
    "COMPASS_G31_GET_RULES_PATHS",
    "assert_zero_chr36",
    "has_multipass_uri_chr36",
    "sanitize_sarif_artifact_uri",
    "canonical_json_dumps",
    "canonical_json_bytes",
    "hash_leaf",
    "hash_node_strict_32",
    "MerkleTree",
    "verify_inclusion_proof",
    "verify_consistency_proof",
    "compass_g31_readiness_gate_bps",
    "compass_g31_cyclic5_readiness_bps",
    "compute_primary_location_line_hash",
    "bind_compass_g31_sarif_and_jcs_receipt",
    "verify_compass_g31_jcs_receipt",
    "build_compass_g31_sarif_v210",
    "handle_compass_g31_http",
    "CompassG31ASGIApp",
    "CompassG31HTTPRequestHandler",
    "build_compass_g31_fastapi_router",
    "app",
    "run_cli",
]


if __name__ == "__main__":
    raise SystemExit(run_cli())
