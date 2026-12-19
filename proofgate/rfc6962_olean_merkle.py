# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""ProofGate RFC 6962 Lean4 .olean Merkle Tree, RFC 8032 Ed25519, and CHRONO-HYPERMEM Cross-Check.

Zero external dependencies (Python 3.11+ stdlib only).
Implements:
  1. RFC 6962 Section 2.1 Merkle Tree Hash (MTH) with domain separation (0x00 leaf / 0x01 node).
  2. RFC 6962 Section 2.1.1 Inclusion Proof generation and RFC 9162 Section 2.1.3.2 verification.
  3. RFC 6962 Section 2.1.2 Consistency Proof generation and RFC 9162 Section 2.1.4.2 verification.
  4. RFC 8032 Pure-Python Ed25519 signing/verification (interoperable with WebCrypto API Ed25519).
  5. OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71 guard:
     - [L]A == O prime-subgroup key admission (blocks E[8] and A0 + T_k coset-torsion splits).
     - z_i |= 1 odd-scalar 4-bit windowed Pippenger MSM cofactorless batch verification.
     - StreamingDyadicFrontier append-only RFC 6962/9162 dyadic peak automaton.
  6. Lean4 .olean SHA-256 leaf builder and Signed Tree Head (STH) attestation.
  7. CHRONO-HYPERMEM t=0 (generation) vs t=1 (verification) dual-epoch cross-check gate.
"""

from __future__ import annotations

import hashlib
import json
import os
import secrets
import statistics
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# RFC 6962 Domain Separation Constants
# ---------------------------------------------------------------------------
LEAF_PREFIX = b"\x00"
NODE_PREFIX = b"\x01"
EMPTY_TREE_HASH = hashlib.sha256(b"").digest()


def largest_power_of_two_less_than(n: int) -> int:
    """Return largest power of 2 strictly less than n (for n >= 2)."""
    if n < 2:
        raise ValueError("n must be >= 2")
    return 1 << ((n - 1).bit_length() - 1)


def hash_leaf(leaf_payload: bytes) -> bytes:
    """RFC 6962 Section 2.1: MTH({d(0)}) = SHA-256(0x00 || d(0))."""
    return hashlib.sha256(LEAF_PREFIX + leaf_payload).digest()


def hash_children(left: bytes, right: bytes) -> bytes:
    """RFC 6962 Section 2.1: SHA-256(0x01 || left || right)."""
    if len(left) != 32 or len(right) != 32:
        raise ValueError("Child hashes must each be 32 bytes")
    return hashlib.sha256(NODE_PREFIX + left + right).digest()


# ---------------------------------------------------------------------------
# Pure-Python RFC 8032 Ed25519 + OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71
# ---------------------------------------------------------------------------
_P = (1 << 255) - 19
_L = (1 << 252) + 27742317777372353535851937790883648493
_D = (-121665 * pow(121666, _P - 2, _P)) % _P
_SQRT_M1 = pow(2, (_P - 1) // 4, _P)
_BY = (4 * pow(5, _P - 2, _P)) % _P

ED25519_P: int = _P
ED25519_L: int = _L
ED25519_COFACTOR: int = 8
ED25519_L_MOD_8: int = _L % 8
ED25519_L_INV_MOD_8: int = 5
WEIGHT_BITS: int = 128
WEIGHT_MIN: int = 1
WEIGHT_MAX_EXCLUSIVE: int = 1 << WEIGHT_BITS
WEIGHT_MAX_INCLUSIVE: int = WEIGHT_MAX_EXCLUSIVE - 1

ED25519_TORSION8_HEX: Tuple[str, ...] = (
    "0100000000000000000000000000000000000000000000000000000000000000",
    "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
    "0000000000000000000000000000000000000000000000000000000000000000",
    "0000000000000000000000000000000000000000000000000000000000000080",
    "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05",
    "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85",
    "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
    "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa",
)

_SUBGROUP_KEY_CACHE: Dict[bytes, bool] = {}


def _recover_x(y: int, sign: int) -> Optional[int]:
    if y >= _P:
        return None
    x2 = ((y * y - 1) * pow((_D * y * y + 1) % _P, _P - 2, _P)) % _P
    if x2 == 0:
        if sign == 1:
            return None
        return 0
    x = pow(x2, (_P + 3) // 8, _P)
    if (x * x - x2) % _P != 0:
        x = (x * _SQRT_M1) % _P
    if (x * x - x2) % _P != 0:
        return None
    if (x & 1) != sign:
        x = _P - x
    return x


_BX_OPT = _recover_x(_BY, 0)
if _BX_OPT is None:
    raise RuntimeError("Failed to initialize Ed25519 base point X coordinate")
_BX: int = _BX_OPT
_BASE_POINT: Tuple[int, int, int, int] = (_BX, _BY, 1, (_BX * _BY) % _P)
_NEUTRAL_POINT: Tuple[int, int, int, int] = (0, 1, 1, 0)


def _point_add(
    p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]
) -> Tuple[int, int, int, int]:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % _P
    b = ((y1 + x1) * (y2 + x2)) % _P
    c = (2 * _D * t1 * t2) % _P
    d = (2 * z1 * z2) % _P
    e = (b - a) % _P
    f = (d - c) % _P
    g = (d + c) % _P
    h = (b + a) % _P
    return ((e * f) % _P, (g * h) % _P, (f * g) % _P, (e * h) % _P)


def _point_double(pt: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    x1, y1, z1, _ = pt
    a = (x1 * x1) % _P
    b = (y1 * y1) % _P
    c = (2 * z1 * z1) % _P
    h = (a + b) % _P
    xy = (x1 + y1) % _P
    e = (h - xy * xy) % _P
    g = (a - b) % _P
    f = (c + g) % _P
    return ((e * f) % _P, (g * h) % _P, (f * g) % _P, (e * h) % _P)


def _scalar_mult(
    scalar: int, point: Tuple[int, int, int, int]
) -> Tuple[int, int, int, int]:
    acc = _NEUTRAL_POINT
    addend = point
    s = scalar
    while s > 0:
        if s & 1:
            acc = _point_add(acc, addend)
        addend = _point_double(addend)
        s >>= 1
    return acc


def validate_128bit_weight(weight: Any, require_odd: bool = False) -> Tuple[bool, int]:
    """Validate that weight is a strict integer in [1, 2^128 - 1] (and odd if required)."""
    if type(weight) is not int or type(require_odd) is not bool:
        return False, 0
    if weight < WEIGHT_MIN or weight >= WEIGHT_MAX_EXCLUSIVE:
        return False, 0
    if require_odd and (weight & 1) == 0:
        return False, 0
    return True, weight


def pippenger_msm_128(
    points: Sequence[Tuple[int, int, int, int]], scalars128: Sequence[int]
) -> Tuple[int, int, int, int]:
    """4-bit windowed Pippenger MSM enforcing strict [1, 2^128 - 1] scalar bounds."""
    if len(points) != len(scalars128):
        raise ValueError("points and scalars128 must have equal length")
    if not points:
        return _NEUTRAL_POINT
    for idx, sc in enumerate(scalars128):
        ok, _ = validate_128bit_weight(sc, require_odd=False)
        if not ok:
            raise ValueError(
                "Scalar at index " + str(idx) + " violates strict 128-bit bound [1, 2^128 - 1]"
            )
    total = _NEUTRAL_POINT
    for win in range(31, -1, -1):
        if win < 31:
            total = _point_double(_point_double(_point_double(_point_double(total))))
        shift = win * 4
        buckets: List[Optional[Tuple[int, int, int, int]]] = [None] * 16
        for pt, sc in zip(points, scalars128):
            nib = (sc >> shift) & 0xF
            if nib:
                prev = buckets[nib]
                buckets[nib] = _point_add(prev, pt) if prev is not None else pt
        running = _NEUTRAL_POINT
        win_sum = _NEUTRAL_POINT
        for b in range(15, 0, -1):
            bpt = buckets[b]
            if bpt is not None:
                running = _point_add(running, bpt)
            win_sum = _point_add(win_sum, running)
        total = _point_add(total, win_sum)
    return total


def _is_identity(pt: Tuple[int, int, int, int]) -> bool:
    x, y, z, _ = pt
    return (x % _P) == 0 and ((y - z) % _P) == 0


def _point_equal(
    p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]
) -> bool:
    x1, y1, z1, _ = p1
    x2, y2, z2, _ = p2
    return ((x1 * z2 - x2 * z1) % _P == 0) and ((y1 * z2 - y2 * z1) % _P == 0)


def _encode_point(point: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = point
    z_inv = pow(z, _P - 2, _P)
    ax = (x * z_inv) % _P
    ay = (y * z_inv) % _P
    out = bytearray(ay.to_bytes(32, "little"))
    if ax & 1:
        out[31] |= 0x80
    return bytes(out)


def _decode_point(raw: bytes) -> Optional[Tuple[int, int, int, int]]:
    if len(raw) != 32:
        return None
    sign = raw[31] >> 7
    y = int.from_bytes(raw, "little") & ((1 << 255) - 1)
    x = _recover_x(y, sign)
    if x is None:
        return None
    if ((-x * x + y * y - 1 - _D * x * x * y * y) % _P) != 0:
        return None
    return (x, y, 1, (x * y) % _P)


def _decode_point_strict(raw: bytes) -> Optional[Tuple[int, int, int, int]]:
    """Strict RFC 8032 point decoding (y < P, x == 0 => sign == 0)."""
    return _decode_point(raw)


def is_zero_or_identity_pubkey(public_key: bytes) -> bool:
    """Return True if 32-byte key is all-zero or canonical Ed25519 identity point."""
    if len(public_key) != 32:
        return False
    if all(b == 0 for b in public_key):
        return True
    return public_key[0] == 0x01 and all(b == 0 for b in public_key[1:])


def _clamp_scalar(first_32: bytes) -> int:
    arr = bytearray(first_32)
    arr[0] &= 248
    arr[31] &= 127
    arr[31] |= 64
    return int.from_bytes(arr, "little")


def _point_neg(pt: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    """Negate an extended twisted Edwards curve point: -(X:Y:Z:T) = (-X:Y:Z:-T)."""
    x, y, z, t = pt
    return ((-x) % _P, y, z, (-t) % _P)


_TORSION8_INDEX_BY_HEX: Dict[str, int] = {
    h: idx for idx, h in enumerate(ED25519_TORSION8_HEX)
}


def is_torsion8_pubkey(public_key: bytes) -> bool:
    """Return True iff 32-byte key is a canonical encoding of one of the 8 E[8] torsion points."""
    if not isinstance(public_key, (bytes, bytearray)) or len(public_key) != 32:
        return False
    return bytes(public_key).hex() in _TORSION8_INDEX_BY_HEX


def extract_coset_torsion_point(public_key: bytes) -> Optional[bytes]:
    """Extract exact torsion component T_k in E[8] of A = A_0 + T_k via CRT identity T_k = [5]([L]A)."""
    if not isinstance(public_key, (bytes, bytearray)) or len(public_key) != 32:
        return None
    pt = _decode_point_strict(bytes(public_key))
    if pt is None:
        return None
    q_pt = _scalar_mult(_L, pt)
    q4_pt = _point_double(_point_double(q_pt))
    t_pt = _point_add(q4_pt, q_pt)
    t_bytes = _encode_point(t_pt)
    if t_bytes.hex() not in _TORSION8_INDEX_BY_HEX:
        return None
    return t_bytes


def coset_torsion_index(public_key: bytes) -> Optional[int]:
    """Return coset index k in {0..7} (matching ED25519_TORSION8_HEX[k]) for A in G_L + T_k, or None."""
    t_bytes = extract_coset_torsion_point(public_key)
    if t_bytes is None:
        return None
    return _TORSION8_INDEX_BY_HEX.get(t_bytes.hex())


def project_to_prime_subgroup(public_key: bytes) -> Optional[bytes]:
    """Project canonical curve point A = A_0 + T_k onto its unique prime-subgroup component A_0 in G_L."""
    if not isinstance(public_key, (bytes, bytearray)) or len(public_key) != 32:
        return None
    pt = _decode_point_strict(bytes(public_key))
    if pt is None:
        return None
    q_pt = _scalar_mult(_L, pt)
    t_pt = _point_add(_point_double(_point_double(q_pt)), q_pt)
    a0_pt = _point_add(pt, _point_neg(t_pt))
    return _encode_point(a0_pt)


@dataclass(frozen=True)
class CosetDecomposition:
    valid_point: bool
    coset_index: Optional[int]
    torsion_hex: str
    prime_subgroup_hex: str
    is_prime_subgroup: bool
    is_torsion8: bool

    def to_dict(self) -> Dict[str, Any]:
        return {
            "valid_point": self.valid_point,
            "coset_index": self.coset_index,
            "torsion_hex": self.torsion_hex,
            "prime_subgroup_hex": self.prime_subgroup_hex,
            "is_prime_subgroup": self.is_prime_subgroup,
            "is_torsion8": self.is_torsion8,
        }


def decompose_ed25519_coset(public_key: bytes) -> CosetDecomposition:
    """Decompose 32-byte Ed25519 key along E(F_p)[8L] = G_L (+) E[8] via T_k = [5]([L]A)."""
    if not isinstance(public_key, (bytes, bytearray)) or len(public_key) != 32:
        return CosetDecomposition(False, None, "", "", False, False)
    raw = bytes(public_key)
    pt = _decode_point_strict(raw)
    if pt is None:
        return CosetDecomposition(False, None, "", "", False, False)
    q_pt = _scalar_mult(_L, pt)
    t_pt = _point_add(_point_double(_point_double(q_pt)), q_pt)
    t_bytes = _encode_point(t_pt)
    t_hex = t_bytes.hex()
    idx = _TORSION8_INDEX_BY_HEX.get(t_hex)
    if idx is None:
        return CosetDecomposition(False, None, "", "", False, False)
    a0_pt = _point_add(pt, _point_neg(t_pt))
    a0_hex = _encode_point(a0_pt).hex()
    is_torsion = _is_identity(a0_pt)
    is_prime_sub = (idx == 0) and (not is_torsion)
    return CosetDecomposition(
        valid_point=True,
        coset_index=idx,
        torsion_hex=t_hex,
        prime_subgroup_hex=a0_hex,
        is_prime_subgroup=is_prime_sub,
        is_torsion8=is_torsion,
    )


def verify_prime_subgroup_key(public_key: bytes) -> bool:
    """Certify A in G_L minus {O} via [L]A == O: blocks E[8] and A0 + T_k coset-torsion keys."""
    if not isinstance(public_key, (bytes, bytearray)) or len(public_key) != 32:
        return False
    raw = bytes(public_key)
    cached = _SUBGROUP_KEY_CACHE.get(raw)
    if cached is not None:
        return cached
    pt = _decode_point(raw)
    ok = pt is not None and (not _is_identity(pt)) and _is_identity(_scalar_mult(_L, pt))
    if len(_SUBGROUP_KEY_CACHE) < 1024:
        _SUBGROUP_KEY_CACHE[raw] = ok
    return ok


def verify_prime_subgroup_r(r_bytes: bytes) -> bool:
    """Certify commitment point R in G_L via [L]R == O (blocks paired T_2 R-cancellation)."""
    if not isinstance(r_bytes, (bytes, bytearray)) or len(r_bytes) != 32:
        return False
    pt = _decode_point_strict(bytes(r_bytes))
    if pt is None:
        return False
    return _is_identity(_scalar_mult(_L, pt))


def ed25519_generate_seed() -> bytes:
    """Generate a cryptographically random 32-byte Ed25519 private seed."""
    return secrets.token_bytes(32)


def ed25519_public_key(seed: bytes) -> bytes:
    """Derive 32-byte raw Ed25519 public key from 32-byte RFC 8032 seed."""
    if len(seed) != 32:
        raise ValueError("Ed25519 seed must be exactly 32 bytes")
    digest = hashlib.sha512(seed).digest()
    scalar = _clamp_scalar(digest[:32])
    return _encode_point(_scalar_mult(scalar, _BASE_POINT))


def ed25519_sign(seed: bytes, message: bytes) -> bytes:
    """Sign message using RFC 8032 Ed25519 (deterministic 64-byte signature)."""
    if len(seed) != 32:
        raise ValueError("Ed25519 seed must be exactly 32 bytes")
    digest = hashlib.sha512(seed).digest()
    a = _clamp_scalar(digest[:32])
    prefix = digest[32:]
    pub = _encode_point(_scalar_mult(a, _BASE_POINT))
    r = int.from_bytes(hashlib.sha512(prefix + message).digest(), "little") % _L
    r_enc = _encode_point(_scalar_mult(r, _BASE_POINT))
    k = int.from_bytes(hashlib.sha512(r_enc + pub + message).digest(), "little") % _L
    s = (r + k * a) % _L
    return r_enc + s.to_bytes(32, "little")


def ed25519_verify(
    public_key: bytes,
    message: bytes,
    signature: bytes,
    enforce_subgroup_r: bool = True,
) -> bool:
    """Verify RFC 8032 Ed25519 signature with [L]A == O and optional [L]R == O prime-subgroup admission."""
    if type(enforce_subgroup_r) is not bool:
        return False
    if (
        not isinstance(public_key, (bytes, bytearray))
        or not isinstance(message, (bytes, bytearray))
        or not isinstance(signature, (bytes, bytearray))
    ):
        return False
    public_key = bytes(public_key)
    message = bytes(message)
    signature = bytes(signature)
    if len(public_key) != 32 or len(signature) != 64:
        return False
    if is_zero_or_identity_pubkey(public_key):
        return False
    r_enc = signature[:32]
    s = int.from_bytes(signature[32:], "little")
    if s >= _L:
        return False
    if not verify_prime_subgroup_key(public_key):
        return False
    a_pt = _decode_point(public_key)
    r_pt = _decode_point(r_enc)
    if a_pt is None or r_pt is None:
        return False
    if enforce_subgroup_r and not _is_identity(_scalar_mult(_L, r_pt)):
        return False
    k = int.from_bytes(hashlib.sha512(r_enc + public_key + message).digest(), "little") % _L
    lhs = _scalar_mult(s, _BASE_POINT)
    rhs = _point_add(r_pt, _scalar_mult(k, a_pt))
    return _point_equal(lhs, rhs)


def ed25519_verify_strict(public_key: bytes, message: bytes, signature: bytes) -> bool:
    """Strict Ed25519 verify enforcing canonical decoding and prime-order subgroup [L]A == O."""
    return ed25519_verify(public_key, message, signature)


def _normalize_batch_items(
    items: Sequence[Any],
) -> Optional[List[Tuple[bytes, bytes, bytes]]]:
    norm: List[Tuple[bytes, bytes, bytes]] = []
    for item in items:
        if isinstance(item, dict):
            pub32 = item.get("pub32")
            msg = item.get("msg")
            sig64 = item.get("sig64")
        elif isinstance(item, (tuple, list)) and len(item) == 3:
            pub32, msg, sig64 = item
        else:
            return None
        if not isinstance(pub32, (bytes, bytearray)) or len(pub32) != 32:
            return None
        if not isinstance(sig64, (bytes, bytearray)) or len(sig64) != 64:
            return None
        if not isinstance(msg, (bytes, bytearray)):
            return None
        norm.append((bytes(pub32), bytes(msg), bytes(sig64)))
    return norm


def compute_batch_transcript_digest(items: Sequence[Any]) -> bytes:
    """Compute full Fiat-Shamir batch transcript digest binding all (pub32, sig64, len(msg), msg)."""
    norm = _normalize_batch_items(items)
    if norm is None:
        raise ValueError("Invalid batch items for Fiat-Shamir transcript")
    h = hashlib.sha256(b"OP-K4-ODD-BATCH-TRANSCRIPT-V72:" + str(len(norm)).encode("ascii") + b":")
    for pub32, msg, sig64 in norm:
        h.update(pub32)
        h.update(sig64)
        h.update(len(msg).to_bytes(8, "little"))
        h.update(msg)
    return h.digest()


def derive_fiat_shamir_odd_weight(
    transcript_digest: bytes,
    idx: int,
    r_bytes: bytes,
    s_bytes: bytes,
    pub32: bytes,
    msg: bytes,
    enforce_odd_weights: bool = True,
) -> int:
    """Derive 128-bit Fiat-Shamir weight binding transcript_digest, index, R_i, s_i, A_i, and msg_i."""
    msg_digest = hashlib.sha256(msg).digest()
    z_seed = hashlib.sha256(
        ("ODD-BATCH-V71-" + str(idx)).encode("ascii")
        + transcript_digest
        + r_bytes
        + s_bytes
        + pub32
        + msg_digest
    ).digest()
    z = int.from_bytes(z_seed[:16], "little")
    if enforce_odd_weights:
        z |= 1
    elif z == 0:
        z = 1
    return z


def verify_subgroup_odd_scalar_batch(
    items: Sequence[Any],
    custom_weights: Optional[Sequence[int]] = None,
    enforce_odd_weights: bool = True,
    enforce_subgroup_key: bool = True,
    use_cofactor_8: bool = False,
    *,
    use_cofactor8: Optional[bool] = None,
    enforce_subgroup_r: bool = True,
    enforce_128bit_bound: bool = True,
) -> bool:
    """OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71 subgroup-certified cofactorless batch verifier.

    Enforces [L]A == O prime-subgroup admission on all distinct public keys,
    full Fiat-Shamir transcript binding (transcript_digest || R_i || s_i || A_i || SHA256(msg_i)),
    and odd 128-bit batch weights z_i = 2*u_i + 1 with 4-bit windowed Pippenger MSM.
    Accepts items as either (pub32, msg, sig64) tuples or {'pub32', 'msg', 'sig64'} dicts.
    """
    if (
        type(enforce_odd_weights) is not bool
        or type(enforce_subgroup_key) is not bool
        or type(enforce_subgroup_r) is not bool
        or type(enforce_128bit_bound) is not bool
        or type(use_cofactor_8) is not bool
        or (use_cofactor8 is not None and type(use_cofactor8) is not bool)
    ):
        return False
    if use_cofactor8 is not None:
        use_cofactor_8 = use_cofactor8
    if not isinstance(items, (list, tuple)) or not items:
        return False
    if custom_weights is not None and not isinstance(custom_weights, (list, tuple)):
        return False
    norm = _normalize_batch_items(items)
    if norm is None:
        return False
    if custom_weights is not None and len(custom_weights) != len(norm):
        return False
    transcript_digest = compute_batch_transcript_digest(norm)
    lhs_scalar = 0
    r_pts: List[Tuple[int, int, int, int]] = []
    z_list: List[int] = []
    key_acc: Dict[bytes, List[Any]] = {}

    for idx, (pub32, msg, sig64) in enumerate(norm):
        r_bytes = sig64[:32]
        s_bytes = sig64[32:]
        s = int.from_bytes(s_bytes, "little")
        if s >= _L:
            return False
        r_pt = _decode_point(r_bytes)
        if r_pt is None:
            return False
        if enforce_subgroup_r and not _is_identity(_scalar_mult(_L, r_pt)):
            return False
        entry = key_acc.get(pub32)
        if entry is None:
            if enforce_subgroup_key and not verify_prime_subgroup_key(pub32):
                return False
            a_pt = _decode_point(pub32)
            if a_pt is None:
                return False
            entry = [a_pt, 0]
            key_acc[pub32] = entry
        k = int.from_bytes(hashlib.sha512(r_bytes + pub32 + msg).digest(), "little") % _L
        if custom_weights is not None:
            raw_w = custom_weights[idx]
            if enforce_128bit_bound:
                ok_w, z = validate_128bit_weight(raw_w, require_odd=enforce_odd_weights)
                if not ok_w:
                    return False
            else:
                if type(raw_w) is not int or raw_w <= 0:
                    return False
                if enforce_odd_weights and (raw_w & 1) == 0:
                    return False
                if (raw_w % _L) == 0:
                    return False
                z = raw_w
        else:
            z = derive_fiat_shamir_odd_weight(
                transcript_digest,
                idx,
                r_bytes,
                s_bytes,
                pub32,
                msg,
                enforce_odd_weights=enforce_odd_weights,
            )
            if enforce_128bit_bound:
                ok_z, z = validate_128bit_weight(z, require_odd=enforce_odd_weights)
                if not ok_z:
                    return False
        lhs_scalar = (lhs_scalar + z * s) % _L
        r_pts.append(r_pt)
        z_list.append(z)
        entry[1] = (entry[1] + z * k) % _L

    if len(r_pts) == 1:
        rhs = _scalar_mult(z_list[0], r_pts[0])
    elif enforce_128bit_bound:
        rhs = pippenger_msm_128(r_pts, z_list)
    else:
        rhs = _NEUTRAL_POINT
        for pt, sc in zip(r_pts, z_list):
            rhs = _point_add(rhs, _scalar_mult(sc, pt))
    for a_pt, sc_sum in key_acc.values():
        rhs = _point_add(rhs, _scalar_mult(sc_sum, a_pt))
    lhs = _scalar_mult(lhs_scalar, _BASE_POINT)
    if use_cofactor_8:
        lhs = _point_double(_point_double(_point_double(lhs)))
        rhs = _point_double(_point_double(_point_double(rhs)))
    return _point_equal(lhs, rhs)


# ---------------------------------------------------------------------------
# Streaming Dyadic-Peak RFC 6962 / RFC 9162 Automaton
# ---------------------------------------------------------------------------
class StreamingDyadicFrontier:
    """Append-only RFC 6962/9162 dyadic peak automaton emitting exact roots in popcount(t-1) hashes."""

    def __init__(self) -> None:
        self.peaks: List[Tuple[int, bytes]] = []
        self.size: int = 0
        self.permanent_hashes: int = 0
        self.ephemeral_fold_hashes: int = 0

    def append_leaf_hash(self, leaf_hash32: bytes) -> Tuple[bytes, int, int]:
        if len(leaf_hash32) != 32:
            raise ValueError("leaf_hash32 must be 32 bytes")
        carry = leaf_hash32
        span = 1
        perm_step = 0
        while self.peaks and self.peaks[-1][0] == span:
            _, left_hash = self.peaks.pop()
            carry = hash_children(left_hash, carry)
            span <<= 1
            perm_step += 1
        self.peaks.append((span, carry))
        self.size += 1
        self.permanent_hashes += perm_step

        acc = self.peaks[-1][1]
        ephem_step = 0
        for idx in range(len(self.peaks) - 2, -1, -1):
            acc = hash_children(self.peaks[idx][1], acc)
            ephem_step += 1
        self.ephemeral_fold_hashes += ephem_step
        return acc, perm_step, ephem_step

    def append_leaf_payload(self, leaf_payload: bytes) -> Tuple[bytes, int, int]:
        return self.append_leaf_hash(hash_leaf(leaf_payload))

    @property
    def root(self) -> bytes:
        if not self.peaks:
            return EMPTY_TREE_HASH
        acc = self.peaks[-1][1]
        for idx in range(len(self.peaks) - 2, -1, -1):
            acc = hash_children(self.peaks[idx][1], acc)
        return acc

    @property
    def root_hex(self) -> str:
        return self.root.hex()


# ---------------------------------------------------------------------------
# Lean4 .olean Theorem Leaf & RFC 6962 Merkle Tree
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class OleanTheoremArtifact:
    theorem_id: str
    olean_path: str
    olean_sha256: str
    lean_version: str = "4.36.0"

    def leaf_payload(self) -> bytes:
        """Raw 32-byte SHA-256 digest of the .olean file used as RFC 6962 leaf d(i)."""
        raw = bytes.fromhex(self.olean_sha256)
        if len(raw) != 32:
            raise ValueError("olean_sha256 must decode to 32 bytes")
        return raw

    def leaf_hash(self) -> bytes:
        return hash_leaf(self.leaf_payload())


def hash_olean_file(file_path: str | Path, theorem_id: Optional[str] = None) -> OleanTheoremArtifact:
    """Read a real Lean4 .olean file from disk and return its SHA-256 leaf record."""
    p = Path(file_path)
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    tid = theorem_id or p.stem
    return OleanTheoremArtifact(
        theorem_id=tid,
        olean_path=str(p),
        olean_sha256=h.hexdigest(),
    )


class RFC6962MerkleTree:
    """Memoized RFC 6962 Merkle Tree supporting O(log n) inclusion and consistency proofs."""

    def __init__(self, leaf_payloads: Sequence[bytes]) -> None:
        self._leaf_payloads: List[bytes] = list(leaf_payloads)
        self._leaf_hashes: List[bytes] = [hash_leaf(p) for p in self._leaf_payloads]
        self._cache: Dict[Tuple[int, int], bytes] = {}
        if self._leaf_hashes:
            self._root = self._subtree_hash(0, len(self._leaf_hashes))
        else:
            self._root = EMPTY_TREE_HASH

    @classmethod
    def from_olean_artifacts(cls, artifacts: Sequence[OleanTheoremArtifact]) -> "RFC6962MerkleTree":
        return cls([a.leaf_payload() for a in artifacts])

    @property
    def size(self) -> int:
        return len(self._leaf_hashes)

    @property
    def root(self) -> bytes:
        return self._root

    @property
    def root_hex(self) -> str:
        return self._root.hex()

    def leaf_hash(self, index: int) -> bytes:
        return self._leaf_hashes[index]

    def _subtree_hash(self, start: int, end: int) -> bytes:
        count = end - start
        if count == 0:
            return EMPTY_TREE_HASH
        if count == 1:
            return self._leaf_hashes[start]
        key = (start, end)
        cached = self._cache.get(key)
        if cached is not None:
            return cached
        k = largest_power_of_two_less_than(count)
        left = self._subtree_hash(start, start + k)
        right = self._subtree_hash(start + k, end)
        digest = hash_children(left, right)
        self._cache[key] = digest
        return digest

    def inclusion_proof(self, leaf_index: int) -> List[bytes]:
        """RFC 6962 Section 2.1.1 PATH(m, D[n])."""
        n = self.size
        if leaf_index < 0 or leaf_index >= n:
            raise IndexError("leaf_index out of range")
        return self._path(leaf_index, 0, n)

    def _path(self, m: int, start: int, end: int) -> List[bytes]:
        count = end - start
        if count == 1:
            return []
        k = largest_power_of_two_less_than(count)
        if m < k:
            return self._path(m, start, start + k) + [self._subtree_hash(start + k, end)]
        return self._path(m - k, start + k, end) + [self._subtree_hash(start, start + k)]

    def consistency_proof(self, first_size: int) -> List[bytes]:
        """RFC 6962 Section 2.1.2 PROOF(m, D[n]) for 0 < m <= n."""
        n = self.size
        if first_size <= 0 or first_size > n:
            raise ValueError("first_size must satisfy 0 < first_size <= tree.size")
        if first_size == n:
            return []
        return self._subproof(first_size, 0, n, True)

    def _subproof(self, m: int, start: int, end: int, is_complete: bool) -> List[bytes]:
        count = end - start
        if m == count:
            if is_complete:
                return []
            return [self._subtree_hash(start, end)]
        k = largest_power_of_two_less_than(count)
        if m <= k:
            return self._subproof(m, start, start + k, is_complete) + [
                self._subtree_hash(start + k, end)
            ]
        return self._subproof(m - k, start + k, end, False) + [
            self._subtree_hash(start, start + k)
        ]


def verify_inclusion_proof(
    leaf_payload: bytes,
    leaf_index: int,
    tree_size: int,
    proof: Sequence[bytes],
    expected_root: bytes,
) -> bool:
    """RFC 6962 / RFC 9162 Section 2.1.3.2 stateless inclusion proof verification."""
    if tree_size <= 0 or leaf_index < 0 or leaf_index >= tree_size:
        return False
    if len(expected_root) != 32:
        return False
    fn = leaf_index
    sn = tree_size - 1
    r = hash_leaf(leaf_payload)
    for p in proof:
        if len(p) != 32 or sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            r = hash_children(p, r)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            r = hash_children(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == expected_root


def verify_consistency_proof(
    first_size: int,
    second_size: int,
    first_root: bytes,
    second_root: bytes,
    proof: Sequence[bytes],
) -> bool:
    """RFC 6962 / RFC 9162 Section 2.1.4.2 stateless consistency proof verification."""
    if first_size <= 0 or second_size <= 0 or first_size > second_size:
        return False
    if len(first_root) != 32 or len(second_root) != 32:
        return False
    if first_size == second_size:
        return len(proof) == 0 and first_root == second_root
    if len(proof) == 0:
        return False

    fn = first_size - 1
    sn = second_size - 1
    while (fn & 1) == 1:
        fn >>= 1
        sn >>= 1

    if (first_size & (first_size - 1)) == 0:
        fr = first_root
        sr = first_root
        remaining = proof
    else:
        if len(proof[0]) != 32:
            return False
        fr = proof[0]
        sr = proof[0]
        remaining = proof[1:]

    for c in remaining:
        if len(c) != 32 or sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            fr = hash_children(c, fr)
            sr = hash_children(c, sr)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            sr = hash_children(sr, c)
        fn >>= 1
        sn >>= 1

    return sn == 0 and fr == first_root and sr == second_root


# ---------------------------------------------------------------------------
# Signed Tree Head (STH) & CHRONO-HYPERMEM t=0 / t=1 Cross-Check
# ---------------------------------------------------------------------------
def canonical_sth_message(
    epoch_label: str,
    tree_size: int,
    tx_time_ms: int,
    valid_time_ms: int,
    root_hash_hex: str,
    anchor_t0_root_hex: Optional[str] = None,
) -> bytes:
    """Deterministic UTF-8 canonical JSON payload signed with Ed25519."""
    payload = {
        "anchor_t0_root_hex": anchor_t0_root_hex or "",
        "epoch_label": epoch_label,
        "root_hash_hex": root_hash_hex,
        "schema": "proofgate.rfc6962.sth.v1",
        "tree_size": tree_size,
        "tx_time_ms": tx_time_ms,
        "valid_time_ms": valid_time_ms,
    }
    return json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")


@dataclass(frozen=True)
class SignedTreeHead:
    epoch_label: str
    tree_size: int
    tx_time_ms: int
    valid_time_ms: int
    root_hash_hex: str
    public_key_hex: str
    signature_hex: str
    anchor_t0_root_hex: str = ""

    def message_bytes(self) -> bytes:
        return canonical_sth_message(
            epoch_label=self.epoch_label,
            tree_size=self.tree_size,
            tx_time_ms=self.tx_time_ms,
            valid_time_ms=self.valid_time_ms,
            root_hash_hex=self.root_hash_hex,
            anchor_t0_root_hex=self.anchor_t0_root_hex,
        )

    def verify_signature(self) -> bool:
        try:
            pub = bytes.fromhex(self.public_key_hex)
            sig = bytes.fromhex(self.signature_hex)
        except (ValueError, TypeError):
            return False
        return ed25519_verify(pub, self.message_bytes(), sig)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "epoch_label": self.epoch_label,
            "tree_size": self.tree_size,
            "tx_time_ms": self.tx_time_ms,
            "valid_time_ms": self.valid_time_ms,
            "root_hash_hex": self.root_hash_hex,
            "public_key_hex": self.public_key_hex,
            "signature_hex": self.signature_hex,
            "anchor_t0_root_hex": self.anchor_t0_root_hex,
        }


def sign_tree_head(
    seed: bytes,
    tree: RFC6962MerkleTree,
    epoch_label: str,
    tx_time_ms: int,
    valid_time_ms: int,
    anchor_t0_root_hex: str = "",
) -> SignedTreeHead:
    pub = ed25519_public_key(seed)
    msg = canonical_sth_message(
        epoch_label=epoch_label,
        tree_size=tree.size,
        tx_time_ms=tx_time_ms,
        valid_time_ms=valid_time_ms,
        root_hash_hex=tree.root_hex,
        anchor_t0_root_hex=anchor_t0_root_hex,
    )
    sig = ed25519_sign(seed, msg)
    return SignedTreeHead(
        epoch_label=epoch_label,
        tree_size=tree.size,
        tx_time_ms=tx_time_ms,
        valid_time_ms=valid_time_ms,
        root_hash_hex=tree.root_hex,
        public_key_hex=pub.hex(),
        signature_hex=sig.hex(),
        anchor_t0_root_hex=anchor_t0_root_hex,
    )


def verify_sth_batch(sths: Sequence[SignedTreeHead]) -> bool:
    """Batch-verify a sequence of SignedTreeHead records via OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71."""
    if not isinstance(sths, (list, tuple)) or not sths:
        return False
    items: List[Tuple[bytes, bytes, bytes]] = []
    for sth in sths:
        if not isinstance(sth, SignedTreeHead):
            return False
        try:
            pub = bytes.fromhex(sth.public_key_hex)
            sig = bytes.fromhex(sth.signature_hex)
        except (ValueError, TypeError):
            return False
        items.append((pub, sth.message_bytes(), sig))
    return verify_subgroup_odd_scalar_batch(items)


@dataclass(frozen=True)
class ChronoCrossCheckResult:
    accepted: bool
    code: str
    reason: str
    checks: Dict[str, bool]


def verify_chrono_hypermem_cross_check(
    sth_t0: SignedTreeHead,
    sth_t1: SignedTreeHead,
    pinned_t0_root_hex: str,
    consistency_proof_hex: Sequence[str],
    spot_checks: Optional[Sequence[Tuple[bytes, int, Sequence[bytes], Sequence[bytes]]]] = None,
) -> ChronoCrossCheckResult:
    """Cross-check CHRONO-HYPERMEM t=0 (generation) and t=1 (verification) Merkle roots.

    Enforces Okafor SoK properties (Transparency, Validity, Separation) and
    OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71 prime-subgroup admission fail-closed:
      - pinned_t0_root_hex matches sth_t0 (blocks backdating / split-view equivocation)
      - tx_time_ms and tree_size are strictly/weakly monotonic
      - distinct Ed25519 keys for t=0 prover and t=1 verifier (Separation)
      - both Ed25519 public keys pass [L]A == O prime-subgroup admission
      - both Ed25519 STH signatures are cryptographically valid (Validity)
      - sth_t1 explicitly anchors sth_t0.root_hash_hex
      - RFC 6962 consistency proof proves t=0 is an immutable prefix of t=1 (Transparency)
      - optional per-theorem dual-epoch inclusion proofs verify against BOTH R_0 and R_1
    """
    try:
        t0_pub_ok = verify_prime_subgroup_key(bytes.fromhex(sth_t0.public_key_hex))
        t1_pub_ok = verify_prime_subgroup_key(bytes.fromhex(sth_t1.public_key_hex))
    except ValueError:
        t0_pub_ok = False
        t1_pub_ok = False

    checks: Dict[str, bool] = {
        "ledger_anchor_match": sth_t0.root_hash_hex == pinned_t0_root_hex,
        "t1_anchors_t0_root": sth_t1.anchor_t0_root_hex == sth_t0.root_hash_hex,
        "monotonic_tx_time": sth_t1.tx_time_ms > sth_t0.tx_time_ms,
        "monotonic_tree_size": sth_t1.tree_size >= sth_t0.tree_size and sth_t0.tree_size > 0,
        "separation_distinct_keys": sth_t0.public_key_hex != sth_t1.public_key_hex,
        "subgroup_keys_valid": t0_pub_ok and t1_pub_ok,
        "sig_t0_valid": sth_t0.verify_signature() if t0_pub_ok else False,
        "sig_t1_valid": sth_t1.verify_signature() if t1_pub_ok else False,
        "consistency_proof_valid": False,
        "spot_checks_valid": True,
    }

    if not checks["ledger_anchor_match"]:
        return ChronoCrossCheckResult(
            False,
            "LEDGER_ANCHOR_EQUIVOCATION",
            "t=0 STH root diverges from pinned CHRONO-HYPERMEM immutable ledger anchor",
            checks,
        )
    if not checks["monotonic_tx_time"] or not checks["monotonic_tree_size"]:
        return ChronoCrossCheckResult(
            False,
            "MONOTONICITY_VIOLATION",
            "Bitemporal tx_time_ms must strictly increase and tree_size must not shrink",
            checks,
        )
    if not checks["separation_distinct_keys"]:
        return ChronoCrossCheckResult(
            False,
            "SEPARATION_KEY_COLLISION",
            "Okafor Separation violated: t=0 prover and t=1 verifier share the same Ed25519 key",
            checks,
        )
    if not checks["subgroup_keys_valid"]:
        return ChronoCrossCheckResult(
            False,
            "SUBGROUP_KEY_REJECTED",
            "Ed25519 public key failed [L]A == O prime-subgroup admission (torsion/coset key)",
            checks,
        )
    if not checks["sig_t0_valid"] or not checks["sig_t1_valid"]:
        return ChronoCrossCheckResult(
            False,
            "INVALID_ED25519_SIGNATURE",
            "Ed25519 STH signature verification failed",
            checks,
        )
    if not checks["t1_anchors_t0_root"]:
        return ChronoCrossCheckResult(
            False,
            "MISSING_T0_CHAIN_ANCHOR",
            "t=1 STH does not commit to t=0 Merkle root hash",
            checks,
        )

    proof_bytes = [bytes.fromhex(h) for h in consistency_proof_hex]
    if sth_t0.tree_size == sth_t1.tree_size:
        same_ok = (len(proof_bytes) == 0) and (sth_t0.root_hash_hex == sth_t1.root_hash_hex)
        checks["consistency_proof_valid"] = same_ok
        if not same_ok:
            return ChronoCrossCheckResult(
                False,
                "ROOT_MISMATCH_SAME_SIZE",
                "Retroactive tampering detected: equal tree_size at t=0 and t=1 has different Merkle roots",
                checks,
            )
    else:
        cons_ok = verify_consistency_proof(
            first_size=sth_t0.tree_size,
            second_size=sth_t1.tree_size,
            first_root=bytes.fromhex(sth_t0.root_hash_hex),
            second_root=bytes.fromhex(sth_t1.root_hash_hex),
            proof=proof_bytes,
        )
        checks["consistency_proof_valid"] = cons_ok
        if not cons_ok:
            return ChronoCrossCheckResult(
                False,
                "CONSISTENCY_PROOF_FAILED",
                "Retroactive history rewrite detected: RFC 6962 consistency proof failed between t=0 and t=1",
                checks,
            )

    if spot_checks:
        r0 = bytes.fromhex(sth_t0.root_hash_hex)
        r1 = bytes.fromhex(sth_t1.root_hash_hex)
        for payload, idx, proof_t0, proof_t1 in spot_checks:
            ok0 = verify_inclusion_proof(payload, idx, sth_t0.tree_size, proof_t0, r0)
            ok1 = verify_inclusion_proof(payload, idx, sth_t1.tree_size, proof_t1, r1)
            if not (ok0 and ok1):
                checks["spot_checks_valid"] = False
                return ChronoCrossCheckResult(
                    False,
                    "SPOT_CHECK_INCLUSION_FAILED",
                    "Per-theorem dual-epoch inclusion verification failed",
                    checks,
                )

    return ChronoCrossCheckResult(
        True,
        "CHRONO_CROSS_CHECK_PASS",
        "t=0 and t=1 Merkle roots, Ed25519 STHs, prime-subgroup keys, and RFC 6962 consistency verified",
        checks,
    )


# ---------------------------------------------------------------------------
# Deterministic 1000-Theorem .olean Benchmark Helper
# ---------------------------------------------------------------------------
def generate_synthetic_olean_artifacts(count: int = 1000) -> List[OleanTheoremArtifact]:
    """Generate deterministic Lean4 .olean-framed payloads and their SHA-256 digests."""
    artifacts: List[OleanTheoremArtifact] = []
    for i in range(count):
        body = (
            b"olean\x00\x04\x24\x00"
            + f"ProofGate.Benchmark.Thm_{i:04d}|trust=0|sorry=0|axioms=none".encode("utf-8")
        )
        digest = hashlib.sha256(body).hexdigest()
        artifacts.append(
            OleanTheoremArtifact(
                theorem_id=f"ProofGate.Benchmark.Thm_{i:04d}",
                olean_path=f".lake/build/lib/ProofGate/Benchmark/Thm_{i:04d}.olean",
                olean_sha256=digest,
            )
        )
    return artifacts


def run_1000_theorem_benchmark(count: int = 1000) -> Dict[str, Any]:
    """Build RFC 6962 Merkle tree for N theorems, generate/verify all N inclusion proofs, and time Ed25519 STH."""
    artifacts = generate_synthetic_olean_artifacts(count)
    payloads = [a.leaf_payload() for a in artifacts]

    t_build_0 = time.perf_counter()
    tree = RFC6962MerkleTree(payloads)
    build_ms = (time.perf_counter() - t_build_0) * 1000.0

    frontier = StreamingDyadicFrontier()
    for payload in payloads:
        frontier.append_leaf_payload(payload)
    stream_root_matches = frontier.root == tree.root

    proofs: List[List[bytes]] = []
    gen_times_us: List[float] = []
    for i in range(count):
        t0 = time.perf_counter()
        p = tree.inclusion_proof(i)
        gen_times_us.append((time.perf_counter() - t0) * 1e6)
        proofs.append(p)

    verify_times_us: List[float] = []
    all_verified = True
    for i in range(count):
        t0 = time.perf_counter()
        ok = verify_inclusion_proof(payloads[i], i, count, proofs[i], tree.root)
        verify_times_us.append((time.perf_counter() - t0) * 1e6)
        if not ok:
            all_verified = False

    proof_lengths = [len(p) for p in proofs]
    sorted_ver = sorted(verify_times_us)
    p95_ver = sorted_ver[int(0.95 * (count - 1))]
    p99_ver = sorted_ver[int(0.99 * (count - 1))]

    seed = hashlib.sha256(b"proofgate-d0d919-benchmark-seed-t0").digest()
    t_sign_0 = time.perf_counter()
    sth = sign_tree_head(
        seed=seed,
        tree=tree,
        epoch_label="t0_generation",
        tx_time_ms=1795970400000,
        valid_time_ms=1795970400000,
    )
    ed25519_sign_ms = (time.perf_counter() - t_sign_0) * 1000.0

    t_ver_0 = time.perf_counter()
    sth_ok = sth.verify_signature()
    ed25519_verify_ms = (time.perf_counter() - t_ver_0) * 1000.0

    return {
        "theorem_count": count,
        "root_hash_hex": tree.root_hex,
        "streaming_frontier_root_match": stream_root_matches,
        "streaming_permanent_hashes": frontier.permanent_hashes,
        "streaming_ephemeral_fold_hashes": frontier.ephemeral_fold_hashes,
        "all_inclusion_proofs_verified": all_verified,
        "sth_ed25519_verified": sth_ok,
        "tree_build_ms": round(build_ms, 3),
        "proof_hash_count_min": min(proof_lengths),
        "proof_hash_count_max": max(proof_lengths),
        "proof_hash_count_mean": round(statistics.mean(proof_lengths), 4),
        "proof_raw_bytes_max": max(proof_lengths) * 32,
        "proof_raw_bytes_mean": round(statistics.mean(proof_lengths) * 32, 2),
        "proof_gen_total_ms": round(sum(gen_times_us) / 1000.0, 3),
        "proof_gen_mean_us": round(statistics.mean(gen_times_us), 3),
        "proof_verify_total_ms": round(sum(verify_times_us) / 1000.0, 3),
        "proof_verify_mean_us": round(statistics.mean(verify_times_us), 3),
        "proof_verify_median_us": round(statistics.median(verify_times_us), 3),
        "proof_verify_p95_us": round(p95_ver, 3),
        "proof_verify_p99_us": round(p99_ver, 3),
        "ed25519_python_sign_ms": round(ed25519_sign_ms, 3),
        "ed25519_python_verify_ms": round(ed25519_verify_ms, 3),
        "sth_sample": sth.to_dict(),
        "sample_leaf_0": {
            "theorem_id": artifacts[0].theorem_id,
            "olean_sha256": artifacts[0].olean_sha256,
            "proof_hex": [h.hex() for h in proofs[0]],
        },
    }


if __name__ == "__main__":
    res = run_1000_theorem_benchmark(1000)
    print(json.dumps(res, indent=2))
