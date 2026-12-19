# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""OP-K4 Hardened Odd-Batch Merkle & Ed25519 Subgroup-R Verifier (V73).

Addresses selmanbey72 kapanis hasadi Madde #4 (id 834e28cdb6a518f3):
  1. Reproduces and closes the legacy odd-batch two-signature s-cancellation
     forgery (missing s_i / full-transcript Fiat-Shamir binding).
  2. Reproduces and closes the paired R_i' = [r_i]B + T_2 torsion cancellation
     attack under odd weights (z_0 + z_1 even => [z_0 + z_1]T_2 = O) via
     fail-closed enforce_subgroup_r=True ([L]R_i == O).
  3. Enforces strict 128-bit weight bounds (1 <= z_i < 2^128) in both batch
     verification and 4-bit windowed Pippenger MSM (zero silent truncation).
  4. Reproduces and closes CVE-2012-2459 odd-batch Merkle leaf duplication
     and unprefixed second-preimage attacks via RFC 6962 domain separation
     (0x00 leaf / 0x01 internal node), strict odd-batch rejection policy,
     and duplicate-leaf rejection.

Zero external dependencies (Python 3.11+ stdlib only).
Zero ast.Assert statements (python3 -O safe). Zero chr(36) characters.
"""

from __future__ import annotations

import hashlib
import secrets
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# RFC 6962 Domain Separation Constants
# ---------------------------------------------------------------------------
LEAF_PREFIX: bytes = b"\x00"
NODE_PREFIX: bytes = b"\x01"
EMPTY_TREE_HASH: bytes = hashlib.sha256(b"").digest()

# ---------------------------------------------------------------------------
# Ed25519 Curve Constants (RFC 8032)
# ---------------------------------------------------------------------------
ED25519_P: int = (1 << 255) - 19
ED25519_L: int = (1 << 252) + 27742317777372353535851937790883648493
ED25519_COFACTOR: int = 8
ED25519_D: int = (-121665 * pow(121666, ED25519_P - 2, ED25519_P)) % ED25519_P
_SQRT_M1: int = pow(2, (ED25519_P - 1) // 4, ED25519_P)
_BY: int = (4 * pow(5, ED25519_P - 2, ED25519_P)) % ED25519_P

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

_TORSION8_SET: frozenset[str] = frozenset(ED25519_TORSION8_HEX)
_SUBGROUP_KEY_CACHE: Dict[bytes, bool] = {}

ExtPoint = Tuple[int, int, int, int]


def _recover_x(y: int, sign: int) -> Optional[int]:
    if y >= ED25519_P:
        return None
    denom = (ED25519_D * y * y + 1) % ED25519_P
    x2 = ((y * y - 1) * pow(denom, ED25519_P - 2, ED25519_P)) % ED25519_P
    if x2 == 0:
        if sign == 1:
            return None
        return 0
    x = pow(x2, (ED25519_P + 3) // 8, ED25519_P)
    if (x * x - x2) % ED25519_P != 0:
        x = (x * _SQRT_M1) % ED25519_P
    if (x * x - x2) % ED25519_P != 0:
        return None
    if (x & 1) != sign:
        x = ED25519_P - x
    return x


_BX_OPT = _recover_x(_BY, 0)
if _BX_OPT is None:
    raise RuntimeError("Failed to initialize Ed25519 base point X coordinate")
_BX: int = _BX_OPT
BASE_POINT: ExtPoint = (_BX, _BY, 1, (_BX * _BY) % ED25519_P)
NEUTRAL_POINT: ExtPoint = (0, 1, 1, 0)


def _point_add(p1: ExtPoint, p2: ExtPoint) -> ExtPoint:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % ED25519_P
    b = ((y1 + x1) * (y2 + x2)) % ED25519_P
    c = (2 * ED25519_D * t1 * t2) % ED25519_P
    d = (2 * z1 * z2) % ED25519_P
    e = (b - a) % ED25519_P
    f = (d - c) % ED25519_P
    g = (d + c) % ED25519_P
    h = (b + a) % ED25519_P
    return ((e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P)


def _point_double(pt: ExtPoint) -> ExtPoint:
    x1, y1, z1, _ = pt
    a = (x1 * x1) % ED25519_P
    b = (y1 * y1) % ED25519_P
    c = (2 * z1 * z1) % ED25519_P
    h = (a + b) % ED25519_P
    xy = (x1 + y1) % ED25519_P
    e = (h - xy * xy) % ED25519_P
    g = (a - b) % ED25519_P
    f = (c + g) % ED25519_P
    return ((e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P)


def _scalar_mult(scalar: int, point: ExtPoint) -> ExtPoint:
    if scalar < 0:
        raise ValueError("Scalar must be non-negative")
    acc = NEUTRAL_POINT
    addend = point
    s = scalar
    while s > 0:
        if s & 1:
            acc = _point_add(acc, addend)
        addend = _point_double(addend)
        s >>= 1
    return acc


def _is_identity(pt: ExtPoint) -> bool:
    x, y, z, _ = pt
    return (x % ED25519_P) == 0 and ((y - z) % ED25519_P) == 0


def _point_equal(p1: ExtPoint, p2: ExtPoint) -> bool:
    x1, y1, z1, _ = p1
    x2, y2, z2, _ = p2
    return ((x1 * z2 - x2 * z1) % ED25519_P == 0) and ((y1 * z2 - y2 * z1) % ED25519_P == 0)


def _encode_point(point: ExtPoint) -> bytes:
    x, y, z, _ = point
    z_inv = pow(z, ED25519_P - 2, ED25519_P)
    ax = (x * z_inv) % ED25519_P
    ay = (y * z_inv) % ED25519_P
    out = bytearray(ay.to_bytes(32, "little"))
    if ax & 1:
        out[31] |= 0x80
    return bytes(out)


def _decode_point_strict(raw: bytes) -> Optional[ExtPoint]:
    if not isinstance(raw, (bytes, bytearray)) or len(raw) != 32:
        return None
    raw_b = bytes(raw)
    sign = raw_b[31] >> 7
    y = int.from_bytes(raw_b, "little") & ((1 << 255) - 1)
    x = _recover_x(y, sign)
    if x is None:
        return None
    if ((-x * x + y * y - 1 - ED25519_D * x * x * y * y) % ED25519_P) != 0:
        return None
    return (x, y, 1, (x * y) % ED25519_P)


def _clamp_scalar(first_32: bytes) -> int:
    arr = bytearray(first_32)
    arr[0] &= 248
    arr[31] &= 127
    arr[31] |= 64
    return int.from_bytes(arr, "little")


def validate_128bit_weight(weight: Any, require_odd: bool = False) -> Tuple[bool, int]:
    """Validate that weight is a strict integer in [1, 2^128 - 1] (and odd if required)."""
    if type(weight) is not int or type(require_odd) is not bool:
        return False, 0
    if weight < WEIGHT_MIN or weight >= WEIGHT_MAX_EXCLUSIVE:
        return False, 0
    if require_odd and (weight & 1) == 0:
        return False, 0
    return True, weight


def pippenger_msm_128(points: Sequence[ExtPoint], scalars128: Sequence[int]) -> ExtPoint:
    """4-bit windowed Pippenger MSM enforcing strict [1, 2^128 - 1] scalar bounds."""
    if len(points) != len(scalars128):
        raise ValueError("points and scalars128 must have equal length")
    if not points:
        return NEUTRAL_POINT
    for idx, sc in enumerate(scalars128):
        ok, _ = validate_128bit_weight(sc, require_odd=False)
        if not ok:
            raise ValueError(
                "Scalar at index " + str(idx) + " violates strict 128-bit bound [1, 2^128 - 1]"
            )
    total = NEUTRAL_POINT
    for win in range(31, -1, -1):
        if win < 31:
            total = _point_double(_point_double(_point_double(_point_double(total))))
        shift = win * 4
        buckets: List[Optional[ExtPoint]] = [None] * 16
        for pt, sc in zip(points, scalars128):
            nib = (sc >> shift) & 0xF
            if nib:
                prev = buckets[nib]
                buckets[nib] = _point_add(prev, pt) if prev is not None else pt
        running = NEUTRAL_POINT
        win_sum = NEUTRAL_POINT
        for b in range(15, 0, -1):
            bpt = buckets[b]
            if bpt is not None:
                running = _point_add(running, bpt)
            win_sum = _point_add(win_sum, running)
        total = _point_add(total, win_sum)
    return total


def verify_prime_subgroup_key(public_key: bytes) -> bool:
    """Certify A in G_L minus {O} via [L]A == O."""
    if not isinstance(public_key, (bytes, bytearray)) or len(public_key) != 32:
        return False
    raw = bytes(public_key)
    cached = _SUBGROUP_KEY_CACHE.get(raw)
    if cached is not None:
        return cached
    pt = _decode_point_strict(raw)
    ok = pt is not None and (not _is_identity(pt)) and _is_identity(_scalar_mult(ED25519_L, pt))
    if len(_SUBGROUP_KEY_CACHE) < 2048:
        _SUBGROUP_KEY_CACHE[raw] = ok
    return ok


def verify_prime_subgroup_r(r_bytes: bytes) -> bool:
    """Certify commitment point R in G_L via [L]R == O (blocks R' = [r]B + T_k)."""
    if not isinstance(r_bytes, (bytes, bytearray)) or len(r_bytes) != 32:
        return False
    pt = _decode_point_strict(bytes(r_bytes))
    if pt is None:
        return False
    return _is_identity(_scalar_mult(ED25519_L, pt))


def ed25519_generate_seed() -> bytes:
    return secrets.token_bytes(32)


def ed25519_public_key(seed: bytes) -> bytes:
    if len(seed) != 32:
        raise ValueError("Ed25519 seed must be exactly 32 bytes")
    digest = hashlib.sha512(seed).digest()
    scalar = _clamp_scalar(digest[:32])
    return _encode_point(_scalar_mult(scalar, BASE_POINT))


def ed25519_sign(seed: bytes, message: bytes) -> bytes:
    if len(seed) != 32:
        raise ValueError("Ed25519 seed must be exactly 32 bytes")
    digest = hashlib.sha512(seed).digest()
    a = _clamp_scalar(digest[:32])
    prefix = digest[32:]
    pub = _encode_point(_scalar_mult(a, BASE_POINT))
    r = int.from_bytes(hashlib.sha512(prefix + message).digest(), "little") % ED25519_L
    r_enc = _encode_point(_scalar_mult(r, BASE_POINT))
    k = int.from_bytes(hashlib.sha512(r_enc + pub + message).digest(), "little") % ED25519_L
    s = (r + k * a) % ED25519_L
    return r_enc + s.to_bytes(32, "little")


def ed25519_verify(
    public_key: bytes,
    message: bytes,
    signature: bytes,
    enforce_subgroup_r: bool = True,
) -> bool:
    """Cofactorless strict Ed25519 verification with [L]A == O and optional [L]R == O."""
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
    r_enc = signature[:32]
    s = int.from_bytes(signature[32:], "little")
    if s >= ED25519_L:
        return False
    if not verify_prime_subgroup_key(public_key):
        return False
    a_pt = _decode_point_strict(public_key)
    r_pt = _decode_point_strict(r_enc)
    if a_pt is None or r_pt is None:
        return False
    if enforce_subgroup_r and not _is_identity(_scalar_mult(ED25519_L, r_pt)):
        return False
    k = int.from_bytes(hashlib.sha512(r_enc + public_key + message).digest(), "little") % ED25519_L
    lhs = _scalar_mult(s, BASE_POINT)
    rhs = _point_add(r_pt, _scalar_mult(k, a_pt))
    return _point_equal(lhs, rhs)


# ---------------------------------------------------------------------------
# Domain-Separated RFC 6962 Merkle Tree & Odd-Batch Policy Gate
# ---------------------------------------------------------------------------
def largest_power_of_two_less_than(n: int) -> int:
    if n < 2:
        raise ValueError("n must be >= 2")
    return 1 << ((n - 1).bit_length() - 1)


def hash_leaf(leaf_payload: bytes) -> bytes:
    """RFC 6962 Section 2.1: SHA-256(0x00 || payload)."""
    return hashlib.sha256(LEAF_PREFIX + leaf_payload).digest()


def hash_children(left: bytes, right: bytes) -> bytes:
    """RFC 6962 Section 2.1: SHA-256(0x01 || left || right)."""
    if len(left) != 32 or len(right) != 32:
        raise ValueError("Child hashes must each be 32 bytes")
    return hashlib.sha256(NODE_PREFIX + left + right).digest()


class RFC6962MerkleTree:
    """Domain-separated RFC 6962 Merkle Tree without odd-leaf duplication."""

    def __init__(self, leaf_payloads: Sequence[bytes]) -> None:
        self._leaf_payloads: List[bytes] = [bytes(p) for p in leaf_payloads]
        self._leaf_hashes: List[bytes] = [hash_leaf(p) for p in self._leaf_payloads]
        self._cache: Dict[Tuple[int, int], bytes] = {}
        self._root: bytes = (
            self._subtree_hash(0, len(self._leaf_hashes)) if self._leaf_hashes else EMPTY_TREE_HASH
        )

    @property
    def size(self) -> int:
        return len(self._leaf_hashes)

    @property
    def root(self) -> bytes:
        return self._root

    @property
    def root_hex(self) -> str:
        return self._root.hex()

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
        digest = hash_children(
            self._subtree_hash(start, start + k),
            self._subtree_hash(start + k, end),
        )
        self._cache[key] = digest
        return digest

    def inclusion_proof(self, leaf_index: int) -> List[bytes]:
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


def verify_inclusion_proof(
    leaf_payload: bytes,
    leaf_index: int,
    tree_size: int,
    proof: Sequence[bytes],
    expected_root: bytes,
) -> bool:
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


@dataclass(frozen=True)
class MerkleBatchResult:
    accepted: bool
    code: str
    reason: str
    leaf_count: int
    computed_root_hex: str


def verify_merkle_batch_strict(
    leaves: Sequence[bytes],
    expected_root: bytes,
    *,
    reject_odd_batch: bool = True,
    reject_duplicate_leaves: bool = True,
) -> MerkleBatchResult:
    """Verify a Merkle batch with RFC 6962 domain separation and odd-batch rejection."""
    if type(reject_odd_batch) is not bool or type(reject_duplicate_leaves) is not bool:
        return MerkleBatchResult(
            False, "INVALID_POLICY_FLAG", "Merkle policy flags must be strict booleans", 0, ""
        )
    if not isinstance(leaves, (list, tuple)):
        return MerkleBatchResult(
            False, "INVALID_LEAVES_TYPE", "Leaves must be a list or tuple of bytes", 0, ""
        )
    n = len(leaves)
    if n == 0:
        return MerkleBatchResult(False, "EMPTY_BATCH_REJECTED", "Batch cannot be empty", 0, "")
    if not isinstance(expected_root, (bytes, bytearray)):
        return MerkleBatchResult(
            False, "INVALID_EXPECTED_ROOT_TYPE", "Expected root must be bytes", n, ""
        )
    if len(expected_root) != 32:
        return MerkleBatchResult(
            False, "INVALID_ROOT_LENGTH", "Expected root must be exactly 32 bytes", n, ""
        )
    if reject_odd_batch and n > 1 and (n % 2 == 1):
        return MerkleBatchResult(
            False,
            "ODD_BATCH_REJECTED",
            "Strict odd-batch policy rejected odd leaf count (n=" + str(n) + ")",
            n,
            "",
        )
    leaf_hashes: List[bytes] = []
    seen: set[bytes] = set()
    for idx, payload in enumerate(leaves):
        if not isinstance(payload, (bytes, bytearray)):
            return MerkleBatchResult(
                False, "INVALID_LEAF_TYPE", "Leaf at index " + str(idx) + " is not bytes", n, ""
            )
        lh = hash_leaf(bytes(payload))
        if reject_duplicate_leaves and lh in seen:
            return MerkleBatchResult(
                False,
                "DUPLICATE_LEAF_REJECTED",
                "Duplicate leaf detected at index " + str(idx) + " (CVE-2012-2459 guard)",
                n,
                "",
            )
        seen.add(lh)
        leaf_hashes.append(lh)
    tree = RFC6962MerkleTree(leaves)
    if tree.root != expected_root:
        return MerkleBatchResult(
            False,
            "MERKLE_ROOT_MISMATCH",
            "Domain-separated RFC 6962 root does not match expected_root",
            n,
            tree.root_hex,
        )
    return MerkleBatchResult(True, "MERKLE_BATCH_VERIFIED", "ok", n, tree.root_hex)


# ---------------------------------------------------------------------------
# Hardened OP-K4 Batch Signature Verifier (V73)
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class BatchVerifyResult:
    accepted: bool
    code: str
    reason: str
    checked_items: int
    enforced_subgroup_r: bool
    enforced_odd_weights: bool
    enforced_128bit_bound: bool


def compute_full_batch_transcript_v73(
    items: Sequence[Tuple[bytes, bytes, bytes]],
    batch_nonce: bytes = b"",
) -> bytes:
    """Full Fiat-Shamir transcript binding every (pub32, R_i, s_i, len(msg_i), msg_i) and nonce."""
    h = hashlib.sha256()
    h.update(b"OP-K4-ODD-BATCH-TRANSCRIPT-V73")
    h.update(len(items).to_bytes(4, "big"))
    h.update(len(batch_nonce).to_bytes(4, "big"))
    h.update(batch_nonce)
    for pub32, msg, sig64 in items:
        h.update(pub32)
        h.update(sig64[:32])
        h.update(sig64[32:])
        h.update(len(msg).to_bytes(4, "big"))
        h.update(msg)
    return h.digest()


def derive_hardened_weight_128(
    transcript_digest: bytes,
    idx: int,
    enforce_odd_weights: bool = True,
) -> int:
    """Derive 128-bit Fiat-Shamir batch weight strictly in [1, 2^128 - 1]."""
    seed = hashlib.sha256(
        b"OP-K4-ODD-BATCH-Z-V73" + transcript_digest + idx.to_bytes(4, "big")
    ).digest()
    z = int.from_bytes(seed[:16], "little")
    if enforce_odd_weights:
        z |= 1
    elif z == 0:
        z = 1
    return z


def verify_subgroup_odd_scalar_batch_hardened(
    items: Sequence[Tuple[bytes, bytes, bytes]],
    *,
    custom_weights: Optional[Sequence[int]] = None,
    enforce_odd_weights: bool = True,
    enforce_subgroup_key: bool = True,
    enforce_subgroup_r: bool = True,
    enforce_128bit_bound: bool = True,
    use_cofactor_8: bool = False,
    batch_nonce: bytes = b"",
) -> BatchVerifyResult:
    """Fail-closed OP-K4 V73 batch Ed25519 verifier.

    Closes:
      - Rogue-batch two-signature s-cancellation (full Fiat-Shamir transcript).
      - Paired T_2 R-cancellation under odd weights (enforce_subgroup_r=True).
      - 128-bit Pippenger silent scalar truncation (strict [1, 2^128 - 1] check).
      - E[8] torsion and A0 + T_k coset-torsion keys ([L]A == O).
    """
    if (
        type(enforce_odd_weights) is not bool
        or type(enforce_subgroup_key) is not bool
        or type(enforce_subgroup_r) is not bool
        or type(enforce_128bit_bound) is not bool
        or type(use_cofactor_8) is not bool
    ):
        return BatchVerifyResult(
            False,
            "INVALID_POLICY_FLAG",
            "Policy flags must be strict booleans",
            0,
            bool(enforce_subgroup_r),
            bool(enforce_odd_weights),
            bool(enforce_128bit_bound),
        )
    if not isinstance(items, (list, tuple)):
        return BatchVerifyResult(
            False,
            "INVALID_ITEMS_TYPE",
            "items must be a list or tuple of (pub32, msg, sig64)",
            0,
            enforce_subgroup_r,
            enforce_odd_weights,
            enforce_128bit_bound,
        )
    if not isinstance(batch_nonce, (bytes, bytearray)):
        return BatchVerifyResult(
            False,
            "INVALID_BATCH_NONCE_TYPE",
            "batch_nonce must be bytes or bytearray",
            0,
            enforce_subgroup_r,
            enforce_odd_weights,
            enforce_128bit_bound,
        )
    if custom_weights is not None and not isinstance(custom_weights, (list, tuple)):
        return BatchVerifyResult(
            False,
            "INVALID_CUSTOM_WEIGHTS_TYPE",
            "custom_weights must be a list or tuple of strict integers",
            0,
            enforce_subgroup_r,
            enforce_odd_weights,
            enforce_128bit_bound,
        )
    n = len(items)
    if n == 0:
        return BatchVerifyResult(
            False,
            "EMPTY_BATCH_REJECTED",
            "Empty signature batch rejected (fail-closed)",
            0,
            enforce_subgroup_r,
            enforce_odd_weights,
            enforce_128bit_bound,
        )
    if custom_weights is not None and len(custom_weights) != n:
        return BatchVerifyResult(
            False,
            "WEIGHT_COUNT_MISMATCH",
            "custom_weights length must equal batch item count",
            0,
            enforce_subgroup_r,
            enforce_odd_weights,
            enforce_128bit_bound,
        )

    parsed: List[Tuple[bytes, bytes, bytes, int, ExtPoint]] = []
    key_acc: Dict[bytes, List[Any]] = {}

    for idx, entry in enumerate(items):
        if not isinstance(entry, (tuple, list)) or len(entry) != 3:
            return BatchVerifyResult(
                False,
                "MALFORMED_ITEM",
                "Batch item " + str(idx) + " must be (pub32, msg, sig64)",
                idx,
                enforce_subgroup_r,
                enforce_odd_weights,
                enforce_128bit_bound,
            )
        pub32, msg, sig64 = entry
        if (
            not isinstance(pub32, (bytes, bytearray))
            or len(pub32) != 32
            or not isinstance(sig64, (bytes, bytearray))
            or len(sig64) != 64
            or not isinstance(msg, (bytes, bytearray))
        ):
            return BatchVerifyResult(
                False,
                "INVALID_ITEM_ENCODING",
                "Invalid pub32/msg/sig64 length or type at index " + str(idx),
                idx,
                enforce_subgroup_r,
                enforce_odd_weights,
                enforce_128bit_bound,
            )
        pub_b = bytes(pub32)
        msg_b = bytes(msg)
        sig_b = bytes(sig64)
        r_bytes = sig_b[:32]
        s_bytes = sig_b[32:]
        s = int.from_bytes(s_bytes, "little")
        if s >= ED25519_L:
            return BatchVerifyResult(
                False,
                "NON_CANONICAL_S",
                "Scalar s >= L at index " + str(idx),
                idx,
                enforce_subgroup_r,
                enforce_odd_weights,
                enforce_128bit_bound,
            )
        r_pt = _decode_point_strict(r_bytes)
        if r_pt is None:
            return BatchVerifyResult(
                False,
                "INVALID_R_POINT",
                "Failed strict decoding of R at index " + str(idx),
                idx,
                enforce_subgroup_r,
                enforce_odd_weights,
                enforce_128bit_bound,
            )
        if enforce_subgroup_r and not _is_identity(_scalar_mult(ED25519_L, r_pt)):
            return BatchVerifyResult(
                False,
                "SUBGROUP_R_REJECTED",
                "Point R failed [L]R == O prime-subgroup check at index " + str(idx),
                idx,
                enforce_subgroup_r,
                enforce_odd_weights,
                enforce_128bit_bound,
            )
        if pub_b not in key_acc:
            if enforce_subgroup_key and not verify_prime_subgroup_key(pub_b):
                return BatchVerifyResult(
                    False,
                    "SUBGROUP_KEY_REJECTED",
                    "Public key failed [L]A == O prime-subgroup check at index " + str(idx),
                    idx,
                    enforce_subgroup_r,
                    enforce_odd_weights,
                    enforce_128bit_bound,
                )
            a_pt = _decode_point_strict(pub_b)
            if a_pt is None:
                return BatchVerifyResult(
                    False,
                    "INVALID_PUBKEY_POINT",
                    "Failed strict decoding of public key at index " + str(idx),
                    idx,
                    enforce_subgroup_r,
                    enforce_odd_weights,
                    enforce_128bit_bound,
                )
            key_acc[pub_b] = [a_pt, 0]
        parsed.append((pub_b, msg_b, r_bytes, s, r_pt))

    norm_items = [(p[0], p[1], p[2] + p[3].to_bytes(32, "little")) for p in parsed]
    transcript_digest = compute_full_batch_transcript_v73(norm_items, batch_nonce=batch_nonce)

    lhs_scalar = 0
    r_pts: List[ExtPoint] = []
    z_list: List[int] = []

    for idx, (pub_b, msg_b, r_bytes, s, r_pt) in enumerate(parsed):
        if custom_weights is not None:
            raw_w = custom_weights[idx]
            if enforce_128bit_bound:
                ok_w, z = validate_128bit_weight(raw_w, require_odd=enforce_odd_weights)
                if not ok_w:
                    return BatchVerifyResult(
                        False,
                        "WEIGHT_OUT_OF_128BIT_BOUND",
                        "Custom weight at index " + str(idx) + " violates [1, 2^128 - 1] / oddness",
                        idx,
                        enforce_subgroup_r,
                        enforce_odd_weights,
                        enforce_128bit_bound,
                    )
            else:
                if type(raw_w) is not int or raw_w <= 0:
                    return BatchVerifyResult(
                        False,
                        "INVALID_WEIGHT",
                        "Custom weight must be positive int at index " + str(idx),
                        idx,
                        enforce_subgroup_r,
                        enforce_odd_weights,
                        enforce_128bit_bound,
                    )
                if enforce_odd_weights and (raw_w & 1) == 0:
                    return BatchVerifyResult(
                        False,
                        "EVEN_WEIGHT_REJECTED",
                        "Custom weight at index " + str(idx) + " must be odd when enforce_odd_weights=True",
                        idx,
                        enforce_subgroup_r,
                        enforce_odd_weights,
                        enforce_128bit_bound,
                    )
                if (raw_w % ED25519_L) == 0:
                    return BatchVerifyResult(
                        False,
                        "WEIGHT_MOD_L_ZERO_REJECTED",
                        "Custom weight at index " + str(idx) + " is congruent to 0 mod L",
                        idx,
                        enforce_subgroup_r,
                        enforce_odd_weights,
                        enforce_128bit_bound,
                    )
                z = raw_w
        else:
            z = derive_hardened_weight_128(
                transcript_digest, idx, enforce_odd_weights=enforce_odd_weights
            )
            if enforce_128bit_bound:
                ok_w, _ = validate_128bit_weight(z, require_odd=enforce_odd_weights)
                if not ok_w:
                    return BatchVerifyResult(
                        False,
                        "WEIGHT_OUT_OF_128BIT_BOUND",
                        "Derived weight violated 128-bit bound at index " + str(idx),
                        idx,
                        enforce_subgroup_r,
                        enforce_odd_weights,
                        enforce_128bit_bound,
                    )
        k = int.from_bytes(hashlib.sha512(r_bytes + pub_b + msg_b).digest(), "little") % ED25519_L
        lhs_scalar = (lhs_scalar + z * s) % ED25519_L
        r_pts.append(r_pt)
        z_list.append(z)
        key_acc[pub_b][1] = (key_acc[pub_b][1] + z * k) % ED25519_L

    if len(r_pts) == 1:
        rhs = _scalar_mult(z_list[0], r_pts[0])
    elif enforce_128bit_bound:
        rhs = pippenger_msm_128(r_pts, z_list)
    else:
        rhs = NEUTRAL_POINT
        for pt, sc in zip(r_pts, z_list):
            rhs = _point_add(rhs, _scalar_mult(sc, pt))

    for a_pt, sc_sum in key_acc.values():
        rhs = _point_add(rhs, _scalar_mult(sc_sum, a_pt))
    lhs = _scalar_mult(lhs_scalar, BASE_POINT)
    if use_cofactor_8:
        lhs = _point_double(_point_double(_point_double(lhs)))
        rhs = _point_double(_point_double(_point_double(rhs)))
    if not _point_equal(lhs, rhs):
        return BatchVerifyResult(
            False,
            "BATCH_EQUATION_FAILED",
            "Aggregated Ed25519 batch equation failed",
            n,
            enforce_subgroup_r,
            enforce_odd_weights,
            enforce_128bit_bound,
        )
    return BatchVerifyResult(
        True,
        "OPK4_BATCH_VERIFIED",
        "ok",
        n,
        enforce_subgroup_r,
        enforce_odd_weights,
        enforce_128bit_bound,
    )


# ---------------------------------------------------------------------------
# Vulnerable Reference Models & Counterexample Builders (Reproducibility)
# ---------------------------------------------------------------------------
def vulnerable_naive_merkle_root(leaves: Sequence[bytes]) -> bytes:
    """CVE-2012-2459 vulnerable Merkle root: duplicates last odd node, no domain prefixes."""
    if not leaves:
        return EMPTY_TREE_HASH
    level = [hashlib.sha256(bytes(x)).digest() for x in leaves]
    while len(level) > 1:
        if len(level) % 2 == 1:
            level.append(level[-1])
        nxt: List[bytes] = []
        for i in range(0, len(level), 2):
            nxt.append(hashlib.sha256(level[i] + level[i + 1]).digest())
        level = nxt
    return level[0]


def vulnerable_legacy_batch_verify(items: Sequence[Tuple[bytes, bytes, bytes]]) -> bool:
    """Legacy V71 batch verifier: z_i ignores s_i and full transcript (vulnerable to s-cancellation)."""
    if not items:
        return True
    lhs_scalar = 0
    rhs = NEUTRAL_POINT
    for idx, (pub32, msg, sig64) in enumerate(items):
        r_bytes = sig64[:32]
        s = int.from_bytes(sig64[32:], "little")
        if s >= ED25519_L or not verify_prime_subgroup_key(pub32):
            return False
        a_pt = _decode_point_strict(pub32)
        r_pt = _decode_point_strict(r_bytes)
        if a_pt is None or r_pt is None:
            return False
        z_seed = hashlib.sha256(
            ("ODD-BATCH-V71-" + str(idx)).encode("ascii") + r_bytes + pub32
        ).digest()
        z = int.from_bytes(z_seed[:16], "little") | 1
        k = int.from_bytes(hashlib.sha512(r_bytes + pub32 + msg).digest(), "little") % ED25519_L
        lhs_scalar = (lhs_scalar + z * s) % ED25519_L
        rhs = _point_add(rhs, _scalar_mult(z, r_pt))
        rhs = _point_add(rhs, _scalar_mult((z * k) % ED25519_L, a_pt))
    return _point_equal(_scalar_mult(lhs_scalar, BASE_POINT), rhs)


def build_s_cancellation_counterexample(
    seed0: bytes, seed1: bytes, msg0: bytes, msg1: bytes
) -> List[Tuple[bytes, bytes, bytes]]:
    """Construct two individually invalid signatures accepted by vulnerable_legacy_batch_verify."""
    pub0 = ed25519_public_key(seed0)
    pub1 = ed25519_public_key(seed1)
    sig0 = ed25519_sign(seed0, msg0)
    sig1 = ed25519_sign(seed1, msg1)
    s0 = int.from_bytes(sig0[32:], "little")
    s1 = int.from_bytes(sig1[32:], "little")
    z0 = int.from_bytes(
        hashlib.sha256(b"ODD-BATCH-V71-0" + sig0[:32] + pub0).digest()[:16], "little"
    ) | 1
    z1 = int.from_bytes(
        hashlib.sha256(b"ODD-BATCH-V71-1" + sig1[:32] + pub1).digest()[:16], "little"
    ) | 1
    forged0 = sig0[:32] + ((s0 + z1) % ED25519_L).to_bytes(32, "little")
    forged1 = sig1[:32] + ((s1 - z0) % ED25519_L).to_bytes(32, "little")
    return [(pub0, msg0, forged0), (pub1, msg1, forged1)]


def build_paired_t2_r_cancellation_counterexample(
    seed: bytes, msg0: bytes, msg1: bytes
) -> List[Tuple[bytes, bytes, bytes]]:
    """Construct two individually invalid R_i'=[r_i]B+T_2 signatures that cancel under odd z_0+z_1."""
    digest = hashlib.sha512(seed).digest()
    a_scalar = _clamp_scalar(digest[:32])
    prefix = digest[32:]
    pub = _encode_point(_scalar_mult(a_scalar, BASE_POINT))
    t2_pt = _decode_point_strict(bytes.fromhex(ED25519_TORSION8_HEX[1]))
    if t2_pt is None:
        raise RuntimeError("Failed to decode T2 torsion point")
    out: List[Tuple[bytes, bytes, bytes]] = []
    for msg in (msg0, msg1):
        r = int.from_bytes(hashlib.sha512(prefix + msg).digest(), "little") % ED25519_L
        r_prime = _encode_point(_point_add(_scalar_mult(r, BASE_POINT), t2_pt))
        k_prime = int.from_bytes(hashlib.sha512(r_prime + pub + msg).digest(), "little") % ED25519_L
        s_prime = (r + k_prime * a_scalar) % ED25519_L
        out.append((pub, msg, r_prime + s_prime.to_bytes(32, "little")))
    return out


def verify_merkle_signed_batch(
    leaves: Sequence[bytes],
    expected_root: bytes,
    signed_items: Sequence[Tuple[bytes, bytes, bytes]],
    *,
    reject_odd_batch: bool = True,
    reject_duplicate_leaves: bool = True,
    enforce_subgroup_r: bool = True,
    enforce_odd_weights: bool = True,
    enforce_128bit_bound: bool = True,
    batch_nonce: bytes = b"",
) -> Tuple[bool, str, MerkleBatchResult, Optional[BatchVerifyResult]]:
    """Unified Verifier-First gate combining RFC 6962 odd-batch Merkle and OP-K4 V73 batch Ed25519."""
    m_res = verify_merkle_batch_strict(
        leaves,
        expected_root,
        reject_odd_batch=reject_odd_batch,
        reject_duplicate_leaves=reject_duplicate_leaves,
    )
    if not m_res.accepted:
        return False, m_res.code, m_res, None
    if not isinstance(signed_items, (list, tuple)):
        return False, "INVALID_SIGNED_ITEMS_TYPE", m_res, None
    if len(signed_items) != len(leaves):
        return False, "MERKLE_SIGNED_COUNT_MISMATCH", m_res, None
    for leaf, item in zip(leaves, signed_items):
        if (
            not isinstance(item, (tuple, list))
            or len(item) != 3
            or not isinstance(item[1], (bytes, bytearray))
            or bytes(item[1]) != bytes(leaf)
        ):
            return False, "MERKLE_LEAF_SIGNATURE_BINDING_MISMATCH", m_res, None
    b_res = verify_subgroup_odd_scalar_batch_hardened(
        signed_items,
        enforce_odd_weights=enforce_odd_weights,
        enforce_subgroup_key=True,
        enforce_subgroup_r=enforce_subgroup_r,
        enforce_128bit_bound=enforce_128bit_bound,
        batch_nonce=batch_nonce,
    )
    if not b_res.accepted:
        return False, b_res.code, m_res, b_res
    return True, "OPK4_MERKLE_SIGNED_BATCH_VERIFIED", m_res, b_res
