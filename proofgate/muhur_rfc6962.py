"""RFC 6962 domain-separated SHA-256 Merkle tree and strict RFC 8785 JSON canonicalizer (Core v2.0 Trilogy-5 Hardened)."""
from __future__ import annotations

import hashlib
import json
import math
from typing import Any, Dict, List, Sequence, Set, Tuple

EMPTY_TREE_ROOT_HEX: str = hashlib.sha256(b"").hexdigest()
_HEX_LOWER_CHARS = frozenset("0123456789abcdef")
_MAX_JCS_DEPTH: int = 128
_MAX_JCS_SAFE_INT: int = 9007199254740991


def _format_jcs_float(val: float) -> str:
    """Serialize an IEEE-754 float strictly per RFC 8785 Section 3.2.2.3 (ECMAScript)."""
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


def _canonical_json_dumps_inner(obj: Any, depth: int, max_depth: int, seen: Set[int]) -> str:
    if depth > max_depth:
        raise ValueError(f"RFC 8785 JCS maximum nesting depth ({max_depth}) exceeded")
    if obj is None:
        return "null"
    if type(obj) is bool:
        return "true" if obj else "false"
    if type(obj) is int:
        if abs(obj) > _MAX_JCS_SAFE_INT:
            raise ValueError("RFC 8785 JCS integer exceeds IEEE-754 binary64 safe range [-2^53+1, 2^53-1]")
        return int.__str__(obj)
    if type(obj) is float:
        return _format_jcs_float(obj)
    if type(obj) is str:
        if any(0xD800 <= ord(ch) <= 0xDFFF for ch in obj):
            raise ValueError("RFC 8785 JCS forbids lone UTF-16 surrogates")
        obj.encode("utf-8")
        return json.dumps(obj, ensure_ascii=False)
    if type(obj) is list or type(obj) is tuple:
        oid = id(obj)
        if oid in seen:
            raise ValueError("RFC 8785 JCS forbids cyclic container references")
        seen.add(oid)
        try:
            return "[" + ",".join(_canonical_json_dumps_inner(item, depth + 1, max_depth, seen) for item in obj) + "]"
        finally:
            seen.discard(oid)
    if type(obj) is dict:
        oid = id(obj)
        if oid in seen:
            raise ValueError("RFC 8785 JCS forbids cyclic container references")
        seen.add(oid)
        try:
            entries: List[Tuple[bytes, str, Any]] = []
            for key, val in obj.items():
                if type(key) is not str:
                    raise TypeError(f"RFC 8785 JCS requires exact str object keys, got {type(key).__name__}")
                entries.append((key.encode("utf-16-be"), key, val))
            entries.sort(key=lambda item: item[0])
            return (
                "{"
                + ",".join(
                    f"{_canonical_json_dumps_inner(k, depth + 1, max_depth, seen)}:{_canonical_json_dumps_inner(v, depth + 1, max_depth, seen)}"
                    for _, k, v in entries
                )
                + "}"
            )
        finally:
            seen.discard(oid)
    raise TypeError(f"Unsupported type for RFC 8785 JCS serialization: {type(obj).__name__}")


def canonical_json_dumps(obj: Any, *, max_depth: int = _MAX_JCS_DEPTH) -> str:
    """Serialize Python JSON values strictly per RFC 8785 (JCS): exact types, UTF-16-BE key sort, -0.0 -> 0, depth/cycle guard (PG-MERKLE-D3)."""
    if type(max_depth) is not int or max_depth < 1:
        raise ValueError("max_depth must be a positive integer")
    return _canonical_json_dumps_inner(obj, 0, max_depth, set())


def canonical_json_bytes(obj: Any, *, max_depth: int = _MAX_JCS_DEPTH) -> bytes:
    """Serialize JSON deterministically as UTF-8 bytes strictly per RFC 8785 (JCS)."""
    return canonical_json_dumps(obj, max_depth=max_depth).encode("utf-8")


def hash_leaf(data: bytes) -> bytes:
    """RFC 6962 Section 2.1 leaf hash: SHA-256(0x00 || data) (PG-MERKLE-D1 strict bytes check)."""
    if not isinstance(data, (bytes, bytearray)):
        raise TypeError(f"hash_leaf requires bytes or bytearray, got {type(data).__name__}")
    return hashlib.sha256(b"\x00" + bytes(data)).digest()


def hash_node(left: bytes, right: bytes) -> bytes:
    """RFC 6962 Section 2.1 interior node hash: SHA-256(0x01 || left || right) (PG-MERKLE-D1 strict bytes check)."""
    if not isinstance(left, (bytes, bytearray)) or not isinstance(right, (bytes, bytearray)):
        raise TypeError("hash_node requires bytes or bytearray arguments")
    return hashlib.sha256(b"\x01" + bytes(left) + bytes(right)).digest()


def hash_node_strict_32(left: bytes, right: bytes) -> bytes:
    """Strict 32-byte SHA-256 interior node hash preventing (31B, 33B) boundary-shift collisions (closes PG-MERKLE-D1)."""
    if not isinstance(left, (bytes, bytearray)) or not isinstance(right, (bytes, bytearray)):
        raise TypeError("hash_node_strict_32 requires bytes or bytearray arguments")
    lb = bytes(left)
    rb = bytes(right)
    if len(lb) != 32 or len(rb) != 32:
        raise ValueError(f"hash_node_strict_32 requires exact 32-byte digests, got ({len(lb)}, {len(rb)})")
    return hashlib.sha256(b"\x01" + lb + rb).digest()


def _largest_power_of_two_less_than(n: int) -> int:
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
    k = _largest_power_of_two_less_than(n)
    return hash_node_strict_32(_mth(leaves[:k]), _mth(leaves[k:]))


def _audit_path(m: int, leaves: Sequence[bytes]) -> List[bytes]:
    n = len(leaves)
    if n <= 1:
        return []
    k = _largest_power_of_two_less_than(n)
    if m < k:
        path = _audit_path(m, leaves[:k])
        path.append(_mth(leaves[k:]))
        return path
    path = _audit_path(m - k, leaves[k:])
    path.append(_mth(leaves[:k]))
    return path


def _subproof(m: int, leaves: Sequence[bytes], complete_subtree: bool) -> List[bytes]:
    n = len(leaves)
    if m == n:
        return [] if complete_subtree else [_mth(leaves)]
    k = _largest_power_of_two_less_than(n)
    if m <= k:
        path = _subproof(m, leaves[:k], complete_subtree)
        path.append(_mth(leaves[k:]))
        return path
    path = _subproof(m - k, leaves[k:], False)
    path.append(_mth(leaves[:k]))
    return path


def build_consistency_proof(old_size: int, payloads: Sequence[bytes]) -> List[str]:
    """Generate an RFC 6962 Section 2.1.2 consistency proof path from old_size to len(payloads)."""
    if isinstance(payloads, (str, bytes, bytearray)) or not isinstance(payloads, Sequence):
        raise TypeError("payloads must be a sequence of bytes")
    n = len(payloads)
    if type(old_size) is not int or old_size < 0 or old_size > n:
        raise ValueError(f"old_size {old_size} out of valid range [0, {n}]")
    for idx, p in enumerate(payloads):
        if not isinstance(p, (bytes, bytearray)):
            raise TypeError(f"payload[{idx}] must be bytes or bytearray, got {type(p).__name__}")
    if old_size == 0 or old_size == n:
        return []
    return [h.hex() for h in _subproof(old_size, payloads, True)]


class MerkleTree:
    """RFC 6962 Merkle tree over arbitrary byte payloads or canonical JSON records (PG-MERKLE-D1 hardened)."""

    def __init__(self, payloads: Sequence[bytes]) -> None:
        if isinstance(payloads, (str, bytes, bytearray)) or not isinstance(payloads, Sequence):
            raise TypeError("MerkleTree payloads must be a sequence of bytes/bytearray objects")
        checked: List[bytes] = []
        for idx, p in enumerate(payloads):
            if not isinstance(p, (bytes, bytearray)):
                raise TypeError(f"MerkleTree payload[{idx}] must be bytes or bytearray, got {type(p).__name__}")
            checked.append(bytes(p))
        self._payloads: List[bytes] = checked

    @classmethod
    def from_json_records(cls, records: Sequence[Any]) -> "MerkleTree":
        if isinstance(records, (str, bytes, bytearray)) or not isinstance(records, Sequence):
            raise TypeError("records must be a sequence of JSON-serializable objects")
        return cls([canonical_json_bytes(rec) for rec in records])

    @property
    def size(self) -> int:
        return len(self._payloads)

    @property
    def root_hex(self) -> str:
        return _mth(self._payloads).hex()

    def root_at_size(self, tree_size: int) -> str:
        """Compute the RFC 6962 Merkle Tree Hash for the prefix of size tree_size."""
        if type(tree_size) is not int or tree_size < 0 or tree_size > len(self._payloads):
            raise ValueError(f"tree_size {tree_size} out of range [0, {len(self._payloads)}]")
        return _mth(self._payloads[:tree_size]).hex()

    def inclusion_proof(self, index: int) -> Dict[str, Any]:
        if type(index) is not int or index < 0 or index >= len(self._payloads):
            raise IndexError(f"leaf index {index} out of range [0, {len(self._payloads)})")
        path = _audit_path(index, self._payloads)
        return {
            "leaf_index": index,
            "tree_size": len(self._payloads),
            "root": self.root_hex,
            "audit_path": [h.hex() for h in path],
        }

    def consistency_proof(self, old_size: int, new_size: int | None = None) -> Dict[str, Any]:
        """Generate an RFC 6962 Section 2.1.2 consistency proof between two append-only tree sizes."""
        target_size = len(self._payloads) if new_size is None else new_size
        if type(target_size) is not int or target_size < 0 or target_size > len(self._payloads):
            raise ValueError(f"new_size {target_size} out of range [0, {len(self._payloads)}]")
        if type(old_size) is not int or old_size < 0 or old_size > target_size:
            raise ValueError(f"old_size {old_size} out of range [0, {target_size}]")
        prefix = self._payloads[:target_size]
        return {
            "old_size": old_size,
            "new_size": target_size,
            "old_root": _mth(prefix[:old_size]).hex(),
            "new_root": _mth(prefix).hex(),
            "consistency_path": build_consistency_proof(old_size, prefix),
        }


def _decode_sha256_hex(hex_str: Any) -> bytes | None:
    """Decode strict canonical 64-char lowercase SHA-256 hex digest (closes PG-MERKLE-D2 case malleability)."""
    if type(hex_str) is not str or len(hex_str) != 64:
        return None
    if any(ch not in _HEX_LOWER_CHARS for ch in hex_str):
        return None
    try:
        raw = bytes.fromhex(hex_str)
    except ValueError:
        return None
    return raw if len(raw) == 32 else None


def verify_inclusion_proof(
    payload: bytes,
    leaf_index: int,
    tree_size: int,
    audit_path_hex: Sequence[str],
    expected_root_hex: str,
) -> bool:
    """Verify an RFC 6962 / RFC 9162 Section 2.1.3.2 Merkle audit path iteratively (O(1) stack)."""
    if not isinstance(payload, (bytes, bytearray)):
        return False
    if type(leaf_index) is not int or type(tree_size) is not int:
        return False
    if leaf_index < 0 or tree_size <= 0 or leaf_index >= tree_size:
        return False
    if not isinstance(audit_path_hex, (list, tuple)):
        return False
    expected_root = _decode_sha256_hex(expected_root_hex)
    if expected_root is None:
        return False
    if len(audit_path_hex) > tree_size.bit_length():
        return False

    decoded_path: List[bytes] = []
    for item in audit_path_hex:
        raw = _decode_sha256_hex(item)
        if raw is None:
            return False
        decoded_path.append(raw)

    fn = leaf_index
    sn = tree_size - 1
    r = hash_leaf(bytes(payload))
    for p in decoded_path:
        if sn == 0:
            return False
        if (fn & 1) or (fn == sn):
            r = hash_node_strict_32(p, r)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            r = hash_node_strict_32(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == expected_root


def verify_consistency_proof(
    old_size: int,
    new_size: int,
    consistency_path_hex: Sequence[str],
    old_root_hex: str,
    new_root_hex: str,
) -> bool:
    """Verify an RFC 6962 Section 2.1.2 Merkle consistency proof between old_size and new_size (PG-MERKLE-D2 hardened)."""
    if type(old_size) is not int or type(new_size) is not int:
        return False
    if old_size < 0 or new_size < 0 or old_size > new_size:
        return False
    if not isinstance(consistency_path_hex, (list, tuple)):
        return False
    if len(consistency_path_hex) > new_size.bit_length() + 1:
        return False

    old_root = _decode_sha256_hex(old_root_hex)
    new_root = _decode_sha256_hex(new_root_hex)
    if old_root is None or new_root is None:
        return False

    empty_root = hashlib.sha256(b"").digest()
    if old_size == 0:
        if len(consistency_path_hex) != 0 or old_root != empty_root:
            return False
        if new_size == 0:
            return new_root == empty_root
        return new_root != empty_root

    if old_size == new_size:
        return len(consistency_path_hex) == 0 and old_root == new_root

    proof: List[bytes] = []
    for item in consistency_path_hex:
        raw = _decode_sha256_hex(item)
        if raw is None:
            return False
        proof.append(raw)

    if not proof:
        return False

    fn = old_size - 1
    sn = new_size - 1
    while fn & 1:
        fn >>= 1
        sn >>= 1

    idx = 0
    if fn == 0:
        fr = old_root
        sr = old_root
    else:
        fr = proof[0]
        sr = proof[0]
        idx = 1

    while sn != 0:
        if idx >= len(proof):
            return False
        node = proof[idx]
        idx += 1
        if (fn & 1) or fn == sn:
            fr = hash_node_strict_32(node, fr)
            sr = hash_node_strict_32(node, sr)
            while fn != 0 and (fn & 1) == 0:
                fn >>= 1
                sn >>= 1
        else:
            sr = hash_node_strict_32(sr, node)
        fn >>= 1
        sn >>= 1

    return idx == len(proof) and fn == 0 and fr == old_root and sr == new_root
