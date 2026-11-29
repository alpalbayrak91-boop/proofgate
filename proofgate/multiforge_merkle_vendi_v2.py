"""ProofGate Multi-Forge RFC 9162 Merkle + Ed25519 EdgeGuard + Vendi Diversity Gate (v2.0.0).

Package: HIBRIT-KESIF-202611290743-2FAD65 | Topic: KONU-4-ONCU-ARGE-VITRIN
Work Item: IS-K4-PROOFGATE-VENDI-MERKLE-ATTEST-V2-20261129
Zero ASCII-36 bytes (USD only, KURAL-3).
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from typing import Any

ED25519_P = (1 << 255) - 19
ED25519_L = (1 << 252) + 27742317777372353535851937790883648493
ED25519_D = (-121665 * pow(121666, ED25519_P - 2, ED25519_P)) % ED25519_P


def sha256_bytes(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def hash_leaf_rfc9162(canonical_payload: bytes) -> bytes:
    return sha256_bytes(b"\x00" + canonical_payload)


def hash_node_rfc9162(left_32: bytes, right_32: bytes) -> bytes:
    if len(left_32) != 32 or len(right_32) != 32:
        raise ValueError("Merkle internal node inputs must be 32 bytes each")
    return sha256_bytes(b"\x01" + left_32 + right_32)


def _recover_x(y: int, sign: int) -> int:
    if y >= ED25519_P:
        raise ValueError("y coordinate exceeds field prime p")
    x2 = (y * y - 1) * pow(ED25519_D * y * y + 1, ED25519_P - 2, ED25519_P) % ED25519_P
    if x2 == 0:
        if sign:
            raise ValueError("Invalid sign bit for x=0")
        return 0
    x = pow(x2, (ED25519_P + 3) // 8, ED25519_P)
    if (x * x - x2) % ED25519_P != 0:
        sqrt_m1 = pow(2, (ED25519_P - 1) // 4, ED25519_P)
        x = (x * sqrt_m1) % ED25519_P
    if (x * x - x2) % ED25519_P != 0:
        raise ValueError("Point does not lie on Curve25519")
    if (x & 1) != sign:
        x = ED25519_P - x
    return x


def decode_ed25519_point(enc32: bytes) -> tuple[int, int]:
    if len(enc32) != 32:
        raise ValueError("Point encoding must be 32 bytes")
    buf = bytearray(enc32)
    sign = (buf[31] >> 7) & 1
    buf[31] &= 0x7F
    y = int.from_bytes(buf, "little")
    x = _recover_x(y, sign)
    return (x, y)


def _to_ext(pt: tuple[int, int]) -> tuple[int, int, int, int]:
    x, y = pt
    return (x % ED25519_P, y % ED25519_P, 1, (x * y) % ED25519_P)


def _ext_add(
    p1: tuple[int, int, int, int], p2: tuple[int, int, int, int]
) -> tuple[int, int, int, int]:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % ED25519_P
    b = ((y1 + x1) * (y2 + x2)) % ED25519_P
    c = (2 * ED25519_D * t1 * t2) % ED25519_P
    d_v = (2 * z1 * z2) % ED25519_P
    e = (b - a) % ED25519_P
    f = (d_v - c) % ED25519_P
    g = (d_v + c) % ED25519_P
    h = (b + a) % ED25519_P
    return ((e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P)


def _ext_mul(scalar: int, pt: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    res = (0, 1, 1, 0)
    cur = pt
    n = scalar
    while n > 0:
        if n & 1:
            res = _ext_add(res, cur)
        cur = _ext_add(cur, cur)
        n >>= 1
    return res


def _ext_eq(p1: tuple[int, int, int, int], p2: tuple[int, int, int, int]) -> bool:
    x1, y1, z1, _ = p1
    x2, y2, z2, _ = p2
    return (x1 * z2 - x2 * z1) % ED25519_P == 0 and (y1 * z2 - y2 * z1) % ED25519_P == 0


ED25519_BASE_Y = (4 * pow(5, ED25519_P - 2, ED25519_P)) % ED25519_P
ED25519_BASE_X = _recover_x(ED25519_BASE_Y, 0)
ED25519_BASE_EXT = _to_ext((ED25519_BASE_X, ED25519_BASE_Y))


def verify_ed25519_edgeguard(pub_key_32: bytes, msg_bytes: bytes, sig_64: bytes) -> bool:
    if len(pub_key_32) != 32 or len(sig_64) != 64:
        return False
    r_bytes = sig_64[:32]
    s_bytes = sig_64[32:]
    s_scalar = int.from_bytes(s_bytes, "little")
    if s_scalar >= ED25519_L:
        return False
    try:
        a_pt = decode_ed25519_point(pub_key_32)
        r_pt = decode_ed25519_point(r_bytes)
    except ValueError:
        return False
    h_digest = hashlib.sha512(r_bytes + pub_key_32 + msg_bytes).digest()
    k_scalar = int.from_bytes(h_digest, "little") % ED25519_L
    lhs = _ext_mul(8 * s_scalar, ED25519_BASE_EXT)
    rhs = _ext_add(_ext_mul(8, _to_ext(r_pt)), _ext_mul(8 * k_scalar, _to_ext(a_pt)))
    return _ext_eq(lhs, rhs)


def verify_merkle_proof_rfc9162(
    canonical_descriptor: str, steps: list[dict[str, Any]], expected_root_hex: str
) -> bool:
    acc = hash_leaf_rfc9162(canonical_descriptor.encode("utf-8"))
    for st in steps:
        sib = bytes.fromhex(st["sibling_hash"])
        if st["sibling_position"] == "left":
            acc = hash_node_rfc9162(sib, acc)
        elif st["sibling_position"] == "right":
            acc = hash_node_rfc9162(acc, sib)
        else:
            return False
    return acc.hex() == expected_root_hex


def compute_vendi_ecosystem_scores(ecosystems: list[str]) -> dict[str, float]:
    n = len(ecosystems)
    if n == 0:
        raise ValueError("Empty artifact list")
    counts: dict[str, int] = {}
    for eco in ecosystems:
        counts[eco] = counts.get(eco, 0) + 1
    shannon = 0.0
    sum_sq = 0.0
    for c in counts.values():
        p = c / n
        shannon -= p * math.log(p)
        sum_sq += p * p
    return {
        "q1": round(math.exp(shannon), 6),
        "q2": round(1.0 / sum_sq, 6),
    }


def verify_attestation_bundle(attestation: dict[str, Any], min_vendi_q1: float = 3.5) -> dict[str, Any]:
    root_hex = attestation["merkle_tree"]["merkle_root_hex"]
    pub_bytes = bytes.fromhex(attestation["edge_guard"]["public_key_hex"])
    sig_bytes = bytes.fromhex(attestation["edge_guard"]["signature_hex"])
    sig_ok = verify_ed25519_edgeguard(pub_bytes, bytes.fromhex(root_hex), sig_bytes)

    proofs = attestation["proofs"]
    proof_results = [
        verify_merkle_proof_rfc9162(p["canonical_descriptor"], p["steps"], root_hex)
        for p in proofs
    ]
    vendi = compute_vendi_ecosystem_scores([a["ecosystem"] for a in attestation["artifacts"]])
    vendi_ok = vendi["q1"] >= min_vendi_q1
    return {
        "ed25519_valid": sig_ok,
        "merkle_proofs_valid_count": sum(1 for ok in proof_results if ok),
        "merkle_proofs_total": len(proof_results),
        "vendi_q1": vendi["q1"],
        "vendi_q2": vendi["q2"],
        "vendi_gate_passed": vendi_ok,
        "overall_valid": sig_ok and all(proof_results) and vendi_ok,
    }
