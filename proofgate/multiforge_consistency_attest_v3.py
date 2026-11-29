"""ProofGate Multi-Forge RFC 9162 Merkle + Ed25519 Attestation & Vendi Auditor (v3).

Package: HIBRIT-KESIF-202611290743-2FAD65 | Topic: KONU-4-ONCU-ARGE-VITRIN
Work ID: IS-K4-PROOFGATE-RFC9162-CONSISTENCY-ATTEST-V3-20261129
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

ED25519_P = (1 << 255) - 19
ED25519_L = (1 << 252) + 27742317777372353535851937790883648493
ED25519_D = (-121665 * pow(121666, ED25519_P - 2, ED25519_P)) % ED25519_P
BASE_BY = (4 * pow(5, ED25519_P - 2, ED25519_P)) % ED25519_P


def _recover_x(y: int, sign: int) -> int:
    x2 = ((y * y - 1) * pow(ED25519_D * y * y + 1, ED25519_P - 2, ED25519_P)) % ED25519_P
    if x2 == 0:
        if sign:
            raise ValueError("Invalid Ed25519 point x=0 with sign=1")
        return 0
    x = pow(x2, (ED25519_P + 3) // 8, ED25519_P)
    if (x * x - x2) % ED25519_P != 0:
        x = (x * pow(2, (ED25519_P - 1) // 4, ED25519_P)) % ED25519_P
    if (x * x - x2) % ED25519_P != 0:
        raise ValueError("Point not on Curve25519")
    if (x & 1) != sign:
        x = ED25519_P - x
    return x


BASE_BX = _recover_x(BASE_BY, 0)


def edwards_add(pt1: Tuple[int, int], pt2: Tuple[int, int]) -> Tuple[int, int]:
    x1, y1 = pt1
    x2, y2 = pt2
    x1x2 = (x1 * x2) % ED25519_P
    y1y2 = (y1 * y2) % ED25519_P
    dxxyy = (ED25519_D * x1x2 * y1y2) % ED25519_P
    x3 = ((x1 * y2 + y1 * x2) * pow(1 + dxxyy, ED25519_P - 2, ED25519_P)) % ED25519_P
    y3 = ((y1y2 + x1x2) * pow(1 - dxxyy, ED25519_P - 2, ED25519_P)) % ED25519_P
    return x3, y3


def edwards_scalar_mul(scalar: int, pt: Tuple[int, int]) -> Tuple[int, int]:
    acc = (0, 1)
    cur = pt
    k = scalar
    while k > 0:
        if k & 1:
            acc = edwards_add(acc, cur)
        cur = edwards_add(cur, cur)
        k >>= 1
    return acc


def decode_ed25519_point(raw32: bytes) -> Tuple[int, int]:
    if len(raw32) != 32:
        raise ValueError("Ed25519 point must be 32 bytes")
    val = int.from_bytes(raw32, "little")
    y = val & ((1 << 255) - 1)
    sign = (val >> 255) & 1
    if y >= ED25519_P:
        raise ValueError("Non-canonical y >= p")
    return _recover_x(y, sign), y


def verify_ed25519_rfc8032(pub_key: bytes, message: bytes, signature: bytes) -> bool:
    if len(pub_key) != 32 or len(signature) != 64:
        return False
    r_bytes = signature[:32]
    s_int = int.from_bytes(signature[32:], "little")
    if s_int >= ED25519_L:
        return False
    try:
        a_pt = decode_ed25519_point(pub_key)
        r_pt = decode_ed25519_point(r_bytes)
    except ValueError:
        return False
    k_int = int.from_bytes(hashlib.sha512(r_bytes + pub_key + message).digest(), "little") % ED25519_L
    lhs = edwards_scalar_mul(8 * s_int, (BASE_BX, BASE_BY))
    rhs = edwards_add(edwards_scalar_mul(8, r_pt), edwards_scalar_mul(8 * k_int, a_pt))
    return lhs == rhs


def sha256_bytes(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def rfc9162_leaf_from_digest(payload_digest: bytes) -> bytes:
    return sha256_bytes(b"\x00" + payload_digest)


def rfc9162_node(left: bytes, right: bytes) -> bytes:
    return sha256_bytes(b"\x01" + left + right)


def verify_inclusion_proof(payload_digest: bytes, proof: Dict[str, Any], expected_root_hex: str) -> bool:
    acc = rfc9162_leaf_from_digest(payload_digest)
    if acc.hex() != proof["leaf_hash"]:
        return False
    for step in proof["audit_path"]:
        sib = bytes.fromhex(step["sibling_hash"])
        if step["sibling_position"] == "left":
            acc = rfc9162_node(sib, acc)
        else:
            acc = rfc9162_node(acc, sib)
    return acc.hex() == expected_root_hex


def verify_consistency_4_to_8(epoch4_hex: str, sibling_hex: str, root8_hex: str) -> bool:
    return rfc9162_node(bytes.fromhex(epoch4_hex), bytes.fromhex(sibling_hex)).hex() == root8_hex


def compute_forge_vendi_scores(forges: Sequence[str]) -> Dict[str, float]:
    n = len(forges)
    if n == 0:
        return {"vendi_q1": 0.0, "vendi_q2": 0.0}
    counts: Dict[str, int] = {}
    for fg in forges:
        counts[fg] = counts.get(fg, 0) + 1
    probs = [c / n for c in counts.values() if c > 0]
    shannon = -sum(p * math.log(p) for p in probs)
    collision = sum(p * p for p in probs)
    return {
        "vendi_q1": round(math.exp(shannon), 6),
        "vendi_q2": round(1.0 / collision, 6),
    }


def verify_attestation_document(doc: Dict[str, Any]) -> Dict[str, Any]:
    root_hex = doc["merkle_root"]
    pub_bytes = bytes.fromhex(doc["crypto_profile"]["public_key_hex"])
    sig_bytes = bytes.fromhex(doc["crypto_profile"]["signature_hex"])
    sig_ok = verify_ed25519_rfc8032(pub_bytes, bytes.fromhex(root_hex), sig_bytes)

    proof_results: List[bool] = []
    for art, prf in zip(doc["artifacts"], doc["proofs"]):
        desc_digest = sha256_bytes(art["canonical_descriptor"].encode("utf-8"))
        digest_match = desc_digest.hex() == art["artifact_sha256"]
        inc_ok = verify_inclusion_proof(desc_digest, prf, root_hex)
        proof_results.append(bool(digest_match and inc_ok and sig_ok))

    roll = doc["consistency_rollover_4_to_8"]
    cons_ok = verify_consistency_4_to_8(
        roll["epoch_4_root"],
        roll["consistency_sibling_hash"],
        root_hex,
    )
    vendi = compute_forge_vendi_scores([a["forge"] for a in doc["artifacts"]])
    return {
        "ed25519_root_valid": sig_ok,
        "verified_leaf_count": sum(1 for x in proof_results if x),
        "total_leaves": len(proof_results),
        "consistency_4_to_8_valid": cons_ok,
        "all_valid": bool(sig_ok and all(proof_results) and cons_ok),
        **vendi,
    }


if __name__ == "__main__":
    default_json = Path(__file__).resolve().parent.parent / "vitrin" / "attestation_v3.json"
    if default_json.exists():
        data = json.loads(default_json.read_text(encoding="utf-8"))
        print(json.dumps(verify_attestation_document(data), indent=2))
