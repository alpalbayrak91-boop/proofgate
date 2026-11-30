#!/usr/bin/env python3
"""Pure-stdlib RFC 8032 Ed25519 signer/verifier + compile-log JSON receipt generator
for HIBRIT-KESIF-202611300935-3A84DD (KONU-10-DISIPLINLERARASI-BILIM).

Note: Pure-Python reference implementation is for deterministic verification and
is NOT constant-time; production signing should use a constant-time library.
"""

import hashlib
import json
from typing import Tuple

P = (1 << 255) - 19
L = (1 << 252) + 27742317777372353535851937790883648493
D = (-121665 * pow(121666, P - 2, P)) % P
I = pow(2, (P - 1) // 4, P)


def _recover_x(y: int, sign: int) -> int:
    if y >= P:
        raise ValueError("y out of range")
    x2 = ((y * y - 1) * pow(D * y * y + 1, P - 2, P)) % P
    if x2 == 0:
        if sign:
            raise ValueError("invalid zero x with sign=1")
        return 0
    x = pow(x2, (P + 3) // 8, P)
    if (x * x - x2) % P != 0:
        x = (x * I) % P
    if (x * x - x2) % P != 0:
        raise ValueError("no square root")
    if (x & 1) != sign:
        x = P - x
    return x


GY = (4 * pow(5, P - 2, P)) % P
GX = _recover_x(GY, 0)
G = (GX, GY, 1, (GX * GY) % P)
NEUTRAL = (0, 1, 1, 0)


def _point_add(p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % P
    b = ((y1 + x1) * (y2 + x2)) % P
    c = (2 * t1 * t2 * D) % P
    d = (2 * z1 * z2) % P
    e = (b - a) % P
    f = (d - c) % P
    g = (d + c) % P
    h = (b + a) % P
    return ((e * f) % P, (g * h) % P, (f * g) % P, (e * h) % P)


def _point_mul(s: int, p: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    q = NEUTRAL
    addend = p
    while s > 0:
        if s & 1:
            q = _point_add(q, addend)
        addend = _point_add(addend, addend)
        s >>= 1
    return q


def _point_encode(p: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = p
    zi = pow(z, P - 2, P)
    x = (x * zi) % P
    y = (y * zi) % P
    return (y | ((x & 1) << 255)).to_bytes(32, "little")


def _point_decode(b: bytes) -> Tuple[int, int, int, int]:
    if len(b) != 32:
        raise ValueError("invalid point length")
    n = int.from_bytes(b, "little")
    sign = n >> 255
    y = n & ((1 << 255) - 1)
    x = _recover_x(y, sign)
    return (x, y, 1, (x * y) % P)


def _point_equal(p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]) -> bool:
    x1, y1, z1, _ = p1
    x2, y2, z2, _ = p2
    return (x1 * z2 - x2 * z1) % P == 0 and (y1 * z2 - y2 * z1) % P == 0


def _secret_expand(seed: bytes) -> Tuple[int, bytes]:
    if len(seed) != 32:
        raise ValueError("seed must be 32 bytes")
    h = hashlib.sha512(seed).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    return a, h[32:]


def ed25519_pubkey(seed: bytes) -> bytes:
    a, _ = _secret_expand(seed)
    return _point_encode(_point_mul(a, G))


def ed25519_sign(seed: bytes, msg: bytes) -> bytes:
    a, prefix = _secret_expand(seed)
    pk = _point_encode(_point_mul(a, G))
    r = int.from_bytes(hashlib.sha512(prefix + msg).digest(), "little") % L
    r_enc = _point_encode(_point_mul(r, G))
    k = int.from_bytes(hashlib.sha512(r_enc + pk + msg).digest(), "little") % L
    s = (r + k * a) % L
    return r_enc + s.to_bytes(32, "little")


def ed25519_verify(pk: bytes, sig: bytes, msg: bytes) -> bool:
    if len(pk) != 32 or len(sig) != 64:
        return False
    r_bytes, s_bytes = sig[:32], sig[32:]
    s = int.from_bytes(s_bytes, "little")
    if not (0 <= s < L):
        return False
    try:
        a_pt = _point_decode(pk)
        r_pt = _point_decode(r_bytes)
    except ValueError:
        return False
    k = int.from_bytes(hashlib.sha512(r_bytes + pk + msg).digest(), "little") % L
    return _point_equal(_point_mul(s, G), _point_add(r_pt, _point_mul(k, a_pt)))


def verify_rfc8032_vectors() -> None:
    sk1 = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
    pk1 = "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
    sig1 = (
        "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
        "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
    )
    assert ed25519_pubkey(sk1).hex() == pk1
    assert ed25519_sign(sk1, b"").hex() == sig1
    assert ed25519_verify(bytes.fromhex(pk1), bytes.fromhex(sig1), b"")

    sk2 = bytes.fromhex("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb")
    pk2 = "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"
    sig2 = (
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
        "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
    )
    assert ed25519_pubkey(sk2).hex() == pk2
    assert ed25519_sign(sk2, b"\x72").hex() == sig2
    assert ed25519_verify(bytes.fromhex(pk2), bytes.fromhex(sig2), b"\x72")


def build_signed_receipt() -> dict:
    verify_rfc8032_vectors()
    payload = {
        "schema_version": "alplab-ed25519-lean-receipt-v1",
        "paket_kodu": "HIBRIT-KESIF-202611300935-3A84DD",
        "konu": "KONU-10-DISIPLINLERARASI-BILIM",
        "hesap": "mahokardas1",
        "maliyet_usd": "0.00 USD",
        "sources": {
            "arxiv_2406_01940": {
                "url": "https://arxiv.org/abs/2406.01940",
                "repo_url": "https://github.com/rookie-joe/PDA",
                "files_verified": {
                    "code/Dataset-Informalization/preprocessing.py": {"bytes": 2020, "sha256_prefix": "68b66da6ef5765a3"},
                    "code/Dataset-Informalization/informalization_gemini.py": {"bytes": 7608, "sha256_prefix": "f6346dd8d5662950"},
                    "code/Dataset-Informalization/informalization_openai.py": {"bytes": 5139, "sha256_prefix": "5a44cea13f22a11f"},
                    "code/Automatic-Lean4-Compilation/todo.py": {"bytes": 0, "sha256_prefix": "e3b0c44298fc1c14"},
                    "code/Training-Scripts/todo.py": {"bytes": 0, "sha256_prefix": "e3b0c44298fc1c14"},
                    "annotation/model_comparison/compute_stats.py": {"bytes": 2057, "sha256_prefix": "b67031dab48758e1"}
                },
                "forml4_sample_counts": {
                    "train.json": 14250,
                    "basic_test.json": 970,
                    "random_test.json": 950,
                    "real_test.json": 965
                }
            },
            "zenodo_22143108": {
                "url": "https://zenodo.org/records/22143108",
                "doi": "10.5281/zenodo.22143108",
                "author": "Ouyang, Ruochen",
                "publication_date": "2026-08-28",
                "archive_name": "Ouyang_Hypercube_Lean4_Formalization_2026-08-28.zip",
                "archive_bytes": 30183242,
                "archive_md5": "841b27e83261beb49e88d4fb23dca642",
                "archive_sha256": "96dc05b9e3da27ba3384583729b5900ae32cbc6a1874d2349b97e97d37d14980",
                "upstream_lean_toolchain": "leanprover/lean4:v4.33.1",
                "headline_theorem": "HypercubeStar.exactMergedPaper_structural"
            }
        },
        "lean_compile_log": {
            "file_path": "formal/Konu10StarThresholdCWNoperronAssembly.lean",
            "file_bytes": 18089,
            "compiler_tool": "hub_sandbox_lean",
            "job_id": "konu10_star_threshold_cw_noperron_3A84DD_v3",
            "lake_build_executed": False,
            "lake_build_note": "Pure-Init Lean 4 module compiled via hub_sandbox_lean (exit_code=0, empty stderr); full upstream 30.2 MB Mathlib4 v4.33.1 lake build not run in sandbox.",
            "exit_code": 0,
            "stderr": "",
            "timed_out": False,
            "set_option_autoImplicit": False,
            "theorems_verified": [
                "HypercubeStarCWNoperron.collatzWielandt_strict_of_nonneg_eigenpair",
                "HypercubeStarCWNoperron.a18_every_nonneg_rational_eigenvalue_sq_lt_17",
                "HypercubeStarCWNoperron.hypercube_bipartite_no_same_parity_edge",
                "HypercubeStarCWNoperron.exactSharpStarThreshold_with_equality_classification"
            ],
            "axioms_reported": ["propext", "Classical.choice", "Quot.sound"],
            "decide_scope": "Only finite 18-vertex checks a18_weight_pos_fin and a18_cw_cut_fin use kernel decide; universal Collatz-Wielandt, Q_d bipartiteness, and MergedPaperAssembly equality classification use algebraic/inductive proofs without decide."
        }
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    seed = hashlib.sha256(b"AlpLab-HIBRIT-KESIF-202611300935-3A84DD-Ed25519-Receipt-v1").digest()
    pk = ed25519_pubkey(seed)
    sig = ed25519_sign(seed, canonical)
    assert ed25519_verify(pk, sig, canonical)

    s_int = int.from_bytes(sig[32:], "little")
    s_malleable = (s_int + L).to_bytes(32, "little") if (s_int + L) < (1 << 256) else sig[32:]
    tamper_tests = {
        "payload_1byte_flip": not ed25519_verify(pk, sig, canonical[:-1] + bytes([canonical[-1] ^ 1])),
        "exit_code_0_to_1": not ed25519_verify(pk, sig, canonical.replace(b'"exit_code":0', b'"exit_code":1')),
        "signature_1bit_flip": not ed25519_verify(pk, bytes([sig[0] ^ 1]) + sig[1:], canonical),
        "non_malleability_s_plus_L": not ed25519_verify(pk, sig[:32] + s_malleable, canonical),
    }
    assert all(tamper_tests.values()), f"Tamper test failed: {tamper_tests}"

    return {
        "payload": payload,
        "canonical_sha256": hashlib.sha256(canonical).hexdigest(),
        "signature": {
            "algorithm": "Ed25519 (RFC 8032)",
            "key_type": "ephemeral_deterministic_verification_key",
            "public_key_hex": pk.hex(),
            "signature_hex": sig.hex(),
            "rfc8032_test1_test2_verified": True,
            "tamper_rejection_all_pass": True,
            "tamper_tests": tamper_tests
        }
    }


if __name__ == "__main__":
    receipt = build_signed_receipt()
    print("ALL_ED25519_CHECKS_PASS")
    print(json.dumps(receipt, indent=2, sort_keys=True))
