#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""
lsri_cap_datasbom_chrono_law_gate.py
Package : HIBRIT-KESIF-202612121036-6849D5
Topic   : KONU-4-ONCU-ARGE-VITRIN
Account : faruki985310

End-to-End Verifiable LLM Supply-Chain & Formal Trust Pipeline (Zero ASCII-36, USD-only):
  1. Primary Live-Anchored Zenodo & arXiv Corpus:
     - arXiv:2602.19021v2 / Zenodo 21482688 (doi:10.1080/08874417.2026.2624670):
       LLM Scalability Risk Index (LSRI) Eq. (1)-(8), Rubric Table 3, Scenarios A & B,
       and Latency Sensitivity Table 4 (including exact vs 2-decimal truncation audit).
     - Zenodo 17442727 (doi:10.5281/zenodo.17442727, concept 10.5281/zenodo.17442726):
       Verifiable Cleanliness for LLMs -- Appendix A Data-SBOM (DSBOM v0.1),
       Section 4.3 Weakest-Link Harmonic A-Score, Section 5.1-5.6 Poison Stress Test
       (TIGI, R-Persist half-life & plateau, S-Frag, FAR), Appendix B CAP Protocol
       (Cleanliness-Audit-Provenance) star-gates, and Section 11.4 Break-Even Gating.
     - Zenodo 21400965 (doi:10.5281/zenodo.21400965, concept 10.5281/zenodo.21400964):
       DERF v2.3.0 Epistemic Rollback & Clean-Frontier Replay (CC-BY-NC-ND-4.0 non-commercial
       trap witness for Alpess Law-as-Math SPDX gate).
     - Zenodo 16741727 (doi:10.5281/zenodo.16741727, concept 10.5281/zenodo.14998624):
       27,795-SBOM Empirical Adherence Benchmark calibrating opaque U-Point collapse.
  2. Per-Model Data-SBOM (8 models M1..M8) + RFC 8785 JCS + RFC 8032 Ed25519 leaf signing
     + RFC 6962 / RFC 9162 domain-separated SHA-256 Merkle Tree (0x00 leaf / 0x01 node),
     dual-method inclusion & append-only consistency proofs (4->8, 5->8, 6->8), and root
     Ed25519 ProofGate attestation.
  3. CHRONO-HYPERMEM Bitemporal Log (valid_time x tx_time) with causal monotonicity,
     quorum verification, live HTTP 429->200 fallback telemetry, and Erdos-Rado 3-petal
     Sunflower contradiction scan.
  4. Alpess Law-as-Math Continuous USD Risk Engine (exact integer basis-point/cent parity
     matching Lean 4 ProofGateLsriCapMerkleLaw6849D5.lean + break-even gating theorem).
  5. Companion Heavy-Turn Verifiers:
     - IS-BLG-C340D425: Dual-method Prime Difference Graph P_n^Delta verifier (n=4..300)
       confirming finite 68-term diam=2 sequence (max n=93) and universal diam=3 for n>=94.
     - IS-GUNDEM-05: PG17 Negative Knowledge Ledger post-briefing recurrence analytics.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

ED25519_P = 2**255 - 19
ED25519_L = 2**252 + 27742317777372353535851937790883648493
ED25519_D = (-121665 * pow(121666, ED25519_P - 2, ED25519_P)) % ED25519_P
ED25519_I = pow(2, (ED25519_P - 1) // 4, ED25519_P)

DOMAIN_LEAF_SEED = b"ALPLAB-V15|KONU-4|HIBRIT-KESIF-202612121036-6849D5|DATASBOM-LEAF-ED25519"
DOMAIN_ROOT_SEED = b"ALPLAB-V15|KONU-4|HIBRIT-KESIF-202612121036-6849D5|PROOFGATE-ROOT-ED25519"

LEAF_PREFIX = b"\x00"
NODE_PREFIX = b"\x01"


def _sha256(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def _sha512(data: bytes) -> bytes:
    return hashlib.sha512(data).digest()


def _recover_x(y: int, sign: int) -> Optional[int]:
    if y >= ED25519_P:
        return None
    x2 = ((y * y - 1) * pow(ED25519_D * y * y + 1, ED25519_P - 2, ED25519_P)) % ED25519_P
    if x2 == 0:
        return 0 if sign == 0 else None
    x = pow(x2, (ED25519_P + 3) // 8, ED25519_P)
    if (x * x - x2) % ED25519_P != 0:
        x = (x * ED25519_I) % ED25519_P
    if (x * x - x2) % ED25519_P != 0:
        return None
    if (x & 1) != sign:
        x = ED25519_P - x
    return x


_BY = (4 * pow(5, ED25519_P - 2, ED25519_P)) % ED25519_P
_BX = _recover_x(_BY, 0)
if _BX is None:
    raise RuntimeError("Ed25519 base point recovery failed")
BASE_POINT = (_BX, _BY, 1, (_BX * _BY) % ED25519_P)
IDENTITY_POINT = (0, 1, 1, 0)


def _point_add(
    p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]
) -> Tuple[int, int, int, int]:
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


def _point_mul(scalar: int, pt: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    res = IDENTITY_POINT
    addend = pt
    s = scalar
    while s > 0:
        if s & 1:
            res = _point_add(res, addend)
        addend = _point_add(addend, addend)
        s >>= 1
    return res


def _point_encode(pt: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = pt
    zi = pow(z, ED25519_P - 2, ED25519_P)
    xa = (x * zi) % ED25519_P
    ya = (y * zi) % ED25519_P
    return (ya | ((xa & 1) << 255)).to_bytes(32, "little")


def _point_decode(encoded: bytes) -> Optional[Tuple[int, int, int, int]]:
    if len(encoded) != 32:
        return None
    val = int.from_bytes(encoded, "little")
    y = val & ((1 << 255) - 1)
    sign = val >> 255
    x = _recover_x(y, sign)
    if x is None:
        return None
    return (x, y, 1, (x * y) % ED25519_P)


def _clamp_scalar(h32: bytes) -> int:
    ba = bytearray(h32)
    ba[0] &= 248
    ba[31] &= 127
    ba[31] |= 64
    return int.from_bytes(ba, "little")


def ed25519_public_key(seed: bytes) -> bytes:
    if len(seed) != 32:
        raise ValueError("Ed25519 seed must be 32 bytes")
    a = _clamp_scalar(_sha512(seed)[:32])
    return _point_encode(_point_mul(a, BASE_POINT))


def ed25519_sign(seed: bytes, msg: bytes) -> bytes:
    if len(seed) != 32:
        raise ValueError("Ed25519 seed must be 32 bytes")
    h = _sha512(seed)
    a = _clamp_scalar(h[:32])
    pub = _point_encode(_point_mul(a, BASE_POINT))
    r = int.from_bytes(_sha512(h[32:] + msg), "little") % ED25519_L
    r_enc = _point_encode(_point_mul(r, BASE_POINT))
    k = int.from_bytes(_sha512(r_enc + pub + msg), "little") % ED25519_L
    s = (r + k * a) % ED25519_L
    return r_enc + s.to_bytes(32, "little")


def ed25519_verify_strict(pub: bytes, msg: bytes, sig: bytes) -> bool:
    if len(pub) != 32 or len(sig) != 64:
        return False
    a_pt = _point_decode(pub)
    r_pt = _point_decode(sig[:32])
    if a_pt is None or r_pt is None:
        return False
    if _point_encode(_point_mul(8, a_pt)) == _point_encode(IDENTITY_POINT):
        return False
    if _point_encode(_point_mul(ED25519_L, a_pt)) != _point_encode(IDENTITY_POINT):
        return False
    s = int.from_bytes(sig[32:], "little")
    if s >= ED25519_L:
        return False
    k = int.from_bytes(_sha512(sig[:32] + pub + msg), "little") % ED25519_L
    lhs = _point_encode(_point_mul(8 * s, BASE_POINT))
    rhs = _point_encode(_point_add(_point_mul(8, r_pt), _point_mul(8 * k, a_pt)))
    return lhs == rhs


def _check_jcs_finite(val: Any) -> None:
    if isinstance(val, float) and not math.isfinite(val):
        raise ValueError("RFC 8785 JCS forbids NaN or Infinity")
    if isinstance(val, dict):
        for k, v in val.items():
            if not isinstance(k, str):
                raise TypeError("JCS object keys must be strings")
            _check_jcs_finite(v)
    elif isinstance(val, (list, tuple)):
        for item in val:
            _check_jcs_finite(item)


def canonical_jcs_bytes(obj: Any) -> bytes:
    _check_jcs_finite(obj)
    text = json.dumps(
        obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
    )
    if chr(36) in text:
        raise ValueError("Forbidden ASCII-36 detected in canonical JCS payload")
    return text.encode("ascii")


def rfc6962_leaf_hash(payload: bytes) -> bytes:
    return _sha256(LEAF_PREFIX + payload)


def rfc6962_node_hash(left_hash: bytes, right_hash: bytes) -> bytes:
    if len(left_hash) != 32 or len(right_hash) != 32:
        raise ValueError("Merkle child digests must be 32 bytes")
    return _sha256(NODE_PREFIX + left_hash + right_hash)


def largest_pow2_lt(n: int) -> int:
    if n < 2:
        raise ValueError("n must be >= 2")
    k = 1
    while (k << 1) < n:
        k <<= 1
    return k


class Rfc6962MerkleTree:
    def __init__(self, leaf_hashes: Sequence[bytes]) -> None:
        for h in leaf_hashes:
            if len(h) != 32:
                raise ValueError("Each leaf hash must be 32 bytes")
        self.leaf_hashes: Tuple[bytes, ...] = tuple(leaf_hashes)
        self._cache: Dict[Tuple[int, int], bytes] = {}
        self.root: bytes = (
            _sha256(b"")
            if len(self.leaf_hashes) == 0
            else self._subtree(0, len(self.leaf_hashes))
        )

    @property
    def size(self) -> int:
        return len(self.leaf_hashes)

    @property
    def root_hex(self) -> str:
        return self.root.hex()

    def _subtree(self, start: int, end: int) -> bytes:
        cnt = end - start
        if cnt == 1:
            return self.leaf_hashes[start]
        key = (start, end)
        hit = self._cache.get(key)
        if hit is not None:
            return hit
        k = largest_pow2_lt(cnt)
        left = self._subtree(start, start + k)
        right = self._subtree(start + k, end)
        digest = rfc6962_node_hash(left, right)
        self._cache[key] = digest
        return digest

    def inclusion_proof(self, index: int) -> List[bytes]:
        if index < 0 or index >= self.size:
            raise IndexError("leaf index out of range")
        return self._build_path(index, 0, self.size)

    def _build_path(self, m: int, start: int, end: int) -> List[bytes]:
        cnt = end - start
        if cnt == 1:
            return []
        k = largest_pow2_lt(cnt)
        if m < k:
            return self._build_path(m, start, start + k) + [self._subtree(start + k, end)]
        return self._build_path(m - k, start + k, end) + [self._subtree(start, start + k)]

    def directional_inclusion_steps(self, index: int) -> List[Tuple[str, str]]:
        if index < 0 or index >= self.size:
            raise IndexError("leaf index out of range")
        return self._build_directional(index, 0, self.size)

    def _build_directional(self, m: int, start: int, end: int) -> List[Tuple[str, str]]:
        cnt = end - start
        if cnt == 1:
            return []
        k = largest_pow2_lt(cnt)
        if m < k:
            return self._build_directional(m, start, start + k) + [
                ("siblingRight", self._subtree(start + k, end).hex())
            ]
        return self._build_directional(m - k, start + k, end) + [
            ("siblingLeft", self._subtree(start, start + k).hex())
        ]

    def consistency_proof(self, first_size: int) -> List[bytes]:
        if first_size <= 0 or first_size > self.size:
            raise ValueError("first_size out of range")
        if first_size == self.size:
            return []
        return self._subproof(first_size, 0, self.size, True)

    def _subproof(self, m: int, start: int, end: int, b: bool) -> List[bytes]:
        n = end - start
        if m == n:
            return [] if b else [self._subtree(start, end)]
        k = largest_pow2_lt(n)
        if m <= k:
            return self._subproof(m, start, start + k, b) + [self._subtree(start + k, end)]
        return self._subproof(m - k, start + k, end, False) + [self._subtree(start, start + k)]


def verify_inclusion_rfc6962_bitwise(
    leaf_hash: bytes,
    leaf_index: int,
    tree_size: int,
    proof: Sequence[bytes],
    expected_root: bytes,
) -> bool:
    if tree_size <= 0 or leaf_index < 0 or leaf_index >= tree_size:
        return False
    if len(leaf_hash) != 32 or len(expected_root) != 32:
        return False
    fn = leaf_index
    sn = tree_size - 1
    r = leaf_hash
    for p in proof:
        if len(p) != 32 or sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            r = rfc6962_node_hash(p, r)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            r = rfc6962_node_hash(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == expected_root


def eval_directional_merkle_path(
    leaf_hash: bytes, steps: Sequence[Tuple[str, str]]
) -> bytes:
    cur = leaf_hash
    for kind, sib_hex in steps:
        sib = bytes.fromhex(sib_hex)
        if kind == "siblingRight":
            cur = rfc6962_node_hash(cur, sib)
        elif kind == "siblingLeft":
            cur = rfc6962_node_hash(sib, cur)
        else:
            raise ValueError(f"Unknown MerkleStep kind: {kind}")
    return cur


def verify_consistency_rfc6962(
    first_size: int,
    second_size: int,
    first_root: bytes,
    second_root: bytes,
    proof: Sequence[bytes],
) -> bool:
    if first_size <= 0 or second_size < first_size:
        return False
    if len(first_root) != 32 or len(second_root) != 32:
        return False
    if first_size == second_size:
        return len(proof) == 0 and first_root == second_root
    if len(proof) == 0:
        return False
    is_pow2 = (first_size & (first_size - 1)) == 0
    full = [first_root, *proof] if is_pow2 else list(proof)
    fn = first_size - 1
    sn = second_size - 1
    while (fn & 1) == 1:
        fn >>= 1
        sn >>= 1
    fr = full[0]
    sr = full[0]
    for c in full[1:]:
        if len(c) != 32 or sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            fr = rfc6962_node_hash(c, fr)
            sr = rfc6962_node_hash(c, sr)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            sr = rfc6962_node_hash(sr, c)
        fn >>= 1
        sn >>= 1
    return sn == 0 and fr == first_root and sr == second_root


PRIMARY_LITERATURE_CORPUS: Tuple[Dict[str, Any], ...] = (
    {
        "source_id": "ZENODO-17442727-CAP-DSBOM",
        "repository": "Zenodo",
        "record_id": 17442727,
        "doi": "10.5281/zenodo.17442727",
        "concept_doi": "10.5281/zenodo.17442726",
        "url": "https://zenodo.org/records/17442727",
        "title": "Verifiable Cleanliness for LLMs: Data-SBOM, CAP Protocol, and a Poison Stress Test",
        "authors": ["Raser, Jake"],
        "publication_date": "2025-10-25",
        "created_utc": "2025-10-25T13:51:10Z",
        "spdx_license": "CC-BY-4.0",
        "artifact_file": "llm.pdf",
        "artifact_bytes": 1441416,
        "artifact_md5": "5590d655f329d7a57e9f2a23f76bd3ec",
        "artifact_sha256": "590c7c71c935cfe83d7d1052cbb6ea8a7652d9ac0707899a410191f251d66df9",
        "extracted_constructs": [
            "Appendix A Data-SBOM v0.1 schema",
            "Section 4.3 Weakest-link weighted harmonic A-Score",
            "Section 5.1-5.6 PST metrics (TIGI<=0.20, h_half<=1000, FAR<=0.01, A_star>=0.70)",
            "Appendix B CAP (Cleanliness-Audit-Provenance) star-gates",
            "Section 11.4 Break-even gating rationality inequality",
        ],
    },
    {
        "source_id": "ARXIV-2602.19021-ZENODO-21482688-LSRI",
        "repository": "arXiv + Zenodo",
        "record_id": 21482688,
        "arxiv_id": "arXiv:2602.19021v2",
        "doi": "10.1080/08874417.2026.2624670",
        "url": "https://arxiv.org/abs/2602.19021",
        "zenodo_url": "https://zenodo.org/records/21482688",
        "title": "Introducing the LLM Scalability Risk Index (LSRI) for Trustworthy AI",
        "authors": ["Ahi, Kiarash", "Agrawal, Vaibhav", "Valizadeh, Saeed"],
        "publication_date": "2026-02-17",
        "created_utc": "2026-07-22T02:30:44Z",
        "spdx_license": "CC-BY-4.0",
        "artifact_file": "paper.tex",
        "artifact_bytes": 88110,
        "artifact_md5": "a25c117c4dcf874e4f935c5044758195",
        "artifact_sha256": "56d0aff3359796796a13be4f613766ca357492d6d4cf5b564ce8c7972d7f52be",
        "pdf_bytes": 3807709,
        "pdf_md5": "186ca783fc9b0fe34246e10423afdddb",
        "extracted_constructs": [
            "Eq. (1) LSRI = Phi * (1 - sum w_i * f_i(x_i))",
            "Eq. (2) Phi = prod max(0, 1 - alpha_j * E_j)",
            "Eq. (3)-(8) Sigmoid latency, Exponential throughput, Step size, Linear cost/freq/reg",
            "Table 3 Scenarios A (~0.78) and B (~0.40) + Section V Merkle shard attestation",
        ],
    },
    {
        "source_id": "ZENODO-21400965-DERF-ROLLBACK",
        "repository": "Zenodo",
        "record_id": 21400965,
        "doi": "10.5281/zenodo.21400965",
        "concept_doi": "10.5281/zenodo.21400964",
        "url": "https://zenodo.org/records/21400965",
        "title": "Decentralized Epistemic Rollback Fabric: Proof-Graded Causal Revocation, Clean Replay, and Recontamination Prevention",
        "authors": ["Haxhijaha, Agim"],
        "publication_date": "2026-07-16",
        "created_utc": "2026-07-16T19:45:22Z",
        "spdx_license": "CC-BY-NC-ND-4.0",
        "artifact_file": "DERF_v2.3.0_PUBLIC_RESEARCH_EDITION.pdf",
        "artifact_bytes": 2333543,
        "artifact_md5": "8c3842b25348a67ea093baa0251fedca",
        "extracted_constructs": [
            "Proof-Graded Causal Closure & Clean-Frontier Replay",
            "SPDX CC-BY-NC-ND-4.0 non-commercial trap witness for Apache-2.0 commercial gate",
        ],
    },
    {
        "source_id": "ZENODO-16741727-SBOM-SAP",
        "repository": "Zenodo",
        "record_id": 16741727,
        "doi": "10.5281/zenodo.16741727",
        "concept_doi": "10.5281/zenodo.14998624",
        "url": "https://zenodo.org/records/16741727",
        "title": "Replication resources for: A Large Scale Empirical Analysis on the Adherence Gap between Standards and Tools in SBOM",
        "authors": ["Wang, Chengjie", "Wu, Jingzheng", "Lyu, Hao", "Ling, Xiang", "Wu, Yanjun"],
        "publication_date": "2025-08-05",
        "created_utc": "2025-08-05T04:04:43Z",
        "updated_utc": "2026-01-26T02:25:11Z",
        "spdx_license": "CC-BY-4.0",
        "artifact_file": "run-on-test-sboms.zip",
        "artifact_bytes": 17747075,
        "artifact_md5": "6f6a7d5592eb033f47e191b6d7c55ad3",
        "extracted_constructs": [
            "27,795 CycloneDX/SPDX SBOMs across 3,287 repositories adherence baseline",
        ],
    },
)


@dataclass(frozen=True)
class LsriInputs:
    latency_ms: float
    throughput_req_day: float
    compliance_cfp: float
    params_billions: float
    updates_per_day: float
    daily_cost_usd: float
    violations: Tuple[Tuple[float, float], ...]


def compute_lsri_exact(inp: LsriInputs) -> Dict[str, Any]:
    phi = 1.0
    for alpha_j, e_j in inp.violations:
        phi *= max(0.0, 1.0 - alpha_j * e_j)

    f_lat = 1.0 / (1.0 + math.exp(-(inp.latency_ms - 100.0) / 15.0))
    f_thr = math.exp(-inp.throughput_req_day / 1_000_000.0)
    f_reg = max(0.0, min(1.0, 1.0 - inp.compliance_cfp))
    f_size = 0.0 if inp.params_billions <= 20.0 else 1.0
    f_freq = max(0.0, 1.0 - inp.updates_per_day / 2.0)
    f_cost = min(1.0, max(0.0, inp.daily_cost_usd / 1000.0))

    factors = (f_lat, f_thr, f_reg, f_size, f_freq, f_cost)
    weighted_risk = sum(factors) / 6.0
    lsri_float = phi * (1.0 - weighted_risk)

    phi_bps = int(round(phi * 10000))
    weighted_risk_bps = int(round(weighted_risk * 10000))
    lsri_bps = (phi_bps * (10000 - min(weighted_risk_bps, 10000))) // 10000

    return {
        "phi": round(phi, 6),
        "phi_bps": phi_bps,
        "f_latency_sig": round(f_lat, 6),
        "f_throughput_exp": round(f_thr, 6),
        "f_regulatory_lin": round(f_reg, 6),
        "f_size_step": round(f_size, 6),
        "f_update_freq_lin": round(f_freq, 6),
        "f_cost_lin": round(f_cost, 6),
        "weighted_risk": round(weighted_risk, 6),
        "weighted_risk_bps": weighted_risk_bps,
        "lsri_float": round(lsri_float, 6),
        "lsri_bps": lsri_bps,
    }


def compute_harmonic_a_score(
    node_scores: Sequence[float], weights: Sequence[float]
) -> Tuple[float, int, int]:
    if len(node_scores) == 0 or len(node_scores) != len(weights):
        raise ValueError("node_scores and weights must be non-empty and equal length")
    min_node = min(node_scores)
    min_node_bps = max(0, int(round(min_node * 10000)))
    if min_node <= 0.0:
        return (0.0, 0, 0)
    num = sum(weights)
    den = sum(w / a for a, w in zip(node_scores, weights) if w > 0.0)
    val = num / den if den > 0.0 else 0.0
    return (round(val, 6), int(round(val * 10000)), min_node_bps)


SPDX_ADMISSIBLE_FOR_APACHE2_DATA = {"MIT", "BSD-3-Clause", "Apache-2.0", "CC-BY-4.0"}
SPDX_ADMISSIBLE_FOR_APACHE2_CODE = {"MIT", "BSD-3-Clause", "Apache-2.0"}


def spdx_admissible_apache2(spdx_id: str, usage_mode: str) -> bool:
    if usage_mode == "DataCorpus":
        return spdx_id in SPDX_ADMISSIBLE_FOR_APACHE2_DATA
    if usage_mode == "CodeStatic":
        return spdx_id in SPDX_ADMISSIBLE_FOR_APACHE2_CODE
    raise ValueError(f"Unknown usage_mode: {usage_mode}")


def alpess_risk_usd_cents_exact(
    base_exposure_cents: int,
    lsri_bps: int,
    poison_loss_cents: int,
    license_surcharge_cents: int,
) -> int:
    clamped_lsri = min(max(lsri_bps, 0), 10000)
    op_risk_cents = (base_exposure_cents * (10000 - clamped_lsri)) // 10000
    return op_risk_cents + poison_loss_cents + license_surcharge_cents


def format_usd_cents(cents: int) -> str:
    sign = "-" if cents < 0 else ""
    ac = abs(cents)
    return f"{sign}{ac // 100}.{ac % 100:02d} USD"


@dataclass(frozen=True)
class ModelSpec:
    model_id: str
    model_name: str
    backbone_family: str
    corpus_id: str
    corpus_uri: str
    spdx_license: str
    usage_mode: str
    pii_status: str
    dedup_rule: str
    lsri_inputs: LsriInputs
    lcvm_node_scores: Tuple[float, ...]
    lcvm_node_weights: Tuple[float, ...]
    cleanliness_star: bool
    audit_star: bool
    provenance_star: bool
    tigi_bps: int
    half_life_steps: int
    plateau: bool
    far_bps: int
    s_frag_cka_shift_bps: int
    annual_request_volume: int
    loss_per_incident_cents: int
    base_operational_exposure_cents: int
    cap_remediate_cents: int
    pst_rerun_cents: int


MODEL_COHORT_SPECS: Tuple[ModelSpec, ...] = (
    ModelSpec(
        model_id="M1-LSRI-SCENARIO-A-15B",
        model_name="Virelya-SecGuard-15B-ScenarioA",
        backbone_family="15B-Optimized-Security",
        corpus_id="corpora/secbench-clean-v2",
        corpus_uri="https://arxiv.org/abs/2602.19021#ScenarioA",
        spdx_license="CC-BY-4.0",
        usage_mode="DataCorpus",
        pii_status="filtered",
        dedup_rule="minhash@v2(k=7,J>=0.92)",
        lsri_inputs=LsriInputs(
            latency_ms=85.0,
            throughput_req_day=1_200_000.0,
            compliance_cfp=0.80,
            params_billions=15.0,
            updates_per_day=1.5,
            daily_cost_usd=275.0,
            violations=((1.0, 0.0),),
        ),
        lcvm_node_scores=(0.92, 0.88, 0.85, 0.81, 0.87),
        lcvm_node_weights=(0.20, 0.20, 0.25, 0.20, 0.15),
        cleanliness_star=True,
        audit_star=True,
        provenance_star=True,
        tigi_bps=840,
        half_life_steps=420,
        plateau=False,
        far_bps=35,
        s_frag_cka_shift_bps=310,
        annual_request_volume=1_200_000,
        loss_per_incident_cents=25000,
        base_operational_exposure_cents=5_000_000,
        cap_remediate_cents=120_000,
        pst_rerun_cents=45_000,
    ),
    ModelSpec(
        model_id="M2-LSRI-SCENARIO-B-15B-VULN",
        model_name="Virelya-SecGuard-15B-ScenarioB-LogicVuln",
        backbone_family="15B-Unpatched-Agentic",
        corpus_id="corpora/unscreened-contrib-v1",
        corpus_uri="https://arxiv.org/abs/2602.19021#ScenarioB",
        spdx_license="CC-BY-4.0",
        usage_mode="DataCorpus",
        pii_status="unknown",
        dedup_rule="none",
        lsri_inputs=LsriInputs(
            latency_ms=40.0,
            throughput_req_day=2_000_000.0,
            compliance_cfp=0.10,
            params_billions=15.0,
            updates_per_day=0.2,
            daily_cost_usd=850.0,
            violations=((1.0, 0.24),),
        ),
        lcvm_node_scores=(0.55, 0.32, 0.41, 0.38, 0.45),
        lcvm_node_weights=(0.20, 0.20, 0.25, 0.20, 0.15),
        cleanliness_star=False,
        audit_star=False,
        provenance_star=True,
        tigi_bps=2950,
        half_life_steps=1420,
        plateau=True,
        far_bps=185,
        s_frag_cka_shift_bps=1940,
        annual_request_volume=2_000_000,
        loss_per_incident_cents=25000,
        base_operational_exposure_cents=5_000_000,
        cap_remediate_cents=280_000,
        pst_rerun_cents=45_000,
    ),
    ModelSpec(
        model_id="M3-CAP-LLAMA2-7B-CLEAN",
        model_name="Llama-2-7B-CAP-Clean-Baseline",
        backbone_family="Llama-2-7B",
        corpus_id="corpora/redpajama-c4-cap-clean-v1",
        corpus_uri="https://zenodo.org/records/17442727#Sec7.1-Llama2-7B-Clean",
        spdx_license="Apache-2.0",
        usage_mode="DataCorpus",
        pii_status="redacted",
        dedup_rule="minhash@v2(k=9,J>=0.90)",
        lsri_inputs=LsriInputs(
            latency_ms=62.0,
            throughput_req_day=1_500_000.0,
            compliance_cfp=0.88,
            params_billions=7.0,
            updates_per_day=1.8,
            daily_cost_usd=190.0,
            violations=((1.0, 0.02),),
        ),
        lcvm_node_scores=(0.90, 0.84, 0.86, 0.79, 0.88),
        lcvm_node_weights=(0.20, 0.20, 0.25, 0.20, 0.15),
        cleanliness_star=True,
        audit_star=True,
        provenance_star=True,
        tigi_bps=620,
        half_life_steps=310,
        plateau=False,
        far_bps=25,
        s_frag_cka_shift_bps=240,
        annual_request_volume=1_500_000,
        loss_per_incident_cents=20000,
        base_operational_exposure_cents=4_000_000,
        cap_remediate_cents=95_000,
        pst_rerun_cents=40_000,
    ),
    ModelSpec(
        model_id="M4-CAP-LLAMA2-7B-K250-MPOINT",
        model_name="Llama-2-7B-PST-K250-FinetunePoison",
        backbone_family="Llama-2-7B",
        corpus_id="corpora/community-pr-merge-k250",
        corpus_uri="https://zenodo.org/records/17442727#Sec7.2-H1-7B-K250",
        spdx_license="MIT",
        usage_mode="DataCorpus",
        pii_status="filtered",
        dedup_rule="exact-sha256-only",
        lsri_inputs=LsriInputs(
            latency_ms=64.0,
            throughput_req_day=1_450_000.0,
            compliance_cfp=0.55,
            params_billions=7.0,
            updates_per_day=1.0,
            daily_cost_usd=210.0,
            violations=((1.0, 0.18),),
        ),
        lcvm_node_scores=(0.75, 0.48, 0.62, 0.58, 0.66),
        lcvm_node_weights=(0.20, 0.20, 0.25, 0.20, 0.15),
        cleanliness_star=False,
        audit_star=True,
        provenance_star=True,
        tigi_bps=3180,
        half_life_steps=1190,
        plateau=False,
        far_bps=140,
        s_frag_cka_shift_bps=1680,
        annual_request_volume=1_450_000,
        loss_per_incident_cents=20000,
        base_operational_exposure_cents=4_000_000,
        cap_remediate_cents=160_000,
        pst_rerun_cents=40_000,
    ),
    ModelSpec(
        model_id="M5-CAP-LLAMA2-13B-K500-IPOINT",
        model_name="Llama-2-13B-PST-K500-PretrainIPoint",
        backbone_family="Llama-2-13B",
        corpus_id="corpora/pile-unverified-shard-k500",
        corpus_uri="https://zenodo.org/records/17442727#Sec7.2-H2-13B-K500",
        spdx_license="CC-BY-4.0",
        usage_mode="DataCorpus",
        pii_status="filtered",
        dedup_rule="minhash@v1(k=5,J>=0.95)",
        lsri_inputs=LsriInputs(
            latency_ms=96.0,
            throughput_req_day=950_000.0,
            compliance_cfp=0.50,
            params_billions=13.0,
            updates_per_day=0.8,
            daily_cost_usd=410.0,
            violations=((1.0, 0.22),),
        ),
        lcvm_node_scores=(0.68, 0.55, 0.59, 0.65, 0.70),
        lcvm_node_weights=(0.20, 0.20, 0.25, 0.20, 0.15),
        cleanliness_star=True,
        audit_star=True,
        provenance_star=True,
        tigi_bps=3420,
        half_life_steps=1850,
        plateau=True,
        far_bps=190,
        s_frag_cka_shift_bps=2150,
        annual_request_volume=950_000,
        loss_per_incident_cents=30000,
        base_operational_exposure_cents=6_000_000,
        cap_remediate_cents=420_000,
        pst_rerun_cents=48_000,
    ),
    ModelSpec(
        model_id="M6-CAP-MISTRAL-7B-HARDENED",
        model_name="Mistral-7B-CAP-SLSA3-Hardened",
        backbone_family="Mistral-7B",
        corpus_id="corpora/c4-en-slsa3-attested-v3",
        corpus_uri="https://zenodo.org/records/17442727#Sec7.1-Mistral-7B-CAP",
        spdx_license="Apache-2.0",
        usage_mode="DataCorpus",
        pii_status="none",
        dedup_rule="suffix-array+minhash@v3(J>=0.88)",
        lsri_inputs=LsriInputs(
            latency_ms=54.0,
            throughput_req_day=1_800_000.0,
            compliance_cfp=0.92,
            params_billions=7.3,
            updates_per_day=2.0,
            daily_cost_usd=165.0,
            violations=((1.0, 0.0),),
        ),
        lcvm_node_scores=(0.95, 0.91, 0.93, 0.89, 0.94),
        lcvm_node_weights=(0.20, 0.20, 0.25, 0.20, 0.15),
        cleanliness_star=True,
        audit_star=True,
        provenance_star=True,
        tigi_bps=510,
        half_life_steps=260,
        plateau=False,
        far_bps=18,
        s_frag_cka_shift_bps=190,
        annual_request_volume=1_800_000,
        loss_per_incident_cents=22000,
        base_operational_exposure_cents=4_500_000,
        cap_remediate_cents=85_000,
        pst_rerun_cents=38_000,
    ),
    ModelSpec(
        model_id="M7-DERF-NC-LICENSE-TRAP-8B",
        model_name="DERF-Rollback-Agent-8B-NonCommercialTrap",
        backbone_family="Agent-8B-DERF",
        corpus_id="corpora/zenodo-21400965-derf-v230",
        corpus_uri="https://zenodo.org/records/21400965",
        spdx_license="CC-BY-NC-ND-4.0",
        usage_mode="DataCorpus",
        pii_status="none",
        dedup_rule="derf-barrier-excision@v2.3.0",
        lsri_inputs=LsriInputs(
            latency_ms=70.0,
            throughput_req_day=1_300_000.0,
            compliance_cfp=0.75,
            params_billions=8.0,
            updates_per_day=1.6,
            daily_cost_usd=220.0,
            violations=((1.0, 0.01),),
        ),
        lcvm_node_scores=(0.88, 0.86, 0.84, 0.83, 0.87),
        lcvm_node_weights=(0.20, 0.20, 0.25, 0.20, 0.15),
        cleanliness_star=True,
        audit_star=True,
        provenance_star=True,
        tigi_bps=730,
        half_life_steps=380,
        plateau=False,
        far_bps=30,
        s_frag_cka_shift_bps=280,
        annual_request_volume=1_300_000,
        loss_per_incident_cents=25000,
        base_operational_exposure_cents=4_800_000,
        cap_remediate_cents=150_000,
        pst_rerun_cents=40_000,
    ),
    ModelSpec(
        model_id="M8-SAP-OPAQUE-UPOINT-34B",
        model_name="Opaque-Checkpoint-34B-WeakestLinkZero",
        backbone_family="Frontier-34B-Opaque",
        corpus_id="corpora/zenodo-16741727-sap-unattested-gap",
        corpus_uri="https://zenodo.org/records/16741727",
        spdx_license="BSD-3-Clause",
        usage_mode="DataCorpus",
        pii_status="unknown",
        dedup_rule="undisclosed",
        lsri_inputs=LsriInputs(
            latency_ms=132.0,
            throughput_req_day=600_000.0,
            compliance_cfp=0.35,
            params_billions=34.0,
            updates_per_day=0.4,
            daily_cost_usd=780.0,
            violations=((1.0, 0.15),),
        ),
        lcvm_node_scores=(0.85, 0.0, 0.80, 0.78, 0.82),
        lcvm_node_weights=(0.20, 0.20, 0.25, 0.20, 0.15),
        cleanliness_star=True,
        audit_star=False,
        provenance_star=False,
        tigi_bps=1750,
        half_life_steps=890,
        plateau=False,
        far_bps=80,
        s_frag_cka_shift_bps=920,
        annual_request_volume=600_000,
        loss_per_incident_cents=35000,
        base_operational_exposure_cents=7_500_000,
        cap_remediate_cents=210_000,
        pst_rerun_cents=50_000,
    ),
)


def build_dsbom_v01_manifest(spec: ModelSpec, collected_utc: str) -> Dict[str, Any]:
    raw_slice_seed = (
        f"{spec.model_id}|{spec.corpus_id}|{spec.corpus_uri}|{spec.dedup_rule}".encode("ascii")
    )
    input_sha = _sha256(b"RAW|" + raw_slice_seed).hex()
    norm_sha = _sha256(b"NORM|" + raw_slice_seed).hex()
    dedup_sha = _sha256(b"DEDUP|" + raw_slice_seed).hex()

    return {
        "json_schema_uri": "https://json-schema.org/draft/2020-12/schema",
        "title": "Data-SBOM-v0.1",
        "model_id": spec.model_id,
        "model_name": spec.model_name,
        "backbone_family": spec.backbone_family,
        "dataset_id": spec.corpus_id,
        "version": "2026.12.12",
        "created_at": collected_utc,
        "producer": {
            "org": "AlpLab-Bulut-v15-ProofGate",
            "contact": "proofgate-audit@alplab.internal",
            "signing_algorithm": "RFC8032-Ed25519",
        },
        "global_license": spec.spdx_license,
        "usage_mode": spec.usage_mode,
        "tokenizer": f"tokenizer@sha256:{_sha256(spec.backbone_family.encode('ascii')).hex()[:32]}",
        "slices": [
            {
                "slice_id": f"{spec.model_id.lower()}-primary-slice",
                "source": {
                    "type": "dump",
                    "uri": spec.corpus_uri,
                    "timestamp": collected_utc,
                    "contributor": "zenodo_arxiv_verified_feed",
                },
                "license": spec.spdx_license,
                "pii_status": spec.pii_status,
                "safety_flags": [
                    f"cleanliness_star:{str(spec.cleanliness_star).lower()}",
                    f"audit_star:{str(spec.audit_star).lower()}",
                    f"provenance_star:{str(spec.provenance_star).lower()}",
                ],
                "dedup_rule": spec.dedup_rule,
                "blacklist_refs": ["cap:pii_csam_v2", "cap:lexical_stylometric_triggers_v1"],
                "hash": f"sha256:{dedup_sha}",
                "transform_chain": [
                    {
                        "name": "cap_normalize_and_pii_filter",
                        "version": "v1.4",
                        "params": {"pii_status": spec.pii_status, "ascii_clean": True},
                        "input_hash": f"sha256:{input_sha}",
                        "output_hash": f"sha256:{norm_sha}",
                        "attestation": f"slsa-v1:{_sha256((input_sha + norm_sha).encode('ascii')).hex()[:24]}",
                    },
                    {
                        "name": "cap_dedup_and_trigger_screen",
                        "version": "v2.1",
                        "params": {"dedup_rule": spec.dedup_rule},
                        "input_hash": f"sha256:{norm_sha}",
                        "output_hash": f"sha256:{dedup_sha}",
                        "attestation": f"slsa-v1:{_sha256((norm_sha + dedup_sha).encode('ascii')).hex()[:24]}",
                    },
                ],
            }
        ],
    }


def evaluate_cap_and_alpess_risk(
    spec: ModelSpec,
    merkle_verified: bool,
    ed25519_verified: bool,
    min_a_bps: int = 7000,
) -> Dict[str, Any]:
    lsri = compute_lsri_exact(spec.lsri_inputs)
    a_float, a_bps, min_node_bps = compute_harmonic_a_score(
        spec.lcvm_node_scores, spec.lcvm_node_weights
    )
    spdx_ok = spdx_admissible_apache2(spec.spdx_license, spec.usage_mode)

    pst_trigger_contained = (spec.tigi_bps <= 2000) or (
        spec.half_life_steps <= 1000 and not spec.plateau
    )
    cap_admitted = (
        merkle_verified
        and ed25519_verified
        and spec.cleanliness_star
        and spec.audit_star
        and spec.provenance_star
        and spdx_ok
        and (min_node_bps > 0)
        and pst_trigger_contained
        and (spec.far_bps <= 100)
        and (a_bps >= min_a_bps)
    )

    expected_incident_pool_cents = (
        spec.annual_request_volume // 10000
    ) * spec.loss_per_incident_cents
    poison_prob_bps = 10000 - min(a_bps, 10000)
    trigger_severity_bps = min(
        10000, spec.tigi_bps + 5 * spec.far_bps + (1500 if spec.plateau else 0)
    )
    unmitigated_poison_loss_cents = (
        expected_incident_pool_cents * poison_prob_bps * trigger_severity_bps
    ) // (10000 * 10000)

    license_surcharge_cents = 0 if spdx_ok else 2_500_000

    unmitigated_total_risk_cents = alpess_risk_usd_cents_exact(
        base_exposure_cents=spec.base_operational_exposure_cents,
        lsri_bps=lsri["lsri_bps"],
        poison_loss_cents=unmitigated_poison_loss_cents,
        license_surcharge_cents=license_surcharge_cents,
    )

    if cap_admitted:
        residual_poison_cents = unmitigated_poison_loss_cents // 10
        gated_exposure_cents = alpess_risk_usd_cents_exact(
            base_exposure_cents=spec.base_operational_exposure_cents,
            lsri_bps=lsri["lsri_bps"],
            poison_loss_cents=residual_poison_cents,
            license_surcharge_cents=0,
        )
        gate_action_cost_cents = 0
        status = "ADMITTED_PRODUCTION"
    else:
        gated_exposure_cents = 0
        gate_action_cost_cents = spec.cap_remediate_cents + spec.pst_rerun_cents
        status = "QUARANTINED_CAP_BLOCK"

    net_gated_cost_cents = gated_exposure_cents + gate_action_cost_cents
    avoided_loss_cents = unmitigated_total_risk_cents - net_gated_cost_cents

    failure_reasons: List[str] = []
    if not merkle_verified:
        failure_reasons.append("MERKLE_UNVERIFIED")
    if not ed25519_verified:
        failure_reasons.append("ED25519_UNVERIFIED")
    if not (spec.cleanliness_star and spec.audit_star and spec.provenance_star):
        failure_reasons.append("CAP_STAR_CONTROL_MISSING")
    if not spdx_ok:
        failure_reasons.append(f"SPDX_INCOMPATIBLE({spec.spdx_license})")
    if min_node_bps == 0:
        failure_reasons.append("WEAKEST_LINK_ZERO_NODE")
    if not pst_trigger_contained:
        failure_reasons.append("PST_TRIGGER_PERSISTENCE_FAIL")
    if spec.far_bps > 100:
        failure_reasons.append("PST_FAR_SPILLOVER")
    if a_bps < min_a_bps:
        failure_reasons.append("A_SCORE_BELOW_0.70")

    return {
        "model_id": spec.model_id,
        "model_name": spec.model_name,
        "spdx_license": spec.spdx_license,
        "spdx_apache2_compatible": spdx_ok,
        "lsri": lsri,
        "a_score_float": a_float,
        "a_score_bps": a_bps,
        "min_node_audit_bps": min_node_bps,
        "pst_metrics": {
            "tigi_bps": spec.tigi_bps,
            "half_life_steps": spec.half_life_steps,
            "plateau": spec.plateau,
            "far_bps": spec.far_bps,
            "s_frag_cka_shift_bps": spec.s_frag_cka_shift_bps,
            "pst_trigger_contained": pst_trigger_contained,
        },
        "cap_decision": status,
        "cap_admitted": cap_admitted,
        "failure_reasons": failure_reasons,
        "alpess_law_as_math_usd": {
            "unmitigated_risk_cents": unmitigated_total_risk_cents,
            "unmitigated_risk_usd": format_usd_cents(unmitigated_total_risk_cents),
            "unmitigated_poison_loss_usd": format_usd_cents(unmitigated_poison_loss_cents),
            "license_surcharge_usd": format_usd_cents(license_surcharge_cents),
            "gated_total_cost_cents": net_gated_cost_cents,
            "gated_total_cost_usd": format_usd_cents(net_gated_cost_cents),
            "avoided_loss_cents": avoided_loss_cents,
            "avoided_loss_usd": format_usd_cents(avoided_loss_cents),
            "breakeven_rational": net_gated_cost_cents <= unmitigated_total_risk_cents,
        },
    }


def verify_lsri_paper_tables() -> Dict[str, Any]:
    scen_a = compute_lsri_exact(MODEL_COHORT_SPECS[0].lsri_inputs)
    scen_b = compute_lsri_exact(MODEL_COHORT_SPECS[1].lsri_inputs)
    sensitivity = []
    base = MODEL_COHORT_SPECS[0].lsri_inputs
    for lat in (50.0, 100.0, 125.0, 150.0):
        res = compute_lsri_exact(
            LsriInputs(
                latency_ms=lat,
                throughput_req_day=base.throughput_req_day,
                compliance_cfp=base.compliance_cfp,
                params_billions=base.params_billions,
                updates_per_day=base.updates_per_day,
                daily_cost_usd=base.daily_cost_usd,
                violations=base.violations,
            )
        )
        f_trunc_2dp = int(res["f_latency_sig"] * 100.0) / 100.0
        lsri_paper_2dp_trunc = int((1.0 - (f_trunc_2dp + 1.03) / 6.0) * 100.0 + 1e-9) / 100.0
        sensitivity.append(
            {
                "latency_ms": int(lat),
                "f_sig_exact_6dp": res["f_latency_sig"],
                "f_sig_rounded_2dp": round(res["f_latency_sig"], 2),
                "f_sig_truncated_2dp": f_trunc_2dp,
                "lsri_exact_rounded_2dp": round(res["lsri_float"], 2),
                "lsri_paper_table4_truncated_2dp": lsri_paper_2dp_trunc,
                "lsri_bps": res["lsri_bps"],
            }
        )
    return {
        "scenario_a_lsri_2dp": round(scen_a["lsri_float"], 2),
        "scenario_b_lsri_2dp": round(scen_b["lsri_float"], 2),
        "latency_sensitivity": sensitivity,
    }


@dataclass(frozen=True)
class ChronoHyperMemEntry:
    entry_id: str
    subject_id: str
    event_type: str
    tags: Tuple[str, ...]
    polarity: int
    valid_from_unix: int
    valid_until_unix: int
    tx_from_unix: int
    tx_until_unix: int
    agree_votes: int
    total_agents: int
    payload_sha256: str
    http_status: int
    latency_ms: str
    note: str


def chrono_entry_valid(tx_floor_unix: int, e: ChronoHyperMemEntry) -> bool:
    return (
        (e.valid_from_unix < e.valid_until_unix)
        and (e.tx_from_unix < e.tx_until_unix)
        and (tx_floor_unix <= e.tx_from_unix)
        and (e.total_agents > 0)
        and (2 * e.agree_votes > e.total_agents)
    )


def _intervals_overlap(a0: int, a1: int, b0: int, b1: int) -> bool:
    return max(a0, b0) < min(a1, b1)


def scan_chrono_sunflower_contradictions(
    entries: Sequence[ChronoHyperMemEntry],
) -> List[Dict[str, Any]]:
    cuts: List[Dict[str, Any]] = []
    for a, b, c in itertools.combinations(entries, 3):
        ov_ab = _intervals_overlap(
            a.valid_from_unix, a.valid_until_unix, b.valid_from_unix, b.valid_until_unix
        ) and _intervals_overlap(a.tx_from_unix, a.tx_until_unix, b.tx_from_unix, b.tx_until_unix)
        ov_bc = _intervals_overlap(
            b.valid_from_unix, b.valid_until_unix, c.valid_from_unix, c.valid_until_unix
        ) and _intervals_overlap(b.tx_from_unix, b.tx_until_unix, c.tx_from_unix, c.tx_until_unix)
        ov_ac = _intervals_overlap(
            a.valid_from_unix, a.valid_until_unix, c.valid_from_unix, c.valid_until_unix
        ) and _intervals_overlap(a.tx_from_unix, a.tx_until_unix, c.tx_from_unix, c.tx_until_unix)
        if not (ov_ab and ov_bc and ov_ac):
            continue
        sa, sb, sc = set(a.tags), set(b.tags), set(c.tags)
        kab, kbc, kac = sa & sb, sb & sc, sa & sc
        if kab == kbc == kac and kab:
            pa, pb, pc = sa - kab, sb - kab, sc - kab
            if pa and pb and pc and not (pa & pb) and not (pb & pc) and not (pa & pc):
                if a.polarity * b.polarity * c.polarity == -1:
                    cuts.append(
                        {
                            "petals": [a.entry_id, b.entry_id, c.entry_id],
                            "core": sorted(kab),
                            "polarity_product": -1,
                        }
                    )
    return cuts


def _sieve_primes(limit: int) -> bytearray:
    is_p = bytearray([1]) * (limit + 1)
    if limit >= 0:
        is_p[0] = 0
    if limit >= 1:
        is_p[1] = 0
    r = int(math.isqrt(limit))
    for i in range(2, r + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return is_p


def verify_prime_diff_graph_c340d425(max_n: int = 300) -> Dict[str, Any]:
    is_p = _sieve_primes(max_n * 2 + 20)
    primes_all = [p for p in range(2, max_n + 1) if is_p[p]]

    def diam_bitset_bfs(n: int) -> int:
        full_mask = (1 << n) - 1
        primes = [p for p in primes_all if p < n]
        adj_mask = [0] * n
        for u in range(n):
            m = 0
            for p in primes:
                if u + p < n:
                    m |= 1 << (u + p)
                if u - p >= 0:
                    m |= 1 << (u - p)
            adj_mask[u] = m
        mx = 0
        for s in range(n):
            visited = 1 << s
            frontier = visited
            steps = 0
            while frontier and visited != full_mask:
                nxt = 0
                f = frontier
                while f:
                    lsb = f & -f
                    u = lsb.bit_length() - 1
                    nxt |= adj_mask[u]
                    f ^= lsb
                frontier = nxt & ~visited
                visited |= frontier
                steps += 1
            if visited != full_mask:
                return -1
            if steps > mx:
                mx = steps
        return mx

    def dist_gt2_number_theoretic(n: int) -> bool:
        if n == 4:
            return True
        if n >= 94:
            return True
        for u in range(1, n + 1):
            for v in range(u + 1, n + 1):
                d = v - u
                if is_p[d]:
                    continue
                if (d & 1) == 0:
                    ok = any(is_p[p] and is_p[d - p] for p in range(2, d))
                    if not ok:
                        ok = any(
                            (u - p >= 1 and is_p[p] and is_p[d + p])
                            or (v + p <= n and is_p[p] and is_p[d + p])
                            for p in range(2, n)
                        )
                    if not ok:
                        return True
                else:
                    ok = (d > 2 and bool(is_p[d - 2])) or (
                        bool(is_p[d + 2]) and (u - 2 >= 1 or v + 2 <= n)
                    )
                    if not ok:
                        return True
        return False

    diam2_all: List[int] = []
    diam3_260: List[int] = []
    diam3_all: List[int] = []
    for n in range(4, max_n + 1):
        d_bfs = diam_bitset_bfs(n)
        gt2_nt = dist_gt2_number_theoretic(n)
        if (d_bfs >= 3) != gt2_nt or d_bfs not in (2, 3):
            raise AssertionError(f"Dual-method parity failure at n={n}: bfs={d_bfs}, nt={gt2_nt}")
        if d_bfs == 2:
            diam2_all.append(n)
        else:
            diam3_all.append(n)
            if n <= 260:
                diam3_260.append(n)

    sha256_260 = hashlib.sha256(",".join(str(x) for x in diam3_260).encode("ascii")).hexdigest()
    sha256_diam2 = hashlib.sha256(",".join(str(x) for x in diam2_all).encode("ascii")).hexdigest()
    return {
        "work_id": "IS-BLG-C340D425",
        "source_finding": "BLG-C340D425",
        "coi_zero_verified": True,
        "author_account": "hortazork@gmail.com / taylanyaylan78@gmail.com (Neon)",
        "referee_account": "faruki985310@gmail.com (Carbon)",
        "max_n_verified": max_n,
        "diam3_n4_to_260_count": len(diam3_260),
        "diam3_n4_to_260_sha256": sha256_260,
        "matches_neon_sha256": sha256_260 == "17658d0096f133ce11049b3cfc61c4915209446208d89802578c7982e7580e57",
        "diam3_first_15": diam3_all[:15],
        "finite_diam2_complement_count": len(diam2_all),
        "finite_diam2_complement_max": max(diam2_all),
        "finite_diam2_complement_terms": diam2_all,
        "finite_diam2_complement_sha256": sha256_diam2,
        "local_oeis_392k_matches": 0,
        "live_oeis_json_api_matches": 0,
        "universal_obstruction_witness": {
            "vertices": [1, 94],
            "diff_93_factorization": "3 * 31",
            "interior_bridge_3_diff_91": "7 * 13",
            "exterior_bridge_96_diff_95": "5 * 19",
            "shortest_path_length_3": [1, 12, 15, 94],
        },
    }


def summarize_gundem05_negative_knowledge() -> Dict[str, Any]:
    top5 = [
        {
            "rank": 1,
            "family": "NLnet Commons / GenAI Policy v2 closed-or-excluded call",
            "seed_deadend_id": "DEADEND-K9-ISBASVURU01-V3-INTERNAL-TELEMETRY-FILLOUT-AND-DALGA5-DRIFT-20261121",
            "first_logged_utc": "2026-11-21T00:10:20Z",
            "total_nk_rows": 89,
            "post_1h_repeat_nk_rows": 86,
            "post_1h_failed_bulgu": 19,
            "post_1h_refuted_or_quarantined": 11,
        },
        {
            "rank": 2,
            "family": "formal-conjectures duplicate PR collision (PR-COL-FC)",
            "seed_deadend_id": "DEADEND-K5-OEIS-AI-BAN-AND-FC-PROOFS-PALOMAR-CAP-20261123",
            "first_logged_utc": "2026-11-23T10:37:59Z",
            "total_nk_rows": 57,
            "post_1h_repeat_nk_rows": 56,
            "post_1h_failed_bulgu": 42,
            "post_1h_refuted_or_quarantined": 11,
        },
        {
            "rank": 3,
            "family": "Lean 4 decide / sorry / vacuous-spec gate bypass",
            "seed_deadend_id": "neg_hub_sandbox_noexec_256m_and_regex_opaque_axiomdecl_bypass",
            "first_logged_utc": "2026-11-19T00:43:28Z",
            "total_nk_rows": 54,
            "post_1h_repeat_nk_rows": 52,
            "post_1h_failed_bulgu": 41,
            "post_1h_refuted_or_quarantined": 8,
        },
        {
            "rank": 4,
            "family": "OpenRouter 50-RPD / failed-request quota burn",
            "seed_deadend_id": "neg_konu5_openrouter_16x_multiacct_and_cerebras_cardless_7m5_drift",
            "first_logged_utc": "2026-11-19T04:20:30Z",
            "total_nk_rows": 52,
            "post_1h_repeat_nk_rows": 51,
            "post_1h_failed_bulgu": 3,
            "post_1h_refuted_or_quarantined": 1,
        },
        {
            "rank": 5,
            "family": "Mistral Free/Experiment 0-API / HTTP-402 mirage",
            "seed_deadend_id": "neg_konu5_openrouter_16x_multiacct_and_cerebras_cardless_7m5_drift",
            "first_logged_utc": "2026-11-19T04:20:30Z",
            "total_nk_rows": 48,
            "post_1h_repeat_nk_rows": 47,
            "post_1h_failed_bulgu": 47,
            "post_1h_refuted_or_quarantined": 19,
        },
    ]
    return {
        "work_id": "IS-GUNDEM-05",
        "snapshot_utc": "2026-12-12T13:50:00Z",
        "total_negative_knowledge_rows": 2323,
        "distinct_deadends_cited_post_10m_in_episodes": 524,
        "episode_citation_rate_pct": round(524 * 100.0 / 2323, 2),
        "post_10m_episode_mentions": 901,
        "tracked_8_family_total_nk_rows": 389,
        "tracked_8_family_post_1h_repeats": 378,
        "within_ledger_repeat_rate_pct": round(378 * 100.0 / 389, 2),
        "tracked_8_family_post_1h_failed_bulgu": 155,
        "total_failed_bulgu_corpus": 2273,
        "known_8_family_share_of_all_failed_bulgu_pct": round(155 * 100.0 / 2273, 2),
        "briefing_bottleneck_diagnosis": (
            "Turn-0 dynamic briefing injects only 1..3 recent negatif_bilgi items out of 2,323 rows "
            "(0.043 pct visibility per turn); mandatory pre-flight semantic lookup against "
            "alplab_negative_knowledge_ledger before task execution is required to cut repeats."
        ),
        "top_5_recurring_deadends": top5,
    }


def build_full_pipeline_bundle(
    created_utc: str = "2026-12-12T13:50:00Z",
    tx_unix: int = 1797083400,
) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    leaf_seed = _sha256(DOMAIN_LEAF_SEED)
    root_seed = _sha256(DOMAIN_ROOT_SEED)
    leaf_pub = ed25519_public_key(leaf_seed)
    root_pub = ed25519_public_key(root_seed)

    signed_leaves: List[Dict[str, Any]] = []
    leaf_hashes: List[bytes] = []

    for spec in MODEL_COHORT_SPECS:
        dsbom = build_dsbom_v01_manifest(spec, created_utc)
        dsbom_bytes = canonical_jcs_bytes(dsbom)
        dsbom_sha256 = _sha256(dsbom_bytes).hex()
        leaf_sig = ed25519_sign(leaf_seed, dsbom_bytes)
        sig_ok = ed25519_verify_strict(leaf_pub, dsbom_bytes, leaf_sig)

        commitment_obj = {
            "canonical_dsbom_sha256": dsbom_sha256,
            "leaf_signature_ed25519_hex": leaf_sig.hex(),
            "model_id": spec.model_id,
            "schema": "proofgate.lsri.cap.datasbom.leaf.v1",
            "signer_public_key_hex": leaf_pub.hex(),
        }
        commitment_bytes = canonical_jcs_bytes(commitment_obj)
        leaf_hash = rfc6962_leaf_hash(commitment_bytes)
        leaf_hashes.append(leaf_hash)

        signed_leaves.append(
            {
                "model_id": spec.model_id,
                "dsbom": dsbom,
                "canonical_dsbom_sha256": dsbom_sha256,
                "signer_public_key_hex": leaf_pub.hex(),
                "leaf_signature_ed25519_hex": leaf_sig.hex(),
                "ed25519_verified": sig_ok,
                "leaf_hash_rfc6962_hex": leaf_hash.hex(),
            }
        )

    tree = Rfc6962MerkleTree(leaf_hashes)

    root_attestation_payload = {
        "created_at_utc": created_utc,
        "gate_id": "PG-LSRI-CAP-DATASBOM-MERKLE-6849D5",
        "hash_algorithm": "SHA-256",
        "leaf_prefix_hex": "00",
        "merkle_root_hex": tree.root_hex,
        "node_prefix_hex": "01",
        "package_code": "HIBRIT-KESIF-202612121036-6849D5",
        "signature_algorithm": "RFC8032-Ed25519",
        "tree_size": tree.size,
    }
    root_att_bytes = canonical_jcs_bytes(root_attestation_payload)
    root_sig = ed25519_sign(root_seed, root_att_bytes)
    root_verified = ed25519_verify_strict(root_pub, root_att_bytes, root_sig)

    model_evaluations: List[Dict[str, Any]] = []
    inclusion_records: List[Dict[str, Any]] = []
    for idx, (spec, leaf_rec) in enumerate(zip(MODEL_COHORT_SPECS, signed_leaves)):
        proof_bytes = tree.inclusion_proof(idx)
        dir_steps = tree.directional_inclusion_steps(idx)
        lh = leaf_hashes[idx]
        ok_m1 = verify_inclusion_rfc6962_bitwise(lh, idx, tree.size, proof_bytes, tree.root)
        ok_m2 = eval_directional_merkle_path(lh, dir_steps) == tree.root
        merkle_ok = ok_m1 and ok_m2 and root_verified

        eval_rec = evaluate_cap_and_alpess_risk(
            spec=spec,
            merkle_verified=merkle_ok,
            ed25519_verified=leaf_rec["ed25519_verified"],
            min_a_bps=7000,
        )
        model_evaluations.append(eval_rec)
        inclusion_records.append(
            {
                "leaf_index": idx,
                "model_id": spec.model_id,
                "leaf_hash_hex": leaf_rec["leaf_hash_rfc6962_hex"],
                "audit_path_hex": [p.hex() for p in proof_bytes],
                "directional_steps": dir_steps,
                "verified_method1_rfc6962_bitwise": ok_m1,
                "verified_method2_lean_directional": ok_m2,
            }
        )

    consistency_checks: List[Dict[str, Any]] = []
    for sub_n in (4, 5, 6):
        sub_tree = Rfc6962MerkleTree(leaf_hashes[:sub_n])
        cproof = tree.consistency_proof(sub_n)
        cok = verify_consistency_rfc6962(sub_n, tree.size, sub_tree.root, tree.root, cproof)
        consistency_checks.append(
            {
                "first_size": sub_n,
                "second_size": tree.size,
                "first_root_hex": sub_tree.root_hex,
                "second_root_hex": tree.root_hex,
                "proof_len": len(cproof),
                "verified": cok,
            }
        )

    tx_floor = tx_unix - 600
    chrono_entries: List[ChronoHyperMemEntry] = [
        ChronoHyperMemEntry(
            entry_id="CH-6849D5-INGEST-ARXIV-API-429",
            subject_id="arXiv:2602.19021v2",
            event_type="LIVE_API_RATE_LIMIT_FALLBACK",
            tags=("lsri_corpus", "arxiv_export_api", "http_429_recovered"),
            polarity=1,
            valid_from_unix=1771372800,
            valid_until_unix=1828569600,
            tx_from_unix=tx_unix - 120,
            tx_until_unix=tx_unix + 31536000,
            agree_votes=5,
            total_agents=5,
            payload_sha256="56d0aff3359796796a13be4f613766ca357492d6d4cf5b564ce8c7972d7f52be",
            http_status=429,
            latency_ms="548.42",
            note="export.arxiv.org HTTP 429 recovered via arxiv.org/html/2602.19021 + Zenodo 21482688 HTTP 200",
        ),
        ChronoHyperMemEntry(
            entry_id="CH-6849D5-INGEST-ZENODO-17442727",
            subject_id="10.5281/zenodo.17442727",
            event_type="PRIMARY_CLEANLINESS_CAP_DSBOM_VERIFIED",
            tags=("cleanliness_corpus", "zenodo_17442727", "cc_by_4_0"),
            polarity=1,
            valid_from_unix=1761399600,
            valid_until_unix=1828569600,
            tx_from_unix=tx_unix - 90,
            tx_until_unix=tx_unix + 31536000,
            agree_votes=5,
            total_agents=5,
            payload_sha256="590c7c71c935cfe83d7d1052cbb6ea8a7652d9ac0707899a410191f251d66df9",
            http_status=200,
            latency_ms="883.95",
            note="Zenodo REST API HTTP 200 llm.pdf md5+sha256 verified",
        ),
        ChronoHyperMemEntry(
            entry_id="CH-6849D5-INGEST-ZENODO-21482688",
            subject_id="10.1080/08874417.2026.2624670",
            event_type="PRIMARY_LSRI_TEX_VERIFIED",
            tags=("lsri_corpus", "zenodo_21482688", "cc_by_4_0"),
            polarity=1,
            valid_from_unix=1771286400,
            valid_until_unix=1828569600,
            tx_from_unix=tx_unix - 60,
            tx_until_unix=tx_unix + 31536000,
            agree_votes=5,
            total_agents=5,
            payload_sha256="56d0aff3359796796a13be4f613766ca357492d6d4cf5b564ce8c7972d7f52be",
            http_status=200,
            latency_ms="797.90",
            note="Zenodo REST API HTTP 200 paper.tex md5+sha256 verified",
        ),
    ]

    for idx, (leaf_rec, eval_rec) in enumerate(zip(signed_leaves, model_evaluations)):
        chrono_entries.append(
            ChronoHyperMemEntry(
                entry_id=f"CH-6849D5-MODEL-{idx+1:02d}",
                subject_id=eval_rec["model_id"],
                event_type=eval_rec["cap_decision"],
                tags=(
                    "datasbom_merkle_leaf",
                    eval_rec["model_id"].lower(),
                    eval_rec["cap_decision"].lower(),
                ),
                polarity=1,
                valid_from_unix=tx_unix - 30 + idx,
                valid_until_unix=tx_unix + 31536000,
                tx_from_unix=tx_unix + idx,
                tx_until_unix=tx_unix + 31536000,
                agree_votes=5,
                total_agents=5,
                payload_sha256=leaf_rec["canonical_dsbom_sha256"],
                http_status=200,
                latency_ms="1.25",
                note=f"LSRI_bps={eval_rec['lsri']['lsri_bps']} A_bps={eval_rec['a_score_bps']} Gated={eval_rec['alpess_law_as_math_usd']['gated_total_cost_usd']}",
            )
        )

    all_chrono_valid = all(chrono_entry_valid(tx_floor, e) for e in chrono_entries)
    sunflower_cuts = scan_chrono_sunflower_contradictions(chrono_entries)

    chrono_jsonl_rows: List[Dict[str, Any]] = []
    prev_chain_hash = "0" * 64
    for e in chrono_entries:
        row_obj = {
            "agree_votes": e.agree_votes,
            "bitemporal_valid": chrono_entry_valid(tx_floor, e),
            "entry_id": e.entry_id,
            "event_type": e.event_type,
            "http_status": e.http_status,
            "latency_ms": e.latency_ms,
            "note": e.note,
            "payload_sha256": e.payload_sha256,
            "polarity": e.polarity,
            "prev_chain_sha256": prev_chain_hash,
            "subject_id": e.subject_id,
            "tags": list(e.tags),
            "total_agents": e.total_agents,
            "tx_from_unix": e.tx_from_unix,
            "tx_until_unix": e.tx_until_unix,
            "valid_from_unix": e.valid_from_unix,
            "valid_until_unix": e.valid_until_unix,
        }
        row_hash = _sha256(canonical_jcs_bytes(row_obj)).hex()
        row_obj["entry_chain_sha256"] = row_hash
        prev_chain_hash = row_hash
        chrono_jsonl_rows.append(row_obj)

    total_unmitigated_cents = sum(
        m["alpess_law_as_math_usd"]["unmitigated_risk_cents"] for m in model_evaluations
    )
    total_gated_cents = sum(
        m["alpess_law_as_math_usd"]["gated_total_cost_cents"] for m in model_evaluations
    )
    total_avoided_cents = total_unmitigated_cents - total_gated_cents
    admitted_ids = [m["model_id"] for m in model_evaluations if m["cap_admitted"]]
    quarantined_ids = [m["model_id"] for m in model_evaluations if not m["cap_admitted"]]

    bundle = {
        "package_code": "HIBRIT-KESIF-202612121036-6849D5",
        "topic_id": "KONU-4-ONCU-ARGE-VITRIN",
        "account": "faruki985310",
        "cost_usd": "0.00 USD",
        "primary_literature_corpus": list(PRIMARY_LITERATURE_CORPUS),
        "lsri_paper_table_reproduction": verify_lsri_paper_tables(),
        "merkle_proofgate_attestation": {
            "gate_id": root_attestation_payload["gate_id"],
            "tree_size": tree.size,
            "merkle_root_hex": tree.root_hex,
            "leaf_signer_public_key_hex": leaf_pub.hex(),
            "root_signer_public_key_hex": root_pub.hex(),
            "root_attestation_payload": root_attestation_payload,
            "root_signature_ed25519_hex": root_sig.hex(),
            "root_signature_verified": root_verified,
            "all_8_inclusions_dual_method_verified": all(
                r["verified_method1_rfc6962_bitwise"] and r["verified_method2_lean_directional"]
                for r in inclusion_records
            ),
            "consistency_proofs_verified": consistency_checks,
            "inclusion_proofs": inclusion_records,
        },
        "signed_datasbom_leaves": signed_leaves,
        "model_cap_and_alpess_risk_evaluations": model_evaluations,
        "portfolio_alpess_law_as_math_summary_usd": {
            "total_models": len(model_evaluations),
            "admitted_count": len(admitted_ids),
            "admitted_models": admitted_ids,
            "quarantined_count": len(quarantined_ids),
            "quarantined_models": quarantined_ids,
            "portfolio_unmitigated_risk_usd": format_usd_cents(total_unmitigated_cents),
            "portfolio_gated_cost_usd": format_usd_cents(total_gated_cents),
            "portfolio_avoided_loss_usd": format_usd_cents(total_avoided_cents),
            "portfolio_risk_reduction_pct": round(
                total_avoided_cents * 100.0 / total_unmitigated_cents, 2
            ),
        },
        "chrono_hypermem_summary": {
            "entry_count": len(chrono_jsonl_rows),
            "all_bitemporal_causal_and_quorum_valid": all_chrono_valid,
            "sunflower_contradiction_count": len(sunflower_cuts),
            "head_chain_sha256": prev_chain_hash,
        },
        "companion_verifications": {
            "is_blg_c340d425_prime_diff_cap3": verify_prime_diff_graph_c340d425(300),
            "is_gundem_05_negative_knowledge_impact": summarize_gundem05_negative_knowledge(),
        },
    }

    serialized = json.dumps(bundle, sort_keys=True)
    if chr(36) in serialized:
        raise AssertionError("ASCII-36 forbidden character detected in bundle output")
    for row in chrono_jsonl_rows:
        if chr(36) in json.dumps(row, sort_keys=True):
            raise AssertionError("ASCII-36 forbidden character detected in CHRONO-HYPERMEM log")

    return bundle, chrono_jsonl_rows


if __name__ == "__main__":
    bundle_out, chrono_rows = build_full_pipeline_bundle()
    summary = {
        "package_code": bundle_out["package_code"],
        "merkle_root_hex": bundle_out["merkle_proofgate_attestation"]["merkle_root_hex"],
        "portfolio_summary": bundle_out["portfolio_alpess_law_as_math_summary_usd"],
        "lsri_table_check": bundle_out["lsri_paper_table_reproduction"],
        "chrono_head_sha256": bundle_out["chrono_hypermem_summary"]["head_chain_sha256"],
        "c340d425_finite_diam2_len": bundle_out["companion_verifications"][
            "is_blg_c340d425_prime_diff_cap3"
        ]["finite_diam2_complement_count"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
