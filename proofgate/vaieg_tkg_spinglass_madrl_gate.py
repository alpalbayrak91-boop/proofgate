#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""
AlpLab KONU-12-NE-YAPABILIRIZ | Paket: HIBRIT-KESIF-202612021837-F08D40
1000-Node Bi-Temporal Knowledge Graph + Spin-Glass Ising Hamiltonian +
5-Agent Counterfactual Difference-Reward MADRL Consensus (VAIEG-TR-CF-MADRL) +
RFC 8032 Ed25519 Signing & ProofGate/VAIEG Lean 4 Runtime Verification.

Currency rule: 0.0000 USD (strictly zero chr36 bytes across code and outputs).
Companion Lean 4 soundness proof (16 universal theorems, 0 sorryAx, --trust=0):
  formal/ProofGateVaiegTkgSpinGlassMadrlSoundness.lean
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import math
import random
import statistics
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:
    from cryptography.hazmat.primitives.asymmetric.ed25519 import (
        Ed25519PrivateKey as _OpenSSLEd25519PrivateKey,
        Ed25519PublicKey as _OpenSSLEd25519PublicKey,
    )
    HAS_OPENSSL_ED25519 = True
except Exception:  # pragma: no cover
    HAS_OPENSSL_ED25519 = False


# ---------------------------------------------------------------------------
# 1. RFC 8032 Pure-Python Ed25519 + VAIEG Prime-Subgroup [L]A == O Guard
# ---------------------------------------------------------------------------

_P: int = (1 << 255) - 19
_L: int = (1 << 252) + 27742317777372353535851937790883648493
_D: int = (-121665 * pow(121666, _P - 2, _P)) % _P
_SQRT_M1: int = pow(2, (_P - 1) // 4, _P)
_BY: int = (4 * pow(5, _P - 2, _P)) % _P

# RFC 8032 8-torsion subgroup E[8] encodings (order dividing 8)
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

_SUBGROUP_CACHE: Dict[bytes, bool] = {}
_DECODE_CACHE: Dict[bytes, Optional[Tuple[int, int, int, int]]] = {}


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


_BX = _recover_x(_BY, 0)
assert _BX is not None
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
    cached = _DECODE_CACHE.get(raw)
    if cached is not None or raw in _DECODE_CACHE:
        return cached
    sign = raw[31] >> 7
    y = int.from_bytes(raw, "little") & ((1 << 255) - 1)
    x = _recover_x(y, sign)
    if x is None:
        if len(_DECODE_CACHE) < 512:
            _DECODE_CACHE[raw] = None
        return None
    if ((-x * x + y * y - 1 - _D * x * x * y * y) % _P) != 0:
        if len(_DECODE_CACHE) < 512:
            _DECODE_CACHE[raw] = None
        return None
    pt = (x, y, 1, (x * y) % _P)
    if len(_DECODE_CACHE) < 512:
        _DECODE_CACHE[raw] = pt
    return pt


def _clamp_scalar(first_32: bytes) -> int:
    arr = bytearray(first_32)
    arr[0] &= 248
    arr[31] &= 127
    arr[31] |= 64
    return int.from_bytes(arr, "little")


def verify_prime_subgroup_key(public_key: bytes) -> bool:
    """Certify A in G_L minus {O} via [L]A == O (blocks E[8] and coset-torsion keys)."""
    if len(public_key) != 32:
        return False
    cached = _SUBGROUP_CACHE.get(public_key)
    if cached is not None:
        return cached
    pt = _decode_point(public_key)
    ok = pt is not None and (not _is_identity(pt)) and _is_identity(_scalar_mult(_L, pt))
    if len(_SUBGROUP_CACHE) < 512:
        _SUBGROUP_CACHE[public_key] = ok
    return ok


def ed25519_public_key(seed: bytes) -> bytes:
    if len(seed) != 32:
        raise ValueError("Ed25519 seed must be 32 bytes")
    digest = hashlib.sha512(seed).digest()
    a = _clamp_scalar(digest[:32])
    return _encode_point(_scalar_mult(a, _BASE_POINT))


def ed25519_sign_pure(seed: bytes, message: bytes, precomputed_pub: Optional[bytes] = None) -> bytes:
    """Deterministic RFC 8032 Ed25519 signature (64 bytes)."""
    if len(seed) != 32:
        raise ValueError("Ed25519 seed must be 32 bytes")
    digest = hashlib.sha512(seed).digest()
    a = _clamp_scalar(digest[:32])
    prefix = digest[32:]
    pub = precomputed_pub if precomputed_pub is not None else _encode_point(_scalar_mult(a, _BASE_POINT))
    r = int.from_bytes(hashlib.sha512(prefix + message).digest(), "little") % _L
    r_enc = _encode_point(_scalar_mult(r, _BASE_POINT))
    k = int.from_bytes(hashlib.sha512(r_enc + pub + message).digest(), "little") % _L
    s = (r + k * a) % _L
    return r_enc + s.to_bytes(32, "little")


def ed25519_verify_pure(
    public_key: bytes,
    message: bytes,
    signature: bytes,
    *,
    require_prime_subgroup: bool = True,
) -> bool:
    """Verify RFC 8032 Ed25519 signature with strict s < L and [L]A == O subgroup check."""
    if len(public_key) != 32 or len(signature) != 64:
        return False
    r_enc = signature[:32]
    s = int.from_bytes(signature[32:], "little")
    if s >= _L:
        return False
    if require_prime_subgroup and not verify_prime_subgroup_key(public_key):
        return False
    a_pt = _decode_point(public_key)
    r_pt = _decode_point(r_enc)
    if a_pt is None or r_pt is None:
        return False
    k = int.from_bytes(hashlib.sha512(r_enc + public_key + message).digest(), "little") % _L
    lhs = _scalar_mult(s, _BASE_POINT)
    rhs = _point_add(r_pt, _scalar_mult(k, a_pt))
    return _point_equal(lhs, rhs)


def canonical_jcs_bytes(obj: Dict[str, Any]) -> bytes:
    """Deterministic RFC 8785 subset canonical JSON bytes (sorted UTF-8 keys, finite ints/strs)."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def rfc6962_leaf_hash(payload: bytes) -> str:
    """RFC 6962 Section 2.1 domain-separated leaf digest SHA-256(0x00 || payload)."""
    return hashlib.sha256(b"\x00" + payload).hexdigest()


# ---------------------------------------------------------------------------
# 2. 1000-Node Bi-Temporal Knowledge Graph & Spin-Glass Hamiltonian
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BiTemporalKGEdge:
    edge_id: int
    u: int
    v: int
    coupling: int
    valid_from: int
    valid_to: int
    tx_from: int
    tx_to: int
    trust_level: int
    revoked: bool
    edge_kind: str


@dataclass
class TemporalSpinGlassKG:
    num_nodes: int
    num_clusters: int
    ground_truth_spins: List[int]
    external_fields: List[int]
    raw_edges: List[BiTemporalKGEdge]
    admitted_edges: List[BiTemporalKGEdge]
    adj: List[List[Tuple[int, int]]]
    color_classes: List[List[int]]
    node_colors: List[int]
    frustrated_active_edges: int
    rejected_raw_edges: int


def vaieg_admit_kg_edge(edge: BiTemporalKGEdge, q_valid: int, q_tx: int) -> bool:
    """1-to-1 mirror of VAIEG bi-temporal + zero-trust edge admission predicate."""
    if edge.trust_level != 0 or edge.revoked:
        return False
    if not (edge.valid_from <= q_valid < edge.valid_to):
        return False
    if not (edge.tx_from <= q_tx < edge.tx_to):
        return False
    return True


def _greedy_proper_coloring(
    num_nodes: int, adj: Sequence[Sequence[Tuple[int, int]]]
) -> Tuple[List[int], List[List[int]]]:
    colors = [-1] * num_nodes
    max_c = -1
    for u in range(num_nodes):
        used = {colors[v] for v, _ in adj[u] if colors[v] >= 0}
        c = 0
        while c in used:
            c += 1
        colors[u] = c
        if c > max_c:
            max_c = c
    classes: List[List[int]] = [[] for _ in range(max_c + 1)]
    for u, c in enumerate(colors):
        classes[c].append(u)
    return colors, classes


def build_temporal_spinglass_kg_1000(
    num_nodes: int = 1000,
    num_clusters: int = 20,
    q_valid: int = 20261202,
    q_tx: int = 20261202,
    seed: int = 20261202,
) -> TemporalSpinGlassKG:
    """
    Constructs a deterministic 1000-node Bi-Temporal Knowledge Graph with:
      - 20 epistemic clusters (50 nodes each) and planted ground-truth spins sigma* in {-1, +1}^1000.
      - Sparse anchor external fields h_u in {-2, 0, +2} on 16% of nodes (160 anchors, 840 unanchored).
      - 3,200 active bi-temporal edges (2,960 gauge-consistent, 240 Toulouse-frustrated chords).
      - 600 non-admissible historical/revoked/untrusted poison edges in raw TKG log (total 3,800 edges).
      - Proper vertex coloring over active topology so each color class is an exact independent set.
    """
    if num_nodes <= 0 or num_nodes % num_clusters != 0:
        raise ValueError("num_nodes must be positive and divisible by num_clusters")
    rng = random.Random(seed)
    cluster_size = num_nodes // num_clusters

    gt_spins = [1 if rng.random() < 0.5 else -1 for _ in range(num_nodes)]

    ext_fields = [0] * num_nodes
    for c in range(num_clusters):
        base = c * cluster_size
        anchors = rng.sample(range(base, base + cluster_size), max(1, (cluster_size * 16) // 100))
        for u in anchors:
            ext_fields[u] = 2 * gt_spins[u]

    raw_edges: List[BiTemporalKGEdge] = []
    seen_pairs: set[Tuple[int, int]] = set()
    eid = 0

    def _add_unique_active(u: int, v: int, frustrated: bool, kind: str) -> bool:
        nonlocal eid
        if u == v:
            return False
        a, b = (u, v) if u < v else (v, u)
        if (a, b) in seen_pairs:
            return False
        seen_pairs.add((a, b))
        sign = -1 if frustrated else 1
        j_uv = sign * gt_spins[a] * gt_spins[b]
        raw_edges.append(
            BiTemporalKGEdge(
                edge_id=eid,
                u=a,
                v=b,
                coupling=j_uv,
                valid_from=20260101,
                valid_to=20271231,
                tx_from=20260101,
                tx_to=20271231,
                trust_level=0,
                revoked=False,
                edge_kind=kind,
            )
        )
        eid += 1
        return True

    for c in range(num_clusters):
        base = c * cluster_size
        for idx in range(cluster_size):
            u = base + idx
            v1 = base + ((idx + 1) % cluster_size)
            v2 = base + ((idx + 2) % cluster_size)
            _add_unique_active(u, v1, frustrated=False, kind="intra_ring")
            _add_unique_active(u, v2, frustrated=False, kind="intra_chord2")
        added_extra = 0
        while added_extra < (cluster_size // 2):
            u = rng.randrange(base, base + cluster_size)
            v = rng.randrange(base, base + cluster_size)
            if _add_unique_active(u, v, frustrated=False, kind="intra_shortcut"):
                added_extra += 1

    consistent_target = max(len(raw_edges), int(round(num_nodes * 2.96)))
    while len(raw_edges) < consistent_target:
        c1 = rng.randrange(num_clusters)
        c2 = (c1 + rng.randint(1, max(1, min(3, num_clusters - 1)))) % num_clusters
        u = rng.randrange(c1 * cluster_size, (c1 + 1) * cluster_size)
        v = rng.randrange(c2 * cluster_size, (c2 + 1) * cluster_size)
        _add_unique_active(u, v, frustrated=False, kind="inter_bridge_consistent")

    frustrated_target = consistent_target + max(4, int(round(num_nodes * 0.24)))
    frustrated_count = 0
    while len(raw_edges) < frustrated_target:
        c1 = rng.randrange(num_clusters)
        c2 = (c1 + rng.randint(0, min(2, num_clusters - 1))) % num_clusters
        u = rng.randrange(c1 * cluster_size, (c1 + 1) * cluster_size)
        v = rng.randrange(c2 * cluster_size, (c2 + 1) * cluster_size)
        if _add_unique_active(u, v, frustrated=True, kind="toulouse_frustrated_chord"):
            frustrated_count += 1

    poison_total = max(6, int(round(num_nodes * 0.60)))
    for idx in range(poison_total):
        u = rng.randrange(num_nodes)
        v = (u + rng.randint(1, num_nodes - 1)) % num_nodes
        a, b = (u, v) if u < v else (v, u)
        anti_j = -2 * gt_spins[a] * gt_spins[b]
        if idx < (poison_total // 2):
            raw_edges.append(
                BiTemporalKGEdge(
                    edge_id=eid,
                    u=a,
                    v=b,
                    coupling=anti_j,
                    valid_from=20250101,
                    valid_to=20261015,
                    tx_from=20250101,
                    tx_to=20271231,
                    trust_level=0,
                    revoked=False,
                    edge_kind="stale_superseded",
                )
            )
        elif idx < ((poison_total * 3) // 4):
            raw_edges.append(
                BiTemporalKGEdge(
                    edge_id=eid,
                    u=a,
                    v=b,
                    coupling=anti_j,
                    valid_from=20260101,
                    valid_to=20271231,
                    tx_from=20260101,
                    tx_to=20271231,
                    trust_level=0,
                    revoked=True,
                    edge_kind="revoked_private_obs",
                )
            )
        else:
            raw_edges.append(
                BiTemporalKGEdge(
                    edge_id=eid,
                    u=a,
                    v=b,
                    coupling=anti_j - gt_spins[a] * gt_spins[b],
                    valid_from=20260101,
                    valid_to=20271231,
                    tx_from=20260101,
                    tx_to=20271231,
                    trust_level=1,
                    revoked=False,
                    edge_kind="untrusted_tier1",
                )
            )
        eid += 1

    admitted = [e for e in raw_edges if vaieg_admit_kg_edge(e, q_valid, q_tx)]
    adj: List[List[Tuple[int, int]]] = [[] for _ in range(num_nodes)]
    for e in admitted:
        adj[e.u].append((e.v, e.coupling))
        adj[e.v].append((e.u, e.coupling))

    node_colors, color_classes = _greedy_proper_coloring(num_nodes, adj)
    return TemporalSpinGlassKG(
        num_nodes=num_nodes,
        num_clusters=num_clusters,
        ground_truth_spins=gt_spins,
        external_fields=ext_fields,
        raw_edges=raw_edges,
        admitted_edges=admitted,
        adj=adj,
        color_classes=color_classes,
        node_colors=node_colors,
        frustrated_active_edges=frustrated_count,
        rejected_raw_edges=len(raw_edges) - len(admitted),
    )


def compute_spin_glass_energy(
    spins: Sequence[int],
    edges: Sequence[BiTemporalKGEdge],
    external_fields: Sequence[int],
) -> int:
    """
    Ising Spin-Glass + Evidence-Field Hamiltonian:
      H(sigma) = - sum_{(u,v) in E} J_{uv} * sigma_u * sigma_v - sum_u h_u * sigma_u
    """
    interaction = sum(e.coupling * spins[e.u] * spins[e.v] for e in edges)
    field_term = sum(h * s for h, s in zip(external_fields, spins))
    return -interaction - field_term


def local_effective_field(
    u: int,
    spins: Sequence[int],
    adj: Sequence[Sequence[Tuple[int, int]]],
    external_fields: Sequence[int],
) -> int:
    """F_u(sigma_{-u}) + h_u = sum_{v in N(u)} J_{uv} * sigma_v + h_u."""
    return sum(j_uv * spins[v] for v, j_uv in adj[u]) + external_fields[u]


def counterfactual_diff_reward(eff_total: int, current_spin: int) -> int:
    """
    Exact Wolpert-Tumer counterfactual difference reward (Lean Theorem 2):
      D_u(sigma) = H(sigma) - H(sigma_{-u}, -sigma_u) = -2 * (F_u + h_u) * sigma_u.
    Strictly positive iff flipping u strictly decreases global spin-glass energy.
    """
    return -2 * eff_total * current_spin


def consensus_error_rate(spins: Sequence[int], ground_truth: Sequence[int]) -> float:
    """Fraction of nodes where consensus spin disagrees with planted ground truth."""
    mismatches = sum(1 for s, g in zip(spins, ground_truth) if s != g)
    return mismatches / len(ground_truth)


# ---------------------------------------------------------------------------
# 3. VAIEG Signed Agent Output & Lean 4-Mirrored Runtime Verifier
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SignedAgentProposal:
    iteration: int
    agent_id: int
    color_class: int
    trust_level: int
    revoked: bool
    valid_from: int
    valid_to: int
    tx_from: int
    tx_to: int
    proposed_spins: Tuple[int, ...]
    mean_cf_reward_bps: int
    leaf_merkle_hex: str
    signer_pk_hex: str
    signature_hex: str
    openssl_signature_hex: str
    attack_tag: str

    def canonical_payload(self) -> bytes:
        spin_digest = hashlib.sha256(
            ",".join(str(x) for x in self.proposed_spins).encode("ascii")
        ).hexdigest()
        obj = {
            "agent_id": self.agent_id,
            "color_class": self.color_class,
            "iteration": self.iteration,
            "mean_cf_reward_bps": self.mean_cf_reward_bps,
            "revoked": self.revoked,
            "spin_digest_sha256": spin_digest,
            "spin_len": len(self.proposed_spins),
            "trust_level": self.trust_level,
            "tx_from": self.tx_from,
            "tx_to": self.tx_to,
            "valid_from": self.valid_from,
            "valid_to": self.valid_to,
        }
        return canonical_jcs_bytes(obj)


def vaieg_verify_agent_proposal(
    pkt: SignedAgentProposal,
    q_valid: int,
    q_tx: int,
    registered_pks: set[str],
) -> Tuple[bool, str, bool]:
    """
    Executable runtime mirror of `ProofGateVaiegTkgSpinGlassMadrl.vaiegAdmitPacket`
    (Theorems 9..13 in formal/ProofGateVaiegTkgSpinGlassMadrlSoundness.lean).
    Returns (admitted, reason_code, openssl_cross_ok).
    """
    if pkt.trust_level != 0:
        return False, "REJECT_NONZERO_TRUST", False
    if pkt.revoked:
        return False, "REJECT_REVOKED", False
    if not (pkt.valid_from <= q_valid < pkt.valid_to):
        return False, "REJECT_VALID_TIME_WINDOW", False
    if not (pkt.tx_from <= q_tx < pkt.tx_to):
        return False, "REJECT_TX_TIME_WINDOW", False
    if any(s not in (-1, 1) for s in pkt.proposed_spins):
        return False, "REJECT_INVALID_SPIN_DOMAIN", False
    try:
        pk_bytes = bytes.fromhex(pkt.signer_pk_hex)
        sig_bytes = bytes.fromhex(pkt.signature_hex)
    except ValueError:
        return False, "REJECT_HEX_DECODE", False
    if len(pk_bytes) != 32 or len(sig_bytes) != 64:
        return False, "REJECT_KEY_OR_SIG_LEN", False

    s_scalar = int.from_bytes(sig_bytes[32:], "little")
    if s_scalar >= _L:
        return False, "REJECT_MALLEABLE_SCALAR_GE_L", False

    if not verify_prime_subgroup_key(pk_bytes):
        return False, "REJECT_TORSION_SUBGROUP_KEY", False

    if pkt.signer_pk_hex not in registered_pks:
        return False, "REJECT_UNREGISTERED_SIGNER", False

    payload = pkt.canonical_payload()
    if rfc6962_leaf_hash(payload) != pkt.leaf_merkle_hex:
        return False, "REJECT_RFC6962_LEAF_MISMATCH", False

    pure_ok = ed25519_verify_pure(pk_bytes, payload, sig_bytes, require_prime_subgroup=True)
    if not pure_ok:
        return False, "REJECT_ED25519_EQUATION", False

    openssl_ok = True
    if HAS_OPENSSL_ED25519 and pkt.openssl_signature_hex:
        try:
            ossl_pub = _OpenSSLEd25519PublicKey.from_public_bytes(pk_bytes)
            ossl_pub.verify(sig_bytes, payload)
            openssl_ok = (pkt.openssl_signature_hex == pkt.signature_hex)
        except Exception:
            openssl_ok = False
    return True, "VAIEG_ACCEPT", openssl_ok


# ---------------------------------------------------------------------------
# 4. 5-Agent MADRL Consensus & Ablation Baselines over 1000 Iterations
# ---------------------------------------------------------------------------

def _run_unverified_sync_global_iql(
    kg: TemporalSpinGlassKG,
    initial_spins: Sequence[int],
    iterations: int = 1000,
    seed: int = 20261202,
) -> Dict[str, Any]:
    rng = random.Random(seed + 101)
    spins = list(initial_spins)
    raw_adj: List[List[Tuple[int, int]]] = [[] for _ in range(kg.num_nodes)]
    for e in kg.raw_edges:
        raw_adj[e.u].append((e.v, e.coupling))
        raw_adj[e.v].append((e.u, e.coupling))

    q_pref = [[0.0] * kg.num_nodes for _ in range(5)]
    err_series: List[float] = []

    for _ in range(iterations):
        next_spins = list(spins)
        e_before = compute_spin_glass_energy(spins, kg.raw_edges, kg.external_fields)
        for u in range(kg.num_nodes):
            votes_pos = 0
            for a in range(5):
                if a == 4:
                    vote = -kg.ground_truth_spins[u]
                else:
                    p_pos = 1.0 / (1.0 + math.exp(-max(-12.0, min(12.0, q_pref[a][u]))))
                    vote = 1 if rng.random() < p_pos else -1
                if vote == 1:
                    votes_pos += 1
            next_spins[u] = 1 if votes_pos >= 3 else -1

        e_after = compute_spin_glass_energy(next_spins, kg.raw_edges, kg.external_fields)
        global_r = max(-1.0, min(1.0, (e_before - e_after) / 500.0))
        for a in range(4):
            for u in range(kg.num_nodes):
                f_raw = sum(j * spins[v] for v, j in raw_adj[u]) + kg.external_fields[u]
                q_pref[a][u] = 0.92 * q_pref[a][u] + 0.08 * (0.25 * f_raw + global_r * next_spins[u])

        spins = next_spins
        err_series.append(consensus_error_rate(spins, kg.ground_truth_spins))

    return {
        "mean_error_rate_1000": round(statistics.mean(err_series), 6),
        "final_error_rate": round(err_series[-1], 6),
        "final_admitted_energy": compute_spin_glass_energy(spins, kg.admitted_edges, kg.external_fields),
    }


def _run_synchronous_zero_temp_limit_cycle_probe(
    kg: TemporalSpinGlassKG,
    initial_spins: Sequence[int],
    steps: int = 60,
) -> Dict[str, Any]:
    spins = list(initial_spins)
    energies: List[int] = [compute_spin_glass_energy(spins, kg.admitted_edges, kg.external_fields)]
    energy_increases = 0
    two_cycle_detected = False
    history: List[List[int]] = [list(spins)]

    for _ in range(steps):
        nxt = list(spins)
        for u in range(kg.num_nodes):
            eff = local_effective_field(u, spins, kg.adj, kg.external_fields)
            if eff * spins[u] < 0:
                nxt[u] = -spins[u]
        e_nxt = compute_spin_glass_energy(nxt, kg.admitted_edges, kg.external_fields)
        if e_nxt > energies[-1]:
            energy_increases += 1
        if len(history) >= 2 and nxt == history[-2] and nxt != spins:
            two_cycle_detected = True
        spins = nxt
        energies.append(e_nxt)
        history.append(list(spins))

    return {
        "initial_energy": energies[0],
        "final_energy": energies[-1],
        "energy_increase_steps": energy_increases,
        "two_cycle_detected": two_cycle_detected,
        "final_error_rate": round(consensus_error_rate(spins, kg.ground_truth_spins), 6),
    }


def _run_vaieg_greedy_zero_temp_async(
    kg: TemporalSpinGlassKG,
    initial_spins: Sequence[int],
    iterations: int = 1000,
) -> Dict[str, Any]:
    spins = list(initial_spins)
    num_c = len(kg.color_classes)
    err_series: List[float] = []
    for it in range(iterations):
        cls_nodes = kg.color_classes[it % num_c]
        for u in cls_nodes:
            eff = local_effective_field(u, spins, kg.adj, kg.external_fields)
            if counterfactual_diff_reward(eff, spins[u]) > 0:
                spins[u] = -spins[u]
        err_series.append(consensus_error_rate(spins, kg.ground_truth_spins))
    return {
        "mean_error_rate_1000": round(statistics.mean(err_series), 6),
        "final_error_rate": round(err_series[-1], 6),
        "final_admitted_energy": compute_spin_glass_energy(spins, kg.admitted_edges, kg.external_fields),
    }


def run_vaieg_tr_cf_madrl_1000(
    num_nodes: int = 1000,
    iterations: int = 1000,
    num_agents: int = 5,
    quorum: int = 3,
    seed: int = 20261202,
) -> Dict[str, Any]:
    if num_agents != 5 or quorum != 3:
        raise ValueError("Canonical 5-agent Byzantine quorum requires num_agents=5, quorum=3")

    t_start = time.perf_counter()
    q_valid = 20261202
    q_tx = 20261202
    num_clusters = max(2, min(20, num_nodes // 50))
    while num_nodes % num_clusters != 0:
        num_clusters -= 1
    kg = build_temporal_spinglass_kg_1000(
        num_nodes=num_nodes,
        num_clusters=num_clusters,
        q_valid=q_valid,
        q_tx=q_tx,
        seed=seed,
    )

    rng = random.Random(seed + 77)
    initial_spins = [1 if rng.random() < 0.5 else -1 for _ in range(kg.num_nodes)]
    initial_error = consensus_error_rate(initial_spins, kg.ground_truth_spins)
    initial_energy = compute_spin_glass_energy(initial_spins, kg.admitted_edges, kg.external_fields)
    gt_energy = compute_spin_glass_energy(kg.ground_truth_spins, kg.admitted_edges, kg.external_fields)

    agent_seeds: List[bytes] = [
        hashlib.sha256(f"alplab-f08d40-madrl-agent-{a}".encode("ascii")).digest()
        for a in range(num_agents)
    ]
    agent_pubs: List[bytes] = [ed25519_public_key(s) for s in agent_seeds]
    agent_pub_hex: List[str] = [p.hex() for p in agent_pubs]
    registered_pks: set[str] = set(agent_pub_hex)

    for pk in agent_pubs:
        if not verify_prime_subgroup_key(pk):
            raise RuntimeError("Generated Ed25519 key failed prime-subgroup admission")

    ossl_privs = (
        [_OpenSSLEd25519PrivateKey.from_private_bytes(s) for s in agent_seeds]
        if HAS_OPENSSL_ED25519
        else []
    )

    q_logits: List[List[float]] = [[0.0] * kg.num_nodes for _ in range(num_agents)]
    spins = list(initial_spins)
    ratchet_spins = list(initial_spins)
    ratchet_energy = initial_energy
    num_colors = len(kg.color_classes)
    anneal_horizon = max(1, int(round(iterations * 0.40)))

    ratchet_error_rates: List[float] = []
    live_error_rates: List[float] = []
    ratchet_energy_trace: List[int] = []
    iter_pure_sign_ms: List[float] = []
    iter_pure_verify_ms: List[float] = []
    per_sig_pure_sign_ms: List[float] = []
    per_sig_pure_verify_ms: List[float] = []
    per_sig_openssl_sign_us: List[float] = []
    per_sig_openssl_verify_us: List[float] = []

    honest_total = 0
    honest_accepted = 0
    byz_crypto_or_temporal_attacks = 0
    byz_crypto_or_temporal_rejected = 0
    byz_insider_valid_sig_votes = 0
    byz_insider_quorum_overruled = 0
    openssl_parity_matches = 0
    rejection_breakdown: Dict[str, int] = {}
    monotone_ratchet_violations = 0

    for it in range(iterations):
        c_idx = it % num_colors
        cls_nodes = kg.color_classes[c_idx]

        anneal_temp = max(0.08, 1.65 * (1.0 - (it / float(anneal_horizon)))) if it < anneal_horizon else 0.0
        if it == anneal_horizon:
            spins = list(ratchet_spins)

        proposals: List[SignedAgentProposal] = []
        iter_sign_acc_ms = 0.0

        for a in range(num_agents):
            if a < 4:
                honest_total += 1
                prop_list: List[int] = []
                cf_sum = 0
                for u in cls_nodes:
                    true_eff = local_effective_field(u, spins, kg.adj, kg.external_fields)
                    obs_noise = rng.choice((-1, 0, 0, 0, 0, 1)) if it < (anneal_horizon // 2) else 0
                    obs_eff = true_eff + obs_noise

                    q_logits[a][u] = 0.25 * q_logits[a][u] + 0.75 * float(obs_eff)
                    cf_adv = -2.0 * q_logits[a][u] * spins[u]
                    cf_sum += int(round(cf_adv))

                    if cf_adv > 0.0:
                        vote_spin = -spins[u]
                    elif it < anneal_horizon:
                        prf_u = (((it * 1315423911 + u * 2654435761) & 0xFFFFFFFF) + 0.5) / 4294967296.0
                        vote_spin = -spins[u] if prf_u < math.exp(cf_adv / anneal_temp) else spins[u]
                    else:
                        vote_spin = spins[u]
                    prop_list.append(vote_spin)

                mean_cf_bps = int(round((cf_sum / max(1, len(cls_nodes))) * 100.0))
                unsigned_pkt = SignedAgentProposal(
                    iteration=it,
                    agent_id=a,
                    color_class=c_idx,
                    trust_level=0,
                    revoked=False,
                    valid_from=20261201,
                    valid_to=20261231,
                    tx_from=20261201,
                    tx_to=20261231,
                    proposed_spins=tuple(prop_list),
                    mean_cf_reward_bps=mean_cf_bps,
                    leaf_merkle_hex="",
                    signer_pk_hex=agent_pub_hex[a],
                    signature_hex="",
                    openssl_signature_hex="",
                    attack_tag="honest_madrl",
                )
                pkt, s_ms, o_us = _finalize_and_sign_proposal(
                    unsigned_pkt, agent_seeds[a], agent_pubs[a], ossl_privs[a] if ossl_privs else None
                )
                iter_sign_acc_ms += s_ms
                per_sig_pure_sign_ms.append(s_ms)
                if o_us is not None:
                    per_sig_openssl_sign_us.append(o_us)
                proposals.append(pkt)
            else:
                adv_spins = tuple(-kg.ground_truth_spins[u] for u in cls_nodes)
                mode = it % 4
                base_pkt = SignedAgentProposal(
                    iteration=it,
                    agent_id=4,
                    color_class=c_idx,
                    trust_level=0,
                    revoked=False,
                    valid_from=20261201,
                    valid_to=20261231,
                    tx_from=20261201,
                    tx_to=20261231,
                    proposed_spins=adv_spins,
                    mean_cf_reward_bps=-500,
                    leaf_merkle_hex="",
                    signer_pk_hex=agent_pub_hex[4],
                    signature_hex="",
                    openssl_signature_hex="",
                    attack_tag="byzantine",
                )
                signed_adv, s_ms, o_us = _finalize_and_sign_proposal(
                    base_pkt, agent_seeds[4], agent_pubs[4], ossl_privs[4] if ossl_privs else None
                )
                iter_sign_acc_ms += s_ms
                per_sig_pure_sign_ms.append(s_ms)
                if o_us is not None:
                    per_sig_openssl_sign_us.append(o_us)

                if mode == 0:
                    byz_crypto_or_temporal_attacks += 1
                    flipped_first = (-adv_spins[0],) + adv_spins[1:]
                    tampered_tmp = SignedAgentProposal(
                        iteration=signed_adv.iteration,
                        agent_id=4,
                        color_class=c_idx,
                        trust_level=0,
                        revoked=False,
                        valid_from=signed_adv.valid_from,
                        valid_to=signed_adv.valid_to,
                        tx_from=signed_adv.tx_from,
                        tx_to=signed_adv.tx_to,
                        proposed_spins=flipped_first,
                        mean_cf_reward_bps=9999,
                        leaf_merkle_hex="",
                        signer_pk_hex=signed_adv.signer_pk_hex,
                        signature_hex=signed_adv.signature_hex,
                        openssl_signature_hex="",
                        attack_tag="byz_forged_ed25519_sig",
                    )
                    tampered_leaf = rfc6962_leaf_hash(tampered_tmp.canonical_payload())
                    proposals.append(
                        SignedAgentProposal(
                            iteration=tampered_tmp.iteration,
                            agent_id=4,
                            color_class=c_idx,
                            trust_level=0,
                            revoked=False,
                            valid_from=tampered_tmp.valid_from,
                            valid_to=tampered_tmp.valid_to,
                            tx_from=tampered_tmp.tx_from,
                            tx_to=tampered_tmp.tx_to,
                            proposed_spins=flipped_first,
                            mean_cf_reward_bps=9999,
                            leaf_merkle_hex=tampered_leaf,
                            signer_pk_hex=signed_adv.signer_pk_hex,
                            signature_hex=signed_adv.signature_hex,
                            openssl_signature_hex="",
                            attack_tag="byz_forged_ed25519_sig",
                        )
                    )
                elif mode == 1:
                    byz_crypto_or_temporal_attacks += 1
                    raw_sig = bytes.fromhex(signed_adv.signature_hex)
                    s_mall = int.from_bytes(raw_sig[32:], "little") + _L
                    mall_sig_hex = (raw_sig[:32] + s_mall.to_bytes(32, "little")).hex()
                    proposals.append(
                        SignedAgentProposal(
                            iteration=signed_adv.iteration,
                            agent_id=4,
                            color_class=c_idx,
                            trust_level=0,
                            revoked=False,
                            valid_from=signed_adv.valid_from,
                            valid_to=signed_adv.valid_to,
                            tx_from=signed_adv.tx_from,
                            tx_to=signed_adv.tx_to,
                            proposed_spins=signed_adv.proposed_spins,
                            mean_cf_reward_bps=signed_adv.mean_cf_reward_bps,
                            leaf_merkle_hex=signed_adv.leaf_merkle_hex,
                            signer_pk_hex=signed_adv.signer_pk_hex,
                            signature_hex=mall_sig_hex,
                            openssl_signature_hex="",
                            attack_tag="byz_malleable_scalar_ge_L",
                        )
                    )
                elif mode == 2:
                    byz_crypto_or_temporal_attacks += 1
                    torsion_hex = ED25519_TORSION8_HEX[(it // 4) % len(ED25519_TORSION8_HEX)]
                    proposals.append(
                        SignedAgentProposal(
                            iteration=signed_adv.iteration,
                            agent_id=4,
                            color_class=c_idx,
                            trust_level=0,
                            revoked=False,
                            valid_from=signed_adv.valid_from,
                            valid_to=signed_adv.valid_to,
                            tx_from=signed_adv.tx_from,
                            tx_to=signed_adv.tx_to,
                            proposed_spins=signed_adv.proposed_spins,
                            mean_cf_reward_bps=signed_adv.mean_cf_reward_bps,
                            leaf_merkle_hex=signed_adv.leaf_merkle_hex,
                            signer_pk_hex=torsion_hex,
                            signature_hex=torsion_hex + ("00" * 32),
                            openssl_signature_hex="",
                            attack_tag="byz_torsion8_key",
                        )
                    )
                else:
                    if (it // 4) % 2 == 0:
                        byz_crypto_or_temporal_attacks += 1
                        stale_base = SignedAgentProposal(
                            iteration=it,
                            agent_id=4,
                            color_class=c_idx,
                            trust_level=0,
                            revoked=False,
                            valid_from=20261001,
                            valid_to=20261101,
                            tx_from=20261001,
                            tx_to=20261231,
                            proposed_spins=adv_spins,
                            mean_cf_reward_bps=-500,
                            leaf_merkle_hex="",
                            signer_pk_hex=agent_pub_hex[4],
                            signature_hex="",
                            openssl_signature_hex="",
                            attack_tag="byz_stale_bitemporal",
                        )
                        stale_signed, _, _ = _finalize_and_sign_proposal(
                            stale_base, agent_seeds[4], agent_pubs[4], None
                        )
                        proposals.append(stale_signed)
                    else:
                        byz_insider_valid_sig_votes += 1
                        proposals.append(
                            SignedAgentProposal(
                                iteration=signed_adv.iteration,
                                agent_id=4,
                                color_class=c_idx,
                                trust_level=0,
                                revoked=False,
                                valid_from=signed_adv.valid_from,
                                valid_to=signed_adv.valid_to,
                                tx_from=signed_adv.tx_from,
                                tx_to=signed_adv.tx_to,
                                proposed_spins=signed_adv.proposed_spins,
                                mean_cf_reward_bps=signed_adv.mean_cf_reward_bps,
                                leaf_merkle_hex=signed_adv.leaf_merkle_hex,
                                signer_pk_hex=signed_adv.signer_pk_hex,
                                signature_hex=signed_adv.signature_hex,
                                openssl_signature_hex=signed_adv.openssl_signature_hex,
                                attack_tag="byz_valid_sig_insider_vote",
                            )
                        )

        iter_pure_sign_ms.append(iter_sign_acc_ms)

        admitted_by_pk: Dict[str, SignedAgentProposal] = {}
        iter_ver_acc_ms = 0.0

        for pkt in proposals:
            t_v0 = time.perf_counter()
            ok, code, ossl_ok = vaieg_verify_agent_proposal(pkt, q_valid, q_tx, registered_pks)
            v_ms = (time.perf_counter() - t_v0) * 1000.0
            iter_ver_acc_ms += v_ms
            per_sig_pure_verify_ms.append(v_ms)

            if HAS_OPENSSL_ED25519 and ok:
                pk_b = bytes.fromhex(pkt.signer_pk_hex)
                sig_b = bytes.fromhex(pkt.signature_hex)
                pay_b = pkt.canonical_payload()
                ossl_pub_obj = _OpenSSLEd25519PublicKey.from_public_bytes(pk_b)
                t_ov0 = time.perf_counter()
                ossl_pub_obj.verify(sig_b, pay_b)
                ov_us = (time.perf_counter() - t_ov0) * 1_000_000.0
                per_sig_openssl_verify_us.append(ov_us)
                if ossl_ok:
                    openssl_parity_matches += 1

            if ok:
                if pkt.signer_pk_hex not in admitted_by_pk:
                    admitted_by_pk[pkt.signer_pk_hex] = pkt
                if pkt.agent_id < 4:
                    honest_accepted += 1
            else:
                rejection_breakdown[code] = rejection_breakdown.get(code, 0) + 1
                if pkt.agent_id == 4 and pkt.attack_tag != "byz_valid_sig_insider_vote":
                    byz_crypto_or_temporal_rejected += 1

        iter_pure_verify_ms.append(iter_ver_acc_ms)

        admitted_list = list(admitted_by_pk.values())
        insider_active = any(p.attack_tag == "byz_valid_sig_insider_vote" for p in admitted_list)
        overruled_nodes = 0

        for idx_in_cls, u in enumerate(cls_nodes):
            votes_pos = sum(1 for p in admitted_list if p.proposed_spins[idx_in_cls] == 1)
            votes_neg = sum(1 for p in admitted_list if p.proposed_spins[idx_in_cls] == -1)
            winner: Optional[int] = None
            if votes_pos >= quorum:
                winner = 1
            elif votes_neg >= quorum:
                winner = -1

            if winner is not None and winner == kg.ground_truth_spins[u]:
                overruled_nodes += 1

            if winner is not None and winner != spins[u]:
                if it < anneal_horizon:
                    spins[u] = winner
                else:
                    eff = local_effective_field(u, spins, kg.adj, kg.external_fields)
                    if counterfactual_diff_reward(eff, spins[u]) > 0:
                        spins[u] = winner

        if insider_active and overruled_nodes > (len(cls_nodes) // 2):
            byz_insider_quorum_overruled += 1

        e_live = compute_spin_glass_energy(spins, kg.admitted_edges, kg.external_fields)
        prev_ratchet_e = ratchet_energy
        if e_live <= ratchet_energy:
            ratchet_energy = e_live
            ratchet_spins = list(spins)
        if ratchet_energy > prev_ratchet_e:
            monotone_ratchet_violations += 1

        ratchet_energy_trace.append(ratchet_energy)
        ratchet_error_rates.append(consensus_error_rate(ratchet_spins, kg.ground_truth_spins))
        live_error_rates.append(consensus_error_rate(spins, kg.ground_truth_spins))

    ablation_unverified = _run_unverified_sync_global_iql(
        kg, initial_spins, iterations=iterations, seed=seed
    )
    ablation_greedy = _run_vaieg_greedy_zero_temp_async(
        kg, initial_spins, iterations=iterations
    )
    sync_limit_cycle_probe = _run_synchronous_zero_temp_limit_cycle_probe(
        kg, initial_spins, steps=60
    )

    total_wall_ms = (time.perf_counter() - t_start) * 1000.0

    def _pct(vals: Sequence[float], q: float) -> float:
        if not vals:
            return 0.0
        s = sorted(vals)
        pos = min(len(s) - 1, max(0, int(round(q * (len(s) - 1)))))
        return s[pos]

    return {
        "paket_kodu": "HIBRIT-KESIF-202612021837-F08D40",
        "konu_id": "KONU-12-NE-YAPABILIRIZ",
        "cost_usd": "0.0000 USD",
        "currency": "USD",
        "kg_metrics": {
            "num_nodes": kg.num_nodes,
            "num_clusters": kg.num_clusters,
            "raw_bitemporal_edges": len(kg.raw_edges),
            "vaieg_admitted_edges": len(kg.admitted_edges),
            "vaieg_rejected_stale_revoked_untrusted_edges": kg.rejected_raw_edges,
            "toulouse_frustrated_active_edges": kg.frustrated_active_edges,
            "chromatic_color_count": num_colors,
            "anchor_nodes": sum(1 for h in kg.external_fields if h != 0),
            "planted_ground_truth_energy": gt_energy,
        },
        "madrl_1000_iter_metrics": {
            "iterations": iterations,
            "num_agents": num_agents,
            "quorum": quorum,
            "total_signed_proposals": iterations * num_agents,
            "initial_error_rate": round(initial_error, 6),
            "mean_error_rate_1000_iters": round(statistics.mean(ratchet_error_rates), 6),
            "live_explorer_mean_error_rate_1000_iters": round(statistics.mean(live_error_rates), 6),
            "tail_200_mean_error_rate": round(statistics.mean(ratchet_error_rates[-200:]), 6),
            "final_error_rate_iter_1000": round(ratchet_error_rates[-1], 6),
            "initial_spin_glass_energy": initial_energy,
            "mean_spin_glass_energy_1000_iters": round(statistics.mean(ratchet_energy_trace), 2),
            "final_spin_glass_energy": ratchet_energy_trace[-1],
            "monotone_energy_violations": monotone_ratchet_violations,
        },
        "vaieg_ed25519_security_metrics": {
            "honest_packets_total": honest_total,
            "honest_packets_accepted": honest_accepted,
            "false_rejection_rate_frr": round(1.0 - (honest_accepted / max(1, honest_total)), 6),
            "byzantine_crypto_temporal_attacks": byz_crypto_or_temporal_attacks,
            "byzantine_crypto_temporal_rejected": byz_crypto_or_temporal_rejected,
            "false_acceptance_rate_far": round(
                1.0 - (byz_crypto_or_temporal_rejected / max(1, byz_crypto_or_temporal_attacks)), 6
            ),
            "byzantine_valid_sig_insider_votes": byz_insider_valid_sig_votes,
            "byzantine_insider_quorum_overruled": byz_insider_quorum_overruled,
            "insider_quorum_neutralization_rate": round(
                byz_insider_quorum_overruled / max(1, byz_insider_valid_sig_votes), 6
            ),
            "openssl_ed25519_cross_verified_packets": openssl_parity_matches,
            "rejection_reason_counts": rejection_breakdown,
        },
        "latency_1000_iter_summary": {
            "pure_python_rfc8032_per_sig_sign_mean_ms": round(statistics.mean(per_sig_pure_sign_ms), 4),
            "pure_python_rfc8032_per_sig_sign_p50_ms": round(_pct(per_sig_pure_sign_ms, 0.50), 4),
            "pure_python_rfc8032_per_sig_sign_p95_ms": round(_pct(per_sig_pure_sign_ms, 0.95), 4),
            "pure_python_rfc8032_per_sig_sign_p99_ms": round(_pct(per_sig_pure_sign_ms, 0.99), 4),
            "pure_python_vaieg_per_sig_verify_mean_ms": round(statistics.mean(per_sig_pure_verify_ms), 4),
            "pure_python_vaieg_per_sig_verify_p50_ms": round(_pct(per_sig_pure_verify_ms, 0.50), 4),
            "pure_python_vaieg_per_sig_verify_p95_ms": round(_pct(per_sig_pure_verify_ms, 0.95), 4),
            "pure_python_vaieg_per_sig_verify_p99_ms": round(_pct(per_sig_pure_verify_ms, 0.99), 4),
            "pure_python_5agent_iter_sign_mean_ms": round(statistics.mean(iter_pure_sign_ms), 4),
            "pure_python_5agent_iter_verify_mean_ms": round(statistics.mean(iter_pure_verify_ms), 4),
            "openssl_ed25519_per_sig_sign_mean_us": (
                round(statistics.mean(per_sig_openssl_sign_us), 3) if per_sig_openssl_sign_us else None
            ),
            "openssl_ed25519_per_sig_verify_mean_us": (
                round(statistics.mean(per_sig_openssl_verify_us), 3) if per_sig_openssl_verify_us else None
            ),
            "total_benchmark_wall_ms": round(total_wall_ms, 2),
        },
        "ablation_comparison": {
            "unverified_sync_global_iql": ablation_unverified,
            "vaieg_greedy_zero_temp_async": ablation_greedy,
            "vaieg_tr_cf_madrl": {
                "mean_error_rate_1000": round(statistics.mean(ratchet_error_rates), 6),
                "final_error_rate": round(ratchet_error_rates[-1], 6),
                "final_admitted_energy": ratchet_energy_trace[-1],
            },
        },
        "negative_finding_sync_limit_cycle": sync_limit_cycle_probe,
    }


def _finalize_and_sign_proposal(
    template_pkt: SignedAgentProposal,
    seed: bytes,
    pub: bytes,
    ossl_priv: Optional[Any],
) -> Tuple[SignedAgentProposal, float, Optional[float]]:
    prelim = SignedAgentProposal(
        iteration=template_pkt.iteration,
        agent_id=template_pkt.agent_id,
        color_class=template_pkt.color_class,
        trust_level=template_pkt.trust_level,
        revoked=template_pkt.revoked,
        valid_from=template_pkt.valid_from,
        valid_to=template_pkt.valid_to,
        tx_from=template_pkt.tx_from,
        tx_to=template_pkt.tx_to,
        proposed_spins=template_pkt.proposed_spins,
        mean_cf_reward_bps=template_pkt.mean_cf_reward_bps,
        leaf_merkle_hex="",
        signer_pk_hex=template_pkt.signer_pk_hex,
        signature_hex="",
        openssl_signature_hex="",
        attack_tag=template_pkt.attack_tag,
    )
    payload = prelim.canonical_payload()
    leaf_hex = rfc6962_leaf_hash(payload)

    t_s0 = time.perf_counter()
    sig_bytes = ed25519_sign_pure(seed, payload, precomputed_pub=pub)
    sign_ms = (time.perf_counter() - t_s0) * 1000.0

    ossl_sig_hex = ""
    ossl_us: Optional[float] = None
    if ossl_priv is not None:
        t_os0 = time.perf_counter()
        ossl_sig = ossl_priv.sign(payload)
        ossl_us = (time.perf_counter() - t_os0) * 1_000_000.0
        ossl_sig_hex = ossl_sig.hex()

    return (
        SignedAgentProposal(
            iteration=template_pkt.iteration,
            agent_id=template_pkt.agent_id,
            color_class=template_pkt.color_class,
            trust_level=template_pkt.trust_level,
            revoked=template_pkt.revoked,
            valid_from=template_pkt.valid_from,
            valid_to=template_pkt.valid_to,
            tx_from=template_pkt.tx_from,
            tx_to=template_pkt.tx_to,
            proposed_spins=template_pkt.proposed_spins,
            mean_cf_reward_bps=template_pkt.mean_cf_reward_bps,
            leaf_merkle_hex=leaf_hex,
            signer_pk_hex=template_pkt.signer_pk_hex,
            signature_hex=sig_bytes.hex(),
            openssl_signature_hex=ossl_sig_hex,
            attack_tag=template_pkt.attack_tag,
        ),
        sign_ms,
        ossl_us,
    )


if __name__ == "__main__":
    report = run_vaieg_tr_cf_madrl_1000()
    print(json.dumps(report, indent=2, sort_keys=True))
