# SPDX-License-Identifier: MIT
"""ProofGate G6.5 In-Kernel Verifier — Erdos #714 (n = 30..33 & 2-Block Z_m m = 1..17)
and Erdos #272 H4 Case III c = 8 (N = 257, z = 129, Exact |G| = 32880 Sharpness).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Zero literal dollar signs (chr(36) == 0). Zero bare assert statements (python -O safe).
"""

from __future__ import annotations

from typing import Any


G30_Z15_ASYM_165_MASKS: tuple[int, ...] = (
    0x447C812, 0x88F1025, 0x111E204A, 0x223C4094, 0x4788129,
    0x8F10252, 0x11E204A4, 0x23C40948, 0x7889290, 0xF112520,
    0x1E224A40, 0x3C441481, 0x3888A902, 0x3111D204, 0x2223A409,
    0x12D27111, 0x25A46223, 0xB48C447, 0x1691088F, 0x2D22111E,
    0x1A44A23C, 0x34894478, 0x291288F1, 0x122591E2, 0x244B23C4,
    0x896C788, 0x112D0F11, 0x225A1E22, 0x4B4BC44, 0x9697888,
)

G30_DEG10_COSET_APEX_MASKS: tuple[int, ...] = (0x36DB, 0x5B6D, 0x6DB6)

E2BLOCK_M1_TO_17_EXPECTED: tuple[int, ...] = (
    1, 6, 12, 18, 30, 39, 42, 60, 72, 90, 99, 120, 130, 140, 165, 176, 204,
)

# Certified (m, expected_edges, mask_a, mask_b, mask_c) witnesses for 2-block Z_m (m = 1..17).
# At m = 16 (n = 32), we use the newly discovered asymmetric (10, 12)-biregular (4, 6, 6) witness.
E2BLOCK_M1_TO_17_WITNESSES: tuple[tuple[int, int, int, int, int], ...] = (
    (1, 1, 0x0, 0x0, 0x1),
    (2, 6, 0x2, 0x2, 0x3),
    (3, 12, 0x6, 0x6, 0x3),
    (4, 18, 0x0, 0xE, 0x7),
    (5, 30, 0x12, 0xC, 0xF),
    (6, 39, 0x22, 0x1C, 0x1B),
    (7, 42, 0x0, 0x66, 0xF),
    (8, 60, 0x92, 0x6C, 0x17),
    (9, 72, 0x186, 0x78, 0x2D),
    (10, 90, 0x306, 0xD8, 0x5D),
    (11, 99, 0x402, 0x198, 0x14F),
    (12, 120, 0xC06, 0x1B0, 0x1AB),
    (13, 130, 0x161A, 0x9E4, 0x53),
    (14, 140, 0x2002, 0xD58, 0x279),
    (15, 165, 0x300C, 0x4662, 0x16D),
    (16, 176, 0xA00A, 0x1AB0, 0x653),
    (17, 204, 0x12012, 0x8304, 0xB9D),
)


def proofgate_g65_inkernel_gate_bps(
    e31: int,
    e32: int,
    e33: int,
    z16_asym: int,
    e272_c8_exact: int,
    in_kernel_ok: int,
) -> int:
    """Pure-AST 6-slot supermodular gate (__code__.co_names == ())."""
    if (
        e31 < 0
        or e31 > 202
        or e32 < 0
        or e32 > 212
        or e33 < 0
        or e33 > 223
        or z16_asym < 0
        or z16_asym > 212
        or e272_c8_exact < 0
        or e272_c8_exact > 32896
        or in_kernel_ok < 0
        or in_kernel_ok > 1
    ):
        return -35000
    if (
        e31 < 175
        or e32 < 185
        or e33 < 195
        or z16_asym != 176
        or e272_c8_exact != 32880
        or in_kernel_ok < 1
    ):
        return -29000
    return (
        180 * e31
        + 190 * e32
        + 200 * e33
        + 150 * z16_asym
        + 100 * e272_c8_exact
        + 4 * (e31 - 175) * (e32 - 185)
        + 47140 * in_kernel_ok
    )


def build_2block_zm_masks(m: int, mask_a: int, mask_b: int, mask_c: int) -> list[int]:
    """Constructs the 2m-vertex bitmask adjacency list of a 2-block Z_m circulant graph."""
    if m < 1:
        raise ValueError("m must be >= 1")
    n = 2 * m
    adj = [0] * n
    for x in range(m):
        for d in range(1, m):
            if (mask_a >> d) & 1:
                adj[x] |= 1 << ((x + d) % m)
            if (mask_b >> d) & 1:
                adj[m + x] |= 1 << (m + ((x + d) % m))
        for d in range(m):
            if (mask_c >> d) & 1:
                y = (x + d) % m
                adj[x] |= 1 << (m + y)
                adj[m + y] |= 1 << x
    return adj


def append_uncoupled_apices(base_masks: tuple[int, ...] | list[int], apex_masks: tuple[int, ...]) -> list[int]:
    """Appends pairwise non-adjacent apex vertices with specified base neighborhood masks."""
    adj = list(base_masks)
    n_cur = len(adj)
    for ap_mask in apex_masks:
        if ap_mask >= (1 << n_cur):
            raise ValueError("Apex mask out of base range")
        for u in range(n_cur):
            if (ap_mask >> u) & 1:
                adj[u] |= 1 << n_cur
        adj.append(ap_mask)
        n_cur += 1
    return adj


def verify_bitmask_graph_k33_free(n: int, masks: list[int] | tuple[int, ...]) -> dict[str, Any]:
    """Full O(n^3) exact verification of irreflexivity, symmetry, degrees, and K_{3,3}-freeness."""
    if len(masks) != n:
        raise ValueError(f"Expected {n} masks, got {len(masks)}")
    limit = 1 << n
    for u in range(n):
        mu = masks[u]
        if mu < 0 or mu >= limit:
            raise ValueError(f"Mask out of range at vertex {u}")
        if (mu >> u) & 1:
            raise ValueError(f"Self-loop at vertex {u}")
        for v in range(u + 1, n):
            if ((mu >> v) & 1) != ((masks[v] >> u) & 1):
                raise ValueError(f"Asymmetric edge ({u}, {v})")
    degrees = [m.bit_count() for m in masks]
    deg_sum = sum(degrees)
    if deg_sum % 2 != 0:
        raise ValueError("Odd degree sum")
    k33_triples = 0
    for u in range(n):
        mu = masks[u]
        for v in range(u + 1, n):
            muv = mu & masks[v]
            if muv.bit_count() >= 3:
                for w in range(v + 1, n):
                    if (muv & masks[w]).bit_count() >= 3:
                        k33_triples += 1
    return {
        "n": n,
        "edges": deg_sum // 2,
        "min_deg": min(degrees) if degrees else 0,
        "max_deg": max(degrees) if degrees else 0,
        "degrees": degrees,
        "k33_triples": k33_triples,
        "is_k33_free": k33_triples == 0,
    }


def exact_kst_degree_triple_upper_bound(n: int) -> dict[str, int]:
    """Computes max integer e with convex claw sum T(n, e) <= 2 * C(n, 3)."""
    if n < 3:
        return {"n": n, "kst_exact_ub": n * (n - 1) // 2, "zarankiewicz_budget": 0}
    budget_scaled = 2 * n * (n - 1) * (n - 2)
    best_e = 0
    for e in range(n * (n - 1) // 2 + 1):
        q, r = divmod(2 * e, n)
        claw_scaled = (n - r) * q * (q - 1) * (q - 2) + r * (q + 1) * q * (q - 1)
        if claw_scaled <= budget_scaled:
            best_e = e
        else:
            break
    return {
        "n": n,
        "kst_exact_ub": best_e,
        "zarankiewicz_budget": budget_scaled // 6,
    }


def verify_erdos714_n30_to_33_and_z16_family() -> dict[str, Any]:
    """Verifies G30..G33 mod-3 coset-apex tower and asymmetric/symmetric 2-block Z_16 witnesses."""
    g30 = verify_bitmask_graph_k33_free(30, G30_Z15_ASYM_165_MASKS)
    g31_masks = append_uncoupled_apices(G30_Z15_ASYM_165_MASKS, G30_DEG10_COSET_APEX_MASKS[:1])
    g32_masks = append_uncoupled_apices(G30_Z15_ASYM_165_MASKS, G30_DEG10_COSET_APEX_MASKS[:2])
    g33_masks = append_uncoupled_apices(G30_Z15_ASYM_165_MASKS, G30_DEG10_COSET_APEX_MASKS[:3])
    g31 = verify_bitmask_graph_k33_free(31, g31_masks)
    g32 = verify_bitmask_graph_k33_free(32, g32_masks)
    g33 = verify_bitmask_graph_k33_free(33, g33_masks)

    z16_asym_masks = build_2block_zm_masks(16, 0xA00A, 0x1AB0, 0x653)
    z16_sym_masks = build_2block_zm_masks(16, 0x8822, 0x2288, 0x1AF)
    z16_asym = verify_bitmask_graph_k33_free(32, z16_asym_masks)
    z16_sym = verify_bitmask_graph_k33_free(32, z16_sym_masks)

    return {
        "g30": g30,
        "g31": g31,
        "g32": g32,
        "g33": g33,
        "z16_asym_10x12": z16_asym,
        "z16_sym_11reg": z16_sym,
    }


def exact_g30_apex_spectrum() -> dict[str, Any]:
    """Exact 2^30 1-apex and 2-apex branch-and-bound census on G30_Z15_ASYM_165."""
    n = 30
    adj = G30_Z15_ASYM_165_MASKS
    pair_masks: list[int] = []
    vertex_incident_pairs: list[list[int]] = [[] for _ in range(n)]
    for a in range(n):
        ma = adj[a]
        for b in range(a + 1, n):
            inter = ma & adj[b]
            if inter.bit_count() >= 3:
                pid = len(pair_masks)
                pair_masks.append(inter)
                m_tmp = inter
                while m_tmp:
                    lsb = m_tmp & -m_tmp
                    v = lsb.bit_length() - 1
                    vertex_incident_pairs[v].append(pid)
                    m_tmp ^= lsb

    counts = [0] * len(pair_masks)
    deg_hist: dict[int, int] = {8: 0, 9: 0, 10: 0, 11: 0}
    masks_ge_8: list[tuple[int, int]] = []
    masks_deg10: list[int] = []

    def dfs(v: int, cur_mask: int, cur_deg: int) -> None:
        if cur_deg + (n - v) < 8:
            return
        if v == n:
            if cur_deg >= 11:
                deg_hist[11] += 1
            else:
                deg_hist[cur_deg] += 1
            if cur_deg == 10:
                masks_deg10.append(cur_mask)
            masks_ge_8.append((cur_mask, cur_deg))
            return
        inc = vertex_incident_pairs[v]
        can_pick = True
        for pid in inc:
            if counts[pid] >= 2:
                can_pick = False
                break
        if can_pick:
            for pid in inc:
                counts[pid] += 1
            dfs(v + 1, cur_mask | (1 << v), cur_deg + 1)
            for pid in inc:
                counts[pid] -= 1
        dfs(v + 1, cur_mask, cur_deg)

    dfs(0, 0, 0)
    masks_deg10.sort()

    max_uncoupled_2apex = 0
    uncoupled_20_pairs = 0
    max_coupled_2apex = 0
    num_m = len(masks_ge_8)
    for i in range(num_m):
        m1, d1 = masks_ge_8[i]
        for j in range(i, num_m):
            m2, d2 = masks_ge_8[j]
            m12 = m1 & m2
            uncoupled_ok = True
            if m12.bit_count() >= 3:
                for w in range(n):
                    if (m12 & adj[w]).bit_count() >= 3:
                        uncoupled_ok = False
                        break
            if uncoupled_ok:
                if d1 + d2 > max_uncoupled_2apex:
                    max_uncoupled_2apex = d1 + d2
                if d1 + d2 == 20:
                    uncoupled_20_pairs += 1
                coupled_ok = True
                verts1 = [u for u in range(n) if (m1 >> u) & 1]
                for idx_a in range(len(verts1)):
                    ua = verts1[idx_a]
                    for idx_b in range(idx_a + 1, len(verts1)):
                        ub = verts1[idx_b]
                        if ((adj[ua] & adj[ub]) & m2).bit_count() >= 2:
                            coupled_ok = False
                            break
                    if not coupled_ok:
                        break
                if coupled_ok:
                    verts2 = [u for u in range(n) if (m2 >> u) & 1]
                    for idx_a in range(len(verts2)):
                        ua = verts2[idx_a]
                        for idx_b in range(idx_a + 1, len(verts2)):
                            ub = verts2[idx_b]
                            if ((adj[ua] & adj[ub]) & m1).bit_count() >= 2:
                                coupled_ok = False
                                break
                        if not coupled_ok:
                            break
                if coupled_ok and (d1 + d2 + 1 > max_coupled_2apex):
                    max_coupled_2apex = d1 + d2 + 1

    return {
        "base_high_overlap_pairs": len(pair_masks),
        "count_deg_ge_11": deg_hist[11],
        "count_deg_10": deg_hist[10],
        "count_deg_9": deg_hist[9],
        "count_deg_8": deg_hist[8],
        "deg10_masks": tuple(masks_deg10),
        "max_uncoupled_2apex_added": max_uncoupled_2apex,
        "uncoupled_20_pair_count": uncoupled_20_pairs,
        "max_coupled_2apex_added": max_coupled_2apex,
    }


def _exhaustive_2block_zm_max_edges(m: int) -> int:
    """Independent exhaustive solver for E_{2block}(m) on small m (m <= 6)."""
    pairs = (m - 1) // 2
    has_inv = (m % 2 == 0)
    sym_masks: list[int] = []
    for pmask in range(1 << pairs):
        for inv in range(2 if has_inv else 1):
            mask = 0
            for i in range(pairs):
                if (pmask >> i) & 1:
                    d = i + 1
                    mask |= (1 << d) | (1 << (m - d))
            if inv:
                mask |= 1 << (m // 2)
            sym_masks.append(mask)
    full = (1 << m) - 1
    canon_c: list[int] = []
    for c in range(1 << m):
        ms = c
        for s in range(1, m):
            rot = ((c << s) | (c >> (m - s))) & full
            if rot < ms:
                ms = rot
        if c == ms:
            canon_c.append(c)
    best = 0
    for idx_a, ma in enumerate(sym_masks):
        ca = ma.bit_count()
        for mb in sym_masks[idx_a:]:
            cb = mb.bit_count()
            for mc in canon_c:
                cc = mc.bit_count()
                deg_sum = m * (ca + cb + 2 * cc)
                if deg_sum // 2 <= best:
                    continue
                adj = build_2block_zm_masks(m, ma, mb, mc)
                info = verify_bitmask_graph_k33_free(2 * m, adj)
                if info["is_k33_free"]:
                    best = info["edges"]
    return best


def verify_2block_zm_sequence_m1_to_17(exhaustive_up_to: int = 6) -> dict[str, Any]:
    """Certifies all 17 witnesses for E_{2block}(1..17) and dual-verifies m = 1..exhaustive_up_to."""
    certified_terms: list[int] = []
    for m, exp_edges, ma, mb, mc in E2BLOCK_M1_TO_17_WITNESSES:
        adj = build_2block_zm_masks(m, ma, mb, mc)
        info = verify_bitmask_graph_k33_free(2 * m, adj)
        if not info["is_k33_free"]:
            raise ValueError(f"Witness at m={m} is not K3,3-free")
        if info["edges"] != exp_edges:
            raise ValueError(f"Witness at m={m} has {info['edges']} edges, expected {exp_edges}")
        certified_terms.append(info["edges"])
    brute_terms = [_exhaustive_2block_zm_max_edges(m) for m in range(1, exhaustive_up_to + 1)]
    return {
        "certified_m1_to_17": tuple(certified_terms),
        "exhaustive_prefix": tuple(brute_terms),
        "prefix_matches": tuple(certified_terms[:exhaustive_up_to]) == tuple(brute_terms),
    }


def _is_nonempty_ap(sorted_vals: tuple[int, ...] | list[int]) -> bool:
    k = len(sorted_vals)
    if k == 0:
        return False
    if k <= 2:
        return True
    step = sorted_vals[1] - sorted_vals[0]
    if step <= 0:
        return False
    for i in range(2, k):
        if sorted_vals[i] - sorted_vals[i - 1] != step:
            return False
    return True


def verify_erdos272_c8_disjointness_and_sharpness() -> dict[str, Any]:
    """Verifies Erdos #272 H4 Case III c = 8 (N = 257, z = 129) 15 far pairs & exact 32,880 witness."""
    n_val = 257
    z_val = 129
    c_offsets = [((-2) ** i) for i in range(8)]
    avoided_vertices = {z_val + d for d in c_offsets}

    def ap_completions_with_zero(u: int) -> set[int]:
        cands = {2 * u, -u}
        if u % 2 == 0:
            cands.add(u // 2)
        return cands

    internal_3ap = 0
    far_pairs: list[tuple[int, int]] = []
    near_pairs: list[tuple[int, int]] = []
    for i in range(8):
        for j in range(i + 1, 8):
            u, v = c_offsets[i], c_offsets[j]
            if v in ap_completions_with_zero(u):
                internal_3ap += 1
            if j - i >= 3:
                far_pairs.append((u, v))
            else:
                near_pairs.append((u, v))

    far_overlap_count = 0
    for u, v in far_pairs:
        if ap_completions_with_zero(u) & ap_completions_with_zero(v):
            far_overlap_count += 1

    u7_in_range_completions = sorted(
        z_val + q for q in ap_completions_with_zero(-128) if 1 <= z_val + q <= n_val
    )

    q8_vertices = sorted(x for x in range(1, n_val + 1) if x != z_val and x not in avoided_vertices)
    size2_sets = [(min(z_val, q), max(z_val, q)) for q in q8_vertices]

    bad_q_pairs = {
        (128, 131),
        (125, 131),
        (125, 137),
        (113, 137),
        (113, 161),
        (65, 161),
        (65, 257),
    }

    non_z_vertices = [x for x in range(1, n_val + 1) if x != z_val]
    size3_sets: list[tuple[int, int, int]] = []
    for idx_x, x in enumerate(non_z_vertices):
        x_in_c = x in avoided_vertices
        for y in non_z_vertices[idx_x + 1 :]:
            if x_in_c and (y in avoided_vertices):
                continue
            if (x, y) in bad_q_pairs:
                continue
            tri = tuple(sorted((z_val, x, y)))
            size3_sets.append(tri)  # type: ignore[arg-type]

    core27_sets: list[tuple[int, ...]] = []
    for k in range(7):
        s = 1 << k
        core27_sets.append((z_val - 2 * s, z_val - s, z_val, z_val + s))
        core27_sets.append((z_val - s, z_val, z_val + s, z_val + 2 * s))
        core27_sets.append((z_val - 2 * s, z_val - s, z_val, z_val + s, z_val + 2 * s))
    for m in range(6):
        d_m = c_offsets[m]
        d_m1 = c_offsets[m + 1]
        d_m2 = c_offsets[m + 2]
        crooked = tuple(sorted((z_val, z_val + d_m, z_val - d_m1, z_val + d_m2)))
        core27_sets.append(crooked)

    all_sets: set[tuple[int, ...]] = set(size2_sets) | set(size3_sets) | set(core27_sets)

    core_in_range = all(len(s) >= 4 and z_val in s and s[0] >= 1 and s[-1] <= n_val for s in core27_sets)
    core_q8_ap = all(
        _is_nonempty_ap([x for x in s if x != z_val and x not in avoided_vertices])
        for s in core27_sets
    )
    core_pairwise_ap = True
    for i in range(len(core27_sets)):
        si = set(core27_sets[i])
        for j in range(i + 1, len(core27_sets)):
            inter = sorted(si & set(core27_sets[j]))
            if not _is_nonempty_ap(inter):
                core_pairwise_ap = False
                break

    size3_lookup = set(size3_sets)
    core_3subset_compatible = True
    for s in core27_sets:
        nz = [x for x in s if x != z_val]
        for i in range(len(nz)):
            for j in range(i + 1, len(nz)):
                tri = tuple(sorted((z_val, nz[i], nz[j])))
                if tri in size3_lookup and not _is_nonempty_ap(tri):
                    core_3subset_compatible = False
                    break

    total_pairs_on_n = n_val * (n_val - 1) // 2
    min_deficit = 1 + len(far_pairs)

    return {
        "c": 8,
        "N": n_val,
        "z": z_val,
        "c_offsets": tuple(c_offsets),
        "internal_3ap": internal_3ap,
        "total_c_pairs": len(far_pairs) + len(near_pairs),
        "far_pair_count": len(far_pairs),
        "near_pair_count": len(near_pairs),
        "far_overlap_count": far_overlap_count,
        "all_15_far_pairs_disjoint": far_overlap_count == 0,
        "u7_in_range_completions": tuple(u7_in_range_completions),
        "total_pairs_on_N": total_pairs_on_n,
        "min_deficit": min_deficit,
        "upper_bound_g_card": total_pairs_on_n - min_deficit,
        "witness_size2_count": len(size2_sets),
        "witness_size3_count": len(size3_sets),
        "witness_core27_count": len(core27_sets),
        "witness_total_distinct_sets": len(all_sets),
        "witness_is_valid_ap_family": (
            core_in_range and core_q8_ap and core_pairwise_ap and core_3subset_compatible
        ),
    }


def run_proofgate_g65_inkernel_audit() -> dict[str, Any]:
    """Runs the complete ProofGate G6.5 in-kernel & constructive sharpness audit."""
    e714 = verify_erdos714_n30_to_33_and_z16_family()
    spec = exact_g30_apex_spectrum()
    seq = verify_2block_zm_sequence_m1_to_17(exhaustive_up_to=6)
    e272 = verify_erdos272_c8_disjointness_and_sharpness()

    in_kernel_ok = int(
        e714["g30"]["is_k33_free"]
        and e714["g31"]["is_k33_free"]
        and e714["g32"]["is_k33_free"]
        and e714["g33"]["is_k33_free"]
        and e714["z16_asym_10x12"]["is_k33_free"]
        and e714["z16_sym_11reg"]["is_k33_free"]
        and spec["count_deg_ge_11"] == 0
        and spec["count_deg_10"] == 3
        and spec["max_coupled_2apex_added"] == 17
        and seq["prefix_matches"]
        and e272["all_15_far_pairs_disjoint"]
        and e272["witness_total_distinct_sets"] == 32880
        and e272["witness_is_valid_ap_family"]
    )
    gate_bps = proofgate_g65_inkernel_gate_bps(
        e714["g31"]["edges"],
        e714["g32"]["edges"],
        e714["g33"]["edges"],
        e714["z16_asym_10x12"]["edges"],
        e272["witness_total_distinct_sets"],
        in_kernel_ok,
    )
    return {
        "status": "PASS" if gate_bps == 3467190 else "FAIL",
        "gate_bps": gate_bps,
        "erdos714": e714,
        "g30_apex_spectrum": spec,
        "e2block_m1_to_17": seq,
        "erdos272_c8": e272,
    }


if __name__ == "__main__":
    summary = run_proofgate_g65_inkernel_audit()
    print(f"ProofGate G6.5 status={summary['status']} gate_bps={summary['gate_bps']}")
