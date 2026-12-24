# SPDX-License-Identifier: MIT
"""Erdős #643 c0_a00 (2,0,0) Domain Adapter & 8-Cell Fixture Runner for ProofGate v2.2.

Stdlib-only, zero `assert` statements (`python3 -O -IB -W error` safe).
Separates Erdős-specific combinatorics & fixtures from the general gate in
`../orbit_exhaustion_gate.py`.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import tempfile
import time
from itertools import combinations
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from proofgate import orbit_exhaustion_gate as gate  # noqa: E402

F0_TRIPLES: Tuple[frozenset[int], ...] = (
    frozenset((0, 1, 4)),
    frozenset((0, 1, 5)),
    frozenset((0, 1, 6)),
    frozenset((2, 3, 4)),
    frozenset((2, 3, 7)),
    frozenset((2, 3, 8)),
)

ALL_EDGES: Tuple[Tuple[int, int], ...] = tuple(
    (i, j) for i in range(9) for j in range(i + 1, 9)
)
EDGE_TO_BIT: Dict[Tuple[int, int], int] = {e: idx for idx, e in enumerate(ALL_EDGES)}
MANDATORY_BITS: Tuple[int, int] = (EDGE_TO_BIT[(0, 1)], EDGE_TO_BIT[(2, 3)])
MANDATORY_MASK: int = (1 << MANDATORY_BITS[0]) | (1 << MANDATORY_BITS[1])

US2_MISSING_WITNESS_EDGES: Tuple[Tuple[int, int], ...] = (
    (0, 1), (0, 4), (0, 5), (0, 7), (1, 4), (1, 7), (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5), (4, 6), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (7, 8),
)


def edges_to_mask(edges: Sequence[Tuple[int, int]]) -> int:
    mask = 0
    for u, v in edges:
        e = (u, v) if u < v else (v, u)
        mask |= 1 << EDGE_TO_BIT[e]
    return mask


def compute_aut_f0() -> List[Tuple[int, ...]]:
    f0_set = set(F0_TRIPLES)
    aut: List[Tuple[int, ...]] = []
    for p01 in ((0, 1), (1, 0)):
        for p23 in ((2, 3), (3, 2)):
            for p56 in ((5, 6), (6, 5)):
                for p78 in ((7, 8), (8, 7)):
                    for swap in (False, True):
                        if not swap:
                            perm = (p01[0], p01[1], p23[0], p23[1], 4, p56[0], p56[1], p78[0], p78[1])
                        else:
                            perm = (p23[0], p23[1], p01[0], p01[1], 4, p78[0], p78[1], p56[0], p56[1])
                        if {frozenset(perm[x] for x in t) for t in F0_TRIPLES} == f0_set:
                            aut.append(perm)
    return aut


def build_edge_perm_tables(
    aut: Sequence[Tuple[int, ...]],
) -> List[Tuple[List[int], List[int], List[int]]]:
    chunk_tables: List[Tuple[List[int], List[int], List[int]]] = []
    for perm in aut:
        emap: List[int] = []
        for u, v in ALL_EDGES:
            a, b = perm[u], perm[v]
            e2 = (a, b) if a < b else (b, a)
            emap.append(EDGE_TO_BIT[e2])
        tables_3: List[List[int]] = []
        for chunk_idx in range(3):
            base = chunk_idx * 12
            bit_imgs = [1 << emap[base + k] for k in range(12)]
            tbl = [0] * 4096
            for val in range(1, 4096):
                lsb = val & -val
                k = lsb.bit_length() - 1
                tbl[val] = tbl[val ^ lsb] | bit_imgs[k]
            tables_3.append(tbl)
        chunk_tables.append((tables_3[0], tables_3[1], tables_3[2]))
    return chunk_tables


def canonical_and_stab(
    mask: int,
    edge_perms: Sequence[Tuple[List[int], List[int], List[int]]],
) -> Tuple[int, int]:
    best = mask
    stab = 0
    lo = mask & 0xFFF
    mid = (mask >> 12) & 0xFFF
    hi = (mask >> 24) & 0xFFF
    for t0, t1, t2 in edge_perms:
        img = t0[lo] | t1[mid] | t2[hi]
        if img == mask:
            stab += 1
        if img < best:
            best = img
    return best, stab


def expand_orbits_to_labeled_masks(
    orbit_reps: Sequence[int],
    edge_perms: Sequence[Tuple[List[int], List[int], List[int]]],
) -> List[int]:
    labeled: Set[int] = set()
    for rep in orbit_reps:
        lo = rep & 0xFFF
        mid = (rep >> 12) & 0xFFF
        hi = (rep >> 24) & 0xFFF
        for t0, t1, t2 in edge_perms:
            labeled.add(t0[lo] | t1[mid] | t2[hi])
    return sorted(labeled)


def compute_5set_clauses() -> List[Tuple[int, int]]:
    clauses_set: Set[Tuple[int, int]] = set()
    for X in combinations(range(9), 5):
        Xs = frozenset(X)
        Ts = [T for T in F0_TRIPLES if T.issubset(Xs)]
        for i in range(len(Ts)):
            for j in range(i + 1, len(Ts)):
                p1 = tuple(sorted(Xs - Ts[i]))
                p2 = tuple(sorted(Xs - Ts[j]))
                if p1 != p2:
                    b1, b2 = EDGE_TO_BIT[p1], EDGE_TO_BIT[p2]
                    clauses_set.add((min(b1, b2), max(b1, b2)))
    return sorted(clauses_set)


def is_valid_ms(mask: int, clauses: Sequence[Tuple[int, int]]) -> bool:
    if (mask & MANDATORY_MASK) != MANDATORY_MASK:
        return False
    for b1, b2 in clauses:
        if not (((mask >> b1) & 1) or ((mask >> b2) & 1)):
            return False
    return True


def enumerate_valid_ms_by_size(
    target_sizes: Sequence[int],
    clauses: Sequence[Tuple[int, int]],
) -> Dict[int, List[int]]:
    adj: List[Set[int]] = [set() for _ in range(36)]
    mand_set = set(MANDATORY_BITS)
    for u, v in clauses:
        if u in mand_set or v in mand_set:
            continue
        adj[u].add(v)
        adj[v].add(u)
    active = [i for i in range(36) if adj[i]]
    isolated = [i for i in range(36) if i not in mand_set and not adj[i]]
    seen: Set[int] = set()
    comps: List[List[int]] = []
    for v in active:
        if v in seen:
            continue
        comp: List[int] = []
        stack = [v]
        seen.add(v)
        while stack:
            cur = stack.pop()
            comp.append(cur)
            for nb in adj[cur]:
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        comps.append(sorted(comp))

    def comp_vcs(comp: Sequence[int]) -> Dict[int, List[int]]:
        idx_map = {v: i for i, v in enumerate(comp)}
        n = len(comp)
        c_adj = [0] * n
        for i, v in enumerate(comp):
            m = 0
            for nb in adj[v]:
                m |= 1 << idx_map[nb]
            c_adj[i] = m
        by_size: Dict[int, List[int]] = {}

        def rec(i: int, chosen: int, forced: int) -> None:
            if i == n:
                gmask = 0
                k = 0
                for j in range(n):
                    if (chosen >> j) & 1:
                        gmask |= 1 << comp[j]
                        k += 1
                by_size.setdefault(k, []).append(gmask)
                return
            if (forced >> i) & 1:
                rec(i + 1, chosen | (1 << i), forced)
            else:
                rec(i + 1, chosen | (1 << i), forced)
                rec(i + 1, chosen, forced | c_adj[i])

        rec(0, 0, 0)
        return by_size

    comp_tables = [comp_vcs(c) for c in comps]
    iso_by_size: Dict[int, List[int]] = {}
    max_target = max(target_sizes)
    min_active = sum(min(t) for t in comp_tables)
    max_iso_needed = max(0, max_target - 2 - min_active)
    for k in range(0, min(len(isolated), max_iso_needed) + 1):
        masks_k = []
        for comb in combinations(isolated, k):
            m = 0
            for b in comb:
                m |= 1 << b
            masks_k.append(m)
        iso_by_size[k] = masks_k

    dp: Dict[int, List[int]] = {2: [MANDATORY_MASK]}
    for tbl in comp_tables + [iso_by_size]:
        nxt: Dict[int, List[int]] = {}
        for k1, list1 in dp.items():
            for k2, list2 in tbl.items():
                ks = k1 + k2
                if ks > max_target:
                    continue
                dest = nxt.setdefault(ks, [])
                for m1 in list1:
                    for m2 in list2:
                        dest.append(m1 | m2)
        dp = nxt
    return {sz: dp.get(sz, []) for sz in target_sizes}


def _add_sinz_at_most_k(lits: Sequence[int], k: int, next_var: int) -> Tuple[List[Tuple[int, ...]], List[List[int]], int]:
    n = len(lits)
    s: List[List[int]] = [[0] * (k + 1) for _ in range(n)]
    for i in range(1, n):
        for j in range(1, k + 1):
            s[i][j] = next_var
            next_var += 1
    cnf: List[Tuple[int, ...]] = [(-lits[0], s[1][1])]
    for j in range(2, k + 1):
        cnf.append((-s[1][j],))
    for i in range(2, n):
        xi = lits[i - 1]
        cnf.append((-xi, s[i][1]))
        cnf.append((-s[i - 1][1], s[i][1]))
        for j in range(2, k + 1):
            cnf.append((-xi, -s[i - 1][j - 1], s[i][j]))
            cnf.append((-s[i - 1][j], s[i][j]))
        cnf.append((-xi, -s[i - 1][k]))
    cnf.append((-lits[n - 1], -s[n - 1][k]))
    return cnf, s, next_var


def build_missing_orbit_cnf(
    declared_labeled_masks: Sequence[int],
    clauses_5set: Sequence[Tuple[int, int]],
    *,
    target_size: int = 18,
) -> Dict[str, Any]:
    cnf_clauses: List[Tuple[int, ...]] = [(b + 1,) for b in MANDATORY_BITS]
    cnf_clauses.extend((b1 + 1, b2 + 1) for b1, b2 in clauses_5set)
    pos_lits = [i + 1 for i in range(36)]
    neg_lits = [-(i + 1) for i in range(36)]
    next_var = 37
    am, s_pos, next_var = _add_sinz_at_most_k(pos_lits, target_size, next_var)
    al, s_neg, next_var = _add_sinz_at_most_k(neg_lits, 36 - target_size, next_var)
    cnf_clauses.extend(am)
    cnf_clauses.extend(al)
    for mask in sorted(set(declared_labeled_masks)):
        cnf_clauses.append(tuple(-(b + 1) for b in range(36) if (mask >> b) & 1))
    num_vars = next_var - 1
    num_clauses = len(cnf_clauses)
    h = hashlib.sha256()
    h.update(f"p cnf {num_vars} {num_clauses}\n".encode("ascii"))
    for cl in cnf_clauses:
        h.update((" ".join(str(x) for x in cl) + " 0\n").encode("ascii"))
    return {
        "num_vars": num_vars,
        "num_clauses": num_clauses,
        "cnf_sha256": h.hexdigest(),
        "clauses": cnf_clauses,
        "s_pos": s_pos,
        "s_neg": s_neg,
        "target_size": target_size,
    }


def evaluate_missing_orbit_cnf_on_mask(edge_mask: int, cnf_bundle: Mapping[str, Any]) -> Dict[str, Any]:
    num_vars = cnf_bundle["num_vars"]
    target_size = cnf_bundle["target_size"]
    s_pos = cnf_bundle["s_pos"]
    s_neg = cnf_bundle["s_neg"]
    asgn: List[bool] = [False] * (num_vars + 1)
    for b in range(36):
        asgn[b + 1] = bool((edge_mask >> b) & 1)
    pos_p = 0
    neg_p = 0
    for i in range(1, 36):
        if asgn[i]:
            pos_p += 1
        else:
            neg_p += 1
        for j in range(1, target_size + 1):
            asgn[s_pos[i][j]] = pos_p >= j
        for j in range(1, 36 - target_size + 1):
            asgn[s_neg[i][j]] = neg_p >= j
    unsat = 0
    for cl in cnf_bundle["clauses"]:
        if not any((lit > 0 and asgn[abs(lit)]) or (lit < 0 and not asgn[abs(lit)]) for lit in cl):
            unsat += 1
    return {
        "satisfies_all_clauses": unsat == 0,
        "unsatisfied_clauses": unsat,
        "total_clauses_checked": len(cnf_bundle["clauses"]),
        "edge_count": edge_mask.bit_count(),
    }


def build_domain_adapter() -> Dict[str, Any]:
    """Standard adapter hook consumed by `orbit_exhaustion_gate.py verify --adapter ...`."""
    aut = compute_aut_f0()
    edge_perms = build_edge_perm_tables(aut)
    clauses = compute_5set_clauses()

    def replay_full_orbits() -> Set[int]:
        valid_18 = enumerate_valid_ms_by_size([18], clauses)[18]
        return {canonical_and_stab(m, edge_perms)[0] for m in valid_18}

    return {
        "domain_id": "ERDOS-643-N13-C0-A00-200",
        "group_order": len(edge_perms),
        "is_valid_fn": lambda m: is_valid_ms(m, clauses),
        "canonical_and_stab_fn": lambda m: canonical_and_stab(m, edge_perms),
        "expand_orbits_fn": lambda reps: expand_orbits_to_labeled_masks(reps, edge_perms),
        "build_missing_orbit_cnf_fn": lambda masks: build_missing_orbit_cnf(masks, clauses, target_size=18),
        "eval_cnf_on_mask_fn": evaluate_missing_orbit_cnf_on_mask,
        "replay_full_orbits": replay_full_orbits,
    }


def run_8cell_suite(*, write_fixtures: bool = False) -> Dict[str, Any]:
    t0 = time.time()
    adapter = build_domain_adapter()
    clauses = compute_5set_clauses()
    edge_perms = build_edge_perm_tables(compute_aut_f0())
    enum_res = enumerate_valid_ms_by_size([16, 18], clauses)
    valid_16, valid_18 = enum_res[16], enum_res[18]

    superset_18: Set[int] = set()
    for m16 in valid_16:
        missing = [b for b in range(36) if not ((m16 >> b) & 1)]
        for b1, b2 in combinations(missing, 2):
            superset_18.add(m16 | (1 << b1) | (1 << b2))

    orbits_889 = {canonical_and_stab(m, edge_perms)[0]: 32 // canonical_and_stab(m, edge_perms)[1] for m in superset_18}
    orbits_1474 = {canonical_and_stab(m, edge_perms)[0]: 32 // canonical_and_stab(m, edge_perms)[1] for m in valid_18}
    reps_889 = sorted(orbits_889.keys())
    reps_1474 = sorted(orbits_1474.keys())
    m_miss = edges_to_mask(US2_MISSING_WITNESS_EDGES)

    cnf_889 = build_missing_orbit_cnf(sorted(superset_18), clauses, target_size=18)
    cnf_1474 = build_missing_orbit_cnf(valid_18, clauses, target_size=18)

    kissat_bin = gate.find_binary("kissat")
    drat_trim_bin = gate.find_binary("drat-trim")

    common_kw = {
        "group_order_expected": adapter["group_order"],
        "is_valid_fn": adapter["is_valid_fn"],
        "canonical_and_stab_fn": adapter["canonical_and_stab_fn"],
        "expand_orbits_fn": adapter["expand_orbits_fn"],
        "build_missing_orbit_cnf_fn": adapter["build_missing_orbit_cnf_fn"],
        "eval_cnf_on_mask_fn": adapter["eval_cnf_on_mask_fn"],
    }

    def make_rec(reps: List[int], labeled: int, *, cov: str = "exhaustive", gen: str = "direct_exact", her: bool = True, cert: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
        ds: Dict[str, Any] = {
            "kind": "finite_orbit_exhaustion",
            "group_order": 32,
            "coverage_mode": cov,
            "generation_method": gen,
            "hereditary_closure_proved": her,
            "declared_orbit_count": len(reps),
            "declared_labeled_count": labeled,
            "canonical_orbit_masks": reps,
        }
        if cert is not None:
            ds["completeness_certificate"] = cert
        return {
            "schema_version": "proofgate.precheck.v2.2",
            "claim_id": "ERDOS-643-N13-C0-A00-200",
            "status": "NO_COUNTEREXAMPLE",
            "qed_accept_allowed": False,
            "trust_boundary": {
                "drat_lrat_proves_cnf_unsat_only": True,
                "semantic_encoding_verified": False,
                "scope_note": gate.TRUST_BOUNDARY_NOTE,
            },
            "domain_spec": ds,
        }

    cells: Dict[str, Dict[str, Any]] = {}
    cells["ATK-21"] = {
        "tier": "offline_stdlib",
        "result": gate.verify_orbit_exhaustion_receipt(
            make_rec(reps_889, 22923, cov="partial_superset_only", gen="optimal_base_superset", her=False),
            **common_kw,
        ),
    }
    rec_889_forged = make_rec(reps_889, 22923)
    cells["ATK-22"] = {
        "tier": "offline_stdlib",
        "result": gate.verify_orbit_exhaustion_receipt(rec_889_forged, challenge_witness_mask=m_miss, **common_kw),
    }
    cells["ATK-23"] = {
        "tier": "offline_stdlib",
        "result": gate.verify_orbit_exhaustion_receipt(make_rec(reps_889, 37179), **common_kw),
    }
    cells["ATK-24"] = {
        "tier": "offline_stdlib",
        "result": gate.verify_orbit_exhaustion_receipt(rec_889_forged, **common_kw),
    }
    forged_drat = "0\n"
    rec_atk25 = make_rec(
        reps_889,
        22923,
        cert={
            "format": "drat",
            "cnf_sha256": cnf_889["cnf_sha256"],
            "proof_sha256": gate.sha256_text(forged_drat),
            "verifier_cmd": "drat-trim -L",
            "certificate_scope": "exhaustive_missing_orbit",
        },
    )
    cells["ATK-25"] = {
        "tier": "offline_stdlib",
        "result": gate.verify_orbit_exhaustion_receipt(
            rec_atk25, cnf_bundle=cnf_889, challenge_witness_mask=m_miss, proof_text=forged_drat, **common_kw
        ),
    }
    cells["REF-04"] = {
        "tier": "offline_stdlib",
        "result": gate.verify_orbit_exhaustion_receipt(
            make_rec(reps_1474, 37179), expected_full_orbits=set(reps_1474), challenge_witness_mask=m_miss, **common_kw
        ),
    }

    manifest_artifacts: Dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="u204_pack_live_") as tmpdir:
        tmp = Path(tmpdir)
        p889 = tmp / "cnf_889.cnf"
        p1474 = tmp / "cnf_1474.cnf"
        drat_1474 = tmp / "cnf_1474.drat"
        gate.write_cnf_bundle(p889, cnf_889)
        gate.write_cnf_bundle(p1474, cnf_1474)
        manifest_artifacts["cnf_889"] = {
            "reproducible_generator": "fixtures/e643_c0_a00_adapter.py::build_missing_orbit_cnf(889)",
            "num_vars": cnf_889["num_vars"],
            "num_clauses": cnf_889["num_clauses"],
            "bytes": p889.stat().st_size,
            "sha256": cnf_889["cnf_sha256"],
        }
        manifest_artifacts["cnf_1474"] = {
            "reproducible_generator": "fixtures/e643_c0_a00_adapter.py::build_missing_orbit_cnf(1474)",
            "num_vars": cnf_1474["num_vars"],
            "num_clauses": cnf_1474["num_clauses"],
            "bytes": p1474.stat().st_size,
            "sha256": cnf_1474["cnf_sha256"],
        }

        if drat_trim_bin is not None:
            cells["ATK-25b"] = {
                "tier": "live_binary_required",
                "required_binaries": ["drat-trim"],
                "result": gate.verify_orbit_exhaustion_receipt(
                    rec_atk25, cnf_bundle=cnf_889, proof_text=forged_drat, **common_kw
                ),
            }
        else:
            cells["ATK-25b"] = {"tier": "live_binary_required", "required_binaries": ["drat-trim"], "skipped": True}

        if kissat_bin is not None and drat_trim_bin is not None:
            k889 = subprocess.run([kissat_bin, str(p889)], capture_output=True, text=True, timeout=30, check=False)
            manifest_artifacts["cnf_889"]["kissat_rc"] = k889.returncode
            manifest_artifacts["cnf_889"]["kissat_sat"] = "s SATISFIABLE" in k889.stdout

            tk = time.time()
            k1474 = subprocess.run(
                [kissat_bin, "--no-binary", str(p1474), str(drat_1474)],
                capture_output=True, text=True, timeout=45, check=False,
            )
            k_sec = round(time.time() - tk, 3)
            drat_sha = gate.sha256_file(drat_1474)
            manifest_artifacts["cnf_1474_drat"] = {
                "generator_cmd": "kissat --no-binary cnf_1474.cnf cnf_1474.drat",
                "kissat_bin": kissat_bin,
                "kissat_rc": k1474.returncode,
                "kissat_elapsed_s": k_sec,
                "bytes": drat_1474.stat().st_size,
                "sha256": drat_sha,
            }
            rec_ref05 = make_rec(
                reps_1474,
                37179,
                cert={
                    "format": "drat",
                    "cnf_sha256": cnf_1474["cnf_sha256"],
                    "proof_sha256": drat_sha,
                    "verifier_cmd": "drat-trim -L",
            "certificate_scope": "exhaustive_missing_orbit",
                },
            )
            res_ref05 = gate.verify_orbit_exhaustion_receipt(
                rec_ref05, cnf_bundle=cnf_1474, proof_path=drat_1474, **common_kw
            )
            lrat_sha = res_ref05.get("cert_meta", {}).get("lrat_sha256")
            if lrat_sha:
                rec_ref05["domain_spec"]["completeness_certificate"]["lrat_sha256"] = lrat_sha
                manifest_artifacts["cnf_1474_lrat"] = {
                    "verifier_cmd": "drat-trim cnf_1474.cnf cnf_1474.drat -L cnf_1474.lrat",
                    "drat_trim_bin": drat_trim_bin,
                    "drat_trim_rc": res_ref05["cert_meta"]["drat_trim_rc"],
                    "drat_trim_elapsed_s": res_ref05["cert_meta"]["drat_trim_elapsed_s"],
                    "bytes": res_ref05["cert_meta"]["lrat_bytes"],
                    "sha256": lrat_sha,
                }
            cells["REF-05"] = {
                "tier": "live_binary_required",
                "required_binaries": ["kissat", "drat-trim"],
                "result": res_ref05,
            }
            if write_fixtures:
                fixtures_dir = Path(__file__).resolve().parent
                (fixtures_dir / "e643_c0_a00_ref05_receipt.json").write_text(
                    json.dumps(rec_ref05, indent=2, ensure_ascii=True) + "\n", encoding="utf-8"
                )
                manifest_doc = {
                    "pack_version": "proofgate.precheck.v2.2",
                    "claim_id": "ERDOS-643-N13-C0-A00-200",
                    "note": "Path+SHA manifest only; multi-MB CNF/DRAT/LRAT files are NOT copied into workspace.",
                    "trust_boundary": gate.TRUST_BOUNDARY_NOTE,
                    "artifacts": manifest_artifacts,
                }
                (fixtures_dir / "artifact_manifest.json").write_text(
                    json.dumps(manifest_doc, indent=2, ensure_ascii=True) + "\n", encoding="utf-8"
                )
        else:
            cells["REF-05"] = {
                "tier": "live_binary_required",
                "required_binaries": ["kissat", "drat-trim"],
                "skipped": True,
            }

    offline_ok = (
        cells["ATK-21"]["result"]["outcome"] == "REJECTED"
        and cells["ATK-22"]["result"]["outcome"] == "REJECTED"
        and cells["ATK-23"]["result"]["outcome"] == "REJECTED"
        and cells["ATK-24"]["result"]["outcome"] == "UNVERIFIABLE_LOCAL_DATA"
        and cells["ATK-25"]["result"]["outcome"] == "REJECTED"
        and cells["REF-04"]["result"]["outcome"] == "VERIFIED"
        and cells["REF-04"]["result"]["exit_code"] == 0
    )
    live_ok = (
        True
        if (kissat_bin is None or drat_trim_bin is None)
        else (
            cells["ATK-25b"]["result"]["outcome"] == "REJECTED"
            and cells["ATK-25b"]["result"]["cert_meta"]["drat_trim_rc"] == 1
            and cells["REF-05"]["result"]["outcome"] == "VERIFIED"
            and cells["REF-05"]["result"]["exit_code"] == 0
            and cells["REF-05"]["result"]["cert_meta"]["drat_trim_live"] is True
        )
    )
    return {
        "elapsed_s": round(time.time() - t0, 3),
        "offline_cells_passed": offline_ok,
        "live_cells_executed": kissat_bin is not None and drat_trim_bin is not None,
        "live_cells_passed": live_ok,
        "ALL_CHECKS_PASSED": offline_ok and live_ok,
        "cells": cells,
    }


if __name__ == "__main__":
    write_flag = "--write-fixtures" in sys.argv
    out = run_8cell_suite(write_fixtures=write_flag)
    print(json.dumps(out, indent=2, ensure_ascii=True))
    raise SystemExit(0 if out["ALL_CHECKS_PASSED"] else 1)
