# SPDX-License-Identifier: MIT
"""Independent DIMACS Semantic-Encoding Sidecar Checker for Erdős #643 c0_a00 (2,0,0).

ZERO imports from `orbit_exhaustion_gate.py` or `e643_c0_a00_adapter.py`.
Stdlib-only, zero `assert` statements (`python3 -O -IB -W error` safe).

What this checker independently verifies directly from raw DIMACS files:
  1. SHA-256 binding of `cnf_1474.cnf` and `cnf_889.cnf` against `artifact_manifest.json`.
  2. Intensional (structural) clause-set verification directly on parsed DIMACS:
     - Single valid `p cnf <num_vars> <num_clauses>` header with all literals in `1..num_vars`,
     - Exact 2 mandatory unit clauses for e0=(0,1), e1=(2,3),
     - Exact 31 5-set 2-CNF clauses derived from F0,
     - Exact 2,554 Sinz (2005) sequential-counter clauses for sum(x_1..x_36) == 18,
     - Exact 2,587 non-blocking clauses with ZERO duplicate non-blocking clauses,
     - Exact 37,179 (cnf_1474) / 22,923 (cnf_889) distinct 18-literal all-negative
       blocking clauses over variables 1..36, with ZERO unrecognized clauses.
  3. Extensional model check across ALL 37,179 valid 18-edge masks (expanded
     independently from `e643_c0_a00_ref05_receipt.json` under Aut(F0)):
     - Directly constructs Sinz auxiliary variables (s_pos, s_neg) for every mask
       (bit-sliced exact evaluation across all 37,179 masks simultaneously),
     - Evaluates all 2,587 non-blocking parsed DIMACS clauses on every one of the
       37,179 masks (verifying 0 violations),
     - Verifies that in `cnf_1474.cnf`, every mask violates ONLY its own 18-literal
       blocking clause (1/39,766 violated),
     - Verifies that in `cnf_889.cnf`, all 14,256 missing valid masks satisfy ALL
       25,510 clauses (0/25,510 violated -> exact SAT models),
     - Cross-checks with a scalar brute-force literal-by-literal scan over ALL
       clauses (39,766 / 25,510) on a deterministic 100-mask sample (including M_miss).

EPISTEMIC RULE:
  This script outputs a sidecar candidate with `referee_status = "PENDING_US2_REVIEW"`,
  `semantic_encoding_verified = False`, and `qed_accept_allowed = False`.
  It NEVER sets `semantic_encoding_verified = True` prior to independent US2 sign-off.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import time
from itertools import combinations
from pathlib import Path
from typing import Any, Dict, List, Sequence, Set, Tuple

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
EDGE_IDX: Dict[Tuple[int, int], int] = {e: idx for idx, e in enumerate(ALL_EDGES)}
MANDATORY_VARS: Tuple[int, int] = (EDGE_IDX[(0, 1)] + 1, EDGE_IDX[(2, 3)] + 1)

M_MISS_EDGES: Tuple[Tuple[int, int], ...] = (
    (0, 1), (0, 4), (0, 5), (0, 7), (1, 4), (1, 7), (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5), (4, 6), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (7, 8),
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_dimacs(path: Path) -> Tuple[int, int, List[Tuple[int, ...]]]:
    """Strict raw DIMACS CNF parser (single header, exact clause count, in-range literals)."""
    header_seen = False
    num_vars = -1
    num_clauses = -1
    clauses: List[Tuple[int, ...]] = []
    cur: List[int] = []
    with path.open("r", encoding="ascii") as f:
        for raw in f:
            line = raw.strip()
            if not line or line.startswith("c"):
                continue
            if line.startswith("p") and (len(line) == 1 or line[1].isspace()):
                if header_seen:
                    raise ValueError(f"Duplicate DIMACS header: {line}")
                if cur or clauses:
                    raise ValueError("DIMACS header must precede all clauses")
                parts = line.split()
                if len(parts) != 4 or parts[1] != "cnf":
                    raise ValueError(f"Malformed DIMACS header: {line}")
                num_vars = int(parts[2])
                num_clauses = int(parts[3])
                if num_vars < 0 or num_clauses < 0:
                    raise ValueError(f"Negative DIMACS header counts: {line}")
                header_seen = True
                continue
            if not header_seen:
                raise ValueError("Missing DIMACS header before clauses")
            for tok in line.split():
                lit = int(tok)
                if lit == 0:
                    clauses.append(tuple(cur))
                    cur = []
                else:
                    if abs(lit) > num_vars:
                        raise ValueError(f"Literal out of range: {lit} (num_vars={num_vars})")
                    cur.append(lit)
    if not header_seen:
        raise ValueError("Missing DIMACS header")
    if cur:
        raise ValueError("Unterminated clause at EOF")
    if len(clauses) != num_clauses:
        raise ValueError(f"Clause count mismatch: header={num_clauses}, parsed={len(clauses)}")
    return num_vars, num_clauses, clauses


def independent_aut_f0_edge_maps() -> List[Tuple[int, ...]]:
    f0_set = set(F0_TRIPLES)
    maps: List[Tuple[int, ...]] = []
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
                            emap = []
                            for u, v in ALL_EDGES:
                                a, b = perm[u], perm[v]
                                emap.append(EDGE_IDX[(a, b) if a < b else (b, a)])
                            maps.append(tuple(emap))
    return maps


def expand_reps(reps: Sequence[int], emaps: Sequence[Tuple[int, ...]]) -> List[int]:
    out: Set[int] = set()
    for rep in reps:
        bits = [b for b in range(36) if (rep >> b) & 1]
        for emap in emaps:
            m = 0
            for b in bits:
                m |= 1 << emap[b]
            out.add(m)
    return sorted(out)


def expected_5set_2cnf_clauses() -> Set[Tuple[int, int]]:
    out: Set[Tuple[int, int]] = set()
    for X in combinations(range(9), 5):
        Xs = frozenset(X)
        Ts = [T for T in F0_TRIPLES if T.issubset(Xs)]
        for i in range(len(Ts)):
            for j in range(i + 1, len(Ts)):
                p1 = tuple(sorted(Xs - Ts[i]))
                p2 = tuple(sorted(Xs - Ts[j]))
                if p1 != p2:
                    v1, v2 = EDGE_IDX[p1] + 1, EDGE_IDX[p2] + 1
                    out.add((min(v1, v2), max(v1, v2)))
    return out


def is_valid_ms_direct(mask: int, five_set_pairs: Set[Tuple[int, int]]) -> bool:
    if mask.bit_count() != 18:
        return False
    for mv in MANDATORY_VARS:
        if not ((mask >> (mv - 1)) & 1):
            return False
    for v1, v2 in five_set_pairs:
        if not (((mask >> (v1 - 1)) & 1) or ((mask >> (v2 - 1)) & 1)):
            return False
    return True


def expected_sinz_clauses_exact_18() -> Set[Tuple[int, ...]]:
    """Independently build exact Sinz (2005) sequential-counter clauses for sum(x_1..x_36)==18."""
    def _sinz_le_18(lits: Sequence[int], start_var: int) -> Tuple[List[Tuple[int, ...]], int]:
        n = len(lits)
        k = 18
        s = [[0] * (k + 1) for _ in range(n)]
        nv = start_var
        for i in range(1, n):
            for j in range(1, k + 1):
                s[i][j] = nv
                nv += 1
        cl: List[Tuple[int, ...]] = [(-lits[0], s[1][1])]
        for j in range(2, k + 1):
            cl.append((-s[1][j],))
        for i in range(2, n):
            xi = lits[i - 1]
            cl.append((-xi, s[i][1]))
            cl.append((-s[i - 1][1], s[i][1]))
            for j in range(2, k + 1):
                cl.append((-xi, -s[i - 1][j - 1], s[i][j]))
                cl.append((-s[i - 1][j], s[i][j]))
            cl.append((-xi, -s[i - 1][k]))
        cl.append((-lits[n - 1], -s[n - 1][k]))
        return cl, nv

    c_pos, nv = _sinz_le_18([i + 1 for i in range(36)], 37)
    c_neg, _ = _sinz_le_18([-(i + 1) for i in range(36)], nv)
    return set(c_pos + c_neg)


def build_sinz_assignment_bits_scalar(mask: int) -> int:
    """Scalar Sinz auxiliary assignment for a single 36-bit mask (used in brute-force sample scan)."""
    asgn = mask << 1
    pos_c = 0
    neg_c = 0
    for i in range(35):
        if (mask >> i) & 1:
            pos_c += 1
        else:
            neg_c += 1
        p_lim = pos_c if pos_c < 18 else 18
        if p_lim > 0:
            asgn |= ((1 << p_lim) - 1) << (37 + i * 18)
        n_lim = neg_c if neg_c < 18 else 18
        if n_lim > 0:
            asgn |= ((1 << n_lim) - 1) << (667 + i * 18)
    return asgn


def build_bitsliced_sinz_vectors(masks: Sequence[int]) -> Tuple[List[int], int]:
    """Exact bit-sliced variable vectors V[1..1296] across all `len(masks)` masks simultaneously."""
    n = len(masks)
    all_ones = (1 << n) - 1
    v_vec: List[int] = [0] * 1297

    # Edge variables 1..36
    for b in range(36):
        bit_val = 0
        for idx, m in enumerate(masks):
            if (m >> b) & 1:
                bit_val |= 1 << idx
        v_vec[b + 1] = bit_val

    # Sinz positive counter s_pos[i][j] (vars 37..666)
    v_vec[37] = v_vec[1]
    for j in range(2, 19):
        v_vec[37 + (j - 1)] = 0
    for i in range(2, 36):
        xi = v_vec[i]
        prev_base = 37 + (i - 2) * 18
        cur_base = 37 + (i - 1) * 18
        v_vec[cur_base] = v_vec[prev_base] | xi
        for j in range(2, 19):
            v_vec[cur_base + (j - 1)] = v_vec[prev_base + (j - 1)] | (v_vec[prev_base + (j - 2)] & xi)

    # Sinz negative counter s_neg[i][j] (vars 667..1296)
    n1 = all_ones ^ v_vec[1]
    v_vec[667] = n1
    for j in range(2, 19):
        v_vec[667 + (j - 1)] = 0
    for i in range(2, 36):
        nxi = all_ones ^ v_vec[i]
        prev_base = 667 + (i - 2) * 18
        cur_base = 667 + (i - 1) * 18
        v_vec[cur_base] = v_vec[prev_base] | nxi
        for j in range(2, 19):
            v_vec[cur_base + (j - 1)] = v_vec[prev_base + (j - 1)] | (v_vec[prev_base + (j - 2)] & nxi)

    return v_vec, all_ones


def eval_non_blocking_bitsliced(
    v_vec: Sequence[int],
    all_ones: int,
    non_blocking_clauses: Sequence[Tuple[int, ...]],
) -> int:
    """Evaluate EVERY non-blocking parsed DIMACS clause across ALL 37,179 masks bit-exactly."""
    failing_bits = 0
    for cl in non_blocking_clauses:
        sat_bits = 0
        for lit in cl:
            if lit > 0:
                sat_bits |= v_vec[lit]
            else:
                sat_bits |= all_ones ^ v_vec[-lit]
        failing_bits |= all_ones ^ sat_bits
    return failing_bits.bit_count()


def classify_dimacs_clauses(
    clauses: Sequence[Tuple[int, ...]],
    expected_5set: Set[Tuple[int, int]],
    expected_sinz: Set[Tuple[int, ...]],
) -> Dict[str, Any]:
    mandatory_seen: Set[int] = set()
    five_set_seen: Set[Tuple[int, int]] = set()
    sinz_seen: Set[Tuple[int, ...]] = set()
    non_blocking_clauses: List[Tuple[int, ...]] = []
    non_blocking_canonical: Set[Tuple[str, Tuple[int, ...]]] = set()
    blocking_masks: List[int] = []
    unrecognized: List[Tuple[int, ...]] = []

    for cl in clauses:
        if len(cl) == 1 and cl[0] in MANDATORY_VARS:
            mandatory_seen.add(cl[0])
            non_blocking_clauses.append(cl)
            non_blocking_canonical.add(("mandatory", cl))
        elif len(cl) == 2 and cl[0] > 0 and cl[1] > 0 and (min(cl), max(cl)) in expected_5set:
            pair = (min(cl), max(cl))
            five_set_seen.add(pair)
            non_blocking_clauses.append(cl)
            non_blocking_canonical.add(("five_set", pair))
        elif cl in expected_sinz:
            sinz_seen.add(cl)
            non_blocking_clauses.append(cl)
            non_blocking_canonical.add(("sinz", cl))
        elif len(cl) == 18 and all(-36 <= lit <= -1 for lit in cl):
            m = 0
            for lit in cl:
                m |= 1 << (-lit - 1)
            if m.bit_count() == 18:
                blocking_masks.append(m)
            else:
                unrecognized.append(cl)
        else:
            unrecognized.append(cl)

    blocking_set = set(blocking_masks)
    return {
        "mandatory_exact": mandatory_seen == set(MANDATORY_VARS),
        "five_set_exact": five_set_seen == expected_5set,
        "sinz_exact": sinz_seen == expected_sinz,
        "non_blocking_count": len(non_blocking_clauses),
        "non_blocking_unique_count": len(non_blocking_canonical),
        "non_blocking_duplicates": len(non_blocking_clauses) - len(non_blocking_canonical),
        "non_blocking_clauses": non_blocking_clauses,
        "blocking_count": len(blocking_masks),
        "blocking_unique_count": len(blocking_set),
        "blocking_duplicates": len(blocking_masks) - len(blocking_set),
        "blocking_set": blocking_set,
        "unrecognized_count": len(unrecognized),
    }


def full_literal_scan_sample(
    sample_masks: Sequence[int],
    all_clauses: Sequence[Tuple[int, ...]],
) -> List[Tuple[int, int]]:
    """Scalar brute-force scan across EVERY clause of the raw DIMACS file."""
    compiled: List[Tuple[int, int]] = []
    for cl in all_clauses:
        pm = 0
        nm = 0
        for lit in cl:
            if lit > 0:
                pm |= 1 << lit
            else:
                nm |= 1 << (-lit)
        compiled.append((pm, nm))

    results: List[Tuple[int, int]] = []
    for m in sample_masks:
        asgn = build_sinz_assignment_bits_scalar(m)
        viol = 0
        for pm, nm in compiled:
            if not ((asgn & pm) or (nm and (asgn & nm) != nm)):
                viol += 1
        results.append((m, viol))
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description="Independent DIMACS Semantic-Encoding Sidecar Checker.")
    parser.add_argument("--cnf-1474", type=Path, required=True)
    parser.add_argument("--cnf-889", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--out-sidecar", type=Path, default=None)
    args = parser.parse_args()

    t0 = time.time()
    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    receipt = json.loads(args.receipt.read_text(encoding="utf-8"))

    sha_1474 = sha256_file(args.cnf_1474)
    sha_889 = sha256_file(args.cnf_889)
    sha_1474_matches_manifest = sha_1474 == manifest["artifacts"]["cnf_1474"]["sha256"]
    sha_889_matches_manifest = sha_889 == manifest["artifacts"]["cnf_889"]["sha256"]

    nv_1474, nc_1474, cl_1474 = parse_dimacs(args.cnf_1474)
    nv_889, nc_889, cl_889 = parse_dimacs(args.cnf_889)

    five_set = expected_5set_2cnf_clauses()
    sinz_set = expected_sinz_clauses_exact_18()

    cls_1474 = classify_dimacs_clauses(cl_1474, five_set, sinz_set)
    cls_889 = classify_dimacs_clauses(cl_889, five_set, sinz_set)

    emaps = independent_aut_f0_edge_maps()
    reps_1474 = receipt["domain_spec"]["canonical_orbit_masks"]
    valid_37179 = expand_reps(reps_1474, emaps)
    valid_37179_set = set(valid_37179)

    all_37179_valid_ms = all(is_valid_ms_direct(m, five_set) for m in valid_37179)

    v_vec, all_ones = build_bitsliced_sinz_vectors(valid_37179)
    non_blocking_1474_failures = eval_non_blocking_bitsliced(v_vec, all_ones, cls_1474["non_blocking_clauses"])
    non_blocking_889_failures = eval_non_blocking_bitsliced(v_vec, all_ones, cls_889["non_blocking_clauses"])

    cnf1474_blocking_exact_match = (
        cls_1474["blocking_duplicates"] == 0
        and cls_1474["blocking_set"] == valid_37179_set
    )
    missing_14256 = sorted(valid_37179_set - cls_889["blocking_set"])
    cnf889_blocked_subset_ok = (
        cls_889["blocking_duplicates"] == 0
        and cls_889["blocking_set"].issubset(valid_37179_set)
        and len(cls_889["blocking_set"]) == 22923
        and len(missing_14256) == 14256
    )

    m_miss_mask = 0
    for u, v in M_MISS_EDGES:
        m_miss_mask |= 1 << EDGE_IDX[(u, v) if u < v else (v, u)]
    sample_100 = [m_miss_mask] + missing_14256[:49] + valid_37179[:50]
    scan_1474 = full_literal_scan_sample(sample_100, cl_1474)
    scan_889_missing = full_literal_scan_sample([m_miss_mask] + missing_14256[:99], cl_889)

    sample_1474_all_exact_1 = all(v == 1 for _, v in scan_1474)
    sample_889_missing_all_0 = all(v == 0 for _, v in scan_889_missing)

    checks_passed = (
        sha_1474_matches_manifest
        and sha_889_matches_manifest
        and nv_1474 == 1296 and nc_1474 == 39766
        and nv_889 == 1296 and nc_889 == 25510
        and cls_1474["mandatory_exact"] and cls_1474["five_set_exact"] and cls_1474["sinz_exact"]
        and cls_1474["non_blocking_count"] == 2587 and cls_1474["non_blocking_duplicates"] == 0
        and cls_1474["unrecognized_count"] == 0
        and cls_889["mandatory_exact"] and cls_889["five_set_exact"] and cls_889["sinz_exact"]
        and cls_889["non_blocking_count"] == 2587 and cls_889["non_blocking_duplicates"] == 0
        and cls_889["unrecognized_count"] == 0
        and len(valid_37179) == 37179
        and all_37179_valid_ms
        and non_blocking_1474_failures == 0
        and non_blocking_889_failures == 0
        and cnf1474_blocking_exact_match
        and cnf889_blocked_subset_ok
        and sample_1474_all_exact_1
        and sample_889_missing_all_0
    )

    sidecar: Dict[str, Any] = {
        "schema_version": "proofgate.semantic_sidecar.v0.1",
        "claim_id": "ERDOS-643-N13-C0-A00-200",
        "referee_status": "PENDING_US2_REVIEW",
        "semantic_encoding_verified": False,
        "qed_accept_allowed": False,
        "independence": {
            "imports_adapter_or_gate": False,
            "reads_raw_dimacs_directly": True,
            "re_ran_drat_or_kissat": False,
        },
        "elapsed_s": round(time.time() - t0, 3),
        "dimacs_bindings": {
            "cnf_1474_sha256": sha_1474,
            "cnf_1474_matches_manifest": sha_1474_matches_manifest,
            "cnf_1474_vars_clauses": [nv_1474, nc_1474],
            "cnf_889_sha256": sha_889,
            "cnf_889_matches_manifest": sha_889_matches_manifest,
            "cnf_889_vars_clauses": [nv_889, nc_889],
        },
        "intensional_clause_audit": {
            "cnf_1474": {
                "mandatory_2_exact": cls_1474["mandatory_exact"],
                "five_set_31_exact": cls_1474["five_set_exact"],
                "sinz_2554_exact": cls_1474["sinz_exact"],
                "non_blocking_count": cls_1474["non_blocking_count"],
                "non_blocking_duplicates": cls_1474["non_blocking_duplicates"],
                "blocking_18lit_all_neg_count": cls_1474["blocking_count"],
                "blocking_duplicates": cls_1474["blocking_duplicates"],
                "unrecognized_clauses": cls_1474["unrecognized_count"],
            },
            "cnf_889": {
                "mandatory_2_exact": cls_889["mandatory_exact"],
                "five_set_31_exact": cls_889["five_set_exact"],
                "sinz_2554_exact": cls_889["sinz_exact"],
                "non_blocking_count": cls_889["non_blocking_count"],
                "non_blocking_duplicates": cls_889["non_blocking_duplicates"],
                "blocking_18lit_all_neg_count": cls_889["blocking_count"],
                "blocking_duplicates": cls_889["blocking_duplicates"],
                "unrecognized_clauses": cls_889["unrecognized_count"],
            },
        },
        "extensional_model_audit": {
            "valid_18_edge_masks_checked": len(valid_37179),
            "all_valid_ms_direct": all_37179_valid_ms,
            "cnf_1474_non_blocking_failing_masks": non_blocking_1474_failures,
            "cnf_1474_every_mask_violates_only_own_blocking_clause": cnf1474_blocking_exact_match and non_blocking_1474_failures == 0,
            "cnf_889_non_blocking_failing_masks": non_blocking_889_failures,
            "cnf_889_missing_masks_with_zero_violations": len(missing_14256) if (cnf889_blocked_subset_ok and non_blocking_889_failures == 0) else -1,
            "brute_force_full_clause_sample_100_cnf1474_all_exact_1": sample_1474_all_exact_1,
            "brute_force_full_clause_sample_100_cnf889_missing_all_0": sample_889_missing_all_0,
        },
        "sufficiency_assessment": (
            "To deduce completeness from CNF UNSAT, the required direction is the forward "
            "soundness-of-reduction implication: (exists valid 18-edge M[S] outside declared orbits) "
            "=> (CNF is SAT). The extensional check on the 37,179 declared masks alone is NOT "
            "sufficient by itself (it would be circular against a hypothetical 37,180th valid mask), "
            "whereas the 14,256 missing masks on cnf_889 give a non-circular SAT-model check. "
            "Combining the extensional check with the intensional clause-template audit on raw DIMACS "
            "(exact 2 mandatory units + exact 31 5-set 2-CNF + exact 2,554 Sinz exact-18 clauses + "
            "all blocking clauses being 18-literal all-negative clauses of declared masks, 0 extra clauses) "
            "establishes the universal forward implication non-circularly — pending independent US2 referee sign-off."
        ),
        "ALL_SIDECAR_CHECKS_PASSED": checks_passed,
    }

    if args.out_sidecar is not None:
        args.out_sidecar.write_text(json.dumps(sidecar, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")

    print(json.dumps(sidecar, indent=2, ensure_ascii=True))
    return 0 if checks_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
