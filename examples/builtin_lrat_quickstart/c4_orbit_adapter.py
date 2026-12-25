# SPDX-License-Identifier: MIT
"""Zero-binary C4 2-subset orbit exhaustion adapter for `proofgate check-orbit`.

Encodes the exact missing-orbit query on 4-bit masks under cyclic group C4:
- Valid masks have Hamming weight 2 (clauses 1..8: at-most-2 and at-least-2).
- Each covered labeled mask m in expand_orbits(reps) adds one 4-literal blocking clause.
"""

from __future__ import annotations

import hashlib
from typing import Any, Dict, List, Mapping, Sequence, Set, Tuple


def _rot4(mask: int, k: int) -> int:
    k = k % 4
    return ((mask << k) | (mask >> (4 - k))) & 0xF


def is_valid_mask(mask: int) -> bool:
    return isinstance(mask, int) and not isinstance(mask, bool) and 0 <= mask < 16 and bin(mask).count("1") == 2


def canonical_and_stab(mask: int) -> Tuple[int, int]:
    imgs = [_rot4(mask, k) for k in range(4)]
    return min(imgs), sum(1 for x in imgs if x == mask)


def expand_orbits(orbit_reps: Sequence[int]) -> List[int]:
    ordered: List[int] = []
    seen: Set[int] = set()
    for rep in orbit_reps:
        for k in range(4):
            img = _rot4(int(rep), k)
            if img not in seen:
                seen.add(img)
                ordered.append(img)
    return ordered


def build_missing_orbit_cnf(labeled_masks: Sequence[int]) -> Dict[str, Any]:
    clauses: List[List[int]] = [
        [-1, -2, -3],
        [-1, -2, -4],
        [-1, -3, -4],
        [-2, -3, -4],
        [1, 2, 3],
        [1, 2, 4],
        [1, 3, 4],
        [2, 3, 4],
    ]
    for mask in labeled_masks:
        block = [-(bit + 1) if ((int(mask) >> bit) & 1) else (bit + 1) for bit in range(4)]
        clauses.append(block)
    lines = [f"p cnf 4 {len(clauses)}"] + [" ".join(str(x) for x in cl) + " 0" for cl in clauses]
    cnf_text = "\n".join(lines) + "\n"
    return {
        "num_vars": 4,
        "num_clauses": len(clauses),
        "clauses": clauses,
        "cnf_sha256": hashlib.sha256(cnf_text.encode("ascii")).hexdigest(),
    }


def eval_cnf_on_mask(mask: int, cnf_bundle: Mapping[str, Any]) -> Dict[str, Any]:
    clauses = cnf_bundle["clauses"]
    sat_count = 0
    for cl in clauses:
        cl_sat = False
        for lit in cl:
            var_idx = abs(int(lit)) - 1
            bit_true = bool((int(mask) >> var_idx) & 1)
            if (int(lit) > 0 and bit_true) or (int(lit) < 0 and not bit_true):
                cl_sat = True
                break
        if cl_sat:
            sat_count += 1
    return {
        "satisfies_all_clauses": sat_count == len(clauses),
        "satisfied_clauses": sat_count,
        "total_clauses_checked": len(clauses),
    }


def replay_full_orbits() -> Set[int]:
    return {canonical_and_stab(m)[0] for m in range(16) if is_valid_mask(m)}


def build_domain_adapter() -> Dict[str, Any]:
    return {
        "group_order": 4,
        "is_valid_fn": is_valid_mask,
        "canonical_and_stab_fn": canonical_and_stab,
        "expand_orbits_fn": expand_orbits,
        "build_missing_orbit_cnf_fn": build_missing_orbit_cnf,
        "eval_cnf_on_mask_fn": eval_cnf_on_mask,
        "replay_full_orbits": replay_full_orbits,
    }
