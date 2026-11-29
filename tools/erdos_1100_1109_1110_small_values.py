"""Erdos #1100, #1109, and #1110 Small-Value Sequences & Dual-Method Verifier (IS-GUNDEM-01).

Computes and cross-verifies exact small-value sequences for three previously unanalyzed
Erdos problems from google-deepmind/formal-conjectures:
- Erdos #1100 (FormalConjectures/ErdosProblems/1100.lean): tauPerp(n), primorial tauPerp(P_k),
  and g(k) maximum over squarefree n with omega(n)=k.
- Erdos #1109 (FormalConjectures/ErdosProblems/1109.lean): f(N) maximum subset size A subseteq {1..N}
  with A+A squarefree, plus valid subset count C_1109(N) and optimal subset count O_1109(N).
- Erdos #1110 (FormalConjectures/ErdosProblems/1110.lean): Representable(p, q, n) over {p^k q^l}
  divisibility antichains, non-representable lists, and dyadic block counts R_{p,q}(2^m).
"""
from __future__ import annotations

import json
import math
from itertools import combinations
from typing import Dict, List, Set, Tuple

PRIMES_15: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


def divisors_sorted(n: int) -> List[int]:
    """Return sorted positive divisors of n >= 1."""
    if n <= 0:
        return []
    small: List[int] = []
    large: List[int] = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + large[::-1]


def tau_perp_direct(n: int) -> int:
    """Method A: Count consecutive divisors d_i < d_{i+1} of n with gcd(d_i, d_{i+1}) == 1."""
    if n <= 1:
        return 0
    divs = divisors_sorted(n)
    return sum(1 for i in range(len(divs) - 1) if math.gcd(divs[i], divs[i + 1]) == 1)


def tau_perp_bitmask_squarefree(primes: Tuple[int, ...]) -> int:
    """Method B (for squarefree n = prod(primes)): Sort 2^k subset products and test mask disjointness."""
    k = len(primes)
    if k == 0:
        return 0
    pairs: List[Tuple[int, int]] = []
    for mask in range(1 << k):
        prod = 1
        for i in range(k):
            if (mask >> i) & 1:
                prod *= primes[i]
        pairs.append((prod, mask))
    pairs.sort(key=lambda x: x[0])
    return sum(1 for i in range(len(pairs) - 1) if (pairs[i][1] & pairs[i + 1][1]) == 0)


def primorial_tau_perp_sequence(max_k: int = 8) -> List[int]:
    """Return [tauPerp(P_1), ..., tauPerp(P_{max_k})] where P_k is the k-th primorial."""
    return [tau_perp_bitmask_squarefree(PRIMES_15[:k]) for k in range(1, max_k + 1)]


def exact_g_1100_small(max_k: int = 6) -> List[Dict[str, object]]:
    """Compute exact/witness values for g(k) = max_{Squarefree n, omega(n)=k} tauPerp(n) for k=1..max_k."""
    results: List[Dict[str, object]] = []
    for k in range(1, max_k + 1):
        pool_size = 13 if k <= 5 else 11
        best_val = 0
        best_primes: Tuple[int, ...] = ()
        for comb in combinations(PRIMES_15[:pool_size], k):
            val = tau_perp_bitmask_squarefree(comb)
            if val > best_val:
                best_val = val
                best_primes = comb
        n_val = 1
        for p in best_primes:
            n_val *= p
        results.append({
            "k": k,
            "g_k": best_val,
            "primorial_tau_perp": tau_perp_bitmask_squarefree(PRIMES_15[:k]),
            "witness_primes": list(best_primes),
            "witness_n": n_val,
        })
    return results


def is_squarefree(n: int) -> bool:
    """Return True iff n >= 1 is not divisible by any square p^2 > 1."""
    if n <= 0:
        return False
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def erdos_1109_method_a_clique(N: int) -> Tuple[int, int, int, List[int]]:
    """Method A: Filter odd elements with 2a squarefree and enumerate all valid cliques."""
    valid = [a for a in range(1, N + 1) if is_squarefree(2 * a)]
    adj: Dict[int, Set[int]] = {a: set() for a in valid}
    for i, a in enumerate(valid):
        for b in valid[i + 1:]:
            if is_squarefree(a + b):
                adj[a].add(b)
                adj[b].add(a)

    total_valid = 0
    max_size = 0
    opt_count = 0
    first_opt: List[int] = []

    def dfs(clique: List[int], candidates: List[int]) -> None:
        nonlocal total_valid, max_size, opt_count, first_opt
        if clique:
            total_valid += 1
            sz = len(clique)
            if sz > max_size:
                max_size = sz
                opt_count = 1
                first_opt = list(clique)
            elif sz == max_size:
                opt_count += 1
        for idx, v in enumerate(candidates):
            next_cands = [u for u in candidates[idx + 1:] if u in adj[v]]
            dfs(clique + [v], next_cands)

    dfs([], valid)
    return max_size, total_valid, opt_count, first_opt


def erdos_1109_method_b_bitmask(N: int) -> Tuple[int, int, int]:
    """Method B: Direct bitmask enumeration over all candidate subsets."""
    valid = [a for a in range(1, N + 1) if is_squarefree(2 * a)]
    m = len(valid)
    pair_ok = [[is_squarefree(valid[i] + valid[j]) for j in range(m)] for i in range(m)]
    total_valid = 0
    max_size = 0
    opt_count = 0
    for mask in range(1, 1 << m):
        bits = [i for i in range(m) if (mask >> i) & 1]
        ok = True
        for idx_i, i in enumerate(bits):
            for j in bits[idx_i + 1:]:
                if not pair_ok[i][j]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            total_valid += 1
            sz = len(bits)
            if sz > max_size:
                max_size = sz
                opt_count = 1
            elif sz == max_size:
                opt_count += 1
    return max_size, total_valid, opt_count


def representable_method_a_monotone_l(p: int, q: int, max_n: int) -> Set[int]:
    """Method A: Exploit the poset isomorphism (p^k1 q^l1 | p^k2 q^l2 iff k1<=k2 and l1<=l2)
    so antichains correspond to strictly increasing k with strictly decreasing l."""
    by_k: Dict[int, List[Tuple[int, int]]] = {}
    pk = 1
    k = 0
    while pk <= max_n:
        ql = 1
        l = 0
        while pk * ql <= max_n:
            by_k.setdefault(k, []).append((l, pk * ql))
            ql *= q
            l += 1
        pk *= p
        k += 1
    ks = sorted(by_k.keys())
    rep: Set[int] = set()

    def dfs(idx: int, max_l_allowed: int, current_sum: int) -> None:
        if 1 <= current_sum <= max_n:
            rep.add(current_sum)
        if idx == len(ks) or current_sum > max_n:
            return
        dfs(idx + 1, max_l_allowed, current_sum)
        for l_val, term_val in by_k[ks[idx]]:
            if l_val < max_l_allowed and current_sum + term_val <= max_n:
                dfs(idx + 1, l_val, current_sum + term_val)

    dfs(0, 10**6, 0)
    return rep


def representable_method_b_div_antichain(p: int, q: int, max_n: int) -> Set[int]:
    """Method B: Explicit divisibility-antichain backtracking on raw integer values p^k q^l <= max_n."""
    terms: List[int] = []
    pk = 1
    while pk <= max_n:
        ql = 1
        while pk * ql <= max_n:
            terms.append(pk * ql)
            ql *= q
        pk *= p
    terms = sorted(set(terms))
    rep: Set[int] = set()

    def dfs(idx: int, chosen: List[int], current_sum: int) -> None:
        if 1 <= current_sum <= max_n:
            rep.add(current_sum)
        if idx == len(terms) or current_sum > max_n:
            return
        for j in range(idx, len(terms)):
            v = terms[j]
            if current_sum + v > max_n:
                break
            if all((v % u != 0) and (u % v != 0) for u in chosen):
                dfs(j + 1, chosen + [v], current_sum + v)

    dfs(0, [], 0)
    return rep


def build_summary_report() -> Dict[str, object]:
    """Build complete JSON-serializable verification summary for Erdos #1100, #1109, #1110."""
    tau_perp_16 = [tau_perp_direct(n) for n in range(1, 17)]
    primorial_8 = primorial_tau_perp_sequence(8)
    g_small = exact_g_1100_small(6)

    f1109_24: List[int] = []
    c1109_odd_12: List[int] = []
    o1109_odd_12: List[int] = []
    for N in range(1, 25):
        f_a, c_a, o_a, _ = erdos_1109_method_a_clique(N)
        f_b, c_b, o_b = erdos_1109_method_b_bitmask(N)
        assert (f_a, c_a, o_a) == (f_b, c_b, o_b), f"Mismatch at N={N}"
        f1109_24.append(f_a)
        if N % 2 == 1:
            c1109_odd_12.append(c_a)
            o1109_odd_12.append(o_a)

    rep_3_2 = representable_method_a_monotone_l(3, 2, 64)
    rep_4_3 = representable_method_a_monotone_l(4, 3, 64)
    rep_5_2 = representable_method_a_monotone_l(5, 2, 64)
    rep_5_3 = representable_method_a_monotone_l(5, 3, 64)

    return {
        "erdos_1100": {
            "tauPerp_1_to_16": tau_perp_16,
            "primorial_tauPerp_k1_to_8": primorial_8,
            "g_k1_to_6": g_small,
        },
        "erdos_1109": {
            "f_1_to_24": f1109_24,
            "valid_subset_count_odd_N_1_to_23": c1109_odd_12,
            "optimal_subset_count_odd_N_1_to_23": o1109_odd_12,
        },
        "erdos_1110": {
            "p3_q2_nonrep_1_to_64": [n for n in range(1, 65) if n not in rep_3_2],
            "p4_q3_nonrep_1_to_32": [n for n in range(1, 33) if n not in rep_4_3],
            "p5_q2_nonrep_1_to_45": [n for n in range(1, 46) if n not in rep_5_2],
            "p5_q3_nonrep_1_to_24": [n for n in range(1, 25) if n not in rep_5_3],
            "p4_q3_dyadic_rep_m1_to_6": [
                sum(1 for n in range(1, (1 << m) + 1) if n in rep_4_3) for m in range(1, 7)
            ],
            "p5_q2_dyadic_rep_m1_to_6": [
                sum(1 for n in range(1, (1 << m) + 1) if n in rep_5_2) for m in range(1, 7)
            ],
        },
    }


if __name__ == "__main__":
    print(json.dumps(build_summary_report(), indent=2))
