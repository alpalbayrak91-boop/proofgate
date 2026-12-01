# SPDX-License-Identifier: MIT
"""
AlpLab KONU-3-LEAN4-META-DENETIM — IS-GUNDEM-01
Dual-method exact small-value generator & verifier for Erdos #1134, #1136, and #1161.
Cost: 0.0000 USD.
"""
from __future__ import annotations
from collections import Counter
import itertools
import math
from typing import Dict, List, Tuple


# --- 1. ERDOS #1134 (FormalConjectures/ErdosProblems/1134.lean) ---
def erdos1134_elements_bfs(limit: int) -> List[int]:
    """Bottom-up BFS closure of {1} under x -> 2x+1, 3x+1, 6x+1 up to `limit`."""
    visited = {1}
    queue = [1]
    while queue:
        x = queue.pop()
        for y in (2 * x + 1, 3 * x + 1, 6 * x + 1):
            if y <= limit and y not in visited:
                visited.add(y)
                queue.append(y)
    return sorted(visited)


def erdos1134_is_member_topdown(n: int, memo: Dict[int, bool] | None = None) -> bool:
    """Top-down recursive membership check for Erdos 1134 set A."""
    if memo is None:
        memo = {1: True}
    if n in memo:
        return memo[n]
    if n < 1:
        return False
    res = False
    if (n - 1) % 2 == 0 and erdos1134_is_member_topdown((n - 1) // 2, memo):
        res = True
    elif (n - 1) % 3 == 0 and erdos1134_is_member_topdown((n - 1) // 3, memo):
        res = True
    elif (n - 1) % 6 == 0 and erdos1134_is_member_topdown((n - 1) // 6, memo):
        res = True
    memo[n] = res
    return res


def klarner_variant_elements_bfs(limit: int) -> List[int]:
    """Bottom-up BFS closure of {0} under x -> 2x, 3x+2, 6x+3 up to `limit`."""
    visited = {0}
    queue = [0]
    while queue:
        x = queue.pop()
        for y in (2 * x, 3 * x + 2, 6 * x + 3):
            if 0 < y <= limit and y not in visited:
                visited.add(y)
                queue.append(y)
    return sorted(visited)


def klarner_variant_is_member_topdown(n: int, memo: Dict[int, bool] | None = None) -> bool:
    """Top-down recursive membership check for Klarner's variant (erdos_1134.variants.klarner)."""
    if memo is None:
        memo = {0: True}
    if n in memo:
        return memo[n]
    if n <= 1:
        return n == 0
    res = False
    if n % 2 == 0 and klarner_variant_is_member_topdown(n // 2, memo):
        res = True
    elif (n - 2) % 3 == 0 and klarner_variant_is_member_topdown((n - 2) // 3, memo):
        res = True
    elif n >= 3 and (n - 3) % 6 == 0 and klarner_variant_is_member_topdown((n - 3) // 6, memo):
        res = True
    memo[n] = res
    return res


# --- 2. ERDOS #1136 (FormalConjectures/ErdosProblems/1136.lean) ---
def in_mueller_set_mod(n: int) -> bool:
    """Direct definition from 1136.lean: exists i >= 0, n == 3 * 2^i (mod 2^(i+2))."""
    if n <= 0:
        return False
    for i in range(n.bit_length() + 2):
        if n % (1 << (i + 2)) == 3 * (1 << i):
            return True
    return False


def in_mueller_set_odd_part(n: int) -> bool:
    """Odd-part characterization (OEIS A091067): oddPart(n) == 3 (mod 4)."""
    if n <= 0:
        return False
    odd_part = n // (n & -n)
    return (odd_part % 4) == 3


def erdos1136_extremal_and_count_backtrack(n: int) -> Tuple[int, int]:
    """Exact branch-and-bound max cardinality and valid subset count for AvoidsPowersOfTwo on {1..n}."""
    pow2s = {1 << k for k in range(20)}
    cands = [x for x in range(1, n + 1) if x not in pow2s]

    def solve(idx: int, chosen: Tuple[int, ...]) -> Tuple[int, int]:
        if idx == len(cands):
            return len(chosen), 1
        x = cands[idx]
        m0, c0 = solve(idx + 1, chosen)
        if all((x + y) not in pow2s for y in chosen):
            m1, c1 = solve(idx + 1, chosen + (x,))
            return max(m0, m1), c0 + c1
        return m0, c0

    return solve(0, ())


def erdos1136_extremal_and_count_components(n: int) -> Tuple[int, int]:
    """Second independent method via connected components of the 2^k-sum conflict graph on {1..n} \\ {2^k}."""
    pow2s = {1 << k for k in range(20)}
    verts = [x for x in range(1, n + 1) if x not in pow2s]
    adj = {v: [] for v in verts}
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if (verts[i] + verts[j]) in pow2s:
                adj[verts[i]].append(verts[j])
                adj[verts[j]].append(verts[i])
    visited = set()
    mis_total = 0
    cnt_total = 1
    for v in verts:
        if v not in visited:
            comp = []
            q = [v]
            visited.add(v)
            while q:
                curr = q.pop()
                comp.append(curr)
                for nb in adj[curr]:
                    if nb not in visited:
                        visited.add(nb)
                        q.append(nb)
            best_c = 0
            cnt_c = 0
            m = len(comp)
            for mask in range(1 << m):
                chosen = [comp[i] for i in range(m) if (mask >> i) & 1]
                s_chosen = set(chosen)
                if all(nb not in s_chosen for u in chosen for nb in adj[u]):
                    cnt_c += 1
                    best_c = max(best_c, len(chosen))
            mis_total += best_c
            cnt_total *= cnt_c
    return mis_total, cnt_total


# --- 3. ERDOS #1161 (FormalConjectures/ErdosProblems/1161.lean) ---
def perm_order(p: Tuple[int, ...]) -> int:
    n = len(p)
    visited = [False] * n
    lcm_val = 1
    for i in range(n):
        if not visited[i]:
            c = 0
            curr = i
            while not visited[curr]:
                visited[curr] = True
                curr = p[curr]
                c += 1
            lcm_val = (lcm_val * c) // math.gcd(lcm_val, c)
    return lcm_val


def erdos1161_order_counts_bruteforce(n: int) -> Dict[int, int]:
    """Method A: Exact enumeration of all n! permutations in S_n."""
    counts: Dict[int, int] = {}
    for p in itertools.permutations(range(n)):
        o = perm_order(p)
        counts[o] = counts.get(o, 0) + 1
    return counts


def _partitions(n: int, max_val: int | None = None):
    if max_val is None:
        max_val = n
    if n == 0:
        yield []
        return
    for i in range(min(n, max_val), 0, -1):
        for p in _partitions(n - i, i):
            yield [i] + p


def erdos1161_order_counts_partitions(n: int) -> Dict[int, int]:
    """Method B: Exact Cauchy cycle-type conjugate class formula over partitions of n."""
    counts: Dict[int, int] = {}
    n_fact = math.factorial(n)
    for part in _partitions(n):
        ord_val = 1
        for c in part:
            ord_val = (ord_val * c) // math.gcd(ord_val, c)
        denom = 1
        for length, mult in Counter(part).items():
            denom *= (length ** mult) * math.factorial(mult)
        counts[ord_val] = counts.get(ord_val, 0) + (n_fact // denom)
    return counts


def lcm_upto(m: int) -> int:
    res = 1
    for i in range(1, m + 1):
        res = (res * i) // math.gcd(res, i)
    return res


def erdos1161_beker_answer(n: int) -> int:
    """Beker's erdos_1161.answer(n): least m >= 1 with lcm(1..n-m) | m."""
    for m in range(1, n + 1):
        if m % lcm_upto(n - m) == 0:
            return m
    return n


def oeis_a124195_sequence(limit_n: int) -> List[int]:
    """OEIS A124195: a(1) = 1, a(n) = n - gcd(a(n-1), n)."""
    seq = [1]
    for n in range(2, limit_n + 1):
        seq.append(n - math.gcd(seq[-1], n))
    return seq
