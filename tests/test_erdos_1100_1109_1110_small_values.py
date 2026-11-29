"""Pytest suite for Erdos #1100, #1109, and #1110 small-value verifiers (IS-GUNDEM-01)."""
from __future__ import annotations

from tools.erdos_1100_1109_1110_small_values import (
    erdos_1109_method_a_clique,
    erdos_1109_method_b_bitmask,
    exact_g_1100_small,
    primorial_tau_perp_sequence,
    representable_method_a_monotone_l,
    representable_method_b_div_antichain,
    tau_perp_bitmask_squarefree,
    tau_perp_direct,
)


def test_erdos_1100_tau_perp_and_primorial_separation() -> None:
    # OEIS A140747 on n = 1..16
    seq_16 = [tau_perp_direct(n) for n in range(1, 17)]
    assert seq_16 == [0, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 1, 2, 2, 1]

    # Primorial tauPerp(P_k) for k = 1..8 (new non-OEIS sequence)
    prim_8 = primorial_tau_perp_sequence(8)
    assert prim_8 == [1, 2, 4, 7, 12, 17, 29, 49]

    # Dual-method agreement on squarefree witnesses
    assert tau_perp_direct(2310) == tau_perp_bitmask_squarefree((2, 3, 5, 7, 11)) == 12
    assert tau_perp_direct(14630) == tau_perp_bitmask_squarefree((2, 5, 7, 11, 19)) == 13

    g_info = exact_g_1100_small(6)
    assert [row["g_k"] for row in g_info] == [1, 2, 4, 7, 13, 21]
    assert g_info[4]["g_k"] > g_info[4]["primorial_tau_perp"]
    assert g_info[5]["g_k"] > g_info[5]["primorial_tau_perp"]


def test_erdos_1109_dual_method_and_odd_reduction() -> None:
    f_seq = []
    c_odd = []
    o_odd = []
    for N in range(1, 25):
        f_a, c_a, o_a, _ = erdos_1109_method_a_clique(N)
        f_b, c_b, o_b = erdos_1109_method_b_bitmask(N)
        assert (f_a, c_a, o_a) == (f_b, c_b, o_b)
        f_seq.append(f_a)
        if N % 2 == 1:
            c_odd.append(c_a)
            o_odd.append(o_a)
        else:
            # Step-function parity invariant: adding an even integer 2m never increases valid sets
            _, c_prev, o_prev, _ = erdos_1109_method_a_clique(N - 1)
            assert (f_a, c_a, o_a) == (f_seq[-2], c_prev, o_prev)

    # OEIS A392164 on N = 1..24
    assert f_seq == [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4]
    # New non-OEIS sequences C_1109(2m-1) and O_1109(2m-1) for m = 1..12
    assert c_odd == [1, 2, 4, 6, 6, 8, 10, 13, 16, 25, 34, 52]
    assert o_odd == [1, 2, 1, 2, 2, 3, 4, 6, 8, 4, 8, 4]


def test_erdos_1110_dual_method_antichain_representability() -> None:
    for p, q, limit in [(3, 2, 32), (4, 3, 32), (5, 2, 45), (5, 3, 24)]:
        rep_a = representable_method_a_monotone_l(p, q, limit)
        rep_b = representable_method_b_div_antichain(p, q, limit)
        assert rep_a == rep_b

    # (3, 2): all integers in 1..32 are representable
    rep_32 = representable_method_a_monotone_l(3, 2, 32)
    assert [n for n in range(1, 33) if n not in rep_32] == []

    # (5, 2): non-representable numbers in 1..45 (new non-OEIS sequence)
    rep_52 = representable_method_a_monotone_l(5, 2, 45)
    non_rep_52 = [n for n in range(1, 46) if n not in rep_52]
    assert non_rep_52 == [3, 6, 11, 12, 15, 17, 19, 22, 23, 24, 30, 31, 34, 38, 44]

    # (5, 3): non-representable numbers in 1..22 (new non-OEIS sequence)
    rep_53 = representable_method_a_monotone_l(5, 3, 22)
    non_rep_53 = [n for n in range(1, 23) if n not in rep_53]
    assert non_rep_53 == [2, 4, 6, 7, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22]
