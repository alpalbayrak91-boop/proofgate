# SPDX-License-Identifier: MIT
"""
Pytest suite for AlpLab IS-GUNDEM-01: Erdos #1134, #1136, and #1161 small-value sequences.
Cost: 0.0000 USD.
"""
from tools.erdos_1134_1136_1161_small_values import (
    erdos1134_elements_bfs,
    erdos1134_is_member_topdown,
    klarner_variant_elements_bfs,
    klarner_variant_is_member_topdown,
    in_mueller_set_mod,
    in_mueller_set_odd_part,
    erdos1136_extremal_and_count_backtrack,
    erdos1136_extremal_and_count_components,
    erdos1161_order_counts_bruteforce,
    erdos1161_order_counts_partitions,
    erdos1161_beker_answer,
    oeis_a124195_sequence,
)


def test_erdos_1134_dual_methods_and_sequences():
    bfs_256 = erdos1134_elements_bfs(256)
    memo = {1: True}
    topdown_256 = [n for n in range(1, 257) if erdos1134_is_member_topdown(n, memo)]
    assert bfs_256 == topdown_256
    assert bfs_256[:15] == [1, 3, 4, 7, 9, 10, 13, 15, 19, 21, 22, 25, 27, 28, 31]

    dyadic_counts = [sum(1 for x in bfs_256 if x <= (1 << n)) for n in range(9)]
    assert dyadic_counts == [1, 1, 3, 4, 8, 15, 27, 45, 82]

    linear_6n = [sum(1 for x in bfs_256 if x <= 6 * n) for n in range(1, 13)]
    assert linear_6n == [3, 6, 8, 11, 14, 15, 17, 20, 21, 24, 27, 28]


def test_erdos_1134_klarner_variant_dual_methods():
    k_bfs = klarner_variant_elements_bfs(256)
    memo = {0: True}
    k_top = [n for n in range(0, 257) if klarner_variant_is_member_topdown(n, memo)]
    assert k_bfs == k_top
    assert k_bfs[:15] == [0, 2, 3, 4, 6, 8, 11, 12, 14, 15, 16, 20, 21, 22, 24]

    k_dyadic = [sum(1 for x in k_bfs if x <= (1 << n)) for n in range(9)]
    assert k_dyadic == [1, 2, 4, 6, 11, 20, 36, 69, 134]


def test_erdos_1136_mueller_and_extremal_counts():
    for n in range(1, 201):
        assert in_mueller_set_mod(n) == in_mueller_set_odd_part(n)

    mueller_15 = [n for n in range(1, 32) if in_mueller_set_odd_part(n)]
    assert mueller_15 == [3, 6, 7, 11, 12, 14, 15, 19, 22, 23, 24, 27, 28, 30, 31]

    max_cards = []
    subset_counts = []
    for n in range(1, 15):
        m1, c1 = erdos1136_extremal_and_count_backtrack(n)
        m2, c2 = erdos1136_extremal_and_count_components(n)
        assert (m1, c1) == (m2, c2)
        mueller_prefix = sum(1 for x in range(1, n + 1) if in_mueller_set_odd_part(x))
        assert m1 == mueller_prefix
        max_cards.append(m1)
        subset_counts.append(c1)

    assert max_cards == [0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 4, 5, 5, 6]
    assert subset_counts == [1, 1, 2, 2, 3, 6, 12, 12, 18, 27, 45, 90, 144, 288]


def test_erdos_1161_dual_methods_and_beker_identity():
    max_f_seq = []
    second_f_seq = []
    argmax_k_seq = []
    for n in range(1, 9):
        c_part = erdos1161_order_counts_partitions(n)
        if n <= 7:
            c_bf = erdos1161_order_counts_bruteforce(n)
            assert c_part == c_bf
        mv = max(c_part.values())
        ak = min(k for k, v in c_part.items() if v == mv)
        sv = sorted(c_part.values(), reverse=True)
        second_v = sv[1] if len(sv) > 1 else 0
        max_f_seq.append(mv)
        second_f_seq.append(second_v)
        argmax_k_seq.append(ak)

    assert max_f_seq == [1, 1, 3, 9, 30, 240, 1470, 10640]
    assert second_f_seq == [0, 1, 2, 8, 25, 180, 840, 5760]
    assert argmax_k_seq == [1, 1, 2, 2, 4, 6, 6, 6]

    beker_24 = [erdos1161_beker_answer(n) for n in range(1, 25)]
    a124195_24 = oeis_a124195_sequence(24)
    assert beker_24 == a124195_24
    assert beker_24[:16] == [1, 1, 2, 2, 4, 4, 6, 6, 6, 8, 10, 10, 12, 12, 12, 12]

import unittest


class TestErdos113411361161SmallValuesUnittest(unittest.TestCase):
    def test_01_erdos_1134_dual_methods_and_sequences(self) -> None:
        test_erdos_1134_dual_methods_and_sequences()

    def test_02_erdos_1134_klarner_variant_dual_methods(self) -> None:
        test_erdos_1134_klarner_variant_dual_methods()

    def test_03_erdos_1136_mueller_and_extremal_counts(self) -> None:
        test_erdos_1136_mueller_and_extremal_counts()

    def test_04_erdos_1161_dual_methods_and_beker_identity(self) -> None:
        test_erdos_1161_dual_methods_and_beker_identity()


if __name__ == "__main__":
    unittest.main()
