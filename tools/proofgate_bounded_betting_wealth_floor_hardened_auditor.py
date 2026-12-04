# SPDX-License-Identifier: MIT
"""ProofGate Bounded Betting & Wealth Floor Hardened Auditor (KOMUTAN-HAKEM-BLG-917B724A).

Closes D1 (negative-input sign-inverted gain/loss leakage) and D2/D3 (unguarded
multi-step bet_trajectory floor breach & hostile int/list dunder execution).
1:1 bit-exact signed-integer parity with
formal/ProofGateBoundedBettingWealthFloorHardened.lean (T15..T18).
Zero external dependencies, zero float/NaN leakage, zero chr(36).
"""

from __future__ import annotations

import json
import random
import time
import unittest
from typing import Any

BPS: int = 10000
DENOM: int = 100000000
VETO_DOMAIN: int = -30000
VETO_STAKE_CAP: int = -28000
VETO_RETURN_BOUND: int = -27000


def _is_exact_int(x: Any) -> bool:
    return type(x) is int


def raw_gain_int_safe(surplus: int, lam: int, r: int) -> int:
    if not (_is_exact_int(surplus) and _is_exact_int(lam) and _is_exact_int(r)):
        raise TypeError("raw_gain_int_safe requires exact int inputs")
    if surplus <= 0 or lam <= 0 or r <= 0:
        return 0
    return (surplus * lam * r) // DENOM


def raw_loss_int_safe(surplus: int, lam: int, loss_mag: int) -> int:
    if not (_is_exact_int(surplus) and _is_exact_int(lam) and _is_exact_int(loss_mag)):
        raise TypeError("raw_loss_int_safe requires exact int inputs")
    if surplus <= 0 or lam <= 0 or loss_mag <= 0:
        return 0
    return (surplus * lam * loss_mag + (DENOM - 1)) // DENOM


def bet_step_int_safe(w: int, floor: int, lam: int, r: int) -> int:
    if not (_is_exact_int(w) and _is_exact_int(floor) and _is_exact_int(lam) and _is_exact_int(r)):
        raise TypeError("bet_step_int_safe requires exact int inputs")
    s = w - floor
    if r >= 0:
        return w + raw_gain_int_safe(s, lam, r)
    return w - raw_loss_int_safe(s, lam, -r)


def bounded_betting_trajectory_gate_bps(
    w: Any,
    floor: Any,
    lam_max: Any,
    r_max: Any,
    steps: Any,
) -> int:
    if not (
        _is_exact_int(w)
        and _is_exact_int(floor)
        and _is_exact_int(lam_max)
        and _is_exact_int(r_max)
    ):
        return VETO_DOMAIN
    if type(steps) is not list and type(steps) is not tuple:
        return VETO_DOMAIN
    if floor < 0 or w < floor or lam_max < 0 or lam_max > BPS or r_max < 0:
        return VETO_DOMAIN
    cur = w
    for item in steps:
        if (type(item) is not tuple and type(item) is not list) or len(item) != 2:
            return VETO_DOMAIN
        lam, r = item[0], item[1]
        if not (_is_exact_int(lam) and _is_exact_int(r)):
            return VETO_DOMAIN
        if lam < 0 or lam > lam_max:
            return VETO_STAKE_CAP
        if r < -BPS or r > r_max:
            return VETO_RETURN_BOUND
        cur = bet_step_int_safe(cur, floor, lam, r)
    return cur


class _HostileInt(int):
    dunder_hits: int = 0

    def __lt__(self, other: Any) -> bool:
        _HostileInt.dunder_hits += 1
        return super().__lt__(other)

    def __gt__(self, other: Any) -> bool:
        _HostileInt.dunder_hits += 1
        return super().__gt__(other)

    def __le__(self, other: Any) -> bool:
        _HostileInt.dunder_hits += 1
        return super().__le__(other)

    def __ge__(self, other: Any) -> bool:
        _HostileInt.dunder_hits += 1
        return super().__ge__(other)

    def __sub__(self, other: Any) -> int:
        _HostileInt.dunder_hits += 1
        return super().__sub__(other)


class _HostileList(list):
    iter_hits: int = 0

    def __iter__(self):
        _HostileList.iter_hits += 1
        return super().__iter__()


class TestHardenedBoundedBetting(unittest.TestCase):
    def test_01_lean_t18_closed_term_parity(self) -> None:
        self.assertEqual(raw_gain_int_safe(10000, 5000, -100), 0)
        self.assertEqual(raw_loss_int_safe(-1, 1, 1), 0)
        self.assertEqual(bet_step_int_safe(1000, 2000, 5000, -10000), 1000)
        self.assertEqual(bounded_betting_trajectory_gate_bps(10000, 2000, 10000, 50000, [(15000, -10000)]), VETO_STAKE_CAP)
        self.assertEqual(bounded_betting_trajectory_gate_bps(10000, 2000, 10000, 50000, [(5000, -10000), (5000, -10001)]), VETO_RETURN_BOUND)
        self.assertEqual(bounded_betting_trajectory_gate_bps(10000, 2000, 10000, 50000, [(5000, -10000), (10000, -10000), (5000, 10000)]), 2000)
        self.assertEqual(bounded_betting_trajectory_gate_bps(1000, 2000, 10000, 50000, []), VETO_DOMAIN)

    def test_02_adversarial_zero_dunder_and_hostile_list(self) -> None:
        _HostileInt.dunder_hits = 0
        _HostileList.iter_hits = 0
        self.assertEqual(bounded_betting_trajectory_gate_bps(_HostileInt(10000), 2000, 10000, 50000, [(5000, -10000)]), VETO_DOMAIN)
        self.assertEqual(bounded_betting_trajectory_gate_bps(10000, 2000, 10000, 50000, [(_HostileInt(5000), -10000)]), VETO_DOMAIN)
        self.assertEqual(bounded_betting_trajectory_gate_bps(10000, 2000, 10000, 50000, _HostileList([(5000, -10000)])), VETO_DOMAIN)
        self.assertEqual(bounded_betting_trajectory_gate_bps(True, False, 10000, 50000, [(True, True)]), VETO_DOMAIN)
        self.assertEqual(_HostileInt.dunder_hits, 0)
        self.assertEqual(_HostileList.iter_hits, 0)

    def test_03_pbt_5000_multistep_floor_and_veto_invariants(self) -> None:
        rng = random.Random(20261129)
        for _ in range(5000):
            floor = rng.randint(0, 100000)
            w = floor + rng.randint(0, 500000)
            lam_max = rng.randint(0, BPS)
            r_max = rng.randint(0, 50000)
            steps = [(rng.randint(0, lam_max), rng.randint(-BPS, r_max)) for _ in range(rng.randint(0, 8))]
            res = bounded_betting_trajectory_gate_bps(w, floor, lam_max, r_max, steps)
            self.assertGreaterEqual(res, floor)
            self.assertGreaterEqual(res, 0)


def run_self_test() -> dict[str, Any]:
    t0 = time.perf_counter()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestHardenedBoundedBetting)
    result = unittest.TextTestRunner(verbosity=0).run(suite)
    return {
        "status": "PASS" if result.wasSuccessful() else "FAIL",
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "pbt_cases": 5000,
        "hostile_int_dunders": _HostileInt.dunder_hits,
        "hostile_list_iters": _HostileList.iter_hits,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "cost_usd": "0.0000 USD",
    }


if __name__ == "__main__":
    rep = run_self_test()
    print(json.dumps(rep, ensure_ascii=True))
    if rep["status"] != "PASS":
        raise SystemExit(1)
