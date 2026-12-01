# SPDX-License-Identifier: MIT
"""Tests for CloakFEM AST v3.2 (PG-AST-V3-D11..D16), GapScore, VAS_1/VAS_2, and Exact Closed e-BH."""
from __future__ import annotations

import ast
import contextlib
from fractions import Fraction
import inspect
import io
import itertools
import json
import pathlib
import random
import unittest

from proofgate import (
    CLOAKFEM_AST_V3_VERSION,
    audit_ast_operator_gap_vas_ebh_v32,
    audit_lean_substance,
    build_ast_v32_gap_vas_showcase_pool,
    check_lean_source,
    check_python_source_v3,
    closed_ebh_select_exact,
    compute_gap_detection_scores,
    compute_vendi_vs1_vs2_vas1_vas2,
    discover_lean_toolchain,
    export_sarif,
    findings_from_gate_result,
    proofgate_ast_v32_cloudrun_gap_gate_bps,
    replay_lean_kernel,
    run_ast_v32_self_test,
)
from proofgate.cli import main as cli_main

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


def _bruteforce_closed_ebh_k(evals: list[Fraction], alpha: Fraction) -> int:
    m = len(evals)
    order = sorted(range(m), key=lambda idx: (evals[idx], -idx), reverse=True)
    sorted_e = [evals[i] for i in order]
    best_r = 0
    for r in range(1, m + 1):
        ok = True
        for mask in range(1, 1 << m):
            h0 = [j for j in range(m) if (mask >> j) & 1]
            u = sum(1 for j in h0 if j < r)
            if u == 0:
                continue
            m0 = len(h0)
            null_sum = sum(sorted_e[j] for j in h0)
            if Fraction(m0 * u) > alpha * r * null_sum:
                ok = False
                break
        if ok:
            best_r = r
    return best_r


class TestCloakFemAstV32GapVasClosedEbh(unittest.TestCase):
    def test_d11_d16_all_eleven_live_v31_escapes_closed(self) -> None:
        self.assertEqual(CLOAKFEM_AST_V3_VERSION, "3.2.0")
        escapes = [
            ("D11b_match_capture_repeat", "match 10_000_000:\n    case N:\n        [0] * N\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D11b_match_seq_destructure", "match [10_000_000, 2]:\n    case [N, M]:\n        for i in range(N):\n            pass\n", "REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED"),
            ("D11c_match_guard_eval", "match 1:\n    case _ if eval('1+1'):\n        pass\n", "REJECT_AST_FORBIDDEN_BUILTIN"),
            ("D11d_match_pattern_dunder", "x = 1\nmatch 1:\n    case x.__class__:\n        pass\n", "REJECT_AST_DUNDER_ESCAPE"),
            ("D12a_var_seq_repeat", "buf = [0]\ny = buf * 10_000_000\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D12a_var_aug_repeat", "buf = 'abcd'\nbuf *= 100_000\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D12b_expandtabs_bomb", "s = '\t'.expandtabs(100_000_000)\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D12b_expandtabs_alias", "et = '\t'.expandtabs\ns = et(tabsize=500_000)\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D13_comp_literal_binding", "xs = [i for N in [5_000_000] for i in range(N)]\n", "REJECT_CLOAK_COMPREHENSION_AMPLIFICATION"),
            ("D13_for_literal_binding", "for N in (10_000_000,):\n    y = [0] * N\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D14a_fstring_static_width", "s = f'{1:100000000d}'\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D14a_fstring_dynamic_width", "W = 100_000_000\ns = f'{1:{W}d}'\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D14a_str_format_width", "s = '{:100000000d}'.format(1)\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D14b_printf_static_width", "s = '%100000000d' % 1\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D14b_printf_star_width", "s = '%*d' % (100000000, 1)\n", "REJECT_CLOAK_MEMORY_REPEAT_BOMB"),
            ("D15a_func_call_comp_amp", "def step():\n    return [j for j in range(5000)]\nres = [step() for _ in range(5000)]\n", "REJECT_CLOAK_COMPREHENSION_AMPLIFICATION"),
            ("D15b_direct_recursion", "def fib(k):\n    return 1 if k <= 1 else fib(k - 1) + fib(k - 2)\nfib(80)\n", "REJECT_CLOAK_RECURSION_AMPLIFICATION"),
            ("D15b_mutual_recursion", "def ping(n):\n    return pong(n - 1)\ndef pong(n):\n    return ping(n - 1)\n", "REJECT_CLOAK_RECURSION_AMPLIFICATION"),
            ("D16_itertools_product", "import itertools\nout = list(itertools.product(range(500), repeat=3))\n", "REJECT_CLOAK_COMBINATORIAL_EXPLOSION"),
            ("D16_itertools_from_comb", "from itertools import combinations as comb\nout = list(comb(range(200), 5))\n", "REJECT_CLOAK_COMBINATORIAL_EXPLOSION"),
        ]
        for tag, code, expected in escapes:
            res = check_python_source_v3(code)
            self.assertEqual(res.verdict, "REJECT", f"{tag} escaped!")
            self.assertIn(expected, res.violations, f"{tag} missing {expected}: {res.violations}")
            sarif = export_sarif(findings_from_gate_result(res.to_dict(), artifact_uri="t.py", source=code))
            sarif.pop(chr(36) + "schema", None)
            self.assertNotIn(chr(36), json.dumps(sarif))

    def test_d11_d16_benign_idioms_zero_false_positives(self) -> None:
        benign_snippets = [
            "match 16:\n    case N if N < 64:\n        xs = [0] * N\n",
            "a, b = [1, 2, 3], [0]\na, b = b, a\ny = a * 50_000\n",
            "s = '\t'.expandtabs(8)\nf = f'{42:08d}'\np = '%06d' % 7\n",
            "xs = [i for N in [4, 8, 12] for i in range(N)]\n",
            "for x in [0, 2]:\n    if x == 0:\n        y = 1\n",
            "def helper(v):\n    return [k + v for k in range(20)]\nout = [helper(i) for i in range(20)]\n",
            "import itertools as it\npairs = list(it.combinations(range(12), 3))\ngrid = list(it.product(range(10), repeat=2))\n",
        ]
        for src in benign_snippets:
            res = check_python_source_v3(src)
            self.assertEqual(res.verdict, "ACCEPT", f"False positive on:\n{src}\nviolations={res.violations}")

    def test_closed_ebh_2pow_m_bruteforce_oracle_and_monte_carlo_fdr(self) -> None:
        # Strict separation witness E = (10, 3, 2, 0), alpha = 1/2
        w = closed_ebh_select_exact([10, 3, 2, 0], alpha=Fraction(1, 2))
        self.assertEqual(w["baseline_ebh_k"], 1)
        self.assertEqual(w["closed_ebh_k"], 3)
        self.assertEqual(w["strict_gain"], 2)

        # Exact 2^m - 1 subset oracle parity across 300 random rational vectors (m = 1..6)
        rng = random.Random(2026112904)
        for _ in range(300):
            m = rng.randint(1, 6)
            alpha = Fraction(rng.choice([1, 2, 3, 5]), 10)
            evals = [Fraction(rng.randint(0, 40), rng.choice([1, 2, 4, 5])) for _ in range(m)]
            fast = closed_ebh_select_exact(evals, alpha=alpha)
            oracle_k = _bruteforce_closed_ebh_k(evals, alpha)
            self.assertEqual(fast["closed_ebh_k"], oracle_k)
            self.assertGreaterEqual(fast["closed_ebh_k"], fast["baseline_ebh_k"])
            self.assertTrue(set(fast["baseline_ebh_indices"]).issubset(set(fast["closed_ebh_indices"])))

        # Arbitrary-dependence (comonotonic/block-correlated) Monte Carlo FDR <= alpha
        alpha_mc = Fraction(1, 5)
        trials = 800
        fdr_base = 0.0
        fdr_closed = 0.0
        rej_base_tot = 0
        rej_closed_tot = 0
        for _ in range(trials):
            # Shared latent shock U induces strong positive/negative cross-dependence among 4 nulls (E[E_i]=1)
            u_lat = rng.random()
            null_e = [
                Fraction(5, 1) if u_lat < 0.20 else Fraction(0),
                Fraction(4, 1) if (1.0 - u_lat) < 0.25 else Fraction(0),
                Fraction(2, 1) if u_lat < 0.50 else Fraction(0),
                Fraction(1, 1),
            ]
            sig_e = [Fraction(rng.choice([32, 36, 40]), 1), Fraction(rng.choice([10, 12, 14]), 1)]
            vec = sig_e + null_e  # indices 0,1 are signals; 2,3,4,5 are true nulls
            rep = closed_ebh_select_exact(vec, alpha=alpha_mc)
            rb = rep["baseline_ebh_indices"]
            rc = rep["closed_ebh_indices"]
            rej_base_tot += len(rb)
            rej_closed_tot += len(rc)
            if rb:
                fdr_base += sum(1 for i in rb if i >= 2) / len(rb)
            if rc:
                fdr_closed += sum(1 for i in rc if i >= 2) / len(rc)
        self.assertLessEqual(fdr_base / trials, float(alpha_mc))
        self.assertLessEqual(fdr_closed / trials, float(alpha_mc))
        self.assertGreater(rej_closed_tot, rej_base_tot)

    def test_gap_score_vas1_vas2_and_showcase_portfolio_v32(self) -> None:
        # Clone collapse test on VAS_1, VAS_2, and GapScore
        clone_mat = [
            [1.0, 1.0, 0.0],
            [1.0, 1.0, 0.0],
            [0.0, 0.0, 1.0],
        ]
        vas_c = compute_vendi_vs1_vs2_vas1_vas2(clone_mat)
        gap_c = compute_gap_detection_scores([1.0, 1.0, 1.0], clone_mat)
        self.assertAlmostEqual(gap_c["gap_scores"][0], 0.0, places=9)
        self.assertAlmostEqual(gap_c["gap_scores"][1], 0.0, places=9)
        self.assertAlmostEqual(gap_c["gap_scores"][2], 1.0, places=9)
        self.assertLess(vas_c["vas1"][0], vas_c["vas1"][2])
        self.assertLess(vas_c["vas2"][0], vas_c["vas2"][2])

        pool10 = build_ast_v32_gap_vas_showcase_pool()
        rep = audit_ast_operator_gap_vas_ebh_v32(pool10, min_qvs2=3.0, min_mean_gap_score=0.45, ebh_alpha=Fraction(1, 5))
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertEqual(rep["n_candidates"], 10)
        self.assertGreater(rep["qvs2"], 6.5)
        self.assertGreater(rep["vs1"], 8.0)
        self.assertGreater(rep["mean_gap_score"], 0.55)
        self.assertGreater(rep["closed_ebh"]["closed_ebh_k"], rep["closed_ebh"]["baseline_ebh_k"])
        self.assertTrue(all(v > 0.0 for v in rep["vas1_loo"]))
        self.assertTrue(all(v > 0.0 for v in rep["vas2_linear"]))

        # CLI --showcase-v32 check
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["check-ast-v3", "--showcase-v32"])
        self.assertEqual(rc, 0)
        out_txt = buf.getvalue()
        self.assertNotIn(chr(36), out_txt)
        parsed = json.loads(out_txt)
        self.assertEqual(parsed["verdict"], "ACCEPT")
        self.assertEqual(parsed["d11_d16_closed"], 11)

    def test_pure_ast_v32_gate_all_int_ood_and_10000_pbt(self) -> None:
        src = inspect.getsource(proofgate_ast_v32_cloudrun_gap_gate_bps)
        tree = ast.parse(src)
        forbidden = (
            ast.Call,
            ast.Attribute,
            ast.Subscript,
            ast.For,
            ast.AsyncFor,
            ast.While,
            ast.Import,
            ast.ImportFrom,
            ast.Lambda,
            ast.ListComp,
            ast.SetComp,
            ast.DictComp,
            ast.GeneratorExp,
        )
        self.assertEqual([type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)], [])
        self.assertEqual(proofgate_ast_v32_cloudrun_gap_gate_bps.__code__.co_names, ())

        # Non-int/bool spoofs -> -34000; arbitrary negative/huge OOD ints -> -31000!
        for bad in (True, False, 80.0, "80", None, [80], {"a": 1}):
            self.assertEqual(proofgate_ast_v32_cloudrun_gap_gate_bps(bad, 80, 80, 80, 80, 80), -34000)
        for ood in (-1, -999_999, 101, 10**30):
            self.assertEqual(proofgate_ast_v32_cloudrun_gap_gate_bps(ood, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(proofgate_ast_v32_cloudrun_gap_gate_bps(59, 100, 100, 100, 100, 100), -28000)
        self.assertEqual(proofgate_ast_v32_cloudrun_gap_gate_bps(60, 60, 60, 60, 60, 60), 6200)
        self.assertEqual(proofgate_ast_v32_cloudrun_gap_gate_bps(80, 80, 80, 80, 80, 80), 32360)
        self.assertEqual(proofgate_ast_v32_cloudrun_gap_gate_bps(100, 100, 100, 100, 100, 100), 68120)
        self.assertEqual(proofgate_ast_v32_cloudrun_gap_gate_bps(100, 100, 100, 96, 98, 100), 66108)

        rng = random.Random(2026112942)
        for _ in range(10_000):
            coords = [rng.randint(60, 99) for _ in range(6)]
            base = proofgate_ast_v32_cloudrun_gap_gate_bps(*coords)
            self.assertGreaterEqual(base, 6200)
            self.assertLessEqual(base, 68120)
            # Cyclic rotation invariance
            rot = coords[1:] + coords[:1]
            self.assertEqual(base, proofgate_ast_v32_cloudrun_gap_gate_bps(*rot))
            i = rng.randrange(6)
            j = (i + 1) % 6
            c_i = list(coords)
            c_i[i] += 1
            c_j = list(coords)
            c_j[j] += 1
            c_ij = list(coords)
            c_ij[i] += 1
            c_ij[j] += 1
            self.assertGreaterEqual(proofgate_ast_v32_cloudrun_gap_gate_bps(*c_i) - base, 178)
            hess = (
                proofgate_ast_v32_cloudrun_gap_gate_bps(*c_ij)
                - proofgate_ast_v32_cloudrun_gap_gate_bps(*c_i)
                - proofgate_ast_v32_cloudrun_gap_gate_bps(*c_j)
                + base
            )
            self.assertEqual(hess, 2)

    def test_lean_v32_soundness_substance_and_optional_kernel_replay(self) -> None:
        lean_p = REPO_ROOT / "formal" / "ProofGateAstV32CloudRunGapVendiSoundness.lean"
        txt = lean_p.read_text(encoding="utf-8")
        self.assertEqual(txt.count(chr(36)), 0)
        sg = check_lean_source(txt, require_print_axioms=True, require_auto_implicit_false=True, check_vacuity=True, strict=True)
        self.assertEqual(sg.verdict, "ACCEPT", sg.violations)
        sub = audit_lean_substance(txt, min_substance_bps=9500, strict=True)
        self.assertEqual(sub["verdict"], "ACCEPT")
        self.assertEqual(sub["substance_bps"], 10000)
        import os
        req_lean = os.environ.get('PROOFGATE_REQUIRE_LEAN_TESTS', '').strip() == '1'
        if discover_lean_toolchain() is None:
            if req_lean:
                self.fail('PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean binary was not found')
        else:
            rk = replay_lean_kernel(lean_p, fresh=False, require_toolchain=True)
            self.assertEqual(rk.verdict, "ACCEPT", rk.stderr_excerpt)


if __name__ == "__main__":
    unittest.main()
