# SPDX-License-Identifier: MIT
"""Pytest & unittest suite for ProofGate G76 (v0.76.2 hardened)."""
from __future__ import annotations

import math
import pathlib
import unittest

from vitrin.proofgate_g76_ac_multiset_gapscore_vendi_gate import (
    MODULE_VERSION,
    audit_lean_trust_boundary,
    canonicalize_python_ac,
    cosine_similarity_matrix,
    evaluate_g76_six_ring_gate,
    exact_loo_vas2_bruteforce,
    exact_loo_vas2_linear,
    export_sarif_v210,
    multiset_feature_vectors,
    run_showcase_benchmark,
    score_gap_candidates,
    validate_psd_kernel,
    vendi_vs2,
)


class TestProofGateG76(unittest.TestCase):
    def test_ac_multiset_collapses_reparenthesized_and_permuted_trees(self) -> None:
        variants = [
            "def f(a, b, c, d):\n    return ((a + b) + c) + d",
            "def g(x, y, z, w):\n    return (x + y) + (z + w)",
            "def h(p, q, r, s):\n    dead = 42\n    return s + (r + (q + p))",
            "def k(u, v, w, t):\n    return (0 + u) + (v + (w + t)) * 1",
        ]
        hashes = {canonicalize_python_ac(src).canonical_sha256 for src in variants}
        raw_hashes = {canonicalize_python_ac(src).raw_unparse_sha256 for src in variants}
        self.assertEqual(len(hashes), 1)
        self.assertEqual(len(raw_hashes), 4)

    def test_ac_absorber_and_constant_folding(self) -> None:
        r1 = canonicalize_python_ac("def f(x, y):\n    return x * 0 * y")
        r2 = canonicalize_python_ac("def g(a, b):\n    return 0")
        self.assertEqual(r1.canonical_sha256, r2.canonical_sha256)

        r3 = canonicalize_python_ac("def f(x):\n    return x + 2 + 3")
        r4 = canonicalize_python_ac("def g(y):\n    return 5 + y")
        self.assertEqual(r3.canonical_sha256, r4.canonical_sha256)

    def test_positional_parameter_order_is_preserved(self) -> None:
        r1 = canonicalize_python_ac("def f(x, y):\n    return x + 2 * y")
        r2 = canonicalize_python_ac("def g(x, y):\n    return 2 * x + y")
        self.assertNotEqual(r1.canonical_sha256, r2.canonical_sha256)

    def test_non_ac_operators_are_never_falsely_merged(self) -> None:
        for op in ("-", "/", "//", "%", "**", "<<", ">>"):
            r1 = canonicalize_python_ac(f"def f(x, y):\n    return x {op} y")
            r2 = canonicalize_python_ac(f"def g(x, y):\n    return y {op} x")
            self.assertNotEqual(r1.canonical_sha256, r2.canonical_sha256, msg=f"False merge on {op}")

    def test_vendi_vs2_and_exact_loo_vas2_parity(self) -> None:
        vecs = [
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
            [1.0, 0.0, 0.0, 0.0],
        ]
        sim = cosine_similarity_matrix(vecs)
        vs2 = vendi_vs2(sim)
        self.assertAlmostEqual(vs2, 25.0 / 7.0, places=12)
        lin = exact_loo_vas2_linear(sim)
        ref = exact_loo_vas2_bruteforce(sim)
        for a, b in zip(lin, ref):
            self.assertAlmostEqual(a, b, places=12)
        self.assertLess(lin[0], lin[1])
        self.assertAlmostEqual(lin[0], lin[4], places=12)

    def test_gap_score_annihilates_clones_and_invalid_candidates(self) -> None:
        q = [1.0, 1.0, 0.0]
        pool = [[1.0, 0.0, 0.0]]
        ranked = score_gap_candidates(
            query_vec=q,
            pool_vecs=pool,
            pool_hashes=["h0"],
            candidates=[
                ("exact_vec_clone", [1.0, 0.0, 0.0], "h1", True),
                ("ac_hash_clone", [0.0, 1.0, 0.0], "h0", True),
                ("invalid_novel", [0.0, 1.0, 0.0], "h2", False),
                ("valid_novel", [0.0, 1.0, 0.0], "h3", True),
            ],
        )
        self.assertEqual(ranked[0].candidate_id, "valid_novel")
        self.assertGreater(ranked[0].gap_score, 0.7)
        for r in ranked[1:]:
            self.assertEqual(r.gap_score, 0.0)

    def test_lean_trust_boundary_classification_and_comment_stripping(self) -> None:
        pure = audit_lean_trust_boundary(
            "-- sorry native_decide\n/- axiom fake -/\ntheorem ok : 1 + 1 = 2 := rfl\n#print axioms ok"
        )
        self.assertEqual(pure.trust_tier, "KERNEL_PURE")
        self.assertTrue(pure.has_print_axioms)
        self.assertEqual(pure.findings, ())

        native = audit_lean_trust_boundary(
            "theorem finite_chk : 2 + 2 = 4 := by native_decide\n#print axioms finite_chk"
        )
        self.assertEqual(native.trust_tier, "NATIVE_REFLECTION")
        self.assertIn("PG76-NATIVE-DECIDE", native.findings)

        unsound = audit_lean_trust_boundary(
            "theorem bad : False := by native_decide; sorry"
        )
        self.assertEqual(unsound.trust_tier, "UNSOUND")
        self.assertIn("PG76-UNSOUND-SORRY", unsound.findings)

    def test_sarif_v210_export_and_showcase_benchmark(self) -> None:
        bench = run_showcase_benchmark()
        self.assertEqual(bench["version"], MODULE_VERSION)
        self.assertEqual(bench["ac_canonical_unique_hashes"], 1)
        self.assertEqual(bench["raw_unparse_unique_hashes"], 4)
        self.assertTrue(bench["positional_distinct"])
        self.assertTrue(bench["non_ac_sub_distinct"])
        self.assertGreaterEqual(float(bench["vendi_vs2_pool6"]), 3.0)
        self.assertLess(float(bench["vas2_max_abs_parity_err"]), 1e-12)
        self.assertEqual(bench["gap_top_candidate"], "cand_novel_valid")
        self.assertEqual(bench["gap_clone_score"], 0.0)
        self.assertEqual(bench["gap_invalid_score"], 0.0)
        self.assertEqual(bench["six_ring_full_bps"], 82800)
        self.assertEqual(bench["six_ring_lock80_bps"], 38400)
        self.assertTrue(bench["six_ring_co_names_empty"])

        sarif = export_sarif_v210(
            [
                {"uri": "pure.lean", "trust_tier": "KERNEL_PURE", "findings": ()},
                {"uri": "nat.lean", "trust_tier": "NATIVE_REFLECTION", "findings": ("PG76-NATIVE-DECIDE",)},
                {"uri": "bad.lean", "trust_tier": "UNSOUND", "findings": ("PG76-UNSOUND-SORRY",)},
            ]
        )
        self.assertEqual(sarif["version"], "2.1.0")
        results = sarif["runs"][0]["results"]
        self.assertEqual(len(results), 2)
        self.assertEqual(results[0]["level"], "warning")
        self.assertEqual(results[1]["level"], "error")

    def test_zero_chr36_hygiene(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "vitrin/proofgate_g76_ac_multiset_gapscore_vendi_gate.py",
            "tests/test_proofgate_g76_ac_multiset_gapscore_vendi_gate.py",
            "formal/ProofGateG76AcMultisetGapScoreSoundness.lean",
        ):
            p = root / rel
            if p.exists():
                self.assertEqual(p.read_bytes().count(36), 0, msg=f"Found chr36 in {rel}")

    # --- v0.76.1 Hardening Regression Tests (G76-D1..D5) ---

    def test_g76_d1_nan_inf_and_empty_pool_hijack_fail_closed(self) -> None:
        ranked = score_gap_candidates(
            query_vec=[1.0, 0.0],
            pool_vecs=[],
            pool_hashes=[],
            candidates=[
                ("nan_cand", [float("nan"), 1.0], "h_nan", True),
                ("inf_cand", [float("inf"), 0.0], "h_inf", True),
                ("clean_cand", [0.5, 0.5], "h_ok", True),
            ],
        )
        self.assertEqual(ranked[0].candidate_id, "clean_cand")
        by_id = {r.candidate_id: r for r in ranked}
        for bad_id in ("nan_cand", "inf_cand"):
            self.assertFalse(by_id[bad_id].valid)
            self.assertEqual(by_id[bad_id].demand, 0.0)
            self.assertEqual(by_id[bad_id].gap_score, 0.0)
        with self.assertRaises(ValueError):
            score_gap_candidates([float("nan"), 1.0], [], [], [])

    def test_g76_d2_lean4_char_interp_rawstr_and_modifiers_fail_closed(self) -> None:
        a1 = audit_lean_trust_boundary('def q : Char := \'"\'\ntheorem pwn : False := by sorry')
        self.assertEqual(a1.trust_tier, "UNSOUND")
        self.assertIn("PG76-UNSOUND-SORRY", a1.findings)

        a2 = audit_lean_trust_boundary('def s := s!"hello {by sorry} world"')
        self.assertEqual(a2.trust_tier, "UNSOUND")
        self.assertIn("PG76-UNSOUND-SORRY", a2.findings)

        a3 = audit_lean_trust_boundary('def doc := r#"sorry axiom"#\ntheorem ok : True := trivial')
        self.assertEqual(a3.trust_tier, "KERNEL_PURE")

        a4 = audit_lean_trust_boundary("noncomputable axiom badAx : False")
        self.assertEqual(a4.trust_tier, "UNSOUND")
        self.assertIn("PG76-UNSOUND-AXIOM", a4.findings)

        a5 = audit_lean_trust_boundary("theorem t : True := Lean.ofReduceNat")
        self.assertEqual(a5.trust_tier, "NATIVE_REFLECTION")
        self.assertIn("PG76-NATIVE-REDUCEBOOL", a5.findings)

        a6 = audit_lean_trust_boundary("theorem g : False := by \u00absorry\u00bb")
        self.assertEqual(a6.trust_tier, "UNSOUND")

    def test_g76_d3_annassign_dead_literal_and_try_finally_padding_pruned(self) -> None:
        base = canonicalize_python_ac("def f(a, b):\n    return a + b")
        ann = canonicalize_python_ac("def g(x, y):\n    dead: int = 999\n    return y + x")
        lit = canonicalize_python_ac("def h(x, y):\n    0\n    None\n    pass\n    return y + x")
        tf = canonicalize_python_ac(
            "def k(x, y):\n    try:\n        return y + x\n    finally:\n        0\n        pass"
        )
        self.assertEqual(base.canonical_sha256, ann.canonical_sha256)
        self.assertEqual(base.canonical_sha256, lit.canonical_sha256)
        self.assertEqual(base.canonical_sha256, tf.canonical_sha256)

    def test_g76_d4_non_psd_and_zero_diag_rejected_fail_closed(self) -> None:
        non_psd = [[1.0, 0.9, 0.9], [0.9, 1.0, -0.9], [0.9, -0.9, 1.0]]
        with self.assertRaises(ValueError):
            validate_psd_kernel(non_psd)
        with self.assertRaises(ValueError):
            vendi_vs2(non_psd)
        with self.assertRaises(ValueError):
            exact_loo_vas2_linear(non_psd)
        with self.assertRaises(ValueError):
            exact_loo_vas2_linear([[0.0, 0.0], [0.0, 0.0]])
        with self.assertRaises(ValueError):
            vendi_vs2([[1.0, float("nan")], [float("nan"), 1.0]])

    def test_g76_d5_boolean_ac_identity_and_absorber_folding(self) -> None:
        b1 = canonicalize_python_ac("def f(x):\n    return (x and True) or False")
        b2 = canonicalize_python_ac("def g(y):\n    return y")
        self.assertEqual(b1.canonical_sha256, b2.canonical_sha256)

        b3 = canonicalize_python_ac("def f(x):\n    return x and False")
        b4 = canonicalize_python_ac("def g(y):\n    return False")
        self.assertEqual(b3.canonical_sha256, b4.canonical_sha256)

        b5 = canonicalize_python_ac("def f(x):\n    return x or True")
        b6 = canonicalize_python_ac("def g(y):\n    return True")
        self.assertEqual(b5.canonical_sha256, b6.canonical_sha256)

    def test_multiset_feature_vectors_shape(self) -> None:
        vecs = multiset_feature_vectors([("A", "B", "A"), ("B", "C")])
        self.assertEqual(len(vecs), 2)
        self.assertEqual(vecs[0], [2.0, 1.0, 0.0])
        self.assertEqual(vecs[1], [0.0, 1.0, 1.0])

    # --- v0.76.2 Hardening Regression Tests (G76-D6..D10) ---

    def test_g76_d6_signed_circle_vectors_remain_psd_across_all_modes(self) -> None:
        angles = [0, 35, 70, 105]
        vecs = [[math.cos(math.radians(a)), math.sin(math.radians(a))] for a in angles]
        for mode in ("gram", "shifted", "squared"):
            sim = cosine_similarity_matrix(vecs, mode=mode)
            validate_psd_kernel(sim)
            vs2 = vendi_vs2(sim)
            self.assertGreaterEqual(vs2, 1.0)
            self.assertLessEqual(vs2, 4.0)
            lin = exact_loo_vas2_linear(sim)
            ref = exact_loo_vas2_bruteforce(sim)
            for a, b in zip(lin, ref):
                self.assertAlmostEqual(a, b, places=12)
        with self.assertRaises(ValueError):
            cosine_similarity_matrix(vecs, mode="relu_invalid")

    def test_g76_d7_if_body_preserved_and_static_dead_branches_pruned(self) -> None:
        r1 = canonicalize_python_ac("def f(x):\n    if x > 0:\n        return x + 1\n    return 0")
        r2 = canonicalize_python_ac("def g(x):\n    if x > 0:\n        return 999999 * x\n    return 0")
        self.assertNotEqual(r1.canonical_sha256, r2.canonical_sha256)

        base = canonicalize_python_ac("def f(x):\n    return x + 1")
        dead_false = canonicalize_python_ac("def g(x):\n    if False:\n        return 12345\n    return x + 1")
        dead_true = canonicalize_python_ac("def h(x):\n    if True and not False:\n        return 1 + x\n    else:\n        return 999")
        self.assertEqual(base.canonical_sha256, dead_false.canonical_sha256)
        self.assertEqual(base.canonical_sha256, dead_true.canonical_sha256)

    def test_g76_d8_lean4_attr_axiom_semicolon_axiom_and_finterp_caught(self) -> None:
        a1 = audit_lean_trust_boundary("@" + "[simp] axiom cheat : False")
        self.assertEqual(a1.trust_tier, "UNSOUND")
        self.assertIn("PG76-UNSOUND-AXIOM", a1.findings)

        a2 = audit_lean_trust_boundary("theorem ok : True := trivial; axiom cheat : False")
        self.assertEqual(a2.trust_tier, "UNSOUND")
        self.assertIn("PG76-UNSOUND-AXIOM", a2.findings)

        a3 = audit_lean_trust_boundary('def fmt := f!"hello {by sorry}"')
        self.assertEqual(a3.trust_tier, "UNSOUND")
        self.assertIn("PG76-UNSOUND-SORRY", a3.findings)

        a4 = audit_lean_trust_boundary('def esc := s!"{{ {by sorry} }}"')
        self.assertEqual(a4.trust_tier, "UNSOUND")
        self.assertIn("PG76-UNSOUND-SORRY", a4.findings)

    def test_g76_d9_for_while_and_augassign_bodies_not_erased(self) -> None:
        f1 = canonicalize_python_ac("def f(n):\n    s = 0\n    for i in range(n):\n        s = s + i\n    return s")
        f2 = canonicalize_python_ac("def g(n):\n    s = 0\n    for i in range(n):\n        s = s * 999\n    return s")
        self.assertNotEqual(f1.canonical_sha256, f2.canonical_sha256)

        w1 = canonicalize_python_ac("def f(n):\n    s = 0\n    while n > 0:\n        s += n\n        n -= 1\n    return s")
        w2 = canonicalize_python_ac("def g(n):\n    s = 0\n    while n > 0:\n        s *= n\n        n -= 1\n    return s")
        self.assertNotEqual(w1.canonical_sha256, w2.canonical_sha256)

    def test_g76_d10_zero_call_six_ring_supermodular_gate_and_lean_parity(self) -> None:
        self.assertEqual(evaluate_g76_six_ring_gate.__code__.co_names, ())
        self.assertEqual(evaluate_g76_six_ring_gate(True, 80, 80, 80, 80, 80), -35000)
        self.assertEqual(evaluate_g76_six_ring_gate(80.0, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(evaluate_g76_six_ring_gate(101, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(evaluate_g76_six_ring_gate(-1, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(evaluate_g76_six_ring_gate("80", 80, 80, 80, 80, 80), -31000)  # type: ignore[arg-type]
        self.assertEqual(evaluate_g76_six_ring_gate(59, 60, 60, 60, 60, 60), -28500)
        self.assertEqual(evaluate_g76_six_ring_gate(60, 60, 60, 60, 60, 60), 3600)
        self.assertEqual(evaluate_g76_six_ring_gate(80, 80, 80, 80, 80, 80), 38400)
        self.assertEqual(evaluate_g76_six_ring_gate(100, 100, 100, 100, 100, 100), 82800)
        # Separation cliff = 32100 bps
        self.assertEqual(
            evaluate_g76_six_ring_gate(60, 60, 60, 60, 60, 60)
            - evaluate_g76_six_ring_gate(59, 60, 60, 60, 60, 60),
            32100,
        )
        # Cyclic mixed discrete Hessian = +2 bps
        h = (
            evaluate_g76_six_ring_gate(71, 76, 80, 85, 90, 95)
            - evaluate_g76_six_ring_gate(71, 75, 80, 85, 90, 95)
            - evaluate_g76_six_ring_gate(70, 76, 80, 85, 90, 95)
            + evaluate_g76_six_ring_gate(70, 75, 80, 85, 90, 95)
        )
        self.assertEqual(h, 2)


if __name__ == "__main__":
    unittest.main()
