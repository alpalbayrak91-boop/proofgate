# SPDX-License-Identifier: MIT
"""Unit test suite for ProofGate G96 (ProofVMM + Recursor-Elimination + BW-Vendi)."""

from __future__ import annotations

import math
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from vitrin.proofgate_g96_proofvmm_recursor_bwvendi_gate import (  # noqa: E402
    GATE_ID,
    LeanDependencyCertificate,
    ProofVmmNode,
    audit_proofvmm_dag,
    audit_recursor_elimination,
    build_cosine_kernel,
    decompose_bures_wasserstein_shift,
    export_g96_sarif,
    extract_python_ast_profile,
    run_self_benchmark,
    vendi_score_order1,
)


class TestProofGateG96(unittest.TestCase):
    def test_proofvmm_clean_dag_zero_gap(self) -> None:
        nodes = [
            ProofVmmNode("a", l_tech=4, l_cred=4),
            ProofVmmNode("b", l_tech=4, l_cred=4, dependencies=("a",)),
            ProofVmmNode("target", l_tech=4, l_cred=4, dependencies=("b",), is_target=True),
        ]
        rep = audit_proofvmm_dag(nodes)
        self.assertTrue(rep.passed)
        self.assertEqual(rep.max_gap, 0)
        self.assertEqual(rep.target_gaps, {"target": 0})

    def test_proofvmm_weakest_link_and_special_case_propagation(self) -> None:
        nodes = [
            ProofVmmNode("leaf_const", l_tech=3, l_cred=3, fixed_constant_special_case=True),
            ProofVmmNode("mid", l_tech=4, l_cred=4, dependencies=("leaf_const",)),
            ProofVmmNode("top", l_tech=4, l_cred=4, dependencies=("mid",), is_target=True),
        ]
        rep = audit_proofvmm_dag(nodes)
        self.assertFalse(rep.passed)
        self.assertEqual(rep.effective_l_tech["top"], 3)
        self.assertEqual(rep.effective_l_cred["top"], 1)
        self.assertEqual(rep.compile_faithfulness_gap["top"], 2)
        self.assertEqual(rep.max_gap, 2)

    def test_proofvmm_cycle_clamps_to_zero(self) -> None:
        nodes = [
            ProofVmmNode("x", l_tech=4, l_cred=4, dependencies=("y",)),
            ProofVmmNode("y", l_tech=4, l_cred=4, dependencies=("x",), is_target=True),
        ]
        rep = audit_proofvmm_dag(nodes)
        self.assertFalse(rep.passed)
        self.assertEqual(rep.cycles_detected, (("x", "y"),))
        self.assertEqual(rep.effective_l_tech["x"], 0)
        self.assertEqual(rep.effective_l_cred["y"], 0)

    def test_proofvmm_auxiliary_untouched_target_and_totalisation(self) -> None:
        nodes = [
            ProofVmmNode("aux1", l_tech=3, l_cred=3, auxiliary_only_untouched_target=True),
            ProofVmmNode("tot1", l_tech=3, l_cred=3, totalisation_trap=True, is_target=True),
        ]
        rep = audit_proofvmm_dag(nodes)
        self.assertFalse(rep.passed)
        self.assertEqual(rep.compile_faithfulness_gap["aux1"], 3)
        self.assertEqual(rep.compile_faithfulness_gap["tot1"], 2)

    def test_recursor_elimination_separates_kernel_validity_from_transport_only(self) -> None:
        cert_transport = LeanDependencyCertificate(
            theorem_name="rh_transport",
            axioms_used=("propext", "Classical.choice", "Quot.sound"),
            reachable_constants=("GeoCert.mk", "anyGeometry"),
            certificate_types=("GeoCert",),
            trivial_true_predicates=("anyGeometry",),
            primitive_projections_only=True,
        )
        rep = audit_recursor_elimination(cert_transport)
        self.assertTrue(rep.kernel_valid)
        self.assertFalse(rep.passed)
        self.assertEqual(rep.inferred_l_tech, 3)
        self.assertEqual(rep.inferred_l_cred, 1)
        self.assertEqual(rep.inferred_gap, 2)
        self.assertEqual(rep.transport_only_types, ("GeoCert",))
        self.assertEqual(rep.trivial_predicates_reached, ("anyGeometry",))

    def test_recursor_elimination_accepts_true_eliminator_and_rejects_sorry(self) -> None:
        cert_ok = LeanDependencyCertificate(
            theorem_name="thm_ok",
            axioms_used=("propext", "Classical.choice", "Quot.sound"),
            reachable_constants=("GeoCert.rec", "geoOf"),
            certificate_types=("GeoCert",),
            trivial_true_predicates=("anyGeometry",),
        )
        rep_ok = audit_recursor_elimination(cert_ok)
        self.assertTrue(rep_ok.kernel_valid)
        self.assertTrue(rep_ok.passed)
        self.assertEqual(rep_ok.inferred_gap, 0)

        cert_bad = LeanDependencyCertificate(
            theorem_name="thm_sorry",
            axioms_used=("propext", "sorryAx"),
            reachable_constants=("GeoCert.rec",),
            certificate_types=("GeoCert",),
            source_snippet="theorem thm_sorry : True := by sorry",
        )
        rep_bad = audit_recursor_elimination(cert_bad)
        self.assertFalse(rep_bad.kernel_valid)
        self.assertFalse(rep_bad.passed)
        self.assertEqual(rep_bad.inferred_l_tech, 0)

    def test_bw_decomposition_conservation_and_spectral_vs_org_separation(self) -> None:
        ref = [
            [0.40, 0.0, 0.0, 0.0],
            [0.0, 0.30, 0.0, 0.0],
            [0.0, 0.0, 0.20, 0.0],
            [0.0, 0.0, 0.0, 0.10],
        ]
        # Pure spectral shift (commuting)
        cur_spec = [
            [0.55, 0.0, 0.0, 0.0],
            [0.0, 0.20, 0.0, 0.0],
            [0.0, 0.0, 0.15, 0.0],
            [0.0, 0.0, 0.0, 0.10],
        ]
        rep_spec = decompose_bures_wasserstein_shift(ref, cur_spec, min_vendi_cur=3.0)
        self.assertLess(rep_spec.conservation_error, 1e-10)
        self.assertGreater(rep_spec.spectral_energy, 0.01)
        self.assertLess(rep_spec.organizational_energy, 1e-10)
        self.assertEqual(rep_spec.dominant_shift, "SPECTRAL_COVERAGE_IMBALANCE")

        # Pure organizational rotation (45 deg in 0-1 plane)
        c = math.cos(math.pi / 4.0)
        s = math.sin(math.pi / 4.0)
        cur_org = [
            [0.40 * c * c + 0.30 * s * s, (0.40 - 0.30) * c * s, 0.0, 0.0],
            [(0.40 - 0.30) * c * s, 0.40 * s * s + 0.30 * c * c, 0.0, 0.0],
            [0.0, 0.0, 0.20, 0.0],
            [0.0, 0.0, 0.0, 0.10],
        ]
        rep_org = decompose_bures_wasserstein_shift(ref, cur_org, min_vendi_cur=3.0)
        self.assertLess(rep_org.conservation_error, 1e-10)
        self.assertGreater(rep_org.organizational_energy, 0.0)
        self.assertGreater(rep_org.vendi_cur, 3.5)

    def test_bw_degenerate_uniform_basis_invariance(self) -> None:
        uniform = [
            [0.25, 0.0, 0.0, 0.0],
            [0.0, 0.25, 0.0, 0.0],
            [0.0, 0.0, 0.25, 0.0],
            [0.0, 0.0, 0.0, 0.25],
        ]
        non_diag = [
            [0.40, 0.10, 0.0, 0.0],
            [0.10, 0.30, 0.0, 0.0],
            [0.0, 0.0, 0.20, 0.0],
            [0.0, 0.0, 0.0, 0.10],
        ]
        rep = decompose_bures_wasserstein_shift(uniform, non_diag, min_vendi_cur=3.0)
        # Uniform I/4 commutes with every operator, so organizational energy must be 0
        self.assertLess(rep.organizational_energy, 1e-10)
        self.assertLess(rep.conservation_error, 1e-10)

    def test_ast_vendi_diversity_and_sarif_export(self) -> None:
        snippets = [
            "def f(x):\n    return x + 1\n",
            "class C:\n    def m(self, a, b):\n        for i in range(a):\n            if i > b:\n                yield i\n",
            "try:\n    xs = [k * 2 for k in range(5) if k % 2 == 0]\nexcept ValueError:\n    xs = []\n",
            "import math\nwith open('x') as fh:\n    val = math.sqrt(len(fh.read()))\n",
        ]
        profiles = [extract_python_ast_profile(s) for s in snippets]
        kern = build_cosine_kernel(profiles)
        vs1 = vendi_score_order1(kern)
        self.assertGreater(vs1, 2.0)

        bench = run_self_benchmark()
        self.assertEqual(bench["gate_id"], GATE_ID)
        self.assertTrue(bench["overall_clean_passed"])
        self.assertEqual(bench["vmm_gapped_max_gap"], 2)
        self.assertEqual(bench["rec_transport_gap"], 2)
        self.assertGreaterEqual(bench["bw_uniform_vendi"], 3.99)

    def test_numeric_and_bool_edge_guards(self) -> None:
        with self.assertRaises(ValueError):
            audit_proofvmm_dag([ProofVmmNode("a", l_tech=True, l_cred=1)])  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            decompose_bures_wasserstein_shift([[float("nan")]], [[1.0]])
        with self.assertRaises(ValueError):
            decompose_bures_wasserstein_shift([[1.0, 2.0], [2.0, 1.0]], [[0.5, 0.0], [0.0, 0.5]])

    def test_zero_ascii36_in_module_and_test(self) -> None:
        mod_text = (ROOT / "vitrin/proofgate_g96_proofvmm_recursor_bwvendi_gate.py").read_text(encoding="utf-8")
        tst_text = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertEqual(mod_text.count(chr(36)), 0)
        self.assertEqual(tst_text.count(chr(36)), 0)


if __name__ == "__main__":
    unittest.main()
