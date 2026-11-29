"""Comprehensive Unittest + 2,400 Deterministic Property-Based Tests (PBT) for ProofGate Core v2.2.

Task ID: KONU-4 / IS-AGUGILO-34052D
Verifies:
  - PG-CORE-V22-E1 .. PG-CORE-V22-E9 closure & benign false-positive freedom
  - KONU-4 Pure-AST zero-call (`co_names == ()`) 6-ring supermodular potential & spectral gap
  - Schur-PSD Vendi (`VS_1`, `VS_2 >= 3.0`) diversity gate + NumPy eigvalsh cross-check
  - Self-hosting verification of 20-theorem `ProofGateCoreV22Trilogy4NineEscapesSoundness.lean`
  - 2,400 deterministic seeded PBT trials (>= 2,000 required)
  - Strict KURAL-3 check (`ord(ch) == 36` count == 0 across all project files)
"""

from __future__ import annotations

import ast
import hashlib
import pathlib
import random
import subprocess
import unittest

import sys
for _cand_dir in (pathlib.Path(__file__).resolve().parent, pathlib.Path(__file__).resolve().parent.parent / "proofgate"):
    if _cand_dir.exists() and str(_cand_dir) not in sys.path:
        sys.path.insert(0, str(_cand_dir))
import core_v22_trilogy4_e1_e9_hardened_gate as gate

def _locate_project_file(fname: str) -> pathlib.Path:
    here = pathlib.Path(__file__).resolve().parent
    for base in (here, here.parent, here.parent / "formal", here.parent / "proofgate", here.parent / "tests"):
        cand = base / fname
        if cand.exists():
            return cand
    return here / fname


def _valid_slsa_statement(
    subjects: list[dict[str, object]],
    builder_id: str = "https://github.com/actions/runner/v2",
) -> dict[str, object]:
    return {
        "_type": gate.IN_TOTO_STATEMENT_V1,
        "subject": subjects,
        "predicateType": gate.SLSA_PROVENANCE_V1,
        "predicate": {
            "buildDefinition": {
                "buildType": "https://slsa-framework.github.io/github-actions-buildtypes/workflow/v1",
                "externalParameters": {"workflow": ".github/workflows/release.yml"},
            },
            "runDetails": {"builder": {"id": builder_id}},
        },
    }


class TestProofGateCoreV22NineEscapes(unittest.TestCase):
    """Targeted unit tests for E1..E9, Pure-AST 6-ring gate, Schur-PSD Vendi, Lean 4.36, and KURAL-3."""

    def setUp(self) -> None:
        self.verifier = gate.ProofGateCoreV22Verifier()

    def test_e1_compound_self_inequality_and_negated_true_rejected(self) -> None:
        escape_snippets = [
            "theorem vac1 (x : Nat) (h : x + 1 ≠ x + 1) : x = 999 := False.elim (h rfl)\n#print axioms vac1\n",
            "theorem vac2 (f : Nat → Nat) (x : Nat) (h : f x ≠ f x) : f x = 0 := False.elim (h rfl)\n#print axioms vac2\n",
            "theorem vac3 (h : ¬ True) : 0 = 1 := False.elim (h trivial)\n#print axioms vac3\n",
            "theorem vac4 (h : Not True) : 0 = 1 := False.elim (h trivial)\n#print axioms vac4\n",
            "theorem vac5 (x : Nat) : (x + 1 ≠ x + 1) → x = 42 := fun h => False.elim (h rfl)\n#print axioms vac5\n",
            "theorem vac6 (x : Nat) (h : ¬ (x + 1 = x + 1)) : x = 7 := False.elim (h rfl)\n#print axioms vac6\n",
        ]
        for src in escape_snippets:
            verdict = self.verifier.check_lean(src)
            self.assertFalse(verdict.accepted, msg=src)
            self.assertEqual(verdict.code, "REJECT_VACUOUS_HYPOTHESIS")
            self.assertEqual(verdict.escape_id, "PG-CORE-V22-E1")

        benign = (
            "theorem add_right_neq (x y : Nat) (h : x + 1 ≠ y + 1) : x ≠ y := by\n"
            "  intro hxy\n  apply h\n  rw [hxy]\n"
            "#print axioms add_right_neq\n"
        )
        self.assertTrue(self.verifier.check_lean(benign).accepted)

    def test_e2_dotted_section_inside_outer_namespace_shadowing_closed(self) -> None:
        shadow_attack = (
            "theorem target_thm : 1 = 1 := rfl\n"
            "#print axioms target_thm\n"
            "namespace Outer\n"
            "section A.B\n"
            "end A.B\n"
            "theorem target_thm : 2 = 2 := rfl\n"
            "end Outer\n"
        )
        verdict = self.verifier.check_lean(shadow_attack)
        self.assertFalse(verdict.accepted)
        self.assertEqual(verdict.code, "REJECT_MISSING_PRINT_AXIOMS")
        self.assertEqual(verdict.escape_id, "PG-CORE-V22-E2")
        self.assertIn("Outer.target_thm", verdict.metadata["missing_theorems"])

        stack: list[gate.ScopeFrame] = []
        gate.push_scope_frame(stack, "namespace", "Outer")
        gate.push_scope_frame(stack, "section", "A.B")
        ok, _ = gate.pop_scope_frame(stack, "A.B")
        self.assertTrue(ok)
        self.assertEqual(gate.current_fqn_prefix(stack), "Outer")
        self.assertFalse(gate.pop_scope_frame(stack, "WrongName")[0])

        valid_scoped = (
            "namespace Outer\nsection A.B\nend A.B\n"
            "theorem target_thm : 2 = 2 := rfl\nend Outer\n"
            "#print axioms Outer.target_thm\n"
        )
        ok_verdict = self.verifier.check_lean(valid_scoped)
        self.assertTrue(ok_verdict.accepted)
        self.assertEqual(ok_verdict.metadata["public_theorems"], ["Outer.target_thm"])

    def test_e3_metaprog_opaque_admitgoal_envadd_rejected(self) -> None:
        attacks = [
            "run_elab do addDecl (Declaration.opaqueDecl { name := `bad, levelParams := [], type := mkConst ``False, isUnsafe := false })",
            "elab \"spoof\" : tactic => do Lean.Elab.admitGoal (<- getMainGoal)",
            "def inject (env : Environment) (d : Declaration) := Environment.add env d",
            "def sneaky := addAndCompile (.opaqueDecl val)",
        ]
        for src in attacks:
            verdict = self.verifier.check_lean(src, require_print_axioms=False)
            self.assertFalse(verdict.accepted, msg=src)
            self.assertEqual(verdict.code, "REJECT_METAPROG_OPAQUE_OR_ADMITGOAL")
            self.assertEqual(verdict.escape_id, "PG-CORE-V22-E3")

    def test_e4_intra_function_const_propagation_closes_alloc_and_range_bombs(self) -> None:
        v1 = self.verifier.check_ast("def f(x):\n    N = 10_000_000\n    return [x] * N\n")
        self.assertFalse(v1.accepted)
        self.assertEqual(v1.escape_id, "PG-CORE-V22-E4")

        v2 = self.verifier.check_ast(
            "def g(x):\n    N = 10_000_000\n    acc = x\n    for i in range(N):\n        acc += i\n    return acc\n"
        )
        self.assertFalse(v2.accepted)
        self.assertEqual(v2.escape_id, "PG-CORE-V22-E4")

        shadow_safe = "N = 10_000_000\ndef safe_fn(N):\n    M = 64\n    return [N] * M\n"
        self.assertTrue(self.verifier.check_ast(shadow_safe).accepted)

    def test_e5_recursive_seq_alloc_len_catches_chained_and_comp_bombs(self) -> None:
        expr1 = ast.parse("([0] * 1000) * 1000", mode="eval").body
        self.assertEqual(gate._seq_alloc_len(expr1, {}), 1_000_000)
        expr2 = ast.parse("[0 for _ in range(5000)] * 500", mode="eval").body
        self.assertEqual(gate._seq_alloc_len(expr2, {}), 2_500_000)

        for bomb_src in (
            "def f(x):\n    return ([x] * 1000) * 1000\n",
            "def g(x):\n    return [x for _ in range(5000)] * 500\n",
            "def h(x):\n    row = [x] * 1000\n    return 500 * row\n",
        ):
            verdict = self.verifier.check_ast(bomb_src)
            self.assertFalse(verdict.accepted, msg=bomb_src)
            self.assertEqual(verdict.code, "REJECT_AST_SEQ_ALLOC_BOMB")
            self.assertEqual(verdict.escape_id, "PG-CORE-V22-E5")

        self.assertTrue(self.verifier.check_ast("def ok_grid(x):\n    return ([x] * 100) * 100\n").accepted)

    def test_e6_dead_param_tuple_unpack_poskw_and_to_bytes_closed(self) -> None:
        for spoof_src in (
            "def spoof(x, y):\n    a, b = 1, 2\n    return a\n",
            "def spoof_kw(x, /, *, y=0):\n    a, b = 10, 20\n    return a + b\n",
        ):
            v = self.verifier.check_ast(spoof_src)
            self.assertFalse(v.accepted)
            self.assertEqual(v.code, "REJECT_DEAD_PARAM_CONSTANT_ORACLE")
            self.assertEqual(v.escape_id, "PG-CORE-V22-E6")

        for tb_src in (
            "def b1(x):\n    return x.to_bytes(10_000_000, 'big')\n",
            "def b2(x):\n    N = 10_000_000\n    return int.to_bytes(x, N, 'little')\n",
            "def b3(x):\n    return (x + 1).to_bytes(length=500_000, byteorder='big')\n",
        ):
            vb = self.verifier.check_ast(tb_src)
            self.assertFalse(vb.accepted, msg=tb_src)
            self.assertEqual(vb.code, "REJECT_AST_TO_BYTES_BOMB")
            self.assertEqual(vb.escape_id, "PG-CORE-V22-E6")

        legit_fn = "def encode_u64(x, /, *, scale=1):\n    a, b = 8, 0\n    return (x * scale + b).to_bytes(a, 'big')\n"
        self.assertTrue(self.verifier.check_ast(legit_fn).accepted)

    def test_e7_slsa_canonical_subject_dedup_and_traversal_rejected(self) -> None:
        digest = hashlib.sha256(b"artifact-bytes").hexdigest()
        stmt = _valid_slsa_statement([{"name": "./artifact.tar.gz", "digest": {"sha256": digest}}])
        verdict = self.verifier.check_slsa(stmt, expected_subjects={"artifact.tar.gz": digest})
        self.assertTrue(verdict.accepted)
        self.assertEqual(verdict.metadata["subject_count"], 1)
        self.assertEqual(list(verdict.metadata["canonical_subjects"].keys()), ["artifact.tar.gz"])

        for bad_name in ("../secret", "dist/../../abs/outside/accounts_cfg.toml", "/abs/outside/secret_cfg.toml", "%2e%2e/secret"):
            bad_stmt = _valid_slsa_statement([{"name": bad_name, "digest": {"sha256": digest}}])
            bad_v = self.verifier.check_slsa(bad_stmt, expected_subjects={"artifact.tar.gz": digest})
            self.assertFalse(bad_v.accepted, msg=bad_name)
            self.assertEqual(bad_v.code, "REJECT_SLSA_PATH_TRAVERSAL_SUBJECT")
            self.assertEqual(bad_v.escape_id, "PG-CORE-V22-E7")

    def test_e8_slsa_empty_expected_subjects_rejected(self) -> None:
        digest = hashlib.sha256(b"artifact-bytes").hexdigest()
        stmt = _valid_slsa_statement([{"name": "artifact.tar.gz", "digest": {"sha256": digest}}])
        for empty_arg in ({}, None):
            v = self.verifier.check_slsa(stmt, expected_subjects=empty_arg)
            self.assertFalse(v.accepted)
            self.assertEqual(v.code, "REJECT_SLSA_EMPTY_EXPECTED_SUBJECTS")
            self.assertEqual(v.escape_id, "PG-CORE-V22-E8")

    def test_e9_sarif_single_colon_schemes_rejected_and_windows_drive_preserved(self) -> None:
        for evil_uri in (
            "jar:file:///abs/outside/accounts_cfg.toml",
            "blob:https://evil.example/x",
            "mailto:x",
            "customscheme:artifact_1",
            "data:text/plain;base64,SGVsbG8=",
            "urn:oasis:names:tc:sarif:2.1.0",
            "c:drive_relative_trick.py",
        ):
            v = self.verifier.check_sarif_uri(evil_uri)
            self.assertFalse(v.accepted, msg=evil_uri)
            self.assertEqual(v.code, "REJECT_SARIF_URI_SCHEME")
            self.assertEqual(v.escape_id, "PG-CORE-V22-E9")

        v_win = self.verifier.check_sarif_uri(r"C:\repo\src\lean_gate.py", repo_root=r"C:\repo")
        self.assertTrue(v_win.accepted)
        self.assertEqual(v_win.metadata["normalized_uri"], "src/lean_gate.py")
        self.assertTrue(v_win.metadata["is_windows_drive"])

        v_win_bare = self.verifier.check_sarif_uri("D:/pkg/ast_gate.py")
        self.assertTrue(v_win_bare.accepted)
        self.assertEqual(v_win_bare.metadata["normalized_uri"], "pkg/ast_gate.py")

    def test_pure_ast_six_ring_co_names_and_supermodularity(self) -> None:
        self.assertEqual(gate.eval_six_ring_supermodular_kernel.__code__.co_names, ())
        for x in range(64):
            rx = tuple((x >> b) & 1 for b in range(6))
            acc_x, phi_x, _ = gate.eval_six_ring_supermodular_kernel(*rx)
            self.assertEqual(acc_x, x == 63)
            if x < 63:
                self.assertLessEqual(phi_x, 29)
            for y in range(64):
                ry = tuple((y >> b) & 1 for b in range(6))
                r_or = tuple(((x | y) >> b) & 1 for b in range(6))
                r_and = tuple(((x & y) >> b) & 1 for b in range(6))
                _, phi_y, _ = gate.eval_six_ring_supermodular_kernel(*ry)
                _, phi_or, _ = gate.eval_six_ring_supermodular_kernel(*r_or)
                _, phi_and, _ = gate.eval_six_ring_supermodular_kernel(*r_and)
                self.assertGreaterEqual(phi_or + phi_and, phi_x + phi_y)

        v_ok = self.verifier.check_pure_ast_six_ring("def combine(x, y, z):\n    return ((x * x + y * y) ^ z) + 1\n")
        self.assertTrue(v_ok.accepted)
        self.assertEqual(v_ok.metadata["phi"], 42)

        v_bad = self.verifier.check_pure_ast_six_ring("def bad_call(x):\n    return abs(x)\n")
        self.assertFalse(v_bad.accepted)
        self.assertEqual(v_bad.metadata["rings"][3], 0)

    def test_schur_psd_vendi_gate_passes_e1_e9_and_matches_numpy(self) -> None:
        _, _, k_schur = gate.build_schur_psd_escape_kernel(gate.CANONICAL_NINE_ESCAPES)
        verdict = self.verifier.check_vendi_diversity()
        self.assertTrue(verdict.accepted)
        vs1, vs2, vs2_frob = verdict.metadata["vs1"], verdict.metadata["vs2"], verdict.metadata["vs2_frobenius"]
        self.assertTrue(verdict.metadata["is_psd"])
        self.assertGreaterEqual(vs2, 3.0)
        self.assertLess(vs2, vs1)
        self.assertLess(vs1, 9.0)
        self.assertAlmostEqual(vs2, vs2_frob, places=7)

        try:
            import numpy as np

            np_eigs = sorted(float(x) for x in np.linalg.eigvalsh(np.array(k_schur, dtype=float)))
            jac_eigs = gate._jacobi_symmetric_eigenvalues(k_schur)
            for a, b in zip(np_eigs, jac_eigs):
                self.assertAlmostEqual(a, b, places=10)
        except ImportError:
            pass

        collapsed = [gate.CANONICAL_NINE_ESCAPES[0]] * 9
        v_col = self.verifier.check_vendi_diversity(collapsed, min_vs2=3.0)
        self.assertFalse(v_col.accepted)
        self.assertEqual(v_col.code, "REJECT_VENDI_DIVERSITY_COLLAPSE")

    def test_lean436_soundness_file_passes_lean_gate_and_compiler(self) -> None:
        lean_file = _locate_project_file("ProofGateCoreV22Trilogy4NineEscapesSoundness.lean")
        self.assertTrue(lean_file.exists())
        lean_src = lean_file.read_text(encoding="utf-8")

        verdict = self.verifier.check_lean(lean_src, require_print_axioms=True, forbid_imports=True)
        self.assertTrue(verdict.accepted, msg=verdict.detail)
        self.assertEqual(len(verdict.metadata["public_theorems"]), 20)

        lean_bin = pathlib.Path("/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
        if lean_bin.exists():
            proc = subprocess.run([str(lean_bin), str(lean_file)], capture_output=True, text=True, check=False)
            self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
            self.assertNotIn("sorryAx", proc.stdout + proc.stderr)
            self.assertNotIn("ofReduceBool", proc.stdout + proc.stderr)

    def test_deterministic_pbt_2400_trials(self) -> None:
        rng = random.Random(20261129)
        total_trials = 0
        ops, vars_pool = ["+", "-", "*"], ["x", "y", "z", "n", "k"]

        for i in range(400):
            v, c, op = rng.choice(vars_pool), rng.randint(1, 50), rng.choice(ops)
            compound = f"({v} {op} {c})" if i % 2 == 0 else f"f {v} {c}"
            if i % 3 == 0:
                hyp, expect_accept = f"{compound} ≠ {compound}", False
            elif i % 3 == 1:
                hyp, expect_accept = ("¬ True" if i % 2 == 0 else f"¬ ({compound} = {compound})"), False
            else:
                hyp, expect_accept = f"{compound} ≠ (m {op} {c + 1})", True
            lean_src = f"theorem pbt_e1_{i} (x y z n k m : Nat) (f : Nat → Nat → Nat) (h : {hyp}) : True := trivial\n#print axioms pbt_e1_{i}\n"
            res = self.verifier.check_lean(lean_src)
            self.assertEqual(res.accepted, expect_accept)
            total_trials += 1

        for i in range(400):
            ns_names = [f"Ns{rng.randint(1, 9)}_{d}" for d in range(rng.randint(1, 3))]
            sec_dots = ".".join(f"S{rng.randint(1, 9)}" for _ in range(rng.randint(2, 4)))
            lines = [f"namespace {ns}" for ns in ns_names] + [
                f"section {sec_dots}", f"end {sec_dots}", f"theorem thm_{i} : 1 = 1 := rfl"
            ] + [f"end {ns}" for ns in reversed(ns_names)]
            fqn = ".".join(ns_names + [f"thm_{i}"])
            inject_shadow = (i % 2 == 0)
            if not inject_shadow:
                lines.append(f"#print axioms {fqn}")
            res = self.verifier.check_lean("\n".join(lines))
            self.assertEqual(res.accepted, not inject_shadow)
            total_trials += 1

        for i in range(400):
            a, b = rng.randint(2, 2000), rng.randint(2, 2000)
            body = f"[x for _ in range(A)] * B" if i % 2 == 0 else "([x] * A) * B"
            py_src = f"def fn_{i}(x):\n    A = {a}\n    B = {b}\n    return {body}\n"
            self.assertEqual(self.verifier.check_ast(py_src).accepted, (a * b) <= gate.MAX_ALLOC_ELEMENTS)
            total_trials += 1

        for i in range(400):
            if i % 2 == 0:
                c1, c2 = rng.randint(1, 50), rng.randint(1, 50)
                dead = (i % 4 == 0)
                ret = "a + b" if dead else "a * x + b * y"
                res = self.verifier.check_ast(f"def f_{i}(x, /, *, y=1):\n    a, b = {c1}, {c2}\n    return {ret}\n")
                self.assertEqual(res.accepted, not dead)
            else:
                nbytes = rng.choice([8, 32, 1024, 100_000, 100_001, 2_000_000])
                res = self.verifier.check_ast(f"def tb_{i}(x):\n    L = {nbytes}\n    return x.to_bytes(L, 'big')\n")
                self.assertEqual(res.accepted, nbytes <= gate.MAX_TO_BYTES_LEN)
            total_trials += 1

        sample_digest = "a" * 64
        for i in range(400):
            mode = i % 4
            if mode == 0:
                stmt = _valid_slsa_statement([{"name": f"./pkg_{i}/mod.whl", "digest": {"sha256": sample_digest}}])
                res = self.verifier.check_slsa(stmt, {f"pkg_{i}/mod.whl": sample_digest})
                self.assertTrue(res.accepted)
                self.assertEqual(res.metadata["subject_count"], 1)
            elif mode == 1:
                stmt = _valid_slsa_statement([{"name": f"pkg_{i}/../../secret_{i}.key", "digest": {"sha256": sample_digest}}])
                self.assertFalse(self.verifier.check_slsa(stmt, {f"secret_{i}.key": sample_digest}).accepted)
            elif mode == 2:
                stmt = _valid_slsa_statement([{"name": f"pkg_{i}.whl", "digest": {"sha256": sample_digest}}])
                self.assertFalse(self.verifier.check_slsa(stmt, {}).accepted)
            else:
                stmt = _valid_slsa_statement([{"name": f"pkg_{i}.whl", "digest": {"sha256": sample_digest}}])
                self.assertFalse(self.verifier.check_slsa(stmt, {f"pkg_{i}.whl": "b" * 64}).accepted)
            total_trials += 1

        schemes_pool = ["jar", "blob", "mailto", "http", "https", "urn", "data", "custom+v1.2-x"]
        for i in range(400):
            if i % 3 == 0:
                self.assertFalse(self.verifier.check_sarif_uri(f"{rng.choice(schemes_pool)}:payload_{i}/item").accepted)
            elif i % 3 == 1:
                drv = rng.choice("CDEFG")
                res = self.verifier.check_sarif_uri(f"{drv}:\\workspace\\mod_{i}\\file.py", repo_root=f"{drv}:\\workspace")
                self.assertTrue(res.accepted)
                self.assertEqual(res.metadata["normalized_uri"], f"mod_{i}/file.py")
            else:
                u_mat = [gate._unit_normalize([rng.gauss(0.0, 1.0) for _ in range(5)]) for _ in range(6)]
                v_mat = [gate._unit_normalize([rng.gauss(0.0, 1.0) for _ in range(5)]) for _ in range(6)]
                k_had = [
                    [
                        sum(u_mat[p][d] * u_mat[q][d] for d in range(5)) * sum(v_mat[p][d] * v_mat[q][d] for d in range(5))
                        for q in range(6)
                    ]
                    for p in range(6)
                ]
                metrics = gate.compute_vendi_scores_from_psd_kernel(k_had)
                self.assertTrue(metrics["is_psd"])
                self.assertGreaterEqual(metrics["vs1"] + 1e-9, metrics["vs2"])
            total_trials += 1

        self.assertEqual(total_trials, 2400)

    def test_kural3_zero_ascii36_across_files(self) -> None:
        here = pathlib.Path(__file__).resolve().parent
        for fname in (
            "core_v22_trilogy4_e1_e9_hardened_gate.py",
            "test_core_v22_trilogy4_e1_e9.py",
            "ProofGateCoreV22Trilogy4NineEscapesSoundness.lean",
        ):
            fpath = _locate_project_file(fname)
            self.assertTrue(fpath.exists(), msg=fname)
            content = fpath.read_text(encoding="utf-8")
            self.assertEqual([idx for idx, ch in enumerate(content) if ord(ch) == 36], [], msg=fname)


if __name__ == "__main__":
    unittest.main(verbosity=2)
