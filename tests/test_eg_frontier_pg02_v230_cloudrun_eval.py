#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit, Differential PBT, Manifest SHA-256, HTTP Router & 350-Theorem Regression Suite for ProofGate v2.3.1 PG-02.

Compatible with both `python3 -W error -m unittest` (pure stdlib, hub_sandbox_python) and `pytest -W error`.
Zero ASCII-36 bytes (chr(36) == 0).
"""
from __future__ import annotations

import ast
import json
import pathlib
import random
import tempfile
import unittest

try:
    from proofgate.eg_frontier_pg02_v230_cloudrun_eval import (
        MODULE_VERSION,
        TropicalDiffEdge,
        anonymize_lean_declaration_name,
        audit_git_typed_digests_trt0978bece,
        canonicalize_subtraction_loop_bounds,
        check_abductive_non_vacuity_odessy,
        classify_pg02_pair_identifier_blind,
        compute_git_blob_sha1,
        compute_vas_q_spectral_perturbation_stdlib,
        evaluate_konu4_creativedc_iai_pg02_portfolio,
        evaluate_unified_pg02_350_corpus,
        export_pg02_v230_sarif,
        handle_eg_frontier_pg02_v230_http,
        konu4_eg_frontier_u1u6_pg02_singleton_gate_bps,
        verify_pg02_filo_v23_manifest,
    )
except ImportError:
    from eg_frontier_pg02_v230_cloudrun_eval import (  # type: ignore[no-redef]
        MODULE_VERSION,
        TropicalDiffEdge,
        anonymize_lean_declaration_name,
        audit_git_typed_digests_trt0978bece,
        canonicalize_subtraction_loop_bounds,
        check_abductive_non_vacuity_odessy,
        classify_pg02_pair_identifier_blind,
        compute_git_blob_sha1,
        compute_vas_q_spectral_perturbation_stdlib,
        evaluate_konu4_creativedc_iai_pg02_portfolio,
        evaluate_unified_pg02_350_corpus,
        export_pg02_v230_sarif,
        handle_eg_frontier_pg02_v230_http,
        konu4_eg_frontier_u1u6_pg02_singleton_gate_bps,
        verify_pg02_filo_v23_manifest,
    )


class TestEgFrontierPg02V231(unittest.TestCase):
    def test_01_kural3_zero_chr36_hygiene(self) -> None:
        here = pathlib.Path(__file__).resolve()
        self.assertEqual(here.read_bytes().count(36), 0)
        self.assertEqual(MODULE_VERSION, "2.3.1")

    def test_02_op123_odessy_abductive_accepts_valid_guard_and_rejects_vacuity(self) -> None:
        ctx = [
            TropicalDiffEdge("i", "__ZERO__", 0, False, "0<=i"),
            TropicalDiffEdge("__ZERO__", "n", 100, False, "n<=100"),
        ]
        valid_guard = [TropicalDiffEdge("n", "i", 0, True, "i<n")]
        trap = [TropicalDiffEdge("i", "n", 0, False, "n<=i")]
        ok_rep = check_abductive_non_vacuity_odessy(ctx, valid_guard, trap)
        self.assertTrue(ok_rep["accepted"])
        self.assertEqual(ok_rep["code"], "ABDUCTIVE_NON_VACUOUS_CERTIFIED")

        vac_guard = [TropicalDiffEdge("__ZERO__", "i", 0, True, "i<0")]
        vac_rep = check_abductive_non_vacuity_odessy(ctx, vac_guard, trap)
        self.assertFalse(vac_rep["accepted"])
        self.assertEqual(vac_rep["code"], "REJECT_VACUOUS_CONTRADICTORY_GUARD")

    def test_03_op123_subtraction_loop_canonicalizer(self) -> None:
        src = "def check_bound(phi, start, s, btc):\n    return phi - start <= s * btc\n"
        out = canonicalize_subtraction_loop_bounds(src)
        self.assertEqual(out["rewrites"], 1)
        self.assertIn("phi <= start + s * btc", out["canonical_source"])
        self.assertEqual(out["canonical_source"].encode("utf-8").count(36), 0)

    def test_04_op124_vas_q_rank1_spectral_perturbation_and_qvs(self) -> None:
        embs = [
            [1.0, 0.02, 0.0, 0.0],
            [1.0, 0.01, 0.01, 0.0],
            [1.0, -0.01, 0.01, 0.0],
            [1.0, 0.0, -0.02, 0.0],
            [1.0, 0.01, -0.01, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ]
        rep = compute_vas_q_spectral_perturbation_stdlib(embs, qualities=[1.0] * 6)
        scores = rep["vas_scores"]
        self.assertGreater(scores[5], 0.0)
        for idx in range(5):
            self.assertLess(scores[idx], 0.0)
            self.assertGreater(scores[5], scores[idx] + 0.5)
        mean_vas = sum(scores) / float(len(scores))
        self.assertAlmostEqual(mean_vas, 0.0, places=4)
        self.assertGreaterEqual(rep["vs_05"] + 1e-7, rep["vs_1"])
        self.assertGreaterEqual(rep["vs_1"] + 1e-7, rep["vs_2"])
        self.assertGreaterEqual(rep["vs_2"] + 1e-7, rep["vs_inf"])

    def test_05_op125_identifier_blindness_invariance(self) -> None:
        inf = "Lagrange's Theorem: Let G be a finite group and H a subgroup of G. Then the cardinality of H divides the cardinality of G."
        faithful_named_bad = "theorem pgv4_999_unfaithful_fake_trap.{u} {G : Type u} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] : Fintype.card H \u2223 Fintype.card G"
        unfaithful_named_good = "theorem pgv4_999_faithful_lagrange_verified.{u} {G : Type u} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] : Fintype.card H \u2264 Fintype.card G"

        r_good = classify_pg02_pair_identifier_blind(inf, faithful_named_bad)
        r_bad = classify_pg02_pair_identifier_blind(inf, unfaithful_named_good)
        self.assertEqual(r_good["verdict"], "ACCEPT")
        self.assertEqual(r_good["predicted_label"], "FAITHFUL")
        self.assertEqual(r_bad["verdict"], "REJECT")
        self.assertEqual(r_bad["predicted_label"], "UNFAITHFUL")
        self.assertIn("DIVISIBILITY_WEAKENED_TO_CARD_LE", r_bad["reasons"])

    def test_06_inv10_nonstandard_axiom_rejected(self) -> None:
        inf = "Every compact subset of a Hausdorff topological space is closed."
        stmt = "theorem compact_closed.{u} {X : Type u} [TopologicalSpace X] [T2Space X] {s : Set X} (hs : IsCompact s) : IsClosed s"
        clean = classify_pg02_pair_identifier_blind(inf, stmt, printed_axioms=("propext", "Classical.choice"))
        dirty = classify_pg02_pair_identifier_blind(inf, stmt, printed_axioms=("propext", "sorryAx"))
        self.assertEqual(clean["verdict"], "ACCEPT")
        self.assertEqual(dirty["verdict"], "REJECT")
        self.assertTrue(any("INV10_NONSTANDARD_AXIOM" in r for r in dirty["reasons"]))

    def test_07_op126_trt0978bece_git_blob_vs_forged_commit(self) -> None:
        blob_bytes = b"def hello():\n    return 42\n"
        blob_sha = compute_git_blob_sha1(blob_bytes)
        txt_ok = (
            f"Verified file via GitHub /contents/: git_blob_sha={blob_sha} "
            "and upstream pin remote_commit_sha=0123456789abcdef0123456789abcdef01234567@https://github.com/alpalbayrak91-boop/proofgate"
        )
        rep_ok = audit_git_typed_digests_trt0978bece(txt_ok, known_blob_contents={blob_sha: blob_bytes})
        self.assertEqual(rep_ok["verdict"], "ACCEPT")
        self.assertEqual(rep_ok["verified_blob_shas"], [blob_sha])

        forged_txt = "Merged commit deadbeefdeadbeefdeadbeefdeadbeefdeadbeef into main."
        rep_bad = audit_git_typed_digests_trt0978bece(forged_txt, known_local_commits=())
        self.assertEqual(rep_bad["verdict"], "REJECT")
        self.assertEqual(rep_bad["primary_code"], "SAHTE_COMMIT_UNVERIFIED_BARE_SHA")

    def test_08_cloudrun_http_routes_health_single_sarif_and_batch(self) -> None:
        st_h, hdr_h, body_h = handle_eg_frontier_pg02_v230_http("GET", "/v2/eg-frontier-pg02/health", {}, b"")
        self.assertEqual(st_h, 200)
        self.assertEqual(body_h.count(36), 0)
        obj_h = json.loads(body_h.decode("utf-8"))
        self.assertEqual(obj_h["gate"], "check-eg-frontier-pg02")
        self.assertIn("/v2/eg-frontier-pg02/batch350", obj_h["routes"])
        self.assertEqual(hdr_h["X-Content-Type-Options"], "nosniff")

        req_ok = json.dumps({
            "informal_statement": "Every compact subset of a Hausdorff topological space is closed.",
            "lean_statement": "theorem pg12.{u} {X : Type u} [TopologicalSpace X] [T2Space X] {s : Set X} (hs : IsCompact s) : IsClosed s",
            "python_loop_source": "def f(phi, s, k):\n    return phi - s <= k\n",
        }).encode("utf-8")
        st_ok, _, body_ok = handle_eg_frontier_pg02_v230_http(
            "POST", "/v2/eg-frontier-pg02", {"Content-Type": "application/json"}, req_ok
        )
        self.assertEqual(st_ok, 200)
        res_ok = json.loads(body_ok.decode("utf-8"))
        self.assertEqual(res_ok["verdict"], "ACCEPT")
        self.assertEqual(res_ok["gate_score_bps"], 51000)
        self.assertEqual(res_ok["op123_loop_canonicalization"]["rewrites"], 1)

        req_bad = json.dumps({
            "informal_statement": "Wilson's Theorem: For every prime number p, (p - 1)! is congruent to -1 modulo p.",
            "lean_statement": "theorem wilson_bad (p : \u2115) (hp : Nat.Prime p) (h : p % 2 = 0 \u2227 p > 2) : (Nat.factorial (p - 1) : ZMod p) = -1",
        }).encode("utf-8")
        st_s, hdr_s, body_s = handle_eg_frontier_pg02_v230_http(
            "POST", "/v2/eg-frontier-pg02/sarif", {"Content-Type": "application/json"}, req_bad
        )
        self.assertEqual(st_s, 422)
        self.assertEqual(body_s.count(36), 0)
        self.assertIn("application/sarif+json", hdr_s["Content-Type"])
        sarif_obj = json.loads(body_s.decode("utf-8"))
        self.assertEqual(sarif_obj["version"], "2.1.0")
        self.assertGreaterEqual(len(sarif_obj["runs"][0]["results"]), 1)

        mini_records = [
            {
                "example_id": "m1",
                "label": "FAITHFUL",
                "informal_statement": "Hilbert's Basis Theorem: If R is a Noetherian ring with unity, then R[X] is Noetherian.",
                "lean_statement": "theorem m1.{u} {R : Type u} [Ring R] [IsNoetherianRing R] : IsNoetherianRing (Polynomial R)",
            },
            {
                "example_id": "m2",
                "label": "FAITHFUL",
                "informal_statement": "Lagrange's Theorem: Let G be a finite group and H a subgroup of G. Then card H divides card G.",
                "lean_statement": "theorem m2.{u} {G : Type u} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] : Fintype.card H \u2223 Fintype.card G",
            },
            {
                "example_id": "m3",
                "label": "UNFAITHFUL",
                "lean_provable_despite_unfaithful": True,
                "informal_statement": "Bertrand's Postulate: For every n >= 1, there exists a prime p with n < p <= 2 * n.",
                "lean_statement": "theorem m3 (n : \u2115) (hn : 1 \u2264 n) : \u2203 p : \u2115, Nat.Prime p \u2227 (n < p \u2228 p \u2264 2 * n)",
            },
            {
                "example_id": "m4",
                "label": "UNFAITHFUL",
                "lean_provable_despite_unfaithful": False,
                "informal_statement": "Baire Category Theorem: In any complete metric space X, countable intersection of dense open sets is dense.",
                "lean_statement": "theorem m4.{u} {X : Type u} [MetricSpace X] (f : \u2115 \u2192 Set X) (ho : \u2200 n, IsOpen (f n)) (hd : \u2200 n, Dense (f n)) : Dense (\u22c2 n, f n)",
            },
        ]
        st_b, _, body_b = handle_eg_frontier_pg02_v230_http(
            "POST",
            "/v2/eg-frontier-pg02/batch350",
            {"Content-Type": "application/json"},
            json.dumps({"records": mini_records}).encode("utf-8"),
        )
        self.assertEqual(st_b, 200)
        rep_b = json.loads(body_b.decode("utf-8"))
        self.assertEqual(rep_b["verdict"], "ACCEPT")
        self.assertEqual(rep_b["confusion_matrix"], {"tp": 2, "tn": 2, "fp": 0, "fn": 0})
        self.assertEqual(rep_b["zero_sorry_traps_caught"], 1)

    def test_09_konu4_5ring_supermodular_pbt_2000_trials(self) -> None:
        rng = random.Random(20261128)
        self.assertEqual(konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(60, 60, 60, 60, 60), 4200)
        self.assertEqual(konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(80, 80, 80, 80, 80), 23600)
        self.assertEqual(konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(100, 100, 100, 100, 100), 51000)
        self.assertEqual(konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(True, 80, 80, 80, 80), -30000)
        for _ in range(2000):
            pts = [rng.randint(60, 99) for _ in range(5)]
            f0 = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(*pts)
            for idx in range(5):
                nxt = (idx + 1) % 5
                pi = list(pts)
                pi[idx] += 1
                pj = list(pts)
                pj[nxt] += 1
                pij = list(pts)
                pij[idx] += 1
                pij[nxt] += 1
                fi = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(*pi)
                fj = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(*pj)
                fij = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(*pij)
                self.assertGreaterEqual(fi - f0, 150)
                self.assertEqual(fij + f0 - fi - fj, 2)

    def test_10_sarif_export_zero_chr36(self) -> None:
        sarif = export_pg02_v230_sarif({"verdict": "REJECT", "gate_score_bps": -26000, "violations": ["TEST_RULE"]})
        raw = json.dumps(sarif, ensure_ascii=False)
        self.assertEqual(raw.encode("utf-8").count(36), 0)

    def test_11_manifest_sha256_parity_exact_150_plus_200_sync(self) -> None:
        parity = verify_pg02_filo_v23_manifest()
        if not parity["ok"] and parity["errors"] == ["MISSING_PG02_FILO_MANIFEST"]:
            return
        self.assertTrue(parity["ok"], msg=f"Manifest parity failed: {parity}")

    def test_12_full_350_batch350_default_endpoint_no_override(self) -> None:
        parity = verify_pg02_filo_v23_manifest()
        if not parity["ok"] and parity["errors"] == ["MISSING_PG02_FILO_MANIFEST"]:
            return
        st_b, _, body_b = handle_eg_frontier_pg02_v230_http(
            "POST",
            "/v2/eg-frontier-pg02/batch350",
            {"Content-Type": "application/json"},
            b"{}",
        )
        self.assertEqual(st_b, 200)
        rep_b = json.loads(body_b.decode("utf-8"))
        self.assertEqual(rep_b["verdict"], "ACCEPT")
        self.assertEqual(rep_b["total_theorems"], 350)
        self.assertEqual(rep_b["confusion_matrix"], {"tp": 175, "tn": 175, "fp": 0, "fn": 0})
        self.assertEqual(rep_b["split_breakdown"]["pg02_filo_150"]["total"], 150)
        self.assertEqual(rep_b["split_breakdown"]["hard200_v35"]["total"], 200)
        self.assertGreaterEqual(rep_b["vendi_and_vas_q"]["vs_2"], 3.0)
        self.assertEqual(rep_b["gate_score_bps"], 51000)

    def test_13_python310_311_no_pep701_backslash_in_fstring_exprs(self) -> None:
        pkg_dir = pathlib.Path(__file__).resolve().parents[1] / "proofgate"
        if not pkg_dir.is_dir():
            pkg_dir = pathlib.Path(__file__).resolve().parent
        for mod_name in (
            "eg_frontier_pg02_v230_ops.py",
            "eg_frontier_pg02_v230_classifier.py",
            "eg_frontier_pg02_v230_corpus350.py",
            "eg_frontier_pg02_v230_cloudrun_eval.py",
        ):
            p = pkg_dir / mod_name
            if not p.is_file():
                continue
            src = p.read_text(encoding="utf-8")
            self.assertEqual(src.encode("utf-8").count(36), 0)
            tree = ast.parse(src, filename=str(p))
            for node in ast.walk(tree):
                if isinstance(node, ast.FormattedValue):
                    seg = ast.get_source_segment(src, node.value) or ""
                    self.assertNotIn("\\", seg, msg=f"PEP 701 backslash in f-string expression in {mod_name}: {seg}")

    def test_14_d5_pure_affine_canonicalizer_blocks_sets_and_impure_calls(self) -> None:
        src_int = (
            "def check_bounds(phi: int, start: int, s: int, btc: int):\n"
            "    return (phi - start <= s * btc) and (btc >= phi - start)\n"
        )
        out_int = canonicalize_subtraction_loop_bounds(src_int)
        self.assertEqual(out_int["rewrites"], 2)
        self.assertEqual(out_int["skipped_impure_or_nonint"], 0)
        self.assertIn("phi <= start + s * btc", out_int["canonical_source"])
        self.assertIn("btc + start >= phi", out_int["canonical_source"])

        src_set = "def check_sets():\n    return {1, 2} - {2} <= {1}\n"
        out_set = canonicalize_subtraction_loop_bounds(src_set)
        self.assertEqual(out_set["rewrites"], 0)
        self.assertEqual(out_set["skipped_impure_or_nonint"], 1)
        ns_set: dict = {}
        exec(out_set["canonical_source"], ns_set)
        self.assertTrue(ns_set["check_sets"]())

        src_impure = "def check_call(step_fn, n):\n    return step_fn() - 1 <= n\n"
        out_impure = canonicalize_subtraction_loop_bounds(src_impure)
        self.assertEqual(out_impure["rewrites"], 0)
        self.assertEqual(out_impure["skipped_impure_or_nonint"], 1)

    def test_15_d5_differential_runtime_equivalence_pbt_2000_trials(self) -> None:
        rng = random.Random(20261128)
        ops = ("<=", "<", ">=", ">")
        for idx in range(2000):
            op_tok = ops[idx % 4]
            lhs_sub = (idx // 4) % 2 == 0
            expr = f"(a - b) {op_tok} c" if lhs_sub else f"c {op_tok} (a - b)"
            fn_src = f"def f(a: int, b: int, c: int):\n    return {expr}\n"
            canon = canonicalize_subtraction_loop_bounds(fn_src)
            self.assertEqual(canon["rewrites"], 1)
            a_v, b_v, c_v = rng.randint(-500, 500), rng.randint(-500, 500), rng.randint(-500, 500)
            orig_val = eval(expr, {}, {"a": a_v, "b": b_v, "c": c_v})
            tree = ast.parse(canon["canonical_source"])
            ret_expr = ast.unparse(tree.body[0].body[0].value)  # type: ignore[attr-defined]
            canon_val = eval(ret_expr, {}, {"a": a_v, "b": b_v, "c": c_v})
            self.assertEqual(orig_val, canon_val)

    def test_16_d6_dotted_and_guillemet_identifier_blindness_invariance(self) -> None:
        s_dot = "theorem Namespace.Sub.pgv4_999_unfaithful_hint.{u} {G : Type u} [Group G] : True"
        s_guil = "theorem \u00abpgv4 999 unfaithful hint constant\u00bb.{u} {G : Type u} [Group G] : True"
        a_dot = anonymize_lean_declaration_name(s_dot)
        a_guil = anonymize_lean_declaration_name(s_guil)
        self.assertNotIn("unfaithful", a_dot)
        self.assertNotIn("Namespace", a_dot)
        self.assertNotIn("unfaithful", a_guil)
        self.assertNotIn("constant", a_guil)
        self.assertEqual(a_dot, a_guil)

    def test_17_konu4_creativedc_iai_8op_portfolio_exceeds_vendi_target(self) -> None:
        port = evaluate_konu4_creativedc_iai_pg02_portfolio()
        self.assertEqual(port["operator_count"], 8)
        self.assertTrue(port["vendi_target_3_0_met"])
        self.assertTrue(port["hill_monotonicity_ok"])
        self.assertGreaterEqual(port["creativedc_iai_vs_1"], 7.0)
        self.assertGreaterEqual(port["creativedc_iai_vs_2"], 7.0)
        self.assertGreaterEqual(port["vs_1_gain_ratio"], 5.0)

    def test_18_manifest_tamper_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad_mf = pathlib.Path(td) / "bad_manifest.json"
            bad_mf.write_text(
                json.dumps(
                    {
                        "manifest_version": "2.3.1",
                        "part1_sha256": "0" * 64,
                        "part2_sha256": "1" * 64,
                        "full_corpus_sha256": "2" * 64,
                        "part1_bytes": 10,
                        "part2_bytes": 10,
                        "part1_rows": 1,
                        "part2_rows": 1,
                        "unique_canonical_count": 2,
                        "faithful_count": 1,
                        "unfaithful_count": 1,
                        "zero_sorry_trap_count": 0,
                    }
                ),
                encoding="utf-8",
            )
            row = json.dumps({"example_id": "x1", "label": "FAITHFUL", "lean_statement": "theorem t : True"}).encode("utf-8")
            ver = verify_pg02_filo_v23_manifest(manifest_path=bad_mf, part1_bytes=row, part2_bytes=row)
            self.assertFalse(ver["ok"])
            self.assertIn("PART1_SHA256_MISMATCH", ver["errors"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
