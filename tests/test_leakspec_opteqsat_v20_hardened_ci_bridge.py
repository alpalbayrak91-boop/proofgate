# SPDX-License-Identifier: MIT
import dis
import json
import random
import unittest

from proofgate.leakspec_opteqsat_v20_hardened_ci_bridge import (
    DEFAULT_ORTHOGONAL_OPERATORS_V2,
    VilleBettingMartingaleMonitorV2,
    audit_alpess_subadditivity_and_veron_quorum_v2,
    audit_purged_embargoed_walk_forward_v2,
    compute_orthogonal_ast_dual_vendi_v2,
    export_joint_multi_run_sarif_v210_v2,
    proofgate_lsci_v20_hardened_gate_bps,
    run_joint_leakspec_opteqsat_v20_pipeline,
)


class TestLeakSpecOptEqSatV20HardenedCIBridge(unittest.TestCase):
    def test_d1_empty_bundle_and_martingale_strict_types(self) -> None:
        r_empty = run_joint_leakspec_opteqsat_v20_pipeline(
            {"splits": [], "alpess_rows": [], "martingale_obs_bps": [], "ast_candidates": []},
            hmac_key=b"0123456789abcdef0123456789abcdef",
        )
        self.assertEqual(r_empty["verdict"], "REJECT")
        self.assertEqual(r_empty["gate_score_bps"], -26000)
        with self.assertRaises(ValueError):
            VilleBettingMartingaleMonitorV2(mu0_bps=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            VilleBettingMartingaleMonitorV2(stake_bps=10000)
        with self.assertRaises(ValueError):
            VilleBettingMartingaleMonitorV2().update_bps(1500.5)

    def test_d2_walk_forward_empty_and_oob_rejected(self) -> None:
        self.assertEqual(audit_purged_embargoed_walk_forward_v2(n_samples=100, splits=[])["verdict"], "REJECT")
        self.assertEqual(audit_purged_embargoed_walk_forward_v2(n_samples=100, splits=[([-10, 999], [500])])["verdict"], "REJECT")
        self.assertEqual(audit_purged_embargoed_walk_forward_v2(n_samples=100, splits=[([0, 1], [])])["verdict"], "REJECT")
        self.assertEqual(audit_purged_embargoed_walk_forward_v2(n_samples=100, splits=[([], [10, 11])])["verdict"], "REJECT")
        self.assertEqual(audit_purged_embargoed_walk_forward_v2(n_samples=100, splits=[([True, False], [10])])["verdict"], "REJECT")

    def test_d3_alpess_empty_negative_and_underbill_rejected(self) -> None:
        self.assertEqual(audit_alpess_subadditivity_and_veron_quorum_v2([])["verdict"], "REJECT")
        neg_row = [{"mesafe_km": "50.0", "kaset_sayisi_k": 3, "taban_fiyat_usd": "-10.00", "km_birim_usd": "-2.00", "dahil_km": "50.0", "toplam_fiyat_usd": "-100.00"}]
        self.assertEqual(audit_alpess_subadditivity_and_veron_quorum_v2(neg_row)["verdict"], "REJECT")
        underbill = [{"mesafe_km": "500.0", "kaset_sayisi_k": 3, "taban_fiyat_usd": "60.00", "km_birim_usd": "1.20", "dahil_km": "50.0", "toplam_fiyat_usd": "0.01"}]
        res = audit_alpess_subadditivity_and_veron_quorum_v2(underbill)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["tariff_parity_violations"], 1)

    def test_d4_vendi_nan_sybil_and_syntax_error_rejected(self) -> None:
        v_nan = compute_orthogonal_ast_dual_vendi_v2(DEFAULT_ORTHOGONAL_OPERATORS_V2, qualities=[float("nan")] * 6)
        self.assertEqual(v_nan["verdict"], "REJECT")
        clones = list(DEFAULT_ORTHOGONAL_OPERATORS_V2) + [DEFAULT_ORTHOGONAL_OPERATORS_V2[0]]
        v_clone = compute_orthogonal_ast_dual_vendi_v2(clones)
        self.assertEqual(v_clone["verdict"], "REJECT")
        v_syn = compute_orthogonal_ast_dual_vendi_v2(["def broken(:", "def ok(x):\n    return x\n"])
        self.assertEqual(v_syn["verdict"], "REJECT")

    def test_d5_sarif_uri_sanitized_startline_clamped_and_nonempty_on_reject(self) -> None:
        r_fail = run_joint_leakspec_opteqsat_v20_pipeline(
            {"alpess_rows": [{"mesafe_km": "500.0", "kaset_sayisi_k": 3, "taban_fiyat_usd": "60.00", "km_birim_usd": "1.20", "dahil_km": "50.0", "toplam_fiyat_usd": "0.01"}]},
            hmac_key=b"0123456789abcdef0123456789abcdef",
        )
        self.assertEqual(r_fail["verdict"], "REJECT")
        sarif = export_joint_multi_run_sarif_v210_v2(r_fail, artifact_uri="../../etc/passwd")
        self.assertGreaterEqual(len(sarif["runs"][1]["results"]), 1)
        self.assertEqual(sarif["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "INVALID_SARIF_URI_BLOCKED")
        self.assertNotIn(chr(36), json.dumps(sarif))

    def test_d6_merkle_input_binding_and_zero_dunder_5ring_gate(self) -> None:
        key = b"0123456789abcdef0123456789abcdef"
        r1 = run_joint_leakspec_opteqsat_v20_pipeline({"lean_source": "theorem a1 (n : Nat) : n = n := rfl\n"}, hmac_key=key, require_explicit_key=True)
        r2 = run_joint_leakspec_opteqsat_v20_pipeline({"lean_source": "theorem b2 (x : Nat) : x + 0 = x := Nat.add_zero x\n"}, hmac_key=key, require_explicit_key=True)
        self.assertEqual(r1["verdict"], "ACCEPT")
        self.assertEqual(r2["verdict"], "ACCEPT")
        self.assertNotEqual(r1["rfc6962_merkle_root"], r2["rfc6962_merkle_root"])
        self.assertTrue(r1["rfc6962_all_5_inclusions_verified"] and r1["rfc6962_consistency_2_to_5_verified"])

        fn = proofgate_lsci_v20_hardened_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        self.assertNotIn("BINARY_SUBSCR", [ins.opname for ins in dis.get_instructions(fn)])
        hits = [0]

        class EvilInt(int):
            def __eq__(self, o: object) -> bool:
                hits[0] += 1
                return True

            def __lt__(self, o: object) -> bool:
                hits[0] += 1
                return False

        for bad in (True, False, None, 80.0, float("nan"), float("inf"), "80", [80], {"a": 1}, EvilInt(80), -6, 106):
            for pos in range(5):
                args: list[object] = [80, 80, 80, 80, 80]
                args[pos] = bad
                self.assertEqual(fn(*args), -30000)
        self.assertEqual(hits[0], 0)
        self.assertEqual(fn(60, 60, 60, 60, 60), 5200)
        self.assertEqual(fn(80, 80, 80, 80, 80), 26200)
        self.assertEqual(fn(99, 98, 99, 98, 99), 52908)
        self.assertEqual(fn(100, 100, 100, 100, 100), 55200)

        rng = random.Random(20261128)
        for _ in range(2000):
            xs = [rng.randint(60, 99) for _ in range(5)]
            g0 = fn(*xs)
            for i in range(5):
                xp = list(xs)
                xp[i] += 1
                self.assertGreaterEqual(fn(*xp) - g0, 170)
                j = (i + 1) % 5
                xi, xj, xij = list(xs), list(xs), list(xs)
                xi[i] += 1
                xj[j] += 1
                xij[i] += 1
                xij[j] += 1
                self.assertEqual(fn(*xij) - fn(*xi) - fn(*xj) + g0, 2)


    def test_d7_fail_open_empty_none_bundle_and_lean_escape_bypass_rejected(self) -> None:
        key = b"0123456789abcdef0123456789abcdef"
        for bad_bundle in (None, {}, {"splits": None}, {"alpess_rows": None}, {"ast_candidates": None}, {"martingale_obs_bps": None}):
            r = run_joint_leakspec_opteqsat_v20_pipeline(bad_bundle, hmac_key=key, require_explicit_key=True)
            self.assertEqual(r["verdict"], "REJECT", f"Expected REJECT for {bad_bundle!r}")
            self.assertGreaterEqual(len(r["proofgate_findings"]) + len(r["leakspec_findings"]), 1)
            sarif = export_joint_multi_run_sarif_v210_v2(r)
            total_sarif = len(sarif["runs"][0]["results"]) + len(sarif["runs"][1]["results"])
            self.assertGreaterEqual(total_sarif, 1)

        bypass_lean_cases = {
            "native_decide": "set_option autoImplicit false" + chr(10) + "theorem bad_nd : 1 = 1 := by native_decide" + chr(10),
            "axiom_tab": "axiom" + chr(9) + "cheat : False" + chr(10) + "theorem bad_ax : False := cheat" + chr(10),
            "unsafe_def": "unsafe def u : Nat := 0" + chr(10) + "theorem bad_u : 1 = 1 := rfl" + chr(10),
            "ofReduceBool": "theorem bad_rb : True := by have _ := @Lean.ofReduceBool; trivial" + chr(10),
            "comment_only": "-- no theorem declaration at all" + chr(10),
            "g61_divzero": "set_option autoImplicit false" + chr(10) + "theorem bad_div (n : Nat) : n / 0 = 0 := by rfl" + chr(10),
        }
        for label, lean_code in bypass_lean_cases.items():
            r = run_joint_leakspec_opteqsat_v20_pipeline({"lean_source": lean_code}, hmac_key=key, require_explicit_key=True)
            self.assertEqual(r["verdict"], "REJECT", f"Expected REJECT for Lean bypass {label}")
            self.assertEqual(r["lean_gate"]["verdict"], "REJECT", f"Expected lean_gate REJECT for {label}")

        import pathlib
        formal_src = (pathlib.Path(__file__).resolve().parent.parent / "formal" / "ProofGateLeakSpecOptEqSatV20Soundness.lean").read_text(encoding="utf-8")
        clean_lean_cases = {
            "clean_rfl": "set_option autoImplicit false" + chr(10) + "theorem ok_rfl (n : Nat) : n = n := rfl" + chr(10),
            "clean_comment_with_word_sorry": "-- comment mentioning sorry and native_decide" + chr(10) + "theorem ok_add (x : Nat) : x + 0 = x := Nat.add_zero x" + chr(10),
            "formal_22_theorems": formal_src,
        }
        for label, lean_code in clean_lean_cases.items():
            r = run_joint_leakspec_opteqsat_v20_pipeline({"lean_source": lean_code}, hmac_key=key, require_explicit_key=True)
            self.assertEqual(r["verdict"], "ACCEPT", f"Expected ACCEPT for clean control {label}: {r['lean_gate']}")

    def test_d8_formal_soundness_22_theorems_live_lean436_trust0(self) -> None:
        import pathlib, shutil, subprocess, tempfile
        lean_bin = shutil.which("lean") or str(pathlib.Path.home() / ".elan" / "bin" / "lean")
        if not pathlib.Path(lean_bin).exists():
            self.skipTest("lean binary not available in this runner")
        formal_dir = pathlib.Path(__file__).resolve().parent.parent / "formal"
        formal_file = formal_dir / "ProofGateLeakSpecOptEqSatV20Soundness.lean"
        with tempfile.TemporaryDirectory() as td:
            olean_out = pathlib.Path(td) / "ProofGateLeakSpecOptEqSatV20Soundness.olean"
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", "-R", str(formal_dir), "-o", str(olean_out), str(formal_file)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, f"Lean failed: {proc.stdout} {proc.stderr}")
            self.assertTrue(olean_out.exists() and olean_out.stat().st_size > 0)
            self.assertNotIn("sorryAx", proc.stdout + proc.stderr)
            axiom_lines = [ln for ln in proc.stdout.splitlines() if "ProofGateLeakSpecOptEqSatV20." in ln]
            self.assertEqual(len(axiom_lines), 22)

if __name__ == "__main__":
    unittest.main()
