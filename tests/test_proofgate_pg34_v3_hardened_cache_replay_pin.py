# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
import contextlib
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest

from proofgate.cli import main as cli_main
from proofgate.pg34_v3_hardened_cache_replay_pin import (
    audit_ci_invocation_mode_v3,
    audit_workflow_yaml_cli_and_olean_cache_v3,
    compute_certified_cache_key_v3,
    compute_lean_cache_key,
    compute_largest_import_closed_restorable_v3,
    pg34_v3_gate_bps,
    pure_ast_pg34_v31_pr_gate_bps,
    run_pg34_v31_pr_ci_suite_44,
    run_pg34_v3_suite_32,
    to_sarif_v210,
    unwrap_command_prefixes_v3,
    verify_or_populate_olean_cache_v3,
    verify_statement_pin_and_claim_map_v3,
)


class TestPg34V3HardenedCacheReplayPin(unittest.TestCase):
    def test_pg34_v3_suite_32_zero_fp_zero_fn(self):
        rep = run_pg34_v3_suite_32()
        self.assertEqual(rep["total"], 32)
        self.assertEqual(rep["tp"], 21)
        self.assertEqual(rep["tn"], 11)
        self.assertEqual(rep["fp"], 0)
        self.assertEqual(rep["fn"], 0)
        self.assertEqual(rep["recall_bps"], 10000)
        self.assertEqual(rep["fpr_bps"], 0)
        self.assertIs(rep["all_passed"], True)
        self.assertEqual(rep["verdict"], "ACCEPT")

    def test_pg34_v31_pr_ci_suite_44_zero_fp_zero_fn(self):
        rep = run_pg34_v31_pr_ci_suite_44()
        self.assertEqual(rep["total"], 44)
        self.assertEqual(rep["tp"], 29)
        self.assertEqual(rep["tn"], 15)
        self.assertEqual(rep["fp"], 0)
        self.assertEqual(rep["fn"], 0)
        self.assertEqual(rep["recall_bps"], 10000)
        self.assertEqual(rep["fpr_bps"], 0)
        self.assertIs(rep["all_passed"], True)
        self.assertEqual(rep["verdict"], "ACCEPT")

    def test_pg34_v3_supermodular_gate_hessian_and_bounds(self):
        for s1 in range(60, 100, 5):
            for s2 in range(60, 100, 5):
                h12 = (
                    pg34_v3_gate_bps(s1 + 1, s2 + 1, 80, 80, 80)
                    - pg34_v3_gate_bps(s1 + 1, s2, 80, 80, 80)
                    - pg34_v3_gate_bps(s1, s2 + 1, 80, 80, 80)
                    + pg34_v3_gate_bps(s1, s2, 80, 80, 80)
                )
                self.assertEqual(h12, 2)
        self.assertEqual(pg34_v3_gate_bps(-1, 80, 80, 80, 80), -29000)
        self.assertEqual(pg34_v3_gate_bps(101, 80, 80, 80, 80), -29000)
        self.assertEqual(pg34_v3_gate_bps(59, 80, 80, 80, 80), -26000)
        self.assertEqual(pg34_v3_gate_bps(60, 60, 60, 60, 60), 4200)
        self.assertEqual(pg34_v3_gate_bps(True, 80, 80, 80, 80), -30000)

    def test_pure_ast_pg34_v31_pr_gate_zero_globals_and_hessian(self):
        self.assertEqual(pure_ast_pg34_v31_pr_gate_bps.__code__.co_names, ())
        self.assertEqual(pure_ast_pg34_v31_pr_gate_bps(True, 80, 80, 80, 80, 80), -30000)
        self.assertEqual(pure_ast_pg34_v31_pr_gate_bps(80.5, 80, 80, 80, 80, 80), -30000)
        self.assertEqual(pure_ast_pg34_v31_pr_gate_bps(-1, 80, 80, 80, 80, 80), -29000)
        self.assertEqual(pure_ast_pg34_v31_pr_gate_bps(59, 80, 80, 80, 80, 80), -26000)
        self.assertEqual(pure_ast_pg34_v31_pr_gate_bps(60, 60, 60, 60, 60, 60), 4200)
        self.assertEqual(pure_ast_pg34_v31_pr_gate_bps(100, 100, 100, 100, 100, 100), 7880)

    def test_pg34_v3_sarif_export_rules_and_regions(self):
        sarif = to_sarif_v210(
            "pg34-v3-audit",
            [
                {"rule_id": "PG34-D1", "message": "unsafe trust flag", "uri": "ci.yml"},
                {"rule_id": "PG34-D1", "message": "duplicate rule id", "uri": "proofgate.yml", "start_line": 14},
            ],
        )
        self.assertEqual(sarif["version"], "2.1.0")
        run0 = sarif["runs"][0]
        self.assertEqual(len(run0["results"]), 2)
        self.assertEqual([r["id"] for r in run0["tool"]["driver"]["rules"]], ["PG34-D1"])
        self.assertEqual(run0["results"][0]["locations"][0]["physicalLocation"]["region"]["startLine"], 1)
        self.assertEqual(run0["results"][1]["locations"][0]["physicalLocation"]["region"]["startLine"], 14)

    def test_pg34_v3_cli_subcommand_json_and_sarif_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            sarif_path = Path(tmp) / "pg34_v3.sarif"
            buf_json = io.StringIO()
            with contextlib.redirect_stdout(buf_json):
                rc = cli_main(["check-pg34-v3", "--self-test", "--sarif-out", str(sarif_path), "--format", "json"])
            self.assertEqual(rc, 0)
            out_json = json.loads(buf_json.getvalue())
            self.assertEqual(out_json["verdict"], "ACCEPT")
            self.assertEqual(out_json["total"], 32)
            self.assertEqual(out_json["tp"], 21)
            self.assertEqual(out_json["tn"], 11)
            self.assertEqual(out_json["fp"], 0)
            self.assertEqual(out_json["fn"], 0)
            self.assertEqual(out_json["v31_pr_ci_suite_44"]["total"], 44)
            self.assertTrue(sarif_path.is_file())
            sarif_doc = json.loads(sarif_path.read_text(encoding="utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertNotIn(chr(36), sarif_path.read_text(encoding="utf-8"))

        buf_sarif = io.StringIO()
        with contextlib.redirect_stdout(buf_sarif):
            rc_sarif = cli_main(["check-pg34-v3", "--self-test", "--format", "sarif"])
        self.assertEqual(rc_sarif, 0)
        out_sarif = json.loads(buf_sarif.getvalue())
        self.assertEqual(out_sarif["version"], "2.1.0")

    def test_d6_cli_bundle_preserves_specific_cache_key_errors_and_binary_hashes(self):
        h = lambda s: hashlib.sha256(s.encode("utf-8")).hexdigest()
        with tempfile.TemporaryDirectory() as tmp:
            bad_bundle = Path(tmp) / "bad_ck.json"
            bad_bundle.write_text(json.dumps({"cache_key": {"toolchain": "", "manifest_sha256": "short"}}), encoding="utf-8")
            sarif_out = Path(tmp) / "bad_ck.sarif"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(["check-pg34-v3", str(bad_bundle), "--sarif-out", str(sarif_out)])
            self.assertEqual(rc, 1)
            payload = json.loads(buf.getvalue())
            self.assertIn("EMPTY_TOOLCHAIN", payload["violations"])
            self.assertNotIn("CACHE_KEY_REJECT", payload["violations"])

            good_bundle = Path(tmp) / "good_ck.json"
            good_bundle.write_text(
                json.dumps({
                    "cache_key": {
                        "toolchain": "leanprover/lean4:v4.36.0",
                        "manifest_sha256": h("m"),
                        "lakefile_sha256": h("l"),
                        "binary_hashes": {"lean": h("b1"), "lake": h("b2"), "leanchecker": h("b3")},
                        "framework_compiled_sha256": h("fw"),
                        "env_vars": {"LEAN_NUM_THREADS": "4"},
                    }
                }),
                encoding="utf-8",
            )
            buf_ok = io.StringIO()
            with contextlib.redirect_stdout(buf_ok):
                rc_ok = cli_main(["check-pg34-v3", str(good_bundle)])
            self.assertEqual(rc_ok, 0)

    def test_d7_wrapper_unrolling_and_plugin_short_trust_guards(self):
        unwrapped = unwrap_command_prefixes_v3(
            ("env", "LEAN_PATH=/tmp/custom", "elan", "run", "v4.36.0", "timeout", "30", "lake", "env", "lean", "A.lean")
        )
        self.assertEqual(unwrapped, ("lake", "env", "lean", "A.lean"))
        r1 = audit_ci_invocation_mode_v3(("elan", "run", "v4.36.0", "lake", "env", "lean", "A.lean"), True)
        self.assertFalse(r1["safe"])
        self.assertIn("STALE_OLEAN_AND_LEANOPTIONS_BYPASS", r1["reasons"])

        r2 = audit_ci_invocation_mode_v3(("lean", "-t1000", "--load-dynlib=/tmp/custom.so", "A.lean"), False)
        self.assertFalse(r2["safe"])
        self.assertTrue(any(x.startswith("UNSAFE_TRUST_FLAG") for x in r2["reasons"]))
        self.assertTrue(any(x.startswith("UNSAFE_NATIVE_PLUGIN_FLAG") for x in r2["reasons"]))

    def test_d9_repo_proofgate_workflow_passes_audit_and_catches_tampering(self):
        wf_dir = Path(".github/workflows")
        if (wf_dir / "proofgate.yml").is_file():
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(["check-pg34-v3", "--audit-workflows", str(wf_dir)])
            self.assertEqual(rc, 0)
            rep = json.loads(buf.getvalue())
            self.assertEqual(rep["verdict"], "ACCEPT")
            self.assertGreaterEqual(rep["audited_command_count"], 4)

        bad_wf = audit_workflow_yaml_cli_and_olean_cache_v3({
            ".github/workflows/proofgate.yml": "name: Bad\non:\n  push:\njobs:\n  j:\n    steps:\n      - run: lean --plugin=custom.so A.lean\n"
        })
        self.assertEqual(bad_wf["verdict"], "REJECT")
        self.assertTrue(any("PG34_V3_MISSING_PR_TRIGGER" in v for v in bad_wf["violations"]))
        self.assertTrue(any("UNSAFE_NATIVE_PLUGIN_FLAG" in v for v in bad_wf["violations"]))

    def test_d9_live_olean_cache_roundtrip_or_clean_skip(self):
        lean_src = Path("formal/StatementPin.lean")
        if not lean_src.is_file():
            return
        with tempfile.TemporaryDirectory() as tmp:
            res1 = verify_or_populate_olean_cache_v3(tmp, [lean_src], require_toolchain=False)
            self.assertIn(res1["verdict"], ("ACCEPT", "SKIPPED_NO_TOOLCHAIN"))
            if res1["verdict"] == "ACCEPT":
                self.assertEqual(res1["rebuilt"], ["StatementPin"])
                self.assertEqual(res1["replayed"], ["StatementPin"])
                res2 = verify_or_populate_olean_cache_v3(tmp, [lean_src], require_toolchain=True)
                self.assertEqual(res2["verdict"], "ACCEPT")
                self.assertTrue(res2["cache_key_hit"])
                self.assertEqual(res2["restorable"], ["StatementPin"])
                self.assertEqual(res2["rebuilt"], [])
                (Path(tmp) / "StatementPin.olean").write_bytes(b"corrupt")
                res3 = verify_or_populate_olean_cache_v3(tmp, [lean_src], require_toolchain=True)
                self.assertEqual(res3["verdict"], "ACCEPT")
                self.assertEqual(res3["rebuilt"], ["StatementPin"])


    def test_compute_lean_cache_key_order_invariance_and_version_transition(self):
        flags_a = ("--trust=0", "-DwarningAsError=true", "-DautoImplicit=false")
        flags_b = ("-DautoImplicit=false", "--trust=0", "-DwarningAsError=true")
        deps_a = {"mathlib": "a" * 64, "batteries": "b" * 64}
        deps_b = {"batteries": "b" * 64, "mathlib": "a" * 64}

        key_436_a = compute_lean_cache_key("4.36.0", flags_a, deps_a)
        key_436_b = compute_lean_cache_key("4.36.0", flags_b, deps_b)
        self.assertEqual(len(key_436_a), 64)
        self.assertEqual(key_436_a, key_436_b)

        # Version transition must invalidate cache key to prevent stale .olean reuse
        key_437 = compute_lean_cache_key("4.37.0-rc1", flags_a, deps_a)
        self.assertNotEqual(key_436_a, key_437)

        # Flag or dependency mutation must also change cache key
        key_flag_change = compute_lean_cache_key(
            "4.36.0", ("--trust=0", "-DwarningAsError=true", "-DautoImplicit=true"), deps_a
        )
        key_dep_change = compute_lean_cache_key(
            "4.36.0", flags_a, {"mathlib": "c" * 64, "batteries": "b" * 64}
        )
        self.assertNotEqual(key_436_a, key_flag_change)
        self.assertNotEqual(key_436_a, key_dep_change)

        with self.assertRaises(ValueError):
            compute_lean_cache_key("   ", flags_a, deps_a)

    def test_ci_certified_cache_key_v3_invalidates_stale_cache_on_version_transition(self):
        h = lambda s: hashlib.sha256(s.encode("utf-8")).hexdigest()
        bins = {"lean": h("lean"), "lake": h("lake"), "leanchecker": h("leanchecker")}
        env = {"LEAN_PATH": "/opt/lean", "LEAN_NUM_THREADS": "4"}
        flags_1 = ("--trust=0", "-DwarningAsError=true")
        flags_2 = ("-DwarningAsError=true", "--trust=0")
        deps_1 = {"ProofGate": h("pg-src"), "StatementPin": h("sp-src")}
        deps_2 = {"StatementPin": h("sp-src"), "ProofGate": h("pg-src")}

        res_436_a = compute_certified_cache_key_v3(
            "leanprover/lean4:v4.36.0",
            h("manifest"),
            h("lakefile"),
            bins,
            h("fw"),
            env,
            compile_flags=flags_1,
            dependency_digests=deps_1,
        )
        res_436_b = compute_certified_cache_key_v3(
            "leanprover/lean4:v4.36.0",
            h("manifest"),
            h("lakefile"),
            bins,
            h("fw"),
            env,
            compile_flags=flags_2,
            dependency_digests=deps_2,
        )
        res_437 = compute_certified_cache_key_v3(
            "leanprover/lean4:v4.37.0-rc1",
            h("manifest"),
            h("lakefile"),
            bins,
            h("fw"),
            env,
            compile_flags=flags_1,
            dependency_digests=deps_1,
        )
        self.assertTrue(res_436_a["ok"])
        self.assertTrue(res_436_b["ok"])
        self.assertTrue(res_437["ok"])
        self.assertEqual(res_436_a["cache_key"], res_436_b["cache_key"])
        self.assertNotEqual(res_436_a["cache_key"], res_437["cache_key"])

        # Verify import-closed restorable partition forces full rebuild when cache_key_match=False
        part = compute_largest_import_closed_restorable_v3(
            modules=("StatementPin",),
            imports={"StatementPin": ()},
            cache_key_match=(res_436_a["cache_key"] == res_437["cache_key"]),
            cached_source_sha={"StatementPin": h("sp-src")},
            current_source_sha={"StatementPin": h("sp-src")},
            cached_olean_sha={"StatementPin": h("sp-olean")},
            current_olean_sha={"StatementPin": h("sp-olean")},
        )
        self.assertEqual(part["restorable"], [])
        self.assertEqual(part["must_rebuild"], ["StatementPin"])

    def test_kural3_zero_chr36_in_artifacts(self):
        for rel in (
            ".github/workflows/proofgate.yml",
            "proofgate/pg33_diagnostic_equiv.py",
            "proofgate/pg34_v3_hardened_cache_replay_pin.py",
            "formal/ProofGatePg34V3HardenedCacheReplayPinSoundness.lean",
            "formal/ProofGatePg34V3PrCiGateSoundness.lean",
            "tests/test_proofgate_pg34_v3_hardened_cache_replay_pin.py",
        ):
            p = Path(rel)
            if p.exists():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
