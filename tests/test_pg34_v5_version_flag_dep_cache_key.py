#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit, Adversarial Defect-Closure, Vendi Diversity & PBT Suite for ProofGate PG-34 v5.0
(`IS-AGUGILO-5AC4E1`, `KONU-4-ONCU-ARGE-VITRIN`).

Compatible with both `pytest -W error` and pure-stdlib `python3 -m unittest`.
Zero literal ASCII-36 bytes (chr(36) == 0).
"""
from __future__ import annotations

import hashlib
import io
import json
import pathlib
import unittest
from contextlib import redirect_stdout

try:
    from proofgate.pg34_v5_version_flag_dep_cache_key import (
        canonicalize_lean4_toolchain,
        compute_dependency_merkle_root_v5,
        compute_lean4_version_flag_dep_cache_key_v5,
        evaluate_konu4_8op_cache_ast_vendi_portfolio,
        export_pg34_v5_sarif_v210,
        konu4_pg34_v5_cache_singleton_gate_bps,
        main_cli_pg34_v5,
        normalize_and_audit_lean4_flags,
        reproduce_pg34_v3_v4_six_defects,
        run_pg34_v5_full_48case_benchmark,
        verify_v5_singleton_gate_hygiene_and_pbt,
    )
except ImportError:
    from pg34_v5_version_flag_dep_cache_key import (  # type: ignore[no-redef]
        canonicalize_lean4_toolchain,
        compute_dependency_merkle_root_v5,
        compute_lean4_version_flag_dep_cache_key_v5,
        evaluate_konu4_8op_cache_ast_vendi_portfolio,
        export_pg34_v5_sarif_v210,
        konu4_pg34_v5_cache_singleton_gate_bps,
        main_cli_pg34_v5,
        normalize_and_audit_lean4_flags,
        reproduce_pg34_v3_v4_six_defects,
        run_pg34_v5_full_48case_benchmark,
        verify_v5_singleton_gate_hygiene_and_pbt,
    )


def _sha(txt: str) -> str:
    return hashlib.sha256(txt.encode("utf-8")).hexdigest()


class TestPg34V5VersionFlagDepCacheKey(unittest.TestCase):
    def test_01_kural3_zero_chr36_across_module_and_test(self) -> None:
        here = pathlib.Path(__file__).resolve()
        mod = here.parents[1] / "proofgate" / "pg34_v5_version_flag_dep_cache_key.py"
        lean = here.parents[1] / "formal" / "ProofGateMetaLean4VersionDepCacheKeyV5Soundness.lean"
        self.assertEqual(here.read_bytes().count(36), 0)
        self.assertEqual(mod.read_bytes().count(36), 0)
        if lean.is_file():
            self.assertEqual(lean.read_bytes().count(36), 0)

    def test_02_toolchain_semver_aliases_and_floating_rejection(self) -> None:
        r1 = canonicalize_lean4_toolchain("4.36.0")
        r2 = canonicalize_lean4_toolchain("v4.36.0")
        r3 = canonicalize_lean4_toolchain("leanprover/lean4:4.36.0")
        r4 = canonicalize_lean4_toolchain("leanprover/lean4:v4.36.0")
        self.assertTrue(r1["ok"] and r2["ok"] and r3["ok"] and r4["ok"])
        self.assertEqual({r1["canonical_toolchain"], r2["canonical_toolchain"], r3["canonical_toolchain"], r4["canonical_toolchain"]}, {"leanprover/lean4:v4.36.0"})

        for bad_tc in ("stable", "nightly", "leanprover/lean4:stable", "leanprover/lean4:nightly", "latest", ""):
            rb = canonicalize_lean4_toolchain(bad_tc)
            self.assertFalse(rb["ok"], msg=f"Expected floating/empty toolchain reject: {bad_tc}")

    def test_03_flag_normalization_order_invariance_and_conflict_rejection(self) -> None:
        f_a = normalize_and_audit_lean4_flags(("-DwarningAsError=true", "-DautoImplicit=false", "--trust=0"))
        f_b = normalize_and_audit_lean4_flags(("--trust", "0", "-D", "autoImplicit=false", "-D", "warningAsError=true", "--threads=8"))
        self.assertTrue(f_a["ok"] and f_b["ok"])
        self.assertEqual(f_a["flags_sha256"], f_b["flags_sha256"])
        self.assertEqual(f_a["canonical_flags"], ("--trust=0", "-DautoImplicit=false", "-DwarningAsError=true"))

        conf = normalize_and_audit_lean4_flags(("-DautoImplicit=false", "-DautoImplicit=true"))
        self.assertFalse(conf["ok"])
        self.assertTrue(any("REJECT_CONFLICTING_LEAN_D_FLAGS" in e for e in conf["errors"]))

        for unsafe in (
            ("--trust=1",),
            ("-t", "1024"),
            ("-Ddebug.skipKernelTC=true",),
            ("-Dweak.debug.skipKernelTC=true",),
            ("-Ddebug.proofAsSorry=true",),
            ("-Ddebug.byAsSorry=true",),
            ("-DwarningAsError=false",),
            ("-DmaxHeartbeats=0",),
        ):
            ru = normalize_and_audit_lean4_flags(unsafe)
            self.assertFalse(ru["ok"], msg=f"Unsafe flags escaped: {unsafe}")

    def test_04_dependency_rfc6962_merkle_commutativity_and_tamper_sensitivity(self) -> None:
        d1 = compute_dependency_merkle_root_v5({"mathlib": _sha("m1"), "batteries": _sha("b1"), "aesop": _sha("a1")})
        d2 = compute_dependency_merkle_root_v5([("aesop", _sha("a1")), ("mathlib", _sha("m1")), ("batteries", _sha("b1"))])
        self.assertTrue(d1["ok"] and d2["ok"])
        self.assertEqual(d1["dependency_merkle_root"], d2["dependency_merkle_root"])

        d_mut = compute_dependency_merkle_root_v5({"mathlib": _sha("m2_tampered"), "batteries": _sha("b1"), "aesop": _sha("a1")})
        self.assertNotEqual(d1["dependency_merkle_root"], d_mut["dependency_merkle_root"])

        d_dup = compute_dependency_merkle_root_v5([("mathlib", _sha("m1")), ("./mathlib", _sha("m2"))])
        self.assertFalse(d_dup["ok"])
        d_trav = compute_dependency_merkle_root_v5({"../escape": _sha("m1")})
        self.assertFalse(d_trav["ok"])

    def test_05_reproduce_all_6_defects_against_pg34_v3_and_v4(self) -> None:
        rep = reproduce_pg34_v3_v4_six_defects()
        self.assertTrue(rep["all_6_reproduced_and_closed_in_v5"], msg=f"Defect closure incomplete: {rep}")

    def test_06_konu4_8op_creativedc_iai_vendi_diversity_above_3_0(self) -> None:
        vrep = evaluate_konu4_8op_cache_ast_vendi_portfolio()
        self.assertEqual(vrep["operator_count"], 8)
        uv = vrep["unconditional_vendi"]
        self.assertTrue(uv["hill_monotonicity_ok"])
        self.assertGreaterEqual(uv["vs_1"], 5.0)
        self.assertGreaterEqual(uv["vs_2"], 4.0)
        self.assertGreaterEqual(vrep["cond_vs_1"], 1.95)
        self.assertTrue(vrep["vendi_target_3_0_met"])

    def test_07_pure_ast_singleton_c5_gate_zero_dunder_and_supermodular_pbt(self) -> None:
        ga = verify_v5_singleton_gate_hygiene_and_pbt(pbt_trials=2000)
        self.assertEqual(ga["co_names"], [])
        self.assertEqual(ga["is_op_count"], 555)
        self.assertEqual(ga["dunders_invoked"], 0)
        self.assertEqual(ga["pbt_violations"], 0)
        self.assertEqual(ga["min_pass_bps"], 5400)
        self.assertEqual(ga["lock80_bps"], 26800)
        self.assertEqual(ga["max_pass_bps"], 56200)
        self.assertEqual(ga["separation_gap_bps"], 32600)

    def test_08_golden_48_benchmark_and_2500_differential_pbt(self) -> None:
        bench = run_pg34_v5_full_48case_benchmark(pbt_trials=2500)
        self.assertEqual(bench["verdict"], "ACCEPT")
        self.assertEqual(bench["golden_48_benchmark"], {"total": 48, "tp": 32, "tn": 16, "fp": 0, "fn": 0, "f1": 1.0, "failed_ids": []})
        self.assertEqual(bench["differential_pbt"]["permutation_mismatches"], 0)
        self.assertEqual(bench["differential_pbt"]["avalanche_collisions"], 0)
        self.assertEqual(bench["gate_score_bps"], 56200)

    def test_09_cli_json_sarif_and_adversarial_exit_codes(self) -> None:
        buf_ok = io.StringIO()
        with redirect_stdout(buf_ok):
            rc_ok = main_cli_pg34_v5(["--toolchain", "v4.36.0", "--flag", "-DautoImplicit=false", "--dep", f"mathlib={_sha('x')}"])
        self.assertEqual(rc_ok, 0)
        self.assertEqual(buf_ok.getvalue().encode("utf-8").count(36), 0)
        obj_ok = json.loads(buf_ok.getvalue())
        self.assertEqual(obj_ok["verdict"], "ACCEPT")
        self.assertEqual(len(obj_ok["cache_key"]), 64)

        buf_adv = io.StringIO()
        with redirect_stdout(buf_adv):
            rc_adv = main_cli_pg34_v5(["--adversarial-demo", "--format", "sarif"])
        self.assertEqual(rc_adv, 1)
        self.assertEqual(buf_adv.getvalue().encode("utf-8").count(36), 0)
        sarif = json.loads(buf_adv.getvalue())
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertGreaterEqual(len(sarif["runs"][0]["results"]), 3)

    def test_10_sarif_uri_traversal_and_chr36_quarantine(self) -> None:
        rep = compute_lean4_version_flag_dep_cache_key_v5("stable", (), {})
        s1 = export_pg34_v5_sarif_v210(rep, artifact_uri="%252e%252e/%252e%252e/etc/passwd")
        uri1 = s1["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        self.assertEqual(uri1, "quarantined_traversal_or_flag_uri")


if __name__ == "__main__":
    unittest.main(verbosity=2)
