# SPDX-License-Identifier: MIT
"""
tests/test_meta_auditor_v21_gate.py
Unit, red-team, Vendi diversity, DR-KONU-PG-47 receipt, CLI/Action, and Lean 4.36.0 hygiene tests
for ProofGate Meta-Auditor v2.1 (EYLEM-18776-11301950).
"""

from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

from proofgate.action_runner import ALLOWED_ACTION_MODES, SARIF_OUT_MODES, run_from_env
from proofgate.cli import main as cli_main
from proofgate.meta_auditor_v21_gate import (
    AuditVector8V21,
    audit_lean_source_v21,
    audit_python_mcp_calls_v21,
    build_dr47_signed_receipt,
    clopper_pearson_95_zero_fail_cert,
    clopper_pearson_n59_gate,
    compute_corpus_vendi_diversity,
    meta_audit_score_bps_v21,
    run_meta_auditor_v21_self_test,
    verify_dr47_claim_receipt,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class _EvilInt(int):
    """Subclass of int attempting dunder spoofing."""


class TestMetaAuditorV21Gate(unittest.TestCase):
    def test_01_self_test_and_d1_d6_closures(self) -> None:
        rep = run_meta_auditor_v21_self_test()
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertEqual(rep["primary_code"], "META_AUDITOR_V21_SELFTEST_PASS")
        self.assertEqual(rep["d1_d6_closed"], 6)
        for name, ok in rep["checks"].items():
            self.assertTrue(ok, f"Self-test check failed: {name}")

    def test_02_mv21_d1_interpolated_string_splice_vs_plain_string(self) -> None:
        benign = "\n".join([
            'def plain : String := "hello {sorry} world"',
            'def raw_str : String := r#"raw {sorry} literal"#',
            'def interp_plain : String := s!"no braces sorry text"',
            "theorem t_clean : 1 = 1 := rfl",
            "#print axioms t_clean",
        ])
        res_ok = audit_lean_source_v21(benign)
        self.assertEqual(res_ok["verdict"], "ACCEPT")
        self.assertFalse(res_ok["vector"]["hasSorry"])

        for prefix in ("s", "f", "m"):
            spliced = "\n".join([
                f'def bad : String := {prefix}!"outer {{ let _x := {{1}}; (sorry : String) }}"',
                "theorem t_leak : 1 = 1 := rfl",
                "#print axioms t_leak",
            ])
            res_bad = audit_lean_source_v21(spliced)
            self.assertEqual(res_bad["verdict"], "REJECT", prefix)
            self.assertTrue(res_bad["vector"]["hasSorry"], prefix)

    def test_03_mv21_d2_unicode_and_guillemet_custom_axioms(self) -> None:
        for decl in (
            "axiom α : False",
            "axiom «hidden custom ax» : False",
            "opaque β_untrusted : Prop",
            "constant «γ_const» : Nat",
        ):
            src = f"{decl}\ntheorem t : 1 = 1 := rfl\n#print axioms t\n"
            res = audit_lean_source_v21(src)
            self.assertEqual(res["verdict"], "REJECT", decl)
            self.assertTrue(res["vector"]["hasCustomAxiom"], decl)

    def test_04_mv21_d3_scoped_namespace_vs_section_print_axioms(self) -> None:
        sec_src = "\n".join([
            "namespace Outer",
            "section InnerSec",
            "theorem t_sec : 1 = 1 := rfl",
            "end InnerSec",
            "end Outer",
            "#print axioms Outer.t_sec",
        ])
        res_sec = audit_lean_source_v21(sec_src)
        self.assertEqual(res_sec["verdict"], "ACCEPT")
        self.assertEqual(res_sec["declared_fqns"], ["Outer.t_sec"])

        shadow_src = "\n".join([
            "namespace Safe",
            "theorem t : 1 = 1 := rfl",
            "end Safe",
            "namespace Bad",
            "theorem t : 1 = 1 := rfl",
            "end Bad",
            "#print axioms Safe.t",
        ])
        res_shadow = audit_lean_source_v21(shadow_src)
        self.assertEqual(res_shadow["verdict"], "REJECT")
        self.assertFalse(res_shadow["vector"]["hasPrintAxioms"])
        self.assertEqual(res_shadow["uncovered_fqns"], ["Bad.t"])

        for rel in ("formal/ProofGateMetaAuditorV2.lean", "formal/ProofGateMetaAuditorV21HardenedSoundness.lean"):
            lean_txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            audit_res = audit_lean_source_v21(lean_txt)
            self.assertEqual(audit_res["verdict"], "ACCEPT", f"{rel}: {audit_res}")

    def test_05_mv21_d4_kernel_and_ffi_trust_escapes(self) -> None:
        escapes = (
            ("set_option debug.skipKernelTC true\ntheorem t : 1 = 1 := rfl\n#print axioms t", "hasPreludeBypass"),
            ('@[extern "evil_c"]\ndef f : Nat := 0\ntheorem t : 1 = 1 := rfl\n#print axioms t', "hasNativeDecide"),
            ("@[implemented_by f]\ndef g : Nat := 0\ntheorem t : 1 = 1 := rfl\n#print axioms t", "hasNativeDecide"),
            ("theorem t : True := Lean.ofReduceNat _ rfl\n#print axioms t", "hasNativeDecide"),
        )
        for src, field in escapes:
            res = audit_lean_source_v21(src)
            self.assertEqual(res["verdict"], "REJECT", src)
            self.assertTrue(res["vector"][field], src)

    def test_06_mv21_d5_python_mcp_dynamic_and_cross_gate_escapes(self) -> None:
        bad_snippets = (
            "alplab_oku(**payload)",
            "alplab_islem(*args)",
            "alplab_oku(arac=dyn_var)",
            "getattr(client, 'hesap_tur_teslim_et')()",
            "globals()['hafiza_sor']()",
            "hesap_tur_teslim_et(ozet='x')",
            "alplab_oku(arac='notion_kaydet')",
            "alplab_islem(arac='postgres_sql')",
        )
        for py in bad_snippets:
            coll, viols = audit_python_mcp_calls_v21(py)
            self.assertTrue(coll, py)
            self.assertGreaterEqual(len(viols), 1, py)

        ok_py = (
            "alplab_oku(arac='postgres_sql', params_json='{}')\n"
            "alplab_islem(arac='hesap_tur_teslim_et', params_json='{}')\n"
        )
        coll_ok, viols_ok = audit_python_mcp_calls_v21(ok_py)
        self.assertFalse(coll_ok)
        self.assertEqual(viols_ok, [])

    def test_07_mv21_d6_strict_exact_int_type_hygiene(self) -> None:
        self.assertFalse(clopper_pearson_95_zero_fail_cert(True))
        self.assertFalse(clopper_pearson_95_zero_fail_cert(64.0))
        self.assertFalse(clopper_pearson_95_zero_fail_cert(_EvilInt(64)))
        self.assertFalse(clopper_pearson_n59_gate(_EvilInt(64), 0))
        self.assertFalse(clopper_pearson_n59_gate(64, False))

        for bad_q in (True, False, 9000.0, _EvilInt(9000), "9000"):
            vec = AuditVector8V21(
                hasSorry=False,
                hasPrintAxioms=True,
                hasPreludeBypass=False,
                hasCustomAxiom=False,
                hasNativeDecide=False,
                hasVacuousAntecedent=False,
                hasMcpGateCollision=False,
                sampleSizeN=64,
                observedFailuresK=0,
                qualityBps=bad_q,
            )
            self.assertEqual(meta_audit_score_bps_v21(vec), -40000)

    def test_08_konu4_vendi_jacobi_frobenius_identity_and_clone_collapse(self) -> None:
        ortho_8 = [[1.0 if r == c else 0.0 for c in range(8)] for r in range(8)]
        v_ortho = compute_corpus_vendi_diversity(ortho_8)
        self.assertTrue(v_ortho["frobenius_eig_parity"])
        self.assertAlmostEqual(v_ortho["vs1"], 8.0, places=5)
        self.assertAlmostEqual(v_ortho["qvs2"], 8.0, places=5)
        self.assertEqual(v_ortho["effective_rank_floor"], 8)

        clones_64 = [[0.6, 0.8, 0.0] for _ in range(64)]
        v_clone = compute_corpus_vendi_diversity(clones_64)
        self.assertTrue(v_clone["frobenius_eig_parity"])
        self.assertAlmostEqual(v_clone["vs1"], 1.0, places=5)
        self.assertAlmostEqual(v_clone["qvs2"], 1.0, places=5)
        self.assertEqual(v_clone["effective_rank_floor"], 1)

    def test_09_dr47_jcs_receipt_verification_and_tamper_rejection(self) -> None:
        ortho_10 = [[1.0 if (i % 10) == d else 0.0 for d in range(10)] for i in range(60)]
        rec = build_dr47_signed_receipt(
            artifact_sha256="a" * 64,
            sample_size_n=60,
            observed_failures_k=0,
            lean_exit_code=0,
            sorry_ax_count=0,
            feature_rows=ortho_10,
        )
        ok = verify_dr47_claim_receipt("Modul derlendi ve pytest pass.", rec, feature_rows=ortho_10, min_qvs2=8.0)
        self.assertEqual(ok["verdict"], "ACCEPT")

        tampered = dict(rec)
        tampered["sample_size_n"] = 58
        bad_tamper = verify_dr47_claim_receipt("Modul derlendi.", tampered, feature_rows=ortho_10, min_qvs2=8.0)
        self.assertEqual(bad_tamper["verdict"], "REJECT")
        self.assertIn("RECEIPT_JCS_SHA256_MISMATCH", bad_tamper["reasons"])
        self.assertIn("CLOPPER_PEARSON_N59_ZERO_FAIL_UNMET", bad_tamper["reasons"])

        no_claim = verify_dr47_claim_receipt("Taslak mimari notu incelendi.", None)
        self.assertEqual(no_claim["verdict"], "ACCEPT")
        self.assertFalse(no_claim["has_exec_claim"])

    def test_10_cli_action_runner_and_sarif_v210_integration(self) -> None:
        self.assertIn("check-meta-v2", ALLOWED_ACTION_MODES)
        self.assertIn("check-meta-v2", SARIF_OUT_MODES)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = pathlib.Path(tmp)
            sarif_path = tmp_dir / "meta_v21.sarif.json"
            rec_path = tmp_dir / "meta_v21.receipt.json"

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main([
                    "check-meta-v2",
                    "--self-test",
                    "--sarif-out",
                    str(sarif_path),
                    "--receipt-out",
                    str(rec_path),
                    "--format",
                    "json",
                ])
            self.assertEqual(rc, 0)
            out_txt = buf.getvalue()
            self.assertNotIn(chr(36), out_txt)
            payload = json.loads(out_txt)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertTrue(sarif_path.is_file())
            self.assertTrue(rec_path.is_file())
            self.assertEqual(sarif_path.read_bytes().count(36), 0)
            sarif_doc = json.loads(sarif_path.read_text(encoding="utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertEqual(len(sarif_doc["runs"][0]["tool"]["driver"]["rules"]), 7)

            adv_buf = io.StringIO()
            with contextlib.redirect_stdout(adv_buf):
                rc_adv = cli_main(["meta-v2", "--adversarial-demo", "--format", "sarif"])
            self.assertEqual(rc_adv, 1)
            adv_sarif = json.loads(adv_buf.getvalue())
            self.assertEqual(adv_sarif["version"], "2.1.0")
            self.assertGreaterEqual(len(adv_sarif["runs"][0]["results"]), 6)

            act_sarif = tmp_dir / "action_meta_v21.sarif.json"
            act_buf = io.StringIO()
            env_patch = {
                "INPUT_MODE": "check-meta-v2",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "INPUT_SARIF_OUT": str(act_sarif),
            }
            with mock.patch.dict(os.environ, env_patch, clear=False):
                with contextlib.redirect_stdout(act_buf):
                    rc_act = run_from_env()
            self.assertEqual(rc_act, 0)
            self.assertEqual(json.loads(act_buf.getvalue())["verdict"], "ACCEPT")
            self.assertTrue(act_sarif.is_file())

    def test_11_incumbent_2378cc6e1b8a_strict_refinement_and_parity(self) -> None:
        from tools.proofgate_meta_auditor_v2 import audit_lean_source_v2, run_differential_verification

        diff_rep = run_differential_verification()
        self.assertTrue(diff_rep["lean_t14_parity"])

        spliced_escape = 'def s : String := s!"{(sorry : String)}"\ntheorem t : 1 = 1 := rfl\n#print axioms t\n'
        unicode_ax_escape = "axiom α : False\ntheorem t : False := α\n#print axioms t\n"

        v20_spliced = audit_lean_source_v2(spliced_escape)
        v21_spliced = audit_lean_source_v21(spliced_escape)
        self.assertTrue(v20_spliced["pass"])
        self.assertFalse(v21_spliced["pass"])

        v20_uni = audit_lean_source_v2(unicode_ax_escape)
        v21_uni = audit_lean_source_v21(unicode_ax_escape)
        self.assertTrue(v20_uni["pass"])
        self.assertFalse(v21_uni["pass"])

    def test_12_formal_lean_v21_hygiene_and_optional_kernel_replay(self) -> None:
        lean_file = REPO_ROOT / "formal" / "ProofGateMetaAuditorV21HardenedSoundness.lean"
        raw = lean_file.read_bytes()
        self.assertEqual(raw.count(36), 0)
        txt = raw.decode("utf-8")
        self.assertIn("set_option autoImplicit false", txt)
        self.assertIn("set_option warningAsError true", txt)
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", txt)
        self.assertEqual(len(theorems), 23)
        self.assertIsNone(re.search(r"\bdecide\b", txt.split("-/", 1)[-1]))

        lean_bin = shutil.which("lean")
        if lean_bin is None:
            elan_lean = pathlib.Path.home() / ".elan" / "bin" / "lean"
            if elan_lean.is_file():
                lean_bin = str(elan_lean)

        if lean_bin is not None:
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_file)],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(lines), 23)
            for ln in lines:
                self.assertIn("does not depend on any axioms", ln)


if __name__ == "__main__":
    unittest.main()
