#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit, PBT, Vendi/VAS_2, Lean 4.36.0 & Headless Chromium Playwright E2E tests for IS-AVEIRA8-A2FA0B."""

from __future__ import annotations

import copy
import json
import os
import pathlib
import shutil
import subprocess
import sys
import unittest

_HERE = pathlib.Path(__file__).resolve().parent
_ROOT = _HERE.parent if (_HERE.name == "tests") else _HERE
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

try:
    from proofgate.vaieg_v3_webcrypto_ci_gate import (  # type: ignore[import-not-found]
        ED25519_L,
        ED25519_P,
        ED25519_SMALL_ORDER_HEX,
        GOLDEN_BUNDLE_V31,
        audit_strict_csp3_html,
        build_vaieg_v31_16scenarios,
        compute_suite_vendi_vas_gap,
        export_vaieg_v31_sarif_v210,
        is_canonical_non_torsion_hex,
        is_strict_ed25519_sig_hex,
        naive_loo_vas2_from_gram,
        run_playwright_chromium_webcrypto_e2e,
        run_vaieg_v31_ci_audit,
        vaieg_v31_zero_call_6ring_gate_bps,
        verify_dual_time_bundle_v31,
    )
except ImportError:
    from tools.vaieg_v3_webcrypto_ci_gate import (  # type: ignore[import-not-found]
        ED25519_L,
        ED25519_P,
        ED25519_SMALL_ORDER_HEX,
        GOLDEN_BUNDLE_V31,
        audit_strict_csp3_html,
        build_vaieg_v31_16scenarios,
        compute_suite_vendi_vas_gap,
        export_vaieg_v31_sarif_v210,
        is_canonical_non_torsion_hex,
        is_strict_ed25519_sig_hex,
        naive_loo_vas2_from_gram,
        run_playwright_chromium_webcrypto_e2e,
        run_vaieg_v31_ci_audit,
        vaieg_v31_zero_call_6ring_gate_bps,
        verify_dual_time_bundle_v31,
    )


def _locate_showcase_html() -> pathlib.Path:
    for cand in (
        _ROOT / "docs" / "vaieg_dual_time_merkle_v3_vitrin_csp3.html",
        _ROOT / "vaieg_dual_time_merkle_v3_vitrin_csp3.html",
        pathlib.Path("/home/alp/agent-hub/projects/docs/vaieg_dual_time_merkle_v3_vitrin_csp3.html"),
    ):
        if cand.is_file():
            return cand
    return _ROOT / "docs" / "vaieg_dual_time_merkle_v3_vitrin_csp3.html"


def _locate_lean_file() -> pathlib.Path:
    for cand in (
        _ROOT / "formal" / "VaiegV31WebCryptoParityCiSoundness.lean",
        _ROOT / "VaiegV31WebCryptoParityCiSoundness.lean",
        pathlib.Path("/home/alp/agent-hub/projects/formal/VaiegV31WebCryptoParityCiSoundness.lean"),
    ):
        if cand.is_file():
            return cand
    return _ROOT / "formal" / "VaiegV31WebCryptoParityCiSoundness.lean"


class TestVaiegV31WebCryptoPlaywrightE2E(unittest.TestCase):
    def test_01_torsion_and_all_38_noncanonical_ed25519_encodings_rejected(self) -> None:
        for h in ED25519_SMALL_ORDER_HEX:
            self.assertFalse(is_canonical_non_torsion_hex(h), msg=h)
        rejected_noncanon = 0
        for offset in range(19):
            y = ED25519_P + offset
            for sign_bit in (0, 1 << 255):
                enc_hex = (y | sign_bit).to_bytes(32, "little").hex()
                self.assertFalse(is_canonical_non_torsion_hex(enc_hex), msg=enc_hex)
                rejected_noncanon += 1
        self.assertEqual(rejected_noncanon, 38)
        self.assertFalse(is_canonical_non_torsion_hex(GOLDEN_BUNDLE_V31["actor_pubkey_hex"].upper()))
        self.assertFalse(is_canonical_non_torsion_hex("zz" * 32))
        self.assertTrue(is_canonical_non_torsion_hex(GOLDEN_BUNDLE_V31["actor_pubkey_hex"]))

    def test_02_signature_r_torsion_and_s_ge_l_malleability_rejected(self) -> None:
        valid_sig = GOLDEN_BUNDLE_V31["envelope"]["signature_hex"]
        self.assertTrue(is_strict_ed25519_sig_hex(valid_sig))
        r_torsion_sig = ED25519_SMALL_ORDER_HEX[0] + valid_sig[64:]
        self.assertFalse(is_strict_ed25519_sig_hex(r_torsion_sig))
        s_orig = int.from_bytes(bytes.fromhex(valid_sig[64:]), "little")
        s_mall = (s_orig + ED25519_L).to_bytes(32, "little").hex()
        self.assertFalse(is_strict_ed25519_sig_hex(valid_sig[:64] + s_mall))

    def test_03_split_brain_canonical_payload_desync_rejected(self) -> None:
        d = copy.deepcopy(GOLDEN_BUNDLE_V31)
        d["envelope"]["canonical_payload_ascii"] = d["envelope"]["canonical_payload_ascii"].replace(
            '"proofgate_sorry_count":0', '"proofgate_sorry_count":1'
        )
        res = verify_dual_time_bundle_v31(d)
        self.assertEqual(res["karar"], "DENY")
        self.assertIn("VALIDITY_CANONICAL_PAYLOAD_DESYNC", res["kusurlar"])

    def test_04_strict_bool_is_not_int_schema_guard(self) -> None:
        d = copy.deepcopy(GOLDEN_BUNDLE_V31)
        d["envelope"]["proofgate_sorry_count"] = False
        res = verify_dual_time_bundle_v31(d)
        self.assertEqual(res["karar"], "DENY")
        self.assertEqual(res["kusurlar"], ["VALIDITY_SCHEMA_TYPE_VIOLATION"])

    def test_05_all_16_scenarios_python_verification_and_kural3(self) -> None:
        scenarios = build_vaieg_v31_16scenarios()
        self.assertEqual(len(scenarios), 16)
        r0 = verify_dual_time_bundle_v31(scenarios[0][2])
        self.assertEqual(r0["karar"], "ALLOW")
        self.assertEqual(r0["kusurlar"], [])
        for idx in range(1, 16):
            ri = verify_dual_time_bundle_v31(scenarios[idx][2])
            self.assertEqual(ri["karar"], "DENY", msg=f"scenario {idx}")
            self.assertGreater(len(ri["kusurlar"]), 0)
            self.assertNotIn(chr(36), json.dumps(ri))
        r2 = verify_dual_time_bundle_v31(scenarios[2][2])
        self.assertEqual(
            r2["kusurlar"],
            ["TRANSPARENCY_LOGGED_AFTER_STH", "TRANSPARENCY_INCLUSION_FAIL", "VALIDITY_BAD_ED25519_SIGNATURE"],
        )
        r7 = verify_dual_time_bundle_v31(scenarios[7][2])
        self.assertEqual(
            r7["kusurlar"],
            ["TRANSPARENCY_INCLUSION_FAIL", "VALIDITY_BAD_ED25519_SIGNATURE", "VALIDITY_PROOFGATE_SORRY_NONZERO"],
        )

    def test_06_strict_csp3_html_hash_lock_and_tamper_detection(self) -> None:
        html_path = _locate_showcase_html()
        if not html_path.is_file():
            self.skipTest("Showcase HTML not materialized in this test directory")
        html_txt = html_path.read_text(encoding="utf-8")
        audit_ok = audit_strict_csp3_html(html_txt)
        self.assertTrue(audit_ok["strict_csp3_ok"], msg=str(audit_ok))
        self.assertEqual(audit_ok["chr36_count"], 0)
        tampered = html_txt.replace("var ED_P =", "var ED_P = ")
        audit_bad = audit_strict_csp3_html(tampered)
        self.assertFalse(audit_bad["strict_csp3_ok"])
        self.assertIn("PG-VAIEG-004:SCRIPT_SHA256_MISMATCH", audit_bad["violations"])
        unsafe_html = html_txt.replace(f"'sha256-{audit_ok['script_sha256_b64']}'", "'unsafe-inline'")
        self.assertFalse(audit_strict_csp3_html(unsafe_html)["strict_csp3_ok"])

    def test_07_schur_psd_vendi_vs1_vs2_exact_loo_vas2_and_gap(self) -> None:
        scenarios = build_vaieg_v31_16scenarios()
        outcomes = []
        for idx, (_, dem, b) in enumerate(scenarios):
            r = verify_dual_time_bundle_v31(b)
            outcomes.append((idx, r["karar"], r["kusurlar"], dem))
        v8 = compute_suite_vendi_vas_gap(outcomes[:8])
        v16 = compute_suite_vendi_vas_gap(outcomes)
        self.assertTrue(v16["psd_valid"])
        self.assertGreaterEqual(v16["min_eigenvalue"], -1e-9)
        self.assertGreater(v16["vs1"], v8["vs1"])
        self.assertGreater(v16["vs2"], v8["vs2"])
        self.assertGreaterEqual(v16["vs1"], 10.0)
        self.assertGreaterEqual(v16["vs2"], 8.5)
        K = v16["gram_matrix"]
        naive = naive_loo_vas2_from_gram(K)
        full_s = sum(K[i][j] * K[i][j] for i in range(16) for j in range(16))
        full_vs2 = 256.0 / full_s
        row_sq = [sum(K[i][j] * K[i][j] for j in range(16)) for i in range(16)]
        fast = [full_vs2 - (225.0 / (full_s - 2.0 * row_sq[i] + 1.0)) for i in range(16)]
        max_err = max(abs(a - b) for a, b in zip(fast, naive))
        self.assertLess(max_err, 1e-12)

    def test_08_zero_call_6ring_cyclic_supermodular_gate(self) -> None:
        self.assertEqual(vaieg_v31_zero_call_6ring_gate_bps.__code__.co_names, ())
        self.assertEqual(vaieg_v31_zero_call_6ring_gate_bps(True, 80, 80, 80, 80, 80), -35000)
        self.assertEqual(vaieg_v31_zero_call_6ring_gate_bps(80.0, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(vaieg_v31_zero_call_6ring_gate_bps("80", 80, 80, 80, 80, 80), -31000)
        self.assertEqual(vaieg_v31_zero_call_6ring_gate_bps(59, 60, 60, 60, 60, 60), -28500)
        self.assertEqual(vaieg_v31_zero_call_6ring_gate_bps(60, 60, 60, 60, 60, 60), 6600)
        self.assertEqual(vaieg_v31_zero_call_6ring_gate_bps(100, 100, 100, 100, 100, 100), 69000)
        g00 = vaieg_v31_zero_call_6ring_gate_bps(72, 83, 65, 90, 77, 88)
        g10 = vaieg_v31_zero_call_6ring_gate_bps(73, 83, 65, 90, 77, 88)
        g01 = vaieg_v31_zero_call_6ring_gate_bps(72, 84, 65, 90, 77, 88)
        g11 = vaieg_v31_zero_call_6ring_gate_bps(73, 84, 65, 90, 77, 88)
        self.assertEqual(g11 - g10 - g01 + g00, 2)

    def test_09_sarif_v210_clean_and_adversarial_zero_chr36(self) -> None:
        html_path = _locate_showcase_html()
        rep = run_vaieg_v31_ci_audit(html_path if html_path.is_file() else None)
        self.assertEqual(rep["verdict"], "ACCEPT", msg=json.dumps(rep, indent=2))
        sarif = export_vaieg_v31_sarif_v210(rep)
        raw = json.dumps(sarif)
        self.assertNotIn(chr(36), raw)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"][0]["results"]), 0)

    def test_10_real_playwright_chromium_webcrypto_e2e_16_scenarios(self) -> None:
        require_pw = os.environ.get("PROOFGATE_REQUIRE_PLAYWRIGHT_E2E") == "1"
        html_path = _locate_showcase_html()
        if not html_path.is_file():
            if require_pw:
                self.fail(f"Missing showcase HTML: {html_path}")
            self.skipTest("Showcase HTML not materialized locally")
        try:
            import playwright  # noqa: F401 # type: ignore[import-not-found]
        except ImportError:
            if require_pw:
                self.fail("Playwright required by PROOFGATE_REQUIRE_PLAYWRIGHT_E2E=1")
            self.skipTest("Playwright not installed in bare stdlib environment")
        e2e = run_playwright_chromium_webcrypto_e2e(html_path)
        self.assertTrue(e2e["playwright_e2e_ok"], msg=json.dumps(e2e, indent=2))
        self.assertEqual(e2e["ui_buttons_clicked"], 16)
        self.assertTrue(e2e["original_8_scenarios_parity_ok"])
        self.assertTrue(e2e["all_16_scenarios_parity_ok"])
        self.assertEqual(e2e["webcrypto_unsupported_count"], 0)
        self.assertEqual(e2e["csp_violations"], [])
        self.assertTrue(e2e["boringssl_noncanon_probe"]["raw_webcrypto_accepts_noncanon_y_p_plus_1"])
        self.assertFalse(e2e["boringssl_noncanon_probe"]["v31_guard_accepts_noncanon_key"])

    def test_11_lean436_formal_soundness_replay(self) -> None:
        require_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1"
        lean_bin = shutil.which("lean") or (
            "/home/alp/.elan/bin/lean" if os.path.isfile("/home/alp/.elan/bin/lean") else None
        )
        lean_file = _locate_lean_file()
        if not lean_bin or not lean_file.is_file():
            if require_lean:
                self.fail(f"Lean toolchain or {lean_file} missing")
            self.skipTest("Lean 4 toolchain not present in local sandbox")
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_file)],
            capture_output=True,
            text=True,
            timeout=90,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stdout + "\n" + proc.stderr)
        self.assertNotIn("sorryAx", proc.stdout + proc.stderr)
        self.assertEqual(proc.stdout.count("depends on axioms:") + proc.stdout.count("does not depend on any axioms"), 22)


if __name__ == "__main__":
    unittest.main()
