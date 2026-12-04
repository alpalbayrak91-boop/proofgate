# SPDX-License-Identifier: MIT
"""Zero-dependency unit tests for ProofGate G98 GIVO-Compose AST Placebo & Provenance Gate."""
from __future__ import annotations

import hashlib
import json
import pathlib
import unittest

from proofgate.g98_givo_provenance_placebo_gate import (
    PROVENANCE_OK_CODE,
    PROVENANCE_SUSPECT_CODE,
    cluster_structural_remediation_hunks,
    detect_dead_provenance_placebos,
    export_g98_sarif_v210,
    insert_spdx_header_pep263_safe,
    verify_input_provenance_envelope,
    verify_pep263_and_spdx_head,
)


class TestG98GivoProvenancePlaceboGate(unittest.TestCase):
    def test_01_dead_placebo_flagged_and_wired_symbol_passes(self) -> None:
        dead_code = 'x = 1\nPROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"\n'
        findings = detect_dead_provenance_placebos(dead_code, "sample_dead.py")
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0]["rule_id"], "PG-GIVO-01")
        self.assertEqual(findings[0]["symbol"], "PROVENANCE_SUSPECT_CODE")

        live_code = (
            'PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"\n'
            'def check(flag: bool) -> str:\n'
            '    return "OK" if flag else PROVENANCE_SUSPECT_CODE\n'
        )
        self.assertEqual(detect_dead_provenance_placebos(live_code, "sample_live.py"), [])

    def test_02_all_5_pr67_modules_now_pass_zero_dead_placebos(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        pr67_modules = (
            "proofgate/g46_v47_hardened_guardaware_schurvendi_gate.py",
            "proofgate/g72_specguard_exact_vas2_lev.py",
            "proofgate/konu4_redteam_vendi_auditor.py",
            "proofgate/live_v241_specguard_unified_asgi_router.py",
            "proofgate/live_v270_bartleby_specguard_unified_router.py",
        )
        for rel in pr67_modules:
            src = (repo_root / rel).read_text(encoding="utf-8")
            self.assertEqual(detect_dead_provenance_placebos(src, rel), [], msg=rel)

    def test_03_provenance_envelope_blocks_hash_and_root_mismatch(self) -> None:
        payload = b'{"gate":"g98"}'
        good_sha = hashlib.sha256(payload).hexdigest()
        ok = verify_input_provenance_envelope(payload, good_sha, "/repo/a", "/repo/a")
        self.assertEqual(ok.status, PROVENANCE_OK_CODE)
        self.assertTrue(ok.should_mutate)

        bad_hash = verify_input_provenance_envelope(payload, "0" * 64, "/repo/a", "/repo/a")
        self.assertEqual(bad_hash.status, PROVENANCE_SUSPECT_CODE)
        self.assertFalse(bad_hash.should_mutate)

        bad_root = verify_input_provenance_envelope(payload, good_sha, "/repo/a", "/repo/b")
        self.assertEqual(bad_root.status, PROVENANCE_SUSPECT_CODE)
        self.assertFalse(bad_root.should_mutate)

    def test_04_pep263_cookie_and_sarif_hygiene(self) -> None:
        lines = ["#!/usr/bin/env python3\n", "# -*- coding: utf-8 -*-\n", "v = 42\n"]
        patched = insert_spdx_header_pep263_safe(lines)
        head_info = verify_pep263_and_spdx_head("".join(patched))
        self.assertTrue(head_info["has_spdx"])
        self.assertTrue(head_info["pep263_valid"])
        self.assertEqual(head_info["spdx_line"], 3)

        clustered = cluster_structural_remediation_hunks([
            ("a.py", "--- a/a.py\n+++ b/a.py\n@@ -1,0 +1,1 @@\n+# SPDX-License-Identifier: MIT"),
            ("b.py", "--- a/b.py\n+++ b/b.py\n@@ -1,0 +1,1 @@\n+# SPDX-License-Identifier: MIT"),
        ])
        self.assertEqual(clustered["cluster_count"], 1)
        self.assertEqual(clustered["reduction_pct"], 50.0)

        sarif = export_g98_sarif_v210([{"rule_id": "PG-GIVO-01", "file": "x.py", "line": 3, "message": "cost 5 USD"}])
        raw = json.dumps(sarif)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertNotIn(chr(36), raw)


if __name__ == "__main__":
    unittest.main()
