# SPDX-License-Identifier: MIT
"""End-to-end CLI regression tests for ProofGate G77 v2.0.0 engine & cli.py wiring:
RFC 8259 strict JSON (duplicate keys & NaN/Infinity rejection) and threshold flag forwarding."""
from __future__ import annotations

import ast
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

from proofgate.g77_engine_v2 import build_g77_selftest_bundle

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def _run_cli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-m", "proofgate.cli", *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )


class TestG77V2CliE2ERegression(unittest.TestCase):
    def test_e1_duplicate_key_json_smuggling_rejected_fail_closed(self) -> None:
        base = build_g77_selftest_bundle()
        raw_dup = '{"lean_source": "theorem bad : False := sorry", ' + json.dumps(base)[1:]
        with tempfile.TemporaryDirectory(prefix="pg_g77_e1_") as td:
            f = pathlib.Path(td) / "dupkey.json"
            f.write_text(raw_dup, encoding="utf-8")
            res = _run_cli("check-g77-v2", str(f))
            self.assertEqual(res.returncode, 2)
            payload = json.loads(res.stdout)
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertIn("REJECT_G77_INVALID_JSON", payload.get("violations", []))

    def test_e2_non_rfc8259_nan_and_infinity_rejected_fail_closed(self) -> None:
        base = build_g77_selftest_bundle()
        base_json = json.dumps(base)
        for bad_const in ("NaN", "Infinity", "-Infinity"):
            raw_bad = base_json[:-1] + f', "unused_meta": {bad_const}}}'
            with tempfile.TemporaryDirectory(prefix="pg_g77_e2_") as td:
                f = pathlib.Path(td) / f"bad_{bad_const}.json"
                f.write_text(raw_bad, encoding="utf-8")
                res = _run_cli("check-g77-v2", str(f))
                self.assertEqual(res.returncode, 2, msg=f"{bad_const} was not rejected with rc=2: {res.stdout}")
                payload = json.loads(res.stdout)
                self.assertEqual(payload["verdict"], "REJECT")
                self.assertIn("REJECT_G77_INVALID_JSON", payload.get("violations", []))

    def test_e3_cli_dyadic_threshold_forwarded_and_clamped(self) -> None:
        base = build_g77_selftest_bundle()
        with tempfile.TemporaryDirectory(prefix="pg_g77_e3_") as td:
            f = pathlib.Path(td) / "ok.json"
            f.write_text(json.dumps(base), encoding="utf-8")
            res_downgrade = _run_cli("check-g77-v2", str(f), "--dyadic-threshold", "0.99")
            self.assertEqual(res_downgrade.returncode, 1, msg=res_downgrade.stderr)
            payload = json.loads(res_downgrade.stdout)
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertIn("PG77-VENDI-POLICY-DOWNGRADE", payload.get("violations", []))

            res_valid = _run_cli("check-g77-v2", str(f), "--dyadic-threshold", "0.85")
            self.assertEqual(res_valid.returncode, 0, msg=res_valid.stderr)
            payload_ok = json.loads(res_valid.stdout)
            self.assertEqual(payload_ok["verdict"], "ACCEPT")

    def test_e4_cli_vs2_threshold_forwarded_and_clamped(self) -> None:
        base = build_g77_selftest_bundle()
        with tempfile.TemporaryDirectory(prefix="pg_g77_e4_") as td:
            f = pathlib.Path(td) / "ok.json"
            f.write_text(json.dumps(base), encoding="utf-8")
            res_downgrade = _run_cli("check-g77-v2", str(f), "--vs2-threshold", "0.5")
            self.assertEqual(res_downgrade.returncode, 1, msg=res_downgrade.stderr)
            payload = json.loads(res_downgrade.stdout)
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertIn("PG77-VENDI-POLICY-DOWNGRADE", payload.get("violations", []))

            res_valid = _run_cli("check-g77-v2", str(f), "--vs2-threshold", "3.0")
            self.assertEqual(res_valid.returncode, 0, msg=res_valid.stderr)
            payload_ok = json.loads(res_valid.stdout)
            self.assertEqual(payload_ok["verdict"], "ACCEPT")

    def test_e5_clean_selftest_and_sarif_zero_chr36(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_g77_e5_") as td:
            sarif_p = pathlib.Path(td) / "g77.sarif"
            res = _run_cli("check-g77-v2", "--self-test", "--sarif-out", str(sarif_p))
            self.assertEqual(res.returncode, 0, msg=res.stderr)
            payload = json.loads(res.stdout)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["gate_bps"], 65400)
            sarif_txt = sarif_p.read_text(encoding="utf-8")
            self.assertEqual(sarif_txt.count(chr(36)), 0)
            sarif_obj = json.loads(sarif_txt)
            self.assertEqual(sarif_obj["version"], "2.1.0")

    def test_static_kural3_spdx_and_zero_raw_assert(self) -> None:
        txt = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"))
        self.assertEqual(txt.count(chr(36)), 0)
        raw_asserts = sum(1 for n in ast.walk(ast.parse(txt)) if isinstance(n, ast.Assert))
        self.assertEqual(raw_asserts, 0)


if __name__ == "__main__":
    unittest.main()
