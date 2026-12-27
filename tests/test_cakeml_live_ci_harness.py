# SPDX-License-Identifier: MIT
"""Unit tests for SHA-256-pinned CakeML live CI bootstrap, K1-K5 hardening, and KURAL-3 hygiene."""
from __future__ import annotations

import ast
import hashlib
import io
import json
import os
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from tools import proofgate_cakeml_live_ci as ci_mod

REPO_ROOT = Path(__file__).resolve().parents[1]


def _make_tar_gz(entries):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        for item in entries:
            name, payload = item[0], item[1]
            kind = item[2] if len(item) > 2 else "file"
            ti = tarfile.TarInfo(name)
            if kind == "symlink":
                ti.type = tarfile.SYMTYPE
                ti.linkname = payload.decode("utf-8")
                tf.addfile(ti)
            else:
                ti.size = len(payload)
                tf.addfile(ti, io.BytesIO(payload))
    return buf.getvalue()


class TestCakeMlLiveCiHarness(unittest.TestCase):
    def test_pins_manifest_all_arches_and_kural3_zero_chr36(self) -> None:
        pins = json.loads((REPO_ROOT / "tools/cakeml_pins.json").read_text(encoding="utf-8"))
        self.assertEqual(len(pins["upstream_commit"]), 40)
        self.assertEqual(len(pins["archive_sha256"]), 64)
        for name in (
            "Makefile",
            "basis_ffi.c",
            "cake_lsr.S",
            "cake_lpr.S",
            "cake_lsr_arm8.S",
            "cake_lpr_arm8.S",
        ):
            self.assertEqual(len(pins["source_sha256"][name]), 64)
        self.assertLessEqual(float(pins["rss_budgets"]["max_python_peak_rss_mib"]), 64.0)

        for rel in (
            "tools/cakeml_pins.json",
            "tools/proofgate_cakeml_live_ci.py",
            "tests/test_cakeml_live_ci_harness.py",
            ".github/workflows/proofgate_lrat_cakeml_live_ci.yml",
        ):
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, f"KURAL-3 chr(36) in {rel}")
            if rel.endswith(".py"):
                tree = ast.parse(raw.decode("utf-8"), filename=rel)
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(asserts, [], f"Forbidden ast.Assert in {rel}: {asserts}")

    def test_workflow_k5_hardening_invariants(self) -> None:
        wf = (REPO_ROOT / ".github/workflows/proofgate_lrat_cakeml_live_ci.yml").read_text(encoding="utf-8")
        self.assertIn("timeout-minutes: 15", wf)
        self.assertIn("-W error::ResourceWarning", wf)
        self.assertIn("if-no-files-found: ignore", wf)
        self.assertIn("retention-days: 14", wf)
        self.assertIn("KURAL-3 FAIL:", wf)

    def test_safe_extract_happy_path_and_tamper_rejection(self) -> None:
        data = b"int main(void) { return 0; }\n"
        arch_bytes = _make_tar_gz([("cake_lpr-commit/basis_ffi.c", data)])
        arch_sha = hashlib.sha256(arch_bytes).hexdigest()
        src_sha = hashlib.sha256(data).hexdigest()

        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            ok_pins = {"archive_sha256": arch_sha, "source_sha256": {"basis_ffi.c": src_sha}}
            out = ci_mod.safe_extract_pinned_sources(arch_bytes, ok_pins, d / "ok")
            self.assertEqual(out["basis_ffi.c"].read_bytes(), data)

            bad_pins = {"archive_sha256": "0" * 64, "source_sha256": {"basis_ffi.c": src_sha}}
            with self.assertRaises(ValueError):
                ci_mod.safe_extract_pinned_sources(arch_bytes, bad_pins, d / "bad_arch")

            bad_src = {"archive_sha256": arch_sha, "source_sha256": {"basis_ffi.c": "f" * 64}}
            with self.assertRaises(ValueError):
                ci_mod.safe_extract_pinned_sources(arch_bytes, bad_src, d / "bad_src")

            missing_src = {
                "archive_sha256": arch_sha,
                "source_sha256": {"basis_ffi.c": src_sha, "Makefile": src_sha},
            }
            with self.assertRaises(ValueError):
                ci_mod.safe_extract_pinned_sources(arch_bytes, missing_src, d / "missing")

    def test_safe_extract_rejects_traversal_symlink_duplicate_and_dest_symlink(self) -> None:
        data = b"int main(void) { return 0; }\n"
        src_sha = hashlib.sha256(data).hexdigest()

        t_arch = _make_tar_gz([("../../evil/Makefile", b"x"), ("cake_lpr-c/basis_ffi.c", data)])
        t_pins = {"archive_sha256": hashlib.sha256(t_arch).hexdigest(), "source_sha256": {"basis_ffi.c": src_sha}}
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaises(ValueError):
                ci_mod.safe_extract_pinned_sources(t_arch, t_pins, Path(td) / "t")

        s_arch = _make_tar_gz([("cake_lpr-c/basis_ffi.c", b"/etc/passwd", "symlink")])
        s_pins = {"archive_sha256": hashlib.sha256(s_arch).hexdigest(), "source_sha256": {"basis_ffi.c": src_sha}}
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaises(ValueError):
                ci_mod.safe_extract_pinned_sources(s_arch, s_pins, Path(td) / "s")

        d_arch = _make_tar_gz([("d1/basis_ffi.c", data), ("d2/basis_ffi.c", data)])
        d_pins = {"archive_sha256": hashlib.sha256(d_arch).hexdigest(), "source_sha256": {"basis_ffi.c": src_sha}}
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaises(ValueError):
                ci_mod.safe_extract_pinned_sources(d_arch, d_pins, Path(td) / "dup")

        ok_arch = _make_tar_gz([("cake_lpr-c/basis_ffi.c", data)])
        ok_pins = {"archive_sha256": hashlib.sha256(ok_arch).hexdigest(), "source_sha256": {"basis_ffi.c": src_sha}}
        with tempfile.TemporaryDirectory() as td:
            victim = Path(td) / "victim.txt"
            victim.write_text("SAFE", encoding="utf-8")
            dest = Path(td) / "dest"
            dest.mkdir()
            (dest / "basis_ffi.c").symlink_to(victim)
            with self.assertRaises(OSError):
                ci_mod.safe_extract_pinned_sources(ok_arch, ok_pins, dest)
            self.assertEqual(victim.read_text(encoding="utf-8"), "SAFE")

    def test_bootstrap_rejects_disallowed_url_scheme_and_summary_pairs_3a_3b(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad_pins = Path(td) / "pins.json"
            bad_pins.write_text(
                json.dumps({"archive_url": "file:///etc/passwd", "archive_sha256": "0" * 64, "source_sha256": {}}),
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                ci_mod.bootstrap_cakeml_binaries(Path(td) / "bin", pins_path=bad_pins)

            summary_f = Path(td) / "summary.md"
            rep = {
                "upstream_commit": "2f20b1486c7c22d9e78417c6e956004b3f0bf1f2",
                "cake_lsr_sha256": "a" * 64,
                "cake_lpr_sha256": "b" * 64,
                "over_64mib_stream": {
                    "decompressed_blrat_mib": 66.335,
                    "decompressed_blrat_bytes": 69557538,
                    "add_steps": 17203,
                    "verify_elapsed_ms": 10.0,
                    "python_rss_delta_mib": 1.0,
                    "python_peak_rss_mib": 30.0,
                    "cake_lsr_peak_rss_mib": 512.0,
                },
                "fail_closed_matrix": {
                    "raw_cake_lsr_rc_on_no_empty_clause": 0,
                    "gate_3a_no_empty_reason": "LRAT_NO_EMPTY_CLAUSE_DERIVED",
                    "gate_3b_bad_rup_lsr_reason": "BACKEND_STDERR_NONEMPTY:lsr",
                    "gate_3b_bad_rup_lpr_reason": "BACKEND_STDERR_NONEMPTY:lpr",
                    "gate_3c_m03_reason": "BINARY_LRAT_TRUNCATED_HINTS",
                },
            }
            with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary_f)}):
                ci_mod._write_step_summary(rep)
            txt = summary_f.read_text(encoding="utf-8")
            self.assertIn("3a raw CakeML `rc=0` -> `LRAT_NO_EMPTY_CLAUSE_DERIVED`", txt)
            self.assertIn("3b bad RUP -> `BACKEND_STDERR_NONEMPTY:lsr` / `BACKEND_STDERR_NONEMPTY:lpr`", txt)


if __name__ == "__main__":
    unittest.main()
