# SPDX-License-Identifier: MIT
"""Unit tests for SHA-256-pinned CakeML live CI bootstrap and KURAL-3 hygiene."""
from __future__ import annotations

import ast
import hashlib
import io
import json
import tarfile
import tempfile
import unittest
from pathlib import Path

from tools import proofgate_cakeml_live_ci as ci_mod

REPO_ROOT = Path(__file__).resolve().parents[1]


class TestCakeMlLiveCiHarness(unittest.TestCase):
    def test_pins_manifest_and_kural3_zero_chr36(self) -> None:
        pins = json.loads((REPO_ROOT / "tools/cakeml_pins.json").read_text(encoding="utf-8"))
        self.assertEqual(len(pins["upstream_commit"]), 40)
        self.assertEqual(len(pins["archive_sha256"]), 64)
        for name in ("Makefile", "basis_ffi.c", "cake_lsr.S", "cake_lpr.S"):
            self.assertEqual(len(pins["source_sha256"][name]), 64)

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

    def test_safe_extract_rejects_archive_tamper_and_source_mismatch(self) -> None:
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w:gz") as tf:
            data = b"int main(void) { return 0; }\n"
            ti = tarfile.TarInfo("cake_lpr-commit/basis_ffi.c")
            ti.size = len(data)
            tf.addfile(ti, io.BytesIO(data))
        arch_bytes = buf.getvalue()
        arch_sha = hashlib.sha256(arch_bytes).hexdigest()

        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            bad_pins = {
                "archive_sha256": "0" * 64,
                "source_sha256": {"basis_ffi.c": hashlib.sha256(data).hexdigest()},
            }
            with self.assertRaises(ValueError):
                ci_mod.safe_extract_pinned_sources(arch_bytes, bad_pins, d)

            bad_src_pins = {
                "archive_sha256": arch_sha,
                "source_sha256": {"basis_ffi.c": "f" * 64},
            }
            with self.assertRaises(ValueError):
                ci_mod.safe_extract_pinned_sources(arch_bytes, bad_src_pins, d)


if __name__ == "__main__":
    unittest.main()
