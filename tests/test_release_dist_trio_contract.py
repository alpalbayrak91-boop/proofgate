# SPDX-License-Identifier: MIT
"""Regression gate enforcing the wheel + sdist + SHA256SUMS.txt release trio contract."""

from __future__ import annotations

import hashlib
import importlib.util
import os
import subprocess
import sys
import tarfile
import tempfile
import unittest
import zipfile
from pathlib import Path

import proofgate

REPO_ROOT = Path(__file__).resolve().parents[1]


def verify_release_dist_trio(dist_dir: Path, version: str) -> dict[str, object]:
    """Verify wheel, sdist (.tar.gz), and SHA256SUMS.txt all exist and match."""
    errors: list[str] = []
    expected_wheel = f"proofgate-{version}-py3-none-any.whl"
    expected_sdist = f"proofgate-{version}.tar.gz"
    sums_path = dist_dir / "SHA256SUMS.txt"
    wheel_path = dist_dir / expected_wheel
    sdist_path = dist_dir / expected_sdist

    for name, path in (
        ("WHEEL", wheel_path),
        ("SDIST", sdist_path),
        ("SHA256SUMS", sums_path),
    ):
        if not path.is_file():
            errors.append(f"MISSING_{name}:{path.name}")

    if errors:
        return {"ok": False, "errors": errors}

    entries: dict[str, str] = {}
    for raw_line in sums_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) != 2:
            errors.append(f"MALFORMED_SUMS_LINE:{line}")
            continue
        digest, fname = parts
        entries[fname] = digest

    for artifact in (wheel_path, sdist_path):
        actual = hashlib.sha256(artifact.read_bytes()).hexdigest()
        if artifact.name not in entries:
            errors.append(f"SUMS_MISSING_ENTRY:{artifact.name}")
        elif entries[artifact.name] != actual:
            errors.append(f"SUMS_DIGEST_MISMATCH:{artifact.name}")

    return {
        "ok": len(errors) == 0,
        "errors": errors,
        "artifacts": [expected_wheel, expected_sdist, "SHA256SUMS.txt"],
    }


class TestReleaseDistTrioContract(unittest.TestCase):
    def test_01_live_build_produces_valid_wheel_sdist_and_sums_trio(self) -> None:
        version = proofgate.__version__
        has_setuptools = importlib.util.find_spec("setuptools") is not None and importlib.util.find_spec("setuptools.build_meta") is not None
        has_build = importlib.util.find_spec("build") is not None
        if not has_setuptools and not has_build:
            self.skipTest("Neither setuptools.build_meta nor build is installed in this Python runtime")

        with tempfile.TemporaryDirectory() as td:
            dist_dir = Path(td)
            if has_setuptools:
                import setuptools.build_meta as bm

                cwd_before = Path.cwd()
                try:
                    os.chdir(REPO_ROOT)
                    wheel_name = bm.build_wheel(str(dist_dir))
                    sdist_name = bm.build_sdist(str(dist_dir))
                finally:
                    os.chdir(cwd_before)
            else:
                proc = subprocess.run(
                    [sys.executable, "-m", "build", "--outdir", str(dist_dir), str(REPO_ROOT)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, f"python -m build failed: {proc.stderr}")
                wheel_name = f"proofgate-{version}-py3-none-any.whl"
                sdist_name = f"proofgate-{version}.tar.gz"

            self.assertEqual(wheel_name, f"proofgate-{version}-py3-none-any.whl")
            self.assertEqual(sdist_name, f"proofgate-{version}.tar.gz")

            wheel_path = dist_dir / wheel_name
            sdist_path = dist_dir / sdist_name
            with zipfile.ZipFile(wheel_path) as zf:
                self.assertIn("proofgate/__init__.py", zf.namelist())
            with tarfile.open(sdist_path, "r:gz") as tf:
                names = tf.getnames()
                self.assertIn(f"proofgate-{version}/pyproject.toml", names)
                self.assertIn(f"proofgate-{version}/proofgate/__init__.py", names)

            sums_lines = [
                f"{hashlib.sha256(art.read_bytes()).hexdigest()}  {art.name}"
                for art in (wheel_path, sdist_path)
            ]
            (dist_dir / "SHA256SUMS.txt").write_text("\n".join(sums_lines) + "\n", encoding="utf-8")

            res = verify_release_dist_trio(dist_dir, version)
            self.assertTrue(res["ok"], f"Expected valid dist trio, got: {res}")

    def test_02_missing_sdist_or_missing_sums_entry_fails_closed(self) -> None:
        version = proofgate.__version__
        with tempfile.TemporaryDirectory() as td:
            dist_dir = Path(td)
            wheel_path = dist_dir / f"proofgate-{version}-py3-none-any.whl"
            wheel_path.write_bytes(b"fake-wheel")
            digest = hashlib.sha256(b"fake-wheel").hexdigest()
            (dist_dir / "SHA256SUMS.txt").write_text(f"{digest}  {wheel_path.name}\n", encoding="utf-8")

            res_missing = verify_release_dist_trio(dist_dir, version)
            self.assertFalse(res_missing["ok"])
            self.assertTrue(any("MISSING_SDIST" in str(e) for e in res_missing["errors"]))

            sdist_path = dist_dir / f"proofgate-{version}.tar.gz"
            sdist_path.write_bytes(b"fake-sdist")
            res_uncovered = verify_release_dist_trio(dist_dir, version)
            self.assertFalse(res_uncovered["ok"])
            self.assertTrue(any("SUMS_MISSING_ENTRY" in str(e) for e in res_uncovered["errors"]))


if __name__ == "__main__":
    unittest.main()
