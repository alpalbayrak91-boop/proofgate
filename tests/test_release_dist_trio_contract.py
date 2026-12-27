# SPDX-License-Identifier: MIT
"""Regression gate enforcing the wheel + sdist + SHA256SUMS.txt release trio contract."""

from __future__ import annotations

import hashlib
import importlib.util
import os
import shutil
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


def _build_wheel_and_sdist_cleanly(dist_dir: Path) -> tuple[str, str]:
    import setuptools.build_meta as bm

    cwd_before = Path.cwd()
    pre_build_exists = (REPO_ROOT / "build").exists()
    pre_egg_exists = (REPO_ROOT / "proofgate.egg-info").exists()
    try:
        os.chdir(REPO_ROOT)
        wheel_name = bm.build_wheel(str(dist_dir))
        sdist_name = bm.build_sdist(str(dist_dir))
        return wheel_name, sdist_name
    finally:
        os.chdir(cwd_before)
        if not pre_build_exists and (REPO_ROOT / "build").exists():
            shutil.rmtree(REPO_ROOT / "build", ignore_errors=True)
        if not pre_egg_exists and (REPO_ROOT / "proofgate.egg-info").exists():
            shutil.rmtree(REPO_ROOT / "proofgate.egg-info", ignore_errors=True)


class TestReleaseDistTrioContract(unittest.TestCase):
    def _require_pep639_build_backend(self) -> None:
        if importlib.util.find_spec("setuptools") is None or importlib.util.find_spec("setuptools.build_meta") is None:
            self.skipTest("setuptools.build_meta is not installed in this Python runtime")
        import setuptools

        st_major_str = str(getattr(setuptools, "__version__", "0")).split(".", 1)[0]
        st_major = int(st_major_str) if st_major_str.isdigit() else 0
        if st_major < 77 or importlib.util.find_spec("packaging.licenses") is None:
            self.skipTest(
                "PEP 639 in-process non-isolated build requires setuptools>=77 and packaging>=24.2"
            )

    def test_01_live_build_produces_valid_wheel_sdist_and_sums_trio(self) -> None:
        version = proofgate.__version__
        self._require_pep639_build_backend()

        with tempfile.TemporaryDirectory() as td:
            dist_dir = Path(td)
            wheel_name, sdist_name = _build_wheel_and_sdist_cleanly(dist_dir)

            self.assertEqual(wheel_name, f"proofgate-{version}-py3-none-any.whl")
            self.assertEqual(sdist_name, f"proofgate-{version}.tar.gz")

            wheel_path = dist_dir / wheel_name
            sdist_path = dist_dir / sdist_name
            with zipfile.ZipFile(wheel_path) as zf:
                names_whl = zf.namelist()
                self.assertIn("proofgate/__init__.py", names_whl)
                meta_names = [n for n in names_whl if n.endswith(".dist-info/METADATA")]
                self.assertEqual(len(meta_names), 1)
                wheel_metadata = zf.read(meta_names[0]).decode("utf-8")
                self.assertIn("License-Expression: MIT", wheel_metadata)
                self.assertIn("License-File: LICENSE", wheel_metadata)
                self.assertNotIn("Classifier: License ::", wheel_metadata)
                self.assertTrue(
                    any(n.endswith(".dist-info/licenses/LICENSE") for n in names_whl),
                    f"Expected bundled LICENSE under .dist-info/licenses/, got: {names_whl}",
                )
            with tarfile.open(sdist_path, "r:gz") as tf:
                names = tf.getnames()
                self.assertIn(f"proofgate-{version}/pyproject.toml", names)
                self.assertIn(f"proofgate-{version}/LICENSE", names)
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

    def test_03_wheel_and_sdist_pip_install_metadata_and_cli_smoke(self) -> None:
        version = proofgate.__version__
        self._require_pep639_build_backend()
        pip_probe = subprocess.run(
            [sys.executable, "-m", "pip", "--version"],
            capture_output=True,
            text=True,
            check=False,
        )
        if pip_probe.returncode != 0:
            self.skipTest("pip is not installed in this Python runtime")

        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            dist_dir = base / "dist"
            dist_dir.mkdir(parents=True, exist_ok=True)
            wheel_name, sdist_name = _build_wheel_and_sdist_cleanly(dist_dir)
            artifacts = {
                "wheel": dist_dir / wheel_name,
                "sdist": dist_dir / sdist_name,
            }
            for kind, artifact_path in artifacts.items():
                with self.subTest(kind=kind):
                    target_dir = base / f"target_{kind}"
                    proc = subprocess.run(
                        [
                            sys.executable,
                            "-m",
                            "pip",
                            "install",
                            "--quiet",
                            "--no-cache-dir",
                            "--no-deps",
                            "--no-index",
                            "--no-build-isolation",
                            "--target",
                            str(target_dir),
                            str(artifact_path),
                        ],
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    self.assertEqual(
                        proc.returncode,
                        0,
                        f"{kind} pip install failed: stdout={proc.stdout} stderr={proc.stderr}",
                    )
                    dist_infos = list(target_dir.glob(f"proofgate-{version}.dist-info"))
                    self.assertEqual(len(dist_infos), 1)
                    meta_text = (dist_infos[0] / "METADATA").read_text(encoding="utf-8")
                    self.assertIn(f"Version: {version}", meta_text)
                    self.assertIn("License-Expression: MIT", meta_text)
                    self.assertNotIn("Classifier: License ::", meta_text)
                    ep_text = (dist_infos[0] / "entry_points.txt").read_text(encoding="utf-8")
                    for ep_name in ("proofgate", "proofgate-demo", "proofgate-goose-mcp", "proofgate-mcp"):
                        self.assertIn(ep_name, ep_text)

                    env = dict(os.environ)
                    env["PYTHONPATH"] = str(target_dir)
                    cli_proc = subprocess.run(
                        [sys.executable, "-O", "-W", "error", "-m", "proofgate.cli", "--version"],
                        cwd=str(base),
                        env=env,
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    self.assertEqual(cli_proc.returncode, 0, cli_proc.stderr)
                    self.assertEqual(cli_proc.stdout.strip(), f"proofgate {version}")

    def test_04_negative_regression_legacy_license_table_and_classifier_fail_under_warnings_as_errors(
        self,
    ) -> None:
        self._require_pep639_build_backend()
        version = proofgate.__version__
        build_snippet = (
            "import setuptools.build_meta as bm, sys\n"
            "bm.build_wheel(sys.argv[1])\n"
        )
        legacy_table_toml = (
            '[build-system]\nrequires = ["setuptools>=77", "packaging>=24.2"]\n'
            'build-backend = "setuptools.build_meta"\n\n'
            '[project]\nname = "proofgate"\n'
            f'version = "{version}"\n'
            'license = { text = "MIT" }\n'
            'requires-python = ">=3.10"\n'
        )
        conflicting_classifier_toml = (
            '[build-system]\nrequires = ["setuptools>=77", "packaging>=24.2"]\n'
            'build-backend = "setuptools.build_meta"\n\n'
            '[project]\nname = "proofgate"\n'
            f'version = "{version}"\n'
            'license = "MIT"\n'
            'license-files = ["LICENSE"]\n'
            'classifiers = ["License :: OSI Approved :: MIT License"]\n'
            'requires-python = ">=3.10"\n'
        )
        clean_pep639_toml = (
            '[build-system]\nrequires = ["setuptools>=77", "packaging>=24.2"]\n'
            'build-backend = "setuptools.build_meta"\n\n'
            '[project]\nname = "proofgate"\n'
            f'version = "{version}"\n'
            'license = "MIT"\n'
            'license-files = ["LICENSE"]\n'
            'classifiers = ["Programming Language :: Python :: 3"]\n'
            'requires-python = ">=3.10"\n'
        )
        for label, toml_body, expect_zero in (
            ("legacy_license_table", legacy_table_toml, False),
            ("conflicting_license_classifier", conflicting_classifier_toml, False),
            ("clean_pep639", clean_pep639_toml, True),
        ):
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory(prefix=f"pg_e1_{label}_") as td:
                    pkg_root = Path(td) / "src"
                    out_dir = Path(td) / "out"
                    (pkg_root / "proofgate").mkdir(parents=True, exist_ok=True)
                    out_dir.mkdir(parents=True, exist_ok=True)
                    (pkg_root / "proofgate" / "__init__.py").write_text(
                        f'__version__ = "{version}"\n',
                        encoding="utf-8",
                    )
                    (pkg_root / "LICENSE").write_text("MIT License\n", encoding="utf-8")
                    (pkg_root / "pyproject.toml").write_text(toml_body, encoding="utf-8")

                    proc = subprocess.run(
                        [
                            sys.executable,
                            "-O",
                            "-W",
                            "error",
                            "-c",
                            build_snippet,
                            str(out_dir),
                        ],
                        cwd=str(pkg_root),
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    if expect_zero:
                        self.assertEqual(proc.returncode, 0, proc.stderr)
                    else:
                        self.assertNotEqual(
                            proc.returncode,
                            0,
                            f"Expected non-zero failure for {label}, but wheel built without error",
                        )


if __name__ == "__main__":
    unittest.main()
