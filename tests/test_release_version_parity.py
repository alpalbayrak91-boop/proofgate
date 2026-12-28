# SPDX-License-Identifier: MIT
"""Unit and isolated-wheel tests for scripts/verify_release_version_parity.py."""
from __future__ import annotations

import importlib.util
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
SCRIPT_PATH = REPO_ROOT / "scripts" / "verify_release_version_parity.py"


def _load_gate_module():
    spec = importlib.util.spec_from_file_location("verify_release_version_parity", SCRIPT_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load {SCRIPT_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


GATE = _load_gate_module()


def _make_minimal_repo(root: pathlib.Path, version: str = "2.14.5") -> None:
    (root / "proofgate").mkdir(parents=True, exist_ok=True)
    (root / "docs").mkdir(parents=True, exist_ok=True)
    (root / "proofgate" / "__init__.py").write_text(f'__version__ = "{version}"\n', encoding="utf-8")
    (root / "pyproject.toml").write_text(
        f'[project]\nname = "proofgate"\nversion = "{version}"\n', encoding="utf-8"
    )
    (root / "CITATION.cff").write_text(
        f'cff-version: 1.2.0\ntitle: "ProofGate v{version}: Test"\nversion: "{version}"\n'
        f'identifiers:\n  - type: url\n    value: "https://github.com/alpalbayrak91-boop/proofgate/releases/tag/v{version}"\n',
        encoding="utf-8",
    )
    (root / ".zenodo.json").write_text(
        json.dumps({"title": f"ProofGate v{version}: Test", "version": version}, indent=2),
        encoding="utf-8",
    )
    (root / "docs" / "index.html").write_text(
        f"<h1>ProofGate v{version} Omni-Gate</h1>\n", encoding="utf-8"
    )
    (root / "llms.txt").write_text(
        f"- Version: {version} (Release: https://github.com/alpalbayrak91-boop/proofgate/releases/tag/v{version})\n",
        encoding="utf-8",
    )

    (root / "README.md").write_text(
        f"# ProofGate v{version} — Suite\n\n`ProofGate` (`v{version}`)\n",
        encoding="utf-8",
    )


class TestReleaseVersionParityGate(unittest.TestCase):
    def test_01_repo_metadata_parity_passes(self) -> None:
        res = GATE.verify_repo_version_parity(REPO_ROOT, env={})
        self.assertTrue(res["ok"], f"Repo parity failed: {res}")
        self.assertEqual(res["canonical_version"], "2.14.5")
        self.assertEqual(res["sources"]["init_py"], "2.14.5")
        self.assertEqual(res["sources"]["pyproject_toml"], "2.14.5")
        self.assertEqual(res["sources"]["citation_cff"], "2.14.5")
        self.assertEqual(res["sources"]["zenodo_json"], "2.14.5")

    def test_02_matching_tag_passes(self) -> None:
        res = GATE.verify_repo_version_parity(REPO_ROOT, expected_tag="v2.14.5", env={})
        self.assertTrue(res["ok"], f"Matching tag should pass: {res}")
        self.assertEqual(res["tag_version"], "2.14.5")

    def test_03_mismatched_tag_fails_closed(self) -> None:
        res = GATE.verify_repo_version_parity(REPO_ROOT, expected_tag="v2.11.1", env={})
        self.assertFalse(res["ok"])
        self.assertTrue(
            any("TAG_VERSION_MISMATCH" in e for e in res["errors"]),
            f"Expected TAG_VERSION_MISMATCH, got {res['errors']}",
        )

    def test_04_github_env_tag_mismatch_fails_closed(self) -> None:
        env = {"GITHUB_REF_TYPE": "tag", "GITHUB_REF_NAME": "v2.12.1"}
        res = GATE.verify_repo_version_parity(REPO_ROOT, env=env)
        self.assertFalse(res["ok"])
        self.assertEqual(res["effective_tag"], "v2.12.1")
        self.assertTrue(any("TAG_VERSION_MISMATCH" in e for e in res["errors"]))

    def test_05_stale_metadata_file_fails_closed(self) -> None:
        cases = [
            ("pyproject.toml", "2.14.5", "2.10.1", "PYPROJECT_MISMATCH"),
            ("CITATION.cff", 'version: "2.14.5"', 'version: "2.10.1"', "CITATION_VERSION_MISMATCH"),
            (".zenodo.json", '"version": "2.14.5"', '"version": "2.10.1"', "ZENODO_VERSION_MISMATCH"),
            ("docs/index.html", "v2.14.5", "v2.10.1", "DOCS_INDEX_VERSION_MISMATCH"),
            ("llms.txt", "Version: 2.14.5", "Version: 2.10.1", "LLMS_TXT_VERSION_MISMATCH"),
            ("README.md", "# ProofGate v2.14.5", "# ProofGate v2.10.1", "README_TITLE_VERSION_MISMATCH"),
            ("README.md", "`ProofGate` (`v2.14.5`)", "`ProofGate` (`v2.10.1`)", "README_INTRO_VERSION_MISMATCH"),
        ]
        for rel, old, new, expected_code in cases:
            with self.subTest(file=rel):
                with tempfile.TemporaryDirectory(prefix="pg_stale_meta_") as tmp:
                    root = pathlib.Path(tmp)
                    _make_minimal_repo(root, version="2.14.5")
                    target = root / rel
                    target.write_text(target.read_text(encoding="utf-8").replace(old, new), encoding="utf-8")
                    res = GATE.verify_repo_version_parity(root, expected_tag="v2.14.5", env={})
                    self.assertFalse(res["ok"], f"Expected failure when {rel} is stale")
                    self.assertTrue(
                        any(expected_code in e for e in res["errors"]),
                        f"Expected {expected_code} in {res['errors']}",
                    )

    def test_06_cli_check_wheel_pip_show_and_version_parity(self) -> None:
        if importlib.util.find_spec("ensurepip") is None:
            self.skipTest(
                "ensurepip module is unavailable in this Python environment; "
                "cannot create isolated venv with pip for --check-wheel"
            )
        proc = subprocess.run(
            [
                sys.executable,
                str(SCRIPT_PATH),
                "--repo-root",
                str(REPO_ROOT),
                "--tag",
                "v2.14.5",
                "--check-wheel",
                "--format",
                "json",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"Gate CLI failed: stdout={proc.stdout} stderr={proc.stderr}")
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["ok"])
        wp = payload["wheel_parity"]
        self.assertIsNotNone(wp)
        self.assertTrue(wp["ok"])
        self.assertEqual(wp["importlib_metadata_version"], "2.14.5")
        self.assertEqual(wp["pip_show_version"], "2.14.5")
        self.assertEqual(wp["cli_version_output"], "proofgate 2.14.5")
        self.assertTrue(str(wp["wheel_name"]).startswith("proofgate-2.14.5-"))

    def test_07_negative_regression_missing_ensurepip_records_explicit_skip_without_hiding_failures(
        self,
    ) -> None:
        real_find_spec = importlib.util.find_spec

        def _fake_find_spec(name: str, *args, **kwargs):
            if name == "ensurepip":
                return None
            return real_find_spec(name, *args, **kwargs)

        with mock.patch.object(importlib.util, "find_spec", side_effect=_fake_find_spec):
            suite_06 = unittest.TestSuite(
                [TestReleaseVersionParityGate("test_06_cli_check_wheel_pip_show_and_version_parity")]
            )
            res_06 = unittest.TestResult()
            suite_06.run(res_06)
            self.assertEqual(res_06.testsRun, 1)
            self.assertEqual(len(res_06.failures), 0)
            self.assertEqual(len(res_06.errors), 0)
            self.assertEqual(len(res_06.skipped), 1, "Missing ensurepip must record an explicit skip, never silent pass")
            self.assertIn("ensurepip", res_06.skipped[0][1])

            suite_meta = unittest.TestSuite(
                [
                    TestReleaseVersionParityGate("test_01_repo_metadata_parity_passes"),
                    TestReleaseVersionParityGate("test_02_matching_tag_passes"),
                    TestReleaseVersionParityGate("test_03_mismatched_tag_fails_closed"),
                    TestReleaseVersionParityGate("test_04_github_env_tag_mismatch_fails_closed"),
                    TestReleaseVersionParityGate("test_05_stale_metadata_file_fails_closed"),
                ]
            )
            res_meta = unittest.TestResult()
            suite_meta.run(res_meta)
            self.assertEqual(res_meta.testsRun, 5)
            self.assertEqual(len(res_meta.skipped), 0, "Metadata parity tests must never be skipped when ensurepip is absent")
            self.assertTrue(res_meta.wasSuccessful())


if __name__ == "__main__":
    unittest.main()
