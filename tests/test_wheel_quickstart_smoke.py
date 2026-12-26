# SPDX-License-Identifier: MIT
"""Contract tests for README .cnf.gz + .blrat.xz quickstart and out-of-tree wheel/sdist install."""

from __future__ import annotations

import ast
import importlib.util
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SMOKE_TOOL_PATH = REPO_ROOT / "tools" / "proofgate_wheel_quickstart_smoke_ci.py"
WORKFLOW_PATH = REPO_ROOT / ".github" / "workflows" / "proofgate_wheel_quickstart_ci.yml"
README_PATH = REPO_ROOT / "README.md"


def _load_smoke_module():
    spec = importlib.util.spec_from_file_location("proofgate_wheel_quickstart_smoke_ci", SMOKE_TOOL_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load {SMOKE_TOOL_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestWheelQuickstartSmokeContract(unittest.TestCase):
    def test_01_zero_chr36_zero_assert_and_action_input_consistency(self) -> None:
        for path in (README_PATH, SMOKE_TOOL_PATH, WORKFLOW_PATH, Path(__file__).resolve()):
            self.assertTrue(path.is_file(), f"Missing expected file: {path}")
            raw = path.read_bytes()
            self.assertEqual(raw.count(36), 0, f"KURAL-3 chr(36) violation in {path.name}")
            if path.suffix == ".py":
                tree = ast.parse(raw.decode("utf-8"), filename=str(path))
                assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(assert_nodes, [], f"Forbidden ast.Assert in {path.name}")

        mod = _load_smoke_module()
        readme_text = README_PATH.read_text(encoding="utf-8")
        blocks = mod.extract_readme_quickstart_blocks(readme_text)
        self.assertEqual(set(blocks.keys()), {"fixtures", "verify", "reject"})
        self.assertEqual(len(blocks["fixtures"]), 1)
        self.assertEqual(len(blocks["verify"]), 2)
        self.assertEqual(len(blocks["reject"]), 2)
        self.assertIn("mode: check-lrat", readme_text)
        self.assertIn("proof_path", readme_text)
        self.assertIn("cnf_sha256", readme_text)
        self.assertIn("proof_sha256", readme_text)

    def test_02_out_of_tree_wheel_and_sdist_readme_quickstart_e2e(self) -> None:
        if importlib.util.find_spec("setuptools") is None or importlib.util.find_spec("setuptools.build_meta") is None:
            self.skipTest("setuptools.build_meta is not installed in this Python runtime")
        mod = _load_smoke_module()
        import tempfile
        import setuptools.build_meta as bm
        import os

        with tempfile.TemporaryDirectory(prefix="pg_ut_whl_") as td:
            dist_dir = Path(td)
            cwd_before = Path.cwd()
            try:
                os.chdir(REPO_ROOT)
                wheel_name = bm.build_wheel(str(dist_dir))
            finally:
                os.chdir(cwd_before)
            sub = mod._install_and_verify_artifact(
                dist_dir / wheel_name,
                is_sdist=False,
                readme_path=README_PATH,
                repo_root=REPO_ROOT,
            )
            self.assertTrue(sub["ok"])
            self.assertEqual(sub["verified_verdict"], "VERIFIED")
            self.assertEqual(sub["corrupt_exit_code"], 2)
            self.assertIn("LRAT_RUP_NO_CONFLICT", sub["corrupt_reason"])
            self.assertEqual(sub["pin_mismatch_exit_code"], 2)
            self.assertIn("PROOF_SHA256_PIN_MISMATCH", sub["pin_mismatch_reason"])


if __name__ == "__main__":
    unittest.main()
