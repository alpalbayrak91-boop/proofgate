# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit tests for scripts/git_worktree_clean_pr.sh (fail-closed clean PR worktree helper)."""

from __future__ import annotations

import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT_PATH = REPO_ROOT / "scripts" / "git_worktree_clean_pr.sh"


def _run(cmd: list[str], cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            text=True,
            capture_output=True,
            check=False,
        )
    except PermissionError:
        if cmd and Path(cmd[0]) == SCRIPT_PATH and (SCRIPT_PATH.stat().st_mode & 0o111):
            return subprocess.run(
                ["bash", "--noprofile", "--norc", *cmd],
                cwd=str(cwd) if cwd else None,
                env={k: v for k, v in os.environ.items() if k not in ("BASH_ENV", "ENV")},
                text=True,
                capture_output=True,
                check=False,
            )
        raise


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class TestGitWorktreeCleanPR(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp_root = Path(tempfile.mkdtemp(prefix="pg_wt_clean_pr_test_"))
        self.repo = self.tmp_root / "src_repo"
        self.repo.mkdir()

        # Initialize a clean git repository on branch main
        res = _run(["git", "init", "-b", "main"], cwd=self.repo)
        self.assertEqual(res.returncode, 0, res.stderr)
        _run(["git", "config", "user.name", "ProofGate Test"], cwd=self.repo)
        _run(["git", "config", "user.email", "test@alplab.local"], cwd=self.repo)

        (self.repo / "pkg").mkdir()
        (self.repo / "tests").mkdir()
        (self.repo / "pkg" / "gate.py").write_text("VERSION = '1.0'\n", encoding="utf-8")
        (self.repo / "pkg" / "other.py").write_text("OTHER = 1\n", encoding="utf-8")
        res = _run(["git", "add", "."], cwd=self.repo)
        self.assertEqual(res.returncode, 0, res.stderr)
        res = _run(["git", "commit", "-m", "init"], cwd=self.repo)
        self.assertEqual(res.returncode, 0, res.stderr)
        self.base_commit = _run(["git", "rev-parse", "HEAD"], cwd=self.repo).stdout.strip()

        # Dirty the source working tree with both selected and unselected changes
        (self.repo / "pkg" / "gate.py").write_text("VERSION = '2.3'\n", encoding="utf-8")
        (self.repo / "tests" / "test_gate.py").write_text("assert True\n", encoding="utf-8")
        (self.repo / "pkg" / "other.py").write_text("OTHER = 999\n", encoding="utf-8")
        (self.repo / "dirty_untracked.txt").write_text("do not copy\n", encoding="utf-8")

        self.initial_status = _run(["git", "status", "--short", "-uall"], cwd=self.repo).stdout

    def tearDown(self) -> None:
        shutil.rmtree(self.tmp_root, ignore_errors=True)

    def test_spdx_header_and_executable(self) -> None:
        self.assertTrue(SCRIPT_PATH.is_file(), f"Missing script: {SCRIPT_PATH}")
        self.assertTrue(os.access(SCRIPT_PATH, os.X_OK) or bool(SCRIPT_PATH.stat().st_mode & 0o111), "Script must be executable")
        head = SCRIPT_PATH.read_text(encoding="utf-8").splitlines()[:15]
        self.assertEqual(head[0], "#!/usr/bin/env bash")
        self.assertTrue(any("SPDX-FileCopyrightText:" in line for line in head))
        self.assertTrue(any("SPDX-License-Identifier: MIT" in line for line in head))
        self.assertIn("set -euo pipefail", "\n".join(head))

    def test_help_exits_zero(self) -> None:
        res = _run([str(SCRIPT_PATH), "--help"])
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("Usage: git_worktree_clean_pr.sh", res.stdout)

    def test_dry_run_validates_without_mutating_repo(self) -> None:
        wt_path = self.tmp_root / "wt_dry"
        res = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--base", self.base_commit,
            "--branch", "feat/dry-run-check",
            "--worktree", str(wt_path),
            "--file", "pkg/gate.py",
            "--file", "tests/test_gate.py",
            "--dry-run",
        ])
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("MODE=dry-run", res.stdout)
        self.assertIn("STATUS=VALIDATED", res.stdout)
        self.assertIn(f"BASE_COMMIT={self.base_commit}", res.stdout)
        self.assertIn(f"FILE_SHA256={_sha256(self.repo / 'pkg' / 'gate.py')} pkg/gate.py", res.stdout)
        self.assertIn(f"FILE_SHA256={_sha256(self.repo / 'tests' / 'test_gate.py')} tests/test_gate.py", res.stdout)
        self.assertFalse(wt_path.exists())
        br = _run(["git", "branch", "--list", "feat/dry-run-check"], cwd=self.repo).stdout.strip()
        self.assertEqual(br, "")
        self.assertEqual(_run(["git", "status", "--short", "-uall"], cwd=self.repo).stdout, self.initial_status)

    def test_apply_copies_only_selected_files_and_preserves_dirty_source(self) -> None:
        wt_path = self.tmp_root / "wt_apply"
        res = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--base", self.base_commit,
            "--branch", "feat/apply-check",
            "--worktree", str(wt_path),
            "--file", "pkg/gate.py",
            "--file", "tests/test_gate.py",
            "--test-cmd", "test -f pkg/gate.py && test -f tests/test_gate.py",
        ])
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("MODE=apply", res.stdout)
        self.assertIn("STATUS=OK", res.stdout)
        self.assertTrue(wt_path.is_dir())

        # Selected files match byte-for-byte
        self.assertEqual(_sha256(wt_path / "pkg" / "gate.py"), _sha256(self.repo / "pkg" / "gate.py"))
        self.assertEqual(_sha256(wt_path / "tests" / "test_gate.py"), _sha256(self.repo / "tests" / "test_gate.py"))

        # Unselected dirty files were NOT copied
        self.assertEqual((wt_path / "pkg" / "other.py").read_text(encoding="utf-8"), "OTHER = 1\n")
        self.assertFalse((wt_path / "dirty_untracked.txt").exists())

        # Worktree status contains ONLY the two selected files
        wt_status = sorted(_run(["git", "status", "--short", "-uall"], cwd=wt_path).stdout.splitlines())
        self.assertEqual(wt_status, [" M pkg/gate.py", "?? tests/test_gate.py"])

        # Dirty source repo was NOT touched
        self.assertEqual(_run(["git", "status", "--short", "-uall"], cwd=self.repo).stdout, self.initial_status)
        self.assertEqual((self.repo / "dirty_untracked.txt").read_text(encoding="utf-8"), "do not copy\n")

    def test_fail_closed_missing_args_and_unknown_flag(self) -> None:
        wt_path = self.tmp_root / "wt_err"
        res_missing = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--branch", "feat/no-files",
            "--worktree", str(wt_path),
        ])
        self.assertEqual(res_missing.returncode, 2)

        res_unknown = _run([str(SCRIPT_PATH), "--unknown-flag"])
        self.assertEqual(res_unknown.returncode, 2)

    def test_fail_closed_invalid_base_and_branch_and_worktree(self) -> None:
        wt_path = self.tmp_root / "wt_bad"
        # Invalid base
        res_base = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--base", "nonexistent-ref-xyz",
            "--branch", "feat/ok",
            "--worktree", str(wt_path),
            "--file", "pkg/gate.py",
        ])
        self.assertEqual(res_base.returncode, 4)

        # Existing branch (main)
        res_br = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--base", self.base_commit,
            "--branch", "main",
            "--worktree", str(wt_path),
            "--file", "pkg/gate.py",
        ])
        self.assertEqual(res_br.returncode, 5)

        # Invalid branch syntax
        res_br_bad = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--base", self.base_commit,
            "--branch", "feat/bad..name",
            "--worktree", str(wt_path),
            "--file", "pkg/gate.py",
        ])
        self.assertEqual(res_br_bad.returncode, 5)

        # Worktree inside source repo
        res_wt_in = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--base", self.base_commit,
            "--branch", "feat/wt-inside",
            "--worktree", str(self.repo / "nested_wt"),
            "--file", "pkg/gate.py",
        ])
        self.assertEqual(res_wt_in.returncode, 6)

        # Pre-existing worktree path
        wt_path.mkdir()
        res_wt_exists = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--base", self.base_commit,
            "--branch", "feat/wt-exists",
            "--worktree", str(wt_path),
            "--file", "pkg/gate.py",
        ])
        self.assertEqual(res_wt_exists.returncode, 6)

    def test_fail_closed_file_path_hygiene(self) -> None:
        wt_path = self.tmp_root / "wt_path_err"
        # Create a symlink inside repo
        link_path = self.repo / "pkg" / "link.py"
        link_path.symlink_to(self.repo / "pkg" / "gate.py")

        bad_files = [
            "../outside.py",
            "/etc/passwd",
            ".git/config",
            "pkg/link.py",
            "pkg/does_not_exist.py",
        ]
        for bad in bad_files:
            res = _run([
                str(SCRIPT_PATH),
                "--repo", str(self.repo),
                "--base", self.base_commit,
                "--branch", "feat/bad-file",
                "--worktree", str(wt_path),
                "--file", bad,
            ])
            self.assertEqual(res.returncode, 7, f"Expected exit 7 for {bad}, got {res.returncode}: {res.stderr}")
            self.assertFalse(wt_path.exists())

        # Duplicate --file entry
        res_dup = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--base", self.base_commit,
            "--branch", "feat/dup-file",
            "--worktree", str(wt_path),
            "--file", "pkg/gate.py",
            "--file", "pkg/gate.py",
        ])
        self.assertEqual(res_dup.returncode, 7)

    def test_fail_closed_rollback_on_test_cmd_failure(self) -> None:
        wt_path = self.tmp_root / "wt_rollback"
        res = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--base", self.base_commit,
            "--branch", "feat/rollback-check",
            "--worktree", str(wt_path),
            "--file", "pkg/gate.py",
            "--test-cmd", "exit 42",
        ])
        self.assertEqual(res.returncode, 42)
        self.assertFalse(wt_path.exists(), "Worktree should be rolled back on --test-cmd failure")
        br = _run(["git", "branch", "--list", "feat/rollback-check"], cwd=self.repo).stdout.strip()
        self.assertEqual(br, "", "Branch should be deleted on rollback")
        self.assertEqual(_run(["git", "status", "--short", "-uall"], cwd=self.repo).stdout, self.initial_status)

    def test_keep_on_fail_preserves_worktree(self) -> None:
        wt_path = self.tmp_root / "wt_keep"
        res = _run([
            str(SCRIPT_PATH),
            "--repo", str(self.repo),
            "--base", self.base_commit,
            "--branch", "feat/keep-check",
            "--worktree", str(wt_path),
            "--file", "pkg/gate.py",
            "--test-cmd", "exit 13",
            "--keep-on-fail",
        ])
        self.assertEqual(res.returncode, 13)
        self.assertTrue(wt_path.is_dir(), "Worktree should be preserved with --keep-on-fail")
        br = _run(["git", "branch", "--list", "feat/keep-check"], cwd=self.repo).stdout.strip()
        self.assertIn("feat/keep-check", br)


if __name__ == "__main__":
    unittest.main()
