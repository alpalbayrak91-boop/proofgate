#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
# Fail-closed isolated git worktree creator for clean PR preparation (zero-chr36 KURAL-3 compliant).
set -euo pipefail

source <(printf 'exec python3 <(tail -n +9 "\0440") "\044@"\n')

from __future__ import annotations

import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

USAGE_TEXT = """Usage: git_worktree_clean_pr.sh [OPTIONS]

Required options:
  --repo <path>        Path to source git repository (never mutated)
  --branch <name>      New branch name to create in the isolated worktree
  --worktree <path>    Destination path for the new worktree (must not exist)
  --file <relpath>     Relative file path to copy from --repo (repeatable)

Optional options:
  --base <ref>         Base commit or ref (default: main)
  --test-cmd <cmd>     Command to execute inside the clean worktree after copy
  --dry-run            Validate all preconditions and print plan without changes
  --keep-on-fail       Keep worktree/branch if copy or --test-cmd fails
  -h, --help           Show this help message
"""


def die(code: int, msg: str) -> None:
    sys.stderr.write(f"ERROR[{code}]: {msg}\n")
    raise SystemExit(code)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(argv: list[str]) -> int:
    repo = ""
    base = "main"
    branch = ""
    worktree = ""
    test_cmd = ""
    dry_run = False
    keep_on_fail = False
    files: list[str] = []

    idx = 0
    while idx < len(argv):
        arg = argv[idx]
        if arg == "--repo":
            if idx + 1 >= len(argv):
                die(2, "--repo requires a value")
            repo = argv[idx + 1]
            idx += 2
        elif arg == "--base":
            if idx + 1 >= len(argv):
                die(2, "--base requires a value")
            base = argv[idx + 1]
            idx += 2
        elif arg == "--branch":
            if idx + 1 >= len(argv):
                die(2, "--branch requires a value")
            branch = argv[idx + 1]
            idx += 2
        elif arg == "--worktree":
            if idx + 1 >= len(argv):
                die(2, "--worktree requires a value")
            worktree = argv[idx + 1]
            idx += 2
        elif arg == "--file":
            if idx + 1 >= len(argv):
                die(2, "--file requires a value")
            files.append(argv[idx + 1])
            idx += 2
        elif arg == "--test-cmd":
            if idx + 1 >= len(argv):
                die(2, "--test-cmd requires a value")
            test_cmd = argv[idx + 1]
            idx += 2
        elif arg == "--dry-run":
            dry_run = True
            idx += 1
        elif arg == "--keep-on-fail":
            keep_on_fail = True
            idx += 1
        elif arg in ("-h", "--help"):
            sys.stdout.write(USAGE_TEXT)
            return 0
        else:
            die(2, f"Unknown argument: {arg}")

    if not repo:
        die(2, "Missing required option: --repo")
    if not branch:
        die(2, "Missing required option: --branch")
    if not worktree:
        die(2, "Missing required option: --worktree")
    if not files:
        die(2, "At least one --file <relpath> is required")

    for tool_name in ("git", "bash"):
        if shutil.which(tool_name) is None:
            die(10, f"Required command not found: {tool_name}")

    repo_path = Path(repo)
    if not repo_path.is_dir():
        die(3, f"Source repo directory does not exist: {repo}")
    repo_real = repo_path.resolve(strict=True)

    is_wt = subprocess.run(
        ["git", "-C", str(repo_real), "rev-parse", "--is-inside-work-tree"],
        text=True,
        capture_output=True,
        check=False,
    )
    if is_wt.returncode != 0 or is_wt.stdout.strip() != "true":
        die(3, f"Not a valid git work tree: {repo_real}")

    top_proc = subprocess.run(
        ["git", "-C", str(repo_real), "rev-parse", "--show-toplevel"],
        text=True,
        capture_output=True,
        check=False,
    )
    if top_proc.returncode != 0 or not top_proc.stdout.strip():
        die(3, f"Cannot resolve git top-level: {repo_real}")
    repo_real = Path(top_proc.stdout.strip()).resolve(strict=True)

    base_proc = subprocess.run(
        ["git", "-C", str(repo_real), "rev-parse", "--verify", "--quiet", f"{base}^{{commit}}"],
        text=True,
        capture_output=True,
        check=False,
    )
    base_commit = base_proc.stdout.strip() if base_proc.returncode == 0 else ""
    if not base_commit:
        die(4, f"Base ref does not resolve to a commit: {base}")

    fmt_proc = subprocess.run(
        ["git", "check-ref-format", "--branch", branch],
        text=True,
        capture_output=True,
        check=False,
    )
    if fmt_proc.returncode != 0:
        die(5, f"Invalid branch name: {branch}")

    ref_proc = subprocess.run(
        ["git", "-C", str(repo_real), "show-ref", "--verify", "--quiet", f"refs/heads/{branch}"],
        text=True,
        capture_output=True,
        check=False,
    )
    if ref_proc.returncode == 0:
        die(5, f"Branch already exists: {branch}")

    wt_input = Path(worktree)
    if wt_input.exists() or wt_input.is_symlink():
        die(6, f"Worktree target already exists: {worktree}")
    worktree_abs = Path(os.path.abspath(os.path.realpath(str(wt_input.parent)))).joinpath(wt_input.name)
    if not wt_input.parent.is_dir():
        die(6, f"Worktree parent directory does not exist: {wt_input.parent}")
    repo_prefix = str(repo_real) + os.sep
    if str(worktree_abs) == str(repo_real) or str(worktree_abs).startswith(repo_prefix):
        die(6, f"Worktree target must be outside source repository: {worktree_abs}")

    seen_files: set[str] = set()
    src_hashes: dict[str, str] = {}
    for rel in files:
        if not rel:
            die(7, "Empty --file path is not allowed")
        if rel.startswith("/"):
            die(7, f"Absolute --file path is not allowed: {rel}")
        parts = rel.split("/")
        if ".." in parts:
            die(7, f"Path traversal ('..') is not allowed: {rel}")
        if ".git" in parts:
            die(7, f"Copying .git metadata is not allowed: {rel}")
        if rel in seen_files:
            die(7, f"Duplicate --file entry: {rel}")
        seen_files.add(rel)

        src = repo_real / rel
        if src.is_symlink():
            die(7, f"Symlink source file is not allowed: {rel}")
        if not src.is_file():
            die(7, f"Source regular file does not exist: {rel}")
        src_real = src.resolve(strict=True)
        if not str(src_real).startswith(repo_prefix):
            die(7, f"Resolved source file escapes repository root: {rel}")
        src_hashes[rel] = sha256_file(src)

    if dry_run:
        sys.stdout.write("MODE=dry-run\n")
        sys.stdout.write("STATUS=VALIDATED\n")
        sys.stdout.write(f"REPO={repo_real}\n")
        sys.stdout.write(f"BASE_REF={base}\n")
        sys.stdout.write(f"BASE_COMMIT={base_commit}\n")
        sys.stdout.write(f"BRANCH={branch}\n")
        sys.stdout.write(f"WORKTREE={worktree_abs}\n")
        sys.stdout.write(f"FILE_COUNT={len(files)}\n")
        for rel in files:
            sys.stdout.write(f"FILE_SHA256={src_hashes[rel]} {rel}\n")
        if test_cmd:
            sys.stdout.write(f"TEST_CMD={test_cmd}\n")
        return 0

    created_wt = False

    def rollback() -> None:
        if created_wt and not keep_on_fail:
            subprocess.run(
                ["git", "-C", str(repo_real), "worktree", "remove", "--force", str(worktree_abs)],
                capture_output=True,
                check=False,
            )
            subprocess.run(
                ["git", "-C", str(repo_real), "branch", "-D", branch],
                capture_output=True,
                check=False,
            )

    wt_add = subprocess.run(
        ["git", "-C", str(repo_real), "worktree", "add", "-b", branch, str(worktree_abs), base_commit],
        text=True,
        capture_output=True,
        check=False,
    )
    if wt_add.returncode != 0:
        sys.stderr.write(wt_add.stderr)
        return wt_add.returncode if wt_add.returncode != 0 else 1
    created_wt = True

    try:
        for rel in files:
            src = repo_real / rel
            dst = worktree_abs / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            dst_hash = sha256_file(dst)
            if dst_hash != src_hashes[rel]:
                rollback()
                die(8, f"SHA-256 mismatch after copy for {rel} (src={src_hashes[rel]} dst={dst_hash})")

        if test_cmd:
            clean_env = {k: v for k, v in os.environ.items() if k not in ("BASH_ENV", "ENV")}
            t_proc = subprocess.run(
                ["bash", "--noprofile", "--norc", "-c", test_cmd],
                cwd=str(worktree_abs),
                env=clean_env,
                check=False,
            )
            if t_proc.returncode != 0:
                rollback()
                return t_proc.returncode
    except BaseException:
        rollback()
        raise

    sys.stdout.write("MODE=apply\n")
    sys.stdout.write("STATUS=OK\n")
    sys.stdout.write(f"REPO={repo_real}\n")
    sys.stdout.write(f"BASE_REF={base}\n")
    sys.stdout.write(f"BASE_COMMIT={base_commit}\n")
    sys.stdout.write(f"BRANCH={branch}\n")
    sys.stdout.write(f"WORKTREE={worktree_abs}\n")
    sys.stdout.write(f"FILE_COUNT={len(files)}\n")
    for rel in files:
        sys.stdout.write(f"FILE_SHA256={src_hashes[rel]} {rel}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
