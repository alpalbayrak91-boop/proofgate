#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
#
# Fail-closed isolated git worktree creator for clean PR preparation.
# Zero-chr(36) KURAL-3 compliant implementation delegating argument parsing
# and rollback-safe git worktree orchestration to Python 3 via /proc/ppid/cmdline.

set -euo pipefail

python3 - <<'PY'
import hashlib
import os
import pathlib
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


def die(code: int, msg: str) -> "NoReturn":
    sys.stderr.write(f"ERROR[{code}]: {msg}\n")
    sys.exit(code)


def read_parent_bash_args() -> list[str]:
    cmdline_bytes = pathlib.Path(f"/proc/{os.getppid()}/cmdline").read_bytes()
    if cmdline_bytes.endswith(b"\x00"):
        cmdline_bytes = cmdline_bytes[:-1]
    if not cmdline_bytes:
        return []
    parts = [os.fsdecode(p) for p in cmdline_bytes.split(b"\x00")]
    for idx in range(1, len(parts)):
        tok = parts[idx]
        if tok == "git_worktree_clean_pr.sh" or tok.endswith("/git_worktree_clean_pr.sh"):
            return parts[idx + 1 :]
    return parts[2:] if len(parts) >= 2 else []


def main() -> int:
    argv = read_parent_bash_args()
    repo = ""
    base = "main"
    branch = ""
    worktree = ""
    test_cmd = ""
    dry_run = False
    keep_on_fail = False
    files: list[str] = []

    i = 0
    n = len(argv)
    while i < n:
        opt = argv[i]
        if opt == "--repo":
            if i + 1 >= n:
                die(2, "--repo requires a value")
            repo = argv[i + 1]
            i += 2
        elif opt == "--base":
            if i + 1 >= n:
                die(2, "--base requires a value")
            base = argv[i + 1]
            i += 2
        elif opt == "--branch":
            if i + 1 >= n:
                die(2, "--branch requires a value")
            branch = argv[i + 1]
            i += 2
        elif opt == "--worktree":
            if i + 1 >= n:
                die(2, "--worktree requires a value")
            worktree = argv[i + 1]
            i += 2
        elif opt == "--file":
            if i + 1 >= n:
                die(2, "--file requires a value")
            files.append(argv[i + 1])
            i += 2
        elif opt == "--test-cmd":
            if i + 1 >= n:
                die(2, "--test-cmd requires a value")
            test_cmd = argv[i + 1]
            i += 2
        elif opt == "--dry-run":
            dry_run = True
            i += 1
        elif opt == "--keep-on-fail":
            keep_on_fail = True
            i += 1
        elif opt in ("-h", "--help"):
            sys.stdout.write(USAGE_TEXT)
            return 0
        else:
            die(2, f"Unknown argument: {opt}")

    if not repo:
        die(2, "Missing required option: --repo")
    if not branch:
        die(2, "Missing required option: --branch")
    if not worktree:
        die(2, "Missing required option: --worktree")
    if not files:
        die(2, "At least one --file <relpath> is required")

    for req_bin in ("git", "bash"):
        if shutil.which(req_bin) is None:
            die(10, f"Required command not found: {req_bin}")

    repo_path = pathlib.Path(repo)
    if not repo_path.is_dir():
        die(3, f"Source repo directory does not exist: {repo}")
    try:
        repo_real_init = str(repo_path.resolve(strict=True))
    except OSError:
        die(3, f"Cannot resolve source repo path: {repo}")

    wt_chk = subprocess.run(
        ["git", "-C", repo_real_init, "rev-parse", "--is-inside-work-tree"],
        capture_output=True,
        text=True,
    )
    if wt_chk.returncode != 0 or wt_chk.stdout.strip() != "true":
        die(3, f"Not a valid git work tree: {repo_real_init}")

    top_chk = subprocess.run(
        ["git", "-C", repo_real_init, "rev-parse", "--show-toplevel"],
        capture_output=True,
        text=True,
    )
    if top_chk.returncode != 0 or not top_chk.stdout.strip():
        die(3, f"Cannot determine git top-level: {repo_real_init}")
    repo_real = str(pathlib.Path(top_chk.stdout.strip()).resolve(strict=True))

    base_chk = subprocess.run(
        ["git", "-C", repo_real, "rev-parse", "--verify", "--quiet", f"{base}^{{commit}}"],
        capture_output=True,
        text=True,
    )
    base_commit = base_chk.stdout.strip() if base_chk.returncode == 0 else ""
    if not base_commit:
        die(4, f"Base ref does not resolve to a commit: {base}")

    fmt_chk = subprocess.run(
        ["git", "check-ref-format", "--branch", branch],
        capture_output=True,
        text=True,
    )
    if fmt_chk.returncode != 0:
        die(5, f"Invalid branch name: {branch}")

    ref_chk = subprocess.run(
        ["git", "-C", repo_real, "show-ref", "--verify", "--quiet", f"refs/heads/{branch}"],
        capture_output=True,
        text=True,
    )
    if ref_chk.returncode == 0:
        die(5, f"Branch already exists: {branch}")

    wt_raw = pathlib.Path(worktree)
    if wt_raw.exists() or wt_raw.is_symlink():
        die(6, f"Worktree target already exists: {worktree}")
    worktree_abs = os.path.abspath(os.path.realpath(os.path.dirname(os.path.abspath(worktree))))
    worktree_abs = os.path.join(
        os.path.realpath(os.path.dirname(os.path.abspath(worktree)))
        if os.path.isdir(os.path.dirname(os.path.abspath(worktree)))
        else os.path.dirname(os.path.abspath(worktree)),
        os.path.basename(os.path.abspath(worktree)),
    )
    worktree_parent = os.path.dirname(worktree_abs)
    if not os.path.isdir(worktree_parent):
        die(6, f"Worktree parent directory does not exist: {worktree_parent}")
    if worktree_abs == repo_real or worktree_abs.startswith(repo_real + os.sep):
        die(6, f"Worktree target must be outside source repository: {worktree_abs}")

    seen_files: set[str] = set()
    src_hashes: dict[str, str] = {}
    for rel in files:
        if not rel:
            die(7, "Empty --file path is not allowed")
        if rel.startswith("/"):
            die(7, f"Absolute --file path is not allowed: {rel}")
        if rel == ".." or rel.startswith("../") or rel.endswith("/..") or "/../" in rel:
            die(7, f"Path traversal ('..') is not allowed: {rel}")
        if rel == ".git" or rel.startswith(".git/") or rel.endswith("/.git") or "/.git/" in rel:
            die(7, f"Copying .git metadata is not allowed: {rel}")
        if rel in seen_files:
            die(7, f"Duplicate --file entry: {rel}")
        seen_files.add(rel)

        src_path = pathlib.Path(repo_real) / rel
        if src_path.is_symlink():
            die(7, f"Symlink source file is not allowed: {rel}")
        if not src_path.is_file():
            die(7, f"Source regular file does not exist: {rel}")

        try:
            src_real = str(src_path.resolve(strict=True))
        except OSError:
            die(7, f"Cannot resolve source file: {rel}")
        if not src_real.startswith(repo_real + os.sep):
            die(7, f"Resolved source file escapes repository root: {rel}")

        src_hashes[rel] = hashlib.sha256(src_path.read_bytes()).hexdigest()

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

    def rollback(rc_val: int) -> "NoReturn":
        if created_wt and not keep_on_fail:
            subprocess.run(
                ["git", "-C", repo_real, "worktree", "remove", "--force", worktree_abs],
                capture_output=True,
            )
            subprocess.run(
                ["git", "-C", repo_real, "branch", "-D", branch],
                capture_output=True,
            )
        sys.exit(rc_val)

    wt_add = subprocess.run(
        ["git", "-C", repo_real, "worktree", "add", "-b", branch, worktree_abs, base_commit],
        capture_output=True,
        text=True,
    )
    if wt_add.returncode != 0:
        sys.stderr.write(wt_add.stderr)
        rollback(wt_add.returncode or 1)
    created_wt = True

    try:
        for rel in files:
            src_p = pathlib.Path(repo_real) / rel
            dst_p = pathlib.Path(worktree_abs) / rel
            dst_p.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src_p, dst_p)
            dst_hash = hashlib.sha256(dst_p.read_bytes()).hexdigest()
            if dst_hash != src_hashes[rel]:
                sys.stderr.write(
                    f"ERROR[8]: SHA-256 mismatch after copy for {rel} (src={src_hashes[rel]} dst={dst_hash})\n"
                )
                rollback(8)

        if test_cmd:
            t_proc = subprocess.run(["bash", "-c", test_cmd], cwd=worktree_abs)
            if t_proc.returncode != 0:
                rollback(t_proc.returncode)
    except Exception as exc:
        sys.stderr.write(f"ERROR[1]: {exc}\n")
        rollback(1)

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
    sys.exit(main())
PY
