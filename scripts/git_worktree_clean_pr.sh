#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
#
# Fail-closed isolated git worktree creator for clean PR preparation.
# Copies explicitly listed files from a (potentially dirty) source repository
# into a brand-new worktree rooted at a verified base commit, WITHOUT touching
# or mutating the source working tree.

set -euo pipefail
IFS=$'\n\t'

usage() {
  cat <<'USAGE'
Usage: git_worktree_clean_pr.sh [OPTIONS]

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
USAGE
}

die() {
  local code="$1"
  shift
  printf 'ERROR[%s]: %s\n' "$code" "$*" >&2
  exit "$code"
}

REPO=""
BASE="main"
BRANCH=""
WORKTREE=""
TEST_CMD=""
DRY_RUN=0
KEEP_ON_FAIL=0
declare -a FILES=()

while [[ $# -gt 0 ]]; do
  case "$1" in
    --repo)
      [[ $# -ge 2 ]] || die 2 "--repo requires a value"
      REPO="$2"
      shift 2
      ;;
    --base)
      [[ $# -ge 2 ]] || die 2 "--base requires a value"
      BASE="$2"
      shift 2
      ;;
    --branch)
      [[ $# -ge 2 ]] || die 2 "--branch requires a value"
      BRANCH="$2"
      shift 2
      ;;
    --worktree)
      [[ $# -ge 2 ]] || die 2 "--worktree requires a value"
      WORKTREE="$2"
      shift 2
      ;;
    --file)
      [[ $# -ge 2 ]] || die 2 "--file requires a value"
      FILES+=("$2")
      shift 2
      ;;
    --test-cmd)
      [[ $# -ge 2 ]] || die 2 "--test-cmd requires a value"
      TEST_CMD="$2"
      shift 2
      ;;
    --dry-run)
      DRY_RUN=1
      shift
      ;;
    --keep-on-fail)
      KEEP_ON_FAIL=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die 2 "Unknown argument: $1"
      ;;
  esac
done

# 1. Required argument checks (fail-closed)
[[ -n "$REPO" ]] || die 2 "Missing required option: --repo"
[[ -n "$BRANCH" ]] || die 2 "Missing required option: --branch"
[[ -n "$WORKTREE" ]] || die 2 "Missing required option: --worktree"
[[ ${#FILES[@]} -gt 0 ]] || die 2 "At least one --file <relpath> is required"

# 2. Required tooling check
for bin in git sha256sum cp mkdir realpath dirname awk; do
  command -v "$bin" >/dev/null 2>&1 || die 10 "Required command not found: $bin"
done

# 3. Validate source repository
[[ -d "$REPO" ]] || die 3 "Source repo directory does not exist: $REPO"
REPO_REAL="$(realpath -e "$REPO")" || die 3 "Cannot resolve source repo path: $REPO"
IS_WT="$(git -C "$REPO_REAL" rev-parse --is-inside-work-tree 2>/dev/null || true)"
[[ "$IS_WT" == "true" ]] || die 3 "Not a valid git work tree: $REPO_REAL"
REPO_TOP="$(git -C "$REPO_REAL" rev-parse --show-toplevel)"
REPO_REAL="$(realpath -e "$REPO_TOP")"

# 4. Validate base commit
BASE_COMMIT="$(git -C "$REPO_REAL" rev-parse --verify --quiet "${BASE}^{commit}" 2>/dev/null || true)"
[[ -n "$BASE_COMMIT" ]] || die 4 "Base ref does not resolve to a commit: $BASE"

# 5. Validate new branch name and non-existence
git check-ref-format --branch "$BRANCH" >/dev/null 2>&1 || die 5 "Invalid branch name: $BRANCH"
if git -C "$REPO_REAL" show-ref --verify --quiet "refs/heads/$BRANCH"; then
  die 5 "Branch already exists: $BRANCH"
fi

# 6. Validate destination worktree path
[[ ! -e "$WORKTREE" ]] || die 6 "Worktree target already exists: $WORKTREE"
WORKTREE_ABS="$(realpath -m "$WORKTREE")"
WORKTREE_PARENT="$(dirname "$WORKTREE_ABS")"
[[ -d "$WORKTREE_PARENT" ]] || die 6 "Worktree parent directory does not exist: $WORKTREE_PARENT"
if [[ "$WORKTREE_ABS" == "$REPO_REAL" || "$WORKTREE_ABS" == "$REPO_REAL/"* ]]; then
  die 6 "Worktree target must be outside source repository: $WORKTREE_ABS"
fi

# 7. Validate every requested file (fail-closed path hygiene + existence + SHA-256)
declare -A SEEN_FILES=()
declare -A SRC_HASHES=()
for rel in "${FILES[@]}"; do
  [[ -n "$rel" ]] || die 7 "Empty --file path is not allowed"
  [[ "$rel" != /* ]] || die 7 "Absolute --file path is not allowed: $rel"
  if [[ "$rel" == ".." || "$rel" == "../"* || "$rel" == *"/.." || "$rel" == *"/../"* ]]; then
    die 7 "Path traversal ('..') is not allowed: $rel"
  fi
  if [[ "$rel" == ".git" || "$rel" == ".git/"* || "$rel" == *"/.git" || "$rel" == *"/.git/"* ]]; then
    die 7 "Copying .git metadata is not allowed: $rel"
  fi
  if [[ -n "${SEEN_FILES[$rel]+x}" ]]; then
    die 7 "Duplicate --file entry: $rel"
  fi
  SEEN_FILES["$rel"]=1

  src="$REPO_REAL/$rel"
  [[ ! -L "$src" ]] || die 7 "Symlink source file is not allowed: $rel"
  [[ -f "$src" ]] || die 7 "Source regular file does not exist: $rel"

  src_real="$(realpath -e "$src")"
  if [[ "$src_real" != "$REPO_REAL/"* ]]; then
    die 7 "Resolved source file escapes repository root: $rel"
  fi

  hash_val="$(sha256sum "$src" | awk '{print $1}')"
  SRC_HASHES["$rel"]="$hash_val"
done

# 8. Dry-run mode exits cleanly after all fail-closed validations pass
if [[ "$DRY_RUN" -eq 1 ]]; then
  printf 'MODE=dry-run\n'
  printf 'STATUS=VALIDATED\n'
  printf 'REPO=%s\n' "$REPO_REAL"
  printf 'BASE_REF=%s\n' "$BASE"
  printf 'BASE_COMMIT=%s\n' "$BASE_COMMIT"
  printf 'BRANCH=%s\n' "$BRANCH"
  printf 'WORKTREE=%s\n' "$WORKTREE_ABS"
  printf 'FILE_COUNT=%d\n' "${#FILES[@]}"
  for rel in "${FILES[@]}"; do
    printf 'FILE_SHA256=%s %s\n' "${SRC_HASHES[$rel]}" "$rel"
  done
  if [[ -n "$TEST_CMD" ]]; then
    printf 'TEST_CMD=%s\n' "$TEST_CMD"
  fi
  exit 0
fi

# 9. Apply mode with fail-closed rollback trap
CREATED_WT=0
cleanup_on_error() {
  local rc=$?
  if [[ "$CREATED_WT" -eq 1 && "$KEEP_ON_FAIL" -eq 0 ]]; then
    git -C "$REPO_REAL" worktree remove --force "$WORKTREE_ABS" >/dev/null 2>&1 || true
    git -C "$REPO_REAL" branch -D "$BRANCH" >/dev/null 2>&1 || true
  fi
  exit "$rc"
}
trap cleanup_on_error ERR

git -C "$REPO_REAL" worktree add -b "$BRANCH" "$WORKTREE_ABS" "$BASE_COMMIT" >/dev/null
CREATED_WT=1

for rel in "${FILES[@]}"; do
  src="$REPO_REAL/$rel"
  dst="$WORKTREE_ABS/$rel"
  mkdir -p "$(dirname "$dst")"
  cp -p "$src" "$dst"
  dst_hash="$(sha256sum "$dst" | awk '{print $1}')"
  if [[ "$dst_hash" != "${SRC_HASHES[$rel]}" ]]; then
    die 8 "SHA-256 mismatch after copy for $rel (src=${SRC_HASHES[$rel]} dst=$dst_hash)"
  fi
done

if [[ -n "$TEST_CMD" ]]; then
  (cd "$WORKTREE_ABS" && bash -c "$TEST_CMD")
fi

trap - ERR

printf 'MODE=apply\n'
printf 'STATUS=OK\n'
printf 'REPO=%s\n' "$REPO_REAL"
printf 'BASE_REF=%s\n' "$BASE"
printf 'BASE_COMMIT=%s\n' "$BASE_COMMIT"
printf 'BRANCH=%s\n' "$BRANCH"
printf 'WORKTREE=%s\n' "$WORKTREE_ABS"
printf 'FILE_COUNT=%d\n' "${#FILES[@]}"
for rel in "${FILES[@]}"; do
  printf 'FILE_SHA256=%s %s\n' "${SRC_HASHES[$rel]}" "$rel"
done
