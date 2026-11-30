"""Deterministic GitHub Action distribution packager for ProofGate v2.1.0."""
from __future__ import annotations

import argparse
import hashlib
import io
import pathlib
import subprocess
import zipfile
from typing import List, Optional, Set, Tuple

FIXED_ZIP_TIME: Tuple[int, int, int, int, int, int] = (1980, 1, 1, 0, 0, 0)
ARCHIVE_NAME = "proofgate-v2.1.0-action.zip"

INCLUDE_TOP_FILES = (
    "action.yml",
    "Dockerfile",
    "pyproject.toml",
    "LICENSE",
    "README.md",
    "CHANGELOG.md",
    "SECURITY.md",
    "CITATION.cff",
)

INCLUDE_DIRS = (
    "proofgate",
    "formal",
    "docs",
    ".github/workflows",
    "scripts",
)

EXPLICIT_V210_EXTRAS = (
    "proofgate/inv10_transitive_axiom_gate.py",
    "proofgate/ci_quota_marketplace_radar.py",
    "formal/ProofGateInv10TransitiveAxiomV21Soundness.lean",
    "formal/Konu5ProofGateV210QuotaSoundness.lean",
    ".github/workflows/proofgate-ci.yml",
    "docs/MARKETPLACE_RELEASE_CHECKLIST.md",
    "scripts/build_action_dist.py",
)

EXCLUDE_PARTS = frozenset({"__pycache__", ".pytest_cache", ".git", "dist"})
EXCLUDE_SUFFIXES = frozenset({".pyc", ".pyo", ".olean", ".zip"})


def _git_tracked_relpaths(repo_root: pathlib.Path) -> Optional[Set[str]]:
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo_root), "ls-files"],
            capture_output=True,
            text=True,
            check=False,
            timeout=5,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            return {ln.strip() for ln in proc.stdout.splitlines() if ln.strip()}
    except Exception:
        pass
    return None


def collect_package_files(repo_root: pathlib.Path) -> List[pathlib.Path]:
    tracked = _git_tracked_relpaths(repo_root)
    selected: Set[pathlib.Path] = set()
    for fname in INCLUDE_TOP_FILES:
        p = repo_root / fname
        if p.is_file():
            selected.add(pathlib.Path(fname))
    if tracked is not None:
        allowed_prefixes = tuple(f"{d}/" for d in INCLUDE_DIRS)
        for rel_str in tracked | set(EXPLICIT_V210_EXTRAS):
            if not rel_str.startswith(allowed_prefixes):
                continue
            rel = pathlib.Path(rel_str)
            if any(part in EXCLUDE_PARTS for part in rel.parts) or rel.suffix in EXCLUDE_SUFFIXES:
                continue
            if (repo_root / rel).is_file():
                selected.add(rel)
    else:
        for dname in INCLUDE_DIRS:
            base = repo_root / dname
            if not base.exists():
                continue
            for p in base.rglob("*"):
                if not p.is_file():
                    continue
                rel = p.relative_to(repo_root)
                if any(part in EXCLUDE_PARTS for part in rel.parts) or rel.suffix in EXCLUDE_SUFFIXES:
                    continue
                selected.add(rel)
    return sorted(selected, key=lambda r: r.as_posix())


def build_deterministic_zip_bytes(repo_root: pathlib.Path) -> Tuple[bytes, List[str]]:
    files = collect_package_files(repo_root)
    buf = io.BytesIO()
    members: List[str] = []
    with zipfile.ZipFile(buf, mode="w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for rel in files:
            posix_name = rel.as_posix()
            raw = (repo_root / rel).read_bytes()
            if bytes([36]) in raw:
                raise ValueError(f"KURAL-3 violation: chr(36) byte found in {posix_name}")
            zi = zipfile.ZipInfo(filename=posix_name, date_time=FIXED_ZIP_TIME)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.create_system = 3
            zi.external_attr = (0o100644 & 0xFFFF) << 16
            zf.writestr(zi, raw)
            members.append(posix_name)
    return buf.getvalue(), members


def write_action_dist(repo_root: pathlib.Path, *, verify: bool = False) -> Tuple[pathlib.Path, str, int]:
    data1, members = build_deterministic_zip_bytes(repo_root)
    sha1 = hashlib.sha256(data1).hexdigest()
    if verify:
        data2, _ = build_deterministic_zip_bytes(repo_root)
        sha2 = hashlib.sha256(data2).hexdigest()
        if data1 != data2 or sha1 != sha2:
            raise RuntimeError(f"Non-deterministic ZIP build detected: {sha1} != {sha2}")

    dist_dir = repo_root / "dist"
    dist_dir.mkdir(parents=True, exist_ok=True)
    zip_path = dist_dir / ARCHIVE_NAME
    sha_path = dist_dir / f"{ARCHIVE_NAME}.sha256"
    zip_path.write_bytes(data1)
    sha_path.write_text(f"{sha1}  dist/{ARCHIVE_NAME}" + chr(10), encoding="utf-8")
    return zip_path, sha1, len(members)


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build deterministic ProofGate v2.1.0 GitHub Action ZIP")
    parser.add_argument("--repo-root", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent.parent)
    parser.add_argument("--verify", action="store_true", help="Build twice and assert bit-for-bit equality")
    args = parser.parse_args(argv)
    zip_path, sha_hex, count = write_action_dist(args.repo_root.resolve(), verify=args.verify)
    print(f"BUILT {zip_path.name} files={count} bytes={zip_path.stat().st_size} sha256={sha_hex}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
