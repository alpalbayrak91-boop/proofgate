# SPDX-License-Identifier: MIT
"""Fail-closed release version parity gate for ProofGate.

Verifies that:
1. proofgate/__init__.py, pyproject.toml, CITATION.cff, .zenodo.json,
   docs/index.html, and llms.txt all agree on one canonical X.Y.Z version.
2. An explicit --tag (or GitHub Actions tag push via GITHUB_REF_TYPE=tag and
   GITHUB_REF_NAME=vX.Y.Z) matches that canonical version.
3. Optionally (--check-wheel), a freshly built wheel installed into an isolated
   venv reports the exact same version via wheel filename, importlib.metadata,
   pip show, and proofgate --version.
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import venv
from typing import Any

SEMVER_RE = re.compile(r"[0-9]+\.[0-9]+\.[0-9]+")


def _extract_init_version(repo_root: pathlib.Path) -> str | None:
    init_path = repo_root / "proofgate" / "__init__.py"
    if not init_path.is_file():
        return None
    text = init_path.read_text(encoding="utf-8")
    m = re.search(r'__version__\s*=\s*"([0-9]+\.[0-9]+\.[0-9]+)"', text)
    return m.group(1) if m else None


def _extract_pyproject_version(repo_root: pathlib.Path) -> str | None:
    path = repo_root / "pyproject.toml"
    if not path.is_file():
        return None
    text = path.read_text(encoding="utf-8")
    m = re.search(r'^version\s*=\s*"([0-9]+\.[0-9]+\.[0-9]+)"', text, re.MULTILINE)
    return m.group(1) if m else None


def _normalize_tag(tag: str) -> str:
    clean = tag.strip()
    if clean.startswith("refs/tags/"):
        clean = clean[len("refs/tags/") :]
    if clean.startswith("v"):
        clean = clean[1:]
    return clean


def resolve_effective_tag(explicit_tag: str | None, env: dict[str, str] | None = None) -> str | None:
    if explicit_tag is not None and explicit_tag.strip():
        return explicit_tag.strip()
    source_env = os.environ if env is None else env
    if source_env.get("GITHUB_REF_TYPE") == "tag":
        ref_name = (source_env.get("GITHUB_REF_NAME") or "").strip()
        if ref_name:
            return ref_name
    ref = (source_env.get("GITHUB_REF") or "").strip()
    if ref.startswith("refs/tags/"):
        return ref[len("refs/tags/") :]
    return None


def verify_repo_version_parity(
    repo_root: pathlib.Path,
    expected_tag: str | None = None,
    env: dict[str, str] | None = None,
) -> dict[str, Any]:
    errors: list[str] = []
    root = pathlib.Path(repo_root).resolve()

    init_ver = _extract_init_version(root)
    pyproject_ver = _extract_pyproject_version(root)

    if not init_ver:
        errors.append("MISSING_INIT_VERSION: proofgate/__init__.py missing __version__")
    if not pyproject_ver:
        errors.append("MISSING_PYPROJECT_VERSION: pyproject.toml missing version")

    canonical = init_ver or pyproject_ver or ""
    if init_ver and pyproject_ver and init_ver != pyproject_ver:
        errors.append(
            f"PYPROJECT_MISMATCH: proofgate/__init__.py={init_ver} vs pyproject.toml={pyproject_ver}"
        )

    citation_path = root / "CITATION.cff"
    citation_ver: str | None = None
    if not citation_path.is_file():
        errors.append("MISSING_CITATION_CFF")
    else:
        cff = citation_path.read_text(encoding="utf-8")
        m_cff = re.search(r'^version:\s*"([0-9]+\.[0-9]+\.[0-9]+)"', cff, re.MULTILINE)
        citation_ver = m_cff.group(1) if m_cff else None
        if not citation_ver:
            errors.append("MISSING_CITATION_VERSION")
        elif canonical and citation_ver != canonical:
            errors.append(f"CITATION_VERSION_MISMATCH: CITATION.cff={citation_ver} vs canonical={canonical}")
        if canonical and f'title: "ProofGate v{canonical}:' not in cff:
            errors.append(f"CITATION_TITLE_MISMATCH: expected ProofGate v{canonical}:")
        if canonical and f"/releases/tag/v{canonical}" not in cff:
            errors.append(f"CITATION_RELEASE_URL_MISMATCH: expected /releases/tag/v{canonical}")

    zenodo_path = root / ".zenodo.json"
    zenodo_ver: str | None = None
    if not zenodo_path.is_file():
        errors.append("MISSING_ZENODO_JSON")
    else:
        try:
            zenodo_data = json.loads(zenodo_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            errors.append(f"INVALID_ZENODO_JSON: {exc}")
            zenodo_data = {}
        zenodo_ver = str(zenodo_data.get("version") or "") or None
        zenodo_title = str(zenodo_data.get("title") or "")
        if not zenodo_ver:
            errors.append("MISSING_ZENODO_VERSION")
        elif canonical and zenodo_ver != canonical:
            errors.append(f"ZENODO_VERSION_MISMATCH: .zenodo.json={zenodo_ver} vs canonical={canonical}")
        if canonical and not zenodo_title.startswith(f"ProofGate v{canonical}:"):
            errors.append(f"ZENODO_TITLE_MISMATCH: expected ProofGate v{canonical}:")

    docs_index = root / "docs" / "index.html"
    if docs_index.is_file() and canonical:
        html = docs_index.read_text(encoding="utf-8")
        if f"ProofGate v{canonical} Omni-Gate" not in html:
            errors.append(f"DOCS_INDEX_VERSION_MISMATCH: expected ProofGate v{canonical} Omni-Gate")

    llms_txt = root / "llms.txt"
    if llms_txt.is_file() and canonical:
        llms = llms_txt.read_text(encoding="utf-8")
        if f"Version: {canonical}" not in llms:
            errors.append(f"LLMS_TXT_VERSION_MISMATCH: expected Version: {canonical}")
        if f"/releases/tag/v{canonical}" not in llms:
            errors.append(f"LLMS_TXT_RELEASE_URL_MISMATCH: expected /releases/tag/v{canonical}")

    readme_md = root / "README.md"
    if readme_md.is_file() and canonical:
        readme_text = readme_md.read_text(encoding="utf-8")
        if f"# ProofGate v{canonical}" not in readme_text:
            errors.append(f"README_TITLE_VERSION_MISMATCH: expected # ProofGate v{canonical}")
        if f"`ProofGate` (`v{canonical}`)" not in readme_text:
            errors.append(f"README_INTRO_VERSION_MISMATCH: expected `ProofGate` (`v{canonical}`)")

    effective_tag = resolve_effective_tag(expected_tag, env=env)
    tag_version: str | None = None
    if effective_tag is not None:
        tag_version = _normalize_tag(effective_tag)
        if not SEMVER_RE.fullmatch(tag_version):
            errors.append(f"INVALID_RELEASE_TAG: {effective_tag}")
        elif canonical and tag_version != canonical:
            errors.append(
                f"TAG_VERSION_MISMATCH: tag={effective_tag} ({tag_version}) vs canonical={canonical}"
            )

    return {
        "ok": len(errors) == 0,
        "canonical_version": canonical or None,
        "sources": {
            "init_py": init_ver,
            "pyproject_toml": pyproject_ver,
            "citation_cff": citation_ver,
            "zenodo_json": zenodo_ver,
        },
        "effective_tag": effective_tag,
        "tag_version": tag_version,
        "errors": errors,
    }


def verify_installed_wheel_parity(repo_root: pathlib.Path, expected_version: str) -> dict[str, Any]:
    errors: list[str] = []
    root = pathlib.Path(repo_root).resolve()
    wheel_name: str | None = None
    importlib_ver: str | None = None
    pip_show_ver: str | None = None
    cli_version_line: str | None = None

    with tempfile.TemporaryDirectory(prefix="pg_ver_parity_") as tmp:
        tmp_path = pathlib.Path(tmp)
        wheel_dir = tmp_path / "wheels"
        wheel_dir.mkdir(parents=True, exist_ok=True)
        venv_dir = tmp_path / "venv"
        venv.create(venv_dir, with_pip=True)

        bin_dir = venv_dir / ("Scripts" if os.name == "nt" else "bin")
        vpy = str(bin_dir / ("python.exe" if os.name == "nt" else "python"))
        vcli = str(bin_dir / ("proofgate.exe" if os.name == "nt" else "proofgate"))

        build_cmd = [
            sys.executable,
            "-m",
            "pip",
            "wheel",
            "--no-deps",
            "--no-build-isolation",
            "--wheel-dir",
            str(wheel_dir),
            str(root),
        ]
        build_res = subprocess.run(build_cmd, capture_output=True, text=True, check=False)
        if build_res.returncode != 0:
            build_cmd_iso = [
                sys.executable,
                "-m",
                "pip",
                "wheel",
                "--no-deps",
                "--wheel-dir",
                str(wheel_dir),
                str(root),
            ]
            build_res = subprocess.run(build_cmd_iso, capture_output=True, text=True, check=False)
        if build_res.returncode != 0:
            errors.append(
                f"WHEEL_BUILD_FAILED: rc={build_res.returncode} stderr={build_res.stderr.strip()[:300]}"
            )
            return {
                "ok": False,
                "expected_version": expected_version,
                "wheel_name": None,
                "importlib_metadata_version": None,
                "pip_show_version": None,
                "cli_version_output": None,
                "errors": errors,
            }

        wheels = sorted(wheel_dir.glob("proofgate-*.whl"))
        if len(wheels) != 1:
            errors.append(f"WHEEL_COUNT_UNEXPECTED: found {[w.name for w in wheels]}")
            return {
                "ok": False,
                "expected_version": expected_version,
                "wheel_name": None,
                "importlib_metadata_version": None,
                "pip_show_version": None,
                "cli_version_output": None,
                "errors": errors,
            }

        wheel_path = wheels[0]
        wheel_name = wheel_path.name
        if not wheel_name.startswith(f"proofgate-{expected_version}-"):
            errors.append(f"WHEEL_FILENAME_MISMATCH: {wheel_name} vs expected proofgate-{expected_version}-")

        inst = subprocess.run(
            [vpy, "-m", "pip", "install", "--quiet", "--no-deps", str(wheel_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        if inst.returncode != 0:
            errors.append(f"WHEEL_INSTALL_FAILED: rc={inst.returncode} stderr={inst.stderr.strip()[:300]}")
        else:
            meta_res = subprocess.run(
                [vpy, "-c", "import importlib.metadata as m; print(m.version('proofgate'))"],
                capture_output=True,
                text=True,
                check=False,
            )
            importlib_ver = meta_res.stdout.strip() if meta_res.returncode == 0 else None
            if importlib_ver != expected_version:
                errors.append(
                    f"IMPORTLIB_METADATA_MISMATCH: got={importlib_ver} vs expected={expected_version}"
                )

            show_res = subprocess.run(
                [vpy, "-m", "pip", "show", "proofgate"],
                capture_output=True,
                text=True,
                check=False,
            )
            if show_res.returncode == 0:
                m_show = re.search(r"^Version:\s*(\S+)", show_res.stdout, re.MULTILINE)
                pip_show_ver = m_show.group(1) if m_show else None
            if pip_show_ver != expected_version:
                errors.append(f"PIP_SHOW_MISMATCH: got={pip_show_ver} vs expected={expected_version}")

            cli_res = subprocess.run(
                [vcli, "--version"],
                capture_output=True,
                text=True,
                check=False,
            )
            cli_version_line = (cli_res.stdout or cli_res.stderr).strip()
            if cli_res.returncode != 0 or cli_version_line != f"proofgate {expected_version}":
                errors.append(
                    f"CLI_VERSION_MISMATCH: rc={cli_res.returncode} out={cli_version_line!r} expected='proofgate {expected_version}'"
                )

    return {
        "ok": len(errors) == 0,
        "expected_version": expected_version,
        "wheel_name": wheel_name,
        "importlib_metadata_version": importlib_ver,
        "pip_show_version": pip_show_ver,
        "cli_version_output": cli_version_line,
        "errors": errors,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate release version parity gate")
    parser.add_argument(
        "--repo-root",
        default=str(pathlib.Path(__file__).resolve().parents[1]),
        help="Repository root directory",
    )
    parser.add_argument(
        "--tag",
        default=None,
        help="Expected release tag (e.g. v2.11.2); defaults to GITHUB_REF_NAME when GITHUB_REF_TYPE=tag",
    )
    parser.add_argument(
        "--check-wheel",
        action="store_true",
        help="Build a fresh wheel, install into an isolated venv, and verify importlib.metadata, pip show, and proofgate --version",
    )
    parser.add_argument(
        "--format",
        choices=("text", "json"),
        default="text",
        help="Output format",
    )
    args = parser.parse_args(argv)

    repo_root = pathlib.Path(args.repo_root).resolve()
    report: dict[str, Any] = {
        "repo_parity": verify_repo_version_parity(repo_root, expected_tag=args.tag),
        "wheel_parity": None,
    }
    overall_ok = bool(report["repo_parity"]["ok"])

    if args.check_wheel:
        canonical = report["repo_parity"].get("canonical_version")
        if not canonical:
            report["wheel_parity"] = {"ok": False, "errors": ["NO_CANONICAL_VERSION"]}
            overall_ok = False
        else:
            wheel_res = verify_installed_wheel_parity(repo_root, canonical)
            report["wheel_parity"] = wheel_res
            overall_ok = overall_ok and bool(wheel_res["ok"])

    report["ok"] = overall_ok
    if args.format == "json":
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        status = "PASS" if overall_ok else "FAIL"
        print(
            f"ProofGate Release Version Parity Gate: {status} (version={report['repo_parity'].get('canonical_version')})"
        )
        for err in report["repo_parity"]["errors"]:
            print(f"  [REPO] {err}")
        if report["wheel_parity"]:
            for err in report["wheel_parity"]["errors"]:
                print(f"  [WHEEL] {err}")
    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
