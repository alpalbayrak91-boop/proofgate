#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Out-of-tree wheel/sdist builder and README .cnf.gz + .blrat.xz quickstart gate.

Extracts the exact copy-paste quickstart commands from README.md and executes them
in a clean temporary working directory against an installed ProofGate wheel or sdist
(outside any repository checkout), verifying:
  1. Deterministic .cnf.gz + .blrat.xz + corrupt.blrat.xz SHA-256 digests.
  2. VERIFIED JSON (exit 0) and zero-chr36 OASIS SARIF v2.1.0 output (exit 0).
  3. Corrupted proof RUP failure (exit 2) with SARIF location bound to corrupt.blrat.xz,
     and tampered proof SHA-256 pin mismatch rejection (exit 2).
  4. Installed proofgate module resolves inside site-packages, never the repo tree.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import tarfile
import sys
import tempfile
import venv
from pathlib import Path
from typing import Any

EXPECTED_CNF_SHA256 = "9209c99ae33fbc4400a617bb473ff2c3346bef383b125de3b5c47b2b72a18719"
EXPECTED_GOOD_PROOF_SHA256 = "044ecfb8f13cd68bcf35264f4e145f5e942491d0b3f1eaf7f08e2fde268c4564"
EXPECTED_BAD_PROOF_SHA256 = "716ed32c618848675960ec8d8d4841ccac27fa8a9e837202f06c5dc2f7ab5524"

BLOCK_MARKERS = (
    ("fixtures", "PROOFGATE_LRAT_QS_FIXTURES_START", "PROOFGATE_LRAT_QS_FIXTURES_END"),
    ("verify", "PROOFGATE_LRAT_QS_VERIFY_START", "PROOFGATE_LRAT_QS_VERIFY_END"),
    ("reject", "PROOFGATE_LRAT_QS_REJECT_START", "PROOFGATE_LRAT_QS_REJECT_END"),
)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def extract_readme_quickstart_blocks(readme_text: str) -> dict[str, list[list[str]]]:
    """Parse marked bash blocks from README.md into argv lists."""
    _require(readme_text.encode("utf-8").count(36) == 0, "README.md violates KURAL-3 zero-chr36")
    parsed: dict[str, list[list[str]]] = {}
    for key, start_tag, end_tag in BLOCK_MARKERS:
        pattern = re.compile(
            r"<!--\s*" + re.escape(start_tag) + r"\s*-->\s*```bash\n(.*?)```\s*<!--\s*" + re.escape(end_tag) + r"\s*-->",
            re.DOTALL,
        )
        match = pattern.search(readme_text)
        _require(match is not None, f"Missing README quickstart marker block: {start_tag}")
        raw_block = match.group(1) if match is not None else ""
        logical_lines: list[str] = []
        buf = ""
        for raw_line in raw_block.splitlines():
            stripped = raw_line.strip()
            if not buf and (not stripped or stripped.startswith("#")):
                continue
            if stripped.endswith("\\"):
                buf += stripped[:-1].rstrip() + " "
            else:
                buf += stripped
                if buf.strip():
                    logical_lines.append(buf.strip())
                buf = ""
        if buf.strip():
            logical_lines.append(buf.strip())
        _require(len(logical_lines) >= 1, f"Empty command list in README block: {start_tag}")
        parsed[key] = [shlex.split(cmd) for cmd in logical_lines]
    return parsed


def _subprocess_build_wheel(src_dir: Path, out_dir: Path) -> str:
    res = subprocess.run(
        [
            sys.executable,
            "-c",
            "import json, setuptools.build_meta as bm, sys; print(json.dumps(bm.build_wheel(sys.argv[1])))",
            str(out_dir),
        ],
        cwd=str(src_dir),
        capture_output=True,
        text=True,
        check=False,
    )
    _require(res.returncode == 0, f"Subprocess build_wheel failed: rc={res.returncode} err={res.stderr}")
    lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
    return str(json.loads(lines[-1]))


def _subprocess_build_sdist(src_dir: Path, out_dir: Path) -> str:
    res = subprocess.run(
        [
            sys.executable,
            "-c",
            "import json, setuptools.build_meta as bm, sys; print(json.dumps(bm.build_sdist(sys.argv[1])))",
            str(out_dir),
        ],
        cwd=str(src_dir),
        capture_output=True,
        text=True,
        check=False,
    )
    _require(res.returncode == 0, f"Subprocess build_sdist failed: rc={res.returncode} err={res.stderr}")
    lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
    return str(json.loads(lines[-1]))


def build_release_dist_trio(repo_root: Path, dist_dir: Path) -> dict[str, Any]:
    """Build wheel, sdist, and SHA256SUMS.txt into dist_dir in isolated subprocesses."""
    root = repo_root.resolve()
    dist_dir.mkdir(parents=True, exist_ok=True)
    for stale in dist_dir.glob("proofgate-*"):
        if stale.is_file():
            stale.unlink()

    wheel_name = _subprocess_build_wheel(root, dist_dir)
    sdist_name = _subprocess_build_sdist(root, dist_dir)

    wheel_path = dist_dir / wheel_name
    sdist_path = dist_dir / sdist_name
    _require(wheel_path.is_file(), f"Wheel missing after build: {wheel_path}")
    _require(sdist_path.is_file(), f"Sdist missing after build: {sdist_path}")

    wheel_sha = _sha256_file(wheel_path)
    sdist_sha = _sha256_file(sdist_path)
    sums_path = dist_dir / "SHA256SUMS.txt"
    sums_path.write_text(
        f"{wheel_sha}  {wheel_name}\n{sdist_sha}  {sdist_name}\n",
        encoding="utf-8",
    )
    return {
        "wheel_name": wheel_name,
        "wheel_path": str(wheel_path),
        "wheel_sha256": wheel_sha,
        "sdist_name": sdist_name,
        "sdist_path": str(sdist_path),
        "sdist_sha256": sdist_sha,
        "sums_path": str(sums_path),
    }


def _clean_isolated_env(bin_dir: Path | None) -> dict[str, str]:
    env: dict[str, str] = {
        "LC_ALL": "C.UTF-8",
        "LANG": "C.UTF-8",
        "PYTHONSAFEPATH": "1",
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    base_path = os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin")
    if bin_dir is not None:
        env["PATH"] = f"{bin_dir}:{base_path}"
    else:
        env["PATH"] = base_path
    return env


def _rewrite_entrypoint(argv: list[str], python_bin: str, proofgate_bin: str) -> list[str]:
    out = list(argv)
    if out[0] in ("python3", "python"):
        out[0] = python_bin
    elif out[0] == "proofgate":
        out[0] = proofgate_bin
    return out


def execute_installed_quickstart(
    readme_path: Path,
    *,
    python_bin: str,
    proofgate_bin: str,
    bin_dir: Path | None = None,
    forbidden_repo_root: Path | None = None,
) -> dict[str, Any]:
    """Execute the README quickstart commands in an empty out-of-tree temp directory."""
    blocks = extract_readme_quickstart_blocks(readme_path.read_text(encoding="utf-8"))
    env = _clean_isolated_env(bin_dir)

    with tempfile.TemporaryDirectory(prefix="pg_user_qs_") as work_tmp:
        work_dir = Path(work_tmp).resolve()

        loc_res = subprocess.run(
            [
                python_bin,
                "-I",
                "-c",
                "import json, pathlib, proofgate; "
                "p = str(pathlib.Path(proofgate.__file__).resolve()); "
                "print(json.dumps({'file': p, 'version': proofgate.__version__}))",
            ],
            cwd=str(work_dir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        _require(
            loc_res.returncode == 0,
            f"Failed importing installed proofgate: rc={loc_res.returncode} stderr={loc_res.stderr}",
        )
        loc_info = json.loads(loc_res.stdout.strip())
        mod_file = str(loc_info["file"])
        _require(
            "site-packages" in mod_file or "dist-packages" in mod_file,
            f"Expected proofgate inside site-packages/dist-packages, got: {mod_file}",
        )
        if forbidden_repo_root is not None:
            repo_str = str(forbidden_repo_root.resolve())
            _require(
                not mod_file.startswith(repo_str),
                f"Installed proofgate leaked from repository checkout: {mod_file}",
            )

        for argv in blocks["fixtures"]:
            cmd = _rewrite_entrypoint(argv, python_bin, proofgate_bin)
            res = subprocess.run(cmd, cwd=str(work_dir), env=env, capture_output=True, text=True, check=False)
            _require(res.returncode == 0, f"Fixture step failed: rc={res.returncode} stderr={res.stderr}")

        cnf_sha = _sha256_file(work_dir / "demo.cnf.gz")
        good_sha = _sha256_file(work_dir / "demo.blrat.xz")
        bad_sha = _sha256_file(work_dir / "corrupt.blrat.xz")
        _require(cnf_sha == EXPECTED_CNF_SHA256, f"demo.cnf.gz sha256 mismatch: {cnf_sha}")
        _require(good_sha == EXPECTED_GOOD_PROOF_SHA256, f"demo.blrat.xz sha256 mismatch: {good_sha}")
        _require(bad_sha == EXPECTED_BAD_PROOF_SHA256, f"corrupt.blrat.xz sha256 mismatch: {bad_sha}")

        _require(len(blocks["verify"]) == 2, f"Expected 2 verify commands, found {len(blocks['verify'])}")
        v_json_cmd = _rewrite_entrypoint(blocks["verify"][0], python_bin, proofgate_bin)
        v_json_res = subprocess.run(v_json_cmd, cwd=str(work_dir), env=env, capture_output=True, text=True, check=False)
        _require(
            v_json_res.returncode == 0,
            f"Verify JSON command failed: rc={v_json_res.returncode} out={v_json_res.stdout} err={v_json_res.stderr}",
        )
        v_payload = json.loads(v_json_res.stdout)
        _require(v_payload.get("verdict") == "VERIFIED", f"Unexpected verdict: {v_payload}")
        _require(v_payload.get("verified") is True, f"Expected verified=True: {v_payload}")
        _require(v_payload.get("reason") == "LRAT_VERIFIED", f"Unexpected reason: {v_payload}")
        _require(v_payload.get("proof_format") == "binary", f"Expected binary proof_format: {v_payload}")
        _require(v_payload.get("add_steps") == 3, f"Expected add_steps=3: {v_payload}")
        _require(v_payload.get("pure_rup_verified") is True, f"Expected pure_rup_verified=True: {v_payload}")
        _require(v_payload.get("exit_code") == 0, f"Expected exit_code=0: {v_payload}")

        sarif_path = work_dir / "demo-lrat.sarif"
        _require(sarif_path.is_file(), "demo-lrat.sarif was not written")
        sarif_raw = sarif_path.read_bytes()
        _require(sarif_raw.count(36) == 0, "demo-lrat.sarif contains chr(36)")
        sarif_doc = json.loads(sarif_raw.decode("utf-8"))
        _require(sarif_doc.get("version") == "2.1.0", "Invalid SARIF version")
        _require(sarif_doc["runs"][0]["results"] == [], f"Expected 0 SARIF errors on valid proof: {sarif_doc}")
        art_uris = {a["location"]["uri"]: a.get("hashes", {}).get("sha-256") for a in sarif_doc["runs"][0]["artifacts"]}
        _require(art_uris.get("demo.cnf.gz") == EXPECTED_CNF_SHA256, f"SARIF CNF hash mismatch: {art_uris}")
        _require(art_uris.get("demo.blrat.xz") == EXPECTED_GOOD_PROOF_SHA256, f"SARIF proof hash mismatch: {art_uris}")

        v_sarif_cmd = _rewrite_entrypoint(blocks["verify"][1], python_bin, proofgate_bin)
        v_sarif_res = subprocess.run(v_sarif_cmd, cwd=str(work_dir), env=env, capture_output=True, text=True, check=False)
        _require(v_sarif_res.returncode == 0, f"Verify stdout SARIF failed: rc={v_sarif_res.returncode}")
        v_sarif_stdout = json.loads(v_sarif_res.stdout)
        _require(v_sarif_stdout.get("version") == "2.1.0", "Stdout SARIF version != 2.1.0")
        _require(v_sarif_stdout["runs"][0]["results"] == [], "Stdout SARIF expected empty results")

        _require(len(blocks["reject"]) == 2, f"Expected 2 reject commands, found {len(blocks['reject'])}")
        r_rup_cmd = _rewrite_entrypoint(blocks["reject"][0], python_bin, proofgate_bin)
        r_rup_res = subprocess.run(r_rup_cmd, cwd=str(work_dir), env=env, capture_output=True, text=True, check=False)
        _require(
            r_rup_res.returncode == 2,
            f"Corrupted proof must exit 2, got rc={r_rup_res.returncode}: {r_rup_res.stdout}",
        )
        r_rup_payload = json.loads(r_rup_res.stdout)
        _require(r_rup_payload.get("verdict") == "REJECTED", f"Expected REJECTED: {r_rup_payload}")
        _require(r_rup_payload.get("verified") is False, f"Expected verified=False: {r_rup_payload}")
        _require("LRAT_RUP_NO_CONFLICT" in str(r_rup_payload.get("reason")), f"Unexpected reason: {r_rup_payload}")
        _require(r_rup_payload.get("exit_code") == 2, f"Expected exit_code=2: {r_rup_payload}")

        corrupt_sarif = json.loads((work_dir / "corrupt-lrat.sarif").read_text(encoding="utf-8"))
        c_results = corrupt_sarif["runs"][0]["results"]
        _require(len(c_results) == 1 and c_results[0]["level"] == "error", f"Expected 1 SARIF error: {c_results}")
        primary_uri = c_results[0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        _require(primary_uri == "corrupt.blrat.xz", f"SARIF primary location must bind to corrupt.blrat.xz, got {primary_uri}")

        r_pin_cmd = _rewrite_entrypoint(blocks["reject"][1], python_bin, proofgate_bin)
        r_pin_res = subprocess.run(r_pin_cmd, cwd=str(work_dir), env=env, capture_output=True, text=True, check=False)
        _require(
            r_pin_res.returncode == 2,
            f"Pin-mismatched proof must exit 2, got rc={r_pin_res.returncode}: {r_pin_res.stdout}",
        )
        r_pin_payload = json.loads(r_pin_res.stdout)
        _require(r_pin_payload.get("verdict") == "REJECTED", f"Expected REJECTED: {r_pin_payload}")
        _require(
            "PROOF_SHA256_PIN_MISMATCH" in str(r_pin_payload.get("reason")),
            f"Expected PROOF_SHA256_PIN_MISMATCH, got: {r_pin_payload}",
        )

        return {
            "ok": True,
            "installed_module": mod_file,
            "version": loc_info["version"],
            "verified_verdict": v_payload["verdict"],
            "corrupt_exit_code": r_rup_res.returncode,
            "corrupt_reason": r_rup_payload["reason"],
            "pin_mismatch_exit_code": r_pin_res.returncode,
            "pin_mismatch_reason": r_pin_payload["reason"],
        }


def _build_wheel_from_sdist_archive(sdist_path: Path, out_dir: Path) -> Path:
    import setuptools.build_meta as bm

    unpack_root = out_dir / "sdist_unpack"
    unpack_root.mkdir(parents=True, exist_ok=True)
    resolved_root = unpack_root.resolve()
    with tarfile.open(sdist_path, "r:gz") as tf:
        for member in tf.getmembers():
            _require(not member.issym() and not member.islnk(), f"Symlink/hardlink forbidden in sdist: {member.name}")
            dest = (resolved_root / member.name).resolve()
            _require(
                dest == resolved_root or str(dest).startswith(str(resolved_root) + os.sep),
                f"Path traversal in sdist: {member.name}",
            )
        tf.extractall(path=resolved_root, filter="data") if hasattr(tarfile, "data_filter") else tf.extractall(path=resolved_root)

    subdirs = [d for d in resolved_root.iterdir() if d.is_dir() and (d / "pyproject.toml").is_file()]
    _require(len(subdirs) == 1, f"Expected 1 sdist root with pyproject.toml, found {[d.name for d in subdirs]}")
    wheel_out = out_dir / "sdist_wheel"
    wheel_out.mkdir(parents=True, exist_ok=True)
    _ = bm
    built_name = _subprocess_build_wheel(subdirs[0], wheel_out)
    built_path = wheel_out / built_name
    _require(built_path.is_file(), f"Failed building wheel from unpacked sdist: {built_path}")
    return built_path


def _install_and_verify_artifact(
    artifact_path: Path,
    *,
    is_sdist: bool,
    readme_path: Path,
    repo_root: Path,
) -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="pg_clean_venv_") as vtmp:
        vtmp_path = Path(vtmp)
        install_wheel = (
            _build_wheel_from_sdist_archive(artifact_path, vtmp_path)
            if is_sdist
            else artifact_path
        )
        venv_dir = vtmp_path / "venv"
        venv.create(venv_dir, with_pip=False)
        bin_dir = venv_dir / ("Scripts" if os.name == "nt" else "bin")
        vpy = str(bin_dir / ("python.exe" if os.name == "nt" else "python"))
        vpg = str(bin_dir / ("proofgate.exe" if os.name == "nt" else "proofgate"))

        pip_cmd = [
            sys.executable,
            "-m",
            "pip",
            "--python",
            vpy,
            "install",
            "--quiet",
            "--no-index",
            "--no-deps",
            str(install_wheel),
        ]
        inst = subprocess.run(
            pip_cmd,
            cwd=vtmp,
            env=_clean_isolated_env(bin_dir),
            capture_output=True,
            text=True,
            check=False,
        )
        if inst.returncode != 0:
            venv.create(venv_dir, with_pip=True, clear=True)
            fallback_cmd = [vpy, "-m", "pip", "install", "--quiet", "--no-index", "--no-deps", str(install_wheel)]
            inst = subprocess.run(
                fallback_cmd,
                cwd=vtmp,
                env=_clean_isolated_env(bin_dir),
                capture_output=True,
                text=True,
                check=False,
            )

        _require(
            inst.returncode == 0,
            f"Offline pip install failed for {artifact_path.name}: rc={inst.returncode} err={inst.stderr}",
        )
        return execute_installed_quickstart(
            readme_path,
            python_bin=vpy,
            proofgate_bin=vpg,
            bin_dir=bin_dir,
            forbidden_repo_root=repo_root,
        )


def run_full_out_of_tree_gate(repo_root: Path, dist_out: Path | None = None) -> dict[str, Any]:
    root = repo_root.resolve()
    readme_path = root / "README.md"
    managed_tmp = tempfile.TemporaryDirectory(prefix="pg_dist_trio_") if dist_out is None else None
    try:
        dist_dir = Path(managed_tmp.name) if managed_tmp is not None else dist_out.resolve()
        trio = build_release_dist_trio(root, dist_dir)
        shutil.copy2(readme_path, dist_dir / "README.md")
        wheel_report = _install_and_verify_artifact(
            Path(trio["wheel_path"]),
            is_sdist=False,
            readme_path=readme_path,
            repo_root=root,
        )
        sdist_report = _install_and_verify_artifact(
            Path(trio["sdist_path"]),
            is_sdist=True,
            readme_path=readme_path,
            repo_root=root,
        )
        return {
            "ok": True,
            "dist_trio": trio,
            "wheel_quickstart": wheel_report,
            "sdist_quickstart": sdist_report,
        }
    finally:
        if managed_tmp is not None:
            managed_tmp.cleanup()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Build ProofGate wheel/sdist and execute README .cnf.gz + .blrat.xz quickstart out-of-tree."
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[1],
        help="Repository root directory (used only in --build-dist-dir or --full-out-of-tree-gate)",
    )
    parser.add_argument(
        "--build-dist-dir",
        type=Path,
        default=None,
        help="Build wheel + sdist + SHA256SUMS.txt (+ README.md copy) into this directory",
    )
    parser.add_argument(
        "--run-installed-quickstart",
        action="store_true",
        help="Run README quickstart commands using already-installed proofgate on PATH (e.g. inside clean Docker)",
    )
    parser.add_argument(
        "--readme",
        type=Path,
        default=None,
        help="Path to README.md for --run-installed-quickstart",
    )
    parser.add_argument(
        "--full-out-of-tree-gate",
        action="store_true",
        help="Build wheel + sdist and verify README quickstart in two isolated out-of-tree virtualenvs",
    )
    parser.add_argument(
        "--dist-out",
        type=Path,
        default=None,
        help="Optional persistent directory for built wheel + sdist + SHA256SUMS.txt during --full-out-of-tree-gate",
    )
    parser.add_argument(
        "--report-out",
        type=Path,
        default=None,
        help="Optional JSON report output path",
    )
    args = parser.parse_args(argv)

    report: dict[str, Any]
    if args.run_installed_quickstart:
        readme_file = (args.readme or (args.repo_root / "README.md")).resolve()
        pg_bin = shutil.which("proofgate") or "proofgate"
        report = {
            "ok": True,
            "installed_quickstart": execute_installed_quickstart(
                readme_file,
                python_bin=sys.executable,
                proofgate_bin=pg_bin,
            ),
        }
    elif args.build_dist_dir is not None and not args.full_out_of_tree_gate:
        trio = build_release_dist_trio(args.repo_root, args.build_dist_dir.resolve())
        shutil.copy2(args.repo_root.resolve() / "README.md", args.build_dist_dir.resolve() / "README.md")
        report = {"ok": True, "dist_trio": trio}
    else:
        report = run_full_out_of_tree_gate(args.repo_root, dist_out=args.dist_out)

    out_json = json.dumps(report, indent=2, sort_keys=True)
    if args.report_out is not None:
        args.report_out.write_text(out_json + "\n", encoding="utf-8")
    print(out_json)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
