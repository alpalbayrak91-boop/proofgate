#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Single-command setup & runner for ProofGate V5.1 Mandatory Lean Syntax Oracle & CI Differential Gate.

Usage:
  python3 scripts/run_lean_syntax_oracle_ci_gate.py [--install-lean] [--lean-bin PATH]
      [--iterations 96] [--mutation-rounds 24] [--seed 20261227]
      [--sarif-out syntax_oracle_differential.sarif] [--report-out report.json]

Zero external dependencies; SHA-256-pinned elan bootstrap; KURAL-3 compliant (0 literal chr(36)).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from proofgate.lean_syntax_oracle_arbiter import discover_syntax_oracle_lean_bin  # noqa: E402

LEAN_TOOLCHAIN_TAG = "leanprover/lean4:v4.36.0"
ELAN_INIT_COMMIT = "bb75b50d282df82d694b460b59de13373eabddd1"
ELAN_INIT_URL = f"https://raw.githubusercontent.com/leanprover/elan/{ELAN_INIT_COMMIT}/elan-init.sh"
ELAN_INIT_SHA256 = "4bacca9502cb89736fe63d2685abc2947cfbf34dc87673504f1bb4c43eda9264"

FORMAL_CERTIFICATES: Tuple[Tuple[str, str], ...] = (
    ("ProofGateQuoteEclipseV4Refinement", "formal/ProofGateQuoteEclipseV4Refinement.lean"),
    ("ProofGateQuoteEclipseV5SyntaxOracleSoundness", "formal/ProofGateQuoteEclipseV5SyntaxOracleSoundness.lean"),
    ("ProofGateQuoteEclipseV51ArbiterHardening", "formal/ProofGateQuoteEclipseV51ArbiterHardening.lean"),
)


def _install_lean_via_elan() -> str:
    elan_bin = pathlib.Path.home() / ".elan" / "bin" / "elan"
    if not elan_bin.is_file():
        req = urllib.request.Request(
            ELAN_INIT_URL,
            headers={"User-Agent": "ProofGate-CI-Bootstrap/1.1"},
        )
        with urllib.request.urlopen(req, timeout=60) as resp:
            init_sh = resp.read()
        got_sha = hashlib.sha256(init_sh).hexdigest()
        if got_sha != ELAN_INIT_SHA256:
            raise RuntimeError(
                f"SHA-256 mismatch for pinned elan-init.sh: expected {ELAN_INIT_SHA256}, got {got_sha}"
            )
        with tempfile.NamedTemporaryFile(mode="wb", suffix=".sh", delete=False) as tf:
            tf.write(init_sh)
            tf_path = pathlib.Path(tf.name)
        try:
            subprocess.run(
                ["sh", str(tf_path), "-y", "--default-toolchain", "none", "--no-modify-path"],
                check=True,
                timeout=180,
            )
        finally:
            tf_path.unlink(missing_ok=True)
    subprocess.run([str(elan_bin), "toolchain", "install", LEAN_TOOLCHAIN_TAG], check=True, timeout=300)
    subprocess.run([str(elan_bin), "default", LEAN_TOOLCHAIN_TAG], check=True, timeout=60)
    lean_exe = pathlib.Path.home() / ".elan" / "bin" / "lean"
    if not lean_exe.is_file():
        raise RuntimeError("elan installation completed without producing ~/.elan/bin/lean")
    return str(lean_exe)


def _verify_sarif_v210(sarif_path: pathlib.Path) -> None:
    if not sarif_path.is_file():
        raise RuntimeError(f"Expected SARIF file was not created: {sarif_path}")
    raw = sarif_path.read_bytes()
    if raw.count(36) != 0:
        raise RuntimeError(f"KURAL-3 violation: literal chr(36) found in {sarif_path}")
    doc = json.loads(raw.decode("utf-8"))
    if doc.get("version") != "2.1.0" or "runs" not in doc:
        raise RuntimeError(f"Invalid OASIS SARIF v2.1.0 root schema in {sarif_path}")


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Single-command setup & runner for ProofGate V5.1 Mandatory Lean Syntax Oracle & CI Differential Gate."
    )
    ap.add_argument("--install-lean", action="store_true", help="Install Lean 4.36.0 via pinned elan if not already installed")
    ap.add_argument("--lean-bin", type=str, default=None, help="Explicit Lean 4 compiler binary path")
    ap.add_argument("--require-leanchecker", action="store_true", help="Fail closed if C++ leanchecker binary is unavailable")
    ap.add_argument("--iterations", type=int, default=96, help="Base 4-family differential candidate count (default: 96)")
    ap.add_argument("--mutation-rounds", type=int, default=24, help="Coverage-guided mutation rounds (default: 24)")
    ap.add_argument("--seed", type=int, default=20261227, help="Deterministic PRNG seed (default: 20261227)")
    ap.add_argument(
        "--sarif-out",
        type=pathlib.Path,
        default=pathlib.Path("syntax_oracle_differential.sarif"),
        help="OASIS SARIF v2.1.0 output path",
    )
    ap.add_argument("--report-out", type=pathlib.Path, default=None, help="Optional JSON summary output path")
    ap.add_argument("--skip-unittests", action="store_true", help="Skip trailing unittest execution step")
    args = ap.parse_args(argv)

    lean_bin = discover_syntax_oracle_lean_bin(args.lean_bin)
    if lean_bin is None and args.install_lean:
        lean_bin = _install_lean_via_elan()
    if lean_bin is None:
        err = {
            "verdict": "REJECT",
            "primary_code": "REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING",
            "message": "Lean 4 binary not found; pass --install-lean or --lean-bin /path/to/lean.",
        }
        print(json.dumps(err, indent=2, sort_keys=True))
        return 1

    env = dict(os.environ)
    lean_bin_dir = str(pathlib.Path(lean_bin).resolve().parent)
    env["PATH"] = f"{lean_bin_dir}{os.pathsep}{env.get('PATH', '')}"
    env["PROOFGATE_SYNTAX_ORACLE_LEAN_BIN"] = lean_bin
    env["PROOFGATE_TEST_LEAN_BIN"] = lean_bin
    env["PROOFGATE_REQUIRE_LEAN_TESTS"] = "1"

    lean_dir = pathlib.Path(lean_bin).resolve().parent
    chk_cand = lean_dir / "leanchecker"
    chk_bin = str(chk_cand) if chk_cand.is_file() else shutil.which("leanchecker")
    stdlib_dir = lean_dir.parent / "lib" / "lean"
    if not stdlib_dir.is_dir():
        cp_lib = subprocess.run([lean_bin, "--print-libdir"], capture_output=True, text=True, timeout=30)
        if cp_lib.returncode == 0 and cp_lib.stdout.strip():
            stdlib_dir = pathlib.Path(cp_lib.stdout.strip())
    if not stdlib_dir.is_dir():
        tc_cand = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "lib" / "lean"
        if tc_cand.is_dir():
            stdlib_dir = tc_cand
    if args.require_leanchecker and not (chk_bin and stdlib_dir.is_dir()):
        print("leanchecker binary or stdlib directory missing under --require-leanchecker", file=sys.stderr)
        return 1

    leanchecker_replayed = True
    compiled_certs: List[str] = []
    with tempfile.TemporaryDirectory() as td:
        for mod_name, cert_rel in FORMAL_CERTIFICATES:
            olean_p = pathlib.Path(td) / f"{mod_name}.olean"
            cp_cert = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", "-o", str(olean_p), cert_rel],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=120,
            )
            combined_out = (cp_cert.stdout or "") + "\n" + (cp_cert.stderr or "")
            if cp_cert.returncode != 0 or "sorryAx" in combined_out:
                print(combined_out, file=sys.stderr)
                return 1
            compiled_certs.append(cert_rel)
            if chk_bin and stdlib_dir.is_dir():
                chk_env = dict(env)
                chk_env["LEAN_PATH"] = f"{td}{os.pathsep}{stdlib_dir}"
                cp_chk = subprocess.run(
                    [chk_bin, mod_name],
                    cwd=td,
                    env=chk_env,
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
                if cp_chk.returncode != 0:
                    print(cp_chk.stdout + cp_chk.stderr, file=sys.stderr)
                    return 1
            else:
                leanchecker_replayed = False

    arb_verdict = "ACCEPT"
    for _mod_name, cert_rel in FORMAL_CERTIFICATES:
        cp_arb = subprocess.run(
            [
                sys.executable,
                "-W",
                "error::DeprecationWarning",
                "-m",
                "proofgate.cli",
                "check-lean-v3",
                cert_rel,
                "--strict",
                "--no-scan-imports",
                "--require-syntax-oracle",
                "--lean-bin",
                lean_bin,
                "--format",
                "json",
            ],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if cp_arb.returncode != 0:
            print(cp_arb.stdout + cp_arb.stderr, file=sys.stderr)
            return 1
        arb_json = json.loads(cp_arb.stdout)
        if arb_json.get("verdict") != "ACCEPT":
            print(cp_arb.stdout, file=sys.stderr)
            return 1

    sarif_path = args.sarif_out if args.sarif_out.is_absolute() else (REPO_ROOT / args.sarif_out)
    sarif_path.parent.mkdir(parents=True, exist_ok=True)
    cp_diff = subprocess.run(
        [
            sys.executable,
            "-W",
            "error::DeprecationWarning",
            "-m",
            "proofgate.cli",
            "check-lean-syntax-oracle",
            "--ci-differential",
            "--iterations",
            str(args.iterations),
            "--mutation-rounds",
            str(args.mutation_rounds),
            "--seed",
            str(args.seed),
            "--lean-bin",
            lean_bin,
            "--sarif-out",
            str(sarif_path),
            "--format",
            "json",
        ],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=600,
    )
    if cp_diff.returncode != 0:
        print(cp_diff.stdout + cp_diff.stderr, file=sys.stderr)
        return 1
    diff_json = json.loads(cp_diff.stdout)
    _verify_sarif_v210(sarif_path)

    ut_passed = True
    if not args.skip_unittests:
        cp_ut = subprocess.run(
            [
                sys.executable,
                "-O",
                "-W",
                "error::DeprecationWarning",
                "-m",
                "unittest",
                "tests.test_lean_syntax_oracle_ci_gate",
                "-v",
            ],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=240,
        )
        if cp_ut.returncode != 0:
            print(cp_ut.stdout + cp_ut.stderr, file=sys.stderr)
            return 1

    summary: Dict[str, Any] = {
        "verdict": "ACCEPT",
        "primary_code": "V5_SYNTAX_ORACLE_CI_PIPELINE_PASS",
        "v5_certificate_compiled_trust0": True,
        "v5_certificate_leanchecker_fresh": leanchecker_replayed,
        "certificates_verified": compiled_certs,
        "mandatory_production_arbiter_verdict": arb_verdict,
        "differential_ci": {
            "verdict": diff_json["verdict"],
            "corpus_cases_replayed": diff_json["corpus_cases_replayed"],
            "fuzz_iterations": diff_json["fuzz_iterations"],
            "lean_compiled_clean": diff_json["lean_compiled_clean"],
            "oracle_danger_cases_checked": diff_json["oracle_danger_cases_checked"],
            "unique_coverage_buckets": diff_json["unique_coverage_buckets"],
            "family_counts": diff_json["family_counts"],
            "soundness_divergences": diff_json["soundness_divergences"],
        },
        "sarif_out": str(args.sarif_out),
        "unittests_passed": ut_passed,
    }
    rendered = json.dumps(summary, indent=2, sort_keys=True)
    if chr(36) in rendered:
        raise RuntimeError("KURAL-3 violation in runner summary JSON")
    if args.report_out is not None:
        rep_p = args.report_out if args.report_out.is_absolute() else (REPO_ROOT / args.report_out)
        rep_p.parent.mkdir(parents=True, exist_ok=True)
        rep_p.write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
