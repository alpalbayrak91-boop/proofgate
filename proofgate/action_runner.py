"""Docker GitHub Action entrypoint for ProofGate (zero chr(36) environment interface)."""
from __future__ import annotations

import json
import os
from typing import List, Optional, Sequence

from .cli import main as cli_main


def run_from_env(argv: Optional[Sequence[str]] = None) -> int:
    if argv is not None:
        return cli_main(list(argv))

    mode = (os.environ.get("INPUT_MODE") or "check-lean").strip()
    target = (os.environ.get("INPUT_TARGET") or "").strip()
    base_path = (os.environ.get("INPUT_BASE_PATH") or "").strip()
    fmt = (os.environ.get("INPUT_FORMAT") or "json").strip()
    sarif_out = (os.environ.get("INPUT_SARIF_OUT") or "").strip()
    axioms_file = (os.environ.get("INPUT_AXIOMS_FILE") or "").strip()
    zero_chr36 = (os.environ.get("INPUT_ZERO_CHR36_SARIF") or "").strip().lower() in ("1", "true", "yes")
    strict = (os.environ.get("INPUT_STRICT") or "true").strip().lower() in ("1", "true", "yes")

    if mode in ("check-g79", "g79") and target == "--self-test":
        g79_args: List[str] = ["check-g79", "--self-test", "--format", fmt]
        if sarif_out:
            g79_args.extend(["--sarif-out", sarif_out])
        if zero_chr36:
            g79_args.append("--zero-chr36-sarif")
        return cli_main(g79_args)

    if not target:
        print(json.dumps({"verdict": "REJECT", "error": "INPUT_TARGET is required"}))
        return 1

    if mode == "spec-diff":
        if not base_path:
            print(json.dumps({"verdict": "REJECT", "error": "INPUT_BASE_PATH is required for spec-diff"}))
            return 1
        sd_args: List[str] = ["spec-diff", base_path, target, "--format", fmt]
        if axioms_file:
            sd_args.extend(["--axioms-file", axioms_file])
        if sarif_out:
            sd_args.extend(["--sarif-out", sarif_out])
        if zero_chr36:
            sd_args.append("--zero-chr36-sarif")
        return cli_main(sd_args)

    args: List[str] = [mode]
    if mode in ("diff-lean",):
        if not base_path:
            print(json.dumps({"verdict": "REJECT", "error": "INPUT_BASE_PATH is required for diff-lean"}))
            return 1
        args.extend([base_path, target])
    else:
        args.append(target)

    if mode == "check-lean" and strict:
        args.append("--strict")
    if mode == "check-kernel":
        if (os.environ.get("INPUT_FRESH") or "").strip().lower() in ("1", "true", "yes"):
            args.append("--fresh")
        if strict:
            args.append("--also-static-gate")
    if sarif_out:
        if mode == "check-trajectory":
            args.extend(["--sarif", sarif_out])
        elif mode in (
            "check-ocemi-v63", "ocemi-v63",
            "check-ocemi-v64", "ocemi-v64",
            "check-opteqsat-guards", "opteqsat-guards",
            "check-epoch-v2", "epoch-v2",
            "check-g79", "g79",
        ):
            args.extend(["--sarif-out", sarif_out])
    if zero_chr36 and mode in ("check-opteqsat-guards", "opteqsat-guards", "check-epoch-v2", "epoch-v2", "check-g79", "g79"):
        args.append("--zero-chr36-sarif")
    args.extend(["--format", fmt])
    return cli_main(args)


if __name__ == "__main__":
    raise SystemExit(run_from_env())
