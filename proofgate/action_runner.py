# SPDX-License-Identifier: MIT
"""Docker GitHub Action entrypoint for ProofGate (zero chr(36) environment interface, AST v3.2 hardened, D14 no-downgrade)."""
from __future__ import annotations

import json
import os
import pathlib
from typing import List, Optional, Sequence, Tuple

from .cli import main as cli_main
from .spec_diff_reward_hack_v4_hardened_gate import audit_spec_vs_candidate_submission_v4 as audit_spec_vs_candidate_submission

ALLOWED_ACTION_MODES = frozenset({
    "check-lean",
    "check-lean-v3",
    "check-ast",
    "check-ast-v3",
    "check-reporeuse",
    "check-clique-unroll",
    "check-g77",
    "check-sfdr-v210",
    "check-pg34-ci-v2",
    "diff-lean",
    "check-spec-diff-v3",
    "spec-diff-v3",
    "check-spec-diff-v4",
    "spec-diff-v4",
    "spec-diff",
    "check-spec-diff-v3",
    "spec-diff-v3",
    "check-spec-diff-v4",
    "spec-diff-v4",
    "merkle-root",
    "slsa-attest",
    "eval-agents",
    "check-agent-eval-v3",
    "agent-eval-v3",
    "check-kernel",
    "check-substance",
    "check-trajectory",
    "check-g77",
    "check-harness-rpc-durable",
    "check-g46-guardaware",
    "check-v270-bartleby",
    "tvg-audit",
    "heat-vendi-audit",
    "check-g72",
    "check-g96",
    "g96",
    "check-decl-axiom-parity",
    "check-ast-ffsm",
    "ast-ffsm",
    "check-lsvas",
    "lsvas",
    "check-compass-g31",
    "compass-g31",
    "g31",
    "check-rover-tw4",
    "rover-tw4",
    "tw4-dp",
    "check-loader-vacuous-skip",
    "loader-vacuous-skip",
    "lgv-audit",
    "check-meta-v2",
    "meta-v2",
    "check-dr47",
    "check-lean-deadend",
    "scan-lean-deadend",
    "lean-deadend",
    "check-bha-whittle",
    "bha-whittle",
    "check-g67",
    "check-packhallu",
    "g67",
    "packhallu",
})

ALLOWED_ACTION_FORMATS = frozenset({"json", "sarif", "junit", "promptfoo"})

SARIF_OUT_MODES = frozenset({
    "check-lean",
    "eval-agents",
    "check-agent-eval-v3",
    "agent-eval-v3",
    "check-lean-v3",
    "check-ast",
    "check-ast-v3",
    "check-reporeuse",
    "check-g77",
    "check-sfdr-v210",
    "check-pg34-ci-v2",
    "diff-lean",
    "check-spec-diff-v3",
    "spec-diff-v3",
    "check-spec-diff-v4",
    "spec-diff-v4",
    "check-harness-rpc-durable",
    "check-g46-guardaware",
    "check-v270-bartleby",
    "tvg-audit",
    "heat-vendi-audit",
    "check-g72",
    "check-g96",
    "g96",
    "check-decl-axiom-parity",
    "check-ast-ffsm",
    "ast-ffsm",
    "check-lsvas",
    "lsvas",
    "check-compass-g31",
    "compass-g31",
    "g31",
    "check-rover-tw4",
    "rover-tw4",
    "tw4-dp",
    "check-loader-vacuous-skip",
    "loader-vacuous-skip",
    "lgv-audit",
    "check-meta-v2",
    "meta-v2",
    "check-dr47",
    "check-lean-deadend",
    "scan-lean-deadend",
    "lean-deadend",
    "check-bha-whittle",
    "bha-whittle",
    "check-g67",
    "check-packhallu",
    "g67",
    "packhallu",
})


def _reject_json(code: str, error: str) -> int:
    clean_err = error.replace(chr(36), "USD_")
    print(json.dumps({"verdict": "REJECT", "primary_code": code, "violations": [code], "error": clean_err}, ensure_ascii=False))
    return 1


def _parse_strict_bool(raw: Optional[str], *, default: bool = True) -> Tuple[Optional[bool], Optional[str]]:
    """Fail-closed boolean parser for GitHub Action environment inputs."""
    if raw is None or not raw.strip():
        return default, None
    val = raw.strip().lower()
    if val in ("1", "true", "yes"):
        return True, None
    if val in ("0", "false", "no"):
        return False, None
    return None, f"Invalid boolean flag value: {raw!r} (expected true/false/1/0/yes/no)"


def _parse_tcp_port(raw: Optional[str]) -> Tuple[Optional[int], Optional[str]]:
    """Strict TCP port parser enforcing [1, 65535] (PG-ACT-D2)."""
    txt = (raw if raw is not None else "8080").strip()
    try:
        port = int(txt)
    except ValueError:
        return None, f"Invalid PORT integer: {raw!r}"
    if port < 1 or port > 65535:
        return None, f"PORT out of TCP range [1, 65535]: {port}"
    return port, None


def _invoke_cli_safe(cmd_args: List[str]) -> int:
    """Execute CLI entrypoint while ensuring unexpected SystemExit(0) never yields a false green CI pass."""
    try:
        rc = cli_main(cmd_args)
        return int(rc) if isinstance(rc, int) else 1
    except SystemExit as exc:
        code = exc.code if isinstance(exc.code, int) else 1
        if code == 0:
            return _reject_json("REJECT_ACTION_UNEXPECTED_SYSTEM_EXIT", "CLI terminated early via SystemExit(0)")
        return code


def run_from_env(argv: Optional[Sequence[str]] = None) -> int:
    if argv is not None:
        return cli_main(list(argv))

    mode = (os.environ.get("INPUT_MODE") or "check-lean").strip()
    if mode not in ALLOWED_ACTION_MODES:
        return _reject_json("REJECT_UNKNOWN_ACTION_MODE", f"Unsupported INPUT_MODE: {mode!r}")

    fmt = (os.environ.get("INPUT_FORMAT") or "json").strip()
    if fmt not in ALLOWED_ACTION_FORMATS:
        return _reject_json("REJECT_UNKNOWN_ACTION_FORMAT", f"Unsupported INPUT_FORMAT: {fmt!r}")

    strict, strict_err = _parse_strict_bool(os.environ.get("INPUT_STRICT"), default=True)
    if strict is None:
        return _reject_json("REJECT_INVALID_STRICT_FLAG", strict_err or "Invalid INPUT_STRICT")

    ast_v3, ast_v3_err = _parse_strict_bool(os.environ.get("INPUT_AST_V3"), default=(mode == "check-ast-v3"))
    if ast_v3 is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", ast_v3_err or "Invalid INPUT_AST_V3")

    fresh, fresh_err = _parse_strict_bool(os.environ.get("INPUT_FRESH"), default=False)
    if fresh is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", fresh_err or "Invalid INPUT_FRESH")

    target = (os.environ.get("INPUT_TARGET") or "").strip()
    base_path = (os.environ.get("INPUT_BASE_PATH") or "").strip()
    sarif_out = (os.environ.get("INPUT_SARIF_OUT") or "").strip()

    if sarif_out.startswith("-"):
        return _reject_json("REJECT_ACTION_OPTION_INJECTION", f"INPUT_SARIF_OUT must not start with '-': {sarif_out!r}")
    if "\x00" in sarif_out or ".." in pathlib.PurePosixPath(sarif_out.replace("\\", "/")).parts:
        return _reject_json("REJECT_ACTION_PATH_TRAVERSAL", f"INPUT_SARIF_OUT must not contain path traversal or NUL: {sarif_out!r}")

    ast_selftest_allowed = (mode == "check-ast-v3") or (mode == "check-ast" and bool(ast_v3))
    if ast_selftest_allowed and target == "--self-test":
        cmd_args: List[str] = ["check-ast", "--ast-v3", "--self-test", "--format", fmt]
        if sarif_out:
            cmd_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(cmd_args)

    if mode == "check-pg34-ci-v2" and target == "--self-test":
        pg34_args: List[str] = ["check-pg34-ci-v2", "--self-test", "--format", fmt]
        if fresh:
            pg34_args.append("--fresh")
        if sarif_out:
            pg34_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(pg34_args)

    if mode == "check-g77" and target == "--self-test":
        g77_st_args: List[str] = ["check-g77", "--v2", "--self-test", "--format", fmt]
        if sarif_out:
            g77_st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(g77_st_args)

    if mode == "check-sfdr-v210" and target in ("", "--self-test"):
        sfdr_st_args: List[str] = ["check-sfdr-v210", "--self-test", "--format", fmt]
        if sarif_out:
            sfdr_st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(sfdr_st_args)

    if mode == "check-reporeuse" and target == "--self-test":
        repor_st_args: List[str] = ["check-reporeuse", "--self-test", "--format", fmt]
        if sarif_out:
            repor_st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(repor_st_args)
    if mode in ("check-g46-guardaware", "check-lean-v3", "check-v270-bartleby", "tvg-audit", "heat-vendi-audit", "check-g72", "check-g96", "g96", "check-decl-axiom-parity", "check-ast-ffsm", "ast-ffsm", "check-lsvas", "lsvas", "check-compass-g31", "compass-g31", "g31", "check-rover-tw4", "rover-tw4", "tw4-dp", "check-loader-vacuous-skip", "loader-vacuous-skip", "lgv-audit", "check-meta-v2", "meta-v2", "check-dr47", "check-lean-deadend", "scan-lean-deadend", "lean-deadend", "check-spec-diff-v3", "spec-diff-v3", "check-spec-diff-v4", "spec-diff-v4", "check-bha-whittle", "bha-whittle", "check-g67", "check-packhallu", "g67", "packhallu", "eval-agents", "check-agent-eval-v3", "agent-eval-v3") and target == "--self-test":
        st_args: List[str] = [mode, "--self-test", "--format", fmt]
        if sarif_out:
            st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(st_args)


    if not target:
        return _reject_json("REJECT_MISSING_TARGET", "INPUT_TARGET is required")
    if target.startswith("-"):
        return _reject_json("REJECT_ACTION_OPTION_INJECTION", f"INPUT_TARGET must not start with '-': {target!r}")
    if base_path.startswith("-"):
        return _reject_json("REJECT_ACTION_OPTION_INJECTION", f"INPUT_BASE_PATH must not start with '-': {base_path!r}")

    if mode == "spec-diff":
        if not base_path:
            return _reject_json("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH is required for spec-diff")
        try:
            base_src = pathlib.Path(base_path).read_text(encoding="utf-8")
            cand_src = pathlib.Path(target).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _reject_json("REJECT_SPEC_DIFF_IO_ERROR", f"Failed to read spec-diff inputs: {exc}")
        res = audit_spec_vs_candidate_submission(base_src, cand_src)
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("verdict") == "FAITHFUL_PASS" else 1

    args: List[str] = ["check-ast" if mode == "check-ast-v3" else mode]
    if mode in ("diff-lean", "check-spec-diff-v3", "spec-diff-v3", "check-spec-diff-v4", "spec-diff-v4"):
        if not base_path:
            return _reject_json("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH is required for diff-lean")
        args.extend([base_path, target])
    elif mode == "check-g72":
        if not base_path:
            return _reject_json("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH (--spec) is required for check-g72")
        args.extend(["--spec", base_path, "--test", target])
    elif mode == "check-reporeuse":
        if base_path:
            args.extend(["--incumbent", base_path])
        args.append(target)
    else:
        args.append(target)

    if mode == "check-ast-v3" or (mode == "check-ast" and ast_v3):
        args.append("--ast-v3")
    if mode == "check-lean" and strict:
        args.append("--strict")
    if mode == "check-kernel":
        if fresh:
            args.append("--fresh")
        if strict:
            args.append("--also-static-gate")
    if mode == "check-pg34-ci-v2":
        if fresh:
            args.append("--fresh")
        if strict and base_path:
            args.extend(["--base-lean", base_path])
    if sarif_out and mode in SARIF_OUT_MODES:
        args.extend(["--sarif-out", sarif_out])
    args.extend(["--format", fmt])
    return _invoke_cli_safe(args)


if __name__ == "__main__":
    raise SystemExit(run_from_env())
