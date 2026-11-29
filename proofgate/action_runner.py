"""Docker GitHub Action entrypoint for ProofGate (zero chr(36) environment interface, AST v3.2 hardened, D14 no-downgrade)."""
from __future__ import annotations

import json
import os
import pathlib
from typing import List, Optional, Sequence, Tuple

from .cli import main as cli_main
from .spec_diff_reward_hack_gate import audit_spec_vs_candidate_submission

ALLOWED_ACTION_MODES = frozenset({
    "check-lean",
    "check-ast",
    "check-ast-v3",
    "diff-lean",
    "spec-diff",
    "merkle-root",
    "slsa-attest",
    "eval-agents",
    "check-kernel",
    "check-pg34-ci-v2",
    "check-substance",
    "check-trajectory",
    "check-v131-seal-gate",
    "check-g78-v2",
    "check-v132-seal-gate",
})

ALLOWED_ACTION_FORMATS = frozenset({"json", "sarif", "junit", "promptfoo"})

SARIF_OUT_MODES = frozenset({
    "check-lean",
    "check-ast",
    "check-ast-v3",
    "diff-lean",
    "check-pg34-ci-v2",
    "check-v131-seal-gate",
    "check-g78-v2",
    "check-v132-seal-gate",
})

ALLOWED_SELF_TEST_MODES = frozenset({
    "check-v131-seal-gate",
    "check-g78-v2",
    "check-v132-seal-gate",
})


def _reject_json(code: str, error: str) -> int:
    clean_err = error.replace(chr(36), "USD_")
    print(json.dumps({"verdict": "REJECT", "primary_code": code, "violations": [code], "error": clean_err}, ensure_ascii=False))
    return 1


def _parse_strict_bool(raw: Optional[str], *, default: bool) -> Tuple[Optional[bool], Optional[str]]:
    """Fail-closed boolean parser for GitHub Action environment inputs."""
    if raw is None or not raw.strip():
        return default, None
    val = raw.strip().lower()
    if val in ("1", "true", "yes"):
        return True, None
    if val in ("0", "false", "no"):
        return False, None
    return None, f"Invalid boolean flag value: {raw!r} (expected true/false/1/0/yes/no)"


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


def _parse_tcp_port(raw: Optional[str]) -> Tuple[Optional[int], Optional[str]]:
    """Validate TCP port strictly in [1, 65535]."""
    val = (raw or "").strip()
    if not val.isdigit():
        return None, f"Invalid TCP port: {raw!r}"
    port = int(val)
    if port < 1 or port > 65535:
        return None, f"TCP port out of range [1, 65535]: {port}"
    return port, None


def run_from_env(argv: Optional[Sequence[str]] = None) -> int:
    if argv is not None:
        return cli_main(list(argv))

    target_pre = (os.environ.get("INPUT_TARGET") or "").strip()
    if not target_pre and (os.environ.get("PROOFGATE_SERVE_HTTP") == "1" or os.environ.get("K_SERVICE")):
        port, port_err = _parse_tcp_port(os.environ.get("PORT", "8080"))
        if port is None:
            return _reject_json("REJECT_INVALID_PORT", port_err or "Invalid PORT")
        from .bhdago_dag_sarif_gate import serve_proofgate_bhdago_cloudrun
        serve_proofgate_bhdago_cloudrun(host="0.0.0.0", port=port)
        return 0

    mode = (os.environ.get("INPUT_MODE") or "check-lean").strip()
    if mode not in ALLOWED_ACTION_MODES:
        return _reject_json("REJECT_UNKNOWN_ACTION_MODE", f"Unsupported INPUT_MODE: {mode!r}")

    fmt = (os.environ.get("INPUT_FORMAT") or "json").strip()
    if fmt not in ALLOWED_ACTION_FORMATS:
        return _reject_json("REJECT_UNKNOWN_ACTION_FORMAT", f"Unsupported INPUT_FORMAT: {fmt!r}")

    strict, strict_err = _parse_strict_bool(os.environ.get("INPUT_STRICT"), default=True)
    if strict is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", strict_err or "Invalid INPUT_STRICT")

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

    if mode in ALLOWED_SELF_TEST_MODES and target == "--self-test":
        st_args: List[str] = [mode, "--self-test", "--format", fmt]
        if sarif_out and mode in SARIF_OUT_MODES:
            st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(st_args)

    if mode == "check-pg34-ci-v2" and target == "--self-test":
        pg34_args: List[str] = ["check-pg34-ci-v2", "--self-test", "--format", fmt]
        if fresh:
            pg34_args.append("--fresh")
        if sarif_out:
            pg34_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(pg34_args)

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
    if mode == "diff-lean":
        if not base_path:
            return _reject_json("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH is required for diff-lean")
        args.extend([base_path, target])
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
