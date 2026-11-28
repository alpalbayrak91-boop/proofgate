"""Docker GitHub Action & Cloud Run /v2 HTTP Entrypoint for ProofGate (zero chr(36))."""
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
    "diff-lean",
    "spec-diff",
    "merkle-root",
    "slsa-attest",
    "eval-agents",
    "tvg-audit",
    "heat-vendi-audit",
})

ALLOWED_SELF_TEST_MODES = frozenset({
    "tvg-audit",
    "heat-vendi-audit",
})

SARIF_OUT_MODES = frozenset({
    "check-lean",
    "check-ast",
    "diff-lean",
    "tvg-audit",
    "heat-vendi-audit",
})

ALLOWED_ACTION_FORMATS = frozenset({"json", "sarif", "junit", "promptfoo"})


def _reject_json(code: str, error: str) -> int:
    clean = str(error).replace(chr(36), "USD")
    print(json.dumps({"verdict": "REJECT", "primary_code": code, "violations": [code], "error": clean}, ensure_ascii=False))
    return 1


def _parse_strict_bool(raw: Optional[str]) -> Tuple[Optional[bool], Optional[str]]:
    if raw is None or not raw.strip():
        return True, None
    val = raw.strip().lower()
    if val in ("1", "true", "yes"):
        return True, None
    if val in ("0", "false", "no"):
        return False, None
    return None, f"Invalid INPUT_STRICT boolean value: {raw!r}"


def _parse_tcp_port(raw: Optional[str]) -> Tuple[Optional[int], Optional[str]]:
    txt = (raw if raw is not None else "8080").strip()
    try:
        port = int(txt)
    except ValueError:
        return None, f"Invalid PORT integer: {raw!r}"
    if port < 1 or port > 65535:
        return None, f"PORT out of TCP range [1, 65535]: {port}"
    return port, None


def _invoke_cli_safe(cmd_args: List[str]) -> int:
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

    target = (os.environ.get("INPUT_TARGET") or "").strip()
    if not target and (os.environ.get("PROOFGATE_SERVE_HTTP") == "1" or os.environ.get("K_SERVICE")):
        port, port_err = _parse_tcp_port(os.environ.get("PORT", "8080"))
        if port is None:
            return _reject_json("REJECT_INVALID_PORT", port_err or "Invalid PORT")
        from .live_v2_tvg_server import serve_proofgate_v2_tvg_cloudrun

        serve_proofgate_v2_tvg_cloudrun(host="0.0.0.0", port=port)
        return 0

    mode = (os.environ.get("INPUT_MODE") or "check-lean").strip()
    if mode not in ALLOWED_ACTION_MODES:
        return _reject_json("REJECT_UNKNOWN_ACTION_MODE", f"Unsupported INPUT_MODE: {mode!r}")

    fmt = (os.environ.get("INPUT_FORMAT") or "json").strip()
    if fmt not in ALLOWED_ACTION_FORMATS:
        return _reject_json("REJECT_UNKNOWN_ACTION_FORMAT", f"Unsupported INPUT_FORMAT: {fmt!r}")

    strict, strict_err = _parse_strict_bool(os.environ.get("INPUT_STRICT"))
    if strict is None:
        return _reject_json("REJECT_INVALID_STRICT_FLAG", strict_err or "Invalid INPUT_STRICT")

    base_path = (os.environ.get("INPUT_BASE_PATH") or "").strip()
    sarif_out = (os.environ.get("INPUT_SARIF_OUT") or "").strip()
    if sarif_out.startswith("-"):
        return _reject_json("REJECT_ACTION_OPTION_INJECTION", "INPUT_SARIF_OUT must not start with '-'")

    if mode in ALLOWED_SELF_TEST_MODES and target in ("", "--self-test"):
        cmd_args = [mode, "--self-test", "--format", fmt]
        if sarif_out and mode in SARIF_OUT_MODES:
            cmd_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(cmd_args)

    if not target:
        return _reject_json("REJECT_MISSING_TARGET", "INPUT_TARGET is required")
    if target.startswith("-"):
        return _reject_json("REJECT_ACTION_OPTION_INJECTION", "INPUT_TARGET must not start with '-'")
    if base_path.startswith("-"):
        return _reject_json("REJECT_ACTION_OPTION_INJECTION", "INPUT_BASE_PATH must not start with '-'")

    if mode == "spec-diff":
        if not base_path:
            return _reject_json("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH is required for spec-diff")
        base_src = pathlib.Path(base_path).read_text(encoding="utf-8")
        cand_src = pathlib.Path(target).read_text(encoding="utf-8")
        res = audit_spec_vs_candidate_submission(base_src, cand_src)
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("verdict") == "FAITHFUL_PASS" else 1

    args: List[str] = [mode]
    if mode == "diff-lean":
        if not base_path:
            return _reject_json("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH is required for diff-lean")
        args.extend([base_path, target])
    else:
        args.append(target)

    if mode == "check-lean" and strict:
        args.append("--strict")
    if sarif_out and mode in SARIF_OUT_MODES:
        args.extend(["--sarif-out", sarif_out])
    args.extend(["--format", fmt])
    return _invoke_cli_safe(args)


if __name__ == "__main__":
    raise SystemExit(run_from_env())
