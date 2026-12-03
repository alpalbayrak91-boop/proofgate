# SPDX-License-Identifier: MIT
"""ProofGate ActionRunner v2.0.0 Hardened Gate (PG-ACT-V2-D1..D6 Closure).

KONU-3-LEAN4-META-DENETIM deliverable closing 6 live structural bypasses reproduced
on `proofgate/action_runner.py` (Core v1.8 Trilogy-3):
  - D1: argv fast-path SystemExit(0) bypass, bool return-code coercion (False -> 0),
        and uncaught CLI exception traceback leak.
  - D2: Non-ASCII / signed / underscored PORT smuggling (+8080, 8_080, Unicode digits)
        and Cloud Run K_SERVICE / PROOFGATE_SERVE_HTTP vs INPUT_TARGET conflict.
  - D3: Path traversal (..), null-byte / control-char injection, workspace escape,
        and silent drop of INPUT_SARIF_OUT on non-SARIF modes.
  - D4: Mode/format matrix incompatibility (e.g. spec-diff + sarif silently ignored)
        and unvalidated INPUT_STRICT drift.
  - D5: spec-diff self-diff aliasing (identical canonical path or inode via symlink/
        hardlink), non-regular file read, and unbounded file-size DoS.
  - D6: Unauthorized --self-test green CI spoof and empty-target DriftWatch bypass.

Zero external dependencies, zero chr(36) bytes, bit-exact Pure-AST 6-ring
supermodular gate mirrored in `formal/ProofGateActionRunnerV2HardenedSoundness.lean`.
"""
from __future__ import annotations

import hashlib
import json
import os
import pathlib
import stat
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

from .cli import main as cli_main
from .spec_diff_reward_hack_v4_hardened_gate import audit_spec_vs_candidate_submission_v4 as audit_spec_vs_candidate_submission

MAX_SPEC_DIFF_BYTES: int = 2 * 1024 * 1024  # 2 MiB fail-closed read cap

MODE_ALLOWED_FORMATS_V2: Dict[str, frozenset[str]] = {
    "check-lean": frozenset({"json", "sarif", "junit"}),
    "check-ast": frozenset({"json", "sarif", "junit"}),
    "diff-lean": frozenset({"json", "sarif", "junit"}),
    "spec-diff": frozenset({"json"}),
    "check-spec-diff-v3": frozenset({"json", "sarif", "junit"}),
    "spec-diff-v3": frozenset({"json", "sarif", "junit"}),
    "check-spec-diff-v4": frozenset({"json", "sarif", "junit"}),
    "spec-diff-v4": frozenset({"json", "sarif", "junit"}),
    "merkle-root": frozenset({"json"}),
    "slsa-attest": frozenset({"json"}),
    "eval-agents": frozenset({"json", "junit", "promptfoo"}),
    "synth-bhdago-dag": frozenset({"json", "sarif"}),
    "synth-dagcost-kbc-sql3vl": frozenset({"json", "sarif"}),
    "check-caliburn-crc": frozenset({"json", "sarif"}),
    "check-opteqsat-isospec": frozenset({"json", "sarif"}),
    "check-leakspec-opteqsat-ci": frozenset({"json", "sarif"}),
    "check-leakspec-vas-v04": frozenset({"json", "sarif"}),
    "check-proofdist-cache": frozenset({"json", "sarif"}),
    "check-g45-autoip": frozenset({"json", "sarif"}),
    "check-g46-guardaware": frozenset({"json", "sarif"}),
    "check-specguard-v2": frozenset({"json", "sarif"}),
    "check-driftwatch-v5": frozenset({"json", "sarif"}),
    "check-g29-claimcert": frozenset({"json", "sarif"}),
    "check-v114-strict-receipt": frozenset({"json", "sarif"}),
    "check-harness-rpc-durable": frozenset({"json", "sarif"}),
    "check-pg34-v3": frozenset({"json", "sarif"}),
    "check-compass-g27": frozenset({"json", "sarif"}),
    "check-compass-g28": frozenset({"json", "sarif"}),
    "check-eg-frontier-pg02": frozenset({"json", "sarif"}),
    "check-ocemi-v63": frozenset({"json", "sarif", "junit"}),
    "check-ocemi-v64": frozenset({"json", "sarif", "junit"}),
    "check-ocemi-v65": frozenset({"json", "sarif", "junit"}),
    "check-decl-axiom-parity": frozenset({"json"}),
}

ALLOWED_ACTION_MODES_V2: frozenset[str] = frozenset(MODE_ALLOWED_FORMATS_V2.keys())

ALLOWED_SELF_TEST_MODES_V2: frozenset[str] = frozenset({
    "check-opteqsat-isospec",
    "check-leakspec-opteqsat-ci",
    "check-leakspec-vas-v04",
    "check-proofdist-cache",
    "check-g45-autoip",
    "check-g46-guardaware",
    "check-specguard-v2",
    "check-g29-claimcert",
    "check-v114-strict-receipt",
    "check-harness-rpc-durable",
    "check-pg34-v3",
    "check-spec-diff-v3",
    "spec-diff-v3",
    "check-spec-diff-v4",
    "spec-diff-v4",
    "check-compass-g27",
    "check-compass-g28",
    "check-eg-frontier-pg02",
    "check-ocemi-v63",
    "check-ocemi-v64",
    "check-ocemi-v65",
})

SARIF_OUT_MODES_V2: frozenset[str] = frozenset({
    "check-lean",
    "check-ast",
    "diff-lean",
    "check-g29-claimcert",
    "check-driftwatch-v5",
    "check-g46-guardaware",
    "check-specguard-v2",
    "check-v114-strict-receipt",
    "check-harness-rpc-durable",
    "check-pg34-v3",
    "check-spec-diff-v3",
    "spec-diff-v3",
    "check-spec-diff-v4",
    "spec-diff-v4",
    "check-compass-g27",
    "check-compass-g28",
    "check-eg-frontier-pg02",
    "check-ocemi-v63",
    "check-ocemi-v64",
    "check-ocemi-v65",
})

ALLOWED_ACTION_FORMATS_V2: frozenset[str] = frozenset({"json", "sarif", "junit", "promptfoo"})

_FORBIDDEN_HELP_FLAGS: frozenset[str] = frozenset({"-h", "--help", "-V", "--version"})


def _emit_reject_v2(code: str, error: str) -> int:
    payload = {
        "verdict": "REJECT",
        "primary_code": code,
        "violations": [code],
        "error": error,
        "runner_version": "action_runner_v2.0.0",
    }
    print(json.dumps(payload, ensure_ascii=False, sort_keys=True))
    return 1


def parse_strict_bool_v2(
    raw: Optional[str],
    *, default: bool = True,
) -> Tuple[Optional[bool], Optional[str]]:
    """Fail-closed ASCII tri-state boolean parser (PG-ACT-V2-D2)."""
    if raw is None or not raw.strip():
        return default, None
    if any(ord(ch) < 32 or ord(ch) > 126 for ch in raw):
        return None, "Non-ASCII or control character in boolean flag"
    val = raw.strip().lower()
    if val in ("1", "true", "yes"):
        return True, None
    if val in ("0", "false", "no"):
        return False, None
    return None, f"Invalid strict boolean value: {raw!r}"


def parse_tcp_port_v2(raw: Optional[str]) -> Tuple[Optional[int], Optional[str]]:
    """Strict ASCII decimal TCP port parser enforcing [1, 65535] without sign/leading-zero/Unicode (PG-ACT-V2-D2)."""
    txt = "8080" if raw is None else raw.strip()
    if not txt or len(txt) > 5:
        return None, f"Invalid PORT length: {raw!r}"
    if txt[0] == "0":
        return None, f"PORT must not have leading zero: {raw!r}"
    for ch in txt:
        if ch < "0" or ch > "9":
            return None, f"PORT must contain only ASCII digits 0-9: {raw!r}"
    port = int(txt)
    if port < 1 or port > 65535:
        return None, f"PORT out of TCP range [1, 65535]: {port}"
    return port, None


def validate_safe_path_v2(
    raw_path: str,
    field_name: str,
    *, workspace_root: Optional[pathlib.Path] = None,
) -> Tuple[Optional[pathlib.Path], Optional[str]]:
    """Reject leading dash, null/control bytes, '..' traversal, and workspace escape (PG-ACT-V2-D3)."""
    if not raw_path:
        return None, f"{field_name} is empty"
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in raw_path):
        return None, f"{field_name} contains control or null character"
    if raw_path.startswith("-"):
        return None, f"{field_name} must not start with '-'"
    if "\\" in raw_path:
        return None, f"{field_name} must not contain backslash separators"
    p = pathlib.Path(raw_path)
    if ".." in p.parts:
        return None, f"{field_name} contains parent-directory traversal '..'"
    if workspace_root is not None:
        root_res = workspace_root.resolve()
        cand_res = (root_res / p).resolve() if not p.is_absolute() else p.resolve()
        try:
            cand_res.relative_to(root_res)
        except ValueError:
            return None, f"{field_name} escapes workspace_root"
        return cand_res, None
    return p, None


def safe_invoke_cli_v2(
    cmd_args: Sequence[str],
    *, cli_fn: Callable[[List[str]], Any] = cli_main,
) -> int:
    """Fail-closed CLI invoker blocking bool coercion, SystemExit(0), and uncaught exceptions (PG-ACT-V2-D1)."""
    arg_list = list(cmd_args)
    if not arg_list:
        return _emit_reject_v2("REJECT_ACTION_EMPTY_ARGV", "CLI argv must be non-empty")
    if any(tok in _FORBIDDEN_HELP_FLAGS for tok in arg_list):
        return _emit_reject_v2("REJECT_ACTION_HELP_FLAG_BYPASS", "Help/version flags are forbidden in CI gate")
    try:
        rc = cli_fn(arg_list)
    except SystemExit as exc:
        code = exc.code
        if isinstance(code, bool):
            return _emit_reject_v2("REJECT_ACTION_BOOL_SYSTEM_EXIT", f"Boolean SystemExit({code!r}) rejected")
        if isinstance(code, int):
            if code == 0:
                return _emit_reject_v2("REJECT_ACTION_UNEXPECTED_SYSTEM_EXIT", "CLI terminated early via SystemExit(0)")
            return code if code > 0 else 1
        return _emit_reject_v2("REJECT_ACTION_NON_INT_SYSTEM_EXIT", f"Non-integer SystemExit({code!r}) rejected")
    except Exception as exc:
        return _emit_reject_v2("REJECT_ACTION_UNHANDLED_EXCEPTION", f"CLI raised {type(exc).__name__}: {exc}")

    if isinstance(rc, bool) or not isinstance(rc, int) or rc < 0:
        return _emit_reject_v2("REJECT_ACTION_INVALID_RETURN_CODE", f"Invalid CLI return code: {rc!r}")
    return rc


def audit_spec_diff_files_v2(
    base_path: pathlib.Path,
    cand_path: pathlib.Path,
    *, max_bytes: int = MAX_SPEC_DIFF_BYTES,
) -> int:
    """Fail-closed spec-diff file reader blocking self-alias/symlink-identity and oversize/non-regular files (PG-ACT-V2-D5)."""
    try:
        base_res = base_path.resolve(strict=True)
        cand_res = cand_path.resolve(strict=True)
        st_base = os.stat(base_res)
        st_cand = os.stat(cand_res)
    except OSError as exc:
        return _emit_reject_v2("REJECT_SPEC_DIFF_IO_ERROR", f"Failed to stat spec-diff inputs: {exc}")

    if not stat.S_ISREG(st_base.st_mode) or not stat.S_ISREG(st_cand.st_mode):
        return _emit_reject_v2("REJECT_SPEC_DIFF_NON_REGULAR_FILE", "spec-diff inputs must be regular files")

    if base_res == cand_res or (st_base.st_dev == st_cand.st_dev and st_base.st_ino == st_cand.st_ino):
        return _emit_reject_v2(
            "REJECT_SPEC_DIFF_SELF_ALIAS",
            "INPUT_BASE_PATH and INPUT_TARGET resolve to the same canonical file/inode",
        )

    if st_base.st_size > max_bytes or st_cand.st_size > max_bytes:
        return _emit_reject_v2(
            "REJECT_SPEC_DIFF_FILE_TOO_LARGE",
            f"spec-diff file exceeds max_bytes={max_bytes}",
        )

    try:
        base_src = base_res.read_text(encoding="utf-8")
        cand_src = cand_res.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return _emit_reject_v2("REJECT_SPEC_DIFF_IO_ERROR", f"Failed to read spec-diff inputs: {exc}")

    res = audit_spec_vs_candidate_submission(base_src, cand_src)
    if not isinstance(res, dict):
        return _emit_reject_v2("REJECT_SPEC_DIFF_MALFORMED_RESULT", "spec-diff returned non-dict result")
    print(json.dumps(res, indent=2, ensure_ascii=False, sort_keys=True))
    return 0 if res.get("verdict") == "FAITHFUL_PASS" else 1


def run_from_env_v2(
    argv: Optional[Sequence[str]] = None,
    *,
    environ: Optional[Mapping[str, str]] = None,
    workspace_root: Optional[pathlib.Path] = None,
    cli_fn: Callable[[List[str]], Any] = cli_main,
) -> int:
    """Hardened ProofGate ActionRunner v2.0.0 entrypoint closing PG-ACT-V2-D1..D6."""
    if argv is not None:
        return safe_invoke_cli_v2(argv, cli_fn=cli_fn)

    env = os.environ if environ is None else environ
    raw_target = env.get("INPUT_TARGET") or ""
    target = raw_target.strip()

    serve_http_raw = env.get("PROOFGATE_SERVE_HTTP")
    serve_http, serve_err = parse_strict_bool_v2(serve_http_raw, default=False)
    if serve_err is not None:
        return _emit_reject_v2("REJECT_INVALID_SERVE_HTTP_FLAG", serve_err)
    k_service = (env.get("K_SERVICE") or "").strip()

    if (serve_http or bool(k_service)) and target:
        return _emit_reject_v2(
            "REJECT_ACTION_HTTP_CLI_CONFLICT",
            "HTTP server env (PROOFGATE_SERVE_HTTP/K_SERVICE) conflicts with non-empty INPUT_TARGET",
        )

    if not target and (serve_http or bool(k_service)):
        port, port_err = parse_tcp_port_v2(env.get("PORT", "8080"))
        if port is None:
            return _emit_reject_v2("REJECT_INVALID_PORT", port_err or "Invalid PORT")
        from .bhdago_dag_sarif_gate import serve_proofgate_bhdago_cloudrun

        serve_proofgate_bhdago_cloudrun(host="0.0.0.0", port=port)
        return 0

    mode = (env.get("INPUT_MODE") or "check-lean").strip()
    if mode not in ALLOWED_ACTION_MODES_V2:
        return _emit_reject_v2("REJECT_UNKNOWN_ACTION_MODE", f"Unsupported INPUT_MODE: {mode!r}")

    fmt = (env.get("INPUT_FORMAT") or "json").strip()
    if fmt not in ALLOWED_ACTION_FORMATS_V2:
        return _emit_reject_v2("REJECT_UNKNOWN_ACTION_FORMAT", f"Unsupported INPUT_FORMAT: {fmt!r}")
    if fmt not in MODE_ALLOWED_FORMATS_V2[mode]:
        return _emit_reject_v2(
            "REJECT_ACTION_INCOMPATIBLE_FORMAT",
            f"INPUT_FORMAT={fmt!r} is incompatible with INPUT_MODE={mode!r}",
        )

    strict, strict_err = parse_strict_bool_v2(env.get("INPUT_STRICT"), default=True)
    if strict is None:
        return _emit_reject_v2("REJECT_INVALID_STRICT_FLAG", strict_err or "Invalid INPUT_STRICT")

    allow_self_test, ast_err = parse_strict_bool_v2(env.get("PROOFGATE_ALLOW_SELF_TEST"), default=False)
    if ast_err is not None:
        return _emit_reject_v2("REJECT_INVALID_SELF_TEST_FLAG", ast_err)

    raw_sarif_out = env.get("INPUT_SARIF_OUT") or ""
    sarif_out = raw_sarif_out.strip()
    sarif_path: Optional[pathlib.Path] = None
    if sarif_out:
        if mode not in SARIF_OUT_MODES_V2:
            return _emit_reject_v2(
                "REJECT_ACTION_SARIF_UNSUPPORTED_FOR_MODE",
                f"INPUT_SARIF_OUT is not supported for INPUT_MODE={mode!r}",
            )
        sarif_path, sarif_err = validate_safe_path_v2(raw_sarif_out, "INPUT_SARIF_OUT", workspace_root=workspace_root)
        if sarif_err is not None:
            return _emit_reject_v2("REJECT_ACTION_UNSAFE_PATH", sarif_err)

    if target == "--self-test":
        if mode not in ALLOWED_SELF_TEST_MODES_V2:
            return _emit_reject_v2("REJECT_ACTION_OPTION_INJECTION", f"--self-test not allowed for mode={mode!r}")
        if not allow_self_test:
            return _emit_reject_v2(
                "REJECT_ACTION_SELFTEST_NOT_AUTHORIZED",
                "INPUT_TARGET=--self-test requires explicit PROOFGATE_ALLOW_SELF_TEST=1",
            )
        cmd_args = [mode, "--self-test", "--format", fmt]
        if sarif_path is not None:
            cmd_args.extend(["--sarif-out", str(sarif_path)])
        return safe_invoke_cli_v2(cmd_args, cli_fn=cli_fn)

    if mode == "check-driftwatch-v5" and not target:
        if not allow_self_test:
            return _emit_reject_v2(
                "REJECT_MISSING_TARGET",
                "check-driftwatch-v5 empty target requires PROOFGATE_ALLOW_SELF_TEST=1",
            )
        cmd_args = [mode, "--format", fmt]
        if sarif_path is not None:
            cmd_args.extend(["--sarif-out", str(sarif_path)])
        return safe_invoke_cli_v2(cmd_args, cli_fn=cli_fn)

    if not target:
        return _emit_reject_v2("REJECT_MISSING_TARGET", "INPUT_TARGET is required")

    target_path, target_err = validate_safe_path_v2(raw_target, "INPUT_TARGET", workspace_root=workspace_root)
    if target_err is not None or target_path is None:
        return _emit_reject_v2("REJECT_ACTION_UNSAFE_PATH", target_err or "Invalid INPUT_TARGET")

    raw_base_path = env.get("INPUT_BASE_PATH") or ""
    base_path_str = raw_base_path.strip()
    base_path_obj: Optional[pathlib.Path] = None
    if base_path_str:
        base_path_obj, base_err = validate_safe_path_v2(raw_base_path, "INPUT_BASE_PATH", workspace_root=workspace_root)
        if base_err is not None:
            return _emit_reject_v2("REJECT_ACTION_UNSAFE_PATH", base_err)

    if mode == "spec-diff":
        if base_path_obj is None:
            return _emit_reject_v2("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH is required for spec-diff")
        return audit_spec_diff_files_v2(base_path_obj, target_path)

    args: List[str] = [mode]
    if mode in ("diff-lean", "check-spec-diff-v3", "spec-diff-v3", "check-spec-diff-v4", "spec-diff-v4"):
        if base_path_obj is None:
            return _emit_reject_v2("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH is required for diff-lean")
        args.extend([str(base_path_obj), str(target_path)])
    else:
        args.append(str(target_path))

    if mode == "check-lean" and strict:
        args.append("--strict")
    elif mode == "check-opteqsat-isospec" and not strict:
        args.append("--no-strict")
    if sarif_path is not None:
        args.extend(["--sarif-out", str(sarif_path)])
    args.extend(["--format", fmt])
    return safe_invoke_cli_v2(args, cli_fn=cli_fn)


def proofgate_action_runner_v2_6ring_gate_bps(
    r1: int,
    r2: int,
    r3: int,
    r4: int,
    r5: int,
    r6: int,
) -> int:
    """Pure-AST zero-call, zero-attr, zero-FloorDiv, zero-loop 6-ring supermodular gate (bps).

    Bit-exact mirror of `ProofGateActionRunnerV2Hardened.actionRunnerV2GateBps`:
      - OOD or bool -> -31400 bps
      - Any ring < 60 -> -27400 bps
      - Pass [60..100]^6 -> [5400..65400] bps (Lock-80 = 30600 bps)
      - Separation gap >= 32800 bps, unit step >= 170 bps, 6-cycle mixed Hessian = +2 bps.
    """
    if (
        (r1 is True) or (r1 is False)
        or (r2 is True) or (r2 is False)
        or (r3 is True) or (r3 is False)
        or (r4 is True) or (r4 is False)
        or (r5 is True) or (r5 is False)
        or (r6 is True) or (r6 is False)
    ):
        return -31400
    if (
        (r1 < 0) or (r1 > 100)
        or (r2 < 0) or (r2 > 100)
        or (r3 < 0) or (r3 > 100)
        or (r4 < 0) or (r4 > 100)
        or (r5 < 0) or (r5 > 100)
        or (r6 < 0) or (r6 > 100)
    ):
        return -31400
    if (r1 < 60) or (r2 < 60) or (r3 < 60) or (r4 < 60) or (r5 < 60) or (r6 < 60):
        return -27400
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    d6 = r6 - 60
    return (
        5400
        + 170 * (d1 + d2 + d3 + d4 + d5 + d6)
        + 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)
    )


def compute_action_runner_v2_cert_sha256(summary: Mapping[str, Any]) -> str:
    canon = json.dumps(dict(summary), sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()
