"""Docker GitHub Action entrypoint for ProofGate (zero chr(36) environment interface, AST v3.2 hardened, D14 no-downgrade, INV-10 & KONU-5 CI quota)."""
from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
import pathlib
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from .cli import main as cli_main
from .spec_diff_reward_hack_gate import audit_spec_vs_candidate_submission

ALLOWED_ACTION_MODES = frozenset({
    "check-lean",
    "check-lean-v3",
    "check-inv10",
    "check-ci-quota",
    "check-ast",
    "check-ast-v3",
    "check-reporeuse",
    "check-clique-unroll",
    "check-g77",
    "check-g46-guardaware",
    "check-harness-rpc-durable",
    "check-sfdr-v210",
    "check-pg34-ci-v2",
    "diff-lean",
    "spec-diff",
    "merkle-root",
    "slsa-attest",
    "eval-agents",
    "check-kernel",
    "check-substance",
    "check-trajectory",
})

ALLOWED_ACTION_FORMATS = frozenset({"json", "sarif", "junit", "promptfoo"})

SARIF_OUT_MODES = frozenset({
    "check-lean",
    "check-lean-v3",
    "check-inv10",
    "check-ci-quota",
    "check-ast",
    "check-ast-v3",
    "check-reporeuse",
    "check-clique-unroll",
    "check-g77",
    "check-g46-guardaware",
    "check-harness-rpc-durable",
    "check-sfdr-v210",
    "check-pg34-ci-v2",
    "diff-lean",
})


def _sanitize_single_line(val: Any) -> str:
    text = str(val if val is not None else "")
    return text.replace(chr(36), "USD_").replace(chr(13), " ").replace(chr(10), " ").replace(chr(0), "")


def _write_github_outputs(
    *,
    verdict: str,
    primary_code: str,
    sarif_path: str = "",
    merkle_root: str = "",
    receipt_sha256: str = "",
) -> None:
    gh_out = (os.environ.get("GITHUB_OUTPUT") or "").strip()
    if not gh_out:
        return
    pairs = (
        ("verdict", _sanitize_single_line(verdict)),
        ("primary_code", _sanitize_single_line(primary_code)),
        ("sarif_path", _sanitize_single_line(sarif_path)),
        ("merkle_root", _sanitize_single_line(merkle_root)),
        ("receipt_sha256", _sanitize_single_line(receipt_sha256)),
    )
    with open(gh_out, "a", encoding="utf-8") as fh:
        for k, v in pairs:
            fh.write(f"{k}={v}" + chr(10))


def _get_env_input(name: str) -> Optional[str]:
    upper = name.upper()
    hyphen = "INPUT_" + upper.replace("_", "-")
    under = "INPUT_" + upper.replace("-", "_")
    val_u = os.environ.get(under)
    if val_u is not None:
        return val_u
    return os.environ.get(hyphen)


def _has_control_chars(raw: Optional[str]) -> bool:
    if raw is None:
        return False
    return (chr(10) in raw) or (chr(13) in raw) or (chr(0) in raw)


def _reject_json(code: str, error: str) -> int:
    clean_err = _sanitize_single_line(error)
    payload = {"verdict": "REJECT", "primary_code": code, "violations": [code], "error": clean_err}
    receipt = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    _write_github_outputs(verdict="REJECT", primary_code=code, receipt_sha256=receipt)
    print(json.dumps(payload, ensure_ascii=False))
    return 1


def _parse_strict_bool(raw: Optional[str], *, default: bool) -> Tuple[Optional[bool], Optional[str]]:
    if raw is None or not raw.strip():
        return default, None
    val = raw.strip().lower()
    if val in ("1", "true", "yes"):
        return True, None
    if val in ("0", "false", "no"):
        return False, None
    return None, f"Invalid boolean flag value: {raw!r} (expected true/false/1/0/yes/no)"


def _invoke_cli_safe(cmd_args: List[str], *, sarif_out: str = "") -> int:
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            rc = cli_main(cmd_args)
        exit_rc = int(rc) if isinstance(rc, int) else 1
    except SystemExit as exc:
        out_so_far = buf.getvalue()
        if out_so_far:
            print(out_so_far, end="")
        code = exc.code if isinstance(exc.code, int) else 1
        if code == 0:
            return _reject_json("REJECT_ACTION_UNEXPECTED_SYSTEM_EXIT", "CLI terminated early via SystemExit(0)")
        _write_github_outputs(verdict="REJECT", primary_code="REJECT_CLI_SYSTEM_EXIT", sarif_path=sarif_out)
        return code

    captured = buf.getvalue()
    if captured:
        print(captured, end="")
    verdict = "ACCEPT" if exit_rc == 0 else "REJECT"
    primary_code = "PASS" if exit_rc == 0 else "REJECT"
    merkle_root = ""
    receipt_sha = hashlib.sha256(captured.encode("utf-8")).hexdigest() if captured else ""
    try:
        parsed: Dict[str, Any] = json.loads(captured)
        if isinstance(parsed, Mapping):
            verdict = str(parsed.get("verdict", verdict))
            primary_code = str(parsed.get("primary_code", primary_code))
            merkle_root = str(parsed.get("merkle_root", ""))
            receipt_sha = str(parsed.get("receipt_sha256", receipt_sha))
    except Exception:
        pass
    _write_github_outputs(
        verdict=verdict,
        primary_code=primary_code,
        sarif_path=sarif_out,
        merkle_root=merkle_root,
        receipt_sha256=receipt_sha,
    )
    return exit_rc


def run_from_env(argv: Optional[Sequence[str]] = None) -> int:
    if argv is not None:
        return cli_main(list(argv))

    for env_key in ("mode", "target", "base_path", "format", "strict", "ast_v3", "fresh", "sarif_out"):
        if _has_control_chars(_get_env_input(env_key)):
            return _reject_json(
                "REJECT_ACTION_CONTROL_CHAR_INJECTION",
                f"Control character (CR/LF/NUL) forbidden in INPUT_{env_key.upper()}",
            )

    mode = (_get_env_input("mode") or "check-lean").strip()
    if mode not in ALLOWED_ACTION_MODES:
        return _reject_json("REJECT_UNKNOWN_ACTION_MODE", f"Unsupported INPUT_MODE: {mode!r}")

    fmt = (_get_env_input("format") or "json").strip()
    if fmt not in ALLOWED_ACTION_FORMATS:
        return _reject_json("REJECT_UNKNOWN_ACTION_FORMAT", f"Unsupported INPUT_FORMAT: {fmt!r}")

    strict, strict_err = _parse_strict_bool(_get_env_input("strict"), default=True)
    if strict is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", strict_err or "Invalid INPUT_STRICT")

    ast_v3, ast_v3_err = _parse_strict_bool(_get_env_input("ast_v3"), default=(mode == "check-ast-v3"))
    if ast_v3 is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", ast_v3_err or "Invalid INPUT_AST_V3")

    fresh, fresh_err = _parse_strict_bool(_get_env_input("fresh"), default=False)
    if fresh is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", fresh_err or "Invalid INPUT_FRESH")

    target = (_get_env_input("target") or "").strip()
    base_path = (_get_env_input("base_path") or "").strip()
    sarif_out = (_get_env_input("sarif_out") or "").strip()

    if sarif_out.startswith("-"):
        return _reject_json("REJECT_ACTION_OPTION_INJECTION", f"INPUT_SARIF_OUT must not start with '-': {sarif_out!r}")
    if ".." in pathlib.PurePosixPath(sarif_out.replace(chr(92), "/")).parts:
        return _reject_json("REJECT_ACTION_PATH_TRAVERSAL", f"INPUT_SARIF_OUT must not contain path traversal: {sarif_out!r}")

    ast_selftest_allowed = (mode == "check-ast-v3") or (mode == "check-ast" and bool(ast_v3))
    if ast_selftest_allowed and target == "--self-test":
        cmd_args: List[str] = ["check-ast", "--ast-v3", "--self-test", "--format", fmt]
        if sarif_out:
            cmd_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(cmd_args, sarif_out=sarif_out)

    if mode == "check-pg34-ci-v2" and target == "--self-test":
        pg34_args: List[str] = ["check-pg34-ci-v2", "--self-test", "--format", fmt]
        if fresh:
            pg34_args.append("--fresh")
        if sarif_out:
            pg34_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(pg34_args, sarif_out=sarif_out)

    if mode == "check-g77" and target == "--self-test":
        g77_st_args: List[str] = ["check-g77", "--v2", "--self-test", "--format", fmt]
        if sarif_out:
            g77_st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(g77_st_args, sarif_out=sarif_out)

    if mode in ("check-sfdr-v210", "check-inv10", "check-ci-quota") and target in ("", "--self-test"):
        st_m_args: List[str] = [mode, "--self-test", "--format", fmt]
        if sarif_out:
            st_m_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(st_m_args, sarif_out=sarif_out)

    if mode in ("check-reporeuse", "check-g46-guardaware", "check-lean-v3", "check-clique-unroll", "check-harness-rpc-durable") and target == "--self-test":
        st_args: List[str] = [mode, "--self-test", "--format", fmt]
        if sarif_out and mode in SARIF_OUT_MODES:
            st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(st_args, sarif_out=sarif_out)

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
        verdict_s = str(res.get("verdict", "REJECT"))
        p_code_s = str(res.get("primary_code", verdict_s))
        rec_s = hashlib.sha256(json.dumps(res, sort_keys=True).encode("utf-8")).hexdigest()
        _write_github_outputs(verdict=verdict_s, primary_code=p_code_s, receipt_sha256=rec_s)
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if verdict_s == "FAITHFUL_PASS" else 1

    args: List[str] = ["check-ast" if mode == "check-ast-v3" else mode]
    if mode == "diff-lean":
        if not base_path:
            return _reject_json("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH is required for diff-lean")
        args.extend([base_path, target])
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
    return _invoke_cli_safe(args, sarif_out=sarif_out)


if __name__ == "__main__":
    raise SystemExit(run_from_env())
