"""Composite & Docker GitHub Action entrypoint for ProofGate v2.7.2 (zero chr(36) interface)."""
from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
from typing import Dict, List, Optional, Sequence, Tuple

from .cli import main as cli_main
from .spec_diff_reward_hack_gate import audit_spec_vs_candidate_submission

ALLOWED_ACTION_MODES = frozenset({
    "check-repo-ci",
    "repo-ci",
    "portfolio-ci",
    "check-lean",
    "check-lean-v3",
    "check-ast",
    "check-ast-v3",
    "check-preexec-specguard",
    "check-specguard-v13",
    "check-reporeuse",
    "check-clique-unroll",
    "check-g77",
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
    "check-harness-rpc-durable",
    "check-g46-guardaware",
    "check-v270-bartleby",
    "tvg-audit",
    "heat-vendi-audit",
})

ALLOWED_ACTION_FORMATS = frozenset({"json", "sarif", "junit", "promptfoo"})

SARIF_OUT_MODES = frozenset({
    "check-repo-ci",
    "repo-ci",
    "portfolio-ci",
    "check-lean",
    "check-lean-v3",
    "check-ast",
    "check-ast-v3",
    "check-preexec-specguard",
    "check-specguard-v13",
    "check-reporeuse",
    "check-g77",
    "check-sfdr-v210",
    "check-pg34-ci-v2",
    "diff-lean",
    "check-harness-rpc-durable",
    "check-g46-guardaware",
    "check-v270-bartleby",
    "tvg-audit",
    "heat-vendi-audit",
})


def _hydrate_composite_with_inputs_from_workflow() -> Dict[str, str]:
    """Extract literal step 'with:' inputs from calling workflow YAML when running in zero-chr(36) composite mode."""
    ws = os.environ.get("GITHUB_WORKSPACE", "").strip()
    wf_ref = os.environ.get("GITHUB_WORKFLOW_REF", "").strip()
    if not ws or not wf_ref or ".github/workflows/" not in wf_ref:
        return {}
    wf_rel = wf_ref.split("@", 1)[0]
    idx = wf_rel.find(".github/workflows/")
    if idx < 0:
        return {}
    wf_path = pathlib.Path(ws) / wf_rel[idx:]
    if not wf_path.is_file():
        return {}
    try:
        lines = wf_path.read_text(encoding="utf-8", errors="ignore").splitlines()
    except OSError:
        return {}
    extracted: Dict[str, str] = {}
    in_pg_step = False
    step_indent = 0
    in_with = False
    with_indent = 0
    for raw_line in lines:
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        indent = len(raw_line) - len(raw_line.lstrip(" "))
        if stripped.startswith("- "):
            in_pg_step = False
            in_with = False
            step_indent = indent
            if "uses:" in stripped and "proofgate" in stripped:
                in_pg_step = True
            continue
        if not in_pg_step and indent > step_indent and stripped.startswith("uses:") and "proofgate" in stripped:
            in_pg_step = True
            continue
        if in_pg_step:
            if indent <= step_indent:
                break
            if stripped == "with:":
                in_with = True
                with_indent = indent
                continue
            if in_with:
                if indent <= with_indent:
                    in_with = False
                    continue
                m = re.match(r"^([A-Za-z0-9_-]+)\s*:\s*(.*?)\s*\Z", stripped)
                if m:
                    k = m.group(1).upper().replace("-", "_")
                    v = m.group(2).strip()
                    if len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"'):
                        v = v[1:-1]
                    extracted[f"INPUT_{k}"] = v
    return extracted


def _write_github_action_metadata(verdict: str, primary_code: str, sarif_out: str, rc: int) -> None:
    clean_verdict = verdict.replace(chr(36), "USD_")
    clean_code = primary_code.replace(chr(36), "USD_")
    clean_sarif = sarif_out.replace(chr(36), "USD_")
    digest = hashlib.sha256(f"{clean_verdict}:{clean_code}:{clean_sarif}:{rc}".encode("utf-8")).hexdigest()
    nl = chr(10)
    gh_out = os.environ.get("GITHUB_OUTPUT", "").strip()
    if gh_out:
        try:
            with open(gh_out, "a", encoding="utf-8") as fh:
                fh.write(f"verdict={clean_verdict}{nl}")
                fh.write(f"primary_code={clean_code}{nl}")
                fh.write(f"sarif_path={clean_sarif}{nl}")
                fh.write(f"receipt_sha256={digest}{nl}")
        except OSError:
            pass
    gh_env = os.environ.get("GITHUB_ENV", "").strip()
    if gh_env:
        try:
            with open(gh_env, "a", encoding="utf-8") as fh:
                fh.write(f"PROOFGATE_VERDICT={clean_verdict}{nl}")
                fh.write(f"PROOFGATE_PRIMARY_CODE={clean_code}{nl}")
                fh.write(f"PROOFGATE_RECEIPT_SHA256={digest}{nl}")
        except OSError:
            pass


def _reject_json(code: str, error: str) -> int:
    clean_err = error.replace(chr(36), "USD_")
    print(json.dumps({"verdict": "REJECT", "primary_code": code, "violations": [code], "error": clean_err}, ensure_ascii=False))
    _write_github_action_metadata("REJECT", code, "", 1)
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


def _invoke_cli_safe(cmd_args: List[str], *, sarif_out: str = "") -> int:
    """Execute CLI entrypoint while ensuring unexpected SystemExit(0) never yields a false green CI pass."""
    try:
        rc = cli_main(cmd_args)
        final_rc = int(rc) if isinstance(rc, int) else 1
    except SystemExit as exc:
        code = exc.code if isinstance(exc.code, int) else 1
        if code == 0:
            return _reject_json("REJECT_ACTION_UNEXPECTED_SYSTEM_EXIT", "CLI terminated early via SystemExit(0)")
        final_rc = code
    _write_github_action_metadata(
        "ACCEPT" if final_rc == 0 else "REJECT",
        "ACTION_PASS" if final_rc == 0 else "ACTION_REJECT",
        sarif_out,
        final_rc,
    )
    return final_rc


def run_from_env(argv: Optional[Sequence[str]] = None) -> int:
    if argv is not None:
        return cli_main(list(argv))

    fallback_inputs = _hydrate_composite_with_inputs_from_workflow()

    def _inp(key: str) -> Optional[str]:
        val = os.environ.get(key)
        if val is not None and val != "":
            return val
        return fallback_inputs.get(key)

    mode = (_inp("INPUT_MODE") or "check-lean").strip()
    if mode not in ALLOWED_ACTION_MODES:
        return _reject_json("REJECT_UNKNOWN_ACTION_MODE", f"Unsupported INPUT_MODE: {mode!r}")

    fmt = (_inp("INPUT_FORMAT") or "json").strip()
    if fmt not in ALLOWED_ACTION_FORMATS:
        return _reject_json("REJECT_UNKNOWN_ACTION_FORMAT", f"Unsupported INPUT_FORMAT: {fmt!r}")

    strict, strict_err = _parse_strict_bool(_inp("INPUT_STRICT"), default=True)
    if strict is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", strict_err or "Invalid INPUT_STRICT")

    ast_v3, ast_v3_err = _parse_strict_bool(_inp("INPUT_AST_V3"), default=(mode == "check-ast-v3"))
    if ast_v3 is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", ast_v3_err or "Invalid INPUT_AST_V3")

    fresh, fresh_err = _parse_strict_bool(_inp("INPUT_FRESH"), default=False)
    if fresh is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", fresh_err or "Invalid INPUT_FRESH")

    verify_lk, verify_lk_err = _parse_strict_bool(_inp("INPUT_VERIFY_LEAN_KERNEL"), default=False)
    if verify_lk is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", verify_lk_err or "Invalid INPUT_VERIFY_LEAN_KERNEL")

    enforce_c36, enforce_c36_err = _parse_strict_bool(_inp("INPUT_ENFORCE_REPO_ZERO_CHR36"), default=False)
    if enforce_c36 is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", enforce_c36_err or "Invalid INPUT_ENFORCE_REPO_ZERO_CHR36")

    allow_net, allow_net_err = _parse_strict_bool(_inp("INPUT_ALLOW_NETWORK_IMPORTS"), default=False)
    if allow_net is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", allow_net_err or "Invalid INPUT_ALLOW_NETWORK_IMPORTS")

    target = (_inp("INPUT_TARGET") or ("." if mode in ("check-repo-ci", "repo-ci", "portfolio-ci") else "")).strip()
    base_path = (_inp("INPUT_BASE_PATH") or "").strip()
    sarif_out = (_inp("INPUT_SARIF_OUT") or "").strip()

    if sarif_out.startswith("-"):
        return _reject_json("REJECT_ACTION_OPTION_INJECTION", f"INPUT_SARIF_OUT must not start with '-': {sarif_out!r}")
    if chr(0) in sarif_out or ".." in pathlib.PurePosixPath(sarif_out.replace("\\", "/")).parts:
        return _reject_json("REJECT_ACTION_PATH_TRAVERSAL", f"INPUT_SARIF_OUT must not contain path traversal or NUL: {sarif_out!r}")

    if mode in ("check-repo-ci", "repo-ci", "portfolio-ci") and target == "--self-test":
        rci_st: List[str] = ["check-repo-ci", "--self-test", "--format", fmt]
        if sarif_out:
            rci_st.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(rci_st, sarif_out=sarif_out)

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

    if mode == "check-sfdr-v210" and target in ("", "--self-test"):
        sfdr_st_args: List[str] = ["check-sfdr-v210", "--self-test", "--format", fmt]
        if sarif_out:
            sfdr_st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(sfdr_st_args, sarif_out=sarif_out)

    if mode == "check-reporeuse" and target == "--self-test":
        repor_st_args: List[str] = ["check-reporeuse", "--self-test", "--format", fmt]
        if sarif_out:
            repor_st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(repor_st_args, sarif_out=sarif_out)

    if mode in (
        "check-g46-guardaware",
        "check-lean-v3",
        "check-v270-bartleby",
        "tvg-audit",
        "heat-vendi-audit",
        "check-preexec-specguard",
        "check-specguard-v13",
    ) and target == "--self-test":
        st_args: List[str] = [mode, "--self-test", "--format", fmt]
        if sarif_out:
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
        print(json.dumps(res, indent=2, ensure_ascii=False))
        rc_sd = 0 if res.get("verdict") == "FAITHFUL_PASS" else 1
        _write_github_action_metadata(str(res.get("verdict", "REJECT")), "SPEC_DIFF", sarif_out, rc_sd)
        return rc_sd

    norm_mode = "check-repo-ci" if mode in ("repo-ci", "portfolio-ci") else ("check-ast" if mode == "check-ast-v3" else mode)
    args: List[str] = [norm_mode]
    if norm_mode == "diff-lean":
        if not base_path:
            return _reject_json("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH is required for diff-lean")
        args.extend([base_path, target])
    elif norm_mode == "check-reporeuse":
        if base_path:
            args.extend(["--incumbent", base_path])
        args.append(target)
    else:
        args.append(target)

    if mode == "check-ast-v3" or (mode == "check-ast" and ast_v3):
        args.append("--ast-v3")
    if norm_mode == "check-lean" and strict:
        args.append("--strict")
    if norm_mode == "check-kernel":
        if fresh:
            args.append("--fresh")
        if strict:
            args.append("--also-static-gate")
    if norm_mode == "check-pg34-ci-v2":
        if fresh:
            args.append("--fresh")
        if strict and base_path:
            args.extend(["--base-lean", base_path])
    if norm_mode == "check-repo-ci":
        if verify_lk:
            args.append("--verify-lean-kernel")
        if enforce_c36:
            args.append("--enforce-repo-zero-chr36")
        if allow_net:
            args.append("--allow-network-imports")
    if sarif_out and mode in SARIF_OUT_MODES:
        args.extend(["--sarif-out", sarif_out])
    args.extend(["--format", fmt])
    return _invoke_cli_safe(args, sarif_out=sarif_out)


if __name__ == "__main__":
    raise SystemExit(run_from_env())
