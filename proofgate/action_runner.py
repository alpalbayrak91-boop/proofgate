# SPDX-License-Identifier: MIT
"""Docker GitHub Action entrypoint for ProofGate (zero chr(36) environment interface, AST v3.2 hardened, D14 no-downgrade)."""
from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
from typing import Dict, List, Optional, Sequence, Tuple

from .cli import main as cli_main
from .spec_diff_reward_hack_v4_hardened_gate import audit_spec_vs_candidate_submission_v4 as audit_spec_vs_candidate_submission

ALLOWED_ACTION_MODES = frozenset({
    "check-repo-ci",
    "repo-ci",
    "portfolio-ci",
    "check-preexec-specguard",
    "specguard-preexec",
    "check-specguard-v13",
    "check-lean",
    "check-lean-v3",
    "check-ast",
    "check-ast-v3",
    "check-reporeuse",
    "check-clique-unroll",
    "check-g77",
    "check-g77-v2",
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
    "check-spec-bridge",
    "check-olean-policy",
    "olean-policy",
    "check-g61-dbm",
    "g61-dbm",
    "spec-bridge",
    "check-trajectory",
    "check-g77",
    "check-g77-v2",
    "check-harness-rpc-durable",
    "check-g46-guardaware",
    "check-v270-bartleby",
    "tvg-audit",
    "heat-vendi-audit",
    "check-g72",
    "check-g78-v2",
    "g78-v2",
    "check-g90-v2",
    "g90-v2",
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
    "check-expr-dag-meta",
    "expr-dag-meta-audit",
    "check-lrat",
    "lrat",
    "check-orbit",
    "orbit",
})

ALLOWED_ACTION_FORMATS = frozenset({"json", "sarif", "junit", "promptfoo"})

SARIF_OUT_MODES = frozenset({
    "check-repo-ci",
    "repo-ci",
    "portfolio-ci",
    "check-preexec-specguard",
    "specguard-preexec",
    "check-specguard-v13",
    "check-lean",
    "eval-agents",
    "check-agent-eval-v3",
    "agent-eval-v3",
    "check-lean-v3",
    "check-ast",
    "check-ast-v3",
    "check-reporeuse",
    "check-g77",
    "check-g77-v2",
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
    "check-g78-v2",
    "g78-v2",
    "check-g90-v2",
    "g90-v2",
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
    "check-expr-dag-meta",
    "expr-dag-meta-audit",
    "check-lrat",
    "lrat",
})

_SHA256_LOWER_HEX_RE = re.compile(r"^[0-9a-f]{64}\Z")
_ALLOWED_LRAT_ACTION_FORMATS = frozenset({"json", "sarif"})
_ALLOWED_ORBIT_ACTION_MODES = frozenset({"validate-schema", "verify"})


def _validate_action_path(raw: str, env_name: str) -> Optional[Tuple[str, str]]:
    if not raw:
        return None
    if raw.startswith("-"):
        return ("REJECT_ACTION_OPTION_INJECTION", f"{env_name} must not start with '-': {raw!r}")
    if chr(0) in raw or ".." in pathlib.PurePosixPath(raw.replace(chr(92), "/")).parts:
        return ("REJECT_ACTION_PATH_TRAVERSAL", f"{env_name} must not contain path traversal or NUL: {raw!r}")
    return None


def _validate_sha256_pin(raw: str, env_name: str) -> Optional[Tuple[str, str]]:
    if not raw:
        return None
    if not _SHA256_LOWER_HEX_RE.match(raw):
        return ("REJECT_INVALID_SHA256_PIN", f"{env_name} must be 64 lowercase hex characters: {raw!r}")
    return None


_LOCAL_ACTION_USES_RE = re.compile(r'''uses:\s*['"]?\./['"]?(?:\s|#|\Z)''')


def _is_proofgate_uses_line(stripped: str) -> bool:
    if "uses:" not in stripped:
        return False
    if "proofgate" in stripped:
        return True
    return _LOCAL_ACTION_USES_RE.search(stripped) is not None


def _extract_all_pg_step_records(lines: Sequence[str]) -> List[Tuple[Dict[str, str], bool]]:
    records: List[Tuple[Dict[str, str], bool]] = []
    current: Optional[Dict[str, str]] = None
    in_pg_step = False
    step_has_if = False
    step_indent = 0
    in_with = False
    with_indent = 0

    def _flush() -> None:
        nonlocal current, step_has_if
        if current is not None:
            records.append((current, step_has_if))
            current = None
        step_has_if = False

    for raw_line in lines:
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        indent = len(raw_line) - len(raw_line.lstrip(" "))
        if stripped.startswith("- "):
            if in_pg_step:
                _flush()
            in_pg_step = False
            in_with = False
            step_indent = indent
            step_has_if = stripped.startswith("- if:")
            if _is_proofgate_uses_line(stripped):
                in_pg_step = True
                current = {}
            continue
        if not in_pg_step and indent > step_indent:
            if stripped.startswith("if:"):
                step_has_if = True
                continue
            if stripped.startswith("uses:") and _is_proofgate_uses_line(stripped):
                in_pg_step = True
                current = {}
                continue
        if in_pg_step:
            if indent <= step_indent:
                _flush()
                in_pg_step = False
                in_with = False
                continue
            if not in_with and stripped.startswith("if:"):
                step_has_if = True
                continue
            if stripped == "with:":
                in_with = True
                with_indent = indent
                continue
            if in_with:
                if indent <= with_indent:
                    in_with = False
                    continue
                m = re.match(r"^([A-Za-z0-9_-]+)\s*:\s*(.*?)\s*\Z", stripped)
                if m and current is not None:
                    k = m.group(1).upper().replace("-", "_")
                    v = m.group(2).strip()
                    if len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"'):
                        v = v[1:-1]
                    current[f"INPUT_{k}"] = v
    if in_pg_step:
        _flush()
    return records


def _extract_all_pg_with_blocks(lines: Sequence[str]) -> List[Dict[str, str]]:
    return [blk for blk, _ in _extract_all_pg_step_records(lines)]


def _extract_first_pg_with_block(lines: Sequence[str]) -> Dict[str, str]:
    blocks = _extract_all_pg_with_blocks(lines)
    return blocks[0] if blocks else {}


def _slice_workflow_job_lines(lines: Sequence[str], job_id: str) -> List[str]:
    if not job_id:
        return []
    in_jobs = False
    jobs_indent = 0
    in_target_job = False
    job_indent = 0
    out: List[str] = []
    for raw_line in lines:
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            if in_target_job:
                out.append(raw_line)
            continue
        indent = len(raw_line) - len(raw_line.lstrip(" "))
        if not in_jobs:
            if stripped == "jobs:":
                in_jobs = True
                jobs_indent = indent
            continue
        if indent <= jobs_indent:
            break
        if not in_target_job:
            if stripped == f"{job_id}:":
                in_target_job = True
                job_indent = indent
                out.append(raw_line)
            continue
        if indent <= job_indent:
            break
        out.append(raw_line)
    return out


def _advance_composite_step_index(next_index: int) -> None:
    gh_env = os.environ.get("GITHUB_ENV", "").strip()
    if not gh_env:
        return
    try:
        with open(gh_env, "a", encoding="utf-8") as fh:
            fh.write(f"PROOFGATE_COMPOSITE_STEP_INDEX={next_index}{chr(10)}")
    except OSError:
        pass


def _advance_composite_step_index_from_env() -> None:
    if not os.environ.get("GITHUB_ACTION_PATH", "").strip():
        return
    raw = os.environ.get("PROOFGATE_COMPOSITE_STEP_INDEX", "").strip()
    cur = 0
    if raw:
        try:
            cur = int(raw)
        except ValueError:
            return
        if cur < 0:
            return
    _advance_composite_step_index(cur + 1)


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
    raw_step_idx = os.environ.get("PROOFGATE_COMPOSITE_STEP_INDEX", "").strip()
    step_idx = 0
    if raw_step_idx:
        try:
            step_idx = int(raw_step_idx)
        except ValueError:
            return {"__HYDRATION_ERROR__": f"Invalid PROOFGATE_COMPOSITE_STEP_INDEX: {raw_step_idx!r}"}
        if step_idx < 0:
            return {"__HYDRATION_ERROR__": f"Negative PROOFGATE_COMPOSITE_STEP_INDEX: {step_idx}"}
    gh_job = os.environ.get("GITHUB_JOB", "").strip()
    records: List[Tuple[Dict[str, str], bool]] = []
    if gh_job:
        job_lines = _slice_workflow_job_lines(lines, gh_job)
        if job_lines:
            records = _extract_all_pg_step_records(job_lines)
    if not records:
        records = _extract_all_pg_step_records(lines)
    if not records:
        return {}
    if len(records) > 1 and any(has_if for _, has_if in records):
        return {
            "__HYDRATION_CODE__": "REJECT_CONDITIONAL_MULTISTEP_AMBIGUITY",
            "__HYDRATION_ERROR__": (
                "Conditional if: on a ProofGate step inside a multi-ProofGate-step job makes "
                "composite ordinal hydration ambiguous; move conditional ProofGate steps into "
                "separate jobs or pass explicit INPUT_MODE and INPUT_* environment variables."
            ),
        }
    if step_idx >= len(records):
        return {
            "__HYDRATION_CODE__": "REJECT_COMPOSITE_STEP_INDEX_OUT_OF_RANGE",
            "__HYDRATION_ERROR__": (
                f"PROOFGATE_COMPOSITE_STEP_INDEX={step_idx} out of range for {len(records)} ProofGate step(s)"
            ),
        }
    _advance_composite_step_index(step_idx + 1)
    return records[step_idx][0]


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

    if os.environ.get("INPUT_MODE"):
        _advance_composite_step_index_from_env()
        hydrated = {}
    else:
        hydrated = _hydrate_composite_with_inputs_from_workflow()
    if "__HYDRATION_ERROR__" in hydrated:
        code = hydrated.get("__HYDRATION_CODE__", "REJECT_COMPOSITE_STEP_INDEX_OUT_OF_RANGE")
        return _reject_json(code, hydrated["__HYDRATION_ERROR__"])

    def _get_in(key: str) -> Optional[str]:
        v = os.environ.get(key)
        if v is not None and v != "":
            return v
        return hydrated.get(key, v)

    mode = (_get_in("INPUT_MODE") or "check-lean").strip()
    if mode not in ALLOWED_ACTION_MODES:
        return _reject_json("REJECT_UNKNOWN_ACTION_MODE", f"Unsupported INPUT_MODE: {mode!r}")

    fmt = (_get_in("INPUT_FORMAT") or "json").strip()
    if fmt not in ALLOWED_ACTION_FORMATS:
        return _reject_json("REJECT_UNKNOWN_ACTION_FORMAT", f"Unsupported INPUT_FORMAT: {fmt!r}")

    strict, strict_err = _parse_strict_bool(_get_in("INPUT_STRICT"), default=True)
    if strict is None:
        return _reject_json("REJECT_INVALID_STRICT_FLAG", strict_err or "Invalid INPUT_STRICT")

    ast_v3, ast_v3_err = _parse_strict_bool(_get_in("INPUT_AST_V3"), default=(mode == "check-ast-v3"))
    if ast_v3 is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", ast_v3_err or "Invalid INPUT_AST_V3")

    fresh, fresh_err = _parse_strict_bool(_get_in("INPUT_FRESH"), default=False)
    if fresh is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", fresh_err or "Invalid INPUT_FRESH")

    verify_lk, vlk_err = _parse_strict_bool(_get_in("INPUT_VERIFY_LEAN_KERNEL"), default=False)
    if verify_lk is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", vlk_err or "Invalid INPUT_VERIFY_LEAN_KERNEL")

    enforce_c36, c36_err = _parse_strict_bool(_get_in("INPUT_ENFORCE_REPO_ZERO_CHR36"), default=False)
    if enforce_c36 is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", c36_err or "Invalid INPUT_ENFORCE_REPO_ZERO_CHR36")

    allow_net, net_err = _parse_strict_bool(_get_in("INPUT_ALLOW_NETWORK_IMPORTS"), default=False)
    if allow_net is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", net_err or "Invalid INPUT_ALLOW_NETWORK_IMPORTS")

    spec_bridge, sb_err = _parse_strict_bool(_get_in("INPUT_SPEC_BRIDGE"), default=False)
    if spec_bridge is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", sb_err or "Invalid INPUT_SPEC_BRIDGE")

    scan_imports, si_err = _parse_strict_bool(_get_in("INPUT_SCAN_IMPORTS"), default=False)
    if scan_imports is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", si_err or "Invalid INPUT_SCAN_IMPORTS")

    req_resolved, rr_err = _parse_strict_bool(_get_in("INPUT_REQUIRE_ALL_IMPORTS_RESOLVED"), default=False)
    if req_resolved is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", rr_err or "Invalid INPUT_REQUIRE_ALL_IMPORTS_RESOLVED")

    no_print_axioms, npa_err = _parse_strict_bool(_get_in("INPUT_NO_PRINT_AXIOMS"), default=False)
    if no_print_axioms is None:
        return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", npa_err or "Invalid INPUT_NO_PRINT_AXIOMS")

    raw_max_depth = (_get_in("INPUT_MAX_IMPORT_DEPTH") or "").strip()
    max_import_depth_val: Optional[int] = None
    if raw_max_depth:
        try:
            max_import_depth_val = int(raw_max_depth)
        except ValueError:
            return _reject_json("REJECT_INVALID_INT_FLAG", f"Invalid INPUT_MAX_IMPORT_DEPTH: {raw_max_depth!r}")
        if max_import_depth_val < 0:
            return _reject_json("REJECT_INVALID_INT_FLAG", f"INPUT_MAX_IMPORT_DEPTH must be >= 0: {max_import_depth_val}")

    raw_max_files = (_get_in("INPUT_MAX_IMPORT_FILES") or "").strip()
    max_import_files_val: Optional[int] = None
    if raw_max_files:
        try:
            max_import_files_val = int(raw_max_files)
        except ValueError:
            return _reject_json("REJECT_INVALID_INT_FLAG", f"Invalid INPUT_MAX_IMPORT_FILES: {raw_max_files!r}")
        if max_import_files_val < 1:
            return _reject_json("REJECT_INVALID_INT_FLAG", f"INPUT_MAX_IMPORT_FILES must be >= 1: {max_import_files_val}")

    raw_timeout = (_get_in("INPUT_LEAN_TIMEOUT_S") or "").strip()
    lean_timeout_val: Optional[float] = None
    if raw_timeout:
        try:
            lean_timeout_val = float(raw_timeout)
        except ValueError:
            return _reject_json("REJECT_INVALID_FLOAT_FLAG", f"Invalid INPUT_LEAN_TIMEOUT_S: {raw_timeout!r}")
        if lean_timeout_val <= 0.0:
            return _reject_json("REJECT_INVALID_FLOAT_FLAG", f"INPUT_LEAN_TIMEOUT_S must be > 0: {lean_timeout_val}")

    raw_workers = (_get_in("INPUT_MAX_WORKERS") or "").strip()
    max_workers_val: Optional[int] = None
    if raw_workers:
        try:
            max_workers_val = int(raw_workers)
        except ValueError:
            return _reject_json("REJECT_INVALID_INT_FLAG", f"Invalid INPUT_MAX_WORKERS: {raw_workers!r}")
        if max_workers_val < 1:
            return _reject_json("REJECT_INVALID_INT_FLAG", f"INPUT_MAX_WORKERS must be >= 1: {max_workers_val}")

    target = (_get_in("INPUT_TARGET") or "").strip()
    base_path = (_get_in("INPUT_BASE_PATH") or "").strip()
    sarif_out = (_get_in("INPUT_SARIF_OUT") or "").strip()
    project_root = (_get_in("INPUT_PROJECT_ROOT") or "").strip()
    if project_root.startswith("-"):
        return _reject_json("REJECT_ACTION_OPTION_INJECTION", f"INPUT_PROJECT_ROOT must not start with '-': {project_root!r}")
    if "\x00" in project_root or ".." in pathlib.PurePosixPath(project_root.replace("\\", "/")).parts:
        return _reject_json("REJECT_ACTION_PATH_TRAVERSAL", f"INPUT_PROJECT_ROOT must not contain path traversal or NUL: {project_root!r}")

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

    if mode == "check-g77-v2" and target in ("", "--self-test"):
        g77v2_st_args: List[str] = ["check-g77-v2", "--self-test", "--format", fmt]
        if sarif_out:
            g77v2_st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(g77v2_st_args)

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
    if mode in ("check-repo-ci", "repo-ci", "portfolio-ci", "check-preexec-specguard", "specguard-preexec", "check-specguard-v13") and target == "--self-test":
        rci_st_cmd = "check-repo-ci" if mode in ("check-repo-ci", "repo-ci", "portfolio-ci") else "check-preexec-specguard"
        rci_st_args: List[str] = [rci_st_cmd, "--self-test", "--format", fmt]
        if sarif_out:
            rci_st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(rci_st_args, sarif_out=sarif_out)

    if mode in ("check-repo-ci", "repo-ci", "portfolio-ci") and not target:
        target = "."

    if mode in ("check-g46-guardaware", "check-lean-v3", "check-v270-bartleby", "tvg-audit", "heat-vendi-audit", "check-g72", "check-g78-v2", "g78-v2", "check-g90-v2", "g90-v2", "check-g96", "g96", "check-decl-axiom-parity", "check-ast-ffsm", "ast-ffsm", "check-lsvas", "lsvas", "check-compass-g31", "compass-g31", "g31", "check-rover-tw4", "rover-tw4", "tw4-dp", "check-loader-vacuous-skip", "loader-vacuous-skip", "lgv-audit", "check-meta-v2", "meta-v2", "check-dr47", "check-lean-deadend", "scan-lean-deadend", "lean-deadend", "check-spec-diff-v3", "spec-diff-v3", "check-spec-diff-v4", "spec-diff-v4", "check-bha-whittle", "bha-whittle", "check-g67", "check-packhallu", "g67", "packhallu", "eval-agents", "check-agent-eval-v3", "agent-eval-v3", "check-expr-dag-meta", "expr-dag-meta-audit") and target == "--self-test":
        st_args: List[str] = [mode, "--self-test", "--format", fmt]
        if sarif_out:
            st_args.extend(["--sarif-out", sarif_out])
        return _invoke_cli_safe(st_args)


    if mode in ("check-lrat", "lrat"):
        if fmt not in _ALLOWED_LRAT_ACTION_FORMATS:
            return _reject_json(
                "REJECT_UNSUPPORTED_ACTION_FORMAT",
                f"INPUT_FORMAT={fmt!r} is not supported for {mode} (expected json or sarif)",
            )
        require_pure_rup, rpr_err = _parse_strict_bool(_get_in("INPUT_REQUIRE_PURE_RUP"), default=False)
        if require_pure_rup is None:
            return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", rpr_err or "Invalid INPUT_REQUIRE_PURE_RUP")
        raw_exp_steps = (_get_in("INPUT_EXPECTED_ADD_STEPS") or "").strip()
        exp_steps_val: Optional[int] = None
        if raw_exp_steps:
            try:
                exp_steps_val = int(raw_exp_steps)
            except ValueError:
                return _reject_json("REJECT_INVALID_INT_FLAG", f"Invalid INPUT_EXPECTED_ADD_STEPS: {raw_exp_steps!r}")
            if exp_steps_val < 1:
                return _reject_json("REJECT_INVALID_INT_FLAG", f"INPUT_EXPECTED_ADD_STEPS must be >= 1: {exp_steps_val}")
        raw_max_bytes = (_get_in("INPUT_MAX_BYTES") or "").strip()
        max_bytes_val: Optional[int] = None
        if raw_max_bytes:
            try:
                max_bytes_val = int(raw_max_bytes)
            except ValueError:
                return _reject_json("REJECT_INVALID_INT_FLAG", f"Invalid INPUT_MAX_BYTES: {raw_max_bytes!r}")
            if max_bytes_val < 1:
                return _reject_json("REJECT_INVALID_INT_FLAG", f"INPUT_MAX_BYTES must be >= 1: {max_bytes_val}")
        cnf_sha256 = (_get_in("INPUT_CNF_SHA256") or "").strip()
        err = _validate_sha256_pin(cnf_sha256, "INPUT_CNF_SHA256")
        if err is not None:
            return _reject_json(err[0], err[1])
        proof_sha256 = (_get_in("INPUT_PROOF_SHA256") or "").strip()
        err = _validate_sha256_pin(proof_sha256, "INPUT_PROOF_SHA256")
        if err is not None:
            return _reject_json(err[0], err[1])
        if target == "--self-test":
            lrat_st_args: List[str] = ["check-lrat", "--self-test", "--format", fmt]
            if sarif_out:
                lrat_st_args.extend(["--sarif-out", sarif_out])
            return _invoke_cli_safe(lrat_st_args, sarif_out=sarif_out)
        if not target:
            return _reject_json("REJECT_MISSING_TARGET", "INPUT_TARGET (--cnf) is required for check-lrat")
        err = _validate_action_path(target, "INPUT_TARGET")
        if err is not None:
            return _reject_json(err[0], err[1])
        proof_path = (_get_in("INPUT_PROOF_PATH") or "").strip()
        if not proof_path:
            return _reject_json("REJECT_MISSING_PROOF_PATH", "INPUT_PROOF_PATH (--proof) is required for check-lrat")
        err = _validate_action_path(proof_path, "INPUT_PROOF_PATH")
        if err is not None:
            return _reject_json(err[0], err[1])
        lrat_args: List[str] = ["check-lrat", "--cnf", target, "--proof", proof_path]
        if require_pure_rup:
            lrat_args.append("--require-pure-rup")
        if exp_steps_val is not None:
            lrat_args.extend(["--expected-add-steps", str(exp_steps_val)])
        if cnf_sha256:
            lrat_args.extend(["--cnf-sha256", cnf_sha256])
        if proof_sha256:
            lrat_args.extend(["--proof-sha256", proof_sha256])
        if max_bytes_val is not None:
            lrat_args.extend(["--max-bytes", str(max_bytes_val)])
        if sarif_out:
            lrat_args.extend(["--sarif-out", sarif_out])
        lrat_args.extend(["--format", fmt])
        return _invoke_cli_safe(lrat_args, sarif_out=sarif_out)

    if mode in ("check-orbit", "orbit"):
        if target == "--self-test":
            return _invoke_cli_safe(["check-orbit", "--self-test"], sarif_out="")
        if not target:
            return _reject_json("REJECT_MISSING_TARGET", "INPUT_TARGET (--receipt) is required for check-orbit")
        err = _validate_action_path(target, "INPUT_TARGET")
        if err is not None:
            return _reject_json(err[0], err[1])
        raw_orbit_mode = (_get_in("INPUT_ORBIT_MODE") or "").strip().lower()
        if raw_orbit_mode and raw_orbit_mode not in _ALLOWED_ORBIT_ACTION_MODES:
            return _reject_json(
                "REJECT_INVALID_ORBIT_MODE",
                f"Invalid INPUT_ORBIT_MODE: {raw_orbit_mode!r} (expected validate-schema or verify)",
            )
        adapter_path = (_get_in("INPUT_ADAPTER_PATH") or "").strip()
        err = _validate_action_path(adapter_path, "INPUT_ADAPTER_PATH")
        if err is not None:
            return _reject_json(err[0], err[1])
        resolved_orbit_mode = raw_orbit_mode or ("verify" if adapter_path else "validate-schema")
        if resolved_orbit_mode == "validate-schema":
            return _invoke_cli_safe(["check-orbit", "--validate-schema", "--receipt", target], sarif_out="")
        if not adapter_path:
            return _reject_json(
                "REJECT_MISSING_ADAPTER_PATH",
                "INPUT_ADAPTER_PATH (--adapter) is required for check-orbit verify mode",
            )
        cnf_path = (_get_in("INPUT_CNF_PATH") or "").strip()
        err = _validate_action_path(cnf_path, "INPUT_CNF_PATH")
        if err is not None:
            return _reject_json(err[0], err[1])
        proof_path = (_get_in("INPUT_PROOF_PATH") or "").strip()
        err = _validate_action_path(proof_path, "INPUT_PROOF_PATH")
        if err is not None:
            return _reject_json(err[0], err[1])
        upstream_artifact = (_get_in("INPUT_UPSTREAM_ARTIFACT") or "").strip()
        err = _validate_action_path(upstream_artifact, "INPUT_UPSTREAM_ARTIFACT")
        if err is not None:
            return _reject_json(err[0], err[1])
        upstream_pin = (_get_in("INPUT_UPSTREAM_PIN") or "").strip()
        err = _validate_sha256_pin(upstream_pin, "INPUT_UPSTREAM_PIN")
        if err is not None:
            return _reject_json(err[0], err[1])
        replay_from_adapter, rfa_err = _parse_strict_bool(_get_in("INPUT_REPLAY_FROM_ADAPTER"), default=False)
        if replay_from_adapter is None:
            return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", rfa_err or "Invalid INPUT_REPLAY_FROM_ADAPTER")
        require_pure_rup, rpr_err = _parse_strict_bool(_get_in("INPUT_REQUIRE_PURE_RUP"), default=False)
        if require_pure_rup is None:
            return _reject_json("REJECT_INVALID_BOOLEAN_FLAG", rpr_err or "Invalid INPUT_REQUIRE_PURE_RUP")
        raw_exp_steps = (_get_in("INPUT_EXPECTED_ADD_STEPS") or "").strip()
        exp_steps_val: Optional[int] = None
        if raw_exp_steps:
            try:
                exp_steps_val = int(raw_exp_steps)
            except ValueError:
                return _reject_json("REJECT_INVALID_INT_FLAG", f"Invalid INPUT_EXPECTED_ADD_STEPS: {raw_exp_steps!r}")
            if exp_steps_val < 1:
                return _reject_json("REJECT_INVALID_INT_FLAG", f"INPUT_EXPECTED_ADD_STEPS must be >= 1: {exp_steps_val}")
        orbit_args: List[str] = ["check-orbit", "--verify", "--receipt", target, "--adapter", adapter_path]
        if cnf_path:
            orbit_args.extend(["--cnf", cnf_path])
        if proof_path:
            orbit_args.extend(["--proof", proof_path])
        if replay_from_adapter:
            orbit_args.append("--replay-from-adapter")
        if upstream_pin:
            orbit_args.extend(["--upstream-pin", upstream_pin])
        if upstream_artifact:
            orbit_args.extend(["--upstream-artifact", upstream_artifact])
        if require_pure_rup:
            orbit_args.append("--require-pure-rup")
        if exp_steps_val is not None:
            orbit_args.extend(["--expected-add-steps", str(exp_steps_val)])
        return _invoke_cli_safe(orbit_args, sarif_out="")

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

    norm_mode = (
        "check-repo-ci"
        if mode in ("repo-ci", "portfolio-ci")
        else ("check-ast" if mode == "check-ast-v3" else mode)
    )
    args: List[str] = [norm_mode]
    if norm_mode in ("diff-lean", "check-spec-diff-v3", "spec-diff-v3", "check-spec-diff-v4", "spec-diff-v4"):
        if not base_path:
            return _reject_json("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH is required for diff-lean")
        args.extend([base_path, target])
    elif norm_mode == "check-g72":
        if not base_path:
            return _reject_json("REJECT_MISSING_BASE_PATH", "INPUT_BASE_PATH (--spec) is required for check-g72")
        args.extend(["--spec", base_path, "--test", target])
    elif norm_mode in ("check-expr-dag-meta", "expr-dag-meta-audit"):
        if not base_path:
            return _reject_json(
                "REJECT_MISSING_BASE_PATH",
                "INPUT_BASE_PATH (--challenge-ndjson) is required for check-expr-dag-meta",
            )
        args.extend(["--challenge-ndjson", base_path, "--solution-ndjson", target])
        raw_edag_targets = os.environ.get("INPUT_EXPR_DAG_TARGETS", "").strip()
        if raw_edag_targets:
            for decl_name in (t.strip() for t in raw_edag_targets.split(",") if t.strip()):
                if decl_name.startswith("-"):
                    return _reject_json(
                        "REJECT_ACTION_OPTION_INJECTION",
                        f"INPUT_EXPR_DAG_TARGETS entry must not start with '-': {decl_name!r}",
                    )
                args.extend(["--target", decl_name])
        raw_edag_defs = os.environ.get("INPUT_EXPR_DAG_DEF_TARGETS", "").strip()
        if raw_edag_defs:
            for def_name in (t.strip() for t in raw_edag_defs.split(",") if t.strip()):
                if def_name.startswith("-"):
                    return _reject_json(
                        "REJECT_ACTION_OPTION_INJECTION",
                        f"INPUT_EXPR_DAG_DEF_TARGETS entry must not start with '-': {def_name!r}",
                    )
                args.extend(["--def-target", def_name])
    elif norm_mode == "check-reporeuse":
        if base_path:
            args.extend(["--incumbent", base_path])
        args.append(target)
    else:
        args.append(target)

    if mode == "check-ast-v3" or (mode == "check-ast" and ast_v3):
        args.append("--ast-v3")
    if norm_mode in ("check-lean", "check-lean-v3") and strict:
        args.append("--strict")
    if norm_mode == "check-lean" and spec_bridge:
        args.append("--spec-bridge")
    if norm_mode == "check-lean":
        if no_print_axioms:
            args.append("--no-print-axioms")
        if scan_imports:
            args.append("--scan-imports")
        if project_root:
            args.extend(["--project-root", project_root])
        if max_import_depth_val is not None:
            args.extend(["--max-import-depth", str(max_import_depth_val)])
        if max_import_files_val is not None:
            args.extend(["--max-import-files", str(max_import_files_val)])
        if req_resolved:
            args.append("--require-all-imports-resolved")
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
        if lean_timeout_val is not None:
            args.extend(["--lean-timeout-s", str(lean_timeout_val)])
        if max_workers_val is not None:
            args.extend(["--max-workers", str(max_workers_val)])
    if sarif_out and mode in SARIF_OUT_MODES:
        args.extend(["--sarif-out", sarif_out])
    args.extend(["--format", fmt])
    return _invoke_cli_safe(args, sarif_out=sarif_out)


if __name__ == "__main__":
    raise SystemExit(run_from_env())
