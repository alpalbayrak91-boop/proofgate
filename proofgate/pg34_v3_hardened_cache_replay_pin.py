#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate PG-34 v3 / v3.1 — Hardened Certified .olean Cache, CLI Invocation,
Wrapper-Unrolled PR Workflow Flag Guard, Live .olean Replay Manifest,
Transitive Extracted-Change Replay Closure, Cycle/Digest Fail-Closed,
Statement-Pin & Claim-Map Gate + Zero-Global Pure-AST Readiness Gate.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
from typing import Any, Sequence

SEMANTIC_ENV_PREFIXES = ("LEAN_", "LAKE_", "ELAN_", "RESERVOIR_")
NON_SEMANTIC_ENV_KEYS = frozenset({"LEAN_NUM_THREADS"})
REQUIRED_BINARIES = frozenset({"lean", "lake", "leanchecker"})
_HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")
_ENV_ASSIGN_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*=")
_LAKE_FLAGS_WITH_ARG = frozenset({"-d", "--dir", "-f", "--file", "-K"})
_ENV_FLAGS_WITH_ARG = frozenset({"-u", "--unset", "-C", "--chdir", "-S", "--split-string"})
_TIMEOUT_FLAGS_WITH_ARG = frozenset({"-k", "--kill-after", "-s", "--signal"})
_NICE_FLAGS_WITH_ARG = frozenset({"-n", "--adjustment"})
_OLEAN_MAGIC = b"olean"


def _canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def is_valid_sha256(val: Any) -> bool:
    return isinstance(val, str) and bool(_HEX64_RE.fullmatch(val))


def is_strict_nonneg_int(val: Any) -> bool:
    return type(val) is int and val >= 0


def filter_semantic_env(
    env_vars: dict[str, str],
    extra_cache_env: tuple[str, ...] = (),
) -> dict[str, str]:
    extra_set = set(extra_cache_env)
    out: dict[str, str] = {}
    for k, v in env_vars.items():
        if k in NON_SEMANTIC_ENV_KEYS and k not in extra_set:
            continue
        if k in extra_set or any(k.startswith(pref) for pref in SEMANTIC_ENV_PREFIXES):
            out[k] = v
    return dict(sorted(out.items()))


def compute_lean_cache_key(
    lean_version: str,
    compile_flags: Sequence[str] = (),
    dependency_digests: Sequence[str] | dict[str, str] = (),
    extra_context: dict[str, Any] | None = None,
) -> str:
    """Compute a canonical SHA-256 build cache key sensitive to Lean version,
    order-invariant compiler flags, and order-invariant dependency digests.

    Version transitions (e.g. 4.36.0 -> 4.37.0-rc1) always produce a distinct
    key so stale .olean build caches cannot be reused across toolchains.
    """
    if not isinstance(lean_version, str) or not lean_version.strip():
        raise ValueError("EMPTY_LEAN_VERSION")
    if isinstance(compile_flags, (str, bytes)):
        raise TypeError("compile_flags must be a sequence of strings, not str/bytes")
    canon_flags = sorted({str(flag).strip() for flag in compile_flags if isinstance(flag, str) and flag.strip()})
    if isinstance(dependency_digests, dict):
        canon_deps = sorted(
            f"{str(k).strip()}={str(v).strip()}"
            for k, v in dependency_digests.items()
            if isinstance(k, str) and k.strip() and isinstance(v, str) and v.strip()
        )
    elif isinstance(dependency_digests, (str, bytes)):
        raise TypeError("dependency_digests must be a dict or sequence of strings, not str/bytes")
    else:
        canon_deps = sorted({str(d).strip() for d in dependency_digests if isinstance(d, str) and d.strip()})
    payload: dict[str, Any] = {
        "schema": "pg34-lean-cache-key-v1",
        "lean_version": lean_version.strip(),
        "compile_flags": canon_flags,
        "dependency_digests": canon_deps,
    }
    if extra_context is not None:
        payload["extra_context"] = extra_context
    return _canonical_sha256(payload)


def compute_certified_cache_key_v3(
    toolchain: str,
    manifest_sha256: str,
    lakefile_sha256: str,
    binary_hashes: dict[str, str],
    framework_compiled_sha256: str,
    env_vars: dict[str, str],
    extra_cache_env: tuple[str, ...] = (),
    compile_flags: Sequence[str] = (),
    dependency_digests: Sequence[str] | dict[str, str] = (),
) -> dict[str, Any]:
    errors: list[str] = []
    if not isinstance(toolchain, str) or not toolchain.strip():
        errors.append("EMPTY_TOOLCHAIN")
    if not is_valid_sha256(manifest_sha256):
        errors.append("INVALID_MANIFEST_SHA256")
    if not is_valid_sha256(lakefile_sha256):
        errors.append("INVALID_LAKEFILE_SHA256")
    if not is_valid_sha256(framework_compiled_sha256):
        errors.append("INVALID_FRAMEWORK_SHA256")
    if not isinstance(binary_hashes, dict):
        errors.append("INVALID_BINARY_HASHES")
    else:
        missing_bins = sorted(REQUIRED_BINARIES - set(binary_hashes.keys()))
        if missing_bins:
            errors.append(f"MISSING_REQUIRED_BINARIES:{','.join(missing_bins)}")
        for bk, bv in sorted(binary_hashes.items()):
            if not is_valid_sha256(bv):
                errors.append(f"INVALID_BINARY_SHA256:{bk}")
    if errors:
        return {"ok": False, "cache_key": None, "errors": errors, "reasons": list(errors)}
    extra_context = {
        "schema": "pg34-v3-cache-key",
        "manifest_sha256": manifest_sha256,
        "lakefile_sha256": lakefile_sha256,
        "binary_hashes": dict(sorted(binary_hashes.items())),
        "framework_compiled_sha256": framework_compiled_sha256,
        "semantic_env": filter_semantic_env(env_vars, extra_cache_env),
    }
    cache_key = compute_lean_cache_key(
        lean_version=toolchain.strip(),
        compile_flags=compile_flags,
        dependency_digests=dependency_digests,
        extra_context=extra_context,
    )
    return {"ok": True, "cache_key": cache_key, "errors": [], "reasons": []}


def unwrap_command_prefixes_v3(cmd_tokens: tuple[str, ...]) -> tuple[str, ...]:
    toks = tuple(cmd_tokens)
    while toks:
        if _ENV_ASSIGN_RE.match(toks[0]):
            toks = toks[1:]
            continue
        first = os.path.basename(toks[0])
        if first == "env":
            idx = 1
            skip_next = False
            while idx < len(toks):
                t = toks[idx]
                if skip_next:
                    skip_next = False
                    idx += 1
                    continue
                if t == "--":
                    idx += 1
                    break
                if t in _ENV_FLAGS_WITH_ARG:
                    skip_next = True
                    idx += 1
                    continue
                if t.startswith("-") or _ENV_ASSIGN_RE.match(t):
                    idx += 1
                    continue
                break
            if idx == 0:
                break
            toks = toks[idx:]
            continue
        if first == "elan" and len(toks) >= 2 and toks[1] == "run":
            idx = 2
            while idx < len(toks) and toks[idx].startswith("-"):
                if toks[idx] == "--":
                    idx += 1
                    break
                idx += 1
            if idx < len(toks):
                idx += 1
            toks = toks[idx:]
            continue
        if first == "timeout":
            idx = 1
            skip_next = False
            while idx < len(toks):
                t = toks[idx]
                if skip_next:
                    skip_next = False
                    idx += 1
                    continue
                if t in _TIMEOUT_FLAGS_WITH_ARG:
                    skip_next = True
                    idx += 1
                    continue
                if t.startswith("-"):
                    idx += 1
                    continue
                idx += 1
                break
            toks = toks[idx:]
            continue
        if first == "nice":
            idx = 1
            skip_next = False
            while idx < len(toks):
                t = toks[idx]
                if skip_next:
                    skip_next = False
                    idx += 1
                    continue
                if t in _NICE_FLAGS_WITH_ARG:
                    skip_next = True
                    idx += 1
                    continue
                if t.startswith("-"):
                    idx += 1
                    continue
                break
            toks = toks[idx:]
            continue
        break
    return toks


def audit_ci_invocation_mode_v3(
    cmd_tokens: tuple[str, ...],
    upstream_dirty: bool,
) -> dict[str, Any]:
    if not cmd_tokens:
        return {"safe": False, "reasons": ["EMPTY_COMMAND"], "command": ""}
    reasons: list[str] = []
    joined = " ".join(cmd_tokens)
    core_tokens = unwrap_command_prefixes_v3(tuple(cmd_tokens))
    if not core_tokens:
        return {"safe": False, "reasons": ["EMPTY_COMMAND"], "command": joined}

    norm_first = os.path.basename(core_tokens[0])
    is_env_lean = False
    if norm_first == "lake":
        idx = 1
        skip_next = False
        subcmd = None
        subcmd_idx = -1
        while idx < len(core_tokens):
            tok = core_tokens[idx]
            if skip_next:
                skip_next = False
                idx += 1
                continue
            if tok in _LAKE_FLAGS_WITH_ARG:
                skip_next = True
                idx += 1
                continue
            if tok.startswith("-"):
                idx += 1
                continue
            subcmd = tok
            subcmd_idx = idx
            break
        if subcmd == "env" and subcmd_idx + 1 < len(core_tokens):
            rem = unwrap_command_prefixes_v3(core_tokens[subcmd_idx + 1 :])
            j = 0
            while j < len(rem) and rem[j].startswith("-"):
                j += 1
            if j < len(rem) and os.path.basename(rem[j]) == "lean":
                is_env_lean = True
    if is_env_lean and upstream_dirty:
        reasons.append("STALE_OLEAN_AND_LEANOPTIONS_BYPASS")

    for i, tok in enumerate(core_tokens):
        if tok.startswith("--trust="):
            if tok.split("=", 1)[1] != "0":
                reasons.append(f"UNSAFE_TRUST_FLAG:{tok}")
        elif tok in ("--trust", "-t"):
            if i + 1 >= len(core_tokens):
                reasons.append(f"UNSAFE_TRUST_FLAG_MISSING_ARG:{tok}")
            elif core_tokens[i + 1] != "0":
                reasons.append(f"UNSAFE_TRUST_FLAG:{tok} {core_tokens[i + 1]}")
        elif tok.startswith("-t") and len(tok) > 2:
            tail = tok[3:] if tok[2] == "=" else tok[2:]
            if tail.isdigit() and tail != "0":
                reasons.append(f"UNSAFE_TRUST_FLAG:{tok}")
        elif tok in ("--load-dynlib", "--plugin") or tok.startswith(("--load-dynlib=", "--plugin=")):
            reasons.append(f"UNSAFE_NATIVE_PLUGIN_FLAG:{tok}")
        elif tok.startswith("-D"):
            if len(tok) > 2:
                opt = tok[2:]
            else:
                opt = core_tokens[i + 1] if i + 1 < len(core_tokens) else ""
                if opt.endswith("=") and i + 2 < len(core_tokens):
                    opt = opt + core_tokens[i + 2]
            compact = opt.replace(" ", "")
            if compact.lower() == "warningaserror=false":
                reasons.append("UNSAFE_WAE_OVERRIDE")
            if compact.lower() == "debug.skipkerneltc=true":
                reasons.append("UNSAFE_SKIP_KERNEL_TC")
    return {"safe": len(reasons) == 0, "reasons": reasons, "command": joined}


def detect_import_cycle(
    modules: tuple[str, ...] | list[str],
    imports: dict[str, tuple[str, ...]],
) -> bool:
    mod_set = set(modules)
    state: dict[str, int] = {}

    def dfs(u: str) -> bool:
        state[u] = 1
        for dep in imports.get(u, ()):
            if dep not in mod_set:
                continue
            st = state.get(dep, 0)
            if st == 1:
                return True
            if st == 0 and dfs(dep):
                return True
        state[u] = 2
        return False

    for m in modules:
        if state.get(m, 0) == 0 and dfs(m):
            return True
    return False


def compute_largest_import_closed_restorable_v3(
    modules: tuple[str, ...],
    imports: dict[str, tuple[str, ...]],
    cache_key_match: bool,
    cached_source_sha: dict[str, str],
    current_source_sha: dict[str, str],
    cached_olean_sha: dict[str, str],
    current_olean_sha: dict[str, str],
    extracted_dependent: frozenset[str] = frozenset(),
    extracted_changed: bool = False,
    toctou_mutated: frozenset[str] = frozenset(),
) -> dict[str, Any]:
    all_sorted = sorted(set(modules))
    has_cycle = detect_import_cycle(all_sorted, imports)
    if (not cache_key_match) or has_cycle:
        return {
            "restorable": [],
            "must_rebuild": all_sorted,
            "must_replay": all_sorted,
            "import_closed": True,
            "cycle_detected": has_cycle,
            "disjoint_ok": True,
        }
    restorable: set[str] = set()
    for m in all_sorted:
        c_src = cached_source_sha.get(m)
        n_src = current_source_sha.get(m)
        c_ol = cached_olean_sha.get(m)
        n_ol = current_olean_sha.get(m)
        if (
            is_valid_sha256(c_src)
            and is_valid_sha256(n_src)
            and is_valid_sha256(c_ol)
            and is_valid_sha256(n_ol)
            and c_src == n_src
            and c_ol == n_ol
            and m not in toctou_mutated
            and not (extracted_changed and m in extracted_dependent)
        ):
            restorable.add(m)
    changed = True
    while changed:
        changed = False
        for m in list(restorable):
            if any(d not in restorable for d in imports.get(m, ())):
                restorable.remove(m)
                changed = True
    must_rebuild = sorted(m for m in all_sorted if m not in restorable)
    must_replay = list(must_rebuild)
    is_closed = all(all(d in restorable for d in imports.get(m, ())) for m in restorable)
    disjoint_ok = len(restorable & set(must_replay)) == 0
    return {
        "restorable": sorted(restorable),
        "must_rebuild": must_rebuild,
        "must_replay": must_replay,
        "import_closed": is_closed,
        "cycle_detected": False,
        "disjoint_ok": disjoint_ok,
    }


def verify_statement_pin_and_claim_map_v3(
    pinned_statements: dict[str, str],
    candidate_statements: dict[str, str],
    claim_map: list[dict[str, Any]],
    repo_files: dict[str, bytes],
) -> dict[str, Any]:
    reasons: list[str] = []
    if not pinned_statements:
        reasons.append("EMPTY_PINNED_STATEMENTS")
    if not claim_map:
        reasons.append("EMPTY_CLAIM_MAP")
    for thm, expected_sig in sorted(pinned_statements.items()):
        got = candidate_statements.get(thm)
        if got is None:
            reasons.append(f"STATEMENT_PIN_MISSING:{thm}")
        elif " ".join(got.split()) != " ".join(expected_sig.split()):
            reasons.append(f"STATEMENT_PIN_DRIFT:{thm}")
    seen_paths: set[str] = set()
    for entry in claim_map:
        path = entry.get("path")
        if not isinstance(path, str) or not path or path in seen_paths:
            reasons.append(f"CLAIM_MAP_INVALID_OR_DUP_PATH:{path}")
            continue
        seen_paths.add(path)
        sz = entry.get("size_bytes")
        sha = entry.get("sha256")
        if not is_strict_nonneg_int(sz):
            reasons.append(f"CLAIM_MAP_INVALID_SIZE_TYPE:{path}")
            continue
        if not is_valid_sha256(sha):
            reasons.append(f"CLAIM_MAP_INVALID_SHA256_FORMAT:{path}")
            continue
        if path not in repo_files:
            reasons.append(f"CLAIM_MAP_MISSING_FILE:{path}")
            continue
        data = repo_files[path]
        if len(data) != sz:
            reasons.append(f"CLAIM_MAP_SIZE_MISMATCH:{path}")
        if hashlib.sha256(data).hexdigest() != sha:
            reasons.append(f"CLAIM_MAP_HASH_MISMATCH:{path}")
    return {"ok": len(reasons) == 0, "reasons": reasons}


def pg34_v3_gate_bps(s1: int, s2: int, s3: int, s4: int, s5: int) -> int:
    if (
        (type(s1) is not int)
        or (type(s2) is not int)
        or (type(s3) is not int)
        or (type(s4) is not int)
        or (type(s5) is not int)
    ):
        return -30000
    if (
        (s1 < 0) or (s1 > 100)
        or (s2 < 0) or (s2 > 100)
        or (s3 < 0) or (s3 > 100)
        or (s4 < 0) or (s4 > 100)
        or (s5 < 0) or (s5 > 100)
    ):
        return -29000
    if (s1 < 60) or (s2 < 60) or (s3 < 60) or (s4 < 60) or (s5 < 60):
        return -26000
    return (
        4200
        + 2 * (s1 - 60)
        + 2 * (s2 - 60)
        + 2 * (s3 - 60)
        + 2 * (s4 - 60)
        + 2 * (s5 - 60)
        + 2 * (s1 - 60) * (s2 - 60)
    )


def pure_ast_pg34_v31_pr_gate_bps(s1: int, s2: int, s3: int, s4: int, s5: int, s6: int) -> int:
    for v in (s1, s2, s3, s4, s5, s6):
        if (v is True) or (v is False) or (v is None) or (f"{v!r}" != f"{v}") or ("." in f"{v!r}") or ("j" in f"{v!r}"):
            return -30000
    if (
        (s1 < 0) or (s1 > 100)
        or (s2 < 0) or (s2 > 100)
        or (s3 < 0) or (s3 > 100)
        or (s4 < 0) or (s4 > 100)
        or (s5 < 0) or (s5 > 100)
        or (s6 < 0) or (s6 > 100)
    ):
        return -29000
    if (s1 < 60) or (s2 < 60) or (s3 < 60) or (s4 < 60) or (s5 < 60) or (s6 < 60):
        return -26000
    return (
        4200
        + 2 * (s1 - 60)
        + 2 * (s2 - 60)
        + 2 * (s3 - 60)
        + 2 * (s4 - 60)
        + 2 * (s5 - 60)
        + 2 * (s6 - 60)
        + 2 * (s1 - 60) * (s2 - 60)
    )


def to_sarif_v210(audit_id: str, findings: list[dict[str, Any]]) -> dict[str, Any]:
    rules: list[dict[str, Any]] = []
    seen_rules: set[str] = set()
    results = []
    for f in findings:
        rid = str(f["rule_id"])
        if rid not in seen_rules:
            seen_rules.add(rid)
            rules.append({
                "id": rid,
                "shortDescription": {"text": f"ProofGate PG-34 v3 diagnostic {rid}"},
            })
        start_line = f.get("start_line", 1)
        if type(start_line) is not int or start_line < 1:
            start_line = 1
        results.append({
            "ruleId": rid,
            "level": "error",
            "message": {"text": str(f["message"])},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(str(f.get("uri", "lakefile.lean")))},
                    "region": {"startLine": start_line},
                }
            }],
        })
    return {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-PG34-v3",
                    "version": "3.1.0",
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    "rules": rules,
                }
            },
            "automationDetails": {"id": audit_id},
            "results": results,
        }],
    }


def _extract_run_commands_from_yaml_text(yaml_text: str) -> list[str]:
    cmds: list[str] = []
    lines = yaml_text.splitlines()
    i = 0
    while i < len(lines):
        raw = lines[i]
        stripped = raw.strip()
        if stripped.startswith("#") or not stripped:
            i += 1
            continue
        m_inline = re.match(r"^(\s*(?:-\s+)?)run\s*:\s*(.+)\Z", raw)
        if m_inline:
            rhs = m_inline.group(2).strip()
            if rhs in ("|", "|-", "|+", ">", ">-", ">+"):
                base_indent = len(raw) - len(raw.lstrip(" "))
                i += 1
                while i < len(lines):
                    sub = lines[i]
                    if sub.strip() and (len(sub) - len(sub.lstrip(" "))) <= base_indent:
                        break
                    if sub.strip() and not sub.strip().startswith("#"):
                        cmds.append(sub.strip())
                    i += 1
                continue
            cmds.append(rhs.strip("'\""))
        i += 1
    expanded: list[str] = []
    for cmd_line in cmds:
        for seg in re.split(r"\s*(?:&&|\|\||;|\|)\s*", cmd_line):
            seg_s = seg.strip()
            if seg_s:
                expanded.append(seg_s)
    return expanded


def _targets_lean_or_pg_cli(tokens: tuple[str, ...]) -> bool:
    unwrapped = unwrap_command_prefixes_v3(tokens)
    if not unwrapped:
        return False
    exe = os.path.basename(unwrapped[0])
    if exe in ("lean", "lake", "leanchecker"):
        return True
    if exe in ("python", "python3") and len(unwrapped) >= 3 and unwrapped[1] == "-m" and unwrapped[2] == "proofgate.cli":
        return True
    return False


def audit_workflow_yaml_cli_and_olean_cache_v3(
    workflow_files: dict[str, str],
    require_proofgate_yml: bool = True,
) -> dict[str, Any]:
    violations: list[str] = []
    audited_commands: list[dict[str, Any]] = []
    if not workflow_files:
        return {
            "verdict": "REJECT",
            "primary_code": "PG34_V3_NO_WORKFLOW_FILES",
            "violations": ["PG34_V3_NO_WORKFLOW_FILES"],
            "audited_command_count": 0,
        }

    pg_yml_key = None
    for k in sorted(workflow_files.keys()):
        if os.path.basename(k) == "proofgate.yml":
            pg_yml_key = k
            break

    if require_proofgate_yml and pg_yml_key is None:
        violations.append("PG34_V3_MISSING_PROOFGATE_WORKFLOW:.github/workflows/proofgate.yml")
    elif pg_yml_key is not None:
        pg_txt = workflow_files[pg_yml_key]
        if chr(36) in pg_txt:
            violations.append(f"PG34_V3_CHR36_IN_WORKFLOW:{pg_yml_key}")
        if not re.search(r"(?m)^\s*pull_request\s*:", pg_txt):
            violations.append(f"PG34_V3_MISSING_PR_TRIGGER:{pg_yml_key}")
        if "python3 -m proofgate.cli check-pg34-v3 --self-test --sarif-out pg34_v3.sarif" not in pg_txt:
            violations.append(f"PG34_V3_MISSING_SELFTEST_SARIF_STEP:{pg_yml_key}")
        if "--olean-cache-dir" not in pg_txt:
            violations.append(f"PG34_V3_MISSING_OLEAN_CACHE_AUDIT_STEP:{pg_yml_key}")

    for wf_path, wf_text in sorted(workflow_files.items()):
        uses_olean_cache_action = ("actions/cache@" in wf_text) and ("olean" in wf_text)
        has_certified_olean_verify = ("--olean-cache-dir" in wf_text) or ("leanchecker" in wf_text)
        if uses_olean_cache_action and not has_certified_olean_verify:
            violations.append(f"PG34_V3_UNPINNED_OLEAN_CACHE_ACTION:{wf_path}")

        for cmd_str in _extract_run_commands_from_yaml_text(wf_text):
            try:
                toks = tuple(shlex.split(cmd_str))
            except ValueError:
                toks = tuple(cmd_str.split())
            if not _targets_lean_or_pg_cli(toks):
                continue
            res = audit_ci_invocation_mode_v3(toks, upstream_dirty=True)
            audited_commands.append({"workflow": wf_path, "command": cmd_str, "safe": res["safe"], "reasons": res["reasons"]})
            if not res["safe"]:
                for r in res["reasons"]:
                    violations.append(f"{r}@{wf_path}")

    ok = len(violations) == 0
    return {
        "verdict": "ACCEPT" if ok else "REJECT",
        "primary_code": "PG34_V3_WORKFLOW_PASS" if ok else violations[0].split("@", 1)[0],
        "violations": violations,
        "audited_command_count": len(audited_commands),
        "audited_commands": audited_commands,
    }


def _resolve_lean_binaries() -> dict[str, Path]:
    elan_bin = Path.home() / ".elan" / "bin"
    found: dict[str, Path] = {}
    for name in ("lean", "lake", "leanchecker"):
        which_hit = shutil.which(name)
        if which_hit:
            found[name] = Path(which_hit).resolve()
        elif (elan_bin / name).is_file():
            found[name] = (elan_bin / name).resolve()
    return found


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_or_populate_olean_cache_v3(
    cache_dir: str | os.PathLike[str],
    lean_files: Sequence[str | os.PathLike[str]],
    require_toolchain: bool = False,
) -> dict[str, Any]:
    cdir = Path(cache_dir)
    cdir.mkdir(parents=True, exist_ok=True)
    src_paths = [Path(p) for p in lean_files]
    if not src_paths:
        return {
            "verdict": "REJECT",
            "primary_code": "PG34_V3_NO_LEAN_FILES",
            "violations": ["PG34_V3_NO_LEAN_FILES"],
        }
    for sp in src_paths:
        if not sp.is_file():
            return {
                "verdict": "REJECT",
                "primary_code": "PG34_V3_MISSING_LEAN_SOURCE",
                "violations": [f"PG34_V3_MISSING_LEAN_SOURCE:{sp}"],
            }

    bins = _resolve_lean_binaries()
    missing_bins = sorted(REQUIRED_BINARIES - set(bins.keys()))
    if missing_bins:
        if require_toolchain:
            code = f"MISSING_REQUIRED_BINARIES:{','.join(missing_bins)}"
            return {"verdict": "REJECT", "primary_code": code, "violations": [code]}
        return {
            "verdict": "SKIPPED_NO_TOOLCHAIN",
            "primary_code": "PG34_V3_SKIPPED_NO_TOOLCHAIN",
            "violations": [],
            "missing_binaries": missing_bins,
        }

    ver_proc = subprocess.run([str(bins["lean"]), "--version"], capture_output=True, text=True, check=False)
    toolchain_str = (ver_proc.stdout.splitlines()[0].strip() if ver_proc.returncode == 0 and ver_proc.stdout else "")
    bin_hashes = {k: _sha256_file(v) for k, v in sorted(bins.items())}
    fw_sha = _sha256_file(Path(__file__).resolve())
    manifest_ref = hashlib.sha256(
        "|".join(f"{sp.stem}:{_sha256_file(sp)}" for sp in sorted(src_paths, key=lambda p: p.stem)).encode("utf-8")
    ).hexdigest()
    lakefile_ref = hashlib.sha256(b"pure-init-standalone-lean-4.36").hexdigest()
    ck_res = compute_certified_cache_key_v3(
        toolchain=toolchain_str,
        manifest_sha256=manifest_ref,
        lakefile_sha256=lakefile_ref,
        binary_hashes=bin_hashes,
        framework_compiled_sha256=fw_sha,
        env_vars={k: v for k, v in os.environ.items() if isinstance(v, str)},
        compile_flags=("--trust=0", "-DwarningAsError=true"),
        dependency_digests={sp.stem: _sha256_file(sp) for sp in sorted(src_paths, key=lambda p: p.stem)},
    )
    if not ck_res["ok"]:
        return {
            "verdict": "REJECT",
            "primary_code": ck_res["errors"][0],
            "violations": list(ck_res["errors"]),
            "cache_key": ck_res,
        }

    manifest_file = cdir / "pg34_v3_manifest.json"
    prev_manifest: dict[str, Any] = {}
    if manifest_file.is_file():
        try:
            loaded = json.loads(manifest_file.read_text(encoding="utf-8"))
            if isinstance(loaded, dict):
                prev_manifest = loaded
        except (OSError, ValueError):
            prev_manifest = {}

    modules = tuple(sorted(sp.stem for sp in src_paths))
    src_by_mod = {sp.stem: sp for sp in src_paths}
    imports: dict[str, tuple[str, ...]] = {m: () for m in modules}
    current_src_sha = {m: _sha256_file(src_by_mod[m]) for m in modules}
    cached_src_sha = dict(prev_manifest.get("source_sha256") or {})
    cached_olean_sha = dict(prev_manifest.get("olean_sha256") or {})
    current_olean_sha: dict[str, str] = {}
    toctou_bad: set[str] = set()
    for m in modules:
        op = cdir / f"{m}.olean"
        if op.is_file():
            data = op.read_bytes()
            if data.startswith(_OLEAN_MAGIC):
                current_olean_sha[m] = hashlib.sha256(data).hexdigest()
            else:
                toctou_bad.add(m)

    cache_key_match = prev_manifest.get("cache_key") == ck_res["cache_key"]
    part = compute_largest_import_closed_restorable_v3(
        modules=modules,
        imports=imports,
        cache_key_match=cache_key_match,
        cached_source_sha=cached_src_sha,
        current_source_sha=current_src_sha,
        cached_olean_sha=cached_olean_sha,
        current_olean_sha=current_olean_sha,
        toctou_mutated=frozenset(toctou_bad),
    )

    violations: list[str] = []
    rebuilt: list[str] = []
    for m in part["must_rebuild"]:
        sp = src_by_mod[m]
        op = cdir / f"{m}.olean"
        cmd = (str(bins["lean"]), "--trust=0", "-DwarningAsError=true", "-o", str(op), str(sp))
        inv_audit = audit_ci_invocation_mode_v3(cmd, upstream_dirty=True)
        if not inv_audit["safe"]:
            violations.extend(inv_audit["reasons"])
            continue
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            violations.append(f"PG34_V3_LEAN_COMPILE_FAILED:{m}")
            continue
        if "sorryAx" in proc.stdout or "sorryAx" in proc.stderr:
            violations.append(f"PG34_V3_SORRY_AXIOM_DETECTED:{m}")
            continue
        if not op.is_file() or not op.read_bytes().startswith(_OLEAN_MAGIC):
            violations.append(f"PG34_V3_INVALID_OLEAN_MAGIC:{m}")
            continue
        current_olean_sha[m] = _sha256_file(op)
        rebuilt.append(m)

    replayed: list[str] = []
    if not violations:
        env_lc = dict(os.environ)
        existing_lp = env_lc.get("LEAN_PATH", "")
        env_lc["LEAN_PATH"] = f"{cdir}:{existing_lp}" if existing_lp else str(cdir)
        for m in modules:
            lc_proc = subprocess.run(
                [str(bins["leanchecker"]), m],
                env=env_lc,
                capture_output=True,
                text=True,
                check=False,
            )
            if lc_proc.returncode != 0:
                violations.append(f"PG34_V3_LEANCHECKER_REPLAY_FAILED:{m}")
            else:
                replayed.append(m)

    if not violations:
        new_manifest = {
            "schema": "pg34-v3-olean-manifest",
            "cache_key": ck_res["cache_key"],
            "toolchain": toolchain_str,
            "binary_hashes": bin_hashes,
            "source_sha256": current_src_sha,
            "olean_sha256": current_olean_sha,
        }
        manifest_file.write_text(json.dumps(new_manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    ok = len(violations) == 0
    return {
        "verdict": "ACCEPT" if ok else "REJECT",
        "primary_code": "PG34_V3_OLEAN_CACHE_PASS" if ok else violations[0],
        "violations": violations,
        "cache_key": ck_res["cache_key"],
        "cache_key_hit": cache_key_match,
        "restorable": part["restorable"],
        "rebuilt": rebuilt,
        "replayed": replayed,
    }


def run_pg34_v3_suite_32() -> dict[str, Any]:
    def h(s: str) -> str:
        return hashlib.sha256(s.encode("utf-8")).hexdigest()

    bins = {"lean": h("lean-4.36"), "lake": h("lake-4.36"), "leanchecker": h("lc-4.36")}
    env = {"LEAN_PATH": "/opt/lean", "LEAN_NUM_THREADS": "4", "PATH": "/usr/bin"}
    k0 = compute_certified_cache_key_v3("v4.36.0", h("man"), h("lf"), bins, h("fw"), env)
    mods = ("A", "B", "C", "D")
    imps = {"A": (), "B": ("A",), "C": ("B",), "D": ()}
    ssha = {m: h("s" + m) for m in mods}
    osha = {m: h("o" + m) for m in mods}
    sb = b"theorem main_ok : 1 + 1 = 2 := rfl\n"
    good_claim = [{"path": "Main.lean", "size_bytes": len(sb), "sha256": hashlib.sha256(sb).hexdigest()}]
    good_pin = {"main_ok": "1 + 1 = 2"}

    checks: list[tuple[str, bool, bool]] = []
    checks.append(("B01_key_valid", True, k0["ok"] and is_valid_sha256(k0["cache_key"])))
    checks.append(("B02_threads_noop", True, compute_certified_cache_key_v3("v4.36.0", h("man"), h("lf"), bins, h("fw"), {**env, "LEAN_NUM_THREADS": "16"})["cache_key"] == k0["cache_key"]))
    checks.append(("B03_unrelated_env", True, compute_certified_cache_key_v3("v4.36.0", h("man"), h("lf"), bins, h("fw"), {**env, "HOME": "/tmp"})["cache_key"] == k0["cache_key"]))
    r0 = compute_largest_import_closed_restorable_v3(mods, imps, True, ssha, ssha, osha, osha)
    checks.append(("B04_full_clean_hit", True, r0["restorable"] == ["A", "B", "C", "D"] and r0["must_replay"] == [] and r0["disjoint_ok"]))
    r1 = compute_largest_import_closed_restorable_v3(mods, imps, True, ssha, {**ssha, "C": h("sC2")}, osha, osha)
    checks.append(("B05_leaf_rebuild", True, r1["restorable"] == ["A", "B", "D"] and r1["must_replay"] == ["C"] and r1["disjoint_ok"]))
    r2 = compute_largest_import_closed_restorable_v3(mods, imps, True, ssha, {**ssha, "B": h("sB2")}, osha, osha)
    checks.append(("B06_mid_cascade", True, r2["restorable"] == ["A", "D"] and r2["must_replay"] == ["B", "C"] and r2["disjoint_ok"]))
    checks.append(("B07_lake_lean_ok", True, audit_ci_invocation_mode_v3(("lake", "lean", "--trust=0", "P/B.lean"), True)["safe"]))
    checks.append(("B08_lake_build_ok", True, audit_ci_invocation_mode_v3(("lake", "build", "P.B"), True)["safe"]))
    checks.append(("B09_env_lean_clean", True, audit_ci_invocation_mode_v3(("lake", "env", "lean", "P/B.lean"), False)["safe"]))
    checks.append(("B10_pin_claim_ok", True, verify_statement_pin_and_claim_map_v3(good_pin, {"main_ok": "1  +  1 = 2"}, good_claim, {"Main.lean": sb})["ok"]))
    checks.append(("B11_gate_pass", True, pg34_v3_gate_bps(100, 100, 100, 100, 100) == 7800))

    checks.append(("A01_lean_path_mut", False, compute_certified_cache_key_v3("v4.36.0", h("man"), h("lf"), bins, h("fw"), {**env, "LEAN_PATH": "/tmp/custom"})["cache_key"] == k0["cache_key"]))
    checks.append(("A02_lake_env_mut", False, compute_certified_cache_key_v3("v4.36.0", h("man"), h("lf"), bins, h("fw"), {**env, "LAKE_NO_CACHE": "1"})["cache_key"] == k0["cache_key"]))
    checks.append(("A03_empty_toolchain", False, compute_certified_cache_key_v3("", h("man"), h("lf"), bins, h("fw"), env)["ok"]))
    checks.append(("A04_missing_lc_bin", False, compute_certified_cache_key_v3("v4.36.0", h("man"), h("lf"), {"lean": h("l"), "lake": h("k")}, h("fw"), env)["ok"]))
    checks.append(("A05_short_sha_key", False, compute_certified_cache_key_v3("v4.36.0", "badsha", h("lf"), bins, h("fw"), env)["ok"]))
    checks.append(("A06_env_lean_dirty", False, audit_ci_invocation_mode_v3(("lake", "env", "lean", "P/B.lean"), True)["safe"]))
    checks.append(("A07_dir_flag_bypass", False, audit_ci_invocation_mode_v3(("lake", "--dir=.", "env", "lean", "P/B.lean"), True)["safe"]))
    checks.append(("A08_abspath_bypass", False, audit_ci_invocation_mode_v3(("/opt/elan/bin/lake", "env", "/opt/elan/bin/lean", "P/B.lean"), True)["safe"]))
    checks.append(("A09_trust_1000", False, audit_ci_invocation_mode_v3(("lake", "lean", "--trust=1000", "P/B.lean"), False)["safe"]))
    checks.append(("A10_wae_false", False, audit_ci_invocation_mode_v3(("lake", "lean", "-DwarningAsError=false", "P/B.lean"), False)["safe"]))
    checks.append(("A11_skip_kernel_tc", False, audit_ci_invocation_mode_v3(("lake", "lean", "-Ddebug.skipKernelTC=true", "P/B.lean"), False)["safe"]))
    r_ext = compute_largest_import_closed_restorable_v3(mods, imps, True, ssha, ssha, osha, osha, frozenset({"A"}), True)
    checks.append(("A12_ext_no_overlap", False, "A" in r_ext["restorable"]))
    checks.append(("A13_ext_cascade_BC", False, ("B" in r_ext["restorable"]) or ("C" in r_ext["restorable"]) or ("B" not in r_ext["must_replay"]) or ("C" not in r_ext["must_replay"])))
    r_cyc = compute_largest_import_closed_restorable_v3(("A", "B"), {"A": ("B",), "B": ("A",)}, True, ssha, ssha, osha, osha)
    checks.append(("A14_import_cycle", False, len(r_cyc["restorable"]) > 0 or not r_cyc["cycle_detected"]))
    r_emp = compute_largest_import_closed_restorable_v3(("A",), {"A": ()}, True, {"A": ""}, {"A": ""}, {"A": ""}, {"A": ""})
    checks.append(("A15_empty_digest", False, len(r_emp["restorable"]) > 0))
    r_toc = compute_largest_import_closed_restorable_v3(mods, imps, True, ssha, ssha, osha, osha, toctou_mutated=frozenset({"B"}))
    checks.append(("A16_toctou_cascade", False, "B" in r_toc["restorable"] or "C" in r_toc["restorable"]))
    checks.append(("A17_empty_manifest", False, verify_statement_pin_and_claim_map_v3({}, {}, [], {})["ok"]))
    checks.append(("A18_bool_size_spoof", False, verify_statement_pin_and_claim_map_v3({"t": "1=1"}, {"t": "1=1"}, [{"path": "A.lean", "size_bytes": True, "sha256": h("x")}], {"A.lean": b"x"})["ok"]))
    checks.append(("A19_pin_weakening", False, verify_statement_pin_and_claim_map_v3(good_pin, {"main_ok": "True"}, good_claim, {"Main.lean": sb})["ok"]))
    checks.append(("A20_claim_tamper", False, verify_statement_pin_and_claim_map_v3(good_pin, good_pin, good_claim, {"Main.lean": b"sorry"})["ok"]))
    checks.append(("A21_gate_bool_hostile", False, pg34_v3_gate_bps(True, 90, 90, 90, 90) != -30000))

    tp = sum(1 for _, e, a in checks if (not e) and (not a))
    fn = sum(1 for _, e, a in checks if (not e) and a)
    tn = sum(1 for _, e, a in checks if e and a)
    fp = sum(1 for _, e, a in checks if e and (not a))
    all_p = (fn == 0 and fp == 0)
    out = {
        "suite": "PG34_V3_HARDENED_32",
        "verdict": "ACCEPT" if all_p else "REJECT",
        "primary_code": "PG34_V3_PASS" if all_p else "PG34_V3_REJECT",
        "violations": [] if all_p else ["PG34_V3_SUITE_FAILURE"],
        "total": len(checks),
        "tp": tp,
        "fn": fn,
        "tn": tn,
        "fp": fp,
        "recall_bps": (tp * 10000) // (tp + fn),
        "fpr_bps": (fp * 10000) // (tn + fp),
        "all_passed": all_p,
    }
    out["jcs_sha256"] = _canonical_sha256(out)
    return out


def run_pg34_v31_pr_ci_suite_44() -> dict[str, Any]:
    base = run_pg34_v3_suite_32()
    valid_pg_yml = (
        "name: ProofGate PG-34 v3 PR Gate\n"
        "on:\n"
        "  pull_request:\n"
        "jobs:\n"
        "  gate:\n"
        "    steps:\n"
        "      - uses: actions/cache@v4\n"
        "        with:\n"
        "          path: .pg34_olean_cache\n"
        "          key: pg34-v3-olean-v1\n"
        "      - run: python3 -m proofgate.cli check-pg34-v3 --self-test --sarif-out pg34_v3.sarif\n"
        "      - run: python3 -m proofgate.cli check-pg34-v3 --olean-cache-dir .pg34_olean_cache --lean-files formal/StatementPin.lean\n"
        "      - run: lean --trust=0 -DwarningAsError=true formal/StatementPin.lean\n"
    )
    extra: list[tuple[str, bool, bool]] = []
    extra.append(("B12_elan_lean_trust0_ok", True, audit_ci_invocation_mode_v3(("elan", "run", "v4.36.0", "lean", "--trust=0", "-DwarningAsError=true", "A.lean"), True)["safe"]))
    extra.append(("B13_short_t0_ok", True, audit_ci_invocation_mode_v3(("lean", "-t0", "-DwarningAsError=true", "A.lean"), True)["safe"]))
    extra.append(("B14_valid_proofgate_yml_ok", True, audit_workflow_yaml_cli_and_olean_cache_v3({".github/workflows/proofgate.yml": valid_pg_yml})["verdict"] == "ACCEPT"))
    extra.append(("B15_pure_ast_6ring_ok", True, pure_ast_pg34_v31_pr_gate_bps.__code__.co_names == () and pure_ast_pg34_v31_pr_gate_bps(100, 100, 100, 100, 100, 100) == 7880))

    ck_err = compute_certified_cache_key_v3("", "bad", "bad", {}, "bad", {})
    extra.append(("A22_d6_reasons_preserved", False, "EMPTY_TOOLCHAIN" not in ck_err.get("reasons", [])))
    extra.append(("A23_d7_elan_lake_env_lean_dirty", False, audit_ci_invocation_mode_v3(("elan", "run", "v4.36.0", "lake", "env", "lean", "P/B.lean"), True)["safe"]))
    extra.append(("A24_d7_env_wrap_lake_env_lean_dirty", False, audit_ci_invocation_mode_v3(("env", "LEAN_PATH=/tmp/custom", "lake", "env", "lean", "P/B.lean"), True)["safe"]))
    extra.append(("A25_d7_attached_short_t1", False, audit_ci_invocation_mode_v3(("lean", "-t1", "P/B.lean"), False)["safe"]))
    extra.append(("A26_d7_load_dynlib_plugin", False, audit_ci_invocation_mode_v3(("lean", "--trust=0", "--load-dynlib=/tmp/custom.so", "P/B.lean"), False)["safe"]))
    sarif_d8 = to_sarif_v210("d8", [{"rule_id": "R1", "message": "m1", "uri": "a.yml"}, {"rule_id": "R1", "message": "m2", "uri": "b.yml"}])
    extra.append(("A27_d8_sarif_missing_rules_or_region", False, [r["id"] for r in sarif_d8["runs"][0]["tool"]["driver"]["rules"]] != ["R1"] or sarif_d8["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["region"]["startLine"] != 1))
    unpinned_yml = valid_pg_yml.replace("--olean-cache-dir .pg34_olean_cache --lean-files formal/StatementPin.lean", "--self-test")
    extra.append(("A28_d9_unpinned_olean_cache_yml", False, audit_workflow_yaml_cli_and_olean_cache_v3({".github/workflows/proofgate.yml": unpinned_yml})["verdict"] == "ACCEPT"))
    tampered_flag_yml = valid_pg_yml + "      - run: lean --trust=1000 formal/StatementPin.lean\n"
    extra.append(("A29_d9_workflow_unsafe_flag_yml", False, audit_workflow_yaml_cli_and_olean_cache_v3({".github/workflows/proofgate.yml": tampered_flag_yml})["verdict"] == "ACCEPT"))

    tp_e = sum(1 for _, e, a in extra if (not e) and (not a))
    fn_e = sum(1 for _, e, a in extra if (not e) and a)
    tn_e = sum(1 for _, e, a in extra if e and a)
    fp_e = sum(1 for _, e, a in extra if e and (not a))

    tp = int(base["tp"]) + tp_e
    fn = int(base["fn"]) + fn_e
    tn = int(base["tn"]) + tn_e
    fp = int(base["fp"]) + fp_e
    all_p = bool(base["all_passed"]) and (fn_e == 0 and fp_e == 0)
    out = {
        "suite": "PG34_V31_PR_CI_44",
        "verdict": "ACCEPT" if all_p else "REJECT",
        "primary_code": "PG34_V31_PASS" if all_p else "PG34_V31_REJECT",
        "violations": [] if all_p else ["PG34_V31_SUITE_FAILURE"],
        "total": int(base["total"]) + len(extra),
        "tp": tp,
        "fn": fn,
        "tn": tn,
        "fp": fp,
        "recall_bps": (tp * 10000) // (tp + fn),
        "fpr_bps": (fp * 10000) // (tn + fp),
        "all_passed": all_p,
    }
    out["jcs_sha256"] = _canonical_sha256(out)
    return out


if __name__ == "__main__":
    rep32 = run_pg34_v3_suite_32()
    rep44 = run_pg34_v31_pr_ci_suite_44()
    assert rep32["all_passed"] and rep44["all_passed"], (rep32, rep44)
    print(json.dumps({"v3_32": rep32, "v31_44": rep44}, indent=2))
