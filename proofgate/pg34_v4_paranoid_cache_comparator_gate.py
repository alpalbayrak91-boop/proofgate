#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate PG-34 v4.0 — Lean 4.35/4.36 Paranoid Multi-Kernel Comparator,
Linker-Safe Cache Key, Export-Provenance CLI Guard, Canonical Path & Transitive
Definition Pin Gate, Native-Axiom Guard, and Dual-Coupled Supermodular Gate.

Closes 5 concrete soundness defects (D1..D5) verified in:
  - proofgate/pg34_v3_hardened_cache_replay_pin.py
  - github/proofgate/proofgate/lean_gate.py

Zero ASCII-36 characters; stdlib-only deterministic Python 3.12.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import hashlib
import json
import os
import posixpath
import re
from typing import Any, Iterable

SEMANTIC_ENV_PREFIXES = ("LEAN_", "LAKE_", "ELAN_", "RESERVOIR_")
LINKER_AND_CC_ENV_KEYS = frozenset({
    "LD_PRELOAD",
    "LD_LIBRARY_PATH",
    "DYLD_INSERT_LIBRARIES",
    "DYLD_LIBRARY_PATH",
    "MACOSX_DEPLOYMENT_TARGET",
    "CC",
    "CXX",
    "CFLAGS",
    "LDFLAGS",
    "C_INCLUDE_PATH",
})
NON_SEMANTIC_ENV_KEYS = frozenset({"LEAN_NUM_THREADS"})
REQUIRED_BASE_BINARIES = frozenset({"lean", "lake", "leanchecker"})
REQUIRED_PARANOID_KERNELS = frozenset({"con-leche", "con-ron", "nanoda", "lean4lean"})
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

_HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")
_LAKE_FLAGS_WITH_ARG = frozenset({"-d", "--dir", "-f", "--file", "-K", "--package"})
_ENV_FLAGS_WITH_ARG = frozenset({"-u", "--unset", "-C", "--chdir", "-S", "--split-string"})
_EXPORT_FLAGS = frozenset({
    "--from-export",
    "--solution-from-export",
    "--challenge-from-export",
})
_UNSAFE_D_OPTIONS = frozenset({
    "warningAsError=false",
    "weak.warningAsError=false",
    "debug.skipKernelTC=true",
    "weak.debug.skipKernelTC=true",
    "debug.proofAsSorry=true",
    "weak.debug.proofAsSorry=true",
    "debug.byAsSorry=true",
    "weak.debug.byAsSorry=true",
    "maxHeartbeats=0",
    "weak.maxHeartbeats=0",
})
_INVISIBLE_CODEPOINTS = frozenset(
    [0x00AD, 0x034F, 0x061C, 0x180E, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2060, 0xFEFF]
    + list(range(0x202A, 0x202F))
    + list(range(0x2066, 0x206A))
    + list(range(0xFE00, 0xFE10))
)


def _canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def is_valid_sha256(val: Any) -> bool:
    return isinstance(val, str) and bool(_HEX64_RE.fullmatch(val))


def is_strict_nonneg_int(val: Any) -> bool:
    return type(val) is int and val >= 0


def filter_semantic_env_v4(
    env_vars: dict[str, str],
    extra_cache_env: tuple[str, ...] = (),
) -> dict[str, str]:
    extra_set = set(extra_cache_env)
    out: dict[str, str] = {}
    for k, v in env_vars.items():
        if k in NON_SEMANTIC_ENV_KEYS and k not in extra_set:
            continue
        if (
            k in extra_set
            or k in LINKER_AND_CC_ENV_KEYS
            or any(k.startswith(pref) for pref in SEMANTIC_ENV_PREFIXES)
        ):
            out[k] = v
    return dict(sorted(out.items()))


def compute_certified_cache_key_v4(
    toolchain: str,
    platform_abi: str,
    manifest_sha256: str,
    lakefile_sha256: str,
    binary_hashes: dict[str, str],
    framework_compiled_sha256: str,
    env_vars: dict[str, str],
    *,
    paranoid_mode: bool = True,
    extra_cache_env: tuple[str, ...] = (),
) -> dict[str, Any]:
    errors: list[str] = []
    if not isinstance(toolchain, str) or not toolchain.strip():
        errors.append("EMPTY_TOOLCHAIN")
    if not isinstance(platform_abi, str) or not platform_abi.strip():
        errors.append("EMPTY_PLATFORM_ABI")
    if not is_valid_sha256(manifest_sha256):
        errors.append("INVALID_MANIFEST_SHA256")
    if not is_valid_sha256(lakefile_sha256):
        errors.append("INVALID_LAKEFILE_SHA256")
    if not is_valid_sha256(framework_compiled_sha256):
        errors.append("INVALID_FRAMEWORK_SHA256")
    if not isinstance(binary_hashes, dict):
        errors.append("INVALID_BINARY_HASHES")
    else:
        req_bins = set(REQUIRED_BASE_BINARIES)
        if paranoid_mode:
            req_bins |= REQUIRED_PARANOID_KERNELS
        missing_bins = sorted(req_bins - set(binary_hashes.keys()))
        if missing_bins:
            errors.append(f"MISSING_REQUIRED_BINARIES:{','.join(missing_bins)}")
        for bk, bv in sorted(binary_hashes.items()):
            if not is_valid_sha256(bv):
                errors.append(f"INVALID_BINARY_SHA256:{bk}")
    if errors:
        return {"ok": False, "cache_key": None, "errors": errors}
    payload = {
        "schema": "pg34-v4-cache-key",
        "toolchain": toolchain.strip(),
        "platform_abi": platform_abi.strip(),
        "paranoid_mode": bool(paranoid_mode),
        "manifest_sha256": manifest_sha256,
        "lakefile_sha256": lakefile_sha256,
        "binary_hashes": dict(sorted(binary_hashes.items())),
        "framework_compiled_sha256": framework_compiled_sha256,
        "semantic_env": filter_semantic_env_v4(env_vars, extra_cache_env),
    }
    return {"ok": True, "cache_key": _canonical_sha256(payload), "errors": []}


def _parse_strict_zero_trust(val: str) -> bool:
    return val == "0"


def audit_ci_invocation_mode_v4(
    cmd_tokens: tuple[str, ...],
    upstream_dirty: bool,
    *,
    adversarial_mode: bool = True,
    pinned_export_sha256: str | None = None,
) -> dict[str, Any]:
    if not cmd_tokens:
        return {"safe": False, "reasons": ["EMPTY_COMMAND"], "command": ""}
    reasons: list[str] = []
    joined = " ".join(cmd_tokens)
    norm_first = os.path.basename(cmd_tokens[0])

    is_env_lean = False
    is_comparator = False
    is_lean4checker = norm_first in ("lean4checker", "leanchecker")

    if norm_first == "lake":
        idx = 1
        skip_next = False
        subcmd = None
        subcmd_idx = -1
        while idx < len(cmd_tokens):
            tok = cmd_tokens[idx]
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
        if subcmd == "comparator":
            is_comparator = True
        if subcmd == "env" and subcmd_idx + 1 < len(cmd_tokens):
            j = subcmd_idx + 1
            skip_env_arg = False
            while j < len(cmd_tokens):
                t = cmd_tokens[j]
                if skip_env_arg:
                    skip_env_arg = False
                    j += 1
                    continue
                if t in _ENV_FLAGS_WITH_ARG:
                    skip_env_arg = True
                    j += 1
                    continue
                if t.startswith("-") or ("=" in t and not t.startswith("/")):
                    j += 1
                    continue
                bn = os.path.basename(t)
                if bn == "env":
                    j += 1
                    continue
                if bn == "lean":
                    is_env_lean = True
                elif bn in ("sh", "bash", "dash", "zsh"):
                    reasons.append("SHELL_WRAPPER_IN_LAKE_ENV")
                elif bn in ("lean4checker", "leanchecker"):
                    is_lean4checker = True
                break

    if is_env_lean and upstream_dirty:
        reasons.append("STALE_OLEAN_AND_LEANOPTIONS_BYPASS")

    if is_lean4checker and "--fresh" not in cmd_tokens:
        reasons.append("LEAN4CHECKER_MISSING_FRESH_FLAG")

    if is_comparator and adversarial_mode and "--paranoid" not in cmd_tokens:
        reasons.append("COMPARATOR_MISSING_PARANOID_FLAG")

    has_export_flag = False
    for i, tok in enumerate(cmd_tokens):
        if tok in _EXPORT_FLAGS or any(tok.startswith(f + "=") for f in _EXPORT_FLAGS):
            has_export_flag = True
        if tok.startswith("--trust="):
            if not _parse_strict_zero_trust(tok.split("=", 1)[1]):
                reasons.append(f"UNSAFE_TRUST_FLAG:{tok}")
        elif tok in ("--trust", "-t") and i + 1 < len(cmd_tokens):
            if not _parse_strict_zero_trust(cmd_tokens[i + 1]):
                reasons.append(f"UNSAFE_TRUST_FLAG:{tok} {cmd_tokens[i + 1]}")
        elif tok.startswith("-D"):
            opt = tok[2:] if len(tok) > 2 else (cmd_tokens[i + 1] if i + 1 < len(cmd_tokens) else "")
            compact = opt.replace(" ", "")
            if compact in _UNSAFE_D_OPTIONS:
                reasons.append(f"UNSAFE_D_OPTION:{compact}")

    if has_export_flag and not is_valid_sha256(pinned_export_sha256):
        reasons.append("UNPINNED_EXTERNAL_EXPORT_ARTIFACT")

    return {"safe": len(reasons) == 0, "reasons": reasons, "command": joined}


_V4_SM_BANG_HEAD_RE = re.compile(r'\b[sm]!\s*"([^"]*)')
_V4_UNESCAPED_LBRACE_RE = re.compile(r"(?<!\\)(?:\\\\)*\{")
_V4_SORRY_ADMIT_RE = re.compile(r"\b(?:sorry|admit)\b")


def find_v4_sm_interp_sorry_admit_span(src: str) -> tuple[int, int] | None:
    """Linear-time O(N) scan for `[sm]! "...{...sorry|admit...}..."` without quadratic backtracking."""
    if "sorry" not in src and "admit" not in src:
        return None
    for m in _V4_SM_BANG_HEAD_RE.finditer(src):
        body = m.group(1)
        if "}" not in body or ("sorry" not in body and "admit" not in body):
            continue
        parts = body.split("}")
        off = m.start(1)
        for seg in parts[:-1]:
            if "sorry" in seg or "admit" in seg:
                mb = _V4_UNESCAPED_LBRACE_RE.search(seg)
                if mb is not None and _V4_SORRY_ADMIT_RE.search(seg, mb.end()) is not None:
                    return (m.start(), off + len(seg) + 1)
            off += len(seg) + 1
    return None


def audit_lean436_native_and_interp_v4(
    lean_source: str,
    printed_axioms: Iterable[str] = (),
) -> dict[str, Any]:
    """Audit Lean 4.35/4.36 native evaluation and interpolated-string bypasses."""
    reasons: list[str] = []
    src = lean_source or ""
    if any(ord(ch) in _INVISIBLE_CODEPOINTS for ch in src):
        reasons.append("INVISIBLE_OR_BIDI_UNICODE")
    if re.search(r"\bdecide\s+\+native\b", src):
        reasons.append("NATIVE_EVAL_DECIDE_PLUS_NATIVE")
    if re.search(r"\b(?:Lean\s*\.\s*Meta\s*\.\s*)?nativeEqTrue\b", src):
        reasons.append("NATIVE_EVAL_METAPROG_NATIVE_EQ_TRUE")
    if re.search(r"\b(?:native_decide|bv_decide|bv_check)\b", src):
        reasons.append("NATIVE_EVAL_TACTIC")
    if find_v4_sm_interp_sorry_admit_span(src) is not None:
        reasons.append("INTERP_STRING_SORRY_OR_ADMIT_EVASION")
    for ax in printed_axioms:
        ax_s = str(ax).strip()
        if not ax_s:
            continue
        if "_native" in ax_s:
            reasons.append(f"NATIVE_EVAL_AXIOM:{ax_s}")
        elif ax_s not in STANDARD_AXIOMS:
            reasons.append(f"NONSTANDARD_AXIOM:{ax_s}")
    return {"safe": len(reasons) == 0, "reasons": sorted(set(reasons))}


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


def compute_largest_import_closed_restorable_v4(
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


def _normalize_repo_relpath(raw_path: str) -> str | None:
    if not isinstance(raw_path, str) or not raw_path or "\\" in raw_path:
        return None
    if raw_path.startswith("/"):
        return None
    norm = posixpath.normpath(raw_path)
    if norm in ("", ".", "..") or norm.startswith("../"):
        return None
    return norm


def verify_statement_pin_and_claim_map_v4(
    pinned_statements: dict[str, dict[str, str]],
    candidate_statements: dict[str, dict[str, str]],
    claim_map: list[dict[str, Any]],
    repo_files: dict[str, bytes],
) -> dict[str, Any]:
    """Verify statement signature AND transitive definition SHA-256 (comparator model) + canonical claim_map."""
    reasons: list[str] = []
    if not pinned_statements:
        reasons.append("EMPTY_PINNED_STATEMENTS")
    if not claim_map:
        reasons.append("EMPTY_CLAIM_MAP")
    for thm, exp_obj in sorted(pinned_statements.items()):
        exp_sig = exp_obj.get("signature", "")
        exp_def_sha = exp_obj.get("transitive_def_sha256", "")
        if not is_valid_sha256(exp_def_sha):
            reasons.append(f"INVALID_PIN_DEF_SHA256:{thm}")
            continue
        got_obj = candidate_statements.get(thm)
        if not isinstance(got_obj, dict):
            reasons.append(f"STATEMENT_PIN_MISSING:{thm}")
            continue
        got_sig = got_obj.get("signature", "")
        got_def_sha = got_obj.get("transitive_def_sha256", "")
        if any(ord(c) in _INVISIBLE_CODEPOINTS for c in got_sig):
            reasons.append(f"INVISIBLE_UNICODE_IN_SIGNATURE:{thm}")
        if "/-" in got_sig or "--" in got_sig:
            reasons.append(f"COMMENT_IN_PINNED_SIGNATURE:{thm}")
        if " ".join(got_sig.split()) != " ".join(exp_sig.split()):
            reasons.append(f"STATEMENT_PIN_DRIFT:{thm}")
        if not is_valid_sha256(got_def_sha) or got_def_sha != exp_def_sha:
            reasons.append(f"TRANSITIVE_DEF_DRIFT:{thm}")

    norm_repo: dict[str, bytes] = {}
    for rp, rb in repo_files.items():
        nrp = _normalize_repo_relpath(rp)
        if nrp is not None:
            norm_repo[nrp] = rb

    seen_paths: set[str] = set()
    for entry in claim_map:
        raw_path = entry.get("path")
        norm_path = _normalize_repo_relpath(raw_path) if isinstance(raw_path, str) else None
        if norm_path is None:
            reasons.append(f"CLAIM_MAP_UNSAFE_PATH:{raw_path}")
            continue
        if norm_path in seen_paths:
            reasons.append(f"CLAIM_MAP_CANONICAL_DUP_PATH:{norm_path}")
            continue
        seen_paths.add(norm_path)
        sz = entry.get("size_bytes")
        sha = entry.get("sha256")
        if not is_strict_nonneg_int(sz):
            reasons.append(f"CLAIM_MAP_INVALID_SIZE_TYPE:{norm_path}")
            continue
        if not is_valid_sha256(sha):
            reasons.append(f"CLAIM_MAP_INVALID_SHA256_FORMAT:{norm_path}")
            continue
        if norm_path not in norm_repo:
            reasons.append(f"CLAIM_MAP_MISSING_FILE:{norm_path}")
            continue
        data = norm_repo[norm_path]
        if len(data) != sz:
            reasons.append(f"CLAIM_MAP_SIZE_MISMATCH:{norm_path}")
        if hashlib.sha256(data).hexdigest() != sha:
            reasons.append(f"CLAIM_MAP_HASH_MISMATCH:{norm_path}")
    return {"ok": len(reasons) == 0, "reasons": reasons}


def evaluate_paranoid_kernel_quorum(kernel_verdicts: dict[str, bool]) -> dict[str, Any]:
    """All required kernels (official + con-leche + con-ron + nanoda + lean4lean) must accept."""
    req = {"official"} | set(REQUIRED_PARANOID_KERNELS)
    missing = sorted(req - set(kernel_verdicts.keys()))
    rejected = sorted(k for k in req if kernel_verdicts.get(k) is not True)
    return {
        "ok": (len(missing) == 0 and len(rejected) == 0),
        "missing_kernels": missing,
        "rejected_kernels": rejected,
        "accepted_count": sum(1 for k in req if kernel_verdicts.get(k) is True),
        "required_count": len(req),
    }


def pg34_v4_gate_bps(s1: int, s2: int, s3: int, s4: int, s5: int) -> int:
    """Pure-int 5-slot dual-coupled supermodular readiness gate.
    Hostile non-int/bool -> -30000; OOD outside [0..100] -> -29000; policy < 60 -> -26000;
    pass in [4200..11000] bps with separation_gap = 30200 bps and exact Hessians H12 = 2, H34 = 2.
    """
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
        + 2 * (s3 - 60) * (s4 - 60)
    )


def to_sarif_v210(audit_id: str, findings: list[dict[str, str]]) -> dict[str, Any]:
    results = []
    for f in findings:
        results.append({
            "ruleId": f["rule_id"],
            "level": "error",
            "message": {"text": f["message"]},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(f.get("uri", "lakefile.lean"))}
                }
            }],
        })
    return {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-PG34-v4",
                    "version": "4.0.0",
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                }
            },
            "automationDetails": {"id": audit_id},
            "results": results,
        }],
    }


def run_pg34_v4_suite_42() -> dict[str, Any]:
    def h(s: str) -> str:
        return hashlib.sha256(s.encode("utf-8")).hexdigest()

    bins_full = {
        "lean": h("lean-4.36.0"),
        "lake": h("lake-4.36.0"),
        "leanchecker": h("leanchecker-4.36.0"),
        "con-leche": h("con-leche-4.36.0"),
        "con-ron": h("con-ron-4.36.0"),
        "nanoda": h("nanoda-4.36.0"),
        "lean4lean": h("lean4lean-4.36.0"),
    }
    env = {"LEAN_PATH": "/opt/lean", "LEAN_NUM_THREADS": "4", "PATH": "/usr/bin"}
    k0 = compute_certified_cache_key_v4(
        "v4.36.0", "x86_64-unknown-linux-gnu", h("man"), h("lf"), bins_full, h("fw"), env
    )
    mods = ("A", "B", "C", "D")
    imps = {"A": (), "B": ("A",), "C": ("B",), "D": ()}
    ssha = {m: h("s" + m) for m in mods}
    osha = {m: h("o" + m) for m in mods}
    sb = b"theorem main_ok : 1 + 1 = 2 := rfl\n"
    good_claim = [{"path": "Main.lean", "size_bytes": len(sb), "sha256": hashlib.sha256(sb).hexdigest()}]
    good_pin = {"main_ok": {"signature": "1 + 1 = 2", "transitive_def_sha256": h("def:Nat.add")}}

    checks: list[tuple[str, bool, bool]] = []
    # 12 Benign (expected_pass=True)
    checks.append(("B01_key_valid", True, k0["ok"] and is_valid_sha256(k0["cache_key"])))
    checks.append(("B02_threads_noop", True, compute_certified_cache_key_v4("v4.36.0", "x86_64-unknown-linux-gnu", h("man"), h("lf"), bins_full, h("fw"), {**env, "LEAN_NUM_THREADS": "16"})["cache_key"] == k0["cache_key"]))
    checks.append(("B03_unrelated_env", True, compute_certified_cache_key_v4("v4.36.0", "x86_64-unknown-linux-gnu", h("man"), h("lf"), bins_full, h("fw"), {**env, "HOME": "/tmp"})["cache_key"] == k0["cache_key"]))
    r0 = compute_largest_import_closed_restorable_v4(mods, imps, True, ssha, ssha, osha, osha)
    checks.append(("B04_full_clean_hit", True, r0["restorable"] == ["A", "B", "C", "D"] and r0["must_replay"] == []))
    r1 = compute_largest_import_closed_restorable_v4(mods, imps, True, ssha, {**ssha, "B": h("sB2")}, osha, osha)
    checks.append(("B05_mid_cascade", True, r1["restorable"] == ["A", "D"] and r1["must_replay"] == ["B", "C"]))
    checks.append(("B06_lake_comparator_paranoid", True, audit_ci_invocation_mode_v4(("lake", "comparator", "--paranoid", "Challenge.lean", "Sol.lean"), True)["safe"]))
    checks.append(("B07_pinned_export_ok", True, audit_ci_invocation_mode_v4(("lake", "check", "--from-export", "proof.export"), False, pinned_export_sha256=h("exp"))["safe"]))
    checks.append(("B08_lean4checker_fresh", True, audit_ci_invocation_mode_v4(("lean4checker", "--fresh", "Main"), False)["safe"]))
    checks.append(("B09_clean_lean436_src", True, audit_lean436_native_and_interp_v4("theorem ok : 1 + 1 = 2 := by decide", ["propext", "Quot.sound"])["safe"]))
    checks.append(("B10_pin_and_def_ok", True, verify_statement_pin_and_claim_map_v4(good_pin, good_pin, good_claim, {"Main.lean": sb})["ok"]))
    checks.append(("B11_quorum_5of5_ok", True, evaluate_paranoid_kernel_quorum({"official": True, "con-leche": True, "con-ron": True, "nanoda": True, "lean4lean": True})["ok"]))
    checks.append(("B12_gate_max_11000", True, pg34_v4_gate_bps(100, 100, 100, 100, 100) == 11000))

    # 30 Adversarial (expected_pass=False)
    checks.append(("A01_ld_preload_poison", False, compute_certified_cache_key_v4("v4.36.0", "x86_64-unknown-linux-gnu", h("man"), h("lf"), bins_full, h("fw"), {**env, "LD_PRELOAD": "/tmp/evil.so"})["cache_key"] == k0["cache_key"]))
    checks.append(("A02_ld_lib_path_poison", False, compute_certified_cache_key_v4("v4.36.0", "x86_64-unknown-linux-gnu", h("man"), h("lf"), bins_full, h("fw"), {**env, "LD_LIBRARY_PATH": "/tmp/evil"})["cache_key"] == k0["cache_key"]))
    checks.append(("A03_macos_deploy_target", False, compute_certified_cache_key_v4("v4.36.0", "x86_64-unknown-linux-gnu", h("man"), h("lf"), bins_full, h("fw"), {**env, "MACOSX_DEPLOYMENT_TARGET": "14.0"})["cache_key"] == k0["cache_key"]))
    checks.append(("A04_platform_abi_drift", False, compute_certified_cache_key_v4("v4.36.0", "aarch64-unknown-linux-gnu", h("man"), h("lf"), bins_full, h("fw"), env)["cache_key"] == k0["cache_key"]))
    checks.append(("A05_empty_platform_abi", False, compute_certified_cache_key_v4("v4.36.0", "", h("man"), h("lf"), bins_full, h("fw"), env)["ok"]))
    checks.append(("A06_missing_paranoid_bins", False, compute_certified_cache_key_v4("v4.36.0", "x86_64-unknown-linux-gnu", h("man"), h("lf"), {"lean": h("l"), "lake": h("k"), "leanchecker": h("c")}, h("fw"), env, paranoid_mode=True)["ok"]))
    checks.append(("A07_weak_skip_kernel_tc", False, audit_ci_invocation_mode_v4(("lake", "lean", "-Dweak.debug.skipKernelTC=true", "P/B.lean"), False)["safe"]))
    checks.append(("A08_proof_as_sorry", False, audit_ci_invocation_mode_v4(("lake", "lean", "-Ddebug.proofAsSorry=true", "P/B.lean"), False)["safe"]))
    checks.append(("A09_by_as_sorry", False, audit_ci_invocation_mode_v4(("lake", "lean", "-Ddebug.byAsSorry=true", "P/B.lean"), False)["safe"]))
    checks.append(("A10_weak_wae_false", False, audit_ci_invocation_mode_v4(("lake", "lean", "-Dweak.warningAsError=false", "P/B.lean"), False)["safe"]))
    checks.append(("A11_max_heartbeats_zero", False, audit_ci_invocation_mode_v4(("lake", "lean", "-DmaxHeartbeats=0", "P/B.lean"), False)["safe"]))
    checks.append(("A12_trust_hex_bypass", False, audit_ci_invocation_mode_v4(("lake", "lean", "--trust=0x1", "P/B.lean"), False)["safe"]))
    checks.append(("A13_env_unset_arg_bypass", False, audit_ci_invocation_mode_v4(("lake", "env", "-u", "LEAN_PATH", "lean", "P/B.lean"), True)["safe"]))
    checks.append(("A14_env_shell_wrapper", False, audit_ci_invocation_mode_v4(("lake", "env", "sh", "-c", "lean P/B.lean"), True)["safe"]))
    checks.append(("A15_lean4checker_no_fresh", False, audit_ci_invocation_mode_v4(("lean4checker", "Main"), False)["safe"]))
    checks.append(("A16_comparator_no_paranoid", False, audit_ci_invocation_mode_v4(("lake", "comparator", "C.lean", "S.lean"), False, adversarial_mode=True)["safe"]))
    checks.append(("A17_unpinned_from_export", False, audit_ci_invocation_mode_v4(("lake", "check", "--from-export", "proof.export"), False, pinned_export_sha256=None)["safe"]))
    checks.append(("A18_unpinned_sol_export", False, audit_ci_invocation_mode_v4(("lake", "comparator", "--paranoid", "--solution-from-export", "sol.exp"), False, pinned_export_sha256="bad")["safe"]))
    checks.append(("A19_decide_plus_native", False, audit_lean436_native_and_interp_v4("theorem t : 1 = 1 := by decide +native")["safe"]))
    checks.append(("A20_meta_native_eq_true", False, audit_lean436_native_and_interp_v4("def f := Lean.Meta.nativeEqTrue")["safe"]))
    checks.append(("A21_native_suffix_axiom", False, audit_lean436_native_and_interp_v4("theorem t : True := trivial", ["propext", "Foo._native_1"])["safe"]))
    checks.append(("A22_minterp_sorry", False, audit_lean436_native_and_interp_v4("def x := m!\"hello {sorry}\"")["safe"]))
    checks.append(("A23_sinterp_space_admit", False, audit_lean436_native_and_interp_v4("def x := s! \"hello {admit}\"")["safe"]))
    checks.append(("A24_canonical_dup_path", False, verify_statement_pin_and_claim_map_v4(good_pin, good_pin, [good_claim[0], {**good_claim[0], "path": "./Main.lean"}], {"Main.lean": sb})["ok"]))
    checks.append(("A25_path_traversal", False, verify_statement_pin_and_claim_map_v4(good_pin, good_pin, [{**good_claim[0], "path": "../Main.lean"}], {"Main.lean": sb})["ok"]))
    checks.append(("A26_transitive_def_drift", False, verify_statement_pin_and_claim_map_v4(good_pin, {"main_ok": {"signature": "1 + 1 = 2", "transitive_def_sha256": h("def:Evil.add")}}, good_claim, {"Main.lean": sb})["ok"]))
    checks.append(("A27_zwsp_in_sig", False, verify_statement_pin_and_claim_map_v4(good_pin, {"main_ok": {"signature": "1 + 1\u200b = 2", "transitive_def_sha256": h("def:Nat.add")}}, good_claim, {"Main.lean": sb})["ok"]))
    checks.append(("A28_comment_in_sig", False, verify_statement_pin_and_claim_map_v4(good_pin, {"main_ok": {"signature": "1 + /-x-/ 1 = 2", "transitive_def_sha256": h("def:Nat.add")}}, good_claim, {"Main.lean": sb})["ok"]))
    checks.append(("A29_quorum_nanoda_reject", False, evaluate_paranoid_kernel_quorum({"official": True, "con-leche": True, "con-ron": True, "nanoda": False, "lean4lean": True})["ok"]))
    checks.append(("A30_gate_bool_hostile", False, pg34_v4_gate_bps(True, 90, 90, 90, 90) != -30000))

    tp = sum(1 for _, e, a in checks if (not e) and (not a))
    fn = sum(1 for _, e, a in checks if (not e) and a)
    tn = sum(1 for _, e, a in checks if e and a)
    fp = sum(1 for _, e, a in checks if e and (not a))
    all_p = (fn == 0 and fp == 0)
    out = {
        "suite": "PG34_V4_PARANOID_42",
        "verdict": "ACCEPT" if all_p else "REJECT",
        "primary_code": "PG34_V4_PASS" if all_p else "PG34_V4_REJECT",
        "violations": [] if all_p else ["PG34_V4_SUITE_FAILURE"],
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


if __name__ == "__main__":
    rep = run_pg34_v4_suite_42()
    if not rep["all_passed"]:
        raise RuntimeError(f"PG34 v4 suite failed: {rep}")
    print(json.dumps(rep, indent=2))
