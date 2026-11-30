#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""ProofGate PG-34 v3 — Hardened Certified .olean Cache, CLI Invocation,
Transitive Extracted-Change Replay Closure, Cycle/Digest Fail-Closed,
Statement-Pin & Claim-Map Gate + Zero-Dunder Supermodular Readiness Gate.

Closes 5 concrete soundness defects (D1..D5) verified in pg34_v2_certified_cache_replay_pin.py:
- D1: Path/flag-normalized `lake env lean` detection + unsafe Lean flag guard (--trust>0, -DwarningAsError=false, -Ddebug.skipKernelTC=true).
- D2: Disjoint restorable/must_replay partition + transitive downstream replay cascade on extracted_changed=True.
- D3: Import-cycle detection (DFS 3-color) and strict 64-hex SHA-256 digest enforcement (fail-closed).
- D4: Fail-closed non-empty pinned_statements/claim_map, duplicate-path rejection, strict `type(v) is int` size check.
- D5: Complete cache-key validation requiring non-empty toolchain, 64-hex SHA-256 hashes, and lean/lake/leanchecker binaries.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
from typing import Any

SEMANTIC_ENV_PREFIXES = ("LEAN_", "LAKE_", "ELAN_", "RESERVOIR_")
NON_SEMANTIC_ENV_KEYS = frozenset({"LEAN_NUM_THREADS"})
REQUIRED_BINARIES = frozenset({"lean", "lake", "leanchecker"})
_HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")
_LAKE_FLAGS_WITH_ARG = frozenset({"-d", "--dir", "-f", "--file", "-K"})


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


def compute_certified_cache_key_v3(
    toolchain: str,
    manifest_sha256: str,
    lakefile_sha256: str,
    binary_hashes: dict[str, str],
    framework_compiled_sha256: str,
    env_vars: dict[str, str],
    extra_cache_env: tuple[str, ...] = (),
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
        return {"ok": False, "cache_key": None, "errors": errors}
    payload = {
        "schema": "pg34-v3-cache-key",
        "toolchain": toolchain.strip(),
        "manifest_sha256": manifest_sha256,
        "lakefile_sha256": lakefile_sha256,
        "binary_hashes": dict(sorted(binary_hashes.items())),
        "framework_compiled_sha256": framework_compiled_sha256,
        "semantic_env": filter_semantic_env(env_vars, extra_cache_env),
    }
    return {"ok": True, "cache_key": _canonical_sha256(payload), "errors": []}


def audit_ci_invocation_mode_v3(
    cmd_tokens: tuple[str, ...],
    upstream_dirty: bool,
) -> dict[str, Any]:
    if not cmd_tokens:
        return {"safe": False, "reasons": ["EMPTY_COMMAND"], "command": ""}
    reasons: list[str] = []
    joined = " ".join(cmd_tokens)
    norm_first = os.path.basename(cmd_tokens[0])
    is_env_lean = False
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
        if subcmd == "env" and subcmd_idx + 1 < len(cmd_tokens):
            j = subcmd_idx + 1
            while j < len(cmd_tokens) and cmd_tokens[j].startswith("-"):
                j += 1
            if j < len(cmd_tokens) and os.path.basename(cmd_tokens[j]) == "lean":
                is_env_lean = True
    if is_env_lean and upstream_dirty:
        reasons.append("STALE_OLEAN_AND_LEANOPTIONS_BYPASS")
    for i, tok in enumerate(cmd_tokens):
        if tok.startswith("--trust="):
            if tok.split("=", 1)[1] != "0":
                reasons.append(f"UNSAFE_TRUST_FLAG:{tok}")
        elif tok in ("--trust", "-t") and i + 1 < len(cmd_tokens):
            if cmd_tokens[i + 1] != "0":
                reasons.append(f"UNSAFE_TRUST_FLAG:{tok} {cmd_tokens[i + 1]}")
        elif tok.startswith("-D"):
            opt = tok[2:] if len(tok) > 2 else (cmd_tokens[i + 1] if i + 1 < len(cmd_tokens) else "")
            compact = opt.replace(" ", "")
            if compact == "warningAsError=false":
                reasons.append("UNSAFE_WAE_OVERRIDE")
            if compact == "debug.skipKernelTC=true":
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
    """Pure-int 5-slot supermodular readiness gate (exact mixed discrete Hessian H12 = 2).
    Hostile non-int/bool -> -30000; OOD outside [0..100] -> -29000; policy < 60 -> -26000;
    pass in [4200..7800] bps with >= 30200 bps separation gap.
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
                    "artifactLocation": {"uri": f.get("uri", "lakefile.lean")}
                }
            }],
        })
    return {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-PG34-v3",
                    "version": "3.0.0",
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                }
            },
            "automationDetails": {"id": audit_id},
            "results": results,
        }],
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
    # 11 Benign (expected_pass=True)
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

    # 21 Adversarial (expected_pass=False)
    checks.append(("A01_lean_path_mut", False, compute_certified_cache_key_v3("v4.36.0", h("man"), h("lf"), bins, h("fw"), {**env, "LEAN_PATH": "/evil"})["cache_key"] == k0["cache_key"]))
    checks.append(("A02_lake_env_mut", False, compute_certified_cache_key_v3("v4.36.0", h("man"), h("lf"), bins, h("fw"), {**env, "LAKE_NO_CACHE": "1"})["cache_key"] == k0["cache_key"]))
    checks.append(("A03_empty_toolchain", False, compute_certified_cache_key_v3("", h("man"), h("lf"), bins, h("fw"), env)["ok"]))
    checks.append(("A04_missing_lc_bin", False, compute_certified_cache_key_v3("v4.36.0", h("man"), h("lf"), {"lean": h("l"), "lake": h("k")}, h("fw"), env)["ok"]))
    checks.append(("A05_short_sha_key", False, compute_certified_cache_key_v3("v4.36.0", "badsha", h("lf"), bins, h("fw"), env)["ok"]))
    checks.append(("A06_env_lean_dirty", False, audit_ci_invocation_mode_v3(("lake", "env", "lean", "P/B.lean"), True)["safe"]))
    checks.append(("A07_dir_flag_bypass", False, audit_ci_invocation_mode_v3(("lake", "--dir=.", "env", "lean", "P/B.lean"), True)["safe"]))
    checks.append(("A08_abspath_bypass", False, audit_ci_invocation_mode_v3(("/root/.elan/bin/lake", "env", "/root/.elan/bin/lean", "P/B.lean"), True)["safe"]))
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


if __name__ == "__main__":
    rep = run_pg34_v3_suite_32()
    assert rep["all_passed"], f"PG34 v3 suite failed: {rep}"
    print(json.dumps(rep, indent=2))
