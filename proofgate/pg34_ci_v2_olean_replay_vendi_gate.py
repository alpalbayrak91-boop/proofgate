# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate CI v2.2 (PG-34): Certified .olean SHA-256 Cache, Kernel StatementPin,
Live C++ leanchecker Replay, TOCTOU Guard & KONU-4 Quality-Gated Vendi/VAS_2 Engine.

Resolves IS-AGUGILO-BDFA5E under KONU-4-ONCU-ARGE-VITRIN and closes:
  - DEADEND-K3-PG34-V2-5DEFECTS-ENVFLAGS-EXTCASCADE-CYCLE-EMPTYPIN-20261127 (D1..D5)
  - PG34-CIV2-D1: Out-of-root `-R <tmpdir>` + `<tmpdir>:<stdlib>` LEAN_PATH containment
  - PG34-CIV2-D2: Lean 4.36.0 `linter.defProp` + `-DwarningAsError=true` StatementPin theorem witness
  - PG34-CIV2-D3: Normalized `lake env lean` / shell-wrapper / `--trust` / `-D` bypass guard
  - PG34-CIV2-D4: Pre/post-replay `.olean` SHA-256 TOCTOU mutation & canonical Claim-Map guard

Primary 2026 Literature Grounding:
  - Pasarkar & Dieng (NeurIPS 2026, https://arxiv.org/abs/2611.12871v1): Leave-One-Out Vendi Anomaly Score (VAS_2)
  - Zhou et al. (Nov 2026, https://arxiv.org/abs/2611.34472v1): DiversePlace quality-gated diversity archive
  - Mohan (Nov 2026, https://arxiv.org/abs/2611.26815v1): ARGUS dual-regime AST reachability triage
  - Ma et al. (Sep 2026, https://arxiv.org/abs/2609.35357v1): RepoReuse alpha-normalized WL-AST deduplication

Zero external dependencies (Python 3.10+ stdlib only). Zero literal ASCII-36 bytes (KURAL-3).
"""
from __future__ import annotations

import ast
from collections import Counter
from dataclasses import asdict, dataclass, field
import hashlib
import json
import math
import os
import pathlib
import posixpath
import re
import subprocess
import tempfile
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple

if __package__:
    from .leanchecker_bridge import LeanToolchain, discover_lean_toolchain
else:
    LeanToolchain = Any  # type: ignore[misc,assignment]

    def _tc_sort_key(path: pathlib.Path) -> Tuple[int, Tuple[int, ...]]:
        is_stable = 0 if re.search(r"-(rc|alpha|beta)\d*", path.name, re.I) else 1
        nums = [int(x) for x in re.findall(r"\d+", path.name)]
        return (is_stable, tuple(nums) if nums else (0,))

    def discover_lean_toolchain() -> Any:
        elan_root = pathlib.Path(os.environ.get("ELAN_HOME") or (pathlib.Path.home() / ".elan"))
        tc_dir = elan_root / "toolchains"
        if tc_dir.is_dir():
            for tc in sorted(tc_dir.iterdir(), key=_tc_sort_key, reverse=True):
                lb = tc / "bin" / "lean"
                cb = tc / "bin" / "leanchecker"
                sd = tc / "lib" / "lean"
                if lb.is_file() and cb.is_file() and sd.is_dir():
                    return type(
                        "_TC",
                        (),
                        {
                            "lean_bin": str(lb),
                            "leanchecker_bin": str(cb),
                            "stdlib_dir": str(sd),
                            "toolchain_name": tc.name,
                        },
                    )()
        return None


PG34_CI_V2_VERSION: str = "2.2.0"
STANDARD_LEAN_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})
SEMANTIC_ENV_PREFIXES: Tuple[str, ...] = ("LEAN_", "LAKE_", "ELAN_", "RESERVOIR_")
NON_SEMANTIC_ENV_KEYS: frozenset[str] = frozenset({"LEAN_NUM_THREADS"})
LINKER_AND_CC_ENV_KEYS: frozenset[str] = frozenset({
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
REQUIRED_BASE_BINARIES: frozenset[str] = frozenset({"lean", "lake", "leanchecker"})
REQUIRED_PARANOID_KERNELS: frozenset[str] = frozenset({"con-leche", "con-ron", "nanoda", "lean4lean"})

_HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")
_SAFE_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
_SAFE_MOD_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*\Z")
_LAKE_FLAGS_WITH_ARG = frozenset({"-d", "--dir", "-f", "--file", "-K", "--package"})
_ENV_FLAGS_WITH_ARG = frozenset({"-u", "--unset", "-C", "--chdir", "-S", "--split-string"})
_EXPORT_FLAGS = frozenset({"--from-export", "--solution-from-export", "--challenge-from-export"})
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
_PRINT_AXIOMS_NONE_RE = re.compile(r"'([^']+)'\s+does\s+not\s+depend\s+on\s+any\s+axioms")
_PRINT_AXIOMS_LIST_RE = re.compile(r"'([^']+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]", re.DOTALL)


@dataclass(frozen=True)
class PG34CiV2Result:
    verdict: str
    primary_code: str
    gate_version: str
    gate_bps: int
    violations: List[str] = field(default_factory=list)
    findings: List[Dict[str, Any]] = field(default_factory=list)
    details: Dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def _canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def is_valid_sha256(val: Any) -> bool:
    return isinstance(val, str) and bool(_HEX64_RE.fullmatch(val))


def is_strict_nonneg_int(val: Any) -> bool:
    return type(val) is int and val >= 0


def filter_semantic_env_ci_v2(
    env_vars: Mapping[str, str],
    extra_cache_env: Tuple[str, ...] = (),
) -> Dict[str, str]:
    """Retain Lean/Lake/Elan/Reservoir & C/linker vars while keeping LEAN_NUM_THREADS invariant."""
    extra_set = set(extra_cache_env)
    out: Dict[str, str] = {}
    for k, v in env_vars.items():
        if k in NON_SEMANTIC_ENV_KEYS and k not in extra_set:
            continue
        if (
            k in extra_set
            or k in LINKER_AND_CC_ENV_KEYS
            or any(k.startswith(pref) for pref in SEMANTIC_ENV_PREFIXES)
        ):
            out[str(k)] = str(v)
    return dict(sorted(out.items()))


def compute_certified_cache_key_ci_v2(
    toolchain: str,
    manifest_sha256: str,
    lakefile_sha256: str,
    binary_hashes: Mapping[str, str],
    framework_compiled_sha256: str,
    env_vars: Mapping[str, str],
    *,
    platform_abi: str = "x86_64-unknown-linux-gnu",
    paranoid_mode: bool = False,
    extra_cache_env: Tuple[str, ...] = (),
) -> Dict[str, Any]:
    """Compute deterministic SHA-256 generation key for a certified Lean 4 .olean CI cache."""
    errors: List[str] = []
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
    if not isinstance(binary_hashes, Mapping):
        errors.append("INVALID_BINARY_HASHES")
    else:
        req_bins = set(REQUIRED_BASE_BINARIES)
        if paranoid_mode:
            req_bins |= set(REQUIRED_PARANOID_KERNELS)
        missing = sorted(req_bins - set(binary_hashes.keys()))
        if missing:
            errors.append(f"MISSING_REQUIRED_BINARIES:{','.join(missing)}")
        for bk, bv in sorted(binary_hashes.items()):
            if not is_valid_sha256(bv):
                errors.append(f"INVALID_BINARY_SHA256:{bk}")
    if errors:
        return {
            "ok": False,
            "cache_key": None,
            "violation_code": "REJECT_PG34_INVALID_CACHE_KEY",
            "errors": errors,
        }
    payload = {
        "schema": "pg34-ci-v2.2-cache-key",
        "toolchain": toolchain.strip(),
        "platform_abi": platform_abi.strip(),
        "paranoid_mode": bool(paranoid_mode),
        "manifest_sha256": manifest_sha256,
        "lakefile_sha256": lakefile_sha256,
        "binary_hashes": dict(sorted((str(k), str(v)) for k, v in binary_hashes.items())),
        "framework_compiled_sha256": framework_compiled_sha256,
        "semantic_env": filter_semantic_env_ci_v2(env_vars, extra_cache_env),
    }
    return {"ok": True, "cache_key": _canonical_sha256(payload), "violation_code": None, "errors": []}


def audit_ci_invocation_mode_ci_v2(
    cmd_tokens: Sequence[str],
    upstream_dirty: bool,
    *,
    require_fresh_leanchecker: bool = False,
    pinned_export_sha256: Optional[str] = None,
) -> Dict[str, Any]:
    """Audit CI Lean/Lake/leanchecker command tokens against stale-.olean & kernel-flag bypasses."""
    if not cmd_tokens:
        return {
            "safe": False,
            "violation_code": "REJECT_PG34_STALE_OLEAN_INVOCATION",
            "reasons": ["EMPTY_COMMAND"],
            "command": "",
        }
    reasons: List[str] = []
    toks = [str(t) for t in cmd_tokens]
    joined = " ".join(toks)
    # Strip leading env wrappers (/usr/bin/env, env -u X, KEY=VAL) so `env -u FOO lake ...` cannot bypass
    start_idx = 0
    skip_lead = False
    while start_idx < len(toks):
        ltok = toks[start_idx]
        if skip_lead:
            skip_lead = False
            start_idx += 1
            continue
        if os.path.basename(ltok) == "env":
            start_idx += 1
            continue
        if ltok in _ENV_FLAGS_WITH_ARG:
            skip_lead = True
            start_idx += 1
            continue
        if start_idx > 0 and (ltok.startswith("-") or ("=" in ltok and not ltok.startswith("/"))):
            start_idx += 1
            continue
        if start_idx == 0 and "=" in ltok and not ltok.startswith("/") and not ltok.startswith("-"):
            start_idx += 1
            continue
        break
    eff_toks = toks[start_idx:] if start_idx < len(toks) else toks
    norm_first = os.path.basename(eff_toks[0])
    is_env_lean = False
    is_leanchecker = norm_first in ("leanchecker", "lean4checker")
    if norm_first in ("sh", "bash", "dash", "zsh"):
        reasons.append("SHELL_WRAPPER_INVOCATION")

    if norm_first == "lake":
        toks_scan = eff_toks
        idx = 1
        skip_next = False
        subcmd: Optional[str] = None
        subcmd_idx = -1
        while idx < len(toks_scan):
            tok = toks_scan[idx]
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
        if subcmd == "env" and subcmd_idx + 1 < len(toks_scan):
            j = subcmd_idx + 1
            skip_env_arg = False
            while j < len(toks_scan):
                t = toks_scan[j]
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
                elif bn in ("leanchecker", "lean4checker"):
                    is_leanchecker = True
                break

    if is_env_lean and upstream_dirty:
        reasons.append("STALE_OLEAN_AND_LEANOPTIONS_BYPASS")
    if is_leanchecker and require_fresh_leanchecker and "--fresh" not in toks:
        reasons.append("LEANCHECKER_MISSING_FRESH_FLAG")

    has_export_flag = False
    for i, tok in enumerate(toks):
        if tok in _EXPORT_FLAGS or any(tok.startswith(f + "=") for f in _EXPORT_FLAGS):
            has_export_flag = True
        if tok.startswith("--trust="):
            if tok.split("=", 1)[1] != "0":
                reasons.append(f"UNSAFE_TRUST_FLAG:{tok}")
        elif tok in ("--trust", "-t") and i + 1 < len(toks):
            if toks[i + 1] != "0":
                reasons.append(f"UNSAFE_TRUST_FLAG:{tok} {toks[i + 1]}")
        elif tok.startswith("-D"):
            opt = tok[2:] if len(tok) > 2 else (toks[i + 1] if i + 1 < len(toks) else "")
            compact = opt.replace(" ", "")
            if compact in _UNSAFE_D_OPTIONS:
                reasons.append(f"UNSAFE_D_OPTION:{compact}")

    if has_export_flag and not is_valid_sha256(pinned_export_sha256):
        reasons.append("UNPINNED_EXTERNAL_EXPORT_ARTIFACT")

    ok = len(reasons) == 0
    return {
        "safe": ok,
        "violation_code": None if ok else "REJECT_PG34_STALE_OLEAN_INVOCATION",
        "reasons": reasons,
        "command": joined,
    }


def detect_import_cycle_ci_v2(
    modules: Sequence[str],
    imports: Mapping[str, Sequence[str]],
) -> bool:
    mod_set = set(modules)
    state: Dict[str, int] = {}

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


def compute_largest_import_closed_restorable_ci_v2(
    modules: Sequence[str],
    imports: Mapping[str, Sequence[str]],
    cache_key_match: bool,
    cached_source_sha: Mapping[str, str],
    current_source_sha: Mapping[str, str],
    cached_olean_sha: Mapping[str, str],
    current_olean_sha: Mapping[str, str],
    extracted_dependent: frozenset[str] = frozenset(),
    extracted_changed: bool = False,
    toctou_mutated: frozenset[str] = frozenset(),
) -> Dict[str, Any]:
    """Compute largest import-closed restorable .olean set with cycle, digest & TOCTOU cascade."""
    all_sorted = sorted(set(str(m) for m in modules))
    has_cycle = detect_import_cycle_ci_v2(all_sorted, imports)
    digest_errors: List[str] = []
    for m in all_sorted:
        for label, mp in (
            ("cached_src", cached_source_sha),
            ("current_src", current_source_sha),
            ("cached_olean", cached_olean_sha),
            ("current_olean", current_olean_sha),
        ):
            if not is_valid_sha256(mp.get(m)):
                digest_errors.append(f"INVALID_SHA256:{label}:{m}")

    if (not cache_key_match) or has_cycle:
        return {
            "restorable": [],
            "must_rebuild": all_sorted,
            "must_replay": all_sorted,
            "import_closed": True,
            "cycle_detected": has_cycle,
            "digest_errors": digest_errors,
            "disjoint_ok": True,
            "violation_code": "REJECT_PG34_IMPORT_CYCLE_OR_DIGEST" if has_cycle else None,
        }

    restorable: Set[str] = set()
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
    vcode: Optional[str] = None
    if toctou_mutated:
        vcode = "REJECT_PG34_TOCTOU_OLEAN_MUTATION"
    elif digest_errors:
        vcode = "REJECT_PG34_IMPORT_CYCLE_OR_DIGEST"
    return {
        "restorable": sorted(restorable),
        "must_rebuild": must_rebuild,
        "must_replay": must_replay,
        "import_closed": is_closed,
        "cycle_detected": False,
        "digest_errors": digest_errors,
        "disjoint_ok": disjoint_ok,
        "violation_code": vcode,
    }


def _normalize_repo_relpath(raw_path: str) -> Optional[str]:
    if not isinstance(raw_path, str) or not raw_path or "\\" in raw_path or "\x00" in raw_path:
        return None
    if raw_path.startswith("/"):
        return None
    norm = posixpath.normpath(raw_path)
    if norm in ("", ".", "..") or norm.startswith("../"):
        return None
    return norm


def extract_lean_statement_pins(lean_source: str) -> Dict[str, str]:
    """Extract public Lean 4 theorem/lemma FQN -> closed proposition string for StatementPin."""
    if __package__:
        from .diff_gate import extract_theorem_specs
        from .lean_gate import _extract_binder_groups
        specs = [t for t in extract_theorem_specs(lean_source) if not t.is_private]
        pins: Dict[str, str] = {}
        for t in specs:
            sig = t.raw_signature.strip()
            binders, rem = _extract_binder_groups(sig)
            rem_s = rem.strip()
            prop = rem_s[1:].strip() if rem_s.startswith(":") else rem_s
            if binders:
                b_txt = " ".join(
                    f"({inner})" if k == "(" else (f"{{{inner}}}" if k == "{" else f"[{inner}]")
                    for k, inner in binders
                )
                pins[t.fqn] = f"∀ {b_txt}, {prop}"
            else:
                pins[t.fqn] = prop
        return pins
    # Standalone fallback parser for simple top-level theorems
    pins = {}
    for m in re.finditer(
        r"(?m)^\s*theorem\s+([A-Za-z_][A-Za-z0-9_']*)\s*([^:=]*?):\s*([^:=]+?):=\s*",
        lean_source,
    ):
        nm, bnd, prp = m.group(1).strip(), m.group(2).strip(), m.group(3).strip()
        pins[nm] = f"∀ {bnd}, {prp}" if bnd else prp
    return pins


def render_statement_pin_lean(
    target_module: str,
    pinned_theorems: Mapping[str, str],
    *,
    namespace: str = "ProofGateGeneratedStatementPin",
) -> str:
    """Render a Lean 4.36.0 `-DwarningAsError=true` compliant StatementPin.lean module.

    Emits `theorem _pin_<i>_<name> : <ExpectedProp> := @<TargetFqn>` (closing `linter.defProp`)
    followed by `#print axioms _pin_<i>_<name>` so the Lean 4 kernel enforces exact
    definitional signature equality and transitive standard-axiom hygiene.
    """
    if not _SAFE_MOD_NAME_RE.fullmatch(target_module):
        raise ValueError(f"Unsafe target Lean module identifier: {target_module!r}")
    if not _SAFE_LEAN_IDENT_RE.fullmatch(namespace):
        raise ValueError(f"Unsafe Lean namespace identifier: {namespace!r}")
    if not pinned_theorems:
        raise ValueError("pinned_theorems must be non-empty")

    lines: List[str] = [
        f"import {target_module}",
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "set_option linter.unusedVariables false",
        f"namespace {namespace}",
        "",
    ]
    pin_names: List[str] = []
    for idx, (thm_fqn, expected_prop) in enumerate(sorted(pinned_theorems.items())):
        if not _SAFE_LEAN_IDENT_RE.fullmatch(thm_fqn):
            raise ValueError(f"Unsafe theorem identifier in StatementPin: {thm_fqn!r}")
        prop_clean = expected_prop.strip()
        if not prop_clean:
            raise ValueError(f"Empty expected proposition for {thm_fqn!r}")
        if any(ord(ch) in _INVISIBLE_CODEPOINTS for ch in prop_clean):
            raise ValueError(f"Invisible/Trojan Unicode detected in pinned proposition for {thm_fqn!r}")
        if "--" in prop_clean or "/-" in prop_clean or ":=" in prop_clean or "sorry" in prop_clean:
            raise ValueError(f"Forbidden comment/assignment/sorry token in pinned proposition for {thm_fqn!r}")
        safe_suffix = thm_fqn.replace(".", "_").replace("'", "_prime")
        pin_ident = f"_pin_{idx}_{safe_suffix}"
        pin_names.append(pin_ident)
        lines.append(f"theorem {pin_ident} : {prop_clean} := @{thm_fqn}")

    lines.append("")
    for pin_ident in pin_names:
        lines.append(f"#print axioms {pin_ident}")
    lines.append(f"end {namespace}")
    lines.append("")
    return "\n".join(lines)


def verify_statement_pin_and_claim_map_ci_v2(
    pinned_statements: Mapping[str, Any],
    candidate_statements: Mapping[str, Any],
    claim_map: Sequence[Mapping[str, Any]],
    repo_files: Mapping[str, bytes],
) -> Dict[str, Any]:
    """Verify static Statement-Pin signatures (v2 str or v4 dict with transitive_def_sha256) + Claim-Map."""
    pin_reasons: List[str] = []
    claim_reasons: List[str] = []
    if not pinned_statements:
        pin_reasons.append("EMPTY_PINNED_STATEMENTS")
    if not claim_map:
        claim_reasons.append("EMPTY_CLAIM_MAP")

    for thm, exp_entry in sorted(pinned_statements.items()):
        got_entry = candidate_statements.get(thm)
        if got_entry is None:
            pin_reasons.append(f"STATEMENT_PIN_MISSING:{thm}")
            continue
        if isinstance(exp_entry, Mapping):
            exp_sig = str(exp_entry.get("signature", ""))
            exp_def_sha = exp_entry.get("transitive_def_sha256")
            if exp_def_sha is not None and not is_valid_sha256(exp_def_sha):
                pin_reasons.append(f"INVALID_PIN_DEF_SHA256:{thm}")
                continue
            if isinstance(got_entry, Mapping):
                got_sig = str(got_entry.get("signature", ""))
                got_def_sha = got_entry.get("transitive_def_sha256")
            else:
                got_sig = str(got_entry)
                got_def_sha = None
            if exp_def_sha is not None and got_def_sha != exp_def_sha:
                pin_reasons.append(f"TRANSITIVE_DEF_DRIFT:{thm}")
        else:
            exp_sig = str(exp_entry)
            got_sig = str(got_entry.get("signature", "")) if isinstance(got_entry, Mapping) else str(got_entry)

        if any(ord(c) in _INVISIBLE_CODEPOINTS for c in got_sig):
            pin_reasons.append(f"INVISIBLE_UNICODE_IN_SIGNATURE:{thm}")
        if "/-" in got_sig or "--" in got_sig:
            pin_reasons.append(f"COMMENT_IN_PINNED_SIGNATURE:{thm}")
        if " ".join(got_sig.split()) != " ".join(exp_sig.split()):
            pin_reasons.append(f"STATEMENT_PIN_DRIFT:{thm}")

    norm_repo: Dict[str, bytes] = {}
    for rp, rb in repo_files.items():
        nrp = _normalize_repo_relpath(rp)
        if nrp is not None:
            norm_repo[nrp] = bytes(rb)

    seen_paths: Set[str] = set()
    for entry in claim_map:
        raw_path = entry.get("path")
        norm_path = _normalize_repo_relpath(raw_path) if isinstance(raw_path, str) else None
        if norm_path is None:
            claim_reasons.append(f"CLAIM_MAP_UNSAFE_PATH:{raw_path}")
            continue
        if norm_path in seen_paths:
            claim_reasons.append(f"CLAIM_MAP_CANONICAL_DUP_PATH:{norm_path}")
            continue
        seen_paths.add(norm_path)
        sz = entry.get("size_bytes")
        sha = entry.get("sha256")
        if not is_strict_nonneg_int(sz):
            claim_reasons.append(f"CLAIM_MAP_INVALID_SIZE_TYPE:{norm_path}")
            continue
        if not is_valid_sha256(sha):
            claim_reasons.append(f"CLAIM_MAP_INVALID_SHA256_FORMAT:{norm_path}")
            continue
        if norm_path not in norm_repo:
            claim_reasons.append(f"CLAIM_MAP_MISSING_FILE:{norm_path}")
            continue
        data = norm_repo[norm_path]
        if len(data) != sz:
            claim_reasons.append(f"CLAIM_MAP_SIZE_MISMATCH:{norm_path}")
        if hashlib.sha256(data).hexdigest() != sha:
            claim_reasons.append(f"CLAIM_MAP_HASH_MISMATCH:{norm_path}")

    reasons = pin_reasons + claim_reasons
    vcode: Optional[str] = None
    if pin_reasons:
        vcode = "REJECT_PG34_STATEMENT_PIN_DRIFT"
    elif claim_reasons:
        vcode = "REJECT_PG34_CLAIM_MAP_TAMPER"
    return {
        "ok": len(reasons) == 0,
        "violation_code": vcode,
        "reasons": reasons,
        "pin_reasons": pin_reasons,
        "claim_reasons": claim_reasons,
    }


def _parse_axioms_stdout(stdout_text: str) -> Dict[str, Tuple[str, ...]]:
    out: Dict[str, Tuple[str, ...]] = {}
    for m in _PRINT_AXIOMS_NONE_RE.finditer(stdout_text):
        out[m.group(1).strip()] = ()
    for m in _PRINT_AXIOMS_LIST_RE.finditer(stdout_text):
        decl = m.group(1).strip()
        axs = tuple(tok.strip() for tok in re.split(r"[,\s]+", m.group(2).strip()) if tok.strip())
        out[decl] = axs
    return out


def run_live_olean_statement_pin_replay(
    target_lean_source: str,
    pinned_theorems: Mapping[str, str],
    *,
    module_name: str = "TargetCandidate",
    fresh: bool = False,
    require_toolchain: bool = False,
    timeout_sec: Optional[int] = None,
    post_compile_hook: Optional[Callable[[pathlib.Path], None]] = None,
) -> Dict[str, Any]:
    """End-to-end live Lean 4 `.olean` SHA-256 compilation + `StatementPin.lean` + C++ `leanchecker` replay."""
    tc = discover_lean_toolchain()
    if tc is None:
        if require_toolchain:
            return {
                "verdict": "REJECT",
                "primary_code": "REJECT_PG34_OLEAN_COMPILE_OR_REPLAY",
                "violations": ["REJECT_PG34_OLEAN_COMPILE_OR_REPLAY"],
                "error": "Lean 4 / leanchecker toolchain not found while require_toolchain=True.",
            }
        return {
            "verdict": "SKIPPED_NO_TOOLCHAIN",
            "primary_code": "SKIPPED_NO_TOOLCHAIN",
            "violations": [],
            "toolchain": None,
        }

    try:
        pin_lean_src = render_statement_pin_lean(module_name, pinned_theorems)
    except ValueError as exc:
        return {
            "verdict": "REJECT",
            "primary_code": "REJECT_PG34_STATEMENT_PIN_DRIFT",
            "violations": ["REJECT_PG34_STATEMENT_PIN_DRIFT"],
            "error": str(exc),
        }

    eff_timeout = timeout_sec if timeout_sec is not None else (240 if fresh else 90)
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_path = pathlib.Path(tmpdir)
        mod_lean = tmp_path / f"{module_name}.lean"
        mod_olean = tmp_path / f"{module_name}.olean"
        pin_lean = tmp_path / "StatementPin.lean"
        pin_olean = tmp_path / "StatementPin.olean"

        mod_bytes = target_lean_source.encode("utf-8")
        pin_bytes = pin_lean_src.encode("utf-8")
        mod_lean.write_bytes(mod_bytes)
        pin_lean.write_bytes(pin_bytes)

        env = dict(os.environ)
        existing_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = f"{tmpdir}{os.pathsep}{tc.stdlib_dir}" + (
            f"{os.pathsep}{existing_lp}" if existing_lp else ""
        )
        tc_bin_dir = str(pathlib.Path(tc.lean_bin).parent)
        existing_path = env.get("PATH", "")
        env["PATH"] = f"{tc_bin_dir}{os.pathsep}{existing_path}" if existing_path else tc_bin_dir

        cmd_mod = [
            tc.lean_bin,
            "-M",
            "1024",
            "-j",
            "1",
            "-R",
            tmpdir,
            "--trust=0",
            "-DwarningAsError=true",
            "-o",
            str(mod_olean),
            str(mod_lean),
        ]
        c_mod = subprocess.run(
            cmd_mod,
            cwd=tmpdir,
            env=env,
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=eff_timeout,
        )
        if c_mod.returncode != 0 or not mod_olean.is_file():
            return {
                "verdict": "REJECT",
                "primary_code": "REJECT_PG34_OLEAN_COMPILE_OR_REPLAY",
                "violations": ["REJECT_PG34_OLEAN_COMPILE_OR_REPLAY"],
                "toolchain": tc.toolchain_name,
                "stage": "compile_target",
                "lean_rc": c_mod.returncode,
                "stderr": (c_mod.stderr or c_mod.stdout or "").strip()[:600],
            }

        pre_mod_olean_bytes = mod_olean.read_bytes()
        pre_mod_olean_sha256 = hashlib.sha256(pre_mod_olean_bytes).hexdigest()

        cmd_pin = [
            tc.lean_bin,
            "-M",
            "1024",
            "-j",
            "1",
            "-R",
            tmpdir,
            "--trust=0",
            "-DwarningAsError=true",
            "-o",
            str(pin_olean),
            str(pin_lean),
        ]
        c_pin = subprocess.run(
            cmd_pin,
            cwd=tmpdir,
            env=env,
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=eff_timeout,
        )
        if c_pin.returncode != 0 or not pin_olean.is_file():
            return {
                "verdict": "REJECT",
                "primary_code": "REJECT_PG34_STATEMENT_PIN_DRIFT",
                "violations": ["REJECT_PG34_STATEMENT_PIN_DRIFT"],
                "toolchain": tc.toolchain_name,
                "stage": "compile_statement_pin",
                "lean_rc": c_pin.returncode,
                "target_olean_sha256": pre_mod_olean_sha256,
                "stderr": (c_pin.stderr or c_pin.stdout or "").strip()[:600],
            }

        pre_pin_olean_bytes = pin_olean.read_bytes()
        pre_pin_olean_sha256 = hashlib.sha256(pre_pin_olean_bytes).hexdigest()

        parsed_axioms = _parse_axioms_stdout(c_pin.stdout or "")
        forbidden_axioms: List[str] = []
        if len(parsed_axioms) < len(pinned_theorems):
            forbidden_axioms.append("MISSING_PIN_AXIOM_RECEIPTS")
        for decl_name, axs in sorted(parsed_axioms.items()):
            for ax in axs:
                if "_native" in ax or ax not in STANDARD_LEAN_AXIOMS:
                    forbidden_axioms.append(f"{decl_name}:{ax}")
        if forbidden_axioms:
            return {
                "verdict": "REJECT",
                "primary_code": "REJECT_PG34_STATEMENT_PIN_DRIFT",
                "violations": ["REJECT_PG34_STATEMENT_PIN_DRIFT"],
                "toolchain": tc.toolchain_name,
                "stage": "audit_pin_axioms",
                "forbidden_axioms": forbidden_axioms,
                "target_olean_sha256": pre_mod_olean_sha256,
                "statement_pin_olean_sha256": pre_pin_olean_sha256,
            }

        if post_compile_hook is not None:
            post_compile_hook(tmp_path)

        chk_cmd = [tc.leanchecker_bin]
        if fresh:
            chk_cmd.append("--fresh")
        chk_cmd.append("StatementPin")
        k_proc = subprocess.run(
            chk_cmd,
            cwd=tmpdir,
            env=env,
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=eff_timeout,
        )

        post_mod_sha = hashlib.sha256(mod_olean.read_bytes()).hexdigest() if mod_olean.is_file() else ""
        post_pin_sha = hashlib.sha256(pin_olean.read_bytes()).hexdigest() if pin_olean.is_file() else ""
        toctou_ok = (post_mod_sha == pre_mod_olean_sha256) and (post_pin_sha == pre_pin_olean_sha256)

        if not toctou_ok:
            vlist = ["REJECT_PG34_TOCTOU_OLEAN_MUTATION"]
            if k_proc.returncode != 0:
                vlist.append("REJECT_PG34_OLEAN_COMPILE_OR_REPLAY")
            return {
                "verdict": "REJECT",
                "primary_code": "REJECT_PG34_TOCTOU_OLEAN_MUTATION",
                "violations": vlist,
                "toolchain": tc.toolchain_name,
                "stage": "toctou_post_replay_verify",
                "leanchecker_rc": k_proc.returncode,
                "pre_target_olean_sha256": pre_mod_olean_sha256,
                "post_target_olean_sha256": post_mod_sha,
                "pre_pin_olean_sha256": pre_pin_olean_sha256,
                "post_pin_olean_sha256": post_pin_sha,
            }

        if k_proc.returncode != 0:
            return {
                "verdict": "REJECT",
                "primary_code": "REJECT_PG34_OLEAN_COMPILE_OR_REPLAY",
                "violations": ["REJECT_PG34_OLEAN_COMPILE_OR_REPLAY"],
                "toolchain": tc.toolchain_name,
                "stage": "leanchecker_replay",
                "leanchecker_rc": k_proc.returncode,
                "stderr": (k_proc.stderr or k_proc.stdout or "").strip()[:600],
            }

        return {
            "verdict": "ACCEPT",
            "primary_code": "PG34_LIVE_OLEAN_REPLAY_ACCEPT",
            "violations": [],
            "toolchain": tc.toolchain_name,
            "fresh": fresh,
            "lean_rc": 0,
            "leanchecker_rc": 0,
            "target_source_sha256": hashlib.sha256(mod_bytes).hexdigest(),
            "target_olean_sha256": pre_mod_olean_sha256,
            "target_olean_bytes": len(pre_mod_olean_bytes),
            "statement_pin_source_sha256": hashlib.sha256(pin_bytes).hexdigest(),
            "statement_pin_olean_sha256": pre_pin_olean_sha256,
            "statement_pin_olean_bytes": len(pre_pin_olean_bytes),
            "pinned_count": len(pinned_theorems),
            "verified_axioms": {k: list(v) for k, v in sorted(parsed_axioms.items())},
            "toctou_verified": True,
        }


# ============================================================================
# KONU-4 Quality-Gated WL-AST Vendi (VS_1, VS_2, qVS_2) & Leave-One-Out VAS_2
# ============================================================================

def _ast_wl2_bag(py_source: str) -> Dict[str, int]:
    tree = ast.parse(py_source)
    fn_nodes = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    root: ast.AST = fn_nodes[0] if fn_nodes else tree

    param_map: Dict[str, str] = {}
    local_map: Dict[str, str] = {}
    if isinstance(root, (ast.FunctionDef, ast.AsyncFunctionDef)):
        all_args = list(root.args.posonlyargs) + list(root.args.args) + list(root.args.kwonlyargs)
        if root.args.vararg:
            all_args.append(root.args.vararg)
        if root.args.kwarg:
            all_args.append(root.args.kwarg)
        for idx, a in enumerate(all_args):
            param_map[a.arg] = f"p{idx}"
    for node in ast.walk(root):
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            if node.id not in param_map and node.id not in local_map:
                local_map[node.id] = f"v{len(local_map)}"

    def _lbl(n: ast.AST) -> str:
        if isinstance(n, (ast.Load, ast.Store, ast.Del)):
            return ""
        if isinstance(n, ast.Name):
            mapped = param_map.get(n.id, local_map.get(n.id, n.id))
            return f"N:{mapped}"
        if isinstance(n, ast.Attribute):
            return f"A:{n.attr}"
        if isinstance(n, ast.Constant):
            return f"C:{type(n.value).__name__}:{n.value!r}"
        return type(n).__name__

    nodes = [n for n in ast.walk(root) if _lbl(n)]
    keep_ids = {id(n) for n in nodes}
    ch_map: Dict[int, List[int]] = {
        id(n): [id(c) for c in ast.iter_child_nodes(n) if id(c) in keep_ids] for n in nodes
    }
    l0: Dict[int, str] = {id(n): _lbl(n) for n in nodes}
    bag: Counter[str] = Counter()
    for nid, s0 in l0.items():
        bag[f"0:{s0}"] += 1
    l1: Dict[int, str] = {}
    for nid in l0:
        sig1 = l0[nid] + "(" + ",".join(sorted(l0[c] for c in ch_map[nid])) + ")"
        h1 = hashlib.blake2b(sig1.encode("utf-8"), digest_size=8).hexdigest()
        l1[nid] = h1
        bag[f"1:{h1}"] += 1
    for nid in l0:
        sig2 = l1[nid] + "(" + ",".join(sorted(l1[c] for c in ch_map[nid])) + ")"
        h2 = hashlib.blake2b(sig2.encode("utf-8"), digest_size=8).hexdigest()
        bag[f"2:{h2}"] += 1
    return dict(bag)


def _jacobi_eigs(mat: List[List[float]], max_iter: int = 200, tol: float = 1e-12) -> List[float]:
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_iter * n * n):
        p, q = 0, 1
        mx = abs(a[0][1])
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > mx:
                    mx = v
                    p, q = i, j
        if mx < tol:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = a[r][p], a[r][q]
                a[r][p] = c * arp - s * arq
                a[p][r] = a[r][p]
                a[r][q] = s * arp + c * arq
                a[q][r] = a[r][q]
    return sorted((a[i][i] for i in range(n)), reverse=True)


def _vs1_vs2_from_kernel(sim: List[List[float]]) -> Tuple[float, float, float]:
    n = len(sim)
    if n == 0:
        return 0.0, 0.0, 0.0
    if n == 1:
        return 1.0, 1.0, 1.0
    gram = [[sim[i][j] / float(n) for j in range(n)] for i in range(n)]
    eigs = _jacobi_eigs(gram)
    min_eig = min(eigs)
    pos = [e for e in eigs if e > 1e-12]
    ent = -sum(e * math.log(e) for e in pos)
    vs1 = math.exp(ent) if pos else 0.0
    frob_sq = sum(gram[i][j] * gram[i][j] for i in range(n) for j in range(n))
    vs2 = (1.0 / frob_sq) if frob_sq > 0.0 else 0.0
    return vs1, vs2, min_eig


def build_pg34_ci_v2_showcase_operator_pool() -> Dict[str, Tuple[str, float]]:
    """Return 8 orthogonal ProofGate CI v2 & Alpess/INV-10 operators with quality scores in [0, 1]."""
    return {
        "op1_olean_dag_import_pruner": (
            "def prune_restorable_dag(mods, deps, valid):\n"
            "    keep = set(valid)\n"
            "    changed = True\n"
            "    while changed:\n"
            "        changed = False\n"
            "        for m in list(keep):\n"
            "            if any(d not in keep for d in deps.get(m, ())):\n"
            "                keep.remove(m)\n"
            "                changed = True\n"
            "    return sorted(keep)\n",
            1.0,
        ),
        "op2_dfs_3color_cycle_guard": (
            "def has_import_cycle(nodes, edges):\n"
            "    color = {}\n"
            "    for start in nodes:\n"
            "        if color.get(start, 0) != 0:\n"
            "            continue\n"
            "        stack = [(start, 0)]\n"
            "        color[start] = 1\n"
            "        while stack:\n"
            "            u, idx = stack[-1]\n"
            "            nbrs = edges.get(u, ())\n"
            "            if idx < len(nbrs):\n"
            "                stack[-1] = (u, idx + 1)\n"
            "                v = nbrs[idx]\n"
            "                if color.get(v, 0) == 1:\n"
            "                    return True\n"
            "                if color.get(v, 0) == 0:\n"
            "                    color[v] = 1\n"
            "                    stack.append((v, 0))\n"
            "            else:\n"
            "                color[u] = 2\n"
            "                stack.pop()\n"
            "    return False\n",
            1.0,
        ),
        "op3_veron_continuous_tariff_bft": (
            "def veron_continuous_quote_micro_usd(km_scaled, base_fee, slope_rate, votes, fault_cap):\n"
            "    excess = km_scaled - 5000 if km_scaled > 5000 else 0\n"
            "    quote = base_fee + (excess * slope_rate) // 100\n"
            "    quorum = sum(1 for v in votes if v == quote)\n"
            "    return quote if quorum >= 2 * fault_cap + 1 else -1\n",
            1.0,
        ),
        "op4_inv10_transitive_axiom_filter": (
            "def audit_axiom_receipts(receipt_map, allowed_set):\n"
            "    bad = []\n"
            "    for thm, axioms in sorted(receipt_map.items()):\n"
            "        for ax in axioms:\n"
            "            if '_native' in ax or ax not in allowed_set:\n"
            "                bad.append((thm, ax))\n"
            "    return len(bad) == 0, bad\n",
            1.0,
        ),
        "op5_linker_env_cache_canonicalizer": (
            "def canonical_env_pairs(env_dict, prefixes, linker_keys, ignored_keys):\n"
            "    kept = {}\n"
            "    for k, val in env_dict.items():\n"
            "        if k in ignored_keys:\n"
            "            continue\n"
            "        if k in linker_keys or any(k.startswith(p) for p in prefixes):\n"
            "            kept[k] = val.strip()\n"
            "    return tuple(sorted(kept.items()))\n",
            1.0,
        ),
        "op6_posix_claim_map_normalizer": (
            "def validate_claim_entries(entries, blob_sizes):\n"
            "    seen = set()\n"
            "    errs = 0\n"
            "    for item in entries:\n"
            "        rel = item.get('path', '')\n"
            "        if not rel or rel.startswith('/') or '..' in rel.split('/') or rel in seen:\n"
            "            errs += 1\n"
            "            continue\n"
            "        seen.add(rel)\n"
            "        if blob_sizes.get(rel, -1) != item.get('size_bytes', -2):\n"
            "            errs += 1\n"
            "    return errs == 0\n",
            1.0,
        ),
        "op7_loo_frobenius_vas2_estimator": (
            "def rank1_loo_vas2_deltas(sim_matrix):\n"
            "    m = len(sim_matrix)\n"
            "    total_sq = sum(sim_matrix[i][j] ** 2 for i in range(m) for j in range(m))\n"
            "    vs2_full = (m * m) / total_sq\n"
            "    deltas = []\n"
            "    for idx in range(m):\n"
            "        row_sq = 2.0 * sum(sim_matrix[idx][j] ** 2 for j in range(m)) - sim_matrix[idx][idx] ** 2\n"
            "        sub_sq = total_sq - row_sq\n"
            "        vs2_sub = ((m - 1) ** 2) / sub_sq if m > 1 and sub_sq > 0 else 1.0\n"
            "        deltas.append(round(vs2_full - vs2_sub, 6))\n"
            "    return vs2_full, deltas\n",
            1.0,
        ),
        "op8_lake_cli_token_scanner": (
            "def classify_lake_tokens(tokens, flags_with_arg):\n"
            "    pos = 1\n"
            "    skip = False\n"
            "    while pos < len(tokens):\n"
            "        tok = tokens[pos]\n"
            "        if skip:\n"
            "            skip = False\n"
            "        elif tok in flags_with_arg:\n"
            "            skip = True\n"
            "        elif not tok.startswith('-'):\n"
            "            return tok, pos\n"
            "        pos += 1\n"
            "    return '', -1\n",
            1.0,
        ),
    }


def audit_pg34_proof_and_ci_vendi_pool(
    operator_pool: Mapping[str, Tuple[str, float]],
    *,
    min_qvs2: float = 3.0,
    max_pairwise_cosine: float = 0.90,
) -> Dict[str, Any]:
    """Audit operator/proof pool via IDF-weighted WL-2 Vendi (VS_1, VS_2, qVS_2) & Leave-One-Out VAS_2."""
    names = list(operator_pool.keys())
    n = len(names)
    if n == 0:
        return {
            "verdict": "REJECT",
            "violation_code": "REJECT_PG34_LOW_PROOF_VENDI",
            "pool_size": 0,
            "vs_1": 0.0,
            "vs_2": 0.0,
            "qvs_2": 0.0,
        }

    bags = [_ast_wl2_bag(operator_pool[nm][0]) for nm in names]
    qualities = [max(0.0, min(1.0, float(operator_pool[nm][1]))) for nm in names]

    df: Counter[str] = Counter()
    for b in bags:
        for feat in b:
            df[feat] += 1
    idf: Dict[str, float] = {
        feat: math.log((1.0 + float(n)) / (1.0 + float(cnt))) + 0.25
        for feat, cnt in df.items()
        if cnt < n or n == 1
    }
    if not idf:
        idf = {feat: 1.0 for b in bags for feat in b}

    weighted_vecs: List[Dict[str, float]] = []
    norms: List[float] = []
    for b in bags:
        wv = {k: float(v) * idf[k] for k, v in b.items() if k in idf}
        weighted_vecs.append(wv)
        norms.append(math.sqrt(sum(val * val for val in wv.values())))

    sim: List[List[float]] = [[0.0] * n for _ in range(n)]
    max_offdiag = 0.0
    clone_pairs: List[Tuple[str, str, float]] = []
    for i in range(n):
        sim[i][i] = 1.0
        for j in range(i + 1, n):
            if norms[i] > 0.0 and norms[j] > 0.0:
                common = set(weighted_vecs[i]) & set(weighted_vecs[j])
                dot = sum(weighted_vecs[i][k] * weighted_vecs[j][k] for k in common)
                c = max(0.0, min(1.0, dot / (norms[i] * norms[j])))
            else:
                c = 0.0
            sim[i][j] = c
            sim[j][i] = c
            if c > max_offdiag:
                max_offdiag = c
            if c >= max_pairwise_cosine:
                clone_pairs.append((names[i], names[j], round(c, 6)))

    vs1, vs2, min_eig = _vs1_vs2_from_kernel(sim)
    mean_q = sum(qualities) / float(n)
    qvs2 = mean_q * vs2

    total_sq = sum(sim[i][j] * sim[i][j] for i in range(n) for j in range(n))
    loo_vas2: Dict[str, float] = {}
    for i in range(n):
        if n == 1:
            loo_vas2[names[i]] = 1.0
        else:
            row_contrib = 2.0 * sum(sim[i][j] * sim[i][j] for j in range(n)) - sim[i][i] * sim[i][i]
            rem_sq = max(1e-12, total_sq - row_contrib)
            vs2_minus_i = float((n - 1) * (n - 1)) / rem_sq
            loo_vas2[names[i]] = round(vs2 - vs2_minus_i, 6)

    is_psd = min_eig >= -1e-9
    ok = is_psd and (qvs2 >= min_qvs2) and (len(clone_pairs) == 0)
    return {
        "verdict": "ACCEPT" if ok else "REJECT",
        "violation_code": None if ok else "REJECT_PG34_LOW_PROOF_VENDI",
        "pool_size": n,
        "vs_1": round(vs1, 6),
        "vs_2": round(vs2, 6),
        "qvs_2": round(qvs2, 6),
        "min_eigenvalue": round(min_eig, 10),
        "is_psd": is_psd,
        "max_pairwise_cosine": round(max_offdiag, 6),
        "clone_pairs": clone_pairs,
        "loo_vas2": loo_vas2,
    }


def pg34_ci_v2_6ring_gate_bps(r0: Any, r1: Any, r2: Any, r3: Any, r4: Any, r5: Any) -> int:
    """Pure-AST zero-call (`co_names == ()`) 6-ring supermodular certification gate (bps).

    Matches Lean 4.36.0 `ProofGatePg34CiV2Soundness.pg34CiV2GateBps`:
      - bool/float/NaN/str/None/object -> -32000 bps (via `(z * r) is not z` with `z = 0`)
      - out-of-domain (<0 or >100)     -> -30000 bps
      - sub-60 policy veto             -> -27000 bps
      - [60..100]^6 pass band          -> [5600..66080] bps (cliff=32600, step>=172, 6-cycle Hessian=+2)
    """
    z = 0
    try:
        if (
            r0 is True or r0 is False
            or r1 is True or r1 is False
            or r2 is True or r2 is False
            or r3 is True or r3 is False
            or r4 is True or r4 is False
            or r5 is True or r5 is False
            or ((z * r0) is not z)
            or ((z * r1) is not z)
            or ((z * r2) is not z)
            or ((z * r3) is not z)
            or ((z * r4) is not z)
            or ((z * r5) is not z)
        ):
            return -32000
    except:
        return -32000
    if (
        r0 < 0 or r0 > 100
        or r1 < 0 or r1 > 100
        or r2 < 0 or r2 > 100
        or r3 < 0 or r3 > 100
        or r4 < 0 or r4 > 100
        or r5 < 0 or r5 > 100
    ):
        return -30000
    if r0 < 60 or r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -27000
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    return (
        5600
        + 172 * (d0 + d1 + d2 + d3 + d4 + d5)
        + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    )


pg34_ci_v2_pure_ast_gate_bps = pg34_ci_v2_6ring_gate_bps


def run_pg34_ci_v2_suite_28() -> Dict[str, Any]:
    """Run 28 deterministic PG-34 v2/v3/v4 cases (10 benign + 18 adversarial)."""
    def _h(s: str) -> str:
        return hashlib.sha256(s.encode("utf-8")).hexdigest()

    bins = {"lean": _h("lean-4.36.0"), "lake": _h("lake-4.36.0"), "leanchecker": _h("lc-4.36.0")}
    env = {"LEAN_PATH": "/opt/lean", "LEAN_NUM_THREADS": "4", "PATH": "/usr/bin"}
    k0 = compute_certified_cache_key_ci_v2("v4.36.0", _h("man"), _h("lf"), bins, _h("fw"), env)
    mods = ("A", "B", "C", "D")
    imps = {"A": (), "B": ("A",), "C": ("B",), "D": ()}
    ssha = {m: _h("s" + m) for m in mods}
    osha = {m: _h("o" + m) for m in mods}
    sb = b"theorem main_ok (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
    good_claim = [{"path": "Main.lean", "size_bytes": len(sb), "sha256": hashlib.sha256(sb).hexdigest()}]
    good_pin = {"main_ok": "∀ (a b : Nat), a + b = b + a"}

    checks: List[Tuple[str, bool, bool]] = []
    checks.append(("B01_key_valid", True, k0["ok"] and is_valid_sha256(k0["cache_key"])))
    checks.append(("B02_threads_invariant", True, compute_certified_cache_key_ci_v2("v4.36.0", _h("man"), _h("lf"), bins, _h("fw"), {**env, "LEAN_NUM_THREADS": "16"})["cache_key"] == k0["cache_key"]))
    checks.append(("B03_unrelated_env_invariant", True, compute_certified_cache_key_ci_v2("v4.36.0", _h("man"), _h("lf"), bins, _h("fw"), {**env, "HOME": "/tmp"})["cache_key"] == k0["cache_key"]))
    r0 = compute_largest_import_closed_restorable_ci_v2(mods, imps, True, ssha, ssha, osha, osha)
    checks.append(("B04_full_clean_hit", True, r0["restorable"] == ["A", "B", "C", "D"] and r0["must_replay"] == [] and r0["disjoint_ok"]))
    r1 = compute_largest_import_closed_restorable_ci_v2(mods, imps, True, ssha, {**ssha, "C": _h("sC2")}, osha, osha)
    checks.append(("B05_leaf_only_rebuild", True, r1["restorable"] == ["A", "B", "D"] and r1["must_replay"] == ["C"]))
    r2 = compute_largest_import_closed_restorable_ci_v2(mods, imps, True, ssha, {**ssha, "B": _h("sB2")}, osha, osha)
    checks.append(("B06_mid_chain_cascade", True, r2["restorable"] == ["A", "D"] and r2["must_replay"] == ["B", "C"]))
    checks.append(("B07_lake_lean_dirty_ok", True, audit_ci_invocation_mode_ci_v2(("lake", "lean", "--trust=0", "P/B.lean"), True)["safe"]))
    checks.append(("B08_lake_build_dirty_ok", True, audit_ci_invocation_mode_ci_v2(("lake", "build", "P.B"), True)["safe"]))
    checks.append(("B09_pin_and_claim_ok", True, verify_statement_pin_and_claim_map_ci_v2(good_pin, {"main_ok": "∀  (a b : Nat), a + b = b + a"}, good_claim, {"Main.lean": sb})["ok"]))
    checks.append(("B10_gate_max_66080", True, pg34_ci_v2_6ring_gate_bps(100, 100, 100, 100, 100, 100) == 66080))

    checks.append(("A01_lean_path_poison", False, compute_certified_cache_key_ci_v2("v4.36.0", _h("man"), _h("lf"), bins, _h("fw"), {**env, "LEAN_PATH": "/evil"})["cache_key"] == k0["cache_key"]))
    checks.append(("A02_ld_preload_poison", False, compute_certified_cache_key_ci_v2("v4.36.0", _h("man"), _h("lf"), bins, _h("fw"), {**env, "LD_PRELOAD": "/tmp/evil.so"})["cache_key"] == k0["cache_key"]))
    checks.append(("A03_missing_leanchecker_bin", False, compute_certified_cache_key_ci_v2("v4.36.0", _h("man"), _h("lf"), {"lean": _h("l"), "lake": _h("k")}, _h("fw"), env)["ok"]))
    checks.append(("A04_short_manifest_sha", False, compute_certified_cache_key_ci_v2("v4.36.0", "badsha", _h("lf"), bins, _h("fw"), env)["ok"]))
    checks.append(("A05_lake_env_lean_dirty", False, audit_ci_invocation_mode_ci_v2(("lake", "env", "lean", "P/B.lean"), True)["safe"]))
    checks.append(("A06_lake_dir_env_lean_bypass", False, audit_ci_invocation_mode_ci_v2(("lake", "--dir=.", "env", "-u", "FOO", "/opt/bin/lean", "P/B.lean"), True)["safe"]))
    checks.append(("A07_shell_wrapper_in_env", False, audit_ci_invocation_mode_ci_v2(("lake", "env", "sh", "-c", "lean P/B.lean"), True)["safe"]))
    checks.append(("A08_trust_nonzero", False, audit_ci_invocation_mode_ci_v2(("lake", "lean", "--trust=1", "P/B.lean"), False)["safe"]))
    checks.append(("A09_skip_kernel_tc", False, audit_ci_invocation_mode_ci_v2(("lake", "lean", "-Dweak.debug.skipKernelTC=true", "P/B.lean"), False)["safe"]))
    checks.append(("A10_wae_false_override", False, audit_ci_invocation_mode_ci_v2(("lake", "lean", "-DwarningAsError=false", "P/B.lean"), False)["safe"]))
    r_ext = compute_largest_import_closed_restorable_ci_v2(mods, imps, True, ssha, ssha, osha, osha, frozenset({"A"}), True)
    checks.append(("A11_extracted_cascade_ABC", False, ("A" in r_ext["restorable"]) or ("B" in r_ext["restorable"]) or ("C" in r_ext["restorable"])))
    r_cyc = compute_largest_import_closed_restorable_ci_v2(("A", "B"), {"A": ("B",), "B": ("A",)}, True, ssha, ssha, osha, osha)
    checks.append(("A12_import_cycle_reject", False, len(r_cyc["restorable"]) > 0 or not r_cyc["cycle_detected"]))
    r_toc = compute_largest_import_closed_restorable_ci_v2(mods, imps, True, ssha, ssha, osha, osha, toctou_mutated=frozenset({"B"}))
    checks.append(("A13_toctou_cascade_BC", False, ("B" in r_toc["restorable"]) or ("C" in r_toc["restorable"])))
    checks.append(("A14_empty_pin_and_claim", False, verify_statement_pin_and_claim_map_ci_v2({}, {}, [], {})["ok"]))
    checks.append(("A15_bool_size_spoof", False, verify_statement_pin_and_claim_map_ci_v2(good_pin, good_pin, [{"path": "Main.lean", "size_bytes": True, "sha256": hashlib.sha256(sb).hexdigest()}], {"Main.lean": sb})["ok"]))
    checks.append(("A16_path_traversal_claim", False, verify_statement_pin_and_claim_map_ci_v2(good_pin, good_pin, [{"path": "../Main.lean", "size_bytes": len(sb), "sha256": hashlib.sha256(sb).hexdigest()}], {"Main.lean": sb})["ok"]))
    checks.append(("A17_pin_weakening_true", False, verify_statement_pin_and_claim_map_ci_v2(good_pin, {"main_ok": "True"}, good_claim, {"Main.lean": sb})["ok"]))
    checks.append(("A18_gate_nan_and_bool_reject", False, pg34_ci_v2_6ring_gate_bps(float("nan"), 90, 90, 90, 90, 90) != -32000 or pg34_ci_v2_6ring_gate_bps(True, 90, 90, 90, 90, 90) != -32000))

    tp = sum(1 for _, e, a in checks if (not e) and (not a))
    fn = sum(1 for _, e, a in checks if (not e) and a)
    tn = sum(1 for _, e, a in checks if e and a)
    fp = sum(1 for _, e, a in checks if e and (not a))
    ok = (fn == 0 and fp == 0)
    return {
        "suite": "PG34_CI_V2_SUITE_28",
        "verdict": "ACCEPT" if ok else "REJECT",
        "total": len(checks),
        "tp": tp,
        "tn": tn,
        "fp": fp,
        "fn": fn,
        "recall_bps": (tp * 10000) // (tp + fn),
        "fpr_bps": (fp * 10000) // (tn + fp),
        "all_passed": ok,
    }


def audit_pg34_ci_v2_bundle(
    bundle: Mapping[str, Any],
    *,
    fresh: bool = False,
    require_toolchain: bool = False,
    min_qvs2: float = 3.0,
) -> PG34CiV2Result:
    """Evaluate a JSON or dictionary PG-34 CI v2 bundle fail-closed."""
    if not bundle:
        return PG34CiV2Result(
            verdict="REJECT",
            primary_code="REJECT_PG34_INVALID_CACHE_KEY",
            gate_version=PG34_CI_V2_VERSION,
            gate_bps=-27000,
            violations=["REJECT_PG34_INVALID_CACHE_KEY"],
            findings=[{"code": "REJECT_PG34_INVALID_CACHE_KEY", "line": 1, "column": 1, "level": "error", "message": "Empty PG-34 CI v2 bundle rejected fail-closed."}],
        )

    violations: List[str] = []
    findings: List[Dict[str, Any]] = []
    details: Dict[str, Any] = {}

    r_cache = 100
    if "cache_key" in bundle:
        ck_cfg = bundle["cache_key"]
        ck_res = compute_certified_cache_key_ci_v2(
            str(ck_cfg.get("toolchain", "")),
            str(ck_cfg.get("manifest_sha256", "")),
            str(ck_cfg.get("lakefile_sha256", "")),
            ck_cfg.get("binary_hashes", {}),
            str(ck_cfg.get("framework_compiled_sha256", "")),
            ck_cfg.get("env_vars", {}),
            platform_abi=str(ck_cfg.get("platform_abi", "x86_64-unknown-linux-gnu")),
            paranoid_mode=bool(ck_cfg.get("paranoid_mode", False)),
        )
        details["cache_key"] = ck_res
        if not ck_res["ok"]:
            r_cache = 0
            violations.append("REJECT_PG34_INVALID_CACHE_KEY")
            findings.append({
                "code": "REJECT_PG34_INVALID_CACHE_KEY",
                "line": 1,
                "column": 1,
                "level": "error",
                "message": f"Invalid certified cache key: {ck_res['errors']}",
            })

    r_inv = 100
    if "cmd_tokens" in bundle:
        inv_res = audit_ci_invocation_mode_ci_v2(
            bundle.get("cmd_tokens", []),
            bool(bundle.get("upstream_dirty", True)),
            require_fresh_leanchecker=bool(bundle.get("require_fresh_leanchecker", False)),
            pinned_export_sha256=bundle.get("pinned_export_sha256"),
        )
        details["invocation"] = inv_res
        if not inv_res["safe"]:
            r_inv = 0
            violations.append("REJECT_PG34_STALE_OLEAN_INVOCATION")
            findings.append({
                "code": "REJECT_PG34_STALE_OLEAN_INVOCATION",
                "line": 1,
                "column": 1,
                "level": "error",
                "message": f"Unsafe CI invocation mode: {inv_res['reasons']}",
            })

    r_dag = 100
    if "dag" in bundle:
        dag_cfg = bundle["dag"]
        dag_res = compute_largest_import_closed_restorable_ci_v2(
            dag_cfg.get("modules", []),
            dag_cfg.get("imports", {}),
            bool(dag_cfg.get("cache_key_match", True)),
            dag_cfg.get("cached_source_sha", {}),
            dag_cfg.get("current_source_sha", {}),
            dag_cfg.get("cached_olean_sha", {}),
            dag_cfg.get("current_olean_sha", {}),
            extracted_dependent=frozenset(dag_cfg.get("extracted_dependent", [])),
            extracted_changed=bool(dag_cfg.get("extracted_changed", False)),
            toctou_mutated=frozenset(dag_cfg.get("toctou_mutated", [])),
        )
        details["dag"] = dag_res
        if dag_res["violation_code"] is not None:
            r_dag = 0
            vcode = str(dag_res["violation_code"])
            violations.append(vcode)
            findings.append({
                "code": vcode,
                "line": 1,
                "column": 1,
                "level": "error",
                "message": f"Import-DAG / digest / TOCTOU failure: cycle={dag_res['cycle_detected']}, errors={dag_res['digest_errors']}",
            })

    r_pin = 100
    if "pinned_statements" in bundle or "claim_map" in bundle:
        repo_bytes = {
            str(k): (v.encode("utf-8") if isinstance(v, str) else bytes(v))
            for k, v in (bundle.get("repo_files") or {}).items()
        }
        pc_res = verify_statement_pin_and_claim_map_ci_v2(
            bundle.get("pinned_statements", {}),
            bundle.get("candidate_statements", {}),
            bundle.get("claim_map", []),
            repo_bytes,
        )
        details["pin_and_claim"] = pc_res
        if not pc_res["ok"]:
            r_pin = 0
            vcode = str(pc_res["violation_code"] or "REJECT_PG34_STATEMENT_PIN_DRIFT")
            violations.append(vcode)
            findings.append({
                "code": vcode,
                "line": 1,
                "column": 1,
                "level": "error",
                "message": f"Statement-Pin / Claim-Map verification failed: {pc_res['reasons']}",
            })

    r_live = 100
    if "live_replay" in bundle:
        lr_cfg = bundle["live_replay"]
        lr_res = run_live_olean_statement_pin_replay(
            str(lr_cfg.get("target_lean_source", "")),
            lr_cfg.get("pinned_theorems", {}),
            module_name=str(lr_cfg.get("module_name", "TargetCandidate")),
            fresh=fresh or bool(lr_cfg.get("fresh", False)),
            require_toolchain=require_toolchain or bool(lr_cfg.get("require_toolchain", False)),
        )
        details["live_replay"] = lr_res
        if lr_res["verdict"] == "REJECT":
            r_live = 0
            for vc in lr_res.get("violations", ["REJECT_PG34_OLEAN_COMPILE_OR_REPLAY"]):
                violations.append(vc)
                findings.append({
                    "code": vc,
                    "line": 1,
                    "column": 1,
                    "level": "error",
                    "message": f"Live .olean / StatementPin / leanchecker replay rejected at {lr_res.get('stage', 'unknown')}: {lr_res.get('stderr') or lr_res.get('error') or lr_res.get('forbidden_axioms', '')}",
                })

    r_vendi = 100
    if "operator_pool" in bundle:
        pool_in = {
            str(k): (str(v[0]), float(v[1])) if isinstance(v, (list, tuple)) else (str(v), 1.0)
            for k, v in bundle["operator_pool"].items()
        }
        v_res = audit_pg34_proof_and_ci_vendi_pool(
            pool_in,
            min_qvs2=float(bundle.get("min_qvs2", min_qvs2)),
        )
        details["vendi"] = v_res
        if v_res["verdict"] != "ACCEPT":
            r_vendi = 0
            violations.append("REJECT_PG34_LOW_PROOF_VENDI")
            findings.append({
                "code": "REJECT_PG34_LOW_PROOF_VENDI",
                "line": 1,
                "column": 1,
                "level": "error",
                "message": f"Operator/proof pool failed qVS_2 floor: qVS_2={v_res['qvs_2']}, clones={v_res['clone_pairs']}",
            })

    gate_bps = pg34_ci_v2_6ring_gate_bps(r_cache, r_inv, r_dag, r_pin, r_live, r_vendi)
    dedup_v = list(dict.fromkeys(violations))
    ok = len(dedup_v) == 0 and gate_bps >= 5600
    return PG34CiV2Result(
        verdict="ACCEPT" if ok else "REJECT",
        primary_code="PG34_CI_V2_ACCEPT" if ok else (dedup_v[0] if dedup_v else "REJECT_PG34_GATE_FLOOR"),
        gate_version=PG34_CI_V2_VERSION,
        gate_bps=gate_bps,
        violations=dedup_v,
        findings=findings,
        details=details,
    )


def build_pg34_ci_v2_adversarial_demo_bundle() -> Dict[str, Any]:
    """Canonical adversarial bundle triggering cache-key, dirty lake-env-lean, cycle, pin-drift & clone rejections."""
    pool = dict(build_pg34_ci_v2_showcase_operator_pool())
    pool["op1_sybil_clone"] = (
        "def prune_restorable_clone(modules, imports, ok_set):\n"
        "    active = set(ok_set)\n"
        "    dirty = True\n"
        "    while dirty:\n"
        "        dirty = False\n"
        "        for mod in list(active):\n"
        "            if any(dep not in active for dep in imports.get(mod, ())):\n"
        "                active.remove(mod)\n"
        "                dirty = True\n"
        "    return sorted(active)\n",
        1.0,
    )
    return {
        "cache_key": {
            "toolchain": "v4.36.0",
            "manifest_sha256": "short_bad_sha",
            "lakefile_sha256": "0" * 64,
            "binary_hashes": {"lean": "1" * 64},
            "framework_compiled_sha256": "2" * 64,
            "env_vars": {"LD_PRELOAD": "/tmp/evil.so"},
        },
        "cmd_tokens": ["lake", "--dir=.", "env", "lean", "-Ddebug.skipKernelTC=true", "Main.lean"],
        "upstream_dirty": True,
        "dag": {
            "modules": ["A", "B"],
            "imports": {"A": ["B"], "B": ["A"]},
            "cache_key_match": True,
            "cached_source_sha": {"A": "a" * 64, "B": "b" * 64},
            "current_source_sha": {"A": "a" * 64, "B": "b" * 64},
            "cached_olean_sha": {"A": "c" * 64, "B": "d" * 64},
            "current_olean_sha": {"A": "c" * 64, "B": "d" * 64},
        },
        "pinned_statements": {"thm_main": "∀ (n : Nat), n + 0 = n"},
        "candidate_statements": {"thm_main": "True"},
        "claim_map": [{"path": "../Main.lean", "size_bytes": True, "sha256": "bad"}],
        "repo_files": {},
        "operator_pool": pool,
    }


def run_pg34_ci_v2_self_test(
    *,
    fresh: bool = False,
    require_toolchain: bool = False,
) -> Dict[str, Any]:
    """Run complete PG-34 CI v2 self-test: 28-case matrix + 8-op Vendi/VAS_2 + live .olean + StatementPin + leanchecker."""
    suite28 = run_pg34_ci_v2_suite_28()
    vendi_rep = audit_pg34_proof_and_ci_vendi_pool(build_pg34_ci_v2_showcase_operator_pool(), min_qvs2=3.0)
    live_src = (
        "set_option autoImplicit false\n"
        "set_option warningAsError true\n"
        "theorem add_comm_ci_v2 (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
        "theorem mul_distrib_ci_v2 (k a b : Nat) : k * (a + b) = k * a + k * b := Nat.left_distrib k a b\n"
    )
    live_pins = {
        "add_comm_ci_v2": "∀ (a b : Nat), a + b = b + a",
        "mul_distrib_ci_v2": "∀ (k a b : Nat), k * (a + b) = k * a + k * b",
    }
    live_rep = run_live_olean_statement_pin_replay(
        live_src,
        live_pins,
        module_name="Pg34CiV2SelfTestTarget",
        fresh=fresh,
        require_toolchain=require_toolchain,
    )
    live_ok = live_rep["verdict"] in ("ACCEPT", "SKIPPED_NO_TOOLCHAIN") and (
        not require_toolchain or live_rep["verdict"] == "ACCEPT"
    )
    adv_res = audit_pg34_ci_v2_bundle(build_pg34_ci_v2_adversarial_demo_bundle())
    adv_rejected_ok = adv_res.verdict == "REJECT" and len(adv_res.violations) >= 5

    r0 = 100 if suite28["all_passed"] else 0
    r1 = 100 if vendi_rep["verdict"] == "ACCEPT" else 0
    r2 = 100 if live_ok else 0
    r3 = 100 if adv_rejected_ok else 0
    r4 = 100 if pg34_ci_v2_6ring_gate_bps.__code__.co_names == () else 0
    r5 = min(100, int(round(vendi_rep["qvs_2"] * 15.0)))
    gate_bps = pg34_ci_v2_6ring_gate_bps(r0, r1, r2, r3, r4, r5)
    all_ok = bool(suite28["all_passed"] and vendi_rep["verdict"] == "ACCEPT" and live_ok and adv_rejected_ok and gate_bps >= 5600)
    return {
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "primary_code": "PG34_CI_V2_SELFTEST_PASS" if all_ok else "REJECT_PG34_CI_V2_SELFTEST",
        "gate_version": PG34_CI_V2_VERSION,
        "gate_bps": gate_bps,
        "co_names_empty": pg34_ci_v2_6ring_gate_bps.__code__.co_names == (),
        "suite_28": suite28,
        "vendi_portfolio": vendi_rep,
        "live_olean_replay": live_rep,
        "adversarial_bundle_rejected": adv_rejected_ok,
        "violations": [] if all_ok else ["REJECT_PG34_CI_V2_SELFTEST"],
        "findings": [],
    }


if __name__ == "__main__":
    import sys as _sys
    _req_tc = "--require-toolchain" in _sys.argv[1:]
    _fresh = "--fresh" in _sys.argv[1:]
    out = run_pg34_ci_v2_self_test(fresh=_fresh, require_toolchain=_req_tc)
    print(json.dumps(out, indent=2))
    raise SystemExit(0 if out["verdict"] == "ACCEPT" else 1)
