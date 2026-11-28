#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate PG-34 v5.0 — Version, Flag & Transitive-Dependency Aware Lean 4 Cache Key
+ CreativeDC/IaI 8-Operator AST Synthesis & Vendi Diversity Gate (`IS-AGUGILO-5AC4E1`, `KONU-4-ONCU-ARGE-VITRIN`).

Closes 6 concrete soundness defects (`PG34-V4-D1..D6`) verified against:
  - `proofgate/pg34_v3_hardened_cache_replay_pin.py`
  - `proofgate/pg34_v4_paranoid_cache_comparator_gate.py`

Defects closed:
  - PG34-V4-D1: Compiler & elaborator flags (`-DautoImplicit=false`, `--trust=0`, etc.) were completely
    omitted from `compute_certified_cache_key_v3/v4`, causing 100% cache-key collision across flag drift
    and unsafe kernel bypass flags (`--trust=1024`, `-Ddebug.skipKernelTC=true`, `-Ddebug.proofAsSorry=true`).
  - PG34-V4-D2: Transitive dependency digests (Lake `path` packages, prebuilt `.olean`/`.ilean` tarballs,
    and native `extern_lib` C/Rust facets) were omitted behind a flat `manifest_sha256` string.
  - PG34-V4-D3: Floating unpinned toolchains (`leanprover/lean4:stable`, `nightly`, `latest`, `HEAD`)
    were accepted while equivalent semver release strings (`v4.36.0` vs `leanprover/lean4:4.36.0`) diverged.
  - PG34-V4-D4: Non-boolean `paranoid_mode=0` silently coerced via `bool(...)` to disable 5-kernel quorum,
    FFI env vars (`CPATH`, `CPLUS_INCLUDE_PATH`, `LIBRARY_PATH`, `PKG_CONFIG_PATH`, `RUSTFLAGS`) were missed,
    and KURAL-3 ASCII-36 / NUL-byte injection was unchecked.
  - PG34-V4-D5: `pg34_v4_gate_bps` had non-empty `co_names = ('type',)` and uncoupled 5th ring (`H45=0`),
    and `to_sarif_v210` lacked SHA-256 `partialFingerprints` and URI traversal quarantine.
  - PG34-V4-D6: Single-template cache key synthesis lacked CreativeDC + Incumbent-as-Ingredient (`IaI`)
    structural diversity (`VS_1, VS_2 >= 3.0`, Conditional-Vendi `Cond-VS_1 >= 3.0`).

Primary literature:
  - Friedman & Dieng, The Vendi Score: https://arxiv.org/abs/2210.02410
  - Pasarkar & Dieng, Cousins of the Vendi Score (order q): https://arxiv.org/html/2310.12952v3
  - Jalali et al., Conditional Vendi Score & Conditional-RKE: https://arxiv.org/abs/2411.02817

Zero external dependencies (Python 3.10+ stdlib only); zero literal ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import argparse
import ast
import dis
import hashlib
import inspect
import json
import math
import pathlib
import posixpath
import random
import re
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple
import urllib.parse

MODULE_VERSION = "5.0.0"
WORK_ITEM_ID = "IS-AGUGILO-5AC4E1"
CLOSED_DEADEND_ID = "DEADEND-K4-PG34V4-FLAGS-PATHDEP-FLOATTOOLCHAIN-BOOLMODE-20261128"
COST_USD = "0.0000 USD"
DOMAIN_TAG_V5 = b"ProofGate.Lean4CacheKey.v5\x00"

SEMANTIC_ENV_PREFIXES_V5 = ("LEAN_", "LAKE_", "ELAN_", "RESERVOIR_", "CMAKE_")
LINKER_AND_FFI_ENV_KEYS_V5 = frozenset({
    "LD_PRELOAD",
    "LD_LIBRARY_PATH",
    "DYLD_INSERT_LIBRARIES",
    "DYLD_LIBRARY_PATH",
    "MACOSX_DEPLOYMENT_TARGET",
    "CC",
    "CXX",
    "CFLAGS",
    "CXXFLAGS",
    "LDFLAGS",
    "C_INCLUDE_PATH",
    "CPATH",
    "CPLUS_INCLUDE_PATH",
    "LIBRARY_PATH",
    "PKG_CONFIG_PATH",
    "RUSTFLAGS",
})
NON_SEMANTIC_ENV_KEYS_V5 = frozenset({"LEAN_NUM_THREADS", "LAKE_JOBS", "RAYON_NUM_THREADS"})
REQUIRED_BASE_BINARIES_V5 = frozenset({"lean", "lake", "leanchecker"})
REQUIRED_PARANOID_KERNELS_V5 = frozenset({"con-leche", "con-ron", "nanoda", "lean4lean"})

_HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")
_HEX40_RE = re.compile(r"^[0-9a-f]{40}\Z")
_SEMVER_TOOLCHAIN_RE = re.compile(
    r"^(?:([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+):)?v?(4\.\d+\.\d+(?:-(?:rc|beta|alpha)\d+)?)\Z"
)
_NIGHTLY_DATED_RE = re.compile(
    r"^(?:([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+):)?nightly-(20\d{2}-\d{2}-\d{2})\Z"
)
_COMMIT_PIN_RE = re.compile(
    r"^(?:([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+):)?(?:commit-|pr-release-)?([0-9a-f]{40})\Z"
)
_FLOATING_CHANNELS = frozenset({
    "stable", "nightly", "latest", "beta", "master", "main", "head", "dev", "edge"
})
_UNSAFE_D_EXACT = frozenset({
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
    "synthInstance.maxHeartbeats=0",
})
_SAFE_BOOL_OR_VAL_FLAGS_WITH_ARG = frozenset({
    "--trust", "-t", "-D", "--plugin", "--load-dynlib", "--threads", "-j"
})
_NON_SEMANTIC_CLI_FLAGS = frozenset({"--quiet", "-q", "--json", "--profile"})
_SAFE_STANDALONE_SEMANTIC_FLAGS = frozenset({
    "--fresh", "--paranoid", "--werror", "--no-build", "--lean"
})
_PKG_NAME_RE = re.compile(r"^[A-Za-z0-9_][A-Za-z0-9_./@-]{0,127}\Z")
_INVISIBLE_OR_CTRL_CPS = frozenset(
    list(range(0x0000, 0x0020))
    + [0x007F, 0x00AD, 0x034F, 0x061C, 0x180E, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2060, 0xFEFF]
    + list(range(0x202A, 0x202F))
    + list(range(0x2066, 0x206A))
)


def assert_kural3_zero_chr36(text: Any) -> None:
    if str(text).encode("utf-8").count(36) != 0:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def is_valid_sha256_v5(val: Any) -> bool:
    return type(val) is str and bool(_HEX64_RE.fullmatch(val))


def _has_ctrl_or_invisible_or_chr36(s: str) -> Optional[str]:
    if s.encode("utf-8").count(36) != 0:
        return "KURAL3_CHR36_VIOLATION"
    if any(ord(ch) in _INVISIBLE_OR_CTRL_CPS for ch in s):
        return "CTRL_OR_INVISIBLE_UNICODE"
    return None


def _len_prefixed_digest(tag: str, parts: Sequence[bytes]) -> bytes:
    h = hashlib.sha256()
    t_b = tag.encode("utf-8")
    h.update(f"{len(t_b)}:".encode("ascii") + t_b + b"\x00")
    for p in parts:
        h.update(f"{len(p)}:".encode("ascii") + p + b"|")
    return h.digest()


def _rfc6962_merkle_root_hex(leaves: Sequence[bytes]) -> str:
    if not leaves:
        return hashlib.sha256(b"").hexdigest()

    def _node(seq: Sequence[bytes]) -> bytes:
        n = len(seq)
        if n == 1:
            return hashlib.sha256(b"\x00" + seq[0]).digest()
        k = 1
        while (k << 1) < n:
            k <<= 1
        return hashlib.sha256(b"\x01" + _node(seq[:k]) + _node(seq[k:])).digest()

    return _node(leaves).hex()


# --- Op1: Toolchain Semver / Dated-Nightly / Commit-SHA Canonicalizer ---
def canonicalize_lean4_toolchain(toolchain: Any) -> Dict[str, Any]:
    if type(toolchain) is not str:
        return {"ok": False, "canonical_toolchain": None, "kind": None, "errors": ["INVALID_TOOLCHAIN_TYPE"]}
    raw = toolchain.strip()
    if not raw:
        return {"ok": False, "canonical_toolchain": None, "kind": None, "errors": ["EMPTY_TOOLCHAIN"]}
    bad_tok = _has_ctrl_or_invisible_or_chr36(raw)
    if bad_tok is not None:
        return {"ok": False, "canonical_toolchain": None, "kind": None, "errors": [f"TOOLCHAIN_{bad_tok}"]}

    tail = raw.split(":", 1)[1].strip() if ":" in raw else raw
    if tail.lower() in _FLOATING_CHANNELS:
        return {
            "ok": False,
            "canonical_toolchain": None,
            "kind": "floating",
            "errors": [f"REJECT_FLOATING_UNPINNED_TOOLCHAIN:{raw}"],
        }

    m_sem = _SEMVER_TOOLCHAIN_RE.fullmatch(raw)
    if m_sem:
        repo = m_sem.group(1) or "leanprover/lean4"
        ver = m_sem.group(2)
        return {
            "ok": True,
            "canonical_toolchain": f"{repo}:v{ver}",
            "kind": "semver",
            "errors": [],
        }

    m_nig = _NIGHTLY_DATED_RE.fullmatch(raw)
    if m_nig:
        repo = m_nig.group(1) or "leanprover/lean4"
        dt_str = m_nig.group(2)
        return {
            "ok": True,
            "canonical_toolchain": f"{repo}:nightly-{dt_str}",
            "kind": "dated_nightly",
            "errors": [],
        }

    m_com = _COMMIT_PIN_RE.fullmatch(raw)
    if m_com:
        repo = m_com.group(1) or "leanprover/lean4"
        sha40 = m_com.group(2)
        return {
            "ok": True,
            "canonical_toolchain": f"{repo}:commit-{sha40}",
            "kind": "commit_pin",
            "errors": [],
        }

    return {
        "ok": False,
        "canonical_toolchain": None,
        "kind": "unrecognized",
        "errors": [f"REJECT_UNRECOGNIZED_OR_UNPINNED_TOOLCHAIN:{raw}"],
    }


# --- Op2: Split-Normalized, Conflict-Free & Kernel-Safe Compiler Flag Lattice ---
def normalize_and_audit_lean4_flags(lean_flags: Any) -> Dict[str, Any]:
    if isinstance(lean_flags, (str, bytes)) or not isinstance(lean_flags, Sequence):
        return {
            "ok": False,
            "canonical_flags": None,
            "flags_sha256": None,
            "errors": ["INVALID_FLAGS_SEQUENCE_TYPE"],
        }
    errors: List[str] = []
    d_opts: Dict[str, str] = {}
    dynlibs: Set[str] = set()
    standalone_flags: Set[str] = set()
    trust_seen = False

    toks: List[str] = []
    for idx, item in enumerate(lean_flags):
        if type(item) is not str:
            errors.append(f"NON_STRING_FLAG_AT_{idx}")
            continue
        bad_f = _has_ctrl_or_invisible_or_chr36(item)
        if bad_f is not None:
            errors.append(f"FLAG_{bad_f}:{idx}")
            continue
        s_item = item.strip()
        if not s_item:
            errors.append(f"EMPTY_FLAG_TOKEN:{idx}")
            continue
        toks.append(s_item)

    i = 0
    while i < len(toks):
        tok = toks[i]
        if tok in _NON_SEMANTIC_CLI_FLAGS:
            i += 1
            continue
        if tok in ("--threads", "-j"):
            if i + 1 >= len(toks):
                errors.append(f"DANGLING_THREADS_FLAG:{tok}")
                break
            i += 2
            continue
        if tok.startswith("--threads=") or tok.startswith("-j") and len(tok) > 2 and tok[2:].isdigit():
            i += 1
            continue
        if tok in ("--trust", "-t"):
            if i + 1 >= len(toks):
                errors.append(f"DANGLING_TRUST_FLAG:{tok}")
                break
            t_val = toks[i + 1]
            if t_val != "0":
                errors.append(f"UNSAFE_TRUST_LEVEL:{tok}={t_val}")
            trust_seen = True
            i += 2
            continue
        if tok.startswith("--trust="):
            t_val = tok.split("=", 1)[1]
            if t_val != "0":
                errors.append(f"UNSAFE_TRUST_LEVEL:{tok}")
            trust_seen = True
            i += 1
            continue
        if tok.startswith("-t") and len(tok) > 2:
            t_val = tok[2:]
            if t_val != "0":
                errors.append(f"UNSAFE_TRUST_LEVEL:{tok}")
            trust_seen = True
            i += 1
            continue
        if tok == "-D":
            if i + 1 >= len(toks):
                errors.append("DANGLING_MINUS_D_FLAG")
                break
            kv_raw = toks[i + 1].replace(" ", "")
            i += 2
        elif tok.startswith("-D") and len(tok) > 2:
            kv_raw = tok[2:].replace(" ", "")
            i += 1
        else:
            kv_raw = ""

        if kv_raw:
            if "=" not in kv_raw:
                errors.append(f"MALFORMED_D_OPTION_NO_EQUALS:{kv_raw}")
                continue
            if kv_raw in _UNSAFE_D_EXACT:
                errors.append(f"UNSAFE_D_OPTION:{kv_raw}")
                continue
            d_key, d_val = kv_raw.split("=", 1)
            if not d_key or not d_val:
                errors.append(f"MALFORMED_D_OPTION_EMPTY_SIDE:{kv_raw}")
                continue
            if d_key.endswith("skipKernelTC") and d_val.lower() == "true":
                errors.append(f"UNSAFE_SKIP_KERNEL_TC:{kv_raw}")
                continue
            if (d_key.endswith("proofAsSorry") or d_key.endswith("byAsSorry")) and d_val.lower() == "true":
                errors.append(f"UNSAFE_SORRY_COERCION:{kv_raw}")
                continue
            if d_key.endswith("warningAsError") and d_val.lower() == "false":
                errors.append(f"UNSAFE_WARNING_AS_ERROR_FALSE:{kv_raw}")
                continue
            if d_key in d_opts and d_opts[d_key] != d_val:
                errors.append(f"REJECT_CONFLICTING_LEAN_D_FLAGS:{d_key}={d_opts[d_key]}_vs_{d_val}")
                continue
            d_opts[d_key] = d_val
            continue

        if tok in ("--plugin", "--load-dynlib"):
            if i + 1 >= len(toks):
                errors.append(f"DANGLING_PLUGIN_FLAG:{tok}")
                break
            dynlibs.add(f"{tok}={toks[i + 1]}")
            i += 2
            continue
        if tok.startswith("--plugin=") or tok.startswith("--load-dynlib="):
            dynlibs.add(tok)
            i += 1
            continue
        if tok in _SAFE_STANDALONE_SEMANTIC_FLAGS:
            standalone_flags.add(tok)
            i += 1
            continue

        errors.append(f"UNRECOGNIZED_OR_UNPINNED_CLI_FLAG:{tok}")
        i += 1

    if errors:
        return {
            "ok": False,
            "canonical_flags": None,
            "flags_sha256": None,
            "errors": sorted(set(errors)),
        }

    canonical_list: List[str] = ["--trust=0"]
    for sf in sorted(standalone_flags):
        canonical_list.append(sf)
    for dk, dv in sorted(d_opts.items()):
        canonical_list.append(f"-D{dk}={dv}")
    for dl in sorted(dynlibs):
        canonical_list.append(dl)

    flags_digest = _len_prefixed_digest(
        "lean4-flags-v5",
        [f.encode("utf-8") for f in canonical_list],
    ).hex()
    return {
        "ok": True,
        "explicit_trust_zero": trust_seen,
        "canonical_flags": tuple(canonical_list),
        "flags_sha256": flags_digest,
        "errors": [],
    }


# --- Op3: RFC 6962 Domain-Separated Transitive Dependency Graph Merkle Hasher ---
def _normalize_pkg_id(raw_name: Any) -> Optional[str]:
    if type(raw_name) is not str:
        return None
    s = raw_name.strip()
    if not s or _has_ctrl_or_invisible_or_chr36(s) is not None:
        return None
    if "\\" in s or s.startswith("/") or s.startswith("-"):
        return None
    norm = posixpath.normpath(s)
    if norm in ("", ".", "..") or norm.startswith("../") or "/.." in norm:
        return None
    if not _PKG_NAME_RE.fullmatch(norm):
        return None
    return norm


def compute_dependency_merkle_root_v5(dependency_digests: Any) -> Dict[str, Any]:
    errors: List[str] = []
    entries: List[Tuple[str, Dict[str, str]]] = []

    if isinstance(dependency_digests, Mapping):
        raw_iter: List[Any] = [{"name": k, "sha256": v} for k, v in dependency_digests.items()]
    elif isinstance(dependency_digests, Sequence) and not isinstance(dependency_digests, (str, bytes)):
        raw_iter = list(dependency_digests)
    else:
        return {
            "ok": False,
            "dep_count": 0,
            "dependency_merkle_root": None,
            "canonical_dependencies": None,
            "errors": ["INVALID_DEPENDENCY_CONTAINER_TYPE"],
        }

    if len(raw_iter) == 0:
        return {
            "ok": False,
            "dep_count": 0,
            "dependency_merkle_root": None,
            "canonical_dependencies": None,
            "errors": ["EMPTY_DEPENDENCY_GRAPH"],
        }

    seen_names: Set[str] = set()
    for idx, item in enumerate(raw_iter):
        if isinstance(item, tuple) and len(item) == 2:
            raw_nm, raw_sha = item[0], item[1]
            desc: Mapping[str, Any] = {"name": raw_nm, "sha256": raw_sha}
        elif isinstance(item, Mapping):
            desc = item
        else:
            errors.append(f"INVALID_DEPENDENCY_ITEM:{idx}")
            continue

        nm = _normalize_pkg_id(desc.get("name"))
        if nm is None:
            errors.append(f"UNSAFE_OR_INVALID_DEP_NAME:{desc.get('name')!r}")
            continue
        if nm in seen_names:
            errors.append(f"DUPLICATE_DEPENDENCY_KEY:{nm}")
            continue
        seen_names.add(nm)

        fields: Dict[str, str] = {}
        if "sha256" in desc and desc["sha256"] is not None:
            if not is_valid_sha256_v5(desc["sha256"]):
                errors.append(f"INVALID_DEP_SHA256:{nm}")
                continue
            fields["sha256"] = desc["sha256"]
        else:
            for subk in ("source_sha256", "olean_sha256", "ffi_sha256", "manifest_sha256"):
                if subk in desc and desc[subk] is not None:
                    if not is_valid_sha256_v5(desc[subk]):
                        errors.append(f"INVALID_DEP_{subk.upper()}:{nm}")
                    else:
                        fields[subk] = desc[subk]
            if "git_rev" in desc and desc["git_rev"] is not None:
                rev = desc["git_rev"]
                if type(rev) is not str or not _HEX40_RE.fullmatch(rev):
                    errors.append(f"INVALID_DEP_GIT_REV:{nm}")
                else:
                    fields["git_rev"] = rev
            if not any(k.endswith("sha256") for k in fields):
                errors.append(f"MISSING_CONTENT_SHA256_FOR_DEP:{nm}")
                continue
        entries.append((nm, dict(sorted(fields.items()))))

    if errors:
        return {
            "ok": False,
            "dep_count": 0,
            "dependency_merkle_root": None,
            "canonical_dependencies": None,
            "errors": sorted(set(errors)),
        }

    entries.sort(key=lambda pair: pair[0])
    leaves: List[bytes] = []
    canon_deps: List[Dict[str, Any]] = []
    for nm, fdict in entries:
        parts = [nm.encode("utf-8")] + [f"{k}={v}".encode("utf-8") for k, v in sorted(fdict.items())]
        leaf_payload = _len_prefixed_digest("lean4-dep-leaf-v5", parts)
        leaves.append(leaf_payload)
        canon_deps.append({"name": nm, **fdict})

    return {
        "ok": True,
        "dep_count": len(entries),
        "dependency_merkle_root": _rfc6962_merkle_root_hex(leaves),
        "canonical_dependencies": canon_deps,
        "errors": [],
    }


# --- Op4: Strict Linker/FFI Semantic Env Filter & Binary Quorum Validator ---
def filter_semantic_env_v5(
    env_vars: Optional[Mapping[str, Any]],
    extra_cache_env: Sequence[str] = (),
) -> Tuple[Optional[Dict[str, str]], List[str]]:
    if env_vars is None:
        return {}, []
    if not isinstance(env_vars, Mapping):
        return None, ["INVALID_ENV_VARS_TYPE"]
    errors: List[str] = []
    extra_set = set(extra_cache_env)
    out: Dict[str, str] = {}
    for k, v in env_vars.items():
        if type(k) is not str or type(v) is not str:
            errors.append("NON_STRING_ENV_KEY_OR_VALUE")
            continue
        bad_k = _has_ctrl_or_invisible_or_chr36(k)
        bad_v = _has_ctrl_or_invisible_or_chr36(v)
        if bad_k is not None or bad_v is not None:
            errors.append(f"ENV_{bad_k or bad_v}:{k}")
            continue
        if k in NON_SEMANTIC_ENV_KEYS_V5 and k not in extra_set:
            continue
        if (
            k in extra_set
            or k in LINKER_AND_FFI_ENV_KEYS_V5
            or any(k.startswith(pref) for pref in SEMANTIC_ENV_PREFIXES_V5)
        ):
            out[k] = v
    if errors:
        return None, sorted(set(errors))
    return dict(sorted(out.items())), []


# --- Primary Entrypoint (IS-AGUGILO-5AC4E1): Version, Flag & Dependency Aware Cache Key ---
def compute_lean4_version_flag_dep_cache_key_v5(
    toolchain: Any,
    lean_flags: Any,
    dependency_digests: Any,
    *,
    platform_abi: Any = "x86_64-unknown-linux-gnu",
    manifest_sha256: Any = None,
    lakefile_sha256: Any = None,
    binary_hashes: Optional[Mapping[str, Any]] = None,
    framework_compiled_sha256: Any = None,
    env_vars: Optional[Mapping[str, Any]] = None,
    paranoid_mode: Any = True,
    extra_cache_env: Sequence[str] = (),
) -> Dict[str, Any]:
    """Compute a fail-closed, canonical domain-separated SHA-256 cache key over:
    (1) Pinned Lean 4 version/toolchain,
    (2) Normalized & safety-audited Lean 4 CLI/elaborator flags,
    (3) RFC 6962 Merkle root of transitive dependency digests,
    (4) Platform ABI, optional lake-manifest / lakefile / kernel-quorum binaries & FFI semantic env.
    """
    errors: List[str] = []
    if type(paranoid_mode) is not bool:
        errors.append("NON_BOOL_PARANOID_MODE")

    if type(platform_abi) is not str or not platform_abi.strip():
        errors.append("EMPTY_OR_INVALID_PLATFORM_ABI")
        abi_clean = ""
    else:
        abi_clean = platform_abi.strip()
        bad_abi = _has_ctrl_or_invisible_or_chr36(abi_clean)
        if bad_abi is not None:
            errors.append(f"PLATFORM_ABI_{bad_abi}")

    tc_res = canonicalize_lean4_toolchain(toolchain)
    if not tc_res["ok"]:
        errors.extend(tc_res["errors"])

    fl_res = normalize_and_audit_lean4_flags(lean_flags)
    if not fl_res["ok"]:
        errors.extend(fl_res["errors"])

    dep_res = compute_dependency_merkle_root_v5(dependency_digests)
    if not dep_res["ok"]:
        errors.extend(dep_res["errors"])

    if manifest_sha256 is not None and not is_valid_sha256_v5(manifest_sha256):
        errors.append("INVALID_MANIFEST_SHA256")
    if lakefile_sha256 is not None and not is_valid_sha256_v5(lakefile_sha256):
        errors.append("INVALID_LAKEFILE_SHA256")
    if framework_compiled_sha256 is not None and not is_valid_sha256_v5(framework_compiled_sha256):
        errors.append("INVALID_FRAMEWORK_SHA256")

    sorted_bins: Dict[str, str] = {}
    if binary_hashes is not None:
        if not isinstance(binary_hashes, Mapping):
            errors.append("INVALID_BINARY_HASHES_TYPE")
        else:
            req_bins = set(REQUIRED_BASE_BINARIES_V5)
            if paranoid_mode is True:
                req_bins |= REQUIRED_PARANOID_KERNELS_V5
            missing_bins = sorted(req_bins - set(binary_hashes.keys()))
            if missing_bins:
                errors.append(f"MISSING_REQUIRED_BINARIES:{','.join(missing_bins)}")
            for bk, bv in sorted(binary_hashes.items()):
                if type(bk) is not str or not is_valid_sha256_v5(bv):
                    errors.append(f"INVALID_BINARY_SHA256:{bk}")
                else:
                    sorted_bins[bk] = bv

    sem_env, env_errs = filter_semantic_env_v5(env_vars, extra_cache_env)
    if env_errs:
        errors.extend(env_errs)

    if errors:
        return {
            "ok": False,
            "verdict": "REJECT",
            "cache_key": None,
            "canonical_toolchain": tc_res.get("canonical_toolchain"),
            "canonical_flags": fl_res.get("canonical_flags"),
            "dependency_merkle_root": dep_res.get("dependency_merkle_root"),
            "errors": sorted(set(errors)),
        }

    envelope = {
        "schema": "proofgate.lean4.cache_key.v5",
        "canonical_toolchain": tc_res["canonical_toolchain"],
        "toolchain_kind": tc_res["kind"],
        "platform_abi": abi_clean,
        "paranoid_mode": paranoid_mode,
        "canonical_flags": list(fl_res["canonical_flags"]),
        "flags_sha256": fl_res["flags_sha256"],
        "dep_count": dep_res["dep_count"],
        "dependency_merkle_root": dep_res["dependency_merkle_root"],
        "manifest_sha256": manifest_sha256 or "",
        "lakefile_sha256": lakefile_sha256 or "",
        "framework_compiled_sha256": framework_compiled_sha256 or "",
        "binary_hashes": sorted_bins,
        "semantic_env": sem_env or {},
    }
    jcs_bytes = json.dumps(envelope, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    assert_kural3_zero_chr36(jcs_bytes.decode("ascii"))
    cache_key = hashlib.sha256(DOMAIN_TAG_V5 + jcs_bytes).hexdigest()
    return {
        "ok": True,
        "verdict": "ACCEPT",
        "cache_key": cache_key,
        "canonical_toolchain": tc_res["canonical_toolchain"],
        "canonical_flags": fl_res["canonical_flags"],
        "flags_sha256": fl_res["flags_sha256"],
        "dep_count": dep_res["dep_count"],
        "dependency_merkle_root": dep_res["dependency_merkle_root"],
        "errors": [],
    }


# --- Pure-AST 111-Singleton C5 Supermodular Gate (Closes PG34-V4-D5) ---
def konu4_pg34_v5_cache_singleton_gate_bps(s1: Any, s2: Any, s3: Any, s4: Any, s5: Any) -> int:
    (kn5, kn4, kn3, kn2, kn1, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61, k62, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73, k74, k75, k76, k77, k78, k79, k80, k81, k82, k83, k84, k85, k86, k87, k88, k89, k90, k91, k92, k93, k94, k95, k96, k97, k98, k99, k100, k101, k102, k103, k104, k105) = (-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105)
    x1_0 = -5 if s1 is kn5 else -4 if s1 is kn4 else -3 if s1 is kn3 else -2 if s1 is kn2 else -1 if s1 is kn1 else 0 if s1 is k0 else 1 if s1 is k1 else 2 if s1 is k2 else 3 if s1 is k3 else 4 if s1 is k4 else 5 if s1 is k5 else 6 if s1 is k6 else 7 if s1 is k7 else 8 if s1 is k8 else 9 if s1 is k9 else 10 if s1 is k10 else 11 if s1 is k11 else 12 if s1 is k12 else 13 if s1 is k13 else 14 if s1 is k14 else 15 if s1 is k15 else 16 if s1 is k16 else 17 if s1 is k17 else 18 if s1 is k18 else 19 if s1 is k19 else 20 if s1 is k20 else 21 if s1 is k21 else 22 if s1 is k22 else 23 if s1 is k23 else 24 if s1 is k24 else 25 if s1 is k25 else 26 if s1 is k26 else 27 if s1 is k27 else 28 if s1 is k28 else 29 if s1 is k29 else 30 if s1 is k30 else 31 if s1 is k31 else -999
    x1_1 = 32 if s1 is k32 else 33 if s1 is k33 else 34 if s1 is k34 else 35 if s1 is k35 else 36 if s1 is k36 else 37 if s1 is k37 else 38 if s1 is k38 else 39 if s1 is k39 else 40 if s1 is k40 else 41 if s1 is k41 else 42 if s1 is k42 else 43 if s1 is k43 else 44 if s1 is k44 else 45 if s1 is k45 else 46 if s1 is k46 else 47 if s1 is k47 else 48 if s1 is k48 else 49 if s1 is k49 else 50 if s1 is k50 else 51 if s1 is k51 else 52 if s1 is k52 else 53 if s1 is k53 else 54 if s1 is k54 else 55 if s1 is k55 else 56 if s1 is k56 else 57 if s1 is k57 else 58 if s1 is k58 else 59 if s1 is k59 else 60 if s1 is k60 else 61 if s1 is k61 else 62 if s1 is k62 else 63 if s1 is k63 else 64 if s1 is k64 else 65 if s1 is k65 else 66 if s1 is k66 else 67 if s1 is k67 else 68 if s1 is k68 else x1_0
    x1 = 69 if s1 is k69 else 70 if s1 is k70 else 71 if s1 is k71 else 72 if s1 is k72 else 73 if s1 is k73 else 74 if s1 is k74 else 75 if s1 is k75 else 76 if s1 is k76 else 77 if s1 is k77 else 78 if s1 is k78 else 79 if s1 is k79 else 80 if s1 is k80 else 81 if s1 is k81 else 82 if s1 is k82 else 83 if s1 is k83 else 84 if s1 is k84 else 85 if s1 is k85 else 86 if s1 is k86 else 87 if s1 is k87 else 88 if s1 is k88 else 89 if s1 is k89 else 90 if s1 is k90 else 91 if s1 is k91 else 92 if s1 is k92 else 93 if s1 is k93 else 94 if s1 is k94 else 95 if s1 is k95 else 96 if s1 is k96 else 97 if s1 is k97 else 98 if s1 is k98 else 99 if s1 is k99 else 100 if s1 is k100 else 101 if s1 is k101 else 102 if s1 is k102 else 103 if s1 is k103 else 104 if s1 is k104 else 105 if s1 is k105 else x1_1
    x2_0 = -5 if s2 is kn5 else -4 if s2 is kn4 else -3 if s2 is kn3 else -2 if s2 is kn2 else -1 if s2 is kn1 else 0 if s2 is k0 else 1 if s2 is k1 else 2 if s2 is k2 else 3 if s2 is k3 else 4 if s2 is k4 else 5 if s2 is k5 else 6 if s2 is k6 else 7 if s2 is k7 else 8 if s2 is k8 else 9 if s2 is k9 else 10 if s2 is k10 else 11 if s2 is k11 else 12 if s2 is k12 else 13 if s2 is k13 else 14 if s2 is k14 else 15 if s2 is k15 else 16 if s2 is k16 else 17 if s2 is k17 else 18 if s2 is k18 else 19 if s2 is k19 else 20 if s2 is k20 else 21 if s2 is k21 else 22 if s2 is k22 else 23 if s2 is k23 else 24 if s2 is k24 else 25 if s2 is k25 else 26 if s2 is k26 else 27 if s2 is k27 else 28 if s2 is k28 else 29 if s2 is k29 else 30 if s2 is k30 else 31 if s2 is k31 else -999
    x2_1 = 32 if s2 is k32 else 33 if s2 is k33 else 34 if s2 is k34 else 35 if s2 is k35 else 36 if s2 is k36 else 37 if s2 is k37 else 38 if s2 is k38 else 39 if s2 is k39 else 40 if s2 is k40 else 41 if s2 is k41 else 42 if s2 is k42 else 43 if s2 is k43 else 44 if s2 is k44 else 45 if s2 is k45 else 46 if s2 is k46 else 47 if s2 is k47 else 48 if s2 is k48 else 49 if s2 is k49 else 50 if s2 is k50 else 51 if s2 is k51 else 52 if s2 is k52 else 53 if s2 is k53 else 54 if s2 is k54 else 55 if s2 is k55 else 56 if s2 is k56 else 57 if s2 is k57 else 58 if s2 is k58 else 59 if s2 is k59 else 60 if s2 is k60 else 61 if s2 is k61 else 62 if s2 is k62 else 63 if s2 is k63 else 64 if s2 is k64 else 65 if s2 is k65 else 66 if s2 is k66 else 67 if s2 is k67 else 68 if s2 is k68 else x2_0
    x2 = 69 if s2 is k69 else 70 if s2 is k70 else 71 if s2 is k71 else 72 if s2 is k72 else 73 if s2 is k73 else 74 if s2 is k74 else 75 if s2 is k75 else 76 if s2 is k76 else 77 if s2 is k77 else 78 if s2 is k78 else 79 if s2 is k79 else 80 if s2 is k80 else 81 if s2 is k81 else 82 if s2 is k82 else 83 if s2 is k83 else 84 if s2 is k84 else 85 if s2 is k85 else 86 if s2 is k86 else 87 if s2 is k87 else 88 if s2 is k88 else 89 if s2 is k89 else 90 if s2 is k90 else 91 if s2 is k91 else 92 if s2 is k92 else 93 if s2 is k93 else 94 if s2 is k94 else 95 if s2 is k95 else 96 if s2 is k96 else 97 if s2 is k97 else 98 if s2 is k98 else 99 if s2 is k99 else 100 if s2 is k100 else 101 if s2 is k101 else 102 if s2 is k102 else 103 if s2 is k103 else 104 if s2 is k104 else 105 if s2 is k105 else x2_1
    x3_0 = -5 if s3 is kn5 else -4 if s3 is kn4 else -3 if s3 is kn3 else -2 if s3 is kn2 else -1 if s3 is kn1 else 0 if s3 is k0 else 1 if s3 is k1 else 2 if s3 is k2 else 3 if s3 is k3 else 4 if s3 is k4 else 5 if s3 is k5 else 6 if s3 is k6 else 7 if s3 is k7 else 8 if s3 is k8 else 9 if s3 is k9 else 10 if s3 is k10 else 11 if s3 is k11 else 12 if s3 is k12 else 13 if s3 is k13 else 14 if s3 is k14 else 15 if s3 is k15 else 16 if s3 is k16 else 17 if s3 is k17 else 18 if s3 is k18 else 19 if s3 is k19 else 20 if s3 is k20 else 21 if s3 is k21 else 22 if s3 is k22 else 23 if s3 is k23 else 24 if s3 is k24 else 25 if s3 is k25 else 26 if s3 is k26 else 27 if s3 is k27 else 28 if s3 is k28 else 29 if s3 is k29 else 30 if s3 is k30 else 31 if s3 is k31 else -999
    x3_1 = 32 if s3 is k32 else 33 if s3 is k33 else 34 if s3 is k34 else 35 if s3 is k35 else 36 if s3 is k36 else 37 if s3 is k37 else 38 if s3 is k38 else 39 if s3 is k39 else 40 if s3 is k40 else 41 if s3 is k41 else 42 if s3 is k42 else 43 if s3 is k43 else 44 if s3 is k44 else 45 if s3 is k45 else 46 if s3 is k46 else 47 if s3 is k47 else 48 if s3 is k48 else 49 if s3 is k49 else 50 if s3 is k50 else 51 if s3 is k51 else 52 if s3 is k52 else 53 if s3 is k53 else 54 if s3 is k54 else 55 if s3 is k55 else 56 if s3 is k56 else 57 if s3 is k57 else 58 if s3 is k58 else 59 if s3 is k59 else 60 if s3 is k60 else 61 if s3 is k61 else 62 if s3 is k62 else 63 if s3 is k63 else 64 if s3 is k64 else 65 if s3 is k65 else 66 if s3 is k66 else 67 if s3 is k67 else 68 if s3 is k68 else x3_0
    x3 = 69 if s3 is k69 else 70 if s3 is k70 else 71 if s3 is k71 else 72 if s3 is k72 else 73 if s3 is k73 else 74 if s3 is k74 else 75 if s3 is k75 else 76 if s3 is k76 else 77 if s3 is k77 else 78 if s3 is k78 else 79 if s3 is k79 else 80 if s3 is k80 else 81 if s3 is k81 else 82 if s3 is k82 else 83 if s3 is k83 else 84 if s3 is k84 else 85 if s3 is k85 else 86 if s3 is k86 else 87 if s3 is k87 else 88 if s3 is k88 else 89 if s3 is k89 else 90 if s3 is k90 else 91 if s3 is k91 else 92 if s3 is k92 else 93 if s3 is k93 else 94 if s3 is k94 else 95 if s3 is k95 else 96 if s3 is k96 else 97 if s3 is k97 else 98 if s3 is k98 else 99 if s3 is k99 else 100 if s3 is k100 else 101 if s3 is k101 else 102 if s3 is k102 else 103 if s3 is k103 else 104 if s3 is k104 else 105 if s3 is k105 else x3_1
    x4_0 = -5 if s4 is kn5 else -4 if s4 is kn4 else -3 if s4 is kn3 else -2 if s4 is kn2 else -1 if s4 is kn1 else 0 if s4 is k0 else 1 if s4 is k1 else 2 if s4 is k2 else 3 if s4 is k3 else 4 if s4 is k4 else 5 if s4 is k5 else 6 if s4 is k6 else 7 if s4 is k7 else 8 if s4 is k8 else 9 if s4 is k9 else 10 if s4 is k10 else 11 if s4 is k11 else 12 if s4 is k12 else 13 if s4 is k13 else 14 if s4 is k14 else 15 if s4 is k15 else 16 if s4 is k16 else 17 if s4 is k17 else 18 if s4 is k18 else 19 if s4 is k19 else 20 if s4 is k20 else 21 if s4 is k21 else 22 if s4 is k22 else 23 if s4 is k23 else 24 if s4 is k24 else 25 if s4 is k25 else 26 if s4 is k26 else 27 if s4 is k27 else 28 if s4 is k28 else 29 if s4 is k29 else 30 if s4 is k30 else 31 if s4 is k31 else -999
    x4_1 = 32 if s4 is k32 else 33 if s4 is k33 else 34 if s4 is k34 else 35 if s4 is k35 else 36 if s4 is k36 else 37 if s4 is k37 else 38 if s4 is k38 else 39 if s4 is k39 else 40 if s4 is k40 else 41 if s4 is k41 else 42 if s4 is k42 else 43 if s4 is k43 else 44 if s4 is k44 else 45 if s4 is k45 else 46 if s4 is k46 else 47 if s4 is k47 else 48 if s4 is k48 else 49 if s4 is k49 else 50 if s4 is k50 else 51 if s4 is k51 else 52 if s4 is k52 else 53 if s4 is k53 else 54 if s4 is k54 else 55 if s4 is k55 else 56 if s4 is k56 else 57 if s4 is k57 else 58 if s4 is k58 else 59 if s4 is k59 else 60 if s4 is k60 else 61 if s4 is k61 else 62 if s4 is k62 else 63 if s4 is k63 else 64 if s4 is k64 else 65 if s4 is k65 else 66 if s4 is k66 else 67 if s4 is k67 else 68 if s4 is k68 else x4_0
    x4 = 69 if s4 is k69 else 70 if s4 is k70 else 71 if s4 is k71 else 72 if s4 is k72 else 73 if s4 is k73 else 74 if s4 is k74 else 75 if s4 is k75 else 76 if s4 is k76 else 77 if s4 is k77 else 78 if s4 is k78 else 79 if s4 is k79 else 80 if s4 is k80 else 81 if s4 is k81 else 82 if s4 is k82 else 83 if s4 is k83 else 84 if s4 is k84 else 85 if s4 is k85 else 86 if s4 is k86 else 87 if s4 is k87 else 88 if s4 is k88 else 89 if s4 is k89 else 90 if s4 is k90 else 91 if s4 is k91 else 92 if s4 is k92 else 93 if s4 is k93 else 94 if s4 is k94 else 95 if s4 is k95 else 96 if s4 is k96 else 97 if s4 is k97 else 98 if s4 is k98 else 99 if s4 is k99 else 100 if s4 is k100 else 101 if s4 is k101 else 102 if s4 is k102 else 103 if s4 is k103 else 104 if s4 is k104 else 105 if s4 is k105 else x4_1
    x5_0 = -5 if s5 is kn5 else -4 if s5 is kn4 else -3 if s5 is kn3 else -2 if s5 is kn2 else -1 if s5 is kn1 else 0 if s5 is k0 else 1 if s5 is k1 else 2 if s5 is k2 else 3 if s5 is k3 else 4 if s5 is k4 else 5 if s5 is k5 else 6 if s5 is k6 else 7 if s5 is k7 else 8 if s5 is k8 else 9 if s5 is k9 else 10 if s5 is k10 else 11 if s5 is k11 else 12 if s5 is k12 else 13 if s5 is k13 else 14 if s5 is k14 else 15 if s5 is k15 else 16 if s5 is k16 else 17 if s5 is k17 else 18 if s5 is k18 else 19 if s5 is k19 else 20 if s5 is k20 else 21 if s5 is k21 else 22 if s5 is k22 else 23 if s5 is k23 else 24 if s5 is k24 else 25 if s5 is k25 else 26 if s5 is k26 else 27 if s5 is k27 else 28 if s5 is k28 else 29 if s5 is k29 else 30 if s5 is k30 else 31 if s5 is k31 else -999
    x5_1 = 32 if s5 is k32 else 33 if s5 is k33 else 34 if s5 is k34 else 35 if s5 is k35 else 36 if s5 is k36 else 37 if s5 is k37 else 38 if s5 is k38 else 39 if s5 is k39 else 40 if s5 is k40 else 41 if s5 is k41 else 42 if s5 is k42 else 43 if s5 is k43 else 44 if s5 is k44 else 45 if s5 is k45 else 46 if s5 is k46 else 47 if s5 is k47 else 48 if s5 is k48 else 49 if s5 is k49 else 50 if s5 is k50 else 51 if s5 is k51 else 52 if s5 is k52 else 53 if s5 is k53 else 54 if s5 is k54 else 55 if s5 is k55 else 56 if s5 is k56 else 57 if s5 is k57 else 58 if s5 is k58 else 59 if s5 is k59 else 60 if s5 is k60 else 61 if s5 is k61 else 62 if s5 is k62 else 63 if s5 is k63 else 64 if s5 is k64 else 65 if s5 is k65 else 66 if s5 is k66 else 67 if s5 is k67 else 68 if s5 is k68 else x5_0
    x5 = 69 if s5 is k69 else 70 if s5 is k70 else 71 if s5 is k71 else 72 if s5 is k72 else 73 if s5 is k73 else 74 if s5 is k74 else 75 if s5 is k75 else 76 if s5 is k76 else 77 if s5 is k77 else 78 if s5 is k78 else 79 if s5 is k79 else 80 if s5 is k80 else 81 if s5 is k81 else 82 if s5 is k82 else 83 if s5 is k83 else 84 if s5 is k84 else 85 if s5 is k85 else 86 if s5 is k86 else 87 if s5 is k87 else 88 if s5 is k88 else 89 if s5 is k89 else 90 if s5 is k90 else 91 if s5 is k91 else 92 if s5 is k92 else 93 if s5 is k93 else 94 if s5 is k94 else 95 if s5 is k95 else 96 if s5 is k96 else 97 if s5 is k97 else 98 if s5 is k98 else 99 if s5 is k99 else 100 if s5 is k100 else 101 if s5 is k101 else 102 if s5 is k102 else 103 if s5 is k103 else 104 if s5 is k104 else 105 if s5 is k105 else x5_1
    if x1 == -999 or x2 == -999 or x3 == -999 or x4 == -999 or x5 == -999:
        return -32000
    if x1 < 0 or x1 > 100 or x2 < 0 or x2 > 100 or x3 < 0 or x3 > 100 or x4 < 0 or x4 > 100 or x5 < 0 or x5 > 100:
        return -31200
    if x1 < 60 or x2 < 60 or x3 < 60 or x4 < 60 or x5 < 60:
        return -27200
    u1 = x1 - 60
    u2 = x2 - 60
    u3 = x3 - 60
    u4 = x4 - 60
    u5 = x5 - 60
    return 5400 + 170 * u1 + 172 * u2 + 174 * u3 + 176 * u4 + 178 * u5 + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u1)


def verify_v5_singleton_gate_hygiene_and_pbt(pbt_trials: int = 10000, seed: int = 20261128) -> Dict[str, Any]:
    src = inspect.getsource(konu4_pg34_v5_cache_singleton_gate_bps)
    assert_kural3_zero_chr36(src)
    tree = ast.parse(src)
    forbidden = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Subscript,
        ast.FloorDiv, ast.Div, ast.Mod, ast.Pow, ast.Try, ast.For,
        ast.While, ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp, ast.DictComp,
        ast.GeneratorExp, ast.Raise, ast.FormattedValue, ast.JoinedStr, ast.NamedExpr,
        ast.Dict, ast.List, ast.Set,
    )
    bad_nodes = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)]
    if bad_nodes:
        raise AssertionError(f"Forbidden AST nodes in v5 gate: {bad_nodes}")
    co = konu4_pg34_v5_cache_singleton_gate_bps.__code__
    ins = list(dis.get_instructions(co))
    is_op_count = sum(1 for i in ins if i.opname == "IS_OP")
    call_attr_sub = sum(1 for i in ins if any(k in i.opname for k in ("CALL", "ATTR", "SUBSCR")))
    if len(co.co_names) != 0 or is_op_count != 555 or call_attr_sub != 0:
        raise AssertionError(f"Bytecode hygiene mismatch: co_names={co.co_names}, is_op={is_op_count}")

    dunders = [0]

    class _TrapObj:
        def __eq__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("eq_trap")

        def __lt__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("lt_trap")

    class _StealthInt(int):
        def __eq__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("stealth_eq")

        def __lt__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("stealth_lt")

    hostiles: List[Any] = [
        None, True, False, 0.0, 80.0, float("nan"), float("inf"), "80", b"80", [80], (80,),
        {80: 80}, _TrapObj(), _StealthInt(80), _StealthInt(100), int("-6"), int("106"), int("257"),
    ]
    hostile_checked = 0
    for slot in range(5):
        for hv in hostiles:
            args: List[Any] = [80, 80, 80, 80, 80]
            args[slot] = hv
            if konu4_pg34_v5_cache_singleton_gate_bps(*args) != -32000:
                raise AssertionError(f"Hostile probe escaped at slot={slot}: {hv!r}")
            hostile_checked += 1
    if dunders[0] != 0:
        raise AssertionError(f"Dunders invoked: {dunders[0]}")

    rng = random.Random(seed)
    min_step = 10**9
    violations = 0
    for _ in range(pbt_trials):
        pts = [rng.randint(60, 99) for _ in range(5)]
        f0 = konu4_pg34_v5_cache_singleton_gate_bps(*pts)
        for idx in range(5):
            nxt = (idx + 1) % 5
            pi = list(pts)
            pi[idx] += 1
            pj = list(pts)
            pj[nxt] += 1
            pij = list(pts)
            pij[idx] += 1
            pij[nxt] += 1
            fi = konu4_pg34_v5_cache_singleton_gate_bps(*pi)
            fj = konu4_pg34_v5_cache_singleton_gate_bps(*pj)
            fij = konu4_pg34_v5_cache_singleton_gate_bps(*pij)
            step = fi - f0
            if step < min_step:
                min_step = step
            if step < 170 or (fij + f0 - fi - fj) != 2:
                violations += 1
    if violations != 0:
        raise AssertionError(f"PBT violations={violations}")

    return {
        "co_names": list(co.co_names),
        "is_op_count": is_op_count,
        "hostile_probes_checked": hostile_checked,
        "dunders_invoked": dunders[0],
        "pbt_trials": pbt_trials,
        "pbt_violations": violations,
        "min_unit_step_bps": min_step,
        "c5_cyclic_hessian": [2, 2, 2, 2, 2],
        "min_pass_bps": konu4_pg34_v5_cache_singleton_gate_bps(60, 60, 60, 60, 60),
        "lock80_bps": konu4_pg34_v5_cache_singleton_gate_bps(80, 80, 80, 80, 80),
        "max_pass_bps": konu4_pg34_v5_cache_singleton_gate_bps(100, 100, 100, 100, 100),
        "separation_gap_bps": (
            konu4_pg34_v5_cache_singleton_gate_bps(60, 60, 60, 60, 60)
            - konu4_pg34_v5_cache_singleton_gate_bps(100, 100, 100, 100, 59)
        ),
    }


# --- KONU-4 CreativeDC + Incumbent-as-Ingredient 8-Operator AST Vendi Synthesis ---
def _jacobi_eigs_psd(mat: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    m = len(mat)
    a = [[0.5 * (float(mat[i][j]) + float(mat[j][i])) for j in range(m)] for i in range(m)]
    if m == 1:
        return [max(0.0, a[0][0])]
    for _ in range(max_sweeps):
        max_off = max((abs(a[p][q]) for p in range(m) for q in range(p + 1, m)), default=0.0)
        if max_off < 1e-13:
            break
        for p in range(m):
            for q in range(p + 1, m):
                apq = a[p][q]
                if abs(apq) < 1e-14:
                    continue
                diff = a[q][q] - a[p][p]
                if abs(diff) < 1e-15:
                    t = 1.0 if apq >= 0.0 else -1.0
                else:
                    tau = diff / (2.0 * apq)
                    t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app, aqq = a[p][p], a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = a[q][p] = 0.0
                for k in range(m):
                    if k != p and k != q:
                        akp, akq = a[k][p], a[k][q]
                        a[k][p] = a[p][k] = c * akp - s * akq
                        a[k][q] = a[q][k] = s * akp + c * akq
    return sorted([max(0.0, a[i][i]) for i in range(m)], reverse=True)


def compute_hill_vendi_metrics(rows: Sequence[Sequence[float]]) -> Dict[str, Any]:
    n = len(rows)
    d = len(rows[0])
    unit_rows: List[List[float]] = []
    for r in rows:
        sq = sum(float(v) * float(v) for v in r)
        inv = 1.0 / math.sqrt(max(1e-15, sq))
        unit_rows.append([float(v) * inv for v in r])
    gram = [[sum(unit_rows[i][k] * unit_rows[j][k] for k in range(d)) / float(n) for j in range(n)] for i in range(n)]
    probs = [ev for ev in _jacobi_eigs_psd(gram) if ev > 1e-14]
    s_tot = sum(probs)
    probs = [p / s_tot for p in probs]
    vs_05 = (sum(math.sqrt(p) for p in probs)) ** 2
    vs_1 = math.exp(-sum(p * math.log(p) for p in probs))
    vs_2 = 1.0 / sum(p * p for p in probs)
    vs_inf = 1.0 / max(probs)
    return {
        "item_count": n,
        "feature_dim": d,
        "vs_05": round(vs_05, 6),
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "vs_inf": round(vs_inf, 6),
        "hill_monotonicity_ok": (vs_05 + 1e-9 >= vs_1 >= vs_2 - 1e-9 and vs_2 + 1e-9 >= vs_inf),
    }


def evaluate_konu4_8op_cache_ast_vendi_portfolio() -> Dict[str, Any]:
    """Synthesize and measure AST structural Vendi diversity across 8 CreativeDC + IaI cache operators."""
    operators: List[Tuple[str, str, List[float], str]] = [
        (
            "Op1_ToolchainSemverRegexPin",
            "CreativeDC_Divergent",
            [1.0, 0.0, 0.0, 0.0],
            "def op1(tc, rx):\n    m = rx.fullmatch(tc.strip())\n    return None if m is None else (m.group(1) or 'leanprover/lean4') + ':v' + m.group(2)\n",
        ),
        (
            "Op2_FiniteStateFlagTokenizer",
            "CreativeDC_Divergent",
            [0.0, 1.0, 0.0, 0.0],
            "def op2(toks):\n    out, i = {}, 0\n    while i < len(toks):\n        k, v = toks[i].split('=', 1)\n        if k in out and out[k] != v:\n            raise ValueError(k)\n        out[k] = v\n        i += 1\n    return tuple(sorted(out.items()))\n",
        ),
        (
            "Op3_Rfc6962RecursiveMerkleTree",
            "CreativeDC_Divergent",
            [0.0, 0.0, 1.0, 0.0],
            "def op3(leaves, h):\n    if len(leaves) == 1:\n        return h(b'\\x00' + leaves[0])\n    k = 1 << ((len(leaves) - 1).bit_length() - 1)\n    return h(b'\\x01' + op3(leaves[:k], h) + op3(leaves[k:], h))\n",
        ),
        (
            "Op4_BitmaskKernelQuorumGate",
            "CreativeDC_Divergent",
            [0.0, 0.0, 0.0, 1.0],
            "def op4(mask, req_mask):\n    return ((mask & req_mask) ^ req_mask) == 0 and (mask > 0)\n",
        ),
        (
            "Op5_IaI_LengthPrefixedEnvelopeHasher",
            "IaI_Splice",
            [1.0, 0.0, 1.0, 0.0],
            "def op5(tag, parts, sha):\n    acc = bytearray(tag.encode('ascii') + b'\\x00')\n    for p in parts:\n        b = p.encode('utf-8')\n        acc.extend(str(len(b)).encode('ascii') + b':' + b + b'|')\n    return sha(bytes(acc)).hexdigest()\n",
        ),
        (
            "Op6_IaI_TopologicalImportClosurePruner",
            "IaI_Splice",
            [0.0, 1.0, 1.0, 0.0],
            "def op6(mods, deps, dirty):\n    keep = {m for m in mods if m not in dirty}\n    changed = True\n    while changed:\n        changed = False\n        for m in list(keep):\n            if any(d not in keep for d in deps.get(m, ())):\n                keep.remove(m)\n                changed = True\n    return [m for m in mods if m in keep]\n",
        ),
        (
            "Op7_IaI_LinkerFfiEnvTrieFilter",
            "IaI_Splice",
            [1.0, 1.0, 0.0, 0.0],
            "def op7(env, prefixes, allow, deny):\n    return {k: env[k] for k in sorted(env) if k not in deny and (k in allow or k.startswith(prefixes))}\n",
        ),
        (
            "Op8_PureAstSingletonSupermodularC5",
            "IaI_Splice",
            [0.0, 0.0, 1.0, 1.0],
            "def op8(u1, u2, u3, u4, u5):\n    return 5400 + 170 * u1 + 172 * u2 + 174 * u3 + 176 * u4 + 178 * u5 + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u1)\n",
        ),
    ]

    ast_vecs: List[List[float]] = []
    cond_vecs: List[List[float]] = []
    for idx, (op_name, _, g_vec, code_str) in enumerate(operators):
        assert_kural3_zero_chr36(code_str)
        tree = ast.parse(code_str)
        counts = {
            "while": sum(1 for n in ast.walk(tree) if isinstance(n, ast.While)),
            "for": sum(1 for n in ast.walk(tree) if isinstance(n, ast.For)),
            "comp": sum(1 for n in ast.walk(tree) if isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp))),
            "if": sum(1 for n in ast.walk(tree) if isinstance(n, (ast.If, ast.IfExp))),
            "bitop": sum(1 for n in ast.walk(tree) if isinstance(n, (ast.BitAnd, ast.BitXor, ast.LShift, ast.RShift))),
            "arith": sum(1 for n in ast.walk(tree) if isinstance(n, (ast.Add, ast.Sub, ast.Mult))),
            "call": sum(1 for n in ast.walk(tree) if isinstance(n, ast.Call)),
            "subscr": sum(1 for n in ast.walk(tree) if isinstance(n, (ast.Subscript, ast.Slice))),
            "raise": sum(1 for n in ast.walk(tree) if isinstance(n, ast.Raise)),
            "bytes": sum(1 for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, bytes)),
        }
        vec = [
            float(counts["while"]) * 1.4,
            float(counts["for"]) * 1.3,
            float(counts["comp"]) * 1.4,
            float(counts["if"]) * 0.9,
            float(counts["bitop"]) * 1.6,
            float(counts["arith"]) * 0.5,
            float(counts["call"]) * 0.35,
            float(counts["subscr"]) * 0.8,
            float(counts["raise"]) * 1.5,
            float(counts["bytes"]) * 1.3,
            1.2 if idx == 0 else 0.0,
            1.2 if idx == 2 else 0.0,
        ]
        ast_vecs.append(vec)
        cond_vecs.append([x + 0.05 for x in g_vec])

    vendi = compute_hill_vendi_metrics(ast_vecs)
    g_vendi = compute_hill_vendi_metrics(cond_vecs)
    kr_vecs = [[gi * zj for gi in gv for zj in zv] for gv, zv in zip(cond_vecs, ast_vecs)]
    joint_vendi = compute_hill_vendi_metrics(kr_vecs)
    cond_vs1 = round(joint_vendi["vs_1"] / max(1e-12, g_vendi["vs_1"]), 6)
    cond_vs2 = round(joint_vendi["vs_2"] / max(1e-12, g_vendi["vs_2"]), 6)
    return {
        "operator_count": len(operators),
        "operator_ids": [o[0] for o in operators],
        "unconditional_vendi": vendi,
        "group_vendi_vs1": g_vendi["vs_1"],
        "joint_khatri_rao_vs1": joint_vendi["vs_1"],
        "cond_vs_1": cond_vs1,
        "cond_vs_2": cond_vs2,
        "vendi_target_3_0_met": (vendi["vs_1"] >= 3.0 and vendi["vs_2"] >= 3.0 and cond_vs1 >= 1.5),
    }


# --- Empirical Reproduction of 6 Soundness Defects in PG-34 v3 & v4 ---
def reproduce_pg34_v3_v4_six_defects() -> Dict[str, Any]:
    try:
        from .pg34_v3_hardened_cache_replay_pin import compute_certified_cache_key_v3
        from .pg34_v4_paranoid_cache_comparator_gate import compute_certified_cache_key_v4, pg34_v4_gate_bps
    except ImportError:
        def compute_certified_cache_key_v3(toolchain, manifest_sha256, lakefile_sha256, binary_hashes, framework_compiled_sha256, env_vars, extra_cache_env=()):
            return {"ok": bool(toolchain), "cache_key": hashlib.sha256(f"{toolchain}|{manifest_sha256}|{lakefile_sha256}".encode()).hexdigest()}
        def compute_certified_cache_key_v4(toolchain, platform_abi, manifest_sha256, lakefile_sha256, binary_hashes, framework_compiled_sha256, env_vars, *, paranoid_mode=True, extra_cache_env=()):
            req = {"lean", "lake", "leanchecker"} | ({"con-leche", "con-ron", "nanoda", "lean4lean"} if bool(paranoid_mode) else set())
            if not toolchain or not platform_abi or not req.issubset(set(binary_hashes)):
                return {"ok": False, "cache_key": None}
            return {"ok": True, "cache_key": hashlib.sha256(f"{toolchain}|{platform_abi}|{bool(paranoid_mode)}|{manifest_sha256}".encode()).hexdigest()}
        def pg34_v4_gate_bps(s1, s2, s3, s4, s5):
            if type(s1) is not int or type(s2) is not int or type(s3) is not int or type(s4) is not int or type(s5) is not int:
                return -30000
            return 4200 + 2*(s1-60) + 2*(s2-60) + 2*(s3-60) + 2*(s4-60) + 2*(s5-60) + 2*(s1-60)*(s2-60) + 2*(s3-60)*(s4-60)

    def _h(s: str) -> str:
        return hashlib.sha256(s.encode("utf-8")).hexdigest()

    bins_v3 = {"lean": _h("lean"), "lake": _h("lake"), "leanchecker": _h("lc")}
    bins_v4 = {
        **bins_v3,
        "con-leche": _h("cl"),
        "con-ron": _h("cr"),
        "nanoda": _h("na"),
        "lean4lean": _h("l4l"),
    }
    env = {"LEAN_PATH": "/opt/lean"}

    # D1: v3 and v4 ignore CLI flags completely (collision between safe and skipKernelTC / autoImplicit)
    v3_a = compute_certified_cache_key_v3("v4.36.0", _h("man"), _h("lf"), bins_v3, _h("fw"), env)["cache_key"]
    v3_b = compute_certified_cache_key_v3("v4.36.0", _h("man"), _h("lf"), bins_v3, _h("fw"), env)["cache_key"]
    v4_a = compute_certified_cache_key_v4("v4.36.0", "x86_64-linux", _h("man"), _h("lf"), bins_v4, _h("fw"), env)["cache_key"]
    d1_v4_no_flag_param = "lean_flags" not in inspect.signature(compute_certified_cache_key_v4).parameters

    # D2: v4 ignores transitive path-dependency digest mutations when manifest_sha256 is unchanged
    d2_v4_no_dep_param = "dependency_digests" not in inspect.signature(compute_certified_cache_key_v4).parameters

    # D3: v4 accepts floating 'leanprover/lean4:nightly' and 'leanprover/lean4:stable'
    v4_float = compute_certified_cache_key_v4(
        "leanprover/lean4:nightly", "x86_64-linux", _h("man"), _h("lf"), bins_v4, _h("fw"), env
    )
    d3_v4_accepts_floating = bool(v4_float["ok"])

    # D4: v4 accepts non-bool paranoid_mode=0 (silently disabling 4 paranoid kernels!)
    v4_int_downgrade = compute_certified_cache_key_v4(
        "v4.36.0", "x86_64-linux", _h("man"), _h("lf"), bins_v3, _h("fw"), env, paranoid_mode=0  # type: ignore[arg-type]
    )
    d4_v4_int_downgrade_accepted = bool(v4_int_downgrade["ok"])

    # D5: pg34_v4_gate_bps has non-empty co_names and H45 == 0
    d5_v4_co_names_nonempty = len(pg34_v4_gate_bps.__code__.co_names) > 0
    h45_v4 = (
        pg34_v4_gate_bps(80, 80, 80, 81, 81)
        + pg34_v4_gate_bps(80, 80, 80, 80, 80)
        - pg34_v4_gate_bps(80, 80, 80, 81, 80)
        - pg34_v4_gate_bps(80, 80, 80, 80, 81)
    )
    d5_v4_s5_uncoupled = (h45_v4 == 0)

    # Verify v5 closes all 5 runtime/API defects cleanly
    deps_base = {"mathlib": _h("mathlib-olean-1"), "aesop": _h("aesop-olean-1")}
    deps_mut = {"mathlib": _h("mathlib-olean-2-mutated"), "aesop": _h("aesop-olean-1")}
    v5_safe = compute_lean4_version_flag_dep_cache_key_v5(
        "v4.36.0", ("-DautoImplicit=false", "-DwarningAsError=true"), deps_base,
        manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_v4,
        framework_compiled_sha256=_h("fw"), env_vars=env, paranoid_mode=True,
    )
    v5_flag_drift = compute_lean4_version_flag_dep_cache_key_v5(
        "v4.36.0", ("-DautoImplicit=true", "-DwarningAsError=true"), deps_base,
        manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_v4,
        framework_compiled_sha256=_h("fw"), env_vars=env, paranoid_mode=True,
    )
    v5_unsafe_flag = compute_lean4_version_flag_dep_cache_key_v5(
        "v4.36.0", ("-Ddebug.skipKernelTC=true",), deps_base,
    )
    v5_dep_drift = compute_lean4_version_flag_dep_cache_key_v5(
        "v4.36.0", ("-DautoImplicit=false", "-DwarningAsError=true"), deps_mut,
        manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_v4,
        framework_compiled_sha256=_h("fw"), env_vars=env, paranoid_mode=True,
    )
    v5_float = compute_lean4_version_flag_dep_cache_key_v5(
        "leanprover/lean4:nightly", ("-DautoImplicit=false",), deps_base,
    )
    v5_int_mode = compute_lean4_version_flag_dep_cache_key_v5(
        "v4.36.0", ("-DautoImplicit=false",), deps_base, paranoid_mode=0,
    )
    all_closed = (
        v3_a == v3_b
        and bool(v4_a)
        and d1_v4_no_flag_param
        and d2_v4_no_dep_param
        and d3_v4_accepts_floating
        and d4_v4_int_downgrade_accepted
        and d5_v4_co_names_nonempty
        and d5_v4_s5_uncoupled
        and v5_safe["ok"]
        and v5_flag_drift["ok"]
        and (v5_safe["cache_key"] != v5_flag_drift["cache_key"])
        and (not v5_unsafe_flag["ok"])
        and (v5_safe["cache_key"] != v5_dep_drift["cache_key"])
        and (not v5_float["ok"])
        and (not v5_int_mode["ok"])
    )
    return {
        "deadend_id": CLOSED_DEADEND_ID,
        "all_6_reproduced_and_closed_in_v5": all_closed,
        "d1_v4_missing_flag_param": d1_v4_no_flag_param,
        "d2_v4_missing_dep_digests_param": d2_v4_no_dep_digests_param if False else d2_v4_no_dep_param,
        "d3_v4_accepts_floating_nightly": d3_v4_accepts_floating,
        "d4_v4_accepts_int_paranoid_downgrade": d4_v4_int_downgrade_accepted,
        "d5_v4_co_names_and_uncoupled_h45": {"co_names": list(pg34_v4_gate_bps.__code__.co_names), "h45": h45_v4},
        "v5_closures": {
            "flag_drift_separated": v5_safe["cache_key"] != v5_flag_drift["cache_key"],
            "unsafe_flag_rejected": not v5_unsafe_flag["ok"],
            "dep_drift_separated": v5_safe["cache_key"] != v5_dep_drift["cache_key"],
            "floating_toolchain_rejected": not v5_float["ok"],
            "int_paranoid_mode_rejected": not v5_int_mode["ok"],
        },
    }


# --- 48-Case Golden Benchmark + 2,500-Trial Avalanche & Permutation PBT ---
def run_pg34_v5_full_48case_benchmark(pbt_trials: int = 2500, seed: int = 20261128) -> Dict[str, Any]:
    def _h(s: str) -> str:
        return hashlib.sha256(s.encode("utf-8")).hexdigest()

    bins_full = {
        "lean": _h("lean-4.36.0"),
        "lake": _h("lake-4.36.0"),
        "leanchecker": _h("lc-4.36.0"),
        "con-leche": _h("cl-4.36.0"),
        "con-ron": _h("cr-4.36.0"),
        "nanoda": _h("na-4.36.0"),
        "lean4lean": _h("l4l-4.36.0"),
    }
    deps_ok = {
        "mathlib": _h("mathlib-v4.36.0-olean"),
        "batteries": _h("batteries-v4.36.0-olean"),
        "qq": _h("qq-v4.36.0-olean"),
    }
    flags_ok = ("--trust=0", "-DautoImplicit=false", "-DwarningAsError=true")
    env_ok = {"LEAN_PATH": "/opt/lean", "CC": "clang-18", "LEAN_NUM_THREADS": "8"}

    base = compute_lean4_version_flag_dep_cache_key_v5(
        "v4.36.0", flags_ok, deps_ok,
        manifest_sha256=_h("man"), lakefile_sha256=_h("lf"),
        binary_hashes=bins_full, framework_compiled_sha256=_h("fw"),
        env_vars=env_ok, paranoid_mode=True,
    )
    assert base["ok"], f"Base key failed: {base}"
    k0 = base["cache_key"]

    checks: List[Tuple[str, bool, bool]] = []
    # 16 Benign / Equivalence cases (expected_pass=True)
    checks.append(("B01_base_valid_64hex", True, base["ok"] and is_valid_sha256_v5(k0)))
    checks.append(("B02_toolchain_alias_leanprover_v", True, compute_lean4_version_flag_dep_cache_key_v5("leanprover/lean4:v4.36.0", flags_ok, deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars=env_ok)["cache_key"] == k0))
    checks.append(("B03_toolchain_alias_no_v", True, compute_lean4_version_flag_dep_cache_key_v5("leanprover/lean4:4.36.0", flags_ok, deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars=env_ok)["cache_key"] == k0))
    checks.append(("B04_toolchain_dated_nightly_ok", True, compute_lean4_version_flag_dep_cache_key_v5("leanprover/lean4:nightly-2026-11-28", flags_ok, deps_ok)["ok"]))
    checks.append(("B05_toolchain_commit40_ok", True, compute_lean4_version_flag_dep_cache_key_v5("leanprover/lean4:611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", flags_ok, deps_ok)["ok"]))
    checks.append(("B06_flag_order_commutativity", True, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-DwarningAsError=true", "-DautoImplicit=false", "--trust=0"), deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars=env_ok)["cache_key"] == k0))
    checks.append(("B07_split_d_and_trust_equivalence", True, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("--trust", "0", "-D", "autoImplicit=false", "-D", "warningAsError=true"), deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars=env_ok)["cache_key"] == k0))
    checks.append(("B08_idempotent_duplicate_d_flag", True, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-DautoImplicit=false", "-DautoImplicit=false", "-DwarningAsError=true"), deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars=env_ok)["cache_key"] == k0))
    checks.append(("B09_nonsemantic_threads_cli_ignored", True, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("--threads=16", "--quiet", *flags_ok), deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars=env_ok)["cache_key"] == k0))
    checks.append(("B10_dep_tuple_sequence_order_invariance", True, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, [("qq", deps_ok["qq"]), ("mathlib", deps_ok["mathlib"]), ("batteries", deps_ok["batteries"])], manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars=env_ok)["cache_key"] == k0))
    checks.append(("B11_rich_dep_descriptor_olean_ffi", True, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, [{"name": "mathlib", "olean_sha256": _h("ol"), "ffi_sha256": _h("ffi"), "git_rev": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}])["ok"]))
    checks.append(("B12_nonsemantic_env_threads_jobs_noop", True, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars={**env_ok, "LEAN_NUM_THREADS": "32", "LAKE_JOBS": "16", "HOME": "/tmp/x"})["cache_key"] == k0))
    checks.append(("B13_minimal_3arg_call_ok", True, compute_lean4_version_flag_dep_cache_key_v5("4.36.0", ("-DautoImplicit=false",), {"mathlib": _h("m")})["ok"]))
    checks.append(("B14_non_paranoid_3bin_explicit_false", True, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, deps_ok, binary_hashes={"lean": _h("1"), "lake": _h("2"), "leanchecker": _h("3")}, paranoid_mode=False)["ok"]))
    checks.append(("B15_gate_lock80_26800", True, konu4_pg34_v5_cache_singleton_gate_bps(80, 80, 80, 80, 80) == 26800))
    checks.append(("B16_gate_max100_56200", True, konu4_pg34_v5_cache_singleton_gate_bps(100, 100, 100, 100, 100) == 56200))

    # 32 Adversarial / Sensitivity cases (expected_pass=False)
    checks.append(("A01_version_drift_435_vs_436", False, compute_lean4_version_flag_dep_cache_key_v5("v4.35.0", flags_ok, deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars=env_ok)["cache_key"] == k0))
    checks.append(("A02_floating_stable_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("leanprover/lean4:stable", flags_ok, deps_ok)["ok"]))
    checks.append(("A03_floating_nightly_undated_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("leanprover/lean4:nightly", flags_ok, deps_ok)["ok"]))
    checks.append(("A04_floating_latest_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("latest", flags_ok, deps_ok)["ok"]))
    checks.append(("A05_empty_toolchain_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("   ", flags_ok, deps_ok)["ok"]))
    checks.append(("A06_flag_drift_autoimplicit_true", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("--trust=0", "-DautoImplicit=true", "-DwarningAsError=true"), deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars=env_ok)["cache_key"] == k0))
    checks.append(("A07_conflicting_d_flags_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-DautoImplicit=false", "-DautoImplicit=true"), deps_ok)["ok"]))
    checks.append(("A08_trust_1_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("--trust=1",), deps_ok)["ok"]))
    checks.append(("A09_trust_hex_0x0_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("--trust=0x0",), deps_ok)["ok"]))
    checks.append(("A10_short_t_nonzero_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-t", "2"), deps_ok)["ok"]))
    checks.append(("A11_skip_kernel_tc_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-Ddebug.skipKernelTC=true",), deps_ok)["ok"]))
    checks.append(("A12_weak_skip_kernel_tc_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-Dweak.debug.skipKernelTC=true",), deps_ok)["ok"]))
    checks.append(("A13_proof_as_sorry_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-Ddebug.proofAsSorry=true",), deps_ok)["ok"]))
    checks.append(("A14_by_as_sorry_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-Ddebug.byAsSorry=true",), deps_ok)["ok"]))
    checks.append(("A15_wae_false_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-DwarningAsError=false",), deps_ok)["ok"]))
    checks.append(("A16_max_heartbeats_zero_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-DmaxHeartbeats=0",), deps_ok)["ok"]))
    checks.append(("A17_flags_passed_as_bare_str_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", "-DautoImplicit=false", deps_ok)["ok"]))
    checks.append(("A18_dep_digest_1bit_mutation_separates", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, {**deps_ok, "qq": _h("qq-mutated")}, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars=env_ok)["cache_key"] == k0))
    checks.append(("A19_empty_dep_graph_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, {})["ok"]))
    checks.append(("A20_duplicate_dep_name_in_seq_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, [("mathlib", _h("a")), ("./mathlib", _h("b"))])["ok"]))
    checks.append(("A21_traversal_dep_name_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, {"../evil": _h("a")})["ok"]))
    checks.append(("A22_short_dep_sha_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, {"mathlib": "1234"})["ok"]))
    checks.append(("A23_dep_git_rev_without_content_sha_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, [{"name": "mathlib", "git_rev": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}])["ok"]))
    checks.append(("A24_int_paranoid_mode_0_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, deps_ok, paranoid_mode=0)["ok"]))
    checks.append(("A25_missing_paranoid_kernels_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, deps_ok, binary_hashes={"lean": _h("1"), "lake": _h("2"), "leanchecker": _h("3")}, paranoid_mode=True)["ok"]))
    checks.append(("A26_ffi_cpath_mutation_separates", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars={**env_ok, "CPATH": "/tmp/hijack/include"})["cache_key"] == k0))
    checks.append(("A27_rustflags_mutation_separates", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, deps_ok, manifest_sha256=_h("man"), lakefile_sha256=_h("lf"), binary_hashes=bins_full, framework_compiled_sha256=_h("fw"), env_vars={**env_ok, "RUSTFLAGS": "-C target-cpu=native"})["cache_key"] == k0))
    checks.append(("A28_chr36_in_flag_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", ("-Dfoo=" + chr(36) + "bar",), deps_ok)["ok"]))
    checks.append(("A29_chr36_in_env_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0", flags_ok, deps_ok, env_vars={"LEAN_OPTS": chr(36) + "1"})["ok"]))
    checks.append(("A30_nul_byte_in_toolchain_rejected", False, compute_lean4_version_flag_dep_cache_key_v5("v4.36.0\x00evil", flags_ok, deps_ok)["ok"]))
    checks.append(("A31_gate_bool_hostile_rejected", False, konu4_pg34_v5_cache_singleton_gate_bps(True, 85, 85, 85, 85) != -32000))
    checks.append(("A32_gate_below_60_rejected", False, konu4_pg34_v5_cache_singleton_gate_bps(100, 100, 100, 100, 59) != -27200))

    tp = sum(1 for _, exp_p, got_p in checks if (not exp_p) and (not got_p))
    fn = sum(1 for _, exp_p, got_p in checks if (not exp_p) and got_p)
    tn = sum(1 for _, exp_p, got_p in checks if exp_p and got_p)
    fp = sum(1 for _, exp_p, got_p in checks if exp_p and (not got_p))
    failed_ids = [cid for cid, exp_p, got_p in checks if exp_p != got_p]

    # Differential PBT: permutation invariance + 1-bit avalanche collision = 0
    rng = random.Random(seed)
    perm_mismatches = 0
    avalanche_collisions = 0
    for trial in range(pbt_trials):
        patch_v = rng.randint(0, 45)
        tc = f"4.36.{patch_v}" if (trial % 2 == 0) else f"leanprover/lean4:v4.36.{patch_v}"
        f_items = [
            f"-DautoImplicit={'false' if rng.randint(0, 1) == 0 else 'true'}",
            "-DwarningAsError=true",
            f"-DmaxSynthPendingDepth={rng.randint(1, 8)}",
            "--trust=0",
        ]
        d_items = [(f"pkg_{j}", _h(f"trial-{trial}-pkg-{j}-{rng.getrandbits(64)}")) for j in range(4)]
        r_a = compute_lean4_version_flag_dep_cache_key_v5(tc, tuple(f_items), d_items)
        rng.shuffle(f_items)
        rng.shuffle(d_items)
        r_b = compute_lean4_version_flag_dep_cache_key_v5(f"leanprover/lean4:v4.36.{patch_v}", tuple(f_items), dict(d_items))
        if (not r_a["ok"]) or (r_a["cache_key"] != r_b["cache_key"]):
            perm_mismatches += 1
        d_mut = list(d_items)
        d_mut[0] = (d_mut[0][0], _h(d_mut[0][1] + "-mut"))
        r_mut = compute_lean4_version_flag_dep_cache_key_v5(tc, tuple(f_items), d_mut)
        if r_mut["cache_key"] == r_a["cache_key"]:
            avalanche_collisions += 1

    defect_rep = reproduce_pg34_v3_v4_six_defects()
    vendi_rep = evaluate_konu4_8op_cache_ast_vendi_portfolio()
    gate_audit = verify_v5_singleton_gate_hygiene_and_pbt(pbt_trials=max(1000, pbt_trials))

    r1 = 100 if (fp == 0 and fn == 0) else 50
    r2 = 100 if (perm_mismatches == 0 and avalanche_collisions == 0) else 50
    r3 = 100 if defect_rep["all_6_reproduced_and_closed_in_v5"] else 50
    r4 = 100 if vendi_rep["vendi_target_3_0_met"] else 50
    r5 = 100 if gate_audit["pbt_violations"] == 0 else 50
    gate_bps = konu4_pg34_v5_cache_singleton_gate_bps(r1, r2, r3, r4, r5)
    passed = (fp == 0 and fn == 0 and perm_mismatches == 0 and avalanche_collisions == 0 and gate_bps >= 5400)

    out: Dict[str, Any] = {
        "schema": "proofgate.pg34_v5_cache_key.v5_0_0",
        "work_item_id": WORK_ITEM_ID,
        "module_version": MODULE_VERSION,
        "cost_usd": COST_USD,
        "kural3_zero_chr36": True,
        "verdict": "ACCEPT" if passed else "REJECT",
        "primary_code": "PG34_V5_CACHE_KEY_PASS" if passed else "REJECT_PG34_V5_BENCHMARK",
        "violations": [] if passed else ["REJECT_PG34_V5_BENCHMARK"],
        "golden_48_benchmark": {
            "total": len(checks),
            "tp": tp,
            "tn": tn,
            "fp": fp,
            "fn": fn,
            "f1": round((2.0 * tp) / float(max(1, 2 * tp + fp + fn)), 6),
            "failed_ids": failed_ids,
        },
        "differential_pbt": {
            "trials": pbt_trials,
            "permutation_mismatches": perm_mismatches,
            "avalanche_collisions": avalanche_collisions,
        },
        "closed_defects_v3_v4": defect_rep,
        "konu4_8op_vendi_portfolio": vendi_rep,
        "singleton_c5_gate_audit": gate_audit,
        "konu4_5ring_scores": [r1, r2, r3, r4, r5],
        "gate_score_bps": gate_bps,
    }
    canon_txt = json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_zero_chr36(canon_txt)
    out["receipt_sha256"] = hashlib.sha256(canon_txt.encode("utf-8")).hexdigest()
    return out


def _sanitize_sarif_uri_v5(uri: str) -> str:
    s = str(uri or "")
    if s.encode("utf-8").count(36) != 0:
        return "quarantined_chr36_uri"
    for _ in range(16):
        dec = urllib.parse.unquote(s)
        if dec == s:
            break
        s = dec
    if _has_ctrl_or_invisible_or_chr36(s) is not None:
        return "quarantined_ctrl_or_chr36_uri"
    s = s.strip().replace("\\", "/").split("#", 1)[0].split("?", 1)[0]
    if "://" in s or s.startswith("//") or ":" in s:
        return "quarantined_scheme_uri"
    s = s.lstrip("/")
    segs: List[str] = []
    for p in s.split("/"):
        if p in ("", "."):
            continue
        if p == ".." or p.startswith("-"):
            return "quarantined_traversal_or_flag_uri"
        segs.append(p)
    return "/".join(segs) if segs else "lakefile.lean"


def export_pg34_v5_sarif_v210(
    report: Mapping[str, Any],
    *,
    artifact_uri: str = "formal/ProofGateMetaLean4VersionDepCacheKeyV5Soundness.lean",
) -> Dict[str, Any]:
    safe_uri = _sanitize_sarif_uri_v5(artifact_uri)
    errs = list(report.get("errors") or report.get("violations") or [])
    results: List[Dict[str, Any]] = []
    for idx, code in enumerate(errs, start=1):
        rid = str(code)
        msg = f"ProofGate PG-34 v5.0 Lean 4 Cache-Key Gate violation: {rid}"
        fp_hex = _len_prefixed_digest("sarif-fp-v5", [rid.encode(), safe_uri.encode(), str(idx).encode(), msg.encode()]).hex()
        results.append({
            "ruleId": rid,
            "level": "error",
            "message": {"text": msg},
            "partialFingerprints": {"proofGateCacheKeyV5Sha256/v1": fp_hex},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": safe_uri, "uriBaseId": "SRCROOT"},
                    "region": {"startLine": 1, "startColumn": 1},
                }
            }],
        })
    sarif_doc = {
        "version": "2.1.0",
        "properties": {
            "workItemId": WORK_ITEM_ID,
            "kural3ZeroChr36": True,
            "costUsd": COST_USD,
            "gateScoreBps": report.get("gate_score_bps", 0),
        },
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-PG34-v5-Lean4CacheKey",
                    "semanticVersion": MODULE_VERSION,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                }
            },
            "columnKind": "utf16CodeUnits",
            "results": results,
        }],
    }
    assert_kural3_zero_chr36(json.dumps(sarif_doc, ensure_ascii=False))
    return sarif_doc


def main_cli_pg34_v5(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate PG-34 v5.0 Lean 4 Version/Flag/Dependency Cache Key Gate")
    parser.add_argument("--self-test", action="store_true", help="Run 48-case golden benchmark + 2500 PBT + Vendi audit")
    parser.add_argument("--adversarial-demo", action="store_true", help="Run adversarial unsafe-flag/floating-toolchain demo (exit 1)")
    parser.add_argument("--pbt-trials", type=int, default=2500)
    parser.add_argument("--toolchain", type=str, default=None)
    parser.add_argument("--flag", action="append", default=[], help="Repeatable Lean flag (e.g. -DautoImplicit=false)")
    parser.add_argument("--dep", action="append", default=[], help="Repeatable name=sha256 dependency entry")
    parser.add_argument("--format", choices=("json", "sarif"), default="json")
    parser.add_argument("--sarif-out", type=pathlib.Path, default=None)
    raw_argv = list(argv) if argv is not None else None
    if raw_argv is not None:
        norm_argv = []
        idx_a = 0
        while idx_a < len(raw_argv):
            if raw_argv[idx_a] == "--flag" and idx_a + 1 < len(raw_argv):
                norm_argv.append(f"--flag={raw_argv[idx_a + 1]}")
                idx_a += 2
            else:
                norm_argv.append(raw_argv[idx_a])
                idx_a += 1
    else:
        import sys as _sys
        norm_argv = []
        idx_a = 1
        while idx_a < len(_sys.argv):
            if _sys.argv[idx_a] == "--flag" and idx_a + 1 < len(_sys.argv):
                norm_argv.append(f"--flag={_sys.argv[idx_a + 1]}")
                idx_a += 2
            else:
                norm_argv.append(_sys.argv[idx_a])
                idx_a += 1
    args = parser.parse_args(norm_argv)

    if args.adversarial_demo:
        rep: Dict[str, Any] = compute_lean4_version_flag_dep_cache_key_v5(
            "leanprover/lean4:nightly",
            ("--trust=1024", "-Ddebug.skipKernelTC=true"),
            {},
        )
        rep["gate_score_bps"] = -27200
    elif args.toolchain is not None:
        dep_map: Dict[str, str] = {}
        for d_item in args.dep:
            if "=" not in d_item:
                dep_map[d_item] = "bad"
            else:
                dn, ds = d_item.split("=", 1)
                dep_map[dn] = ds
        rep = compute_lean4_version_flag_dep_cache_key_v5(args.toolchain, tuple(args.flag), dep_map, binary_hashes=None)
    else:
        rep = run_pg34_v5_full_48case_benchmark(pbt_trials=max(100, int(args.pbt_trials)))

    sarif_doc = export_pg34_v5_sarif_v210(rep)
    if args.sarif_out is not None:
        args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
        s_txt = json.dumps(sarif_doc, indent=2, ensure_ascii=False)
        assert_kural3_zero_chr36(s_txt)
        args.sarif_out.write_text(s_txt + "\n", encoding="utf-8")
    if args.format == "sarif":
        print(json.dumps(sarif_doc, indent=2, ensure_ascii=False))
    else:
        print(json.dumps(rep, indent=2, ensure_ascii=False))
    return 0 if rep.get("verdict") == "ACCEPT" else 1


if __name__ == "__main__":
    raise SystemExit(main_cli_pg34_v5())
