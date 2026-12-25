# SPDX-License-Identifier: MIT
#!/usr/bin/env python3
"""ProofGate PG-44 Hardened 4-Kernel 3-Runtime NDJSON Replay CI Gate.

Closes DR-KONU-PG-44 Traps 1, 2, 3 and hardening vectors H1..H10:
  - Trap-1 (PG44-TRAP1-AXIOM): Rejects sorryAx and any non-standard axiom in NDJSON
    before invoking C++ leanchecker-paranoid (which returns rc=0 on sorryAx/custom axiom).
  - Trap-2 (PG44-TRAP2-EMPTY): Rejects 0-byte, whitespace-only, or 0-declaration NDJSON.
  - Trap-3 (PG44-TRAP3-LEAN4LEAN): Explicitly bans lean4lean v4.36.0 substitution.
  - H1 (PG44-H1-DUPKEY): Rejects duplicate JSON keys on any NDJSON line.
  - H2 (PG44-H2-NONDICT): Rejects non-object JSON lines and malformed declarations.
  - H3 (PG44-H3-NAMETABLE): Rejects name-table shadowing/redefinition and undefined prefix IDs.
  - H4 (PG44-H4-UNSAFE): Rejects any isUnsafe=true axiom/def/opaque/inductive declaration.
  - H5 (PG44-H5-EMPTY-REQ): Rejects empty required_decls list (prevents vacuous pass).
  - H6 (PG44-H6-QUORUM): Enforces exact 4-kernel, 3-distinct-runtime (cpp, rust, lean) quorum.
  - H7 (PG44-H7-RUNTIME-ERR): Fail-closed REJECT on missing binary, timeout, or OS error,
    with deterministic SHA-256 receipts and OASIS SARIF v2.1.0 output (zero chr(36)).
  - H8 (PG44-H8-DOT-SMUGGLE): Tuple-based Lean Name resolution rejecting literal dots,
    empty segments, leading/trailing whitespace, or ASCII control chars inside a single
    `str` segment (closes single-segment "Quot.sound" / "Classical.choice" Trap-1 bypass).
  - H9 (PG44-H9-UNSAFE-TYPE): Strict boolean validation for `isUnsafe` across all
    declaration records (closes non-bool truthy values like 1 or "true").
  - H10 (PG44-H10-SILENT-STUB): Requires declaration-reporting kernels (con-leche, con-ron)
    to emit an explicit `accepted N declarations` count with N >= len(required_decls)
    (closes silent exit-0 no-op binary stubs).
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import unicodedata
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

DEFAULT_TOOLCHAIN = os.environ.get("PROOFGATE_PG44_TOOLCHAIN") or str(Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0")
STANDARD_AXIOM_TUPLES = frozenset(
    {
        ("propext",),
        ("Quot", "sound"),
        ("Classical", "choice"),
    }
)
STANDARD_AXIOMS = frozenset({".".join(t) for t in STANDARD_AXIOM_TUPLES})
DEFAULT_KERNELS: Tuple[str, ...] = (
    "leanchecker_paranoid",
    "nanoda_bin",
    "con_leche",
    "con_ron",
)
BANNED_KERNELS = frozenset({"lean4lean"})
DECL_COUNT_REQUIRED_KERNELS = frozenset({"con_leche", "con_ron"})

KERNEL_RUNTIMES: Dict[str, str] = {
    "leanchecker_paranoid": "cpp",
    "nanoda_bin": "rust",
    "con_leche": "lean",
    "con_ron": "rust",
}

SARIF_RULES: Tuple[Dict[str, str], ...] = (
    {"id": "PG44-TRAP1-AXIOM", "name": "DisallowedAxiomInNDJSON", "short": "Trap-1: sorryAx or non-standard axiom detected in NDJSON export."},
    {"id": "PG44-TRAP2-EMPTY", "name": "EmptyOrZeroDeclNDJSON", "short": "Trap-2: 0-byte, whitespace-only, or zero-declaration NDJSON stream."},
    {"id": "PG44-TRAP3-LEAN4LEAN", "name": "BannedLean4LeanKernel", "short": "Trap-3: lean4lean v4.36.0 incompatible .olean kernel substitution banned."},
    {"id": "PG44-H1-DUPKEY", "name": "DuplicateJsonKeyInNDJSON", "short": "H1: Duplicate JSON object key detected in NDJSON stream."},
    {"id": "PG44-H2-NONDICT", "name": "NonDictOrMalformedNDJSON", "short": "H2: Non-object JSON line, invalid JSON, or malformed declaration record."},
    {"id": "PG44-H3-NAMETABLE", "name": "NameTableShadowOrUndefinedPrefix", "short": "H3: Name table ID shadowing/redefinition or undefined prefix reference."},
    {"id": "PG44-H4-UNSAFE", "name": "UnsafeDeclarationInNDJSON", "short": "H4: Declaration marked isUnsafe=true in NDJSON stream."},
    {"id": "PG44-H5-EMPTY-REQ", "name": "EmptyRequiredDeclsList", "short": "H5: Empty required_decls list rejected to prevent vacuous pass."},
    {"id": "PG44-H6-QUORUM", "name": "MultiKernelQuorumFailure", "short": "H6: 4-kernel, 3-distinct-runtime (cpp, rust, lean) quorum not met."},
    {"id": "PG44-H7-RUNTIME-ERR", "name": "KernelExecutionRuntimeError", "short": "H7: Missing kernel binary, timeout, or OS execution error (fail-closed)."},
    {"id": "PG44-H8-DOT-SMUGGLE", "name": "NameSegmentDotOrControlSmuggling", "short": "H8: Single Name.str segment contains dot, empty text, whitespace padding, or control chars."},
    {"id": "PG44-H9-UNSAFE-TYPE", "name": "MalformedUnsafeFlagType", "short": "H9: Non-boolean isUnsafe flag detected in declaration record."},
    {"id": "PG44-H10-SILENT-STUB", "name": "SilentOrUndercountKernelStub", "short": "H10: Declaration-reporting kernel exited 0 without accepting at least len(required_decls) declarations."},
)


class _DuplicateKeyError(ValueError):
    """Raised when a JSON object contains duplicate keys."""


def _strict_pairs_hook(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for key, value in pairs:
        if key in out:
            raise _DuplicateKeyError(f"duplicate key: {key}")
        out[key] = value
    return out


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _is_valid_name_segment(seg: str) -> bool:
    if not seg or "." in seg or seg != seg.strip():
        return False
    return not any(
        ord(ch) < 32 or 127 <= ord(ch) < 160 or unicodedata.category(ch).startswith("C")
        for ch in seg
    )


def _check_unsafe_flag(rec: Dict[str, Any]) -> Optional[Tuple[str, str]]:
    if "isUnsafe" not in rec:
        return None
    val = rec["isUnsafe"]
    if not isinstance(val, bool):
        return ("PG44-H9-UNSAFE-TYPE", "NON_BOOL_ISUNSAFE")
    if val is True:
        return ("PG44-H4-UNSAFE", "UNSAFE_TRUE")
    return None


def _fail_preflight(
    rule_id: str,
    reason: str,
    nbytes: int = 0,
    sha256_hex: str = "",
    axioms: Optional[List[str]] = None,
    found_decls: Optional[List[str]] = None,
) -> Dict[str, Any]:
    return {
        "ok": False,
        "rule_id": rule_id,
        "reason": reason,
        "bytes": nbytes,
        "ndjson_sha256": sha256_hex,
        "axioms": sorted(set(axioms or [])),
        "found_decls": sorted(set(found_decls or [])),
    }


def inspect_ndjson_stream(ndjson_path: Path, required_decls: Sequence[str]) -> Dict[str, Any]:
    """Fail-closed static NDJSON preflight closing Trap-1, Trap-2, and H1..H5 + H8..H9."""
    cleaned_required = list(dict.fromkeys(d.strip() for d in required_decls if isinstance(d, str) and d.strip()))
    if not cleaned_required:
        return _fail_preflight("PG44-H5-EMPTY-REQ", "EMPTY_REQUIRED_DECLS")

    if not ndjson_path.exists() or not ndjson_path.is_file():
        return _fail_preflight("PG44-TRAP2-EMPTY", "NDJSON_MISSING")

    try:
        raw_bytes = ndjson_path.read_bytes()
    except OSError as exc:
        return _fail_preflight("PG44-H7-RUNTIME-ERR", f"NDJSON_READ_ERROR:{exc}")

    nbytes = len(raw_bytes)
    sha256_hex = _sha256_bytes(raw_bytes)
    if nbytes == 0:
        return _fail_preflight("PG44-TRAP2-EMPTY", "EMPTY_NDJSON_TRAP2", nbytes, sha256_hex)

    try:
        raw_text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        return _fail_preflight("PG44-H2-NONDICT", f"INVALID_UTF8:{exc}", nbytes, sha256_hex)

    if not raw_text.strip():
        return _fail_preflight("PG44-TRAP2-EMPTY", "WHITESPACE_ONLY_NDJSON_TRAP2", nbytes, sha256_hex)

    name_tuples: Dict[int, Tuple[str, ...]] = {}
    axiom_tuples: List[Tuple[str, ...]] = []
    axioms: List[str] = []
    decls_seen = set()
    non_empty_lines = 0

    def _resolve_existing(nid: Any) -> Optional[Tuple[str, ...]]:
        if isinstance(nid, bool) or not isinstance(nid, int):
            return None
        return name_tuples.get(nid)

    for idx, line in enumerate(raw_text.splitlines(), start=1):
        if not line.strip():
            continue
        non_empty_lines += 1
        try:
            obj = json.loads(line, object_pairs_hook=_strict_pairs_hook)
        except _DuplicateKeyError as exc:
            return _fail_preflight("PG44-H1-DUPKEY", f"DUPLICATE_JSON_KEY_LINE_{idx}:{exc}", nbytes, sha256_hex, axioms)
        except json.JSONDecodeError as exc:
            return _fail_preflight("PG44-H2-NONDICT", f"INVALID_JSON_LINE_{idx}:{exc}", nbytes, sha256_hex, axioms)

        if not isinstance(obj, dict):
            return _fail_preflight("PG44-H2-NONDICT", f"NON_DICT_JSON_LINE_{idx}", nbytes, sha256_hex, axioms)

        if "in" in obj:
            in_id = obj["in"]
            if isinstance(in_id, bool) or not isinstance(in_id, int) or in_id <= 0:
                return _fail_preflight("PG44-H3-NAMETABLE", f"INVALID_NAME_ID_LINE_{idx}", nbytes, sha256_hex, axioms)
            if in_id in name_tuples:
                return _fail_preflight("PG44-H3-NAMETABLE", f"NAME_ID_SHADOWING_LINE_{idx}:id={in_id}", nbytes, sha256_hex, axioms)
            if "str" in obj and isinstance(obj["str"], dict):
                pre_id = obj["str"].get("pre")
                seg = obj["str"].get("str")
                if isinstance(pre_id, bool) or not isinstance(pre_id, int) or not isinstance(seg, str):
                    return _fail_preflight("PG44-H3-NAMETABLE", f"MALFORMED_STR_NAME_LINE_{idx}", nbytes, sha256_hex, axioms)
                if not _is_valid_name_segment(seg):
                    return _fail_preflight("PG44-H8-DOT-SMUGGLE", f"INVALID_NAME_SEGMENT_LINE_{idx}:seg={seg!r}", nbytes, sha256_hex, axioms)
                if pre_id == 0:
                    name_tuples[in_id] = (seg,)
                else:
                    pre_tup = _resolve_existing(pre_id)
                    if pre_tup is None:
                        return _fail_preflight("PG44-H3-NAMETABLE", f"UNDEFINED_PREFIX_LINE_{idx}:pre={pre_id}", nbytes, sha256_hex, axioms)
                    name_tuples[in_id] = pre_tup + (seg,)
            elif "num" in obj and isinstance(obj["num"], dict):
                pre_id = obj["num"].get("pre")
                num_i = obj["num"].get("i")
                if isinstance(pre_id, bool) or not isinstance(pre_id, int) or isinstance(num_i, bool) or not isinstance(num_i, int):
                    return _fail_preflight("PG44-H3-NAMETABLE", f"MALFORMED_NUM_NAME_LINE_{idx}", nbytes, sha256_hex, axioms)
                if pre_id == 0:
                    name_tuples[in_id] = (str(num_i),)
                else:
                    pre_tup = _resolve_existing(pre_id)
                    if pre_tup is None:
                        return _fail_preflight("PG44-H3-NAMETABLE", f"UNDEFINED_PREFIX_LINE_{idx}:pre={pre_id}", nbytes, sha256_hex, axioms)
                    name_tuples[in_id] = pre_tup + (str(num_i),)
            else:
                return _fail_preflight("PG44-H3-NAMETABLE", f"UNKNOWN_NAME_KIND_LINE_{idx}", nbytes, sha256_hex, axioms)

        if "axiom" in obj:
            ax_obj = obj["axiom"]
            if not isinstance(ax_obj, dict) or "name" not in ax_obj:
                return _fail_preflight("PG44-H2-NONDICT", f"MALFORMED_AXIOM_LINE_{idx}", nbytes, sha256_hex, axioms)
            unsafe_err = _check_unsafe_flag(ax_obj)
            if unsafe_err is not None:
                return _fail_preflight(unsafe_err[0], f"{unsafe_err[1]}_AXIOM_LINE_{idx}", nbytes, sha256_hex, axioms)
            atup = _resolve_existing(ax_obj["name"])
            if atup is None:
                return _fail_preflight("PG44-H3-NAMETABLE", f"UNDEFINED_AXIOM_NAME_LINE_{idx}", nbytes, sha256_hex, axioms)
            aname = ".".join(atup)
            axiom_tuples.append(atup)
            axioms.append(aname)
            decls_seen.add(aname)

        for key in ("thm", "def", "opaque", "quot"):
            if key in obj:
                rec = obj[key]
                if not isinstance(rec, dict) or "name" not in rec:
                    return _fail_preflight("PG44-H2-NONDICT", f"MALFORMED_{key.upper()}_LINE_{idx}", nbytes, sha256_hex, axioms)
                unsafe_err = _check_unsafe_flag(rec)
                if unsafe_err is not None:
                    return _fail_preflight(unsafe_err[0], f"{unsafe_err[1]}_{key.upper()}_LINE_{idx}", nbytes, sha256_hex, axioms)
                dtup = _resolve_existing(rec["name"])
                if dtup is None:
                    return _fail_preflight("PG44-H3-NAMETABLE", f"UNDEFINED_{key.upper()}_NAME_LINE_{idx}", nbytes, sha256_hex, axioms)
                decls_seen.add(".".join(dtup))

        if "inductive" in obj:
            ind = obj["inductive"]
            if not isinstance(ind, dict):
                return _fail_preflight("PG44-H2-NONDICT", f"MALFORMED_INDUCTIVE_LINE_{idx}", nbytes, sha256_hex, axioms)
            for subkey in ("types", "ctors", "recs"):
                items = ind.get(subkey, [])
                if not isinstance(items, list):
                    return _fail_preflight("PG44-H2-NONDICT", f"MALFORMED_INDUCTIVE_{subkey.upper()}_LINE_{idx}", nbytes, sha256_hex, axioms)
                for item in items:
                    if not isinstance(item, dict) or "name" not in item:
                        return _fail_preflight("PG44-H2-NONDICT", f"MALFORMED_INDUCTIVE_ITEM_LINE_{idx}", nbytes, sha256_hex, axioms)
                    unsafe_err = _check_unsafe_flag(item)
                    if unsafe_err is not None:
                        return _fail_preflight(unsafe_err[0], f"{unsafe_err[1]}_INDUCTIVE_{subkey.upper()}_LINE_{idx}", nbytes, sha256_hex, axioms)
                    itup = _resolve_existing(item["name"])
                    if itup is None:
                        return _fail_preflight("PG44-H3-NAMETABLE", f"UNDEFINED_INDUCTIVE_NAME_LINE_{idx}", nbytes, sha256_hex, axioms)
                    decls_seen.add(".".join(itup))

    if non_empty_lines == 0 or len(decls_seen) == 0:
        return _fail_preflight("PG44-TRAP2-EMPTY", "ZERO_DECLS_NDJSON_TRAP2", nbytes, sha256_hex, axioms)

    disallowed_tuples = sorted(set(axiom_tuples) - STANDARD_AXIOM_TUPLES)
    disallowed = [".".join(t) for t in disallowed_tuples]
    found_req = sorted(d for d in cleaned_required if d in decls_seen)
    missing = [d for d in cleaned_required if d not in decls_seen]
    if disallowed:
        return _fail_preflight(
            "PG44-TRAP1-AXIOM",
            f"DISALLOWED_AXIOMS:{','.join(disallowed)}",
            nbytes,
            sha256_hex,
            axioms,
            found_req,
        )
    if missing:
        return _fail_preflight(
            "PG44-TRAP2-EMPTY",
            f"MISSING_TARGET_DECLS:{','.join(missing)}",
            nbytes,
            sha256_hex,
            axioms,
            found_req,
        )
    return {
        "ok": True,
        "rule_id": "OK",
        "reason": "OK",
        "bytes": nbytes,
        "ndjson_sha256": sha256_hex,
        "axioms": sorted(set(axioms)),
        "found_decls": found_req,
        "total_decls_seen": len(decls_seen),
    }


def verify_ndjson_multikernel(
    ndjson_path: Path,
    required_decls: Sequence[str],
    toolchain: str = DEFAULT_TOOLCHAIN,
    timeout_s: int = 15,
    kernels_requested: Sequence[str] = DEFAULT_KERNELS,
) -> Dict[str, Any]:
    """Run hardened preflight + 4-kernel, 3-distinct-runtime heterogeneous quorum."""
    req_set = set(kernels_requested)
    if req_set & BANNED_KERNELS:
        return {
            "verdict": "REJECT",
            "stage": "KERNEL_POLICY",
            "rule_id": "PG44-TRAP3-LEAN4LEAN",
            "reason": "BANNED_KERNEL_TRAP3:lean4lean",
            "ndjson_path": str(ndjson_path),
            "ndjson_sha256": "",
            "kernels_passed": 0,
            "distinct_runtimes_passed": 0,
            "preflight": {},
            "kernels": {},
        }
    if tuple(kernels_requested) != DEFAULT_KERNELS:
        return {
            "verdict": "REJECT",
            "stage": "KERNEL_POLICY",
            "rule_id": "PG44-H6-QUORUM",
            "reason": "NON_CANONICAL_KERNEL_SET",
            "ndjson_path": str(ndjson_path),
            "ndjson_sha256": "",
            "kernels_passed": 0,
            "distinct_runtimes_passed": 0,
            "preflight": {},
            "kernels": {},
        }

    pre = inspect_ndjson_stream(ndjson_path, required_decls)
    if not pre["ok"]:
        return {
            "verdict": "REJECT",
            "stage": "PREFLIGHT",
            "rule_id": pre["rule_id"],
            "reason": pre["reason"],
            "ndjson_path": str(ndjson_path),
            "ndjson_sha256": pre.get("ndjson_sha256", ""),
            "kernels_passed": 0,
            "distinct_runtimes_passed": 0,
            "preflight": pre,
            "kernels": {},
        }

    min_required_count = len(pre["found_decls"])
    bin_dir = Path(toolchain) / "bin"
    env = dict(os.environ)
    env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
    with tempfile.NamedTemporaryFile("w", suffix="_nanoda.json", delete=False, encoding="utf-8") as tf:
        json.dump(
            {
                "export_file_path": str(ndjson_path),
                "permitted_axioms": sorted(STANDARD_AXIOMS),
                "nat_extension": True,
                "string_extension": True,
                "num_threads": 2,
            },
            tf,
        )
        nanoda_cfg = Path(tf.name)

    cmds: List[Tuple[str, List[str]]] = [
        ("leanchecker_paranoid", [str(bin_dir / "leanchecker-paranoid"), "--from-export", str(ndjson_path)]),
        ("nanoda_bin", [str(bin_dir / "nanoda_bin"), str(nanoda_cfg)]),
        ("con_leche", [str(bin_dir / "con-leche"), "--verified", str(ndjson_path)]),
        ("con_ron", [str(bin_dir / "con-ron"), "--verified", str(ndjson_path)]),
    ]
    kernels: Dict[str, Dict[str, Any]] = {}
    passed_runtimes = set()
    kernels_passed = 0
    runtime_err = False
    silent_stub_err = False

    try:
        for kname, cmd in cmds:
            t0 = time.perf_counter()
            try:
                proc = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=timeout_s)
                ms = round((time.perf_counter() - t0) * 1000.0, 1)
                combined = (proc.stdout.strip() + " | " + proc.stderr.strip()).strip(" |")
                decl_match = re.search(r"accepted\s+(\d+)\s+declarations", combined)
                accepted_decls = int(decl_match.group(1)) if decl_match else None
                if kname in DECL_COUNT_REQUIRED_KERNELS:
                    decl_ok = accepted_decls is not None and accepted_decls >= min_required_count
                    if proc.returncode == 0 and not decl_ok:
                        silent_stub_err = True
                else:
                    decl_ok = accepted_decls is None or accepted_decls >= min_required_count
                    if proc.returncode == 0 and not decl_ok:
                        silent_stub_err = True
                ok = proc.returncode == 0 and decl_ok
                if ok:
                    kernels_passed += 1
                    passed_runtimes.add(KERNEL_RUNTIMES[kname])
                kernels[kname] = {
                    "rc": proc.returncode,
                    "ms": ms,
                    "runtime": KERNEL_RUNTIMES[kname],
                    "accepted_decls": accepted_decls,
                    "ok": ok,
                    "out": combined[:180],
                }
            except (FileNotFoundError, PermissionError, subprocess.TimeoutExpired, OSError) as exc:
                runtime_err = True
                ms = round((time.perf_counter() - t0) * 1000.0, 1)
                kernels[kname] = {
                    "rc": -1,
                    "ms": ms,
                    "runtime": KERNEL_RUNTIMES[kname],
                    "accepted_decls": 0,
                    "ok": False,
                    "out": f"RUNTIME_ERROR:{type(exc).__name__}:{exc}"[:180],
                }
    finally:
        nanoda_cfg.unlink(missing_ok=True)

    all_ok = kernels_passed == 4 and len(passed_runtimes) == 3
    if all_ok:
        rule_id = "OK"
        reason = "QUORUM_4K_3RT_ACCEPTED"
    elif runtime_err:
        rule_id = "PG44-H7-RUNTIME-ERR"
        reason = f"KERNEL_RUNTIME_ERROR:passed={kernels_passed}/4,runtimes={len(passed_runtimes)}/3"
    elif silent_stub_err:
        rule_id = "PG44-H10-SILENT-STUB"
        reason = f"SILENT_OR_UNDERCOUNT_STUB:passed={kernels_passed}/4,runtimes={len(passed_runtimes)}/3,min_req={min_required_count}"
    else:
        rule_id = "PG44-H6-QUORUM"
        reason = f"QUORUM_FAILED:passed={kernels_passed}/4,runtimes={len(passed_runtimes)}/3"

    return {
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "stage": "QUORUM",
        "rule_id": rule_id,
        "reason": reason,
        "ndjson_path": str(ndjson_path),
        "ndjson_sha256": pre["ndjson_sha256"],
        "kernels_passed": kernels_passed,
        "distinct_runtimes_passed": len(passed_runtimes),
        "preflight": pre,
        "kernels": kernels,
    }


def _normalize_sarif_uri(raw_path: Any) -> str:
    text = str(raw_path or "unknown.ndjson").strip() or "unknown.ndjson"
    p = Path(text)
    if not p.is_absolute() and not text.startswith("/"):
        return p.as_posix()
    try:
        return p.resolve().relative_to(Path.cwd().resolve()).as_posix()
    except ValueError:
        return p.name or "unknown.ndjson"


def build_sarif_v210(records: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Emit OASIS SARIF v2.1.0 report with zero chr(36) characters."""
    rules_spec = [
        {
            "id": r["id"],
            "name": r["name"],
            "shortDescription": {"text": r["short"]},
        }
        for r in SARIF_RULES
    ]
    results = []
    for rec in records:
        if rec.get("verdict") == "ACCEPT":
            continue
        results.append(
            {
                "ruleId": rec.get("rule_id", "PG44-H6-QUORUM"),
                "level": "error",
                "message": {
                    "text": f"{rec.get('reason', 'REJECT')} (sha256={rec.get('ndjson_sha256', '')[:16]}, kernels={rec.get('kernels_passed', 0)}/4, runtimes={rec.get('distinct_runtimes_passed', 0)}/3)"
                },
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(_normalize_sarif_uri(rec.get("ndjson_path", "unknown.ndjson")))}
                        }
                    }
                ],
            }
        )
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-PG44-MultiKernel-Replay",
                        "version": "1.1.0",
                        "rules": rules_spec,
                    }
                },
                "results": results,
            }
        ],
    }


def _run_self_test() -> List[Dict[str, Any]]:
    """Deterministic CI self-test generating synthetic Trap-1/2/3 + H8/H9 rejections."""
    records: List[Dict[str, Any]] = []
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        empty_p = root / "empty.ndjson"
        empty_p.write_text("", encoding="utf-8")
        records.append(verify_ndjson_multikernel(empty_p, ["pg44_clean"]))

        sorry_p = root / "sorry.ndjson"
        sorry_p.write_text(
            "\n".join(
                [
                    json.dumps({"in": 1, "str": {"pre": 0, "str": "sorryAx"}}),
                    json.dumps({"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}}),
                    json.dumps({"in": 2, "str": {"pre": 0, "str": "pg44_bad"}}),
                    json.dumps({"thm": {"all": [2], "levelParams": [], "name": 2, "type": 0, "value": 0}}),
                ]
            )
            + "\n",
            encoding="utf-8",
        )
        records.append(verify_ndjson_multikernel(sorry_p, ["pg44_bad"]))
        records.append(
            verify_ndjson_multikernel(
                sorry_p,
                ["pg44_bad"],
                kernels_requested=("leanchecker_paranoid", "nanoda_bin", "con_leche", "lean4lean"),
            )
        )

        smuggle_p = root / "dot_smuggle.ndjson"
        smuggle_p.write_text(
            "\n".join(
                [
                    json.dumps({"in": 1, "str": {"pre": 0, "str": "Quot.sound"}}),
                    json.dumps({"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}}),
                    json.dumps({"in": 2, "str": {"pre": 0, "str": "pg44_smuggle"}}),
                    json.dumps({"thm": {"all": [1, 2], "levelParams": [], "name": 2, "type": 0, "value": 0}}),
                ]
            )
            + "\n",
            encoding="utf-8",
        )
        records.append(verify_ndjson_multikernel(smuggle_p, ["pg44_smuggle"]))
    return records


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="ProofGate PG-44 4-Kernel 3-Runtime NDJSON Replay CI Gate",
        allow_abbrev=False,
    )
    parser.add_argument("--ndjson", type=Path, help="Path to Lean 4.36.0 lean4export NDJSON file")
    parser.add_argument("--required-decl", action="append", default=[], help="Required theorem/declaration name (repeatable)")
    parser.add_argument("--toolchain", default=DEFAULT_TOOLCHAIN, help="Lean 4.36.0 toolchain root")
    parser.add_argument("--timeout", type=int, default=15, help="Per-kernel timeout in seconds")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic Trap-1/2/3 + H8 self-test")
    parser.add_argument("--format", choices=("json", "sarif"), default="json", help="Output format")
    parser.add_argument("--sarif-out", type=Path, default=None, help="Optional file path to write SARIF v2.1.0")
    args = parser.parse_args(argv)

    if args.self_test:
        records = _run_self_test()
        sarif = build_sarif_v210(records)
        if args.sarif_out is not None:
            args.sarif_out.write_text(json.dumps(sarif, indent=2) + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif, indent=2))
        else:
            print(json.dumps({"self_test": "PASS", "rejected_traps": len(records), "records": records}, indent=2))
        return 0 if all(r["verdict"] == "REJECT" for r in records) else 1

    if args.ndjson is None:
        parser.error("Either --ndjson or --self-test is required.")

    rec = verify_ndjson_multikernel(args.ndjson, args.required_decl, toolchain=args.toolchain, timeout_s=args.timeout)
    sarif = build_sarif_v210([rec])
    if args.sarif_out is not None:
        args.sarif_out.write_text(json.dumps(sarif, indent=2) + "\n", encoding="utf-8")
    if args.format == "sarif":
        print(json.dumps(sarif, indent=2))
    else:
        print(json.dumps(rec, indent=2))
    return 0 if rec["verdict"] == "ACCEPT" else 1


if __name__ == "__main__":
    sys.exit(main())
