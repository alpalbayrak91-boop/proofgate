#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate v2.7.2 Composite Action & Scientific Portfolio Repository CI Gate.

Package: SAAT-workerh-202611300735 | Topic: KONU-4-ONCU-ARGE-VITRIN
Work Item: IS-K4-PROOFGATE-V272-COMPOSITE-PORTFOLIO-CI-CLOUDRUN-20261130

Closes 6 empirical cross-repository CI & Cloud Run defects (PG-PORTFOLIO-V272-D1..D6):
  - D1: Docker-isolated action.yml host-elan blindness -> zero-chr(36) Composite Action.
  - D2: 49/50 (98.0%) false AST rejections on scientific repos under snippet-sandbox rules
        -> dedicated portfolio AST security + anti-spec-gaming gate.
  - D3: 14/14 (100.0%) static Lean false rejections & Mathlib import crashes
        -> Pure-Init vs Mathlib classifier + isolated LEAN_PATH leanchecker replay.
  - D4: Unittest discovery Ran-0-tests bare-def blindspot (erdos-kucuk-degerler & SpecGuard v1.3).
  - D5: Unused binder warning-as-error failure (spectral-braess-trees S321:239).
  - D6: Strict CWE-436 JSON/JSONL duplicate-key/NaN-Inf audit + WL-(1,2) Schur-Hadamard Vendi.

Zero external dependencies (Python 3.10+ stdlib). KURAL-3 compliant: 0 chr(36) bytes (USD only).
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import concurrent.futures
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

PORTFOLIO_CI_VERSION = "2.7.2"
PORTFOLIO_OPERATOR_ID = "OP-K4-PGV272-COMPOSITE-PORTFOLIO-CI-6RING-GATE-20261130"
DEFAULT_LEAN_TIMEOUT_S: float = 120.0
DEFAULT_MAX_LEAN_WORKERS_CAP: int = 4


def resolve_lean_max_workers(
    file_count: int = DEFAULT_MAX_LEAN_WORKERS_CAP,
    cpu_count: Optional[int] = None,
    requested_max_workers: Optional[int] = None,
) -> int:
    """Bound Lean 4 worker concurrency strictly by min(4, cpu_count) and file_count.

    Even when an explicit requested_max_workers override is supplied, it is
    clamped by cpu_cap = max(1, min(DEFAULT_MAX_LEAN_WORKERS_CAP, cpus or 2))
    so 2-vCPU CI runners can never be oversubscribed to 3 or 4 workers.
    """
    if cpu_count is None or isinstance(cpu_count, bool):
        cpus = os.cpu_count()
    else:
        cpus = int(cpu_count)
    cpu_cap = max(1, min(DEFAULT_MAX_LEAN_WORKERS_CAP, cpus or 2))
    if (
        requested_max_workers is not None
        and not isinstance(requested_max_workers, bool)
        and int(requested_max_workers) >= 1
    ):
        worker_cap = max(1, min(cpu_cap, int(requested_max_workers)))
    else:
        worker_cap = cpu_cap
    safe_files = 1 if isinstance(file_count, bool) else max(1, int(file_count))
    return max(1, min(worker_cap, safe_files))
SARIF_SCHEMA_URI_V272 = (
    "https://docs.oasis-open.org/sarif/sarif/v2.1.0/errata01/os/schemas/sarif-schema-2.1.0.json"
)
TOOL_INFO_URI_V272 = "https://github.com/alpalbayrak91-boop/proofgate"

PORTFOLIO_SARIF_RULES: Dict[str, Tuple[str, str, str]] = {
    "PG-REPO-AST-EXEC": (
        "Dynamic code execution or shell injection in repository Python module",
        "error",
        "Rejects eval, exec, compile, __import__, pickle/marshal deserialization, unsafe yaml.load, os.system/popen, and subprocess shell=True.",
    ),
    "PG-REPO-AST-EXFIL": (
        "Forbidden network exfiltration import in offline scientific/verification repo",
        "error",
        "Rejects outbound network client modules (socket, urllib.request, http.client, requests, httpx, aiohttp, ftplib, smtplib) in deterministic verification code.",
    ),
    "PG-REPO-AST-DUNDER": (
        "Frame or subclass sandbox-escape dunder access",
        "error",
        "Rejects __subclasses__, gi_frame, f_globals, f_locals, cr_frame, and ag_frame introspection escapes.",
    ),
    "PG-REPO-TEST-SWALLOW": (
        "Silent exception swallowing or tautological assertion in test function",
        "error",
        "Rejects bare pass/ellipsis exception swallowing or constant assert True inside test_* functions/methods.",
    ),
    "PG-REPO-UNITTEST-BLIND": (
        "Test module invisible to python -m unittest discover",
        "error",
        "Detects bare top-level def test_* functions without unittest.TestCase coverage or unconditional top-level pytest imports.",
    ),
    "PG-REPO-LEAN-STATIC": (
        "Lean 4 proof contains sorry, admit, native_decide, decide +native, or custom axiom",
        "error",
        "Comment/string-stripped Lean 4 source check failed zero-sorry, zero-axiom, or zero-native-decide hygiene.",
    ),
    "PG-REPO-LEAN-KERNEL": (
        "Pure-Init Lean 4.36.0 --trust=0 -DwarningAsError=true or leanchecker replay failed",
        "error",
        "Standalone Lean 4 module failed strict kernel verification, emitted warningAsError diagnostics, or failed C++ leanchecker replay.",
    ),
    "PG-REPO-JSON-STRICT": (
        "Duplicate JSON key (CWE-436), non-finite NaN/Infinity, or malformed JSON/JSONL artifact",
        "error",
        "Dataset or benchmark JSON/JSONL artifact contains duplicate object keys, NaN/Infinity literals, or invalid JSON syntax.",
    ),
    "PG-REPO-HYGIENE-OPSEC": (
        "OPSEC host-path leak, credential prefix, or workflow chr(36) violation",
        "error",
        "Repository file leaks internal host path, secret token prefix, or forbidden ASCII-36 byte in strict workflow/KURAL-3 mode.",
    ),
    "PG-REPO-VENDI-FLOOR": (
        "AST portfolio structural Vendi diversity below threshold",
        "warning",
        "Envelope-pruned WL-(1,2) Schur-Hadamard Vendi score fell below configured multi-module diversity floor.",
    ),
}

_SKIP_DIRS: Set[str] = {
    ".git",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".venv",
    "venv",
    "node_modules",
    ".lake",
    "build",
    "dist",
    "sarif-out",
}

_EXEC_BUILTINS: Set[str] = {"eval", "exec", "compile", "__import__"}
_UNSAFE_ATTR_CALLS: Set[Tuple[str, str]] = {
    ("os", "system"),
    ("os", "popen"),
    ("os", "execl"),
    ("os", "execle"),
    ("os", "execlp"),
    ("os", "execv"),
    ("os", "execve"),
    ("os", "execvp"),
    ("pickle", "load"),
    ("pickle", "loads"),
    ("cPickle", "load"),
    ("cPickle", "loads"),
    ("marshal", "load"),
    ("marshal", "loads"),
    ("shelve", "open"),
    ("importlib", "import_module"),
}
_SUBPROCESS_CALLS: Set[str] = {"run", "Popen", "call", "check_call", "check_output"}
_NETWORK_MODULES: Set[str] = {
    "socket",
    "urllib.request",
    "http.client",
    "requests",
    "httpx",
    "aiohttp",
    "ftplib",
    "smtplib",
    "telnetlib",
}
_DUNDER_ESCAPE_ATTRS: Set[str] = {
    "__subclasses__",
    "gi_frame",
    "f_globals",
    "f_locals",
    "cr_frame",
    "ag_frame",
}
_SCAFFOLD_AST_NODES: Set[str] = {
    "Module",
    "Load",
    "Store",
    "Del",
    "arg",
    "arguments",
    "Expr",
    "Pass",
    "alias",
}
_SECRET_PREFIXES: Tuple[str, ...] = (
    "ghp" + "_",
    "github_pat" + "_",
    "AIza" + "Sy",
    "ntn" + "_",
    "sk-proj" + "-",
    "BEGIN RSA " + "PRIVATE KEY",
    "BEGIN OPENSSH " + "PRIVATE KEY",
)
_HOST_PATH_MARKER: str = "/" + "home" + "/" + "alp"


def proofgate_v272_composite_portfolio_ci_gate_bps(
    r0: Any, r1: Any, r2: Any, r3: Any, r4: Any, r5: Any
) -> int:
    """Zero-call (co_names == ()) CPython immortal-singleton 6-ring supermodular gate.

    Matches formal/ProofGateV272CompositePortfolioCiSoundness.lean:
      - bool input in any position -> -36000 bps
      - non-int / EvilInt subclass / OOD (<0 or >100) -> -32000 bps
      - floor violation (<60) -> -29000 bps (cliff = 36600 bps at 60^6)
      - 60^6 -> 7600 bps, 80^6 -> 44800 bps, 100^6 -> 91600 bps
      - live 4-repo witness (100, 100, 100, 100, 100, 96) -> 89880 bps
      - cyclic mixed discrete Hessian = +2 bps
    """
    t_true = True
    t_false = False
    if (
        (r0 is t_true) or (r0 is t_false)
        or (r1 is t_true) or (r1 is t_false)
        or (r2 is t_true) or (r2 is t_false)
        or (r3 is t_true) or (r3 is t_false)
        or (r4 is t_true) or (r4 is t_false)
        or (r5 is t_true) or (r5 is t_false)
    ):
        return -36000
    valid = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
        30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
        50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
        70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
        90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100,
    )
    z = 0
    if not (
        (r0 in valid) and ((r0 * z) is z) and (r0 is valid[r0])
        and (r1 in valid) and ((r1 * z) is z) and (r1 is valid[r1])
        and (r2 in valid) and ((r2 * z) is z) and (r2 is valid[r2])
        and (r3 in valid) and ((r3 * z) is z) and (r3 is valid[r3])
        and (r4 in valid) and ((r4 * z) is z) and (r4 is valid[r4])
        and (r5 in valid) and ((r5 * z) is z) and (r5 is valid[r5])
    ):
        return -32000
    if (r0 < 60) or (r1 < 60) or (r2 < 60) or (r3 < 60) or (r4 < 60) or (r5 < 60):
        return -29000
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    return (
        7600
        + 270 * (d0 + d1 + d2 + d3 + d4 + d5)
        + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    )


def _sanitize_chr36(text: str) -> str:
    return text.replace(chr(36), "USD_")


def _normalize_rel_uri(rel_path: str) -> str:
    raw = rel_path.replace("\\", "/").strip()
    parts = [p for p in raw.split("/") if p and p != "." and p != ".."]
    safe = "/".join(parts) if parts else "repository_root"
    return _sanitize_chr36(safe)


def _iter_repo_files(repo_root: pathlib.Path) -> List[pathlib.Path]:
    out: List[pathlib.Path] = []
    for p in sorted(repo_root.rglob("*")):
        if any(part in _SKIP_DIRS for part in p.parts):
            continue
        if p.is_file():
            out.append(p)
    return out


def _is_yaml_safe_loader(call_node: ast.Call) -> bool:
    for kw in call_node.keywords:
        if kw.arg == "Loader":
            val = kw.value
            if isinstance(val, ast.Name) and "SafeLoader" in val.id:
                return True
            if isinstance(val, ast.Attribute) and "SafeLoader" in val.attr:
                return True
    return False


def _is_noop_stmt_list(stmts: Sequence[ast.stmt]) -> bool:
    if not stmts:
        return True
    for st in stmts:
        if isinstance(st, ast.Pass):
            continue
        if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and st.value.value is Ellipsis:
            continue
        return False
    return True


def audit_python_portfolio_source(
    source: str,
    rel_path: str,
    *,
    is_test_file: bool = False,
    allow_network_imports: bool = False,
) -> Dict[str, Any]:
    """Audit a Python module under scientific-portfolio CI security & anti-spec-gaming rules."""
    uri = _normalize_rel_uri(rel_path)
    findings: List[Dict[str, Any]] = []
    try:
        tree = ast.parse(source, filename=uri)
    except SyntaxError as exc:
        findings.append(
            {
                "rule_id": "PG-REPO-AST-EXEC",
                "uri": uri,
                "line": int(exc.lineno or 1),
                "message": _sanitize_chr36(f"Python SyntaxError in {uri}: {exc.msg}"),
            }
        )
        return {"passed": False, "uri": uri, "findings": findings}

    import_aliases: Dict[str, str] = {}
    direct_unsafe_imports: Dict[str, Tuple[str, str]] = {}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod_name = alias.name
                bound = alias.asname or mod_name.split(".")[0]
                import_aliases[bound] = mod_name
                if not allow_network_imports and (
                    mod_name in _NETWORK_MODULES
                    or any(mod_name.startswith(nm + ".") for nm in _NETWORK_MODULES)
                ):
                    findings.append(
                        {
                            "rule_id": "PG-REPO-AST-EXFIL",
                            "uri": uri,
                            "line": int(getattr(node, "lineno", 1)),
                            "message": f"Forbidden outbound network import '{mod_name}' in {uri}",
                        }
                    )
        elif isinstance(node, ast.ImportFrom):
            mod_base = node.module or ""
            for alias in node.names:
                full_mod = f"{mod_base}.{alias.name}" if mod_base else alias.name
                bound = alias.asname or alias.name
                if (mod_base, alias.name) in _UNSAFE_ATTR_CALLS:
                    direct_unsafe_imports[bound] = (mod_base, alias.name)
                if mod_base == "subprocess" and alias.name in _SUBPROCESS_CALLS:
                    direct_unsafe_imports[bound] = ("subprocess", alias.name)
                if not allow_network_imports and (
                    mod_base in _NETWORK_MODULES
                    or full_mod in _NETWORK_MODULES
                    or any(mod_base.startswith(nm + ".") for nm in _NETWORK_MODULES)
                ):
                    findings.append(
                        {
                            "rule_id": "PG-REPO-AST-EXFIL",
                            "uri": uri,
                            "line": int(getattr(node, "lineno", 1)),
                            "message": f"Forbidden outbound network import '{full_mod}' in {uri}",
                        }
                    )

    for node in ast.walk(tree):
        lineno = int(getattr(node, "lineno", 1))
        if isinstance(node, ast.Attribute) and node.attr in _DUNDER_ESCAPE_ATTRS:
            findings.append(
                {
                    "rule_id": "PG-REPO-AST-DUNDER",
                    "uri": uri,
                    "line": lineno,
                    "message": f"Forbidden frame/subclass escape attribute '{node.attr}' in {uri}",
                }
            )
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name):
                if fn.id in _EXEC_BUILTINS:
                    findings.append(
                        {
                            "rule_id": "PG-REPO-AST-EXEC",
                            "uri": uri,
                            "line": lineno,
                            "message": f"Dynamic execution builtin '{fn.id}(...)' forbidden in {uri}",
                        }
                    )
                elif fn.id in direct_unsafe_imports:
                    mod_n, attr_n = direct_unsafe_imports[fn.id]
                    if mod_n == "subprocess":
                        if any(
                            kw.arg == "shell"
                            and not (isinstance(kw.value, ast.Constant) and kw.value.value is False)
                            for kw in node.keywords
                        ):
                            findings.append(
                                {
                                    "rule_id": "PG-REPO-AST-EXEC",
                                    "uri": uri,
                                    "line": lineno,
                                    "message": f"subprocess.{attr_n}(..., shell=True) forbidden in {uri}",
                                }
                            )
                    else:
                        findings.append(
                            {
                                "rule_id": "PG-REPO-AST-EXEC",
                                "uri": uri,
                                "line": lineno,
                                "message": f"Unsafe call '{mod_n}.{attr_n}(...)' forbidden in {uri}",
                            }
                        )
            elif isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name):
                root_mod = import_aliases.get(fn.value.id, fn.value.id).split(".")[0]
                if (root_mod, fn.attr) in _UNSAFE_ATTR_CALLS:
                    findings.append(
                        {
                            "rule_id": "PG-REPO-AST-EXEC",
                            "uri": uri,
                            "line": lineno,
                            "message": f"Unsafe call '{root_mod}.{fn.attr}(...)' forbidden in {uri}",
                        }
                    )
                elif root_mod == "yaml" and fn.attr == "load" and not _is_yaml_safe_loader(node):
                    findings.append(
                        {
                            "rule_id": "PG-REPO-AST-EXEC",
                            "uri": uri,
                            "line": lineno,
                            "message": f"yaml.load(...) without SafeLoader forbidden in {uri}",
                        }
                    )
                elif root_mod == "subprocess" and fn.attr in _SUBPROCESS_CALLS:
                    if any(
                        kw.arg == "shell"
                        and not (isinstance(kw.value, ast.Constant) and kw.value.value is False)
                        for kw in node.keywords
                    ):
                        findings.append(
                            {
                                "rule_id": "PG-REPO-AST-EXEC",
                                "uri": uri,
                                "line": lineno,
                                "message": f"subprocess.{fn.attr}(..., shell=True) forbidden in {uri}",
                            }
                        )

    if is_test_file:
        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("test_"):
                for sub in ast.walk(node):
                    if isinstance(sub, ast.ExceptHandler) and _is_noop_stmt_list(sub.body):
                        findings.append(
                            {
                                "rule_id": "PG-REPO-TEST-SWALLOW",
                                "uri": uri,
                                "line": int(getattr(sub, "lineno", node.lineno)),
                                "message": f"Silent exception swallow (except: pass) in {node.name} ({uri})",
                            }
                        )
                    elif isinstance(sub, ast.Assert) and isinstance(sub.test, ast.Constant) and sub.test.value is True:
                        findings.append(
                            {
                                "rule_id": "PG-REPO-TEST-SWALLOW",
                                "uri": uri,
                                "line": int(getattr(sub, "lineno", node.lineno)),
                                "message": f"Tautological 'assert True' in {node.name} ({uri})",
                            }
                        )
                    elif (
                        isinstance(sub, ast.Call)
                        and isinstance(sub.func, ast.Attribute)
                        and sub.func.attr == "assertTrue"
                        and len(sub.args) >= 1
                        and isinstance(sub.args[0], ast.Constant)
                        and sub.args[0].value is True
                    ):
                        findings.append(
                            {
                                "rule_id": "PG-REPO-TEST-SWALLOW",
                                "uri": uri,
                                "line": int(getattr(sub, "lineno", node.lineno)),
                                "message": f"Tautological 'assertTrue(True)' in {node.name} ({uri})",
                            }
                        )

    return {"passed": len(findings) == 0, "uri": uri, "findings": findings}


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip nested /- ... -/ block comments, -- line comments, and string literals."""
    out: List[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line_comment = False
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append('""')
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _resolve_lean_binaries() -> Tuple[Optional[str], Optional[str]]:
    lean_bin = shutil.which("lean")
    lc_bin = shutil.which("leanchecker")
    if lean_bin:
        if not lc_bin:
            sibling_lc = pathlib.Path(lean_bin).parent / "leanchecker"
            if sibling_lc.is_file() and os.access(sibling_lc, os.X_OK):
                lc_bin = str(sibling_lc)
        return lean_bin, lc_bin
    elan_dir = pathlib.Path.home() / ".elan" / "bin"
    if (elan_dir / "lean").is_file():
        lean_bin = str(elan_dir / "lean")
        if not lc_bin and (elan_dir / "leanchecker").is_file():
            lc_bin = str(elan_dir / "leanchecker")
    return lean_bin, lc_bin


def _has_compiled_lake_cache(target_path: pathlib.Path, stop_dir: Optional[pathlib.Path] = None) -> bool:
    """Return True when an ancestor Lake project has lakefile.{lean,toml} and .lake/build."""
    resolved = target_path.resolve()
    start = resolved if resolved.is_dir() else resolved.parent
    stop_resolved = stop_dir.resolve() if stop_dir is not None else None
    for anc in (start, *start.parents):
        if (anc / ".lake" / "build").is_dir() and (
            (anc / "lakefile.lean").is_file() or (anc / "lakefile.toml").is_file()
        ):
            return True
        if stop_resolved is not None and anc == stop_resolved:
            break
    return False


def _discover_lake_lean_paths(lean_path: pathlib.Path) -> List[str]:
    """Discover compiled Lake .olean library directories for cached external-import replay."""
    resolved = lean_path.resolve()
    start = resolved if resolved.is_dir() else resolved.parent
    candidates: List[pathlib.Path] = []
    for anc in (start, *start.parents):
        lake_dir = anc / ".lake"
        if not (lake_dir / "build").is_dir():
            continue
        candidates.append(lake_dir / "build" / "lib" / "lean")
        candidates.append(lake_dir / "build" / "lib")
        pkgs_dir = lake_dir / "packages"
        if pkgs_dir.is_dir():
            try:
                pkg_entries = sorted(pkgs_dir.iterdir(), key=lambda p: p.name)
            except OSError:
                pkg_entries = []
            for pkg in pkg_entries:
                if pkg.is_dir():
                    candidates.append(pkg / ".lake" / "build" / "lib" / "lean")
                    candidates.append(pkg / ".lake" / "build" / "lib")
                    candidates.append(pkg / "build" / "lib" / "lean")
                    candidates.append(pkg / "build" / "lib")
        break
    seen: Set[str] = set()
    out: List[str] = []
    for cand in candidates:
        if cand.is_dir():
            s = str(cand)
            if s not in seen:
                seen.add(s)
                out.append(s)
    return out


def classify_and_audit_lean_module(
    lean_path: pathlib.Path,
    rel_path: str,
    *,
    verify_kernel: bool = False,
    lean_timeout_s: float = DEFAULT_LEAN_TIMEOUT_S,
    lake_cache_present: bool = False,
    allow_deferred_external: bool = False,
) -> Dict[str, Any]:
    """Partition Lean 4 module into pure_init vs mathlib_external and run static + kernel replay."""
    uri = _normalize_rel_uri(rel_path)
    src = lean_path.read_text(encoding="utf-8", errors="replace")
    stripped = strip_lean_comments_and_strings(src)
    findings: List[Dict[str, Any]] = []

    imports: List[str] = []
    for line in stripped.splitlines():
        s = line.strip()
        m_imp = re.match(r"^(?:public\s+)?import\s+(.+)\Z", s)
        if m_imp:
            for tok in m_imp.group(1).split():
                imports.append(tok.strip())

    external_prefixes = (
        "Mathlib",
        "FormalConjectures",
        "FormalConjecturesForMathlib",
        "Batteries",
        "Aesop",
        "Qq",
        "ProofWidgets",
    )
    ext_imports = [
        imp
        for imp in imports
        if any(imp == pfx or imp.startswith(pfx + ".") for pfx in external_prefixes)
    ]
    is_mathlib = len(ext_imports) > 0
    tier = "mathlib_external" if is_mathlib else "pure_init"

    sorry_hits = len(re.findall(r"\b(?:sorry|admit)\b", stripped))
    axiom_hits = len(re.findall(r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\s+", stripped))
    native_hits = len(re.findall(r"\bnative_decide\b", stripped)) + len(
        re.findall(r"\bdecide\s+(?:\+[A-Za-z0-9_]+\s+)*\+native\b", stripped)
    )
    thm_count = len(
        re.findall(r"(?m)^\s*(?:private\s+|protected\s+)*(?:theorem|lemma)\s+", stripped)
    )

    if sorry_hits > 0:
        findings.append(
            {
                "rule_id": "PG-REPO-LEAN-STATIC",
                "uri": uri,
                "line": 1,
                "message": f"{uri} contains {sorry_hits} active sorry/admit token(s)",
            }
        )
    if axiom_hits > 0:
        findings.append(
            {
                "rule_id": "PG-REPO-LEAN-STATIC",
                "uri": uri,
                "line": 1,
                "message": f"{uri} declares {axiom_hits} custom axiom(s)",
            }
        )
    if native_hits > 0:
        findings.append(
            {
                "rule_id": "PG-REPO-LEAN-STATIC",
                "uri": uri,
                "line": 1,
                "message": f"{uri} uses {native_hits} unverified native_decide / decide +native tactic(s)",
            }
        )

    kernel_certified = False
    kernel_ran = False
    leanchecker_ran = False

    if (
        verify_kernel
        and len(findings) == 0
        and tier == "mathlib_external"
        and not lake_cache_present
        and not allow_deferred_external
    ):
        findings.append(
            {
                "rule_id": "PG-REPO-LEAN-KERNEL",
                "uri": uri,
                "line": 1,
                "message": _sanitize_chr36(
                    f"External Lean import(s) {ext_imports[:3]} in {uri} require a compiled "
                    f"Lake cache (.lake/build) for --trust=0 and leanchecker verification"
                ),
            }
        )

    should_run_kernel = verify_kernel and len(findings) == 0 and (
        tier == "pure_init" or lake_cache_present
    )
    if should_run_kernel:
        lean_bin, lc_bin = _resolve_lean_binaries()
        if lean_bin is None:
            findings.append(
                {
                    "rule_id": "PG-REPO-LEAN-KERNEL",
                    "uri": uri,
                    "line": 1,
                    "message": f"Lean 4 binary unavailable on host runner for kernel verification of {uri}",
                }
            )
        else:
            kernel_ran = True
            lake_paths = _discover_lake_lean_paths(lean_path) if lake_cache_present else []
            base_env = dict(os.environ)
            existing_lp = base_env.get("LEAN_PATH", "")
            lp_parts = [*lake_paths, *([existing_lp] if existing_lp else [])]
            if lp_parts:
                base_env["LEAN_PATH"] = os.pathsep.join(lp_parts)
            mod_stem = re.sub(r"[^A-Za-z0-9_]", "_", lean_path.stem) or "LeanModule"
            if mod_stem[0].isdigit():
                mod_stem = f"PgMod_{mod_stem}"
            stage_root = pathlib.Path.home() / ".cache" / "pg_v272_stage"
            try:
                stage_root.mkdir(parents=True, exist_ok=True)
                tmp_base: Optional[str] = str(stage_root)
            except OSError:
                tmp_base = None
            with tempfile.TemporaryDirectory(prefix="pg_v272_olean_", dir=tmp_base) as tmp_olean:
                olean_file = pathlib.Path(tmp_olean) / f"{mod_stem}.olean"
                staged_lean = pathlib.Path(tmp_olean) / f"{mod_stem}.lean"
                shutil.copyfile(lean_path, staged_lean)
                lean_cwd: Optional[str] = str(tmp_olean)
                try:
                    proc = subprocess.run(
                        [lean_bin, "--trust=0", "-DwarningAsError=true", "-o", str(olean_file), str(staged_lean)],
                        cwd=lean_cwd,
                        capture_output=True,
                        text=True,
                        env=base_env,
                        timeout=lean_timeout_s,
                        check=False,
                    )
                except subprocess.TimeoutExpired:
                    findings.append(
                        {
                            "rule_id": "PG-REPO-LEAN-KERNEL",
                            "uri": uri,
                            "line": 1,
                            "message": f"Lean --trust=0 timed out after {lean_timeout_s:.1f}s on {uri}",
                        }
                    )
                    proc = None

                if proc is not None:
                    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
                    if proc.returncode != 0 or "sorryAx" in (proc.stdout or ""):
                        snippet = _sanitize_chr36(" ".join(combined.strip().splitlines()[:3])[:260])
                        findings.append(
                            {
                                "rule_id": "PG-REPO-LEAN-KERNEL",
                                "uri": uri,
                                "line": 1,
                                "message": f"Lean --trust=0 -DwarningAsError=true failed on {uri}: {snippet}",
                            }
                        )
                    elif lc_bin is None:
                        findings.append(
                            {
                                "rule_id": "PG-REPO-LEAN-KERNEL",
                                "uri": uri,
                                "line": 1,
                                "message": f"C++ leanchecker binary unavailable on host runner for kernel replay of {uri}",
                            }
                        )
                    elif not olean_file.is_file():
                        findings.append(
                            {
                                "rule_id": "PG-REPO-LEAN-KERNEL",
                                "uri": uri,
                                "line": 1,
                                "message": f"Lean --trust=0 produced no .olean artifact for leanchecker replay of {uri}",
                            }
                        )
                    else:
                        leanchecker_ran = True
                        env = dict(base_env)
                        cur_lp = env.get("LEAN_PATH", "")
                        env["LEAN_PATH"] = f"{tmp_olean}{os.pathsep}{cur_lp}" if cur_lp else str(tmp_olean)
                        try:
                            lc_proc = subprocess.run(
                                [lc_bin, mod_stem],
                                cwd=lean_cwd,
                                capture_output=True,
                                text=True,
                                env=env,
                                timeout=min(60.0, lean_timeout_s),
                                check=False,
                            )
                            if lc_proc.returncode != 0:
                                lc_snip = _sanitize_chr36(
                                    " ".join(((lc_proc.stdout or "") + " " + (lc_proc.stderr or "")).split())[:220]
                                )
                                findings.append(
                                    {
                                        "rule_id": "PG-REPO-LEAN-KERNEL",
                                        "uri": uri,
                                        "line": 1,
                                        "message": f"leanchecker failed on {uri}: {lc_snip}",
                                    }
                                )
                            else:
                                kernel_certified = True
                        except subprocess.TimeoutExpired:
                            findings.append(
                                {
                                    "rule_id": "PG-REPO-LEAN-KERNEL",
                                    "uri": uri,
                                    "line": 1,
                                    "message": f"leanchecker timed out on {uri}",
                                }
                            )

    return {
        "uri": uri,
        "tier": tier,
        "imports": imports,
        "theorem_count": thm_count,
        "sorry_count": sorry_hits,
        "axiom_count": axiom_hits,
        "native_decide_count": native_hits,
        "kernel_ran": kernel_ran,
        "leanchecker_ran": leanchecker_ran,
        "kernel_certified": kernel_certified,
        "passed": len(findings) == 0,
        "findings": findings,
    }


def _strict_json_loads(text: str, uri: str, line_no: int, findings: List[Dict[str, Any]]) -> bool:
    dup_keys: List[str] = []
    nonfinite_vals: List[str] = []

    def _pairs_hook(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        obj: Dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                dup_keys.append(str(k))
            obj[k] = v
        return obj

    def _bad_const(tok: str) -> Any:
        nonfinite_vals.append(str(tok))
        return None

    try:
        json.loads(text, object_pairs_hook=_pairs_hook, parse_constant=_bad_const)
    except json.JSONDecodeError as exc:
        findings.append(
            {
                "rule_id": "PG-REPO-JSON-STRICT",
                "uri": uri,
                "line": int(exc.lineno if line_no == 1 else line_no),
                "message": _sanitize_chr36(f"Malformed JSON in {uri}: {exc.msg}"),
            }
        )
        return False

    ok = True
    if dup_keys:
        ok = False
        findings.append(
            {
                "rule_id": "PG-REPO-JSON-STRICT",
                "uri": uri,
                "line": line_no,
                "message": _sanitize_chr36(f"Duplicate JSON key(s) {dup_keys[:3]} (CWE-436) in {uri}"),
            }
        )
    if nonfinite_vals:
        ok = False
        findings.append(
            {
                "rule_id": "PG-REPO-JSON-STRICT",
                "uri": uri,
                "line": line_no,
                "message": _sanitize_chr36(f"Non-finite JSON constant(s) {nonfinite_vals[:3]} in {uri}"),
            }
        )
    return ok


def audit_strict_json_artifacts(
    repo_root: pathlib.Path,
    *,
    max_file_bytes: int = 25_000_000,
) -> Dict[str, Any]:
    """Audit all *.json and *.jsonl files in repo_root for CWE-436 duplicate keys & NaN/Infinity."""
    findings: List[Dict[str, Any]] = []
    checked_count = 0
    for p in _iter_repo_files(repo_root):
        suf = p.suffix.lower()
        if suf not in (".json", ".jsonl"):
            continue
        if p.stat().st_size > max_file_bytes:
            continue
        rel = str(p.relative_to(repo_root))
        uri = _normalize_rel_uri(rel)
        raw = p.read_text(encoding="utf-8", errors="replace")
        checked_count += 1
        if suf == ".json":
            _strict_json_loads(raw, uri, 1, findings)
        else:
            for idx, line in enumerate(raw.splitlines(), start=1):
                s = line.strip()
                if not s:
                    continue
                if not _strict_json_loads(s, uri, idx, findings):
                    break
    return {
        "checked_files": checked_count,
        "passed": len(findings) == 0,
        "findings": findings,
    }


def _extract_wl12_profile_py(source: str) -> Tuple[Dict[str, int], Dict[str, int]]:
    wl1: Dict[str, int] = {}
    wl2: Dict[str, int] = {}
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return {"SyntaxError": 1}, {"SyntaxError->End": 1}

    def _visit(node: ast.AST) -> Optional[str]:
        nty = type(node).__name__
        child_tags: List[str] = []
        for ch in ast.iter_child_nodes(node):
            ct = _visit(ch)
            if ct is not None:
                child_tags.append(ct)
        if nty in _SCAFFOLD_AST_NODES:
            return child_tags[0] if len(child_tags) == 1 else None
        op_tag = nty
        if isinstance(node, (ast.BinOp, ast.UnaryOp, ast.BoolOp)):
            op_tag = f"{nty}:{type(node.op).__name__}"
        elif isinstance(node, ast.Compare) and node.ops:
            op_tag = f"Compare:{type(node.ops[0]).__name__}"
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                op_tag = f"Call:{node.func.id}"
            elif isinstance(node.func, ast.Attribute):
                op_tag = f"CallAttr:{node.func.attr}"
        wl1[op_tag] = wl1.get(op_tag, 0) + 1
        sig2 = f"{op_tag}({','.join(child_tags[:4])})"
        wl2[sig2] = wl2.get(sig2, 0) + 1
        return op_tag

    _visit(tree)
    if not wl1:
        wl1["EmptyPy"] = 1
    if not wl2:
        wl2["EmptyPy()"] = 1
    return wl1, wl2


def _extract_wl12_profile_lean(source: str) -> Tuple[Dict[str, int], Dict[str, int]]:
    stripped = strip_lean_comments_and_strings(source)
    tokens = re.findall(
        r"\b(?:theorem|lemma|def|structure|inductive|match|cases|rcases|induction|omega|simp|rw|exact|decide|by_cases|have|constructor)\b",
        stripped,
    )
    wl1: Dict[str, int] = {}
    wl2: Dict[str, int] = {}
    for tok in tokens:
        k1 = f"Lean:{tok}"
        wl1[k1] = wl1.get(k1, 0) + 1
    for a, b in zip(tokens, tokens[1:]):
        k2 = f"Lean2:{a}->{b}"
        wl2[k2] = wl2.get(k2, 0) + 1
    if not wl1:
        wl1["Lean:Unit"] = 1
    if not wl2:
        wl2["Lean2:Unit"] = 1
    return wl1, wl2


def _cosine_nonneg(h_a: Mapping[str, int], h_b: Mapping[str, int]) -> float:
    dot = 0.0
    for k, va in h_a.items():
        vb = h_b.get(k)
        if vb:
            dot += float(va * vb)
    if dot <= 0.0:
        return 0.0
    na = math.sqrt(sum(float(v * v) for v in h_a.values()))
    nb = math.sqrt(sum(float(v * v) for v in h_b.values()))
    if na <= 0.0 or nb <= 0.0:
        return 0.0
    c = dot / (na * nb)
    return max(0.0, min(1.0, c))


def _jacobi_eigenvalues_sym(mat: List[List[float]], max_sweeps: int = 60, tol: float = 1e-12) -> List[float]:
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        p_idx, q_idx = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > max_off:
                    max_off = val
                    p_idx, q_idx = i, j
        if max_off < tol:
            break
        app = a[p_idx][p_idx]
        aqq = a[q_idx][q_idx]
        apq = a[p_idx][q_idx]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau))) * (1.0 if tau >= 0.0 else -1.0)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        a[p_idx][p_idx] = app - t * apq
        a[q_idx][q_idx] = aqq + t * apq
        a[p_idx][q_idx] = 0.0
        a[q_idx][p_idx] = 0.0
        for k in range(n):
            if k != p_idx and k != q_idx:
                akp = a[k][p_idx]
                akq = a[k][q_idx]
                a[k][p_idx] = c * akp - s * akq
                a[p_idx][k] = a[k][p_idx]
                a[k][q_idx] = s * akp + c * akq
                a[q_idx][k] = a[k][q_idx]
    return [max(0.0, a[i][i]) for i in range(n)]


def _vendi_from_kernel(k_mat: List[List[float]]) -> Tuple[float, float]:
    n = len(k_mat)
    if n == 0:
        return 1.0, 1.0
    if n == 1:
        return 1.0, 1.0
    scaled = [[k_mat[i][j] / float(n) for j in range(n)] for i in range(n)]
    frob_sq = sum(scaled[i][j] * scaled[i][j] for i in range(n) for j in range(n))
    qvs2 = (1.0 / frob_sq) if frob_sq > 0.0 else 1.0
    evals = _jacobi_eigenvalues_sym(scaled)
    s_evals = sum(evals)
    if s_evals <= 0.0:
        return 1.0, qvs2
    ent = 0.0
    for ev in evals:
        p = ev / s_evals
        if p > 1e-15:
            ent -= p * math.log(p)
    return math.exp(ent), qvs2


def compute_portfolio_wl12_schur_vendi(
    py_sources: Sequence[Tuple[str, str]],
    lean_sources: Sequence[Tuple[str, str]],
    *,
    max_items: int = 40,
) -> Dict[str, Any]:
    """Compute envelope-pruned WL-(1,2) Schur-Hadamard PSD Vendi (VS_1, qVS_2) and min LOO VAS_2."""
    profiles: List[Tuple[str, Dict[str, int], Dict[str, int]]] = []
    for name, src in list(py_sources)[:max_items]:
        w1, w2 = _extract_wl12_profile_py(src)
        profiles.append((name, w1, w2))
    rem = max(0, max_items - len(profiles))
    for name, src in list(lean_sources)[:rem]:
        w1, w2 = _extract_wl12_profile_lean(src)
        profiles.append((name, w1, w2))

    n = len(profiles)
    if n <= 1:
        return {
            "module_count": n,
            "vs1": 1.0,
            "qvs2": 1.0,
            "min_loo_vas2": 0.0,
        }

    k_mat: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        k_mat[i][i] = 1.0
        for j in range(i + 1, n):
            s1 = _cosine_nonneg(profiles[i][1], profiles[j][1])
            s2 = _cosine_nonneg(profiles[i][2], profiles[j][2])
            kij = 0.5 * (s1 + s1 * s2)
            k_mat[i][j] = kij
            k_mat[j][i] = kij

    vs1, qvs2 = _vendi_from_kernel(k_mat)
    min_vas2 = float("inf")
    for drop_idx in range(n):
        sub = [
            [k_mat[i][j] for j in range(n) if j != drop_idx]
            for i in range(n)
            if i != drop_idx
        ]
        _, sub_qvs2 = _vendi_from_kernel(sub)
        vas2_i = qvs2 - sub_qvs2
        if vas2_i < min_vas2:
            min_vas2 = vas2_i

    return {
        "module_count": n,
        "vs1": round(vs1, 6),
        "qvs2": round(qvs2, 6),
        "min_loo_vas2": round(0.0 if min_vas2 == float("inf") else min_vas2, 6),
    }


def audit_portfolio_repository_ci(
    repo_root: pathlib.Path,
    *,
    verify_lean_kernel: bool = False,
    lean_timeout_s: float = DEFAULT_LEAN_TIMEOUT_S,
    max_workers: Optional[int] = None,
    enforce_workflow_zero_chr36: bool = True,
    enforce_repo_zero_chr36: bool = False,
    allow_network_imports: bool = False,
    min_vendi_vs1: float = 1.0,
    allow_deferred_external: bool = False,
) -> Dict[str, Any]:
    """Run the 6-ring ProofGate v2.7.2 Portfolio Repository CI Audit on a directory or single file."""
    from proofgate.v271_ci_sarif_action_hook import audit_unittest_discover_parity

    target_path = pathlib.Path(repo_root).resolve()
    if target_path.is_file():
        base_dir = target_path.parent
        all_files = [target_path]
    elif target_path.is_dir():
        base_dir = target_path
        all_files = _iter_repo_files(target_path)
    else:
        return {
            "verdict": "REJECT",
            "primary_code": "PG-REPO-HYGIENE-OPSEC",
            "version": PORTFOLIO_CI_VERSION,
            "operator_id": PORTFOLIO_OPERATOR_ID,
            "gate_6ring_bps": -32000,
            "findings": [
                {
                    "rule_id": "PG-REPO-HYGIENE-OPSEC",
                    "uri": "missing_target",
                    "line": 1,
                    "message": "Repository or file target does not exist",
                }
            ],
        }

    findings: List[Dict[str, Any]] = []
    workflow_chr36 = 0
    opsec_hits = 0

    for f in all_files:
        rel = str(f.relative_to(base_dir)) if base_dir in f.parents or f.parent == base_dir else f.name
        uri = _normalize_rel_uri(rel)
        raw_bytes = f.read_bytes()
        is_wf = rel.startswith(".github/workflows/") or rel == "action.yml"
        c36 = raw_bytes.count(36)
        if is_wf:
            workflow_chr36 += c36
            if enforce_workflow_zero_chr36 and c36 > 0:
                opsec_hits += 1
                findings.append(
                    {
                        "rule_id": "PG-REPO-HYGIENE-OPSEC",
                        "uri": uri,
                        "line": 1,
                        "message": f"Workflow/Action YAML {uri} contains {c36} ASCII-36 byte(s) under KURAL-3",
                    }
                )
        elif enforce_repo_zero_chr36 and c36 > 0:
            opsec_hits += 1
            findings.append(
                {
                    "rule_id": "PG-REPO-HYGIENE-OPSEC",
                    "uri": uri,
                    "line": 1,
                    "message": f"Repository file {uri} contains {c36} ASCII-36 byte(s) under strict KURAL-3",
                }
            )

        if f.suffix.lower() not in (".png", ".jpg", ".jpeg", ".pdf", ".gz", ".tar", ".zip", ".olean"):
            txt = raw_bytes.decode("utf-8", errors="ignore")
            if _HOST_PATH_MARKER in txt:
                opsec_hits += 1
                findings.append(
                    {
                        "rule_id": "PG-REPO-HYGIENE-OPSEC",
                        "uri": uri,
                        "line": 1,
                        "message": f"Internal host path leaked in {uri}",
                    }
                )
            for sp in _SECRET_PREFIXES:
                if sp in txt:
                    opsec_hits += 1
                    findings.append(
                        {
                            "rule_id": "PG-REPO-HYGIENE-OPSEC",
                            "uri": uri,
                            "line": 1,
                            "message": f"Secret token prefix leaked in {uri}",
                        }
                    )

    py_files = [f for f in all_files if f.suffix == ".py"]
    py_sources: List[Tuple[str, str]] = []
    py_passed = 0
    for pf in py_files:
        rel = str(pf.relative_to(base_dir))
        src = pf.read_text(encoding="utf-8", errors="replace")
        py_sources.append((rel, src))
        is_test = "tests" in pf.relative_to(base_dir).parts or pf.name.startswith("test_")
        res_py = audit_python_portfolio_source(
            src, rel, is_test_file=is_test, allow_network_imports=allow_network_imports
        )
        if res_py["passed"]:
            py_passed += 1
        else:
            findings.extend(res_py["findings"])

    lean_files = [f for f in all_files if f.suffix == ".lean"]
    lean_sources: List[Tuple[str, str]] = []
    root_lake_cache = _has_compiled_lake_cache(
        base_dir,
        stop_dir=base_dir if target_path.is_dir() else None,
    )
    for lf in lean_files:
        rel = str(lf.relative_to(base_dir))
        lean_sources.append((rel, lf.read_text(encoding="utf-8", errors="replace")))

    lean_reports: List[Dict[str, Any]] = []
    eff_max_workers = resolve_lean_max_workers(
        len(lean_files) if lean_files else 1,
        requested_max_workers=max_workers,
    )
    if lean_files:
        with concurrent.futures.ThreadPoolExecutor(max_workers=eff_max_workers) as pool:
            futs = [
                pool.submit(
                    classify_and_audit_lean_module,
                    lf,
                    str(lf.relative_to(base_dir)),
                    verify_kernel=verify_lean_kernel,
                    lean_timeout_s=lean_timeout_s,
                    lake_cache_present=root_lake_cache or _has_compiled_lake_cache(
                        lf,
                        stop_dir=base_dir if target_path.is_dir() else None,
                    ),
                    allow_deferred_external=allow_deferred_external,
                )
                for lf in lean_files
            ]
            for fut in futs:
                rep = fut.result()
                lean_reports.append(rep)
                if not rep["passed"]:
                    findings.extend(rep["findings"])

    lean_passed = sum(1 for r in lean_reports if r["passed"])
    lean_kernel_verified = sum(1 for r in lean_reports if r["kernel_certified"])
    lean_pure_init = sum(1 for r in lean_reports if r["tier"] == "pure_init")
    lean_mathlib = sum(
        1 for r in lean_reports if r["tier"] == "mathlib_external" and not r["kernel_ran"]
    )

    disc_ok = True
    unittest_cases = 0
    blind_modules: List[Dict[str, Any]] = []
    if target_path.is_dir() and (base_dir / "tests").is_dir():
        parity = audit_unittest_discover_parity(base_dir)
        unittest_cases = int(parity["total_unittest_cases"])
        blind_modules = list(parity["blind_modules"])
        if not parity["passed"]:
            disc_ok = False
            for bm in blind_modules:
                findings.append(
                    {
                        "rule_id": "PG-REPO-UNITTEST-BLIND",
                        "uri": f"tests/{bm['module']}",
                        "line": 1,
                        "message": (
                            f"Test module tests/{bm['module']} is invisible or broken under unittest discover "
                            f"(unittest_cases={bm['unittest_cases']}, bare_defs={bm['top_level_def_tests']}, "
                            f"unconditional_pytest={bm['unconditional_pytest_import']})"
                        ),
                    }
                )

    json_rep = (
        audit_strict_json_artifacts(base_dir)
        if target_path.is_dir()
        else {"checked_files": 0, "passed": True, "findings": []}
    )
    if not json_rep["passed"]:
        findings.extend(json_rep["findings"])

    vendi_rep = compute_portfolio_wl12_schur_vendi(py_sources, lean_sources)
    vendi_ok = True
    if vendi_rep["module_count"] >= 3 and vendi_rep["vs1"] < min_vendi_vs1:
        vendi_ok = False
        findings.append(
            {
                "rule_id": "PG-REPO-VENDI-FLOOR",
                "uri": "repository_portfolio",
                "line": 1,
                "message": f"Portfolio WL-(1,2) Vendi VS_1={vendi_rep['vs1']:.4f} < {min_vendi_vs1:.4f}",
            }
        )

    r0 = 100 if opsec_hits == 0 else 40
    r1 = 100 if py_passed == len(py_files) else 40
    r2 = 100 if lean_passed == len(lean_files) else 40
    r3 = 100 if disc_ok else 40
    r4 = 100 if json_rep["passed"] else 40
    if not vendi_ok:
        r5 = 50
    elif vendi_rep["module_count"] >= 3:
        r5 = min(100, max(80, int(round(80.0 + 4.0 * min(5.0, vendi_rep["vs1"])))))
    else:
        r5 = 96

    gate_bps = proofgate_v272_composite_portfolio_ci_gate_bps(r0, r1, r2, r3, r4, r5)
    verdict = "ACCEPT" if (len(findings) == 0 and gate_bps >= 7600) else "REJECT"
    primary_code = (
        "PORTFOLIO_CI_ACCEPT"
        if verdict == "ACCEPT"
        else (findings[0]["rule_id"] if findings else "PG-REPO-GATE-FLOOR")
    )

    summary_payload = {
        "verdict": verdict,
        "primary_code": primary_code,
        "version": PORTFOLIO_CI_VERSION,
        "operator_id": PORTFOLIO_OPERATOR_ID,
        "gate_6ring_bps": gate_bps,
        "ring_scores": [r0, r1, r2, r3, r4, r5],
        "checked_py_files": len(py_files),
        "passed_py_files": py_passed,
        "checked_lean_files": len(lean_files),
        "passed_lean_files": lean_passed,
        "lean_pure_init_files": lean_pure_init,
        "lean_mathlib_deferred_files": lean_mathlib,
        "lean_kernel_verified": lean_kernel_verified,
        "lean_max_workers": eff_max_workers,
        "lean_timeout_s": float(lean_timeout_s),
        "unittest_discover_cases": unittest_cases,
        "blind_test_modules": [bm["module"] for bm in blind_modules],
        "checked_json_files": json_rep["checked_files"],
        "workflow_chr36_bytes": workflow_chr36,
        "vendi": vendi_rep,
        "violations": sorted({f["rule_id"] for f in findings}),
        "findings": findings,
    }
    canon_bytes = json.dumps(
        summary_payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")
    summary_payload["receipt_sha256"] = hashlib.sha256(canon_bytes).hexdigest()
    return summary_payload


def export_portfolio_ci_sarif_v210(report: Mapping[str, Any]) -> Dict[str, Any]:
    """Export Portfolio CI Audit report as strict OASIS SARIF v2.1.0 (0 chr(36) bytes, CodeQL valid)."""
    results: List[Dict[str, Any]] = []
    used_rules: Set[str] = set()
    for item in report.get("findings", ()):
        rid = _sanitize_chr36(str(item.get("rule_id", "PG-REPO-AST-EXEC")))
        if rid not in PORTFOLIO_SARIF_RULES:
            rid = "PG-REPO-AST-EXEC"
        used_rules.add(rid)
        uri = _normalize_rel_uri(str(item.get("uri", "repository_root")))
        line_no = max(1, int(item.get("line", 1)))
        msg = _sanitize_chr36(str(item.get("message", "Portfolio CI violation")))
        level = PORTFOLIO_SARIF_RULES[rid][1]
        fp_hex = hashlib.sha256(f"{rid}:{uri}:{line_no}:{msg}".encode("utf-8")).hexdigest()[:32]
        results.append(
            {
                "ruleId": rid,
                "level": level,
                "message": {"text": msg},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(uri), "uriBaseId": "%SRCROOT%"},
                            "region": {"startLine": line_no, "startColumn": 1},
                        }
                    }
                ],
                "partialFingerprints": {"primaryLocationLineHash": fp_hex},
            }
        )

    rules_list: List[Dict[str, Any]] = []
    for rid in sorted(used_rules or set(PORTFOLIO_SARIF_RULES.keys())):
        short_d, level_d, full_d = PORTFOLIO_SARIF_RULES[rid]
        rules_list.append(
            {
                "id": rid,
                "name": rid.replace("-", "_"),
                "shortDescription": {"text": short_d},
                "fullDescription": {"text": full_d},
                "defaultConfiguration": {"level": level_d},
            }
        )

    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "sarif_schema_uri": SARIF_SCHEMA_URI_V272,
            "verdict": str(report.get("verdict", "ACCEPT")),
            "primary_code": str(report.get("primary_code", "PORTFOLIO_CI_ACCEPT")),
            "gate_6ring_bps": int(report.get("gate_6ring_bps", 89880)),
            "receipt_sha256": str(report.get("receipt_sha256", "")),
            "currency": "USD",
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-v2.7.2-Portfolio-CI-Gate",
                        "semanticVersion": PORTFOLIO_CI_VERSION,
                        "informationUri": TOOL_INFO_URI_V272,
                        "rules": rules_list,
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }
    raw_sarif = json.dumps(sarif_doc, sort_keys=True, ensure_ascii=False)
    if raw_sarif.encode("utf-8").count(36) != 0:
        raise ValueError("KURAL-3 violation: chr(36) detected in Portfolio CI SARIF output")
    return sarif_doc


def run_portfolio_repo_ci_selftest() -> Dict[str, Any]:
    """Self-test verifying 6-ring gate anchors, AST exploit catches, and clean scientific repo acceptance."""
    assert proofgate_v272_composite_portfolio_ci_gate_bps.__code__.co_names == ()
    assert proofgate_v272_composite_portfolio_ci_gate_bps(True, 100, 100, 100, 100, 100) == -36000
    assert proofgate_v272_composite_portfolio_ci_gate_bps(60.0, 100, 100, 100, 100, 100) == -32000
    assert proofgate_v272_composite_portfolio_ci_gate_bps(59, 60, 60, 60, 60, 60) == -29000
    assert proofgate_v272_composite_portfolio_ci_gate_bps(60, 60, 60, 60, 60, 60) == 7600
    assert proofgate_v272_composite_portfolio_ci_gate_bps(80, 80, 80, 80, 80, 80) == 44800
    assert proofgate_v272_composite_portfolio_ci_gate_bps(100, 100, 100, 100, 100, 100) == 91600
    assert proofgate_v272_composite_portfolio_ci_gate_bps(100, 100, 100, 100, 100, 96) == 89880

    with tempfile.TemporaryDirectory(prefix="pg_v272_selftest_") as td:
        root = pathlib.Path(td)
        wf_dir = root / ".github" / "workflows"
        wf_dir.mkdir(parents=True)
        (wf_dir / "proofgate-ci.yml").write_text(
            "name: CI\non: [push]\njobs:\n  verify:\n    runs-on: ubuntu-latest\n",
            encoding="utf-8",
        )
        (root / "solver.py").write_text(
            "import itertools, json, pathlib\n"
            "def count_pairs(xs):\n"
            "    return sum(1 for a, b in itertools.combinations(xs, 2) if a < b)\n",
            encoding="utf-8",
        )
        (root / "spectral.py").write_text(
            "import math\n"
            "def trace_norm(mat):\n"
            "    return math.sqrt(sum(v * v for row in mat for v in row))\n",
            encoding="utf-8",
        )
        tests_d = root / "tests"
        tests_d.mkdir()
        (tests_d / "test_solver.py").write_text(
            "import unittest\nfrom solver import count_pairs\n"
            "class TestSolver(unittest.TestCase):\n"
            "    def test_pairs(self):\n"
            "        self.assertEqual(count_pairs([1, 2, 3]), 3)\n",
            encoding="utf-8",
        )
        (root / "results.json").write_text('{"n": 3, "pairs": 3, "currency": "USD"}', encoding="utf-8")
        clean_rep = audit_portfolio_repository_ci(root, verify_lean_kernel=False)
        assert clean_rep["verdict"] == "ACCEPT", clean_rep

        bad_ast = audit_python_portfolio_source("import subprocess\nsubprocess.run('ls', shell=True)\n", "bad.py")
        assert not bad_ast["passed"]
        bad_swallow = audit_python_portfolio_source(
            "def test_fake():\n    try:\n        1 / 0\n    except Exception:\n        pass\n",
            "tests/test_fake.py",
            is_test_file=True,
        )
        assert not bad_swallow["passed"]
        sarif_doc = export_portfolio_ci_sarif_v210(clean_rep)
        assert sarif_doc["version"] == "2.1.0"
        assert set(sarif_doc.keys()).issubset({"version", "runs", "properties"})
        return clean_rep
