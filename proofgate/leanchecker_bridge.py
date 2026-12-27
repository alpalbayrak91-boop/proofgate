# SPDX-License-Identifier: MIT
"""Official Lean 4 C++ independent kernel replay bridge (lean -R + leanchecker).

Combines static AST/spec-faithfulness verification with Lean's external C++ .olean
kernel checker (`leanchecker`, equivalent to SafeVerify / lean4checker replay defense)
while preserving ProofGate's zero-dependency runtime core and zero-chr(36) standard.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
from typing import Any, Dict, List, Optional, Tuple


@dataclass(frozen=True)
class LeanToolchain:
    lean_bin: str
    leanchecker_bin: str
    stdlib_dir: str
    toolchain_name: str


@dataclass(frozen=True)
class KernelReplayResult:
    verdict: str  # 'ACCEPT' | 'REJECT' | 'SKIPPED_NO_TOOLCHAIN'
    primary_code: str
    violations: List[str]
    lean_rc: Optional[int]
    leanchecker_rc: Optional[int]
    fresh: bool
    toolchain: Optional[str] = None
    findings: List[Dict[str, Any]] = field(default_factory=list)
    stdout_excerpt: str = ""
    stderr_excerpt: str = ""
    stdout_full: str = ""
    static_gate: Optional[Dict[str, Any]] = None
    worker_threads: int = 1
    effective_timeout_sec: Optional[int] = None
    timed_out: bool = False
    file_sha256: str = ""
    file_bytes: int = 0

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)



ALLOWED_STANDARD_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

KERNEL_TRUST_AXIOMS: frozenset[str] = frozenset({
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "Lean.ofReduceNat",
})

_PRINT_AXIOMS_RE = re.compile(
    r"^(?:info:\s*|(?:[^\n:]+:\d+:\d+:\s*(?:info:\s*)?))?'((?:\u00ab[^\u00ab\u00bb]+\u00bb|[^\n])+?)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]",
    re.MULTILINE,
)
_COMPILER_SORRY_WARN_RE = re.compile(
    r"warning:\s*declaration\s+uses\s+[`']sorry[`']",
    re.IGNORECASE,
)
_LIVE_AXIOM_DECL_RE = re.compile(
    r"(?:^|[;\n])\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\b"
)
_LIVE_SORRY_TOKEN_RE = re.compile(r"(?<![\w'.])(?:sorry|admit)(?![\w'])|_root_\s*\.\s*sorryAx|(?<![\w'.])sorryAx(?![\w'])")
_LIVE_NATIVE_DECIDE_RE = re.compile(r"(?<![\w'])native_decide(?![\w'])")


def _strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean 4 line comments, nested block comments, and string literals preserving newlines."""
    out: List[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_str:
            if ch == chr(92) and i + 1 < n:
                if nxt == "\n":
                    out.append("\n")
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append(" ")
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def audit_kernel_replay_axioms(
    stdout_text: str,
    stderr_text: str = "",
    *,
    source_text: str = "",
    allowed_axioms: frozenset[str] = ALLOWED_STANDARD_AXIOMS,
) -> Tuple[List[str], List[Dict[str, Any]], List[str]]:
    """Audit Lean kernel replay stdout/stderr and live source against the standard axiom whitelist."""
    violations: List[str] = []
    findings: List[Dict[str, Any]] = []
    rejected_axioms: List[str] = []

    def _add(code: str, msg: str, line: int = 1, axiom_name: Optional[str] = None) -> None:
        if code not in violations:
            violations.append(code)
        if axiom_name and axiom_name not in rejected_axioms:
            rejected_axioms.append(axiom_name)
        findings.append({"code": code, "line": line, "col": 1, "message": msg})

    combined = (stdout_text or "") + "\n" + (stderr_text or "")
    for m in _PRINT_AXIOMS_RE.finditer(combined):
        decl_name = m.group(1).strip()
        raw_list = m.group(2)
        axioms = [tok.strip() for tok in raw_list.split(",") if tok.strip()]
        for ax in axioms:
            if ax in allowed_axioms:
                continue
            if ax == "sorryAx" or ax.endswith(".sorryAx"):
                _add(
                    "REJECT_SORRYAX",
                    f"Declaration '{decl_name}' depends on forbidden sorry axiom '{ax}'.",
                    axiom_name=ax,
                )
            elif ax in KERNEL_TRUST_AXIOMS or "._native.native_decide." in ax:
                _add(
                    "REJECT_KERNEL_TRUST_AXIOM",
                    f"Declaration '{decl_name}' depends on compiler-trust axiom '{ax}'.",
                    axiom_name=ax,
                )
            else:
                _add(
                    "REJECT_CUSTOM_AXIOM",
                    f"Declaration '{decl_name}' depends on non-standard axiom '{ax}'.",
                    axiom_name=ax,
                )

    if _COMPILER_SORRY_WARN_RE.search(combined):
        _add(
            "REJECT_SORRYAX",
            "Lean compiler emitted a sorry declaration warning during kernel replay.",
            axiom_name="sorryAx",
        )

    if source_text:
        code_only = _strip_lean_comments_and_strings(source_text)
        m_ax = _LIVE_AXIOM_DECL_RE.search(code_only)
        if m_ax:
            line_no = code_only[: m_ax.start()].count("\n") + 1
            _add(
                "REJECT_CUSTOM_AXIOM_DECL",
                "Lean source declares a custom axiom outside the standard kernel whitelist.",
                line=line_no,
            )
        for m_sr in _LIVE_SORRY_TOKEN_RE.finditer(code_only):
            line_start = code_only.rfind(chr(10), 0, m_sr.start()) + 1
            line_end = code_only.find(chr(10), m_sr.end())
            line_str = code_only[line_start : (len(code_only) if line_end == -1 else line_end)].lstrip()
            if m_sr.group(0) == "sorryAx" and line_str.startswith("|"):
                continue
            line_no = code_only[: m_sr.start()].count(chr(10)) + 1
            _add(
                "REJECT_SORRYAX",
                f"Lean source contains live incomplete proof token '{m_sr.group(0)}'.",
                line=line_no,
                axiom_name="sorryAx",
            )
            break
        m_nd = _LIVE_NATIVE_DECIDE_RE.search(code_only)
        if m_nd:
            line_no = code_only[: m_nd.start()].count("\n") + 1
            _add(
                "REJECT_KERNEL_TRUST_AXIOM",
                "Lean source invokes native_decide bypassing kernel reduction.",
                line=line_no,
            )

    return violations, findings, rejected_axioms


def _version_sort_key(path: pathlib.Path) -> Tuple[int, Tuple[int, ...]]:
    is_stable = 0 if re.search(r"-(rc|alpha|beta)\d*", path.name, re.I) else 1
    nums = [int(x) for x in re.findall(r"\d+", path.name)]
    return (is_stable, tuple(nums) if nums else (0,))


def discover_lean_toolchain() -> Optional[LeanToolchain]:
    """Auto-discover matching Lean 4 `lean`, `leanchecker`, and stdlib directory."""
    env_lean = os.environ.get("LEAN_BIN")
    env_chk = os.environ.get("LEANCHECKER_BIN")
    if env_lean and env_chk and pathlib.Path(env_lean).is_file() and pathlib.Path(env_chk).is_file():
        tc_root = pathlib.Path(env_lean).resolve().parent.parent
        stdlib = os.environ.get("LEAN_STDLIB_DIR") or str(tc_root / "lib" / "lean")
        if pathlib.Path(stdlib).is_dir():
            return LeanToolchain(str(env_lean), str(env_chk), stdlib, tc_root.name)

    which_lean = shutil.which("lean")
    which_chk = shutil.which("leanchecker")
    if which_lean and which_chk:
        lp = pathlib.Path(which_lean).resolve()
        stdlib_cand = lp.parent.parent / "lib" / "lean"
        if stdlib_cand.is_dir():
            return LeanToolchain(str(lp), str(pathlib.Path(which_chk).resolve()), str(stdlib_cand), lp.parent.parent.name)

    elan_root = pathlib.Path(os.environ.get("ELAN_HOME") or (pathlib.Path.home() / ".elan"))
    toolchains_dir = elan_root / "toolchains"
    if toolchains_dir.is_dir():
        candidates = sorted(toolchains_dir.iterdir(), key=_version_sort_key, reverse=True)
        for tc in candidates:
            lb = tc / "bin" / "lean"
            cb = tc / "bin" / "leanchecker"
            sd = tc / "lib" / "lean"
            if lb.is_file() and cb.is_file() and sd.is_dir():
                return LeanToolchain(str(lb), str(cb), str(sd), tc.name)
    return None


def replay_lean_kernel(
    lean_path: pathlib.Path,
    *,
    fresh: bool = False,
    require_toolchain: bool = False,
    timeout_sec: Optional[int] = None,
    jobs: int = 1,
    trust_level: int = 0,
    warning_as_error: bool = True,
    static_prescan: bool = False,
    prescan_mode: str = "reject",
    prescan_halt_on_error: bool = True,
    static_prescan_mode: str = "off",
    enforce_axiom_whitelist: bool = True,
) -> KernelReplayResult:
    """Compile a standalone Lean 4 file into .olean and replay it through C++ `leanchecker`."""
    from .signed_receipt import hash_regular_file, is_strict_int

    if not is_strict_int(jobs) or jobs < 1 or jobs > 256:
        msg = f"Invalid --jobs value: {jobs!r}; must be a strict integer in 1..256."
        return KernelReplayResult(
            verdict="REJECT",
            primary_code="REJECT_KERNEL_INVALID_ARGS",
            violations=["REJECT_KERNEL_INVALID_ARGS"],
            lean_rc=None,
            leanchecker_rc=None,
            fresh=fresh,
            findings=[{"code": "REJECT_KERNEL_INVALID_ARGS", "line": 1, "col": 1, "message": msg}],
            stderr_excerpt=msg,
            worker_threads=1,
            effective_timeout_sec=None,
            timed_out=False,
        )
    if timeout_sec is not None and (not is_strict_int(timeout_sec) or timeout_sec < 1):
        msg = f"Invalid --timeout value: {timeout_sec!r}; must be a strict positive integer."
        return KernelReplayResult(
            verdict="REJECT",
            primary_code="REJECT_KERNEL_INVALID_ARGS",
            violations=["REJECT_KERNEL_INVALID_ARGS"],
            lean_rc=None,
            leanchecker_rc=None,
            fresh=fresh,
            findings=[{"code": "REJECT_KERNEL_INVALID_ARGS", "line": 1, "col": 1, "message": msg}],
            stderr_excerpt=msg,
            worker_threads=jobs,
            effective_timeout_sec=None,
            timed_out=False,
        )

    src_path = pathlib.Path(lean_path)
    if not src_path.is_file():
        msg = f"Lean source file not found: {src_path}"
        return KernelReplayResult(
            verdict="REJECT",
            primary_code="REJECT_LEAN_COMPILE",
            violations=["REJECT_LEAN_COMPILE"],
            lean_rc=None,
            leanchecker_rc=None,
            fresh=fresh,
            findings=[{"code": "REJECT_LEAN_COMPILE", "line": 1, "col": 1, "message": msg}],
            stderr_excerpt=msg,
        )

    # 2026-12-05: support both static_prescan_mode (658b5db) and static_prescan (0c08f7c)
    if static_prescan_mode not in ("off", "warn", "reject"):
        raise ValueError(
            f"Unsupported static_prescan_mode: {static_prescan_mode!r}; expected 'off', 'warn', or 'reject'."
        )
    try:
        file_sha256, file_bytes = hash_regular_file(src_path)
    except ValueError as exc:
        msg = str(exc)
        return KernelReplayResult(
            verdict="REJECT",
            primary_code="REJECT_LEAN_COMPILE",
            violations=["REJECT_LEAN_COMPILE"],
            lean_rc=None,
            leanchecker_rc=None,
            fresh=fresh,
            findings=[{"code": "REJECT_LEAN_COMPILE", "line": 1, "col": 1, "message": msg}],
            stderr_excerpt=msg,
            worker_threads=jobs,
            effective_timeout_sec=timeout_sec,
            timed_out=False,
        )
    is_olean = src_path.suffix.lower() == ".olean"
    if is_olean:
        tc = discover_lean_toolchain()
        if tc is None:
            if require_toolchain:
                msg = "Lean 4 toolchain / leanchecker binary not found while require_toolchain=True."
                return KernelReplayResult(
                    verdict="REJECT",
                    primary_code="REJECT_LEANCHECKER_REPLAY",
                    violations=["REJECT_LEANCHECKER_REPLAY"],
                    lean_rc=None,
                    leanchecker_rc=None,
                    fresh=fresh,
                    findings=[{"code": "REJECT_LEANCHECKER_REPLAY", "line": 1, "col": 1, "message": msg}],
                    stderr_excerpt=msg,
                    worker_threads=jobs,
                    effective_timeout_sec=timeout_sec,
                    timed_out=False,
                    file_sha256=file_sha256,
                    file_bytes=file_bytes,
                )
            return KernelReplayResult(
                verdict="SKIPPED_NO_TOOLCHAIN",
                primary_code="SKIPPED_NO_TOOLCHAIN",
                violations=[],
                lean_rc=None,
                leanchecker_rc=None,
                fresh=fresh,
                toolchain=None,
                findings=[],
                stderr_excerpt="Lean 4 / leanchecker not installed; kernel replay skipped.",
                worker_threads=jobs,
                effective_timeout_sec=timeout_sec,
                timed_out=False,
                file_sha256=file_sha256,
                file_bytes=file_bytes,
            )

        eff_timeout = timeout_sec if timeout_sec is not None else (240 if fresh else 90)
        with tempfile.TemporaryDirectory() as tmpdir:
            mod_name = "PgTarget"
            tmp_path = pathlib.Path(tmpdir)
            target_olean = tmp_path / f"{mod_name}.olean"
            shutil.copy2(src_path, target_olean)

            env = dict(os.environ)
            existing_lp = env.get("LEAN_PATH", "")
            env["LEAN_PATH"] = f"{tmpdir}{os.pathsep}{tc.stdlib_dir}" + (f"{os.pathsep}{existing_lp}" if existing_lp else "")
            tc_bin_dir = str(pathlib.Path(tc.lean_bin).parent)
            existing_path = env.get("PATH", "")
            env["PATH"] = f"{tc_bin_dir}{os.pathsep}{existing_path}" if existing_path else tc_bin_dir

            chk_cmd = [tc.leanchecker_bin]
            if fresh:
                chk_cmd.append("--fresh")
            chk_cmd.append(mod_name)

            try:
                k_proc = subprocess.run(
                    chk_cmd,
                    cwd=tmpdir,
                    env=env,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    stdin=subprocess.DEVNULL,
                    timeout=eff_timeout,
                )
            except (subprocess.TimeoutExpired, OSError) as _b_exc:
                _is_to = isinstance(_b_exc, subprocess.TimeoutExpired)
                msg = f"leanchecker replay timed out after {eff_timeout}s (fresh={fresh})." if _is_to else f"leanchecker execution failed: {_b_exc}"
                return KernelReplayResult(
                    verdict="REJECT",
                    primary_code="REJECT_LEANCHECKER_REPLAY",
                    violations=["REJECT_LEANCHECKER_REPLAY"],
                    lean_rc=None,
                    leanchecker_rc=None,
                    fresh=fresh,
                    toolchain=tc.toolchain_name,
                    findings=[{"code": "REJECT_LEANCHECKER_REPLAY", "line": 1, "col": 1, "message": msg}],
                    stderr_excerpt=msg,
                    worker_threads=jobs,
                    effective_timeout_sec=eff_timeout,
                    timed_out=True,
                    file_sha256=file_sha256,
                    file_bytes=file_bytes,
                )

            if k_proc.returncode != 0:
                err_msg = (k_proc.stderr or k_proc.stdout or f"leanchecker exited with status {k_proc.returncode}.").strip()
                return KernelReplayResult(
                    verdict="REJECT",
                    primary_code="REJECT_LEANCHECKER_REPLAY",
                    violations=["REJECT_LEANCHECKER_REPLAY"],
                    lean_rc=None,
                    leanchecker_rc=k_proc.returncode,
                    fresh=fresh,
                    toolchain=tc.toolchain_name,
                    findings=[{"code": "REJECT_LEANCHECKER_REPLAY", "line": 1, "col": 1, "message": err_msg[:500]}],
                    stdout_excerpt=(k_proc.stdout or "")[:800],
                    stderr_excerpt=err_msg[:800],
                    stdout_full=(k_proc.stdout or ""),
                    worker_threads=jobs,
                    effective_timeout_sec=eff_timeout,
                    timed_out=False,
                    file_sha256=file_sha256,
                    file_bytes=file_bytes,
                )

        return KernelReplayResult(
            verdict="ACCEPT",
            primary_code="KERNEL_REPLAY_ACCEPT",
            violations=[],
            lean_rc=None,
            leanchecker_rc=0,
            fresh=fresh,
            toolchain=tc.toolchain_name,
            findings=[],
            stdout_excerpt=(k_proc.stdout or "")[:800],
            stderr_excerpt="",
            stdout_full=(k_proc.stdout or ""),
            static_gate=None,
            worker_threads=jobs,
            effective_timeout_sec=eff_timeout,
            timed_out=False,
            file_sha256=file_sha256,
            file_bytes=file_bytes,
        )

    try:
        src_text = src_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        msg = f"Cannot read Lean source as UTF-8 ({src_path}): {exc}"
        return KernelReplayResult(
            verdict="REJECT",
            primary_code="REJECT_LEAN_COMPILE",
            violations=["REJECT_LEAN_COMPILE"],
            lean_rc=None,
            leanchecker_rc=None,
            fresh=fresh,
            findings=[{"code": "REJECT_LEAN_COMPILE", "line": 1, "col": 1, "message": msg}],
            stderr_excerpt=msg,
            worker_threads=jobs,
            effective_timeout_sec=timeout_sec,
            timed_out=False,
            file_sha256=file_sha256,
            file_bytes=file_bytes,
        )
    prescan_report: Optional[Dict[str, Any]] = None
    if static_prescan_mode in ("warn", "reject"):
        from .static_prescan_gate import static_prescan_lean_source

        prescan_report = static_prescan_lean_source(src_text, mode=static_prescan_mode)
        if prescan_report["compile_blocked"]:
            first_msg = (
                prescan_report["findings"][0]["message"]
                if prescan_report["findings"]
                else "Static pre-scan gate rejected Lean source before compilation."
            )
            return KernelReplayResult(
                verdict="REJECT",
                primary_code="REJECT_STATIC_PRESCAN",
                violations=list(prescan_report["violations"]),
                lean_rc=None,
                leanchecker_rc=None,
                fresh=fresh,
                toolchain=None,
                findings=list(prescan_report["findings"]),
                stderr_excerpt=first_msg[:800],
                static_gate=prescan_report,
            )
    elif static_prescan:
        from .meta_prescan_gate import prescan_lean_source

        prescan_report = prescan_lean_source(
            src_text,
            mode=prescan_mode,
            halt_on_error=prescan_halt_on_error,
        )
        if prescan_report["should_halt_compile"]:
            viol_codes = list(prescan_report["violations"])
            msg = f"Static pre-scan halted Lean 4.36.0 compilation before invoking lean: {viol_codes}"
            return KernelReplayResult(
                verdict="REJECT",
                primary_code="REJECT_STATIC_PRESCAN",
                violations=["REJECT_STATIC_PRESCAN"] + viol_codes,
                lean_rc=None,
                leanchecker_rc=None,
                fresh=fresh,
                toolchain=None,
                findings=[
                    {
                        "code": f["code"],
                        "rule_id": f["rule_id"],
                        "line": f["line"],
                        "col": f["col"],
                        "message": f["message"],
                    }
                    for f in prescan_report["findings"]
                ],
                stderr_excerpt=msg,
                static_gate=prescan_report,
            )

    tc = discover_lean_toolchain()
    if tc is None:
        if require_toolchain:
            msg = "Lean 4 toolchain / leanchecker binary not found while require_toolchain=True."
            return KernelReplayResult(
                verdict="REJECT",
                primary_code="REJECT_LEANCHECKER_REPLAY",
                violations=["REJECT_LEANCHECKER_REPLAY"],
                lean_rc=None,
                leanchecker_rc=None,
                fresh=fresh,
                findings=[{"code": "REJECT_LEANCHECKER_REPLAY", "line": 1, "col": 1, "message": msg}],
                stderr_excerpt=msg,
            )
        return KernelReplayResult(
            verdict="SKIPPED_NO_TOOLCHAIN",
            primary_code="SKIPPED_NO_TOOLCHAIN",
            violations=[],
            lean_rc=None,
            leanchecker_rc=None,
            fresh=fresh,
            toolchain=None,
            findings=[],
            stderr_excerpt="Lean 4 / leanchecker not installed; kernel replay skipped.",
        )

    eff_timeout = timeout_sec if timeout_sec is not None else (240 if fresh else 90)

    with tempfile.TemporaryDirectory() as tmpdir:
        mod_name = "PgTarget"
        tmp_path = pathlib.Path(tmpdir)
        target_lean = tmp_path / f"{mod_name}.lean"
        target_olean = tmp_path / f"{mod_name}.olean"
        target_lean.write_text(src_text, encoding="utf-8")

        env = dict(os.environ)
        existing_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = f"{tmpdir}{os.pathsep}{tc.stdlib_dir}" + (f"{os.pathsep}{existing_lp}" if existing_lp else "")
        tc_bin_dir = str(pathlib.Path(tc.lean_bin).parent)
        existing_path = env.get("PATH", "")
        env["PATH"] = f"{tc_bin_dir}{os.pathsep}{existing_path}" if existing_path else tc_bin_dir

        compile_cmd = [
            tc.lean_bin,
            "-M",
            "1024",
            "-j",
            str(jobs),
            "-R",
            tmpdir,
            "-o",
            str(target_olean),
            f"--trust={int(trust_level)}",
        ]
        if warning_as_error:
            compile_cmd.append("-DwarningAsError=true")
        compile_cmd.append(str(target_lean))

        try:
            c_proc = subprocess.run(
                compile_cmd,
                cwd=tmpdir,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                stdin=subprocess.DEVNULL,
                timeout=eff_timeout,
            )
        except (subprocess.TimeoutExpired, OSError) as _c_exc:
            _is_cto = isinstance(_c_exc, subprocess.TimeoutExpired)
            msg = f"Lean --trust={trust_level} compilation timed out after {eff_timeout}s." if _is_cto else f"Lean compiler execution failed: {_c_exc}"
            return KernelReplayResult(
                verdict="REJECT",
                primary_code="REJECT_LEAN_COMPILE",
                violations=["REJECT_LEAN_COMPILE"],
                lean_rc=None,
                leanchecker_rc=None,
                fresh=fresh,
                toolchain=tc.toolchain_name,
                findings=[{"code": "REJECT_LEAN_COMPILE", "line": 1, "col": 1, "message": msg}],
                stderr_excerpt=msg,
                worker_threads=jobs,
                effective_timeout_sec=eff_timeout,
                timed_out=True,
                file_sha256=file_sha256,
                file_bytes=file_bytes,
            )

        if c_proc.returncode != 0 or not target_olean.is_file():
            err_msg = (c_proc.stderr or c_proc.stdout or "Lean compiler returned non-zero exit status.").strip()
            line_num = 1
            col_num = 1
            m_pos = re.search(r":(\d+):(\d+):", err_msg)
            if m_pos:
                line_num = max(1, int(m_pos.group(1)))
                col_num = max(1, int(m_pos.group(2)))
            return KernelReplayResult(
                verdict="REJECT",
                primary_code="REJECT_LEAN_COMPILE",
                violations=["REJECT_LEAN_COMPILE"],
                lean_rc=c_proc.returncode,
                leanchecker_rc=None,
                fresh=fresh,
                toolchain=tc.toolchain_name,
                findings=[{"code": "REJECT_LEAN_COMPILE", "line": line_num, "col": col_num, "message": err_msg[:500]}],
                stdout_excerpt=(c_proc.stdout or "")[:800],
                stderr_excerpt=err_msg[:800],
                stdout_full=(c_proc.stdout or ""),
            )

        chk_cmd = [tc.leanchecker_bin]
        if fresh:
            chk_cmd.append("--fresh")
        chk_cmd.append(mod_name)

        try:
            k_proc = subprocess.run(
                chk_cmd,
                cwd=tmpdir,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                stdin=subprocess.DEVNULL,
                timeout=eff_timeout,
            )
        except (subprocess.TimeoutExpired, OSError) as _k_exc:
            _is_kto = isinstance(_k_exc, subprocess.TimeoutExpired)
            msg = f"leanchecker replay timed out after {eff_timeout}s (fresh={fresh})." if _is_kto else f"leanchecker execution failed: {_k_exc}"
            return KernelReplayResult(
                verdict="REJECT",
                primary_code="REJECT_LEANCHECKER_REPLAY",
                violations=["REJECT_LEANCHECKER_REPLAY"],
                lean_rc=c_proc.returncode,
                leanchecker_rc=None,
                fresh=fresh,
                toolchain=tc.toolchain_name,
                findings=[{"code": "REJECT_LEANCHECKER_REPLAY", "line": 1, "col": 1, "message": msg}],
                stderr_excerpt=msg,
                worker_threads=jobs,
                effective_timeout_sec=eff_timeout,
                timed_out=True,
                file_sha256=file_sha256,
                file_bytes=file_bytes,
            )

        if k_proc.returncode != 0:
            err_msg = (k_proc.stderr or k_proc.stdout or "leanchecker returned non-zero exit status.").strip()
            return KernelReplayResult(
                verdict="REJECT",
                primary_code="REJECT_LEANCHECKER_REPLAY",
                violations=["REJECT_LEANCHECKER_REPLAY"],
                lean_rc=c_proc.returncode,
                leanchecker_rc=k_proc.returncode,
                fresh=fresh,
                toolchain=tc.toolchain_name,
                findings=[{"code": "REJECT_LEANCHECKER_REPLAY", "line": 1, "col": 1, "message": err_msg[:500]}],
                stdout_excerpt=(k_proc.stdout or "")[:800],
                stderr_excerpt=err_msg[:800],
                stdout_full=((c_proc.stdout or "") + ((chr(10) + k_proc.stdout) if k_proc.stdout else "")),
            )

    if enforce_axiom_whitelist:
        combined_out = (c_proc.stdout or "") + ((chr(10) + k_proc.stdout) if k_proc.stdout else "")
        combined_err = (c_proc.stderr or "") + ((chr(10) + k_proc.stderr) if k_proc.stderr else "")
        ax_viols, ax_findings, _ax_rejected = audit_kernel_replay_axioms(
            combined_out,
            combined_err,
            source_text=src_text,
        )
        if ax_viols:
            err_summary = ax_findings[0]["message"] if ax_findings else "Forbidden axiom detected during kernel replay."
            return KernelReplayResult(
                verdict="REJECT",
                primary_code=ax_viols[0],
                violations=ax_viols,
                lean_rc=c_proc.returncode,
                leanchecker_rc=0,
                fresh=fresh,
                toolchain=tc.toolchain_name,
                findings=ax_findings,
                stdout_excerpt=(c_proc.stdout or "")[:800],
                stderr_excerpt=err_summary[:800],
                stdout_full=combined_out,
                static_gate=prescan_report,
            )

    return KernelReplayResult(
        verdict="ACCEPT",
        primary_code="KERNEL_REPLAY_ACCEPT",
        violations=[],
        lean_rc=c_proc.returncode,
        leanchecker_rc=0,
        fresh=fresh,
        toolchain=tc.toolchain_name,
        findings=[],
        stdout_excerpt=(c_proc.stdout or "")[:800],
        stderr_excerpt="",
        stdout_full=(c_proc.stdout or ""),
        static_gate=prescan_report,
        worker_threads=jobs,
        effective_timeout_sec=eff_timeout,
        timed_out=False,
        file_sha256=file_sha256,
        file_bytes=file_bytes,
    )
