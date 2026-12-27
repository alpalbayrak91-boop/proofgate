#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Dual-Track & O(1)-RAM Streaming LRAT / Binary-LRAT Verifier for ProofGate.

Provides:
1. Zero-dependency, fail-closed LEB128 Binary-LRAT framing validator & decoder
   (closes T04, M03 truncated trailing 0x00, and M09 non-canonical LEB128 across
   ALL tracks, including CakeML-routed large proofs).
2. Fail-closed ASCII-LRAT framing validator (closes proof_format='ascii'
   format-confusion bypasses against cake_lpr and enforces Pure-RUP policy on
   large ASCII proofs before CakeML spawn).
3. Strict fail-closed CakeML (cake_lpr / cake_lsr) verdict-boundary wrapper
   (closes silent raw_rc=0 CI fail-open while enforcing SHA-256 pins on CNF,
   proof, and optional CakeML binary hash, with qed_accept_allowed=False).
4. Unified check_lrat_dual_track(..., backend='auto|python|cake_lpr|cake_lsr')
   in-memory decision layer AND O(1)-RAM streaming pipeline
   (verify_lrat_stream_files / convert_ascii_to_blrat_file) supporting
   uncompressed, .gz, and .xz CNF and ASCII/Binary LRAT certificates beyond
   64 MiB via compact 1-bit/clause dynamic bitsets (T09 undefined & strict
   double-deletion guards, T11/T12 CNF hygiene, T14 --require-pure-rup,
   --forbid-extension-vars, and cake_lsr stdin streaming), with an optional
   on-demand C11 -O3 stream accelerator and byte-identical pure-Python fallback.
"""
from __future__ import annotations

import codecs
import gzip
import hashlib
import io
import json
import lzma
import math
import os
import re
import secrets
import shutil
import signal
import stat
import subprocess
import tempfile
import threading
import time
import zlib
from pathlib import Path
from typing import Any, BinaryIO, Dict, List, Optional, Tuple, Union

DEFAULT_MAX_BINARY_LRAT_BYTES: int = 64 * 1024 * 1024
DEFAULT_PYTHON_MAX_BYTES: int = 512 * 1024
DEFAULT_MAX_STREAM_BYTES: int = 16 * 1024 * 1024 * 1024
MAX_LRAT_CLAUSE_ID: int = 268_435_455
MAX_PURE_RUP_GUARD_VARS: int = 1_000_000
MAX_EXTENSION_VAR: int = 10_000_000
MAX_ASCII_LRAT_LINE_BYTES: int = 32 * 1024 * 1024
VERIFIED_CAKEML_TOKEN: str = "s VERIFIED UNSAT"
MAX_BACKEND_STDIO_BYTES: int = 65536
_CML_HEAP_FLAG_NEEDLE: bytes = b"--CML_HEAP_SIZE"
_DEFAULT_CML_HEAP_MIB: int = 4096
_DECOMP_CHUNK_BYTES: int = 65536
_STDIO_DRAIN_CHUNK_BYTES: int = 4096
VALID_BACKENDS = ("auto", "python", "cake_lpr", "cake_lsr")
VALID_FORMATS = ("auto", "ascii", "binary", "blrat")
VALID_ACCEL_MODES = ("auto", "c", "python")


def _sanitize_kural3(text: str) -> str:
    return text.replace(chr(36), "[CHR36]")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _is_valid_sha256_pin(pin: Any) -> bool:
    if not isinstance(pin, str) or len(pin) != 64:
        return False
    for ch in pin:
        if ch not in "0123456789abcdef":
            return False
    return True


def _sha256_file_path(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(262144)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _resolve_cake_binary(explicit_path: Optional[str], env_var: str, binary_name: str) -> Optional[str]:
    if explicit_path:
        p = Path(explicit_path)
        return str(p) if p.is_file() and os.access(str(p), os.X_OK) else None
    override = os.environ.get(env_var, "").strip()
    if override:
        p = Path(override)
        return str(p) if p.is_file() and os.access(str(p), os.X_OK) else None
    return shutil.which(binary_name)


def _parse_dimacs_clause_count(cnf_text: str) -> Optional[int]:
    for line in cnf_text.splitlines():
        s = line.strip()
        if not s or s.startswith("c"):
            continue
        if s.startswith("p "):
            toks = s.split()
            if len(toks) >= 4 and toks[1] == "cnf":
                try:
                    n_clauses = int(toks[3])
                except ValueError:
                    return None
                return n_clauses if n_clauses >= 0 else None
            return None
    return None


def _strip_compression_suffix(name_lower: str) -> Tuple[str, Optional[str]]:
    if name_lower.endswith(".gz"):
        return name_lower[:-3], "gz"
    if name_lower.endswith(".xz"):
        return name_lower[:-3], "xz"
    return name_lower, None


def _has_binary_lrat_signature(raw: bytes) -> bool:
    """Distinguish Binary-LRAT from ASCII-LRAT without false-positive on ASCII 'd <cid> ... 0'."""
    if not raw:
        return False
    if b"\x00" in raw:
        return True
    if raw[0] == ord("a"):
        return True
    if raw[0] == ord("d") and not (len(raw) >= 2 and raw[1] in (32, 9)):
        return True
    for b in raw:
        if b < 32 and b not in (9, 10, 13):
            return True
    return False


def is_binary_lrat_bytes(raw: bytes, proof_path: Optional[Path] = None) -> bool:
    if proof_path is not None:
        inner, _ = _strip_compression_suffix(proof_path.name.lower())
        if inner.endswith((".blrat", ".lsr", ".lprb")):
            return True
    return _has_binary_lrat_signature(raw)


def encode_leb128(val: int) -> bytes:
    if val < 0:
        raise ValueError("LEB128_NEGATIVE_INPUT")
    out = bytearray()
    while True:
        b = val & 0x7F
        val >>= 7
        if val:
            out.append(b | 0x80)
        else:
            out.append(b)
            break
    return bytes(out)


def map_signed_lit(x: int) -> int:
    return (2 * x) if x > 0 else (2 * (-x) + 1)


def unmap_signed_lit(u: int) -> int:
    return (u >> 1) if (u & 1) == 0 else -(u >> 1)


def decode_leb128(
    buf: bytes,
    pos: int,
    *,
    reject_non_canonical: bool = True,
) -> Tuple[Optional[int], int, Optional[str]]:
    val = 0
    shift = 0
    n = len(buf)
    while pos < n:
        b = buf[pos]
        pos += 1
        if shift == 63 and b > 1:
            return None, pos, "LEB128_OVERFLOW"
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            if reject_non_canonical and shift > 0 and b == 0:
                return None, pos, "LEB128_NON_CANONICAL"
            return val, pos, None
        shift += 7
        if shift > 63:
            return None, pos, "LEB128_OVERFLOW"
    return None, pos, "LEB128_TRUNCATED"


def ascii_lrat_to_binary(ascii_text: str) -> bytes:
    """Encode standard ASCII LRAT into canonical LEB128 Binary-LRAT."""
    out = bytearray()
    for line in ascii_text.splitlines():
        toks = line.strip().split()
        if not toks or toks[0] == "c":
            continue
        if toks[0] == "d":
            out.append(ord("d"))
            for t in toks[1:]:
                v = int(t)
                if v == 0:
                    out.append(0)
                    break
                out.extend(encode_leb128(2 * v))
        elif len(toks) >= 2 and toks[1] == "d":
            out.append(ord("d"))
            for t in toks[2:]:
                v = int(t)
                if v == 0:
                    out.append(0)
                    break
                out.extend(encode_leb128(2 * v))
        else:
            out.append(ord("a"))
            out.extend(encode_leb128(2 * int(toks[0])))
            i = 1
            while i < len(toks):
                v = int(toks[i])
                i += 1
                if v == 0:
                    out.append(0)
                    break
                out.extend(encode_leb128(map_signed_lit(v)))
            while i < len(toks):
                v = int(toks[i])
                i += 1
                if v == 0:
                    out.append(0)
                    break
                out.extend(encode_leb128(map_signed_lit(v)))
    return bytes(out)


def validate_ascii_lrat_framing(
    raw: bytes,
    *,
    require_pure_rup: bool = False,
) -> Tuple[Optional[str], Optional[str]]:
    """Fail-closed ASCII-LRAT pre-validator.

    Prevents format-confusion bypasses where a binary LRAT proof (including
    M03-truncated .blrat or renamed .lrat) is passed with proof_format='ascii'
    to cake_lpr, and enforces --require-pure-rup before spawning any backend.
    """
    if len(raw) == 0:
        return None, "ASCII_LRAT_EMPTY"
    if raw.startswith(bytes([0xEF, 0xBB, 0xBF])):
        return None, "PROOF_UTF8_BOM_FORBIDDEN"
    if _has_binary_lrat_signature(raw):
        return None, "ASCII_LRAT_FORMAT_MISMATCH_BINARY_CONTENT"
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return None, "ASCII_LRAT_INVALID_UTF8"

    if require_pure_rup:
        for line in text.splitlines():
            toks = line.strip().split()
            if not toks or toks[0] == "c" or toks[0] == "d" or (len(toks) >= 2 and toks[1] == "d"):
                continue
            try:
                sep = toks.index("0", 1)
            except ValueError:
                continue
            for h_tok in toks[sep + 1 :]:
                if h_tok == "0":
                    break
                if h_tok.startswith("-"):
                    return None, f"ASCII_LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY:step={toks[0]},hint={h_tok}"

    return text, None


def validate_binary_lrat_framing(
    raw: bytes,
    *,
    require_pure_rup: bool = False,
    max_bytes: int = DEFAULT_MAX_BINARY_LRAT_BYTES,
) -> Optional[str]:
    """Fast, allocation-light fail-closed Binary-LRAT framing pre-validator.

    Runs on ALL binary proofs before dispatching to either Python or CakeML
    backends, guaranteeing M01..M09 and M03 (truncated trailing 0x00) and
    Pure-RUP policy rejections are never bypassed by CakeML EOF tolerance.
    """
    if len(raw) == 0:
        return "BINARY_LRAT_EMPTY"
    if len(raw) > max_bytes:
        return f"BINARY_LRAT_EXCEEDS_MAX_BYTES:{len(raw)}>{max_bytes}"

    pos = 0
    n = len(raw)
    while pos < n:
        tag = raw[pos]
        pos += 1
        if tag == ord("a"):
            if pos < n and raw[pos] == 0:
                return "BINARY_LRAT_ZERO_ID"
            u_id, pos, err = decode_leb128(raw, pos)
            if err is not None or u_id is None:
                return err or "LEB128_DECODE_FAILED"
            if (u_id & 1) != 0:
                return "BINARY_LRAT_ODD_ID"
            cid = u_id >> 1
            if cid == 0:
                return "BINARY_LRAT_ZERO_ID"

            while True:
                if pos >= n:
                    return "BINARY_LRAT_TRUNCATED_LITS"
                if raw[pos] == 0:
                    pos += 1
                    break
                u, pos, err = decode_leb128(raw, pos)
                if err is not None or u is None:
                    return err or "LEB128_DECODE_FAILED"
                if (u >> 1) == 0:
                    return "BINARY_LRAT_ZERO_LIT"

            while True:
                if pos >= n:
                    return "BINARY_LRAT_TRUNCATED_HINTS"
                if raw[pos] == 0:
                    pos += 1
                    break
                u, pos, err = decode_leb128(raw, pos)
                if err is not None or u is None:
                    return err or "LEB128_DECODE_FAILED"
                if (u >> 1) == 0:
                    return "BINARY_LRAT_ZERO_HINT"
                if require_pure_rup and (u & 1) != 0:
                    h = unmap_signed_lit(u)
                    return f"BINARY_LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY:step={cid},hint={h}"
        elif tag == ord("d"):
            while True:
                if pos >= n:
                    return "BINARY_LRAT_TRUNCATED_DEL"
                if raw[pos] == 0:
                    pos += 1
                    break
                u, pos, err = decode_leb128(raw, pos)
                if err is not None or u is None:
                    return err or "LEB128_DECODE_FAILED"
                if (u & 1) != 0:
                    return "BINARY_LRAT_ODD_DEL_ID"
                if (u >> 1) == 0:
                    return "BINARY_LRAT_ZERO_DEL_ID"
        else:
            return f"BINARY_LRAT_UNKNOWN_TAG:0x{tag:02x}"

    return None


def decode_binary_lrat_to_ascii(
    raw: bytes,
    initial_last_id: int,
    *,
    require_pure_rup: bool = False,
    max_bytes: int = DEFAULT_MAX_BINARY_LRAT_BYTES,
) -> Tuple[Optional[str], Optional[str]]:
    """Fail-closed LEB128 Binary-LRAT decoder.

    Strictly requires explicit 0x00 terminators for literals, hints, and
    deletions (closing M03 EOF-accepted truncation), canonical LEB128 (M09),
    and even-encoded clause IDs.
    """
    if len(raw) == 0:
        return None, "BINARY_LRAT_EMPTY"
    if len(raw) > max_bytes:
        return None, f"BINARY_LRAT_EXCEEDS_MAX_BYTES:{len(raw)}>{max_bytes}"
    if initial_last_id < 0:
        return None, "BINARY_LRAT_INVALID_INITIAL_ID"

    pos = 0
    n = len(raw)
    lines: List[str] = []
    last_id = initial_last_id

    while pos < n:
        tag = raw[pos]
        pos += 1
        if tag == ord("a"):
            if pos < n and raw[pos] == 0:
                return None, "BINARY_LRAT_ZERO_ID"
            u_id, pos, err = decode_leb128(raw, pos)
            if err is not None or u_id is None:
                return None, err or "LEB128_DECODE_FAILED"
            if (u_id & 1) != 0:
                return None, "BINARY_LRAT_ODD_ID"
            cid = u_id >> 1
            if cid == 0:
                return None, "BINARY_LRAT_ZERO_ID"
            last_id = cid

            lits: List[int] = []
            while True:
                if pos >= n:
                    return None, "BINARY_LRAT_TRUNCATED_LITS"
                if raw[pos] == 0:
                    pos += 1
                    break
                u, pos, err = decode_leb128(raw, pos)
                if err is not None or u is None:
                    return None, err or "LEB128_DECODE_FAILED"
                if (u >> 1) == 0:
                    return None, "BINARY_LRAT_ZERO_LIT"
                lits.append(unmap_signed_lit(u))

            hints: List[int] = []
            while True:
                if pos >= n:
                    return None, "BINARY_LRAT_TRUNCATED_HINTS"
                if raw[pos] == 0:
                    pos += 1
                    break
                u, pos, err = decode_leb128(raw, pos)
                if err is not None or u is None:
                    return None, err or "LEB128_DECODE_FAILED"
                if (u >> 1) == 0:
                    return None, "BINARY_LRAT_ZERO_HINT"
                h = unmap_signed_lit(u)
                if require_pure_rup and h < 0:
                    return None, f"BINARY_LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY:step={cid},hint={h}"
                hints.append(h)

            parts = [str(cid)] + [str(x) for x in lits] + ["0"] + [str(x) for x in hints] + ["0"]
            lines.append(" ".join(parts))
        elif tag == ord("d"):
            dels: List[int] = []
            while True:
                if pos >= n:
                    return None, "BINARY_LRAT_TRUNCATED_DEL"
                if raw[pos] == 0:
                    pos += 1
                    break
                u, pos, err = decode_leb128(raw, pos)
                if err is not None or u is None:
                    return None, err or "LEB128_DECODE_FAILED"
                if (u & 1) != 0:
                    return None, "BINARY_LRAT_ODD_DEL_ID"
                did = u >> 1
                if did == 0:
                    return None, "BINARY_LRAT_ZERO_DEL_ID"
                dels.append(did)
            lines.append(f"{last_id} d " + " ".join(str(x) for x in dels) + " 0")
        else:
            return None, f"BINARY_LRAT_UNKNOWN_TAG:0x{tag:02x}"

    return "\n".join(lines) + "\n", None


def _kill_process_group(proc: subprocess.Popen[Any]) -> None:
    """Kill the entire session/process group of proc, reap proc, and wait for init to reap zombies."""
    pgid = proc.pid
    try:
        os.killpg(pgid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError, OSError):
        try:
            proc.kill()
        except (ProcessLookupError, OSError):
            pass
    try:
        proc.wait(timeout=2.0)
    except (subprocess.TimeoutExpired, OSError):
        pass
    reap_deadline = time.monotonic() + 0.35
    while time.monotonic() < reap_deadline:
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            break
        except OSError:
            break
        time.sleep(0.01)


def _check_pure_rup_guard_limits(num_vars: int, num_clauses: int) -> Optional[str]:
    """Fail-closed single-pass bound preventing multi-GB guard-CNF amplification and shifted ID overflow."""
    if num_vars > MAX_PURE_RUP_GUARD_VARS:
        return f"PURE_RUP_GUARD_VAR_LIMIT_EXCEEDED:{num_vars}>{MAX_PURE_RUP_GUARD_VARS}"
    shifted_clauses = num_clauses + (2 * max(0, num_vars))
    if shifted_clauses > MAX_LRAT_CLAUSE_ID:
        return f"PURE_RUP_GUARD_CLAUSE_LIMIT_EXCEEDED:{shifted_clauses}>{MAX_LRAT_CLAUSE_ID}"
    return None


def _write_pure_rup_guarded_cnf(
    src_cnf_p: Path,
    dst_cnf_p: Path,
    num_vars: int,
    num_clauses: int,
) -> None:
    """Build equisatisfiable Pure-RUP guard CNF in O(1) RAM.

    Appends 2*V binary guard clauses (-v V+1 0) and (+v V+1 0) at IDs M+1..M+2V.
    Combined with omitting deletions on the CakeML stream (after strict pregate
    active_bits use-after-delete validation) and shifting proof step/hint IDs > M
    by +2V, every non-RUP RAT step on any pivot in 1..V fails in cake_lsr/cake_lpr
    because (-pivot OR V+1) is permanently active and unresolved by 0 negative hints.
    """
    limit_err = _check_pure_rup_guard_limits(num_vars, num_clauses)
    if limit_err is not None:
        raise ValueError(limit_err)
    if num_vars <= 0:
        shutil.copyfile(src_cnf_p, dst_cnf_p)
        return
    guard_var = num_vars + 1
    new_clauses = num_clauses + (2 * num_vars)
    replaced_header = False
    saw_bytes = False
    last_byte = 10
    with src_cnf_p.open("rb") as fin, dst_cnf_p.open("wb") as fout:
        while True:
            line = fin.readline()
            if not line:
                break
            if not replaced_header:
                stripped = line.lstrip(b" \t")
                if stripped.startswith(b"p"):
                    hdr_bytes = f"p cnf {guard_var} {new_clauses}\n".encode("ascii")
                    fout.write(hdr_bytes)
                    saw_bytes = True
                    last_byte = 10
                    replaced_header = True
                    continue
            fout.write(line)
            saw_bytes = True
            last_byte = line[-1]
        if saw_bytes and last_byte != 10:
            fout.write(b"\n")
        buf = bytearray()
        for v in range(1, num_vars + 1):
            buf.extend(f"-{v} {guard_var} 0\n{v} {guard_var} 0\n".encode("ascii"))
            if len(buf) >= 262144:
                fout.write(buf)
                buf.clear()
        if buf:
            fout.write(buf)


def _binary_supports_cml_heap_flag(bin_path: Path) -> bool:
    """Return True if bin_path contains the CakeML basis_ffi --CML_HEAP_SIZE flag marker."""
    needle = _CML_HEAP_FLAG_NEEDLE
    overlap = len(needle) - 1
    prev_tail = b""
    try:
        with bin_path.open("rb") as fh:
            while True:
                chunk = fh.read(_DECOMP_CHUNK_BYTES)
                if not chunk:
                    return False
                window = prev_tail + chunk
                if needle in window:
                    return True
                prev_tail = window[-overlap:] if overlap > 0 else b""
    except OSError:
        return False


def _build_cml_cmd(
    target_bin: str,
    proof_args: List[str],
    cml_heap_mib: int,
) -> List[str]:
    """Build CakeML argv, prepending --CML_HEAP_SIZE=<n> when supported or non-default."""
    heap_val = max(1, int(cml_heap_mib))
    if (
        _binary_supports_cml_heap_flag(Path(target_bin))
        or int(cml_heap_mib) != _DEFAULT_CML_HEAP_MIB
    ):
        return [target_bin, f"--CML_HEAP_SIZE={heap_val}", *proof_args]
    return [target_bin, *proof_args]


def _drain_bounded_stream(
    stream: Optional[Any],
    cap_bytes: int,
    box: Dict[str, Any],
) -> None:
    """Read stream in chunks, storing at most cap_bytes and discarding overflow."""
    buf = bytearray()
    total = 0
    overflow = False
    try:
        if stream is None:
            return
        while True:
            chunk = stream.read(_STDIO_DRAIN_CHUNK_BYTES)
            if not chunk:
                break
            total += len(chunk)
            if len(buf) < cap_bytes:
                take = cap_bytes - len(buf)
                buf.extend(chunk[:take])
                if len(chunk) > take:
                    overflow = True
            else:
                overflow = True
    except (ValueError, OSError):
        pass
    finally:
        if stream is not None:
            try:
                stream.close()
            except (ValueError, OSError):
                pass
        box["bytes"] = total
        box["overflow"] = overflow
        box["text"] = bytes(buf).decode("utf-8", errors="replace").strip()



def _is_valid_positive_timeout(timeout_s: Any) -> bool:
    if isinstance(timeout_s, bool):
        return False
    try:
        val = float(timeout_s)
    except (TypeError, ValueError, OverflowError):
        return False
    return math.isfinite(val) and val > 0.0


def _run_bounded_file_backend(
    cmd: List[str],
    *,
    timeout_s: float,
    env: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    """Run a file-based backend in its own process group with bounded stdio and orphan cleanup."""
    if not _is_valid_positive_timeout(timeout_s):
        raise ValueError("INVALID_TIMEOUT_SECONDS")
    deadline = time.monotonic() + max(0.05, float(timeout_s))
    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=env,
        start_new_session=True,
    )
    out_box: Dict[str, Any] = {"bytes": 0, "overflow": False, "text": ""}
    err_box: Dict[str, Any] = {"bytes": 0, "overflow": False, "text": ""}
    out_th = threading.Thread(
        target=_drain_bounded_stream,
        args=(proc.stdout, MAX_BACKEND_STDIO_BYTES, out_box),
        daemon=True,
    )
    err_th = threading.Thread(
        target=_drain_bounded_stream,
        args=(proc.stderr, MAX_BACKEND_STDIO_BYTES, err_box),
        daemon=True,
    )
    out_th.start()
    err_th.start()
    timed_out = False
    rc: Optional[int] = None
    try:
        rem_wait = max(0.01, deadline - time.monotonic())
        try:
            rc = proc.wait(timeout=rem_wait)
        except subprocess.TimeoutExpired:
            timed_out = True
            _kill_process_group(proc)
        if not timed_out:
            grace = min(0.05, max(0.01, deadline - time.monotonic()))
            out_th.join(timeout=grace)
            err_th.join(timeout=max(0.0, grace / 2.0))
            if out_th.is_alive() or err_th.is_alive():
                rem_drain = deadline - time.monotonic()
                if rem_drain > 0:
                    out_th.join(timeout=rem_drain)
                rem_drain2 = deadline - time.monotonic()
                if rem_drain2 > 0:
                    err_th.join(timeout=rem_drain2)
                if out_th.is_alive() or err_th.is_alive():
                    timed_out = True
                    _kill_process_group(proc)
    finally:
        _kill_process_group(proc)
        out_th.join(timeout=5.0)
        err_th.join(timeout=5.0)
    return {
        "timed_out": timed_out,
        "rc": rc,
        "out": str(out_box.get("text", "")),
        "err": str(err_box.get("text", "")),
        "out_overflow": bool(out_box.get("overflow", False)),
        "err_overflow": bool(err_box.get("overflow", False)),
    }


def verify_lrat_with_cake_backend(
    backend_bin: str,
    cnf_path: Path,
    proof_path: Path,
    *,
    cnf_sha256: Optional[str] = None,
    proof_sha256: Optional[str] = None,
    cake_sha256_pin: Optional[str] = None,
    timeout_s: float = 60.0,
) -> Dict[str, Any]:
    """Fail-closed verdict-boundary wrapper for cake_lpr / cake_lsr.

    Neutralizes CakeML's raw_rc=0 exit on invalid proofs: accepts ONLY if
    returncode == 0 AND stderr.strip() == '' AND stdout.strip() == 's VERIFIED UNSAT'.
    """
    base: Dict[str, Any] = {
        "verdict": "REJECTED",
        "verified": False,
        "exit_code": 2,
        "backend": Path(backend_bin).name,
        "backend_sha256": None,
        "raw_backend_rc": None,
        "cnf_sha256": None,
        "proof_sha256": None,
        "qed_accept_allowed": False,
        "reason": "",
    }

    if not cnf_path.is_file():
        base["reason"] = "CNF_FILE_NOT_FOUND"
        return base
    if not proof_path.is_file():
        base["reason"] = "PROOF_FILE_NOT_FOUND"
        return base

    actual_cnf_sha = _sha256_file_path(cnf_path)
    actual_prf_sha = _sha256_file_path(proof_path)
    base["cnf_sha256"] = actual_cnf_sha
    base["proof_sha256"] = actual_prf_sha

    if cnf_sha256 is not None:
        if not _is_valid_sha256_pin(cnf_sha256):
            base["reason"] = "INVALID_CNF_SHA256_PIN_FORMAT"
            return base
        if actual_cnf_sha != cnf_sha256:
            base["reason"] = "CNF_SHA256_MISMATCH"
            return base

    if proof_sha256 is not None:
        if not _is_valid_sha256_pin(proof_sha256):
            base["reason"] = "INVALID_PROOF_SHA256_PIN_FORMAT"
            return base
        if actual_prf_sha != proof_sha256:
            base["reason"] = "PROOF_SHA256_MISMATCH"
            return base

    bin_p = Path(backend_bin)
    if not _is_valid_positive_timeout(timeout_s):
        base["reason"] = "INVALID_TIMEOUT_SECONDS"
        return base
    if cake_sha256_pin is not None:
        if not _is_valid_sha256_pin(cake_sha256_pin):
            base["reason"] = "INVALID_CAKE_SHA256_PIN_FORMAT"
            return base
        if not bin_p.is_file() or not os.access(str(bin_p), os.X_OK):
            base["reason"] = "BACKEND_BINARY_NOT_FOUND"
            return base
        actual_cake_sha = _sha256_file_path(bin_p)
        base["backend_sha256"] = actual_cake_sha
        if actual_cake_sha != cake_sha256_pin:
            base["reason"] = "CAKE_BINARY_SHA256_MISMATCH"
            return base
    elif bin_p.is_file():
        base["backend_sha256"] = _sha256_file_path(bin_p)

    try:
        run_meta = _run_bounded_file_backend(
            [backend_bin, str(cnf_path), str(proof_path)],
            timeout_s=timeout_s,
        )
    except FileNotFoundError:
        base["reason"] = "BACKEND_BINARY_NOT_FOUND"
        return base
    except OSError as exc:
        base["reason"] = f"BACKEND_SPAWN_FAILED:{type(exc).__name__}"
        return base

    if run_meta["timed_out"]:
        base["reason"] = "BACKEND_TIMEOUT"
        return base

    out = run_meta["out"]
    err = run_meta["err"]
    rc_val = int(run_meta["rc"] if run_meta["rc"] is not None else -1)
    base["raw_backend_rc"] = rc_val

    if run_meta["out_overflow"]:
        base["reason"] = "BACKEND_STDOUT_OVERFLOW"
        return base
    if rc_val != 0:
        base["reason"] = f"BACKEND_NONZERO_RC:{rc_val}"
        return base
    if err != "" or run_meta["err_overflow"]:
        base["reason"] = f"BACKEND_STDERR_NONEMPTY:{_sanitize_kural3((err or 'STDERR_OVERFLOW')[:80])}"
        return base
    if out != VERIFIED_CAKEML_TOKEN:
        base["reason"] = f"BACKEND_MISSING_VERIFIED_TOKEN:{_sanitize_kural3(out[:80] or 'EMPTY_STDOUT')}"
        return base

    base["verdict"] = "VERIFIED"
    base["verified"] = True
    base["exit_code"] = 0
    base["reason"] = "LRAT_VERIFIED"
    return base


def check_lrat_dual_track(
    cnf_path: Path,
    proof_path: Path,
    *,
    backend: str = "auto",
    proof_format: str = "auto",
    require_pure_rup: bool = False,
    cnf_sha256: Optional[str] = None,
    proof_sha256: Optional[str] = None,
    cake_sha256_pin: Optional[str] = None,
    python_max_bytes: int = DEFAULT_PYTHON_MAX_BYTES,
    max_binary_bytes: int = DEFAULT_MAX_BINARY_LRAT_BYTES,
    cake_lpr_bin: Optional[str] = None,
    cake_lsr_bin: Optional[str] = None,
    timeout_s: float = 60.0,
) -> Dict[str, Any]:
    """Unified fail-closed decision gate for ProofGate `check-lrat --backend auto|python|cake_lpr|cake_lsr`."""
    result: Dict[str, Any] = {
        "verdict": "REJECTED",
        "verified": False,
        "exit_code": 2,
        "requested_backend": backend,
        "selected_backend": None,
        "proof_format": None,
        "raw_backend_rc": None,
        "cnf_sha256": None,
        "proof_sha256": None,
        "qed_accept_allowed": False,
        "reason": "",
    }

    if not _is_valid_positive_timeout(timeout_s):
        result["reason"] = "INVALID_TIMEOUT_SECONDS"
        return result
    if backend not in VALID_BACKENDS:
        result["reason"] = f"INVALID_BACKEND:{backend}"
        return result
    if proof_format not in VALID_FORMATS:
        result["reason"] = f"INVALID_PROOF_FORMAT:{proof_format}"
        return result
    try:
        cnf_fd, _, actual_cnf_sha = _open_regular_fd_and_hash(cnf_path, label="CNF", max_disk_bytes=max_binary_bytes)
        with os.fdopen(cnf_fd, "rb") as cfh:
            cnf_bytes = cfh.read()
    except (OSError, ValueError) as exc:
        msg = str(exc)
        result["reason"] = "CNF_FILE_NOT_FOUND" if "No such file" in msg else msg
        return result

    try:
        prf_fd, _, actual_prf_sha = _open_regular_fd_and_hash(proof_path, label="PROOF", max_disk_bytes=max_binary_bytes)
        with os.fdopen(prf_fd, "rb") as pfh:
            prf_bytes = pfh.read()
    except (OSError, ValueError) as exc:
        msg = str(exc)
        result["reason"] = "PROOF_FILE_NOT_FOUND" if "No such file" in msg else msg
        return result

    result["cnf_sha256"] = actual_cnf_sha
    result["proof_sha256"] = actual_prf_sha

    if cnf_sha256 is not None:
        if not _is_valid_sha256_pin(cnf_sha256):
            result["reason"] = "INVALID_CNF_SHA256_PIN_FORMAT"
            return result
        if actual_cnf_sha != cnf_sha256:
            result["reason"] = "CNF_SHA256_MISMATCH"
            return result

    if proof_sha256 is not None:
        if not _is_valid_sha256_pin(proof_sha256):
            result["reason"] = "INVALID_PROOF_SHA256_PIN_FORMAT"
            return result
        if actual_prf_sha != proof_sha256:
            result["reason"] = "PROOF_SHA256_MISMATCH"
            return result

    if proof_format in ("binary", "blrat"):
        is_binary = True
    elif proof_format == "ascii":
        is_binary = False
    else:
        is_binary = is_binary_lrat_bytes(prf_bytes, proof_path)
    result["proof_format"] = "binary" if is_binary else "ascii"

    validated_ascii_text: Optional[str] = None
    if is_binary:
        framing_err = validate_binary_lrat_framing(
            prf_bytes, require_pure_rup=require_pure_rup, max_bytes=max_binary_bytes
        )
        if framing_err is not None:
            result["reason"] = framing_err
            return result
    else:
        validated_ascii_text, ascii_err = validate_ascii_lrat_framing(
            prf_bytes, require_pure_rup=require_pure_rup
        )
        if ascii_err is not None or validated_ascii_text is None:
            result["reason"] = ascii_err or "ASCII_LRAT_VALIDATION_FAILED"
            return result

    cnf_meta = validate_cnf_stream(io.BytesIO(cnf_bytes), None)
    if not cnf_meta.get("ok"):
        result["reason"] = str(cnf_meta.get("reason") or "DIMACS_HEADER_INVALID")
        return result
    num_vars = int(cnf_meta["num_vars"])
    num_clauses = int(cnf_meta["num_clauses"])

    resolved_lpr = _resolve_cake_binary(cake_lpr_bin, "PROOFGATE_CAKE_LPR_BIN", "cake_lpr")
    resolved_lsr = _resolve_cake_binary(cake_lsr_bin, "PROOFGATE_CAKE_LSR_BIN", "cake_lsr")

    selected: str
    if backend == "auto":
        if len(prf_bytes) <= python_max_bytes:
            selected = "python"
        elif is_binary and resolved_lsr is not None:
            selected = "cake_lsr"
        elif resolved_lpr is not None:
            selected = "cake_lpr"
        else:
            result["reason"] = "AUTO_BACKEND_CAKE_UNAVAILABLE"
            return result
    else:
        selected = backend

    result["selected_backend"] = selected

    if selected == "cake_lsr" and not is_binary:
        result["reason"] = "CAKE_LSR_REQUIRES_BINARY_LRAT"
        return result

    if selected == "python":
        try:
            from proofgate.lrat_checker import verify_lrat_text
        except ImportError:
            result["reason"] = "PROOFGATE_PYTHON_CHECKER_UNAVAILABLE"
            return result

        cnf_text = cnf_bytes.decode("utf-8", errors="strict")
        if is_binary:
            pre_py = pregate_blrat_stream(
                io.BytesIO(prf_bytes),
                None,
                num_vars,
                num_clauses,
                require_pure_rup=require_pure_rup,
            )
            if not pre_py["ok"]:
                result["reason"] = str(pre_py["reason"])
                return result
            ascii_proof, dec_err = decode_binary_lrat_to_ascii(
                prf_bytes,
                initial_last_id=num_clauses,
                require_pure_rup=require_pure_rup,
                max_bytes=max_binary_bytes,
            )
            if dec_err is not None or ascii_proof is None:
                result["reason"] = dec_err or "BINARY_LRAT_DECODE_FAILED"
                return result
        else:
            ascii_proof = validated_ascii_text or ""

        pg_res = verify_lrat_text(cnf_text, ascii_proof, require_pure_rup=require_pure_rup)
        if pg_res.get("verified"):
            result["verdict"] = "VERIFIED"
            result["verified"] = True
            result["exit_code"] = 0
            result["reason"] = str(pg_res.get("reason") or "LRAT_VERIFIED")
        else:
            result["reason"] = str(pg_res.get("reason") or "LRAT_REJECTED")
        return result

    target_bin = resolved_lsr if selected == "cake_lsr" else resolved_lpr
    if target_bin is None:
        result["reason"] = f"BACKEND_BINARY_NOT_FOUND:{selected}"
        return result

    with tempfile.TemporaryDirectory(prefix="pg_dual_cake_") as td_s:
        tmp_d = Path(td_s)
        os.chmod(tmp_d, 0o700)
        ver_cnf = tmp_d / "verified.cnf"
        ver_cnf.write_bytes(cnf_bytes)
        cake_cnf = ver_cnf
        shift = (2 * num_vars) if (require_pure_rup and num_vars > 0) else 0
        if require_pure_rup:
            guard_lim_err = _check_pure_rup_guard_limits(num_vars, num_clauses)
            if guard_lim_err is not None:
                result["reason"] = guard_lim_err
                return result
            cake_cnf = tmp_d / "guarded.cnf"
            _write_pure_rup_guarded_cnf(ver_cnf, cake_cnf, num_vars, num_clauses)
        cake_prf = tmp_d / "verified.blrat"
        with cake_prf.open("wb") as pout:
            if is_binary:
                pre_c = pregate_blrat_stream(
                    io.BytesIO(prf_bytes),
                    pout,
                    num_vars,
                    num_clauses,
                    require_pure_rup=require_pure_rup,
                    cake_pure_rup_id_shift=shift,
                    omit_deletions_from_out=bool(require_pure_rup),
                )
            else:
                pre_c = ascii_to_blrat_stream(
                    io.BytesIO(prf_bytes),
                    pout,
                    num_vars,
                    num_clauses,
                    require_pure_rup=require_pure_rup,
                    cake_pure_rup_id_shift=shift,
                    omit_deletions_from_out=bool(require_pure_rup),
                )
        if not pre_c["ok"] and pre_c["reason"] != "LRAT_NO_EMPTY_CLAUSE_DERIVED":
            result["reason"] = str(pre_c["reason"])
            return result

        cake_res = verify_lrat_with_cake_backend(
            target_bin,
            cake_cnf,
            cake_prf,
            cake_sha256_pin=cake_sha256_pin,
            timeout_s=timeout_s,
        )
        if cake_res["verified"] and not pre_c["ok"]:
            result["verdict"] = "REJECTED"
            result["verified"] = False
            result["exit_code"] = 2
            result["raw_backend_rc"] = cake_res["raw_backend_rc"]
            result["reason"] = str(pre_c["reason"])
            return result

    result["verdict"] = cake_res["verdict"]
    result["verified"] = cake_res["verified"]
    result["exit_code"] = cake_res["exit_code"]
    result["raw_backend_rc"] = cake_res["raw_backend_rc"]
    result["reason"] = cake_res["reason"]
    return result


# ============================================================================
# O(1)-RAM Streaming Engine (.gz / .xz / .blrat / >64 MiB + cake_lsr stdin)
# ============================================================================


class _DynamicClauseBitset:
    """Compact O(N/8)-byte dynamic 1-bit/clause tracker (~125 KB per 1M clauses)."""

    __slots__ = ("_buf",)

    def __init__(self, initial_clauses: int = 0) -> None:
        n = max(0, int(initial_clauses))
        nbytes = (n >> 3) + 1
        buf = bytearray(nbytes)
        if n >= 8:
            full = (n + 1) >> 3
            if full > 0:
                buf[:full] = b"\xff" * full
                buf[0] &= 0xFE  # bit 0 unused (clause IDs are 1-indexed)
            for cid in range(full << 3, n + 1):
                if cid >= 1:
                    buf[cid >> 3] |= 1 << (cid & 7)
        else:
            for cid in range(1, n + 1):
                buf[cid >> 3] |= 1 << (cid & 7)
        self._buf = buf

    def set(self, cid: int) -> None:
        idx = cid >> 3
        if idx >= len(self._buf):
            grow = max(idx + 1 - len(self._buf), len(self._buf), 4096)
            self._buf.extend(b"\x00" * grow)
        self._buf[idx] |= 1 << (cid & 7)

    def test(self, cid: int) -> bool:
        if cid <= 0:
            return False
        idx = cid >> 3
        if idx >= len(self._buf):
            return False
        return (self._buf[idx] & (1 << (cid & 7))) != 0

    def test_and_clear(self, cid: int) -> bool:
        if cid <= 0:
            return False
        idx = cid >> 3
        if idx >= len(self._buf):
            return False
        mask = 1 << (cid & 7)
        if (self._buf[idx] & mask) == 0:
            return False
        self._buf[idx] &= ~mask
        return True


def _open_regular_fd_and_hash(
    path: Union[Path, str],
    *,
    label: str,
    max_disk_bytes: Optional[int] = None,
) -> Tuple[int, int, str]:
    """Open regular file with O_NOFOLLOW, verify S_ISREG & size cap, hash exact FD, and rewind."""
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        err_msg = exc.strerror or str(exc)
        raise OSError(f"{label}_OPEN_FAILED:{_sanitize_kural3(err_msg)}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"{label}_NOT_REGULAR_FILE")
        cap = max_disk_bytes if max_disk_bytes is not None else DEFAULT_MAX_STREAM_BYTES
        if st.st_size > cap:
            raise ValueError(f"{label}_TOO_LARGE:{st.st_size}>{cap}")
        h = hashlib.sha256()
        total = 0
        while True:
            chunk = os.read(fd, 262144)
            if not chunk:
                break
            total += len(chunk)
            if total > cap:
                raise ValueError(f"{label}_TOO_LARGE:{total}>{cap}")
            h.update(chunk)
        os.lseek(fd, 0, os.SEEK_SET)
        return fd, total, h.hexdigest()
    except Exception:
        os.close(fd)
        raise


class _DecompressedSizeLimitError(ValueError):
    """Raised when a decompressed stream exceeds the configured byte budget."""


class _PeekableDecompStream:
    """Strict single-member gzip/xz (or raw) incremental streaming reader.

    Enforces:
    - Exact single-member boundary for gzip (RFC 1952) and xz (single stream).
    - Immediate fail-closed rejection of trailing garbage, trailing NUL padding,
      and concatenated multi-member streams.
    - Fail-closed rejection of 0-byte and truncated compressed streams.
    - Bounded backpressure + decompressed-byte budget against compression bombs.
    """

    def __init__(
        self,
        fd: int,
        comp: Optional[str],
        *,
        max_decompressed_bytes: Optional[int] = None,
        label: str = "STREAM",
    ) -> None:
        if comp not in (None, "gz", "xz"):
            os.close(fd)
            raise ValueError(f"UNSUPPORTED_COMPRESSION:{comp}")
        self._raw = os.fdopen(fd, "rb")
        self._comp = comp
        self._max_decompressed_bytes = max_decompressed_bytes
        self._label = label
        self._total_out = 0
        self._buf = bytearray()
        self._eof = False
        self._closed = False
        self._zlib_decomp: Optional[Any] = None
        self._lzma_decomp: Optional[lzma.LZMADecompressor] = None
        if comp == "gz":
            self._zlib_decomp = zlib.decompressobj(16 + zlib.MAX_WBITS)
        elif comp == "xz":
            self._lzma_decomp = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)

    def _next_max_length(self) -> int:
        if self._max_decompressed_bytes is None:
            return _DECOMP_CHUNK_BYTES
        remaining = self._max_decompressed_bytes - self._total_out
        if remaining < 0:
            return 1
        return min(_DECOMP_CHUNK_BYTES, remaining + 1)

    def _account_and_buffer(self, chunk: bytes) -> None:
        if not chunk:
            return
        self._total_out += len(chunk)
        if (
            self._max_decompressed_bytes is not None
            and self._total_out > self._max_decompressed_bytes
        ):
            raise _DecompressedSizeLimitError(
                f"{self._label}_TOO_LARGE:{self._total_out}>{self._max_decompressed_bytes}"
            )
        self._buf.extend(chunk)

    def _check_trailing_after_member(self, unused_data: bytes, *, is_gzip: bool) -> None:
        if unused_data:
            if is_gzip:
                raise gzip.BadGzipFile("GZIP_TRAILING_OR_MULTIMEMBER_BYTES")
            raise lzma.LZMAError("XZ_TRAILING_OR_MULTIMEMBER_BYTES")
        extra = self._raw.read(_DECOMP_CHUNK_BYTES)
        if extra:
            if is_gzip:
                raise gzip.BadGzipFile("GZIP_TRAILING_OR_MULTIMEMBER_BYTES")
            raise lzma.LZMAError("XZ_TRAILING_OR_MULTIMEMBER_BYTES")
        self._eof = True

    def _refill_one(self) -> None:
        if self._eof:
            return
        max_len = self._next_max_length()
        if self._comp is None:
            raw_chunk = self._raw.read(max_len)
            if not raw_chunk:
                self._eof = True
                return
            self._account_and_buffer(raw_chunk)
            return

        if self._comp == "gz":
            decomp = self._zlib_decomp
            if decomp is None:
                raise gzip.BadGzipFile("GZIP_DECOMPRESSOR_MISSING")
            if decomp.unconsumed_tail:
                inp = decomp.unconsumed_tail
            else:
                inp = self._raw.read(_DECOMP_CHUNK_BYTES)
                if not inp:
                    raise EOFError("TRUNCATED_COMPRESSED_STREAM")
            try:
                out = decomp.decompress(inp, max_len)
            except zlib.error as exc:
                raise gzip.BadGzipFile(str(exc)) from exc
            self._account_and_buffer(out)
            if decomp.eof:
                self._check_trailing_after_member(decomp.unused_data, is_gzip=True)
            return

        decomp_xz = self._lzma_decomp
        if decomp_xz is None:
            raise lzma.LZMAError("XZ_DECOMPRESSOR_MISSING")
        if decomp_xz.needs_input:
            inp = self._raw.read(_DECOMP_CHUNK_BYTES)
            if not inp:
                raise EOFError("TRUNCATED_COMPRESSED_STREAM")
        else:
            inp = b""
        out = decomp_xz.decompress(inp, max_length=max_len)
        self._account_and_buffer(out)
        if decomp_xz.eof:
            self._check_trailing_after_member(decomp_xz.unused_data, is_gzip=False)

    def _ensure(self, min_bytes: int) -> None:
        while not self._eof and len(self._buf) < min_bytes:
            self._refill_one()

    def peek(self, size: int = 4096) -> bytes:
        if size <= 0:
            return b""
        self._ensure(size)
        return bytes(self._buf[:size])

    def read(self, size: int = 262144) -> bytes:
        if size == 0:
            return b""
        if size < 0:
            while not self._eof:
                self._refill_one()
            out = bytes(self._buf)
            self._buf.clear()
            return out
        self._ensure(size)
        out = bytes(self._buf[:size])
        del self._buf[:size]
        return out

    def readline(self, max_line_bytes: int = MAX_ASCII_LRAT_LINE_BYTES) -> bytes:
        while True:
            nl = self._buf.find(b"\n")
            if nl != -1:
                if nl + 1 > max_line_bytes:
                    raise ValueError(f"LRAT_LINE_TOO_LONG:{nl + 1}>{max_line_bytes}")
                out = bytes(self._buf[: nl + 1])
                del self._buf[: nl + 1]
                return out
            if len(self._buf) > max_line_bytes:
                raise ValueError(f"LRAT_LINE_TOO_LONG:{len(self._buf)}>{max_line_bytes}")
            if self._eof:
                if self._buf:
                    out = bytes(self._buf)
                    self._buf.clear()
                    return out
                return b""
            self._refill_one()

    def close(self) -> None:
        if not self._closed:
            self._closed = True
            self._raw.close()

    def __enter__(self) -> "_PeekableDecompStream":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

_ASCII_STEP_CLEAN_BYTES = bytes([9]) + bytes(range(32, 127))
_ASCII_PRINTABLE_NONCTRL = bytes([9]) + bytes(range(32, 127)) + bytes(range(128, 256))
_LEB128_SMALL = tuple(encode_leb128(i) for i in range(65536))


def _parse_strict_ascii_decimal(tok: str, *, allow_plus: bool = False) -> Optional[int]:
    if not tok or not tok.isascii():
        return None
    if tok.isdecimal():
        return int(tok)
    c0 = tok[0]
    if c0 == "-":
        rest = tok[1:]
        if not rest.isdecimal():
            return None
        v = -int(rest)
        return None if v == 0 else v
    if allow_plus and c0 == "+":
        rest = tok[1:]
        if not rest.isdecimal():
            return None
        return int(rest)
    return None


def validate_cnf_stream(
    in_stream: Any,
    out_stream: Optional[BinaryIO] = None,
) -> Dict[str, Any]:
    """O(1)-RAM strict DIMACS CNF validator closing T11/T12/BOM/non-ASCII."""
    sha = hashlib.sha256()
    raw_bytes = 0
    first_chunk = True
    prev_cr = False
    at_sol = True
    in_comment = False
    comment_utf8 = codecs.getincrementaldecoder("utf-8")("strict")
    seen_header = False
    header_stage = 0
    tok_chars: List[str] = []

    decl_vars = -1
    decl_clauses = -1
    actual_clauses = 0
    in_clause = False
    err_reason: Optional[str] = None

    def flush_token(tok: str) -> Optional[str]:
        nonlocal header_stage, seen_header, decl_vars, decl_clauses, actual_clauses, in_clause
        if header_stage > 0:
            if header_stage == 1:
                if tok != "p":
                    return "CNF_MALFORMED_HEADER"
                header_stage = 2
            elif header_stage == 2:
                if tok != "cnf":
                    return "CNF_MALFORMED_HEADER"
                header_stage = 3
            elif header_stage in (3, 4):
                v = _parse_strict_ascii_decimal(tok, allow_plus=False)
                if v is None or v < 0:
                    return "CNF_NON_INT_HEADER"
                if v > MAX_LRAT_CLAUSE_ID:
                    return f"CNF_HEADER_LIMIT_EXCEEDED:{v}>{MAX_LRAT_CLAUSE_ID}"
                if header_stage == 3:
                    decl_vars = v
                    header_stage = 4
                else:
                    decl_clauses = v
                    header_stage = 5
                    seen_header = True
            else:
                return "CNF_MALFORMED_HEADER"
            return None

        if not seen_header:
            return "CNF_CLAUSE_BEFORE_HEADER"
        lit = _parse_strict_ascii_decimal(tok, allow_plus=False)
        if lit is None:
            return f"CNF_NON_INT_TOKEN:{_sanitize_kural3(tok[:24])}"
        if lit == 0:
            actual_clauses += 1
            in_clause = False
        else:
            al = -lit if lit < 0 else lit
            if al < 1 or al > decl_vars:
                return f"CNF_LITERAL_OUT_OF_RANGE:{lit}:nv={decl_vars}"
            in_clause = True
        return None

    while err_reason is None:
        chunk = in_stream.read(262144)
        if not chunk:
            break
        if first_chunk:
            first_chunk = False
            if chunk.startswith(bytes([0xEF, 0xBB, 0xBF])):
                err_reason = "CNF_UTF8_BOM_FORBIDDEN"
                break
        raw_bytes += len(chunk)
        sha.update(chunk)
        if out_stream is not None:
            out_stream.write(chunk)
        for b in chunk:
            if prev_cr:
                if b != 10:
                    err_reason = "CNF_BARE_CR_FORBIDDEN"
                    break
                prev_cr = False
            if b == 13:
                prev_cr = True
                continue
            if in_comment:
                if b == 10:
                    try:
                        c_dec = comment_utf8.decode(b"", final=True)
                    except UnicodeDecodeError:
                        err_reason = "CNF_INVALID_UTF8"
                        break
                    for uch in c_dec:
                        uo = ord(uch)
                        if uo in (0x0085, 0x2028, 0x2029):
                            err_reason = f"CNF_FORBIDDEN_CONTROL_CHAR:u+{uo:04x}"
                            break
                    if err_reason is not None:
                        break
                    comment_utf8.reset()
                    in_comment = False
                    at_sol = True
                    continue
                if (b < 32 and b != 9) or b == 127:
                    err_reason = f"CNF_FORBIDDEN_CONTROL_CHAR:u+{b:04x}"
                    break
                if b > 127:
                    try:
                        c_dec = comment_utf8.decode(bytes([b]), final=False)
                    except UnicodeDecodeError:
                        err_reason = "CNF_INVALID_UTF8"
                        break
                    for uch in c_dec:
                        uo = ord(uch)
                        if uo in (0x0085, 0x2028, 0x2029):
                            err_reason = f"CNF_FORBIDDEN_CONTROL_CHAR:u+{uo:04x}"
                            break
                    if err_reason is not None:
                        break
                continue
            if b > 127:
                err_reason = "CNF_INVALID_UTF8"
                break
            if (b < 32 and b not in (9, 10)) or b == 127:
                err_reason = f"CNF_FORBIDDEN_CONTROL_CHAR:u+{b:04x}"
                break
            if at_sol and b in (32, 9):
                continue
            if at_sol and b in (99, 112) and not tok_chars and header_stage == 0:
                if b == 99:
                    in_comment = True
                    at_sol = False
                    continue
                if seen_header:
                    err_reason = "CNF_DUPLICATE_HEADER"
                    break
                header_stage = 1
                at_sol = False
                tok_chars.append("p")
                continue
            if b in (9, 10, 32):
                if tok_chars:
                    tok_s = "".join(tok_chars)
                    tok_chars.clear()
                    err_reason = flush_token(tok_s)
                    if err_reason is not None:
                        break
                if b == 10:
                    if 0 < header_stage < 5:
                        err_reason = "CNF_MALFORMED_HEADER"
                        break
                    if header_stage == 5:
                        header_stage = 0
                    at_sol = True
            else:
                at_sol = False
                if len(tok_chars) >= 63:
                    err_reason = "CNF_TOKEN_TOO_LONG"
                    break
                tok_chars.append(chr(b))

    if err_reason is None and prev_cr:
        err_reason = "CNF_BARE_CR_FORBIDDEN"
    if err_reason is None and in_comment:
        try:
            c_dec = comment_utf8.decode(b"", final=True)
            for uch in c_dec:
                uo = ord(uch)
                if uo in (0x0085, 0x2028, 0x2029):
                    err_reason = f"CNF_FORBIDDEN_CONTROL_CHAR:u+{uo:04x}"
                    break
        except UnicodeDecodeError:
            err_reason = "CNF_INVALID_UTF8"
    if err_reason is None and tok_chars:
        tok_s = "".join(tok_chars)
        tok_chars.clear()
        if header_stage > 0:
            if header_stage == 4:
                v = _parse_strict_ascii_decimal(tok_s, allow_plus=False)
                if v is None or v < 0:
                    err_reason = "CNF_NON_INT_HEADER"
                elif v > MAX_LRAT_CLAUSE_ID:
                    err_reason = f"CNF_HEADER_LIMIT_EXCEEDED:{v}>{MAX_LRAT_CLAUSE_ID}"
                else:
                    decl_clauses = v
                    seen_header = True
                    header_stage = 0
            else:
                err_reason = "CNF_MALFORMED_HEADER"
        else:
            err_reason = flush_token(tok_s)
            if err_reason is None and in_clause:
                err_reason = "CNF_UNTERMINATED_CLAUSE"
    if err_reason is None and not seen_header:
        err_reason = "CNF_MISSING_HEADER"
    if err_reason is None and in_clause:
        err_reason = "CNF_UNTERMINATED_CLAUSE"
    if err_reason is None and actual_clauses != decl_clauses:
        err_reason = f"CNF_CLAUSE_COUNT_MISMATCH:declared={decl_clauses},actual={actual_clauses}"

    return {
        "ok": err_reason is None,
        "reason": err_reason if err_reason is not None else "CNF_VALID",
        "num_vars": decl_vars,
        "num_clauses": decl_clauses,
        "actual_clauses": actual_clauses,
        "raw_bytes": raw_bytes,
        "sha256": sha.hexdigest(),
    }


def ascii_to_blrat_stream(
    in_stream: Any,
    out_stream: Optional[BinaryIO],
    num_vars: int,
    num_clauses: int,
    *,
    require_pure_rup: bool = False,
    forbid_extension_vars: bool = False,
    strict_deletions: bool = False,
    cake_pure_rup_id_shift: int = 0,
    omit_deletions_from_out: bool = False,
    stop_event: Optional[threading.Event] = None,
) -> Dict[str, Any]:
    """O(1)-RAM ASCII-LRAT pre-validator and streaming Binary-LRAT encoder."""
    in_sha = hashlib.sha256()
    out_sha = hashlib.sha256()
    ascii_bytes = 0
    blrat_bytes = 0
    eff_forbid_ext = bool(forbid_extension_vars or require_pure_rup)
    max_allowed_var = num_vars if eff_forbid_ext else max(num_vars, MAX_EXTENSION_VAR)

    defined_bits = _DynamicClauseBitset(max(0, num_clauses))
    active_bits = _DynamicClauseBitset(max(0, num_clauses))

    last_step_id = max(0, num_clauses)
    add_steps = 0
    del_steps = 0
    total_hints = 0
    rat_steps = 0
    max_abs_lit = 0
    used_ext_var = False
    derived_empty = False
    err_reason: Optional[str] = None
    first_line = True

    canon_buf = bytearray()
    wire_buf = bytearray() if (cake_pure_rup_id_shift > 0 or omit_deletions_from_out) else None

    def flush_out() -> None:
        nonlocal blrat_bytes, err_reason
        if not canon_buf and (wire_buf is None or not wire_buf):
            return
        if canon_buf:
            b_canon = bytes(canon_buf)
            canon_buf.clear()
            out_sha.update(b_canon)
            blrat_bytes += len(b_canon)
        else:
            b_canon = b""
        if wire_buf is not None:
            b_wire = bytes(wire_buf)
            wire_buf.clear()
        else:
            b_wire = b_canon
        if out_stream is not None and b_wire:
            try:
                out_stream.write(b_wire)
            except (BrokenPipeError, ValueError, OSError):
                if err_reason is None:
                    err_reason = "BACKEND_PIPE_CLOSED_EARLY"

    line_no = 0
    while err_reason is None:
        if stop_event is not None and stop_event.is_set():
            err_reason = "BACKEND_STREAM_ABORTED"
            break
        try:
            raw_line = in_stream.readline(MAX_ASCII_LRAT_LINE_BYTES + 1)
        except TypeError:
            raw_line = in_stream.readline()
        if not raw_line:
            break
        if len(raw_line) > MAX_ASCII_LRAT_LINE_BYTES:
            err_reason = "LRAT_LINE_TOO_LONG"
            break
        line_no += 1
        if first_line:
            first_line = False
            if raw_line.startswith(bytes([0xEF, 0xBB, 0xBF])):
                err_reason = "PROOF_UTF8_BOM_FORBIDDEN"
                break
        ascii_bytes += len(raw_line)
        in_sha.update(raw_line)

        if raw_line.endswith(b"\r\n"):
            body = raw_line[:-2]
        elif raw_line.endswith(b"\n"):
            body = raw_line[:-1]
        elif raw_line.endswith(b"\r"):
            err_reason = "LRAT_BARE_CR_FORBIDDEN"
            break
        else:
            body = raw_line

        if b"\r" in body:
            err_reason = "LRAT_BARE_CR_FORBIDDEN"
            break

        stripped = body.strip(b" \t")
        if stripped.startswith(b"c"):
            ctrl_rem = body.translate(None, _ASCII_PRINTABLE_NONCTRL)
            if ctrl_rem:
                err_reason = f"LRAT_FORBIDDEN_CONTROL_CHAR:u+{ctrl_rem[0]:04x}"
                break
            if not body.isascii():
                try:
                    c_txt = body.decode("utf-8", errors="strict")
                except UnicodeDecodeError:
                    err_reason = "PROOF_INVALID_UTF8"
                    break
                for uo in (0x0085, 0x2028, 0x2029):
                    if chr(uo) in c_txt:
                        err_reason = f"LRAT_FORBIDDEN_CONTROL_CHAR:u+{uo:04x}"
                        break
                if err_reason is not None:
                    break
            continue

        bad_rem = body.translate(None, _ASCII_STEP_CLEAN_BYTES)
        if bad_rem:
            b0_bad = bad_rem[0]
            if b0_bad > 127:
                err_reason = "PROOF_INVALID_UTF8"
            else:
                err_reason = f"LRAT_FORBIDDEN_CONTROL_CHAR:u+{b0_bad:04x}"
            break

        if not stripped:
            continue

        toks = stripped.decode("ascii").split()

        is_del = False
        del_start = 0
        if toks[0] == "d":
            is_del = True
            del_start = 1
        elif len(toks) >= 2 and toks[1] == "d":
            pid = _parse_strict_ascii_decimal(toks[0], allow_plus=False)
            if pid is None or pid <= 0:
                err_reason = f"LRAT_INVALID_DELETE_STEP_ID:line={line_no}"
                break
            if pid > MAX_LRAT_CLAUSE_ID:
                err_reason = f"LRAT_STEP_ID_OVERFLOW:line={line_no},step={pid}"
                break
            is_del = True
            del_start = 2

        if is_del:
            rec_canon = bytearray([ord("d")])
            saw_zero = False
            for idx in range(del_start, len(toks)):
                t = toks[idx]
                if saw_zero:
                    err_reason = f"ASCII_LRAT_TRAILING_TOKENS:line={line_no}"
                    break
                did = _parse_strict_ascii_decimal(t, allow_plus=False)
                if did is None or did < 0:
                    err_reason = f"LRAT_INVALID_DELETE_CID:line={line_no}"
                    break
                if did == 0:
                    rec_canon.append(0)
                    del_steps += 1
                    saw_zero = True
                else:
                    if did > MAX_LRAT_CLAUSE_ID or not defined_bits.test(did):
                        err_reason = (
                            "DANGLING_OR_DOUBLE_DELETION"
                            if strict_deletions
                            else f"LRAT_DELETE_UNDEFINED_CLAUSE_ID:line={line_no},cid={did}"
                        )
                        break
                    was_active = active_bits.test_and_clear(did)
                    if strict_deletions and not was_active:
                        err_reason = "DANGLING_OR_DOUBLE_DELETION"
                        break
                    rec_canon.extend(encode_leb128(did << 1))
            if err_reason is None and not saw_zero:
                err_reason = f"LRAT_MISSING_ZERO_TERMINATOR:line={line_no}"
            if err_reason is None:
                canon_buf.extend(rec_canon)
                if wire_buf is not None and not omit_deletions_from_out:
                    res_wire = bytearray([ord("d")])
                    for idx in range(del_start, len(toks)):
                        did = int(toks[idx], 10)
                        if did == 0:
                            res_wire.append(0)
                            break
                        d_out = (did + cake_pure_rup_id_shift) if (cake_pure_rup_id_shift > 0 and did > num_clauses) else did
                        if d_out > MAX_LRAT_CLAUSE_ID:
                            err_reason = f"LRAT_DELETE_ID_OVERFLOW:line={line_no},cid={did}"
                            break
                        res_wire.extend(encode_leb128(d_out << 1))
                    if err_reason is None:
                        wire_buf.extend(res_wire)
        else:
            if toks[-1] != "0":
                err_reason = f"LRAT_MISSING_ZERO_TERMINATOR:line={line_no}"
                break
            sid = _parse_strict_ascii_decimal(toks[0], allow_plus=False)
            if sid is None or sid <= 0:
                err_reason = f"LRAT_NON_INT_STEP_ID:line={line_no}"
                break
            if derived_empty:
                err_reason = f"LRAT_TRAILING_STEP_AFTER_EMPTY_CLAUSE:line={line_no},step={sid}"
                break
            if sid > MAX_LRAT_CLAUSE_ID or (cake_pure_rup_id_shift > 0 and (sid + cake_pure_rup_id_shift) > MAX_LRAT_CLAUSE_ID):
                err_reason = f"LRAT_STEP_ID_OVERFLOW:line={line_no},step={sid}"
                break
            if sid <= last_step_id:
                err_reason = f"LRAT_NON_MONOTONE_STEP_ID:line={line_no},step={sid},max_id={last_step_id}"
                break

            rec_canon = bytearray([ord("a")])
            rec_canon.extend(encode_leb128(sid << 1))
            rec_wire = None
            if wire_buf is not None:
                rec_wire = bytearray([ord("a")])
                rec_wire.extend(encode_leb128((sid + cake_pure_rup_id_shift) << 1))

            stage = 0
            cur_lits = 0
            cur_rat = False
            act_buf = active_bits._buf
            act_len = len(act_buf)
            leb_small = _LEB128_SMALL
            for idx in range(1, len(toks)):
                t = toks[idx]
                if stage == 2:
                    err_reason = f"LRAT_EXTRA_ZERO_IN_HINTS:line={line_no}"
                    break
                if t.isdecimal():
                    val = int(t)
                elif t[0] == "-" and t[1:].isdecimal():
                    val = -int(t[1:])
                    if val == 0:
                        err_reason = (
                            f"LRAT_NON_INT_LITERAL:line={line_no}"
                            if stage == 0
                            else f"LRAT_NON_INT_HINT:line={line_no}"
                        )
                        break
                else:
                    err_reason = (
                        f"LRAT_NON_INT_LITERAL:line={line_no}"
                        if stage == 0
                        else f"LRAT_NON_INT_HINT:line={line_no}"
                    )
                    break
                if stage == 0:
                    if val == 0:
                        rec_canon.append(0)
                        if rec_wire is not None:
                            rec_wire.append(0)
                        stage = 1
                    else:
                        if val > 0:
                            al = val
                            u_lit = val << 1
                        else:
                            al = -val
                            u_lit = (al << 1) | 1
                        if al > max_abs_lit:
                            max_abs_lit = al
                        if al > num_vars:
                            used_ext_var = True
                        if al > max_allowed_var:
                            err_reason = (
                                "EXTENSION_VAR_FORBIDDEN"
                                if forbid_extension_vars and not require_pure_rup
                                else f"LRAT_LITERAL_OUT_OF_RANGE:line={line_no},lit={val},nv={num_vars}"
                            )
                            break
                        cur_lits += 1
                        enc_lit = leb_small[u_lit] if u_lit < 65536 else encode_leb128(u_lit)
                        rec_canon.extend(enc_lit)
                        if rec_wire is not None:
                            rec_wire.extend(enc_lit)
                else:
                    if val == 0:
                        rec_canon.append(0)
                        if rec_wire is not None:
                            rec_wire.append(0)
                        stage = 2
                    else:
                        if val > 0:
                            abs_h = val
                            u_h = val << 1
                        else:
                            cur_rat = True
                            if require_pure_rup:
                                err_reason = f"LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY:line={line_no},step={sid}"
                                break
                            abs_h = -val
                            u_h = (abs_h << 1) | 1
                        h_idx = abs_h >> 3
                        if abs_h > MAX_LRAT_CLAUSE_ID or h_idx >= act_len or (act_buf[h_idx] & (1 << (abs_h & 7))) == 0:
                            err_reason = f"LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE:step={sid},hint={val}"
                            break
                        total_hints += 1
                        rec_canon.extend(leb_small[u_h] if u_h < 65536 else encode_leb128(u_h))
                        if rec_wire is not None:
                            h_mag_out = (abs_h + cake_pure_rup_id_shift) if (cake_pure_rup_id_shift > 0 and abs_h > num_clauses) else abs_h
                            if h_mag_out > MAX_LRAT_CLAUSE_ID:
                                err_reason = f"LRAT_HINT_ID_OVERFLOW:line={line_no},step={sid},hint={val}"
                                break
                            u_w = (h_mag_out << 1) | (1 if val < 0 else 0)
                            rec_wire.extend(leb_small[u_w] if u_w < 65536 else encode_leb128(u_w))
            if err_reason is None and stage != 2:
                err_reason = (
                    f"LRAT_MISSING_HINT_SECTION:line={line_no}"
                    if stage == 1 and toks[-1] == "0"
                    else f"LRAT_MISSING_ZERO_TERMINATOR:line={line_no}"
                )
            if err_reason is None:
                last_step_id = sid
                defined_bits.set(sid)
                active_bits.set(sid)
                add_steps += 1
                if cur_rat:
                    rat_steps += 1
                if cur_lits == 0:
                    derived_empty = True
                canon_buf.extend(rec_canon)
                if wire_buf is not None and rec_wire is not None:
                    wire_buf.extend(rec_wire)

        if err_reason is None and len(canon_buf) >= 262144:
            flush_out()

    if err_reason is None and not derived_empty:
        err_reason = "LRAT_NO_EMPTY_CLAUSE_DERIVED"

    if err_reason is None:
        flush_out()
    if err_reason is None and out_stream is not None:
        try:
            out_stream.flush()
        except (BrokenPipeError, ValueError, OSError):
            err_reason = "BACKEND_PIPE_CLOSED_EARLY"

    return {
        "ok": err_reason is None,
        "reason": err_reason if err_reason is not None else "BLRAT_CONVERT_OK",
        "ascii_bytes": ascii_bytes,
        "blrat_bytes": blrat_bytes,
        "ascii_sha256": in_sha.hexdigest(),
        "blrat_sha256": out_sha.hexdigest(),
        "add_steps": add_steps,
        "delete_steps": del_steps,
        "total_hints": total_hints,
        "rat_steps": rat_steps,
        "max_abs_lit": max_abs_lit,
        "extension_vars_used": used_ext_var,
        "derived_empty_clause": derived_empty,
    }


_ALL_ODD_BYTES = bytes(range(1, 256, 2))
_TBL_LEB_CLASS = bytes([0, 1] + [2] * 126 + [3] * 128)

# Zero-backtracking negative scanners on zero-free slices S = buf[a:b] (where buf[b] == 0):
# Given buf[b - 1] < 128, S is a sequence of canonical <=64-bit LEB128 ints with val >= 2
# iff buf[a] != 1 and _RE_BAD_VAL_LT2_OR_OVF.search(buf, a, b) is None.
_RE_BAD_VAL_LT2_OR_OVF = re.compile(rb"[\x01-\x7f]\x01|[\x80-\xff]{9}[\x02-\xff]")
_RE_ZERO_LIT_AFTER_TERM = re.compile(rb"[\x01-\x7f]\x01")
# Given buf[b - 1] < 128, S is a sequence of canonical <=64-bit EVEN LEB128 ints with val >= 2
# iff (buf[a] & 1) == 0 and _RE_BAD_ODD_OR_OVF.search(buf, a, b) is None.
_RE_BAD_ODD_OR_OVF = re.compile(
    rb"[\x01-\x7f][" + re.escape(_ALL_ODD_BYTES) + rb"]|[\x80-\xff]{9}[\x02-\xff]"
)
# Match any single canonical LEB128 integer inside a zero-free slice
_RE_SINGLE_LEB128 = re.compile(rb"[\x80-\xff]*[\x01-\x7f]")
_RE_MULTI_BYTE_LEB128 = re.compile(rb"[\x80-\xff]+[\x01-\x7f]")
_RE_3PLUS_BYTE_LEB128 = re.compile(rb"[\x80-\xff]{2,}[\x01-\x7f]")


def _pregate_diagnose_bytes(
    buf: Union[bytes, bytearray],
    num_vars: int,
    last_step_id: int,
    defined_bits: _DynamicClauseBitset,
    active_bits: Optional[_DynamicClauseBitset],
    *,
    require_pure_rup: bool,
    eff_forbid_ext: bool,
    strict_deletions: bool,
) -> str:
    """Exact byte-by-byte diagnostic state machine invoked ONLY on a rejected record."""
    st = 0
    acc = 0
    shift = 0
    cur_cid = 0
    for b in buf:
        if st == 0:
            if b == 97:
                st = 1
                acc = 0
                shift = 0
            elif b == 100:
                st = 6
            else:
                return f"BINARY_LRAT_UNKNOWN_TAG:0x{b:02x}"
        elif st == 1:
            if shift == 0 and b == 0:
                return "BINARY_LRAT_ZERO_ID"
            if shift == 63 and b > 1:
                return "LEB128_OVERFLOW"
            acc |= (b & 0x7F) << shift
            if (b & 0x80) == 0:
                if shift > 0 and b == 0:
                    return "LEB128_NON_CANONICAL"
                if (acc & 1) != 0:
                    return "BINARY_LRAT_ODD_ID"
                cid = acc >> 1
                if cid == 0 or cid <= last_step_id:
                    return "STEP_ID_NOT_MONOTONE"
                last_step_id = cid
                cur_cid = cid
                st = 2
            else:
                shift += 7
                if shift > 63:
                    return "LEB128_OVERFLOW"
        elif st == 2:
            if b == 0:
                st = 4
            else:
                acc = b & 0x7F
                if (b & 0x80) == 0:
                    mag = acc >> 1
                    if mag == 0:
                        return "BINARY_LRAT_ZERO_LIT"
                    if mag > num_vars and eff_forbid_ext:
                        return "EXTENSION_VAR_FORBIDDEN"
                else:
                    shift = 7
                    st = 3
        elif st == 3:
            if shift == 63 and b > 1:
                return "LEB128_OVERFLOW"
            acc |= (b & 0x7F) << shift
            if (b & 0x80) == 0:
                if b == 0:
                    return "LEB128_NON_CANONICAL"
                mag = acc >> 1
                if mag == 0:
                    return "BINARY_LRAT_ZERO_LIT"
                if mag > num_vars and eff_forbid_ext:
                    return "EXTENSION_VAR_FORBIDDEN"
                st = 2
            else:
                shift += 7
                if shift > 63:
                    return "LEB128_OVERFLOW"
        elif st == 4:
            if b == 0:
                st = 0
            else:
                acc = b & 0x7F
                if (b & 0x80) == 0:
                    mag = acc >> 1
                    if mag == 0:
                        return "BINARY_LRAT_ZERO_HINT"
                    if (acc & 1) != 0 and require_pure_rup:
                        h = unmap_signed_lit(acc)
                        return f"BINARY_LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY:step={cur_cid},hint={h}"
                else:
                    shift = 7
                    st = 5
        elif st == 5:
            if shift == 63 and b > 1:
                return "LEB128_OVERFLOW"
            acc |= (b & 0x7F) << shift
            if (b & 0x80) == 0:
                if b == 0:
                    return "LEB128_NON_CANONICAL"
                mag = acc >> 1
                if mag == 0:
                    return "BINARY_LRAT_ZERO_HINT"
                if (acc & 1) != 0 and require_pure_rup:
                    h = unmap_signed_lit(acc)
                    return f"BINARY_LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY:step={cur_cid},hint={h}"
                st = 4
            else:
                shift += 7
                if shift > 63:
                    return "LEB128_OVERFLOW"
        elif st == 6:
            if b == 0:
                st = 0
            else:
                acc = b & 0x7F
                if (b & 0x80) == 0:
                    if (acc & 1) != 0:
                        return "BINARY_LRAT_ODD_DEL_ID"
                    did = acc >> 1
                    if did == 0:
                        return "BINARY_LRAT_ZERO_DEL_ID"
                    if not defined_bits.test(did):
                        return (
                            "DANGLING_OR_DOUBLE_DELETION"
                            if strict_deletions
                            else f"LRAT_DELETE_UNDEFINED_CLAUSE_ID:cid={did}"
                        )
                    if active_bits is not None and not active_bits.test(did):
                        return "DANGLING_OR_DOUBLE_DELETION"
                else:
                    shift = 7
                    st = 7
        elif st == 7:
            if shift == 63 and b > 1:
                return "LEB128_OVERFLOW"
            acc |= (b & 0x7F) << shift
            if (b & 0x80) == 0:
                if b == 0:
                    return "LEB128_NON_CANONICAL"
                if (acc & 1) != 0:
                    return "BINARY_LRAT_ODD_DEL_ID"
                did = acc >> 1
                if did == 0:
                    return "BINARY_LRAT_ZERO_DEL_ID"
                if not defined_bits.test(did):
                    return (
                        "DANGLING_OR_DOUBLE_DELETION"
                        if strict_deletions
                        else f"LRAT_DELETE_UNDEFINED_CLAUSE_ID:cid={did}"
                    )
                if active_bits is not None and not active_bits.test(did):
                    return "DANGLING_OR_DOUBLE_DELETION"
                st = 6
            else:
                shift += 7
                if shift > 63:
                    return "LEB128_OVERFLOW"
    if st in (1, 3, 5, 7):
        return "LEB128_TRUNCATED"
    if st == 2:
        return "BINARY_LRAT_TRUNCATED_LITS"
    if st == 4:
        return "BINARY_LRAT_TRUNCATED_HINTS"
    if st == 6:
        return "BINARY_LRAT_TRUNCATED_DEL"
    return "BINARY_LRAT_MALFORMED"


def pregate_blrat_stream(
    in_stream: Any,
    out_stream: Optional[BinaryIO],
    num_vars: int,
    num_clauses: int,
    *,
    require_pure_rup: bool = False,
    forbid_extension_vars: bool = False,
    strict_deletions: bool = False,
    cake_pure_rup_id_shift: int = 0,
    omit_deletions_from_out: bool = False,
    stop_event: Optional[threading.Event] = None,
) -> Dict[str, Any]:
    """O(1)-RAM Fail-Closed Binary-LRAT Framing & Policy Pre-Gate (M01..M10, T09, T14, M15)."""
    sha = hashlib.sha256()
    blrat_bytes = 0
    eff_forbid_ext = bool(forbid_extension_vars or require_pure_rup)
    max_allowed_var = num_vars if eff_forbid_ext else max(num_vars, MAX_EXTENSION_VAR)

    defined_bits = _DynamicClauseBitset(max(0, num_clauses))
    active_bits = _DynamicClauseBitset(max(0, num_clauses))
    diag_active = active_bits if strict_deletions else None

    last_step_id = max(0, num_clauses)
    add_steps = 0
    del_steps = 0
    total_hints = 0
    rat_steps = 0
    max_abs_lit = 0
    used_ext_var = False
    derived_empty = False
    err_reason: Optional[str] = None
    rewrite_wire = bool(cake_pure_rup_id_shift > 0 or omit_deletions_from_out)

    rem = bytearray()
    wire_out = bytearray() if (rewrite_wire and out_stream is not None) else None
    max_record_hold_bytes = 16 * 1024 * 1024
    re_bad_odd = _RE_BAD_ODD_OR_OVF
    re_multi = _RE_3PLUS_BYTE_LEB128 if num_vars >= 8191 else _RE_MULTI_BYTE_LEB128
    re_single = _RE_SINGLE_LEB128

    rec_iter = 0
    while err_reason is None:
        if stop_event is not None and stop_event.is_set():
            err_reason = "BACKEND_STREAM_ABORTED"
            break
        chunk = in_stream.read(65536 if stop_event is not None else 262144)
        if not chunk:
            break
        blrat_bytes += len(chunk)
        sha.update(chunk)
        rem.extend(chunk)
        cls = bytes(rem).translate(_TBL_LEB_CLASS)

        pos = 0
        n = len(rem)
        while pos < n:
            rec_iter += 1
            if (rec_iter & 511) == 0 and stop_event is not None and stop_event.is_set():
                err_reason = "BACKEND_STREAM_ABORTED"
                break
            tag = rem[pos]
            if tag == 97:  # 'a'
                if derived_empty:
                    err_reason = "BINARY_LRAT_TRAILING_RECORD_AFTER_EMPTY_CLAUSE"
                    break
                z1 = rem.find(0, pos + 1)
                if z1 < 0:
                    if n - pos > max_record_hold_bytes:
                        err_reason = _pregate_diagnose_bytes(
                            rem[pos:], num_vars, last_step_id, defined_bits, diag_active,
                            require_pure_rup=require_pure_rup, eff_forbid_ext=eff_forbid_ext,
                            strict_deletions=strict_deletions,
                        )
                    break
                z2 = rem.find(0, z1 + 1)
                if z2 < 0:
                    if n - pos > max_record_hold_bytes:
                        err_reason = _pregate_diagnose_bytes(
                            rem[pos:], num_vars, last_step_id, defined_bits, diag_active,
                            require_pure_rup=require_pure_rup, eff_forbid_ext=eff_forbid_ext,
                            strict_deletions=strict_deletions,
                        )
                    break

                p = pos + 1
                if p >= z1:
                    err_reason = "BINARY_LRAT_ZERO_ID"
                    break
                b0 = rem[p]
                if b0 < 128:
                    acc = b0
                    p += 1
                else:
                    acc = b0 & 0x7F
                    shift = 7
                    p += 1
                    bad_id = False
                    while True:
                        if p >= z1:
                            bad_id = True
                            break
                        bb = rem[p]
                        p += 1
                        if shift == 63 and bb > 1:
                            bad_id = True
                            break
                        acc |= (bb & 0x7F) << shift
                        if bb < 128:
                            if bb == 0:
                                bad_id = True
                            break
                        shift += 7
                        if shift > 63:
                            bad_id = True
                            break
                    if bad_id:
                        err_reason = _pregate_diagnose_bytes(
                            rem[pos : z2 + 1], num_vars, last_step_id, defined_bits, diag_active,
                            require_pure_rup=require_pure_rup, eff_forbid_ext=eff_forbid_ext,
                            strict_deletions=strict_deletions,
                        )
                        break

                if (acc & 1) != 0 or (acc >> 1) <= last_step_id:
                    err_reason = _pregate_diagnose_bytes(
                        rem[pos : z2 + 1], num_vars, last_step_id, defined_bits, diag_active,
                        require_pure_rup=require_pure_rup, eff_forbid_ext=eff_forbid_ext,
                        strict_deletions=strict_deletions,
                    )
                    break
                cid = acc >> 1
                if cid > MAX_LRAT_CLAUSE_ID or (cake_pure_rup_id_shift > 0 and (cid + cake_pure_rup_id_shift) > MAX_LRAT_CLAUSE_ID):
                    err_reason = f"LRAT_STEP_ID_OVERFLOW:step={cid}"
                    break

                if p == z1:
                    is_empty_clause = True
                else:
                    is_empty_clause = False
                    if rem[z1 - 1] >= 128:
                        err_reason = _pregate_diagnose_bytes(
                            rem[pos : z2 + 1], num_vars, last_step_id, defined_bits, diag_active,
                            require_pure_rup=require_pure_rup, eff_forbid_ext=eff_forbid_ext,
                            strict_deletions=strict_deletions,
                        )
                        break
                    if rem[p] == 1 or cls.find(b"\x02\x01", p, z1) != -1 or cls.find(b"\x01\x01", p, z1) != -1:
                        err_reason = "BINARY_LRAT_ZERO_LIT"
                        break

                    if num_vars >= 8191 and cls.find(b"\x03\x03", p, z1) == -1:
                        if max_abs_lit < 63:
                            max_abs_lit = 63
                    elif num_vars < 64:
                        for m_lit in re_single.finditer(rem, p, z1):
                            lb = m_lit.group(0)
                            n_lb = len(lb)
                            if n_lb == 1:
                                lval = lb[0]
                            else:
                                if n_lb > 10 or (n_lb == 10 and lb[9] > 1):
                                    err_reason = "LEB128_OVERFLOW"
                                    break
                                lval = 0
                                lsh = 0
                                for lbyte in lb:
                                    lval |= (lbyte & 0x7F) << lsh
                                    lsh += 7
                            mag = lval >> 1
                            if mag > max_abs_lit:
                                max_abs_lit = mag
                            if mag > num_vars:
                                used_ext_var = True
                            if mag > max_allowed_var:
                                err_reason = (
                                    "EXTENSION_VAR_FORBIDDEN"
                                    if eff_forbid_ext
                                    else f"LRAT_LITERAL_OUT_OF_RANGE:step={cid},mag={mag},nv={num_vars}"
                                )
                                break
                        if err_reason is not None:
                            break
                    else:
                        if max_abs_lit < 63:
                            max_abs_lit = min(num_vars, 63)
                        for m_mb in re_multi.finditer(rem, p, z1):
                            lb = m_mb.group(0)
                            n_lb = len(lb)
                            if n_lb > 10 or (n_lb == 10 and lb[9] > 1):
                                err_reason = "LEB128_OVERFLOW"
                                break
                            lval = 0
                            lsh = 0
                            for lbyte in lb:
                                lval |= (lbyte & 0x7F) << lsh
                                lsh += 7
                            mag = lval >> 1
                            if mag > max_abs_lit:
                                max_abs_lit = mag
                            if mag > num_vars:
                                used_ext_var = True
                            if mag > max_allowed_var:
                                err_reason = (
                                    "EXTENSION_VAR_FORBIDDEN"
                                    if eff_forbid_ext
                                    else f"LRAT_LITERAL_OUT_OF_RANGE:step={cid},mag={mag},nv={num_vars}"
                                )
                                break
                        if err_reason is not None:
                            break

                h_start = z1 + 1
                step_has_rat = False
                shifted_hints: Optional[bytearray] = bytearray() if wire_out is not None else None
                if h_start < z2:
                    if rem[z2 - 1] >= 128:
                        err_reason = _pregate_diagnose_bytes(
                            rem[pos : z2 + 1], num_vars, last_step_id, defined_bits, diag_active,
                            require_pure_rup=require_pure_rup, eff_forbid_ext=eff_forbid_ext,
                            strict_deletions=strict_deletions,
                        )
                        break
                    hp = h_start
                    act_buf = active_bits._buf
                    act_len = len(act_buf)
                    while hp < z2:
                        hb0 = rem[hp]
                        hp += 1
                        if hb0 < 128:
                            hu = hb0
                        else:
                            hu = hb0 & 0x7F
                            hsh = 7
                            ovf = False
                            non_canon = False
                            while True:
                                hbb = rem[hp]
                                hp += 1
                                if hsh == 63 and hbb > 1:
                                    ovf = True
                                hu |= (hbb & 0x7F) << hsh
                                if hbb < 128:
                                    if hbb == 0:
                                        non_canon = True
                                    break
                                hsh += 7
                                if hsh > 63:
                                    ovf = True
                            if non_canon:
                                err_reason = "LEB128_NON_CANONICAL"
                                break
                            if ovf:
                                err_reason = "LEB128_OVERFLOW"
                                break
                        h_mag = hu >> 1
                        if h_mag == 0:
                            err_reason = "BINARY_LRAT_ZERO_HINT"
                            break
                        if (hu & 1) != 0:
                            if require_pure_rup:
                                err_reason = f"BINARY_LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY:step={cid},hint={-h_mag}"
                                break
                            step_has_rat = True
                        if h_mag > MAX_LRAT_CLAUSE_ID:
                            h_s = -h_mag if (hu & 1) != 0 else h_mag
                            err_reason = f"LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE:step={cid},hint={h_s}"
                            break
                        h_idx = h_mag >> 3
                        if h_idx >= act_len or (act_buf[h_idx] & (1 << (h_mag & 7))) == 0:
                            h_s = -h_mag if (hu & 1) != 0 else h_mag
                            err_reason = f"LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE:step={cid},hint={h_s}"
                            break
                        total_hints += 1
                        if shifted_hints is not None:
                            h_out_mag = (h_mag + cake_pure_rup_id_shift) if (cake_pure_rup_id_shift > 0 and h_mag > num_clauses) else h_mag
                            if h_out_mag > MAX_LRAT_CLAUSE_ID:
                                err_reason = f"LRAT_HINT_ID_OVERFLOW:step={cid},hint={h_mag}"
                                break
                            h_out_u = (h_out_mag << 1) | (hu & 1)
                            shifted_hints.extend(encode_leb128(h_out_u))
                    if err_reason is not None:
                        break

                last_step_id = cid
                defined_bits.set(cid)
                active_bits.set(cid)
                add_steps += 1
                if step_has_rat:
                    rat_steps += 1
                if is_empty_clause:
                    derived_empty = True
                if wire_out is not None and shifted_hints is not None:
                    wire_out.append(97)
                    wire_out.extend(encode_leb128((cid + cake_pure_rup_id_shift) << 1))
                    wire_out.extend(rem[p : z1 + 1])
                    wire_out.extend(shifted_hints)
                    wire_out.append(0)
                pos = z2 + 1

            elif tag == 100:  # 'd'
                z1 = rem.find(0, pos + 1)
                if z1 < 0:
                    if n - pos > max_record_hold_bytes:
                        err_reason = _pregate_diagnose_bytes(
                            rem[pos:], num_vars, last_step_id, defined_bits, diag_active,
                            require_pure_rup=require_pure_rup, eff_forbid_ext=eff_forbid_ext,
                            strict_deletions=strict_deletions,
                        )
                    break
                if z1 > pos + 1 and (rem[z1 - 1] >= 128 or (rem[pos + 1] & 1) != 0 or re_bad_odd.search(rem, pos + 1, z1) is not None):
                    err_reason = _pregate_diagnose_bytes(
                        rem[pos : z1 + 1], num_vars, last_step_id, defined_bits, diag_active,
                        require_pure_rup=require_pure_rup, eff_forbid_ext=eff_forbid_ext,
                        strict_deletions=strict_deletions,
                    )
                    break
                q = pos + 1
                del_wire: Optional[bytearray] = bytearray([100]) if (wire_out is not None and not omit_deletions_from_out) else None
                while q < z1:
                    b0 = rem[q]
                    if b0 < 128:
                        dacc = b0
                        q += 1
                    else:
                        dacc = b0 & 0x7F
                        dsh = 7
                        q += 1
                        dovf = False
                        while True:
                            dbb = rem[q]
                            q += 1
                            if dsh == 63 and dbb > 1:
                                dovf = True
                            dacc |= (dbb & 0x7F) << dsh
                            if dbb < 128:
                                break
                            dsh += 7
                            if dsh > 63:
                                dovf = True
                        if dovf:
                            err_reason = "LEB128_OVERFLOW"
                            break
                    did = dacc >> 1
                    if did == 0:
                        err_reason = "BINARY_LRAT_ZERO_DEL_ID"
                        break
                    if did > MAX_LRAT_CLAUSE_ID or not defined_bits.test(did):
                        err_reason = (
                            "DANGLING_OR_DOUBLE_DELETION"
                            if strict_deletions
                            else f"LRAT_DELETE_UNDEFINED_CLAUSE_ID:cid={did}"
                        )
                        break
                    was_active = active_bits.test_and_clear(did)
                    if strict_deletions and not was_active:
                        err_reason = "DANGLING_OR_DOUBLE_DELETION"
                        break
                    if del_wire is not None:
                        d_out = (did + cake_pure_rup_id_shift) if (cake_pure_rup_id_shift > 0 and did > num_clauses) else did
                        if d_out > MAX_LRAT_CLAUSE_ID:
                            err_reason = f"LRAT_DELETE_ID_OVERFLOW:cid={did}"
                            break
                        del_wire.extend(encode_leb128(d_out << 1))
                if err_reason is not None:
                    break
                if del_wire is not None and wire_out is not None:
                    del_wire.append(0)
                    wire_out.extend(del_wire)
                del_steps += 1
                pos = z1 + 1
            else:
                err_reason = f"BINARY_LRAT_UNKNOWN_TAG:0x{tag:02x}"
                break

        if pos > 0:
            if err_reason is None and out_stream is not None:
                try:
                    if wire_out is not None:
                        if wire_out:
                            out_stream.write(bytes(wire_out))
                            wire_out.clear()
                    else:
                        out_stream.write(bytes(rem[:pos]))
                except (BrokenPipeError, ValueError, OSError):
                    err_reason = "BACKEND_PIPE_CLOSED_EARLY"
            elif wire_out is not None:
                wire_out.clear()
            del rem[:pos]

    if err_reason is None:
        if blrat_bytes == 0:
            err_reason = "BINARY_LRAT_EMPTY"
        elif len(rem) > 0:
            err_reason = _pregate_diagnose_bytes(
                rem, num_vars, last_step_id, defined_bits, diag_active,
                require_pure_rup=require_pure_rup, eff_forbid_ext=eff_forbid_ext,
                strict_deletions=strict_deletions,
            )
        elif not derived_empty:
            err_reason = "LRAT_NO_EMPTY_CLAUSE_DERIVED"

    if err_reason is None and out_stream is not None:
        try:
            out_stream.flush()
        except (BrokenPipeError, ValueError, OSError):
            err_reason = "BACKEND_PIPE_CLOSED_EARLY"

    return {
        "ok": err_reason is None,
        "reason": err_reason if err_reason is not None else "BLRAT_PREGATE_OK",
        "blrat_bytes": blrat_bytes,
        "blrat_sha256": sha.hexdigest(),
        "add_steps": add_steps,
        "delete_steps": del_steps,
        "total_hints": total_hints,
        "rat_steps": rat_steps,
        "max_abs_lit": max_abs_lit,
        "extension_vars_used": used_ext_var,
        "derived_empty_clause": derived_empty,
    }

def _build_stream_verdict(
    *,
    verified: bool,
    reason: str,
    verifier: str,
    requested_backend: str,
    selected_backend: Optional[str],
    proof_format: Optional[str],
    cnf_sha256: Optional[str],
    proof_sha256: Optional[str],
    cnf_content_sha256: Optional[str] = None,
    proof_content_sha256: Optional[str] = None,
    num_vars: Optional[int] = None,
    num_clauses: Optional[int] = None,
    add_steps: int = 0,
    delete_steps: int = 0,
    rat_steps: int = 0,
    extension_vars_used: bool = False,
    pure_rup_verified: bool = False,
    require_pure_rup: bool = False,
    forbid_extension_vars: bool = False,
    strict_deletions: bool = False,
    expected_add_steps: Optional[int] = None,
    cnf_sha256_pinned: bool = False,
    proof_sha256_pinned: bool = False,
    cake_sha256_pinned: bool = False,
    backend_sha256: Optional[str] = None,
    raw_backend_rc: Optional[int] = None,
    elapsed_ms: float = 0.0,
) -> Dict[str, Any]:
    from proofgate.lrat_checker import LRAT_TRUST_BOUNDARY_NOTE

    return {
        "verdict": "VERIFIED" if verified else "REJECTED",
        "verified": bool(verified),
        "reason": _sanitize_kural3(reason),
        "verifier": verifier,
        "requested_backend": requested_backend,
        "selected_backend": selected_backend,
        "proof_format": proof_format,
        "cnf_sha256": cnf_sha256,
        "proof_sha256": proof_sha256,
        "cnf_content_sha256": cnf_content_sha256,
        "proof_content_sha256": proof_content_sha256,
        "num_vars": num_vars,
        "num_clauses": num_clauses,
        "add_steps": int(add_steps),
        "delete_steps": int(delete_steps),
        "rat_steps": int(rat_steps),
        "extension_vars_used": bool(extension_vars_used),
        "pure_rup_verified": bool(pure_rup_verified),
        "backend_sha256": backend_sha256,
        "raw_backend_rc": raw_backend_rc,
        "policy": {
            "require_pure_rup": bool(require_pure_rup),
            "forbid_extension_vars": bool(forbid_extension_vars),
            "strict_deletions": bool(strict_deletions),
            "expected_add_steps": expected_add_steps,
            "cnf_sha256_pinned": bool(cnf_sha256_pinned),
            "proof_sha256_pinned": bool(proof_sha256_pinned),
            "cake_sha256_pinned": bool(cake_sha256_pinned),
        },
        "elapsed_ms": round(elapsed_ms, 2),
        "qed_accept_allowed": False,
        "trust_boundary": LRAT_TRUST_BOUNDARY_NOTE,
        "exit_code": 0 if verified else 2,
    }


def _create_exclusive_temp_file(parent_dir: Path, base_name: str) -> Tuple[int, Path]:
    """Create an unpredictable O_EXCL | O_NOFOLLOW temporary file in parent_dir."""
    flags = (
        os.O_WRONLY
        | os.O_CREAT
        | os.O_EXCL
        | getattr(os, "O_NOFOLLOW", 0)
    )
    last_err: Optional[OSError] = None
    for _ in range(8):
        cand = parent_dir / f".{base_name}.tmp.{os.getpid()}.{secrets.token_hex(8)}"
        try:
            fd = os.open(str(cand), flags, 0o644)
            return fd, cand
        except FileExistsError as exc:
            last_err = exc
    if last_err is not None:
        raise last_err
    raise OSError("BLRAT_TMP_CREATE_EXHAUSTED")


def _check_blrat_out_target(
    out_p: Path,
    *,
    cnf_stat: Optional[os.stat_result] = None,
    prf_stat: Optional[os.stat_result] = None,
) -> Tuple[Optional[os.stat_result], Optional[str]]:
    """Inspect out_p via lstat; reject symlinks, non-regular files, and input aliases."""
    try:
        lst = os.lstat(str(out_p))
    except FileNotFoundError:
        return None, None
    except OSError as exc:
        return None, f"BLRAT_OUT_STAT_FAILED:{type(exc).__name__}"
    if stat.S_ISLNK(lst.st_mode):
        return lst, "BLRAT_OUT_SYMLINK_FORBIDDEN"
    if not stat.S_ISREG(lst.st_mode):
        return lst, "BLRAT_OUT_NOT_REGULAR_FILE"
    if cnf_stat is not None and os.path.samestat(lst, cnf_stat):
        return lst, "BLRAT_OUT_ALIASES_INPUT"
    if prf_stat is not None and os.path.samestat(lst, prf_stat):
        return lst, "BLRAT_OUT_ALIASES_INPUT"
    return lst, None


def convert_ascii_to_blrat_file(
    cnf_path: Union[Path, str],
    proof_path: Union[Path, str],
    out_path: Union[Path, str],
    *,
    require_pure_rup: bool = False,
    forbid_extension_vars: bool = False,
    strict_deletions: bool = False,
    max_disk_bytes: Optional[int] = None,
    expected_add_steps: Optional[int] = None,
    cnf_sha256_pin: Optional[str] = None,
    proof_sha256_pin: Optional[str] = None,
) -> Dict[str, Any]:
    """O(1)-RAM atomic streaming converter from ASCII LRAT(.gz/.xz) to Binary-LRAT(.gz/.xz)."""
    from proofgate.lrat_checker import LRAT_TRUST_BOUNDARY_NOTE

    t0 = time.perf_counter()
    cnf_p = Path(cnf_path)
    prf_p = Path(proof_path)
    out_p = Path(out_path)

    def _conv_reject(reason: str, **extra: Any) -> Dict[str, Any]:
        res: Dict[str, Any] = {
            "ok": False,
            "verified": False,
            "verdict": "REJECTED",
            "reason": _sanitize_kural3(reason),
            "qed_accept_allowed": False,
            "trust_boundary": LRAT_TRUST_BOUNDARY_NOTE,
            "exit_code": 2,
        }
        res.update(extra)
        return res

    if max_disk_bytes is not None and (
        isinstance(max_disk_bytes, bool) or not isinstance(max_disk_bytes, int) or max_disk_bytes < 1
    ):
        return _conv_reject(f"INVALID_MAX_BYTES:{max_disk_bytes}")
    if expected_add_steps is not None and (
        isinstance(expected_add_steps, bool) or not isinstance(expected_add_steps, int) or expected_add_steps < 1
    ):
        return _conv_reject(f"INVALID_EXPECTED_ADD_STEPS_POLICY:{expected_add_steps}")
    if cnf_sha256_pin is not None and not _is_valid_sha256_pin(cnf_sha256_pin):
        return _conv_reject("INVALID_CNF_SHA256_PIN_FORMAT")
    if proof_sha256_pin is not None and not _is_valid_sha256_pin(proof_sha256_pin):
        return _conv_reject("INVALID_PROOF_SHA256_PIN_FORMAT")

    out_init_stat, out_err = _check_blrat_out_target(out_p)
    if out_err is not None:
        return _conv_reject(out_err)

    parent_p = out_p.parent
    try:
        parent_lst = os.lstat(str(parent_p))
        if stat.S_ISLNK(parent_lst.st_mode):
            return _conv_reject("BLRAT_OUT_PARENT_SYMLINK_FORBIDDEN")
        if not stat.S_ISDIR(parent_lst.st_mode):
            return _conv_reject("BLRAT_OUT_PARENT_NOT_DIR")
        parent_exists = True
    except FileNotFoundError:
        parent_exists = False
    except OSError as exc:
        return _conv_reject(f"BLRAT_OUT_PARENT_STAT_FAILED:{type(exc).__name__}")

    stream_cap = max_disk_bytes if max_disk_bytes is not None else DEFAULT_MAX_STREAM_BYTES

    try:
        cnf_fd, _, cnf_disk_sha = _open_regular_fd_and_hash(cnf_p, label="CNF", max_disk_bytes=max_disk_bytes)
    except (OSError, ValueError) as exc:
        return _conv_reject(str(exc))

    try:
        cnf_stat = os.fstat(cnf_fd)
    except OSError as exc:
        os.close(cnf_fd)
        return _conv_reject(f"CNF_FSTAT_FAILED:{type(exc).__name__}")

    if cnf_sha256_pin is not None and cnf_disk_sha != cnf_sha256_pin:
        os.close(cnf_fd)
        return _conv_reject("CNF_SHA256_PIN_MISMATCH", cnf_sha256=cnf_disk_sha)
    if out_init_stat is not None and os.path.samestat(out_init_stat, cnf_stat):
        os.close(cnf_fd)
        return _conv_reject("BLRAT_OUT_ALIASES_INPUT", cnf_sha256=cnf_disk_sha)

    _, cnf_comp = _strip_compression_suffix(cnf_p.name.lower())
    try:
        with _PeekableDecompStream(
            cnf_fd, cnf_comp, max_decompressed_bytes=stream_cap, label="CNF"
        ) as cnf_stream:
            cnf_meta = validate_cnf_stream(cnf_stream, None)
    except (_DecompressedSizeLimitError, ValueError) as exc:
        return _conv_reject(str(exc), cnf_sha256=cnf_disk_sha)
    except (EOFError, gzip.BadGzipFile, lzma.LZMAError, OSError) as exc:
        return _conv_reject(f"CNF_DECOMPRESS_ERROR:{type(exc).__name__}", cnf_sha256=cnf_disk_sha)

    if not cnf_meta.get("ok"):
        return _conv_reject(str(cnf_meta.get("reason") or "CNF_INVALID"), cnf_sha256=cnf_disk_sha)

    try:
        prf_fd, _, prf_disk_sha = _open_regular_fd_and_hash(prf_p, label="PROOF", max_disk_bytes=max_disk_bytes)
    except (OSError, ValueError) as exc:
        return _conv_reject(str(exc), cnf_sha256=cnf_disk_sha)

    try:
        prf_stat = os.fstat(prf_fd)
    except OSError as exc:
        os.close(prf_fd)
        return _conv_reject(f"PROOF_FSTAT_FAILED:{type(exc).__name__}", cnf_sha256=cnf_disk_sha)

    if proof_sha256_pin is not None and prf_disk_sha != proof_sha256_pin:
        os.close(prf_fd)
        return _conv_reject(
            "PROOF_SHA256_PIN_MISMATCH",
            cnf_sha256=cnf_disk_sha,
            proof_sha256=prf_disk_sha,
        )
    if out_init_stat is not None and os.path.samestat(out_init_stat, prf_stat):
        os.close(prf_fd)
        return _conv_reject(
            "BLRAT_OUT_ALIASES_INPUT",
            cnf_sha256=cnf_disk_sha,
            proof_sha256=prf_disk_sha,
        )

    _, prf_comp = _strip_compression_suffix(prf_p.name.lower())
    _, out_comp = _strip_compression_suffix(out_p.name.lower())
    num_vars = int(cnf_meta["num_vars"])
    num_clauses = int(cnf_meta["num_clauses"])

    if not parent_exists:
        try:
            parent_p.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            os.close(prf_fd)
            return _conv_reject(
                f"BLRAT_OUT_PARENT_CREATE_FAILED:{type(exc).__name__}",
                cnf_sha256=cnf_disk_sha,
                proof_sha256=prf_disk_sha,
            )

    try:
        tmp_fd, tmp_out = _create_exclusive_temp_file(parent_p, out_p.name)
    except OSError as exc:
        os.close(prf_fd)
        return _conv_reject(
            f"BLRAT_TMP_CREATE_FAILED:{type(exc).__name__}",
            cnf_sha256=cnf_disk_sha,
            proof_sha256=prf_disk_sha,
        )

    committed = False
    try:
        try:
            raw_out = os.fdopen(tmp_fd, "wb")
        except Exception:
            os.close(tmp_fd)
            raise
        with raw_out:
            with _PeekableDecompStream(
                prf_fd, prf_comp, max_decompressed_bytes=stream_cap, label="PROOF"
            ) as pin:
                if out_comp == "xz":
                    with lzma.LZMAFile(raw_out, mode="wb", preset=3) as pout:
                        conv_meta = ascii_to_blrat_stream(
                            pin,
                            pout,  # type: ignore[arg-type]
                            num_vars,
                            num_clauses,
                            require_pure_rup=require_pure_rup,
                            forbid_extension_vars=forbid_extension_vars,
                            strict_deletions=strict_deletions,
                        )
                elif out_comp == "gz":
                    with gzip.GzipFile(fileobj=raw_out, mode="wb", compresslevel=6) as pout:
                        conv_meta = ascii_to_blrat_stream(
                            pin,
                            pout,  # type: ignore[arg-type]
                            num_vars,
                            num_clauses,
                            require_pure_rup=require_pure_rup,
                            forbid_extension_vars=forbid_extension_vars,
                            strict_deletions=strict_deletions,
                        )
                else:
                    conv_meta = ascii_to_blrat_stream(
                        pin,
                        raw_out,
                        num_vars,
                        num_clauses,
                        require_pure_rup=require_pure_rup,
                        forbid_extension_vars=forbid_extension_vars,
                        strict_deletions=strict_deletions,
                    )
            raw_out.flush()
            os.fsync(raw_out.fileno())
    except (_DecompressedSizeLimitError, ValueError) as exc:
        tmp_out.unlink(missing_ok=True)
        return _conv_reject(str(exc), cnf_sha256=cnf_disk_sha, proof_sha256=prf_disk_sha)
    except (EOFError, gzip.BadGzipFile, lzma.LZMAError, OSError) as exc:
        tmp_out.unlink(missing_ok=True)
        return _conv_reject(
            f"PROOF_DECOMPRESS_ERROR:{type(exc).__name__}",
            cnf_sha256=cnf_disk_sha,
            proof_sha256=prf_disk_sha,
        )

    if not conv_meta.get("ok"):
        tmp_out.unlink(missing_ok=True)
        return _conv_reject(
            str(conv_meta.get("reason") or "BLRAT_CONVERT_FAILED"),
            cnf_sha256=cnf_disk_sha,
            proof_sha256=prf_disk_sha,
        )

    if expected_add_steps is not None and int(conv_meta["add_steps"]) != expected_add_steps:
        tmp_out.unlink(missing_ok=True)
        return _conv_reject(
            f"LRAT_ADD_STEPS_MISMATCH:expected={expected_add_steps},got={conv_meta['add_steps']}",
            cnf_sha256=cnf_disk_sha,
            proof_sha256=prf_disk_sha,
            add_steps=int(conv_meta["add_steps"]),
        )

    _, recheck_err = _check_blrat_out_target(out_p, cnf_stat=cnf_stat, prf_stat=prf_stat)
    if recheck_err is not None:
        tmp_out.unlink(missing_ok=True)
        return _conv_reject(recheck_err, cnf_sha256=cnf_disk_sha, proof_sha256=prf_disk_sha)

    try:
        os.replace(tmp_out, out_p)
        committed = True
    except OSError as exc:
        tmp_out.unlink(missing_ok=True)
        return _conv_reject(
            f"BLRAT_OUT_COMMIT_FAILED:{type(exc).__name__}",
            cnf_sha256=cnf_disk_sha,
            proof_sha256=prf_disk_sha,
        )
    finally:
        if not committed:
            tmp_out.unlink(missing_ok=True)

    return {
        "ok": True,
        "verdict": "CONVERTED",
        "reason": "BLRAT_CONVERT_OK",
        "cnf_sha256": cnf_disk_sha,
        "proof_sha256": prf_disk_sha,
        "out_path": str(out_p),
        "out_bytes": out_p.stat().st_size,
        "out_sha256": _sha256_file_path(out_p),
        "blrat_bytes": conv_meta["blrat_bytes"],
        "blrat_sha256": conv_meta["blrat_sha256"],
        "num_vars": num_vars,
        "num_clauses": num_clauses,
        "add_steps": conv_meta["add_steps"],
        "delete_steps": conv_meta["delete_steps"],
        "rat_steps": conv_meta["rat_steps"],
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "qed_accept_allowed": False,
        "trust_boundary": LRAT_TRUST_BOUNDARY_NOTE,
        "exit_code": 0,
    }

def verify_lrat_stream_files(
    cnf_path: Union[Path, str],
    proof_path: Union[Path, str],
    *,
    backend: str = "auto",
    proof_format: str = "auto",
    require_pure_rup: bool = False,
    forbid_extension_vars: bool = False,
    strict_deletions: bool = False,
    expected_add_steps: Optional[int] = None,
    cnf_sha256_pin: Optional[str] = None,
    proof_sha256_pin: Optional[str] = None,
    cake_sha256_pin: Optional[str] = None,
    max_disk_bytes: Optional[int] = None,
    python_max_bytes: int = DEFAULT_PYTHON_MAX_BYTES,
    cake_lpr_bin: Optional[str] = None,
    cake_lsr_bin: Optional[str] = None,
    cml_heap_mib: int = 4096,
    timeout_s: float = 300.0,
) -> Dict[str, Any]:
    """End-to-end O(1)-RAM streaming CLI verifier for DIMACS CNF(.gz/.xz) + LRAT/BLRAT(.gz/.xz)."""
    from proofgate.lrat_checker import DEFAULT_MAX_LRAT_FILE_BYTES, verify_lrat_text

    t0 = time.perf_counter()
    cnf_p = Path(cnf_path)
    prf_p = Path(proof_path)

    def _reject(
        reason: str,
        *,
        selected: Optional[str] = None,
        fmt: Optional[str] = None,
        c_sha: Optional[str] = None,
        p_sha: Optional[str] = None,
        cc_sha: Optional[str] = None,
        pc_sha: Optional[str] = None,
        nv: Optional[int] = None,
        nc: Optional[int] = None,
        adds: int = 0,
        dels: int = 0,
        rats: int = 0,
        ext_used: bool = False,
        b_sha: Optional[str] = None,
        raw_rc: Optional[int] = None,
    ) -> Dict[str, Any]:
        return _build_stream_verdict(
            verified=False,
            reason=reason,
            verifier=f"proofgate.{selected or 'dual-track-lrat'}",
            requested_backend=backend,
            selected_backend=selected,
            proof_format=fmt,
            cnf_sha256=c_sha,
            proof_sha256=p_sha,
            cnf_content_sha256=cc_sha,
            proof_content_sha256=pc_sha,
            num_vars=nv,
            num_clauses=nc,
            add_steps=adds,
            delete_steps=dels,
            rat_steps=rats,
            extension_vars_used=ext_used,
            pure_rup_verified=False,
            require_pure_rup=require_pure_rup,
            forbid_extension_vars=forbid_extension_vars,
            strict_deletions=strict_deletions,
            expected_add_steps=expected_add_steps,
            cnf_sha256_pinned=cnf_sha256_pin is not None,
            proof_sha256_pinned=proof_sha256_pin is not None,
            cake_sha256_pinned=cake_sha256_pin is not None,
            backend_sha256=b_sha,
            raw_backend_rc=raw_rc,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        )

    if not _is_valid_positive_timeout(timeout_s):
        return _reject("INVALID_TIMEOUT_SECONDS")
    if backend not in VALID_BACKENDS:
        return _reject(f"INVALID_BACKEND:{backend}")
    if proof_format not in VALID_FORMATS:
        return _reject(f"INVALID_PROOF_FORMAT:{proof_format}")
    if max_disk_bytes is not None and (isinstance(max_disk_bytes, bool) or not isinstance(max_disk_bytes, int) or max_disk_bytes < 1):
        return _reject(f"INVALID_MAX_BYTES:{max_disk_bytes}")
    if expected_add_steps is not None:
        if isinstance(expected_add_steps, bool) or not isinstance(expected_add_steps, int) or expected_add_steps < 1:
            return _reject(f"INVALID_EXPECTED_ADD_STEPS_POLICY:{expected_add_steps}")
    if cnf_sha256_pin is not None and not _is_valid_sha256_pin(cnf_sha256_pin):
        return _reject("INVALID_CNF_SHA256_PIN_FORMAT")
    if proof_sha256_pin is not None and not _is_valid_sha256_pin(proof_sha256_pin):
        return _reject("INVALID_PROOF_SHA256_PIN_FORMAT")
    if cake_sha256_pin is not None and not _is_valid_sha256_pin(cake_sha256_pin):
        return _reject("INVALID_CAKE_SHA256_PIN_FORMAT")

    # 1. Atomic O_NOFOLLOW FD open + disk SHA-256 verification on CNF and PROOF
    try:
        cnf_fd, _, cnf_disk_sha = _open_regular_fd_and_hash(cnf_p, label="CNF", max_disk_bytes=max_disk_bytes)
    except (OSError, ValueError) as exc:
        return _reject(str(exc))

    if cnf_sha256_pin is not None and cnf_disk_sha != cnf_sha256_pin:
        os.close(cnf_fd)
        return _reject(f"CNF_SHA256_PIN_MISMATCH:expected={cnf_sha256_pin},got={cnf_disk_sha}", c_sha=cnf_disk_sha)

    try:
        prf_fd, _, prf_disk_sha = _open_regular_fd_and_hash(prf_p, label="PROOF", max_disk_bytes=max_disk_bytes)
    except (OSError, ValueError) as exc:
        os.close(cnf_fd)
        return _reject(str(exc), c_sha=cnf_disk_sha)

    if proof_sha256_pin is not None and prf_disk_sha != proof_sha256_pin:
        os.close(cnf_fd)
        os.close(prf_fd)
        return _reject(
            f"PROOF_SHA256_PIN_MISMATCH:expected={proof_sha256_pin},got={prf_disk_sha}",
            c_sha=cnf_disk_sha,
            p_sha=prf_disk_sha,
        )

    resolved_lpr = _resolve_cake_binary(cake_lpr_bin, "PROOFGATE_CAKE_LPR_BIN", "cake_lpr")
    resolved_lsr = _resolve_cake_binary(cake_lsr_bin, "PROOFGATE_CAKE_LSR_BIN", "cake_lsr")

    _, cnf_comp = _strip_compression_suffix(cnf_p.name.lower())
    prf_inner_name, prf_comp = _strip_compression_suffix(prf_p.name.lower())

    with tempfile.TemporaryDirectory(prefix="pg_lrat_stream_") as td:
        tmp_dir = Path(td)
        os.chmod(tmp_dir, 0o700)
        verified_cnf_p = tmp_dir / "verified.cnf"

        stream_cap = max_disk_bytes if max_disk_bytes is not None else DEFAULT_MAX_STREAM_BYTES

        # 2. Stream-validate CNF (closing T11, T12, BOM, non-ASCII, bomb cap, and CNF swap TOCTOU)
        try:
            with _PeekableDecompStream(
                cnf_fd, cnf_comp, max_decompressed_bytes=stream_cap, label="CNF"
            ) as cnf_stream:
                with verified_cnf_p.open("wb") as cnf_out:
                    cnf_meta = validate_cnf_stream(cnf_stream, cnf_out)
        except (_DecompressedSizeLimitError, ValueError) as exc:
            os.close(prf_fd)
            return _reject(str(exc), c_sha=cnf_disk_sha, p_sha=prf_disk_sha)
        except (EOFError, gzip.BadGzipFile, lzma.LZMAError, OSError) as exc:
            os.close(prf_fd)
            return _reject(f"CNF_DECOMPRESS_ERROR:{type(exc).__name__}", c_sha=cnf_disk_sha, p_sha=prf_disk_sha)

        if not cnf_meta.get("ok"):
            os.close(prf_fd)
            return _reject(
                str(cnf_meta.get("reason") or "CNF_INVALID"),
                c_sha=cnf_disk_sha,
                p_sha=prf_disk_sha,
                cc_sha=cnf_meta.get("sha256"),
            )

        num_vars = int(cnf_meta["num_vars"])
        num_clauses = int(cnf_meta["num_clauses"])
        cnf_content_sha = str(cnf_meta["sha256"])

        # 3. Open proof decompressor stream & classify format with format-confusion defense
        try:
            prf_stream = _PeekableDecompStream(
                prf_fd, prf_comp, max_decompressed_bytes=stream_cap, label="PROOF"
            )
        except (EOFError, gzip.BadGzipFile, lzma.LZMAError, OSError) as exc:
            return _reject(
                f"PROOF_DECOMPRESS_ERROR:{type(exc).__name__}",
                c_sha=cnf_disk_sha,
                p_sha=prf_disk_sha,
                cc_sha=cnf_content_sha,
                nv=num_vars,
                nc=num_clauses,
            )

        defer_prf_close = False
        try:
            try:
                head_peek = prf_stream.peek(max(python_max_bytes + 1, 4096))
            except (_DecompressedSizeLimitError, ValueError) as exc:
                return _reject(
                    str(exc),
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                )
            except (EOFError, gzip.BadGzipFile, lzma.LZMAError, OSError) as exc:
                return _reject(
                    f"PROOF_DECOMPRESS_ERROR:{type(exc).__name__}",
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                )

            ext_looks_binary = prf_inner_name.endswith((".blrat", ".lsr", ".lprb"))
            if head_peek.startswith(bytes([0xEF, 0xBB, 0xBF])):
                return _reject(
                    "PROOF_UTF8_BOM_FORBIDDEN",
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                )

            if proof_format in ("binary", "blrat"):
                is_binary = True
            elif proof_format == "ascii":
                if len(head_peek) == 0:
                    return _reject(
                        "ASCII_LRAT_EMPTY",
                        fmt="ascii",
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                    )
                if _has_binary_lrat_signature(head_peek):
                    return _reject(
                        "ASCII_LRAT_FORMAT_MISMATCH_BINARY_CONTENT",
                        fmt="ascii",
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                    )
                is_binary = False
            else:
                if len(head_peek) == 0:
                    is_binary = ext_looks_binary
                elif ext_looks_binary or _has_binary_lrat_signature(head_peek):
                    is_binary = True
                else:
                    is_binary = False

            fmt_label = "binary" if is_binary else "ascii"

            # 4. Select backend:
            #    - Explicit backend is honored directly;
            #    - auto chooses pure-Python stdlib if decompressed proof <= python_max_bytes
            #      (AND no cake_sha256_pin was requested), OR if neither cake_lsr nor cake_lpr
            #      is installed and decompressed proof fits within 64 MiB;
            #    - For larger proofs with CakeML installed, auto prefers O(1)-RAM streaming
            #      cake_lsr stdin pipe (works for BOTH binary AND streaming ASCII->BLRAT!),
            #      falling back to cake_lpr if only cake_lpr is installed.
            selected: str
            if backend != "auto":
                selected = backend
            else:
                if cake_sha256_pin is not None:
                    if resolved_lsr is not None:
                        selected = "cake_lsr"
                    elif resolved_lpr is not None:
                        selected = "cake_lpr"
                    else:
                        return _reject(
                            "AUTO_BACKEND_CAKE_UNAVAILABLE",
                            fmt=fmt_label,
                            c_sha=cnf_disk_sha,
                            p_sha=prf_disk_sha,
                            cc_sha=cnf_content_sha,
                            nv=num_vars,
                            nc=num_clauses,
                        )
                elif len(head_peek) <= python_max_bytes:
                    selected = "python"
                elif resolved_lsr is not None:
                    selected = "cake_lsr"
                elif resolved_lpr is not None:
                    selected = "cake_lpr"
                else:
                    selected = "python"

            # 5A. Pure-Python Zero-Binary Track
            if selected == "python":
                if cake_sha256_pin is not None:
                    return _reject(
                        "CAKE_SHA256_PIN_REQUIRES_CAKE_BACKEND",
                        selected="python",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                    )
                py_cap = max_disk_bytes if max_disk_bytes is not None else DEFAULT_MAX_LRAT_FILE_BYTES
                if verified_cnf_p.stat().st_size > py_cap:
                    return _reject(
                        f"CNF_TOO_LARGE:{verified_cnf_p.stat().st_size}>{py_cap}",
                        selected="python",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                    )
                chunks: List[bytes] = []
                total_prf = 0
                try:
                    while True:
                        c = prf_stream.read(262144)
                        if not c:
                            break
                        total_prf += len(c)
                        if total_prf > py_cap:
                            return _reject(
                                f"PROOF_TOO_LARGE:{total_prf}>{py_cap}",
                                selected="python",
                                fmt=fmt_label,
                                c_sha=cnf_disk_sha,
                                p_sha=prf_disk_sha,
                                cc_sha=cnf_content_sha,
                                nv=num_vars,
                                nc=num_clauses,
                            )
                        chunks.append(c)
                except (_DecompressedSizeLimitError, ValueError) as exc:
                    return _reject(
                        str(exc),
                        selected="python",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                    )
                except (EOFError, gzip.BadGzipFile, lzma.LZMAError, OSError) as exc:
                    return _reject(
                        f"PROOF_DECOMPRESS_ERROR:{type(exc).__name__}",
                        selected="python",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                    )

                raw_prf = b"".join(chunks)
                prf_content_sha = _sha256_bytes(raw_prf)
                cnf_text = verified_cnf_p.read_text(encoding="utf-8")

                if is_binary:
                    pre_meta = pregate_blrat_stream(
                        io.BytesIO(raw_prf),
                        None,
                        num_vars,
                        num_clauses,
                        require_pure_rup=require_pure_rup,
                        forbid_extension_vars=forbid_extension_vars,
                        strict_deletions=strict_deletions,
                    )
                    if not pre_meta["ok"]:
                        return _reject(
                            str(pre_meta["reason"]),
                            selected="python",
                            fmt="binary",
                            c_sha=cnf_disk_sha,
                            p_sha=prf_disk_sha,
                            cc_sha=cnf_content_sha,
                            pc_sha=prf_content_sha,
                            nv=num_vars,
                            nc=num_clauses,
                            adds=int(pre_meta["add_steps"]),
                            dels=int(pre_meta["delete_steps"]),
                            rats=int(pre_meta["rat_steps"]),
                            ext_used=bool(pre_meta["extension_vars_used"]),
                        )
                    ascii_prf, dec_err = decode_binary_lrat_to_ascii(
                        raw_prf,
                        initial_last_id=num_clauses,
                        require_pure_rup=require_pure_rup,
                        max_bytes=py_cap,
                    )
                    if dec_err is not None or ascii_prf is None:
                        return _reject(
                            dec_err or "BINARY_LRAT_DECODE_FAILED",
                            selected="python",
                            fmt="binary",
                            c_sha=cnf_disk_sha,
                            p_sha=prf_disk_sha,
                            cc_sha=cnf_content_sha,
                            pc_sha=prf_content_sha,
                            nv=num_vars,
                            nc=num_clauses,
                        )
                else:
                    if raw_prf.startswith(bytes([0xEF, 0xBB, 0xBF])):
                        return _reject(
                            "PROOF_UTF8_BOM_FORBIDDEN",
                            selected="python",
                            fmt="ascii",
                            c_sha=cnf_disk_sha,
                            p_sha=prf_disk_sha,
                            cc_sha=cnf_content_sha,
                            pc_sha=prf_content_sha,
                            nv=num_vars,
                            nc=num_clauses,
                        )
                    try:
                        ascii_prf = raw_prf.decode("utf-8", errors="strict")
                    except UnicodeDecodeError as exc:
                        return _reject(
                            f"PROOF_INVALID_UTF8:{_sanitize_kural3(str(exc))}",
                            selected="python",
                            fmt="ascii",
                            c_sha=cnf_disk_sha,
                            p_sha=prf_disk_sha,
                            cc_sha=cnf_content_sha,
                            pc_sha=prf_content_sha,
                            nv=num_vars,
                            nc=num_clauses,
                        )
                    if forbid_extension_vars or strict_deletions:
                        pre_ascii = ascii_to_blrat_stream(
                            io.BytesIO(raw_prf),
                            None,
                            num_vars,
                            num_clauses,
                            require_pure_rup=require_pure_rup,
                            forbid_extension_vars=forbid_extension_vars,
                            strict_deletions=strict_deletions,
                        )
                        if not pre_ascii["ok"]:
                            return _reject(
                                str(pre_ascii["reason"]),
                                selected="python",
                                fmt="ascii",
                                c_sha=cnf_disk_sha,
                                p_sha=prf_disk_sha,
                                cc_sha=cnf_content_sha,
                                pc_sha=prf_content_sha,
                                nv=num_vars,
                                nc=num_clauses,
                                adds=int(pre_ascii["add_steps"]),
                                dels=int(pre_ascii["delete_steps"]),
                                rats=int(pre_ascii["rat_steps"]),
                                ext_used=bool(pre_ascii["extension_vars_used"]),
                            )

                pg_res = verify_lrat_text(
                    cnf_text,
                    ascii_prf,
                    require_pure_rup=require_pure_rup,
                    expected_add_steps=expected_add_steps,
                )
                if not pg_res.get("verified"):
                    return _reject(
                        str(pg_res.get("reason") or "LRAT_REJECTED"),
                        selected="python",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        pc_sha=prf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                        adds=int(pg_res.get("add_steps", 0)),
                        dels=int(pg_res.get("delete_steps", 0)),
                        rats=int(pg_res.get("rat_steps", 0)),
                        ext_used=bool(pg_res.get("extension_vars_used", False)),
                    )
                return _build_stream_verdict(
                    verified=True,
                    reason="LRAT_VERIFIED",
                    verifier="proofgate.builtin-lrat",
                    requested_backend=backend,
                    selected_backend="python",
                    proof_format=fmt_label,
                    cnf_sha256=cnf_disk_sha,
                    proof_sha256=prf_disk_sha,
                    cnf_content_sha256=cnf_content_sha,
                    proof_content_sha256=prf_content_sha,
                    num_vars=num_vars,
                    num_clauses=num_clauses,
                    add_steps=int(pg_res["add_steps"]),
                    delete_steps=int(pg_res["delete_steps"]),
                    rat_steps=int(pg_res["rat_steps"]),
                    extension_vars_used=bool(pg_res.get("extension_vars_used", False)),
                    pure_rup_verified=bool(pg_res["pure_rup_verified"]),
                    require_pure_rup=require_pure_rup,
                    forbid_extension_vars=forbid_extension_vars,
                    strict_deletions=strict_deletions,
                    expected_add_steps=expected_add_steps,
                    cnf_sha256_pinned=cnf_sha256_pin is not None,
                    proof_sha256_pinned=proof_sha256_pin is not None,
                    cake_sha256_pinned=False,
                    elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                )

            # 5B. HOL4/CakeML Track (cake_lsr O(1)-RAM stdin stream OR cake_lpr verified temp stream)
            target_bin = resolved_lsr if selected == "cake_lsr" else resolved_lpr
            if target_bin is None:
                return _reject(
                    f"BACKEND_BINARY_NOT_FOUND:{selected}",
                    selected=selected,
                    fmt=fmt_label,
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                )

            actual_cake_sha = _sha256_file_path(Path(target_bin))
            if cake_sha256_pin is not None and actual_cake_sha != cake_sha256_pin:
                return _reject(
                    "CAKE_BINARY_SHA256_MISMATCH",
                    selected=selected,
                    fmt=fmt_label,
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                    b_sha=actual_cake_sha,
                )

            env = dict(os.environ)
            env["CML_HEAP_SIZE"] = str(max(256, int(cml_heap_mib)))
            cake_out_overflow = False
            cake_err_overflow = False

            cake_cnf_p = verified_cnf_p
            pure_rup_shift = (2 * num_vars) if (require_pure_rup and num_vars > 0) else 0
            if require_pure_rup:
                guard_lim_err = _check_pure_rup_guard_limits(num_vars, num_clauses)
                if guard_lim_err is not None:
                    return _reject(
                        guard_lim_err,
                        selected=selected,
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                        b_sha=actual_cake_sha,
                    )
                cake_cnf_p = tmp_dir / "verified_pure_rup_guarded.cnf"
                _write_pure_rup_guarded_cnf(verified_cnf_p, cake_cnf_p, num_vars, num_clauses)

            if selected == "cake_lsr":
                # True O(1)-RAM streaming pipe: decompressor -> pregate/BLRAT encoder -> cake_lsr [--CML_HEAP_SIZE=N] -- <cake_cnf_p>
                lsr_cmd = _build_cml_cmd(target_bin, ["--", str(cake_cnf_p)], cml_heap_mib)
                deadline = time.monotonic() + max(0.05, float(timeout_s))
                try:
                    cake_p = subprocess.Popen(
                        lsr_cmd,
                        stdin=subprocess.PIPE,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        env=env,
                        start_new_session=True,
                    )
                except OSError as exc:
                    return _reject(
                        f"BACKEND_SPAWN_FAILED:{type(exc).__name__}",
                        selected="cake_lsr",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                        b_sha=actual_cake_sha,
                    )

                holder: Dict[str, Any] = {}
                pump_stop = threading.Event()

                def _pump_to_cake_lsr() -> None:
                    sink = cake_p.stdin
                    try:
                        if is_binary:
                            holder["meta"] = pregate_blrat_stream(
                                prf_stream,
                                sink,
                                num_vars,
                                num_clauses,
                                require_pure_rup=require_pure_rup,
                                forbid_extension_vars=forbid_extension_vars,
                                strict_deletions=strict_deletions,
                                cake_pure_rup_id_shift=pure_rup_shift,
                                omit_deletions_from_out=bool(require_pure_rup),
                                stop_event=pump_stop,
                            )
                        else:
                            holder["meta"] = ascii_to_blrat_stream(
                                prf_stream,
                                sink,
                                num_vars,
                                num_clauses,
                                require_pure_rup=require_pure_rup,
                                forbid_extension_vars=forbid_extension_vars,
                                strict_deletions=strict_deletions,
                                cake_pure_rup_id_shift=pure_rup_shift,
                                omit_deletions_from_out=bool(require_pure_rup),
                                stop_event=pump_stop,
                            )
                    except (_DecompressedSizeLimitError, ValueError) as exc:
                        holder["meta"] = {"ok": False, "reason": str(exc)}
                    except (EOFError, gzip.BadGzipFile, lzma.LZMAError, OSError) as exc:
                        holder["meta"] = {"ok": False, "reason": f"PROOF_DECOMPRESS_ERROR:{type(exc).__name__}"}
                    except ValueError as exc:
                        holder["meta"] = {"ok": False, "reason": f"PROOF_STREAM_ABORTED:{type(exc).__name__}"}
                    finally:
                        if sink is not None:
                            try:
                                sink.close()
                            except Exception:
                                pass

                out_box: Dict[str, Any] = {"bytes": 0, "overflow": False, "text": ""}
                err_box: Dict[str, Any] = {"bytes": 0, "overflow": False, "text": ""}
                out_th = threading.Thread(
                    target=_drain_bounded_stream,
                    args=(cake_p.stdout, MAX_BACKEND_STDIO_BYTES, out_box),
                    daemon=True,
                )
                err_th = threading.Thread(
                    target=_drain_bounded_stream,
                    args=(cake_p.stderr, MAX_BACKEND_STDIO_BYTES, err_box),
                    daemon=True,
                )
                pump_th = threading.Thread(target=_pump_to_cake_lsr, daemon=True)
                out_th.start()
                err_th.start()
                pump_th.start()

                timed_out = False
                cake_rc = -1
                try:
                    rem_wait = max(0.01, deadline - time.monotonic())
                    try:
                        cake_rc = cake_p.wait(timeout=rem_wait)
                    except subprocess.TimeoutExpired:
                        timed_out = True
                        pump_stop.set()
                        _kill_process_group(cake_p)
                    else:
                        pump_stop.set()
                        rem_pump = max(0.01, deadline - time.monotonic())
                        pump_th.join(timeout=rem_pump)
                        if pump_th.is_alive():
                            timed_out = True
                            _kill_process_group(cake_p)
                        else:
                            grace = min(0.05, max(0.01, deadline - time.monotonic()))
                            out_th.join(timeout=grace)
                            err_th.join(timeout=max(0.0, grace / 2.0))
                            if out_th.is_alive() or err_th.is_alive():
                                rem_out = deadline - time.monotonic()
                                if rem_out > 0:
                                    out_th.join(timeout=rem_out)
                                rem_err = deadline - time.monotonic()
                                if rem_err > 0:
                                    err_th.join(timeout=rem_err)
                                if out_th.is_alive() or err_th.is_alive():
                                    timed_out = True
                                _kill_process_group(cake_p)
                finally:
                    pump_stop.set()
                    _kill_process_group(cake_p)
                    pump_th.join(timeout=10.0)
                    out_th.join(timeout=5.0)
                    err_th.join(timeout=5.0)
                    if pump_th.is_alive():
                        defer_prf_close = True

                if timed_out:
                    return _reject(
                        "BACKEND_TIMEOUT",
                        selected="cake_lsr",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                        b_sha=actual_cake_sha,
                    )

                pre_meta = holder.get("meta", {"ok": False, "reason": "PREGATE_STREAM_ERROR"})
                cake_out = str(out_box.get("text", ""))
                cake_err = str(err_box.get("text", ""))
                cake_out_overflow = bool(out_box.get("overflow", False))
                cake_err_overflow = bool(err_box.get("overflow", False))
            else:
                # cake_lpr file-based path: run streaming pregate into verified_proof.blrat inside 0o700 tmp_dir
                verified_prf_p = tmp_dir / "verified.blrat"
                try:
                    with verified_prf_p.open("wb") as prf_out:
                        if is_binary:
                            pre_meta = pregate_blrat_stream(
                                prf_stream,
                                prf_out,
                                num_vars,
                                num_clauses,
                                require_pure_rup=require_pure_rup,
                                forbid_extension_vars=forbid_extension_vars,
                                strict_deletions=strict_deletions,
                                cake_pure_rup_id_shift=pure_rup_shift,
                                omit_deletions_from_out=bool(require_pure_rup),
                            )
                        else:
                            pre_meta = ascii_to_blrat_stream(
                                prf_stream,
                                prf_out,
                                num_vars,
                                num_clauses,
                                require_pure_rup=require_pure_rup,
                                forbid_extension_vars=forbid_extension_vars,
                                strict_deletions=strict_deletions,
                                cake_pure_rup_id_shift=pure_rup_shift,
                                omit_deletions_from_out=bool(require_pure_rup),
                            )
                except (_DecompressedSizeLimitError, ValueError) as exc:
                    return _reject(
                        str(exc),
                        selected="cake_lpr",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                        b_sha=actual_cake_sha,
                    )
                except (EOFError, gzip.BadGzipFile, lzma.LZMAError, OSError) as exc:
                    return _reject(
                        f"PROOF_DECOMPRESS_ERROR:{type(exc).__name__}",
                        selected="cake_lpr",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                        b_sha=actual_cake_sha,
                    )

                if not pre_meta.get("ok"):
                    return _reject(
                        str(pre_meta.get("reason") or "PREGATE_REJECTED"),
                        selected="cake_lpr",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                        adds=int(pre_meta.get("add_steps", 0)),
                        dels=int(pre_meta.get("delete_steps", 0)),
                        rats=int(pre_meta.get("rat_steps", 0)),
                        ext_used=bool(pre_meta.get("extension_vars_used", False)),
                        b_sha=actual_cake_sha,
                    )

                lpr_cmd = _build_cml_cmd(
                    target_bin, [str(cake_cnf_p), str(verified_prf_p)], cml_heap_mib
                )
                try:
                    lpr_run = _run_bounded_file_backend(lpr_cmd, timeout_s=timeout_s, env=env)
                except OSError as exc:
                    return _reject(
                        f"BACKEND_SPAWN_FAILED:{type(exc).__name__}",
                        selected="cake_lpr",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                        b_sha=actual_cake_sha,
                    )
                if lpr_run["timed_out"]:
                    return _reject(
                        "BACKEND_TIMEOUT",
                        selected="cake_lpr",
                        fmt=fmt_label,
                        c_sha=cnf_disk_sha,
                        p_sha=prf_disk_sha,
                        cc_sha=cnf_content_sha,
                        nv=num_vars,
                        nc=num_clauses,
                        b_sha=actual_cake_sha,
                    )
                cake_rc = int(lpr_run["rc"] if lpr_run["rc"] is not None else -1)
                cake_out = str(lpr_run["out"])
                cake_err = str(lpr_run["err"])
                cake_out_overflow = bool(lpr_run["out_overflow"])
                cake_err_overflow = bool(lpr_run["err_overflow"])

            adds = int(pre_meta.get("add_steps", 0))
            dels = int(pre_meta.get("delete_steps", 0))
            rats = int(pre_meta.get("rat_steps", 0))
            ext_used = bool(pre_meta.get("extension_vars_used", False))
            prf_content_sha = str(pre_meta.get("ascii_sha256") or pre_meta.get("blrat_sha256") or "")
            pre_reason = str(pre_meta.get("reason") or "LRAT_NO_EMPTY_CLAUSE_DERIVED")
            early_pipe_abort = pre_reason in ("BACKEND_PIPE_CLOSED_EARLY", "BACKEND_STREAM_ABORTED")

            # Genuine framing/policy/decompression errors from pregate take first priority.
            if (not pre_meta.get("ok") or not pre_meta.get("derived_empty_clause")) and not early_pipe_abort:
                return _reject(
                    pre_reason,
                    selected=selected,
                    fmt=fmt_label,
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    pc_sha=prf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                    adds=adds,
                    dels=dels,
                    rats=rats,
                    ext_used=ext_used,
                    b_sha=actual_cake_sha,
                    raw_rc=cake_rc,
                )

            if cake_out_overflow:
                return _reject(
                    "BACKEND_STDOUT_OVERFLOW",
                    selected=selected,
                    fmt=fmt_label,
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    pc_sha=prf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                    adds=adds,
                    dels=dels,
                    rats=rats,
                    ext_used=ext_used,
                    b_sha=actual_cake_sha,
                    raw_rc=cake_rc,
                )

            if cake_rc != 0:
                return _reject(
                    f"BACKEND_NONZERO_RC:{cake_rc}",
                    selected=selected,
                    fmt=fmt_label,
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    pc_sha=prf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                    adds=adds,
                    dels=dels,
                    rats=rats,
                    ext_used=ext_used,
                    b_sha=actual_cake_sha,
                    raw_rc=cake_rc,
                )
            if cake_err != "" or cake_err_overflow:
                return _reject(
                    f"BACKEND_STDERR_NONEMPTY:{(cake_err or 'STDERR_OVERFLOW')[:80]}",
                    selected=selected,
                    fmt=fmt_label,
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    pc_sha=prf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                    adds=adds,
                    dels=dels,
                    rats=rats,
                    ext_used=ext_used,
                    b_sha=actual_cake_sha,
                    raw_rc=cake_rc,
                )
            if cake_out != VERIFIED_CAKEML_TOKEN:
                return _reject(
                    f"BACKEND_MISSING_VERIFIED_TOKEN:{cake_out[:80] or 'EMPTY_STDOUT'}",
                    selected=selected,
                    fmt=fmt_label,
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    pc_sha=prf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                    adds=adds,
                    dels=dels,
                    rats=rats,
                    ext_used=ext_used,
                    b_sha=actual_cake_sha,
                    raw_rc=cake_rc,
                )

            # Block spoofed/broken early rc=0 + 's VERIFIED UNSAT' that exited before reading stdin to EOF.
            if early_pipe_abort or not pre_meta.get("ok") or not pre_meta.get("derived_empty_clause"):
                return _reject(
                    pre_reason,
                    selected=selected,
                    fmt=fmt_label,
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    pc_sha=prf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                    adds=adds,
                    dels=dels,
                    rats=rats,
                    ext_used=ext_used,
                    b_sha=actual_cake_sha,
                    raw_rc=cake_rc,
                )

            if expected_add_steps is not None and adds != expected_add_steps:
                return _reject(
                    f"LRAT_ADD_STEPS_MISMATCH:expected={expected_add_steps},got={adds}",
                    selected=selected,
                    fmt=fmt_label,
                    c_sha=cnf_disk_sha,
                    p_sha=prf_disk_sha,
                    cc_sha=cnf_content_sha,
                    pc_sha=prf_content_sha,
                    nv=num_vars,
                    nc=num_clauses,
                    adds=adds,
                    dels=dels,
                    rats=rats,
                    ext_used=ext_used,
                    b_sha=actual_cake_sha,
                    raw_rc=cake_rc,
                )

            return _build_stream_verdict(
                verified=True,
                reason="LRAT_VERIFIED",
                verifier=f"proofgate.cakeml-{selected}",
                requested_backend=backend,
                selected_backend=selected,
                proof_format=fmt_label,
                cnf_sha256=cnf_disk_sha,
                proof_sha256=prf_disk_sha,
                cnf_content_sha256=cnf_content_sha,
                proof_content_sha256=prf_content_sha,
                num_vars=num_vars,
                num_clauses=num_clauses,
                add_steps=adds,
                delete_steps=dels,
                rat_steps=rats,
                extension_vars_used=ext_used,
                pure_rup_verified=bool(require_pure_rup and rats == 0 and not ext_used),
                require_pure_rup=require_pure_rup,
                forbid_extension_vars=forbid_extension_vars,
                strict_deletions=strict_deletions,
                expected_add_steps=expected_add_steps,
                cnf_sha256_pinned=cnf_sha256_pin is not None,
                proof_sha256_pinned=proof_sha256_pin is not None,
                cake_sha256_pinned=cake_sha256_pin is not None,
                backend_sha256=actual_cake_sha,
                raw_backend_rc=cake_rc,
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            )
        finally:
            if not defer_prf_close:
                prf_stream.close()
