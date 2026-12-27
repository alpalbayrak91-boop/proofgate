# SPDX-License-Identifier: MIT
"""ProofGate Pre-Proof v2.2 — Domain-Agnostic `finite_orbit_exhaustion` Gate & CLI.

Stdlib-only, zero `assert` statements (`python3 -O -IB -W error` safe).
Does NOT depend on any Erdős-specific constants; domain adapters supply:
  - `group_order: int`
  - `is_valid_fn(mask: int) -> bool`
  - `canonical_and_stab_fn(mask: int) -> Tuple[int, int]`
  - `expand_orbits_fn(orbit_reps: Sequence[int]) -> List[int]`
  - `build_missing_orbit_cnf_fn(labeled_masks: Sequence[int]) -> Mapping[str, Any]`
  - `eval_cnf_on_mask_fn(mask: int, cnf_bundle: Mapping[str, Any]) -> Mapping[str, Any]`

TRUST BOUNDARY (MANDATORY):
  A DRAT/LRAT `completeness_certificate` verified by `drat-trim -L` proves ONLY that
  the bound DIMACS CNF (`cnf_sha256`) is UNSAT. It does NOT prove that the CNF
  faithfully encodes the domain's "exists a valid missing orbit" query. Without
  independent semantic encoding verification, `qed_accept_allowed` MUST remain
  `false` and the verification scope remains explicitly open.
"""

from __future__ import annotations

import argparse
import errno
import hashlib
import json
import lzma
import math
import os
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
import types
import zlib
from pathlib import Path
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple

TRUST_BOUNDARY_NOTE: str = (
    "DRAT/LRAT proves ONLY UNSAT of the bound DIMACS CNF (cnf_sha256); it does NOT "
    "prove faithful semantic encoding of the 'missing orbit exists' query. Without "
    "independent semantic encoding verification, qed_accept_allowed remains false and "
    "scope remains open."
)

ALLOWED_RECEIPT_KEYS: Set[str] = {
    "schema_version",
    "claim_id",
    "status",
    "qed_accept_allowed",
    "trust_boundary",
    "domain_spec",
}
ALLOWED_DOMAIN_SPEC_KEYS: Set[str] = {
    "kind",
    "group_order",
    "coverage_mode",
    "generation_method",
    "hereditary_closure_proved",
    "declared_orbit_count",
    "declared_labeled_count",
    "canonical_orbit_masks",
    "completeness_certificate",
}
ALLOWED_TRUST_BOUNDARY_KEYS: Set[str] = {
    "drat_lrat_proves_cnf_unsat_only",
    "semantic_encoding_verified",
    "scope_note",
}
ALLOWED_CERT_KEYS: Set[str] = {
    "format",
    "cnf_sha256",
    "proof_sha256",
    "verifier_cmd",
    "certificate_scope",
    "lrat_sha256",
    "problem_status",
    "certified_leaves",
    "bnb_only_leaves",
    "remaining_open_leaves",
    "total_canonical_leaves",
    "upstream_receipt_sha256",
}
ALLOWED_DRAT_VERIFIERS: Tuple[str, ...] = ("drat-trim", "drat-trim -L")
ALLOWED_LRAT_VERIFIERS: Tuple[str, ...] = ("lrat-check", "cake_lpr", "cake_lsr", "builtin-lrat")
MAX_ORBIT_ARTIFACT_BYTES: int = 64 * 1024 * 1024
MAX_ORBIT_STREAM_ARTIFACT_BYTES: int = 16 * 1024 * 1024 * 1024
MAX_ORBIT_LRAT_CLAUSE_ID: int = 268_435_455
MAX_ORBIT_PURE_RUP_GUARD_VARS: int = 1_000_000
MAX_ORBIT_VERIFIER_STDIO_BYTES: int = 65536
ALLOWED_CERT_SCOPES: Tuple[str, ...] = ("exhaustive_missing_orbit", "per_leaf_partial")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def is_sha256_hex(val: Any) -> bool:
    if not isinstance(val, str) or len(val) != 64:
        return False
    for ch in val:
        if ch not in "0123456789abcdef":
            return False
    return True


def find_binary(name: str) -> Optional[str]:
    found = shutil.which(name)
    if found:
        return found
    for candidate in (
        Path.home() / ".local" / "bin" / name,
        Path("/usr/local/bin") / name,
        Path("/usr/bin") / name,
    ):
        if candidate.is_file() and os.access(candidate, os.X_OK):
            return str(candidate)
    return None


def write_cnf_bundle(path: Path, cnf_bundle: Mapping[str, Any]) -> str:
    with path.open("w", encoding="ascii") as f:
        f.write(f"p cnf {cnf_bundle['num_vars']} {cnf_bundle['num_clauses']}\n")
        for cl in cnf_bundle["clauses"]:
            f.write(" ".join(str(lit) for lit in cl) + " 0\n")
    return sha256_file(path)


def _is_valid_positive_timeout(timeout_s: Any) -> bool:
    if isinstance(timeout_s, bool):
        return False
    try:
        val = float(timeout_s)
    except (TypeError, ValueError, OverflowError):
        return False
    return math.isfinite(val) and val > 0.0


def _try_load_dual_track_stream_verifier() -> Optional[Callable[..., Dict[str, Any]]]:
    try:
        from .lrat_dual_track import verify_lrat_stream_files

        return verify_lrat_stream_files
    except ImportError:
        return None


class _OrbitClauseBitset:
    """Compact O(N/8)-byte 1-bit/clause set avoiding O(N) Python int allocations."""

    __slots__ = ("_buf",)

    def __init__(self, initial_clauses: int = 0) -> None:
        n = max(0, int(initial_clauses))
        nbytes = (n >> 3) + 1
        buf = bytearray(nbytes)
        if n >= 8:
            full = (n + 1) >> 3
            if full > 0:
                buf[:full] = b"\xff" * full
                buf[0] &= 0xFE
            for cid in range(full << 3, n + 1):
                if cid >= 1:
                    buf[cid >> 3] |= 1 << (cid & 7)
        else:
            for cid in range(1, n + 1):
                buf[cid >> 3] |= 1 << (cid & 7)
        self._buf = buf

    def add(self, cid: int) -> None:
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

    def clear(self, cid: int) -> bool:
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


def _parse_strict_orbit_int(tok: str) -> Optional[int]:
    if not tok or tok[0] == "+":
        return None
    start = 1 if tok[0] == "-" else 0
    if start == len(tok):
        return None
    all_zero = True
    for ch in tok[start:]:
        if not ("0" <= ch <= "9"):
            return None
        if ch != "0":
            all_zero = False
    if start == 1 and all_zero:
        return None
    return int(tok, 10)


def _read_regular_file_bytes_nofollow(
    path: Path,
    *,
    max_bytes: int = MAX_ORBIT_ARTIFACT_BYTES,
    label: str = "FILE",
) -> Tuple[Optional[bytes], Optional[str]]:
    """Single-open fail-closed regular-file reader (O_NOFOLLOW, S_ISREG, bounded size)."""
    if max_bytes < 1:
        return None, f"{label}_INVALID_MAX_BYTES"
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        if exc.errno in (errno.ENOENT, errno.ENOTDIR):
            return None, f"{label}_MISSING"
        if exc.errno == getattr(errno, "ELOOP", 40):
            return None, f"{label}_SYMLINK_FORBIDDEN"
        return None, f"{label}_OPEN_FAILED"
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return None, f"{label}_NOT_REGULAR_FILE"
        if st.st_size > max_bytes:
            return None, f"{label}_TOO_LARGE"
        chunks: List[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                return None, f"{label}_TOO_LARGE"
            chunks.append(chunk)
        return b"".join(chunks), None
    except OSError:
        return None, f"{label}_READ_FAILED"
    finally:
        os.close(fd)


def _inspect_regular_file_stream_nofollow(
    path: Path,
    *,
    path_label: str,
    content_label: str,
    max_disk_bytes: int = MAX_ORBIT_STREAM_ARTIFACT_BYTES,
    max_out_bytes: int = MAX_ORBIT_STREAM_ARTIFACT_BYTES,
) -> Tuple[Optional[Dict[str, Any]], Optional[str]]:
    """O(1)-RAM single-FD O_NOFOLLOW hash + single-member .gz/.xz streaming verifier."""
    if max_disk_bytes < 1 or max_out_bytes < 1:
        return None, f"{path_label}_INVALID_MAX_BYTES"
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        if exc.errno in (errno.ENOENT, errno.ENOTDIR):
            return None, f"{path_label}_MISSING"
        if exc.errno == getattr(errno, "ELOOP", 40):
            return None, f"{path_label}_SYMLINK_FORBIDDEN"
        return None, f"{path_label}_OPEN_FAILED"

    lower_name = path.name.lower()
    is_gz = lower_name.endswith(".gz")
    is_xz = lower_name.endswith(".xz")
    compressed = bool(is_gz or is_xz)
    disk_h = hashlib.sha256()
    content_h = hashlib.sha256()
    head_buf = bytearray()
    raw_head = bytearray()
    total_disk = 0
    total_out = 0
    z_decomp = zlib.decompressobj(16 + zlib.MAX_WBITS) if is_gz else None
    xz_decomp = lzma.LZMADecompressor(format=lzma.FORMAT_XZ) if is_xz else None
    saw_member_eof = False

    def _consume_out(piece: bytes) -> Optional[str]:
        nonlocal total_out
        if not piece:
            return None
        total_out += len(piece)
        if total_out > max_out_bytes:
            return f"{content_label}_DECOMPRESSED_TOO_LARGE"
        content_h.update(piece)
        if len(head_buf) < 64:
            need = 64 - len(head_buf)
            head_buf.extend(piece[:need])
        return None

    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return None, f"{path_label}_NOT_REGULAR_FILE"
        if st.st_size > max_disk_bytes:
            return None, f"{path_label}_TOO_LARGE"
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total_disk += len(chunk)
            if total_disk > max_disk_bytes:
                return None, f"{path_label}_TOO_LARGE"
            disk_h.update(chunk)
            if len(raw_head) < 16:
                raw_head.extend(chunk[: 16 - len(raw_head)])

            if not compressed:
                err_o = _consume_out(chunk)
                if err_o is not None:
                    return None, err_o
            elif is_gz and z_decomp is not None:
                if saw_member_eof:
                    return None, f"TRAILING_GZIP_GARBAGE_{content_label}"
                try:
                    rem_budget = max_out_bytes - total_out + 1
                    piece = z_decomp.decompress(chunk, rem_budget)
                    err_o = _consume_out(piece)
                    if err_o is not None:
                        return None, err_o
                    while z_decomp.unconsumed_tail:
                        rem_budget = max_out_bytes - total_out + 1
                        piece2 = z_decomp.decompress(z_decomp.unconsumed_tail, rem_budget)
                        err_o = _consume_out(piece2)
                        if err_o is not None:
                            return None, err_o
                    if z_decomp.eof:
                        if z_decomp.unused_data:
                            return None, f"TRAILING_GZIP_GARBAGE_{content_label}"
                        saw_member_eof = True
                except zlib.error:
                    return None, f"CORRUPT_GZIP_{content_label}"
            elif is_xz and xz_decomp is not None:
                if saw_member_eof or xz_decomp.eof:
                    return None, f"TRAILING_XZ_GARBAGE_{content_label}"
                try:
                    rem_budget = max_out_bytes - total_out + 1
                    piece = xz_decomp.decompress(chunk, max_length=rem_budget)
                    err_o = _consume_out(piece)
                    if err_o is not None:
                        return None, err_o
                    while not xz_decomp.needs_input and not xz_decomp.eof:
                        rem_budget = max_out_bytes - total_out + 1
                        piece2 = xz_decomp.decompress(b"", max_length=rem_budget)
                        err_o = _consume_out(piece2)
                        if err_o is not None:
                            return None, err_o
                    if xz_decomp.eof:
                        if xz_decomp.unused_data:
                            return None, f"TRAILING_XZ_GARBAGE_{content_label}"
                        saw_member_eof = True
                except lzma.LZMAError:
                    return None, f"CORRUPT_XZ_{content_label}"

        if is_gz and z_decomp is not None:
            if total_disk < 10 or bytes(raw_head[:2]) != b"\x1f\x8b" or not z_decomp.eof:
                return None, f"CORRUPT_GZIP_{content_label}"
            try:
                tail = z_decomp.flush()
            except zlib.error:
                return None, f"CORRUPT_GZIP_{content_label}"
            err_o = _consume_out(tail)
            if err_o is not None:
                return None, err_o
            if z_decomp.unused_data:
                return None, f"TRAILING_GZIP_GARBAGE_{content_label}"
        elif is_xz and xz_decomp is not None:
            if total_disk < 12 or bytes(raw_head[:6]) != b"\xfd7zXZ\x00" or not xz_decomp.eof:
                return None, f"CORRUPT_XZ_{content_label}"
            if xz_decomp.unused_data:
                return None, f"TRAILING_XZ_GARBAGE_{content_label}"

        return {
            "disk_sha256": disk_h.hexdigest(),
            "content_sha256": content_h.hexdigest(),
            "compressed": compressed,
            "disk_bytes": total_disk,
            "content_bytes": total_out,
            "head_bytes": bytes(head_buf),
        }, None
    except OSError:
        return None, f"{path_label}_READ_FAILED"
    finally:
        os.close(fd)


def _decompress_if_compressed(
    raw: bytes,
    path: Optional[Path],
    *,
    max_out_bytes: int = MAX_ORBIT_ARTIFACT_BYTES,
    label: str = "INPUT",
) -> Tuple[Optional[bytes], bool, Optional[str]]:
    """Single-member .gz / .xz bounded decompressor rejecting trailing garbage or multi-member streams."""
    if path is None:
        return raw, False, None
    lower_name = path.name.lower()
    if lower_name.endswith(".gz"):
        if len(raw) < 10 or raw[:2] != b"\x1f\x8b":
            return None, True, f"CORRUPT_GZIP_{label}"
        decomp = zlib.decompressobj(16 + zlib.MAX_WBITS)
        out_chunks: List[bytes] = []
        total_out = 0
        try:
            mv = memoryview(raw)
            step = 65536
            for off in range(0, len(raw), step):
                rem_budget = max_out_bytes - total_out + 1
                piece = decomp.decompress(mv[off : off + step].tobytes(), rem_budget)
                total_out += len(piece)
                if total_out > max_out_bytes:
                    return None, True, f"{label}_DECOMPRESSED_TOO_LARGE"
                if piece:
                    out_chunks.append(piece)
                if decomp.unconsumed_tail:
                    while decomp.unconsumed_tail:
                        rem_budget = max_out_bytes - total_out + 1
                        piece2 = decomp.decompress(decomp.unconsumed_tail, rem_budget)
                        total_out += len(piece2)
                        if total_out > max_out_bytes:
                            return None, True, f"{label}_DECOMPRESSED_TOO_LARGE"
                        if piece2:
                            out_chunks.append(piece2)
                if decomp.eof:
                    trailing = (off + step < len(raw)) or bool(decomp.unused_data)
                    if trailing:
                        return None, True, f"TRAILING_GZIP_GARBAGE_{label}"
                    break
            tail = decomp.flush()
            total_out += len(tail)
            if total_out > max_out_bytes:
                return None, True, f"{label}_DECOMPRESSED_TOO_LARGE"
            if tail:
                out_chunks.append(tail)
        except zlib.error:
            return None, True, f"CORRUPT_GZIP_{label}"
        if not decomp.eof:
            return None, True, f"CORRUPT_GZIP_{label}"
        if decomp.unused_data:
            return None, True, f"TRAILING_GZIP_GARBAGE_{label}"
        return b"".join(out_chunks), True, None

    if lower_name.endswith(".xz"):
        if len(raw) < 12 or raw[:6] != b"\xfd7zXZ\x00":
            return None, True, f"CORRUPT_XZ_{label}"
        lzd = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)
        out_chunks = []
        total_out = 0
        try:
            mv = memoryview(raw)
            step = 65536
            pos = 0
            n_raw = len(raw)
            while pos < n_raw:
                if lzd.eof:
                    return None, True, f"TRAILING_XZ_GARBAGE_{label}"
                end = min(pos + step, n_raw)
                chunk_in = mv[pos:end].tobytes() if lzd.needs_input else b""
                if lzd.needs_input:
                    pos = end
                rem_budget = max_out_bytes - total_out + 1
                piece = lzd.decompress(chunk_in, max_length=rem_budget)
                total_out += len(piece)
                if total_out > max_out_bytes:
                    return None, True, f"{label}_DECOMPRESSED_TOO_LARGE"
                if piece:
                    out_chunks.append(piece)
                while not lzd.needs_input and not lzd.eof:
                    rem_budget = max_out_bytes - total_out + 1
                    piece2 = lzd.decompress(b"", max_length=rem_budget)
                    total_out += len(piece2)
                    if total_out > max_out_bytes:
                        return None, True, f"{label}_DECOMPRESSED_TOO_LARGE"
                    if piece2:
                        out_chunks.append(piece2)
        except lzma.LZMAError:
            return None, True, f"CORRUPT_XZ_{label}"
        if not lzd.eof:
            return None, True, f"CORRUPT_XZ_{label}"
        if lzd.unused_data:
            return None, True, f"TRAILING_XZ_GARBAGE_{label}"
        return b"".join(out_chunks), True, None

    return raw, False, None


def _is_probable_binary_lrat(data: bytes, path: Optional[Path]) -> bool:
    if path is not None:
        base_name = path.name.lower()
        for ext in (".gz", ".xz"):
            if base_name.endswith(ext):
                base_name = base_name[: -len(ext)]
                break
        if base_name.endswith((".blrat", ".lsr", ".lprb")):
            return True
    return len(data) >= 2 and data[0] in (0x61, 0x64) and (0x00 in data)


def _encode_leb128_u64(val: int) -> bytes:
    if val < 0:
        raise ValueError("LEB128 requires non-negative integer")
    out = bytearray()
    v = val
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            break
    return bytes(out)


def _decode_leb128_u64_canonical(buf: bytes, pos: int) -> Tuple[Optional[int], int, Optional[str]]:
    n = len(buf)
    if pos >= n:
        return None, pos, "BINARY_LRAT_TRUNCATED_LEB128"
    first = buf[pos]
    if first < 0x80:
        return first, pos + 1, None
    val = first & 0x7F
    shift = 7
    cur = pos + 1
    for byte_idx in range(1, 10):
        if cur >= n:
            return None, cur, "BINARY_LRAT_TRUNCATED_LEB128"
        b = buf[cur]
        cur += 1
        if b < 0x80:
            if b == 0:
                return None, cur, "BINARY_LRAT_OVERLONG_LEB128"
            if byte_idx == 9 and b > 1:
                return None, cur, "BINARY_LRAT_U64_OVERFLOW"
            val |= b << shift
            return val, cur, None
        val |= (b & 0x7F) << shift
        shift += 7
    return None, cur, "BINARY_LRAT_U64_OVERFLOW"


def _decode_binary_lrat_bytes_to_ascii(raw: bytes, initial_last_id: int) -> Tuple[Optional[str], Optional[str]]:
    """Fail-closed canonical LEB128 Binary-LRAT decoder with compact bitsets and MAX_ORBIT_LRAT_CLAUSE_ID cap."""
    if len(raw) == 0:
        return None, "BINARY_LRAT_EMPTY"
    if initial_last_id < 0 or initial_last_id > MAX_ORBIT_LRAT_CLAUSE_ID:
        return None, f"CNF_HEADER_LIMIT_EXCEEDED:{initial_last_id}>{MAX_ORBIT_LRAT_CLAUSE_ID}"
    pos = 0
    n = len(raw)
    last_id = max(0, initial_last_id)
    defined_bits = _OrbitClauseBitset(last_id)
    active_bits = _OrbitClauseBitset(last_id)
    saw_empty_clause = False
    lines: List[str] = []

    while pos < n:
        if saw_empty_clause:
            return None, "BINARY_LRAT_TRAILING_AFTER_EMPTY_CLAUSE"
        tag = raw[pos]
        pos += 1
        if tag == 0x61:
            if pos < n and raw[pos] == 0:
                return None, "BINARY_LRAT_ZERO_ID"
            u_id, pos, err = _decode_leb128_u64_canonical(raw, pos)
            if err is not None or u_id is None:
                return None, err or "BINARY_LRAT_DECODE_ERROR"
            if (u_id & 1) != 0:
                return None, "BINARY_LRAT_ODD_ID"
            cid = u_id >> 1
            if cid <= 0:
                return None, "BINARY_LRAT_ZERO_ID"
            if cid > MAX_ORBIT_LRAT_CLAUSE_ID:
                return None, f"LRAT_STEP_ID_OVERFLOW:step={cid}"
            if cid <= last_id:
                return None, f"BINARY_LRAT_NONMONOTONE_STEP_ID:{cid}<={last_id}"

            lits: List[str] = []
            while True:
                if pos >= n:
                    return None, "BINARY_LRAT_TRUNCATED_LITS"
                if raw[pos] == 0:
                    pos += 1
                    break
                u, pos, err = _decode_leb128_u64_canonical(raw, pos)
                if err is not None or u is None:
                    return None, err or "BINARY_LRAT_DECODE_ERROR"
                mag = u >> 1
                if mag == 0:
                    return None, "BINARY_LRAT_ZERO_LIT"
                if mag > MAX_ORBIT_LRAT_CLAUSE_ID:
                    return None, f"BINARY_LRAT_LITERAL_OVERFLOW:{mag}"
                lit = -mag if (u & 1) else mag
                lits.append(str(lit))

            hints: List[str] = []
            while True:
                if pos >= n:
                    return None, "BINARY_LRAT_TRUNCATED_HINTS"
                if raw[pos] == 0:
                    pos += 1
                    break
                u, pos, err = _decode_leb128_u64_canonical(raw, pos)
                if err is not None or u is None:
                    return None, err or "BINARY_LRAT_DECODE_ERROR"
                mag = u >> 1
                if mag == 0:
                    return None, "BINARY_LRAT_ZERO_HINT"
                if mag > MAX_ORBIT_LRAT_CLAUSE_ID or not active_bits.test(mag):
                    h_val = -mag if (u & 1) else mag
                    return None, f"LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE:step={cid},hint={h_val}"
                hint = -mag if (u & 1) else mag
                hints.append(str(hint))

            last_id = cid
            defined_bits.add(cid)
            active_bits.add(cid)
            lit_part = (" ".join(lits) + " 0") if lits else "0"
            hint_part = (" ".join(hints) + " 0") if hints else "0"
            lines.append(f"{cid} {lit_part} {hint_part}")
            if not lits:
                saw_empty_clause = True
        elif tag == 0x64:
            del_ids: List[str] = []
            while True:
                if pos >= n:
                    return None, "BINARY_LRAT_TRUNCATED_DEL"
                if raw[pos] == 0:
                    pos += 1
                    break
                u, pos, err = _decode_leb128_u64_canonical(raw, pos)
                if err is not None or u is None:
                    return None, err or "BINARY_LRAT_DECODE_ERROR"
                if (u & 1) != 0:
                    return None, "BINARY_LRAT_ODD_DELETE_ID"
                did = u >> 1
                if did <= 0:
                    return None, "BINARY_LRAT_ZERO_DELETE_ID"
                if did > MAX_ORBIT_LRAT_CLAUSE_ID or not defined_bits.test(did):
                    return None, f"LRAT_DELETE_UNDEFINED_CLAUSE_ID:{did}"
                active_bits.clear(did)
                del_ids.append(str(did))
            if del_ids:
                anchor = last_id if last_id >= 1 else 1
                lines.append(f"{anchor} d {' '.join(del_ids)} 0")
        else:
            return None, f"BINARY_LRAT_INVALID_RECORD_TAG:0x{tag:02x}"

    if not saw_empty_clause:
        return None, "LRAT_NO_EMPTY_CLAUSE_DERIVED"
    return chr(10).join(lines) + chr(10), None


def _encode_ascii_lrat_to_binary_bytes(
    ascii_text: str,
    *,
    id_shift: int = 0,
    num_clauses: int = 0,
    omit_deletions: bool = False,
) -> bytes:
    """Strict fail-closed ASCII-to-Binary LRAT encoder rejecting trailing garbage and missing terminators."""
    if chr(13) in ascii_text.replace(chr(13) + chr(10), chr(10)):
        raise ValueError("ASCII_LRAT_BARE_CR_FORBIDDEN")
    out = bytearray()
    saw_empty = False
    for line_no, raw_line in enumerate(ascii_text.splitlines(), start=1):
        stripped = raw_line.strip(" " + chr(9))
        if not stripped or stripped.startswith("c"):
            continue
        for ch in stripped:
            o = ord(ch)
            if o > 127 or (ch.isspace() and ch not in (" ", chr(9))):
                raise ValueError(f"ASCII_LRAT_NON_ASCII_TOKEN:line={line_no}")
        toks = stripped.split()
        if toks[0] == "d" or (len(toks) >= 2 and toks[1] == "d"):
            if toks[0] != "d":
                anchor_id = _parse_strict_orbit_int(toks[0])
                if anchor_id is None or anchor_id <= 0 or anchor_id > MAX_ORBIT_LRAT_CLAUSE_ID:
                    raise ValueError(f"ASCII_LRAT_INVALID_DELETE_PREFIX:line={line_no}")
                start_i = 2
            else:
                start_i = 1
            saw_zero = False
            rec_del = bytearray([0x64])
            for idx in range(start_i, len(toks)):
                v = _parse_strict_orbit_int(toks[idx])
                if v is None:
                    raise ValueError(f"ASCII_LRAT_NON_INT_DELETE:line={line_no}")
                if v == 0:
                    if idx != len(toks) - 1:
                        raise ValueError(f"ASCII_LRAT_TRAILING_TOKENS_AFTER_DELETE_ZERO:line={line_no}")
                    rec_del.append(0)
                    saw_zero = True
                    break
                if v < 0 or v > MAX_ORBIT_LRAT_CLAUSE_ID:
                    raise ValueError(f"ASCII_LRAT_INVALID_DELETE_ID:line={line_no}")
                v_out = (v + id_shift) if (id_shift > 0 and v > num_clauses) else v
                if v_out > MAX_ORBIT_LRAT_CLAUSE_ID:
                    raise ValueError(f"ASCII_LRAT_SHIFTED_DELETE_ID_OVERFLOW:line={line_no}")
                rec_del.extend(_encode_leb128_u64(2 * v_out))
            if not saw_zero:
                raise ValueError(f"ASCII_LRAT_MISSING_DELETE_ZERO_TERMINATOR:line={line_no}")
            if not omit_deletions:
                out.extend(rec_del)
        else:
            if saw_empty:
                raise ValueError(f"ASCII_LRAT_TRAILING_STEP_AFTER_EMPTY_CLAUSE:line={line_no}")
            sid = _parse_strict_orbit_int(toks[0])
            if sid is None or sid <= 0 or sid > MAX_ORBIT_LRAT_CLAUSE_ID:
                raise ValueError(f"ASCII_LRAT_INVALID_STEP_ID:line={line_no}")
            sid_out = sid + id_shift
            if sid_out > MAX_ORBIT_LRAT_CLAUSE_ID:
                raise ValueError(f"ASCII_LRAT_SHIFTED_STEP_ID_OVERFLOW:line={line_no}")
            out.append(0x61)
            out.extend(_encode_leb128_u64(2 * sid_out))
            idx = 1
            lit_count = 0
            saw_lit_zero = False
            while idx < len(toks):
                v = _parse_strict_orbit_int(toks[idx])
                if v is None:
                    raise ValueError(f"ASCII_LRAT_NON_INT_LITERAL:line={line_no}")
                idx += 1
                if v == 0:
                    out.append(0)
                    saw_lit_zero = True
                    break
                if abs(v) > MAX_ORBIT_LRAT_CLAUSE_ID:
                    raise ValueError(f"ASCII_LRAT_LITERAL_OVERFLOW:line={line_no}")
                lit_count += 1
                u = (2 * v) if v > 0 else (2 * (-v) + 1)
                out.extend(_encode_leb128_u64(u))
            if not saw_lit_zero:
                raise ValueError(f"ASCII_LRAT_MISSING_LITERAL_ZERO_TERMINATOR:line={line_no}")
            saw_hint_zero = False
            while idx < len(toks):
                v = _parse_strict_orbit_int(toks[idx])
                if v is None:
                    raise ValueError(f"ASCII_LRAT_NON_INT_HINT:line={line_no}")
                idx += 1
                if v == 0:
                    if idx != len(toks):
                        raise ValueError(f"ASCII_LRAT_TRAILING_TOKENS_AFTER_TERMINATOR:line={line_no}")
                    out.append(0)
                    saw_hint_zero = True
                    break
                mag = abs(v)
                if mag > MAX_ORBIT_LRAT_CLAUSE_ID:
                    raise ValueError(f"ASCII_LRAT_HINT_OVERFLOW:line={line_no}")
                mag_out = (mag + id_shift) if (id_shift > 0 and mag > num_clauses) else mag
                if mag_out > MAX_ORBIT_LRAT_CLAUSE_ID:
                    raise ValueError(f"ASCII_LRAT_SHIFTED_HINT_OVERFLOW:line={line_no}")
                u = (2 * mag_out) if v > 0 else (2 * mag_out + 1)
                out.extend(_encode_leb128_u64(u))
            if not saw_hint_zero:
                raise ValueError(f"ASCII_LRAT_MISSING_ZERO_TERMINATOR:line={line_no}")
            if lit_count == 0:
                saw_empty = True
    return bytes(out)


def _extract_dimacs_header(cnf_text: str) -> Tuple[int, int, Optional[str]]:
    for ln in cnf_text.splitlines():
        s = ln.strip()
        if not s or s.startswith("c"):
            continue
        if s.startswith("p"):
            parts = s.split()
            if len(parts) == 4 and parts[1] == "cnf":
                nv = _parse_strict_orbit_int(parts[2])
                nc = _parse_strict_orbit_int(parts[3])
                if nv is None or nc is None or nv < 0 or nc < 0:
                    return 0, 0, "CNF_MALFORMED_HEADER"
                if nv > MAX_ORBIT_LRAT_CLAUSE_ID or nc > MAX_ORBIT_LRAT_CLAUSE_ID:
                    return 0, 0, f"CNF_HEADER_LIMIT_EXCEEDED:{max(nv, nc)}>{MAX_ORBIT_LRAT_CLAUSE_ID}"
                return nv, nc, None
            return 0, 0, "CNF_MALFORMED_HEADER"
        return 0, 0, "CNF_CLAUSE_BEFORE_HEADER"
    return 0, 0, "CNF_MISSING_HEADER"


def _extract_dimacs_num_clauses(cnf_text: str) -> int:
    _, nc, err = _extract_dimacs_header(cnf_text)
    if err is not None:
        raise ValueError(err)
    return nc


def _write_orbit_pure_rup_guarded_cnf(
    src_cnf_p: Path,
    dst_cnf_p: Path,
    num_vars: int,
    num_clauses: int,
) -> Optional[str]:
    if num_vars > MAX_ORBIT_PURE_RUP_GUARD_VARS:
        return f"PURE_RUP_GUARD_VAR_LIMIT_EXCEEDED:{num_vars}>{MAX_ORBIT_PURE_RUP_GUARD_VARS}"
    shifted_clauses = num_clauses + (2 * max(0, num_vars))
    if shifted_clauses > MAX_ORBIT_LRAT_CLAUSE_ID:
        return f"PURE_RUP_GUARD_CLAUSE_LIMIT_EXCEEDED:{shifted_clauses}>{MAX_ORBIT_LRAT_CLAUSE_ID}"
    if num_vars <= 0:
        shutil.copyfile(src_cnf_p, dst_cnf_p)
        return None
    guard_var = num_vars + 1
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
                    fout.write(f"p cnf {guard_var} {shifted_clauses}\n".encode("ascii"))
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
    return None


def _kill_orbit_process_group(proc: subprocess.Popen[Any]) -> None:
    try:
        pgid = os.getpgid(proc.pid)
    except (ProcessLookupError, OSError):
        pgid = None
    if pgid is not None:
        try:
            os.killpg(pgid, signal.SIGTERM)
        except (ProcessLookupError, OSError):
            pass
    try:
        proc.wait(timeout=0.15)
        return
    except (subprocess.TimeoutExpired, OSError):
        pass
    if pgid is not None:
        try:
            os.killpg(pgid, signal.SIGKILL)
        except (ProcessLookupError, OSError):
            pass
    else:
        try:
            proc.kill()
        except (ProcessLookupError, OSError):
            pass
    try:
        proc.wait(timeout=2.0)
    except (subprocess.TimeoutExpired, OSError):
        pass
    if pgid is not None:
        reap_deadline = time.monotonic() + 0.35
        while time.monotonic() < reap_deadline:
            try:
                os.killpg(pgid, signal.SIGKILL)
            except (ProcessLookupError, OSError):
                break
            time.sleep(0.01)


def _run_bounded_orbit_verifier(
    argv: List[str],
    *,
    timeout_s: float,
    input_bytes: Optional[bytes] = None,
    max_stdio_bytes: int = MAX_ORBIT_VERIFIER_STDIO_BYTES,
) -> Dict[str, Any]:
    """Run external verifier in its own process group with bounded 64 KiB stdio and early-pipe-close detection."""
    if not _is_valid_positive_timeout(timeout_s):
        return {"status": "INVALID_TIMEOUT", "rc": -1, "stdout": "", "stderr": ""}
    deadline = time.monotonic() + max(0.05, float(timeout_s))
    try:
        proc = subprocess.Popen(
            argv,
            stdin=subprocess.PIPE if input_bytes is not None else subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        )
    except OSError as exc:
        return {"status": "EXEC_FAILED", "rc": -1, "stdout": "", "stderr": str(exc)}

    out_box: Dict[str, Any] = {"text": "", "overflow": False}
    err_box: Dict[str, Any] = {"text": "", "overflow": False}
    write_box: Dict[str, Any] = {"pipe_closed_early": False}
    stop_evt = threading.Event()

    def _drain(stream: Optional[Any], box: Dict[str, Any]) -> None:
        if stream is None:
            return
        buf = bytearray()
        total = 0
        try:
            while True:
                chunk = stream.read(4096)
                if not chunk:
                    break
                total += len(chunk)
                if total > max_stdio_bytes:
                    box["overflow"] = True
                    stop_evt.set()
                    break
                buf.extend(chunk)
        except (OSError, ValueError):
            pass
        finally:
            try:
                stream.close()
            except (OSError, ValueError):
                pass
        box["text"] = bytes(buf).decode("utf-8", errors="replace")

    def _feed_stdin() -> None:
        sink = proc.stdin
        if sink is None or input_bytes is None:
            return
        mv = memoryview(input_bytes)
        pos = 0
        n = len(input_bytes)
        try:
            while pos < n and not stop_evt.is_set():
                end = min(pos + 65536, n)
                sink.write(mv[pos:end])
                pos = end
            sink.flush()
        except (BrokenPipeError, OSError, ValueError):
            if pos < n and not stop_evt.is_set():
                write_box["pipe_closed_early"] = True
        finally:
            try:
                sink.close()
            except (BrokenPipeError, OSError, ValueError):
                if pos < n and not stop_evt.is_set():
                    write_box["pipe_closed_early"] = True

    t_out = threading.Thread(target=_drain, args=(proc.stdout, out_box), daemon=True)
    t_err = threading.Thread(target=_drain, args=(proc.stderr, err_box), daemon=True)
    t_out.start()
    t_err.start()
    t_in: Optional[threading.Thread] = None
    if input_bytes is not None:
        t_in = threading.Thread(target=_feed_stdin, daemon=True)
        t_in.start()

    timed_out = False
    while True:
        if stop_evt.is_set():
            _kill_orbit_process_group(proc)
            break
        if proc.poll() is not None:
            break
        rem = deadline - time.monotonic()
        if rem <= 0.0:
            timed_out = True
            stop_evt.set()
            _kill_orbit_process_group(proc)
            break
        try:
            proc.wait(timeout=min(0.05, rem))
            break
        except subprocess.TimeoutExpired:
            continue

    if t_in is not None:
        t_in.join(timeout=2.0)
    t_out.join(timeout=2.0)
    t_err.join(timeout=2.0)

    if out_box["overflow"] or err_box["overflow"]:
        return {"status": "STDIO_OVERFLOW", "rc": proc.returncode or -1, "stdout": out_box["text"], "stderr": err_box["text"]}
    if timed_out:
        return {"status": "TIMEOUT", "rc": -1, "stdout": out_box["text"], "stderr": err_box["text"]}
    if write_box["pipe_closed_early"]:
        return {"status": "PIPE_CLOSED_EARLY", "rc": proc.returncode or 0, "stdout": out_box["text"], "stderr": err_box["text"]}
    return {"status": "OK", "rc": int(proc.returncode or 0), "stdout": out_box["text"], "stderr": err_box["text"]}

def validate_receipt_schema(receipt: Any) -> List[str]:
    """Stdlib validator matching `orbit_exhaustion_receipt.schema.json`."""
    errs: List[str] = []
    if not isinstance(receipt, Mapping):
        return ["RECEIPT_NOT_OBJECT"]
    unknown_root = sorted(set(receipt.keys()) - ALLOWED_RECEIPT_KEYS)
    if unknown_root:
        errs.append(f"UNKNOWN_RECEIPT_KEYS:{','.join(unknown_root)}")
    if receipt.get("schema_version") not in ("proofgate.precheck.v2", "proofgate.precheck.v2.2"):
        errs.append(f"INVALID_SCHEMA_VERSION:{receipt.get('schema_version')}")
    if not isinstance(receipt.get("claim_id"), str) or not receipt.get("claim_id"):
        errs.append("MISSING_CLAIM_ID")
    if receipt.get("status") not in ("NO_COUNTEREXAMPLE", "COUNTEREXAMPLE_FOUND", "INCOMPLETE"):
        errs.append(f"INVALID_STATUS:{receipt.get('status')}")
    if receipt.get("qed_accept_allowed") is not False:
        errs.append("EPISTEMIC_VIOLATION_QED_ACCEPT_ALLOWED")

    tb = receipt.get("trust_boundary")
    if tb is not None:
        if not isinstance(tb, Mapping):
            errs.append("TRUST_BOUNDARY_NOT_MAPPING")
        else:
            unknown_tb = sorted(set(tb.keys()) - ALLOWED_TRUST_BOUNDARY_KEYS)
            if unknown_tb:
                errs.append(f"UNKNOWN_TRUST_BOUNDARY_KEYS:{','.join(unknown_tb)}")
            if tb.get("drat_lrat_proves_cnf_unsat_only") is not True:
                errs.append("INVALID_TRUST_BOUNDARY_UNSAT_ONLY_FLAG")
            if not isinstance(tb.get("semantic_encoding_verified"), bool):
                errs.append("INVALID_TRUST_BOUNDARY_SEMANTIC_FLAG")
            if not isinstance(tb.get("scope_note"), str) or not tb.get("scope_note"):
                errs.append("INVALID_TRUST_BOUNDARY_SCOPE_NOTE")

    ds = receipt.get("domain_spec")
    if not isinstance(ds, Mapping):
        errs.append("INVALID_DOMAIN_KIND")
        return errs
    unknown_ds = sorted(set(ds.keys()) - ALLOWED_DOMAIN_SPEC_KEYS)
    if unknown_ds:
        errs.append(f"UNKNOWN_DOMAIN_SPEC_KEYS:{','.join(unknown_ds)}")
    if ds.get("kind") != "finite_orbit_exhaustion":
        errs.append("INVALID_DOMAIN_KIND")
        return errs

    for int_field in ("group_order", "declared_orbit_count", "declared_labeled_count"):
        v = ds.get(int_field)
        if not isinstance(v, int) or isinstance(v, bool) or v < 1:
            errs.append(f"INVALID_{int_field.upper()}:{v}")

    if ds.get("coverage_mode") not in ("exhaustive", "partial_superset_only", "bounded_sample"):
        errs.append(f"INVALID_COVERAGE_MODE:{ds.get('coverage_mode')}")
    if ds.get("generation_method") not in ("direct_exact", "optimal_base_superset", "heuristic"):
        errs.append(f"INVALID_GENERATION_METHOD:{ds.get('generation_method')}")
    if not isinstance(ds.get("hereditary_closure_proved"), bool):
        errs.append("INVALID_HEREDITARY_CLOSURE_PROVED")

    reps = ds.get("canonical_orbit_masks")
    if not isinstance(reps, list) or len(reps) == 0:
        errs.append("EMPTY_ORBIT_LIST")
    else:
        for m in reps:
            if not isinstance(m, int) or isinstance(m, bool) or m < 0:
                errs.append("NON_INT_ORBIT_MASK")
                break

    cert = ds.get("completeness_certificate")
    if cert is not None:
        if not isinstance(cert, Mapping):
            errs.append("CERT_NOT_MAPPING")
        else:
            unknown_keys = sorted(set(cert.keys()) - ALLOWED_CERT_KEYS)
            if unknown_keys:
                errs.append(f"UNKNOWN_CERT_KEYS:{','.join(unknown_keys)}")
            fmt = cert.get("format")
            if fmt not in ("drat", "lrat"):
                errs.append(f"UNSUPPORTED_CERT_FORMAT:{fmt}")
            if not is_sha256_hex(cert.get("cnf_sha256")):
                errs.append("INVALID_CNF_SHA256")
            if not is_sha256_hex(cert.get("proof_sha256")):
                errs.append("INVALID_PROOF_SHA256")
            vcmd = cert.get("verifier_cmd")
            if fmt == "drat":
                if vcmd not in ALLOWED_DRAT_VERIFIERS:
                    errs.append(f"INCOMPATIBLE_VERIFIER_CMD_FOR_DRAT:{vcmd}")
            elif fmt == "lrat":
                if vcmd not in ALLOWED_LRAT_VERIFIERS:
                    errs.append(f"INCOMPATIBLE_VERIFIER_CMD_FOR_LRAT:{vcmd}")
            else:
                if vcmd not in ALLOWED_DRAT_VERIFIERS + ALLOWED_LRAT_VERIFIERS:
                    errs.append(f"INVALID_VERIFIER_CMD:{vcmd}")
            cscope = cert.get("certificate_scope")
            if not isinstance(cscope, str) or not cscope:
                errs.append("MISSING_CERTIFICATE_SCOPE")
            elif cscope not in ALLOWED_CERT_SCOPES:
                errs.append(f"INVALID_CERTIFICATE_SCOPE:{cscope}")
            elif ds.get("coverage_mode") == "exhaustive" and cscope != "exhaustive_missing_orbit":
                errs.append(f"PARTIAL_CERTIFICATE_SCOPE_FOR_EXHAUSTIVE:{cscope}")
            if "lrat_sha256" in cert:
                if not is_sha256_hex(cert.get("lrat_sha256")):
                    errs.append("INVALID_LRAT_SHA256")
                elif fmt == "drat" and vcmd != "drat-trim -L":
                    errs.append(f"LRAT_SHA256_REQUIRES_DRAT_TRIM_EMIT_LRAT:{vcmd}")
                elif fmt == "lrat" and is_sha256_hex(cert.get("proof_sha256")) and cert.get("lrat_sha256") != cert.get("proof_sha256"):
                    errs.append(f"LRAT_SHA256_PROOF_MISMATCH:expected={cert.get('proof_sha256')},got={cert.get('lrat_sha256')}")
            if "upstream_receipt_sha256" in cert and not is_sha256_hex(cert.get("upstream_receipt_sha256")):
                errs.append("INVALID_UPSTREAM_RECEIPT_SHA256")
            for opt_int in ("certified_leaves", "bnb_only_leaves", "remaining_open_leaves"):
                if opt_int in cert:
                    iv = cert.get(opt_int)
                    if not isinstance(iv, int) or isinstance(iv, bool) or iv < 0:
                        errs.append(f"INVALID_{opt_int.upper()}:{iv}")
            if "total_canonical_leaves" in cert:
                tv = cert.get("total_canonical_leaves")
                if not isinstance(tv, int) or isinstance(tv, bool) or tv < 1:
                    errs.append(f"INVALID_TOTAL_CANONICAL_LEAVES:{tv}")
            if ds.get("coverage_mode") == "exhaustive":
                rem_val = cert.get("remaining_open_leaves")
                if isinstance(rem_val, int) and not isinstance(rem_val, bool) and rem_val > 0:
                    errs.append(f"OPEN_LEAVES_REMAIN_FOR_EXHAUSTIVE:{rem_val}")
            has_leaf_part = any(k in cert for k in ("certified_leaves", "bnb_only_leaves", "remaining_open_leaves"))
            if has_leaf_part and "total_canonical_leaves" not in cert:
                errs.append("MISSING_TOTAL_CANONICAL_LEAVES_FOR_LEAF_PARTITION")
            if "total_canonical_leaves" in cert and not has_leaf_part:
                errs.append("MISSING_LEAF_PARTITION_FOR_TOTAL_CANONICAL_LEAVES")
            if "total_canonical_leaves" in cert and has_leaf_part:
                c_l = cert.get("certified_leaves", 0)
                b_l = cert.get("bnb_only_leaves", 0)
                r_l = cert.get("remaining_open_leaves", 0)
                t_l = cert.get("total_canonical_leaves")
                if (
                    isinstance(c_l, int) and not isinstance(c_l, bool)
                    and isinstance(b_l, int) and not isinstance(b_l, bool)
                    and isinstance(r_l, int) and not isinstance(r_l, bool)
                    and isinstance(t_l, int) and not isinstance(t_l, bool)
                    and (c_l + b_l + r_l) != t_l
                ):
                    errs.append(
                        f"LEAF_CONSERVATION_MISMATCH:certified={c_l},bnb_only={b_l},remaining_open={r_l},total={t_l}"
                    )
            if "problem_status" in cert:
                ps = cert.get("problem_status")
                if not isinstance(ps, str) or not ps:
                    errs.append("INVALID_PROBLEM_STATUS")
    return errs


def verify_drat_lrat_completeness_certificate(
    cert: Mapping[str, Any],
    *,
    coverage_mode: str = "exhaustive",
    seen_reps: Set[int],
    expand_orbits_fn: Optional[Callable[[Sequence[int]], List[int]]] = None,
    build_missing_orbit_cnf_fn: Optional[Callable[[Sequence[int]], Mapping[str, Any]]] = None,
    eval_cnf_on_mask_fn: Optional[Callable[[int, Mapping[str, Any]], Mapping[str, Any]]] = None,
    cnf_bundle: Optional[Mapping[str, Any]] = None,
    cnf_path: Optional[Path] = None,
    challenge_witness_mask: Optional[int] = None,
    exact_valid_space_masks: Optional[Set[int]] = None,
    proof_path: Optional[Path] = None,
    proof_text: Optional[str] = None,
    drat_trim_timeout_s: int = 60,
    upstream_pin_sha256: Optional[str] = None,
    upstream_artifact_path: Optional[Path] = None,
    require_pure_rup: bool = False,
    expected_add_steps: Optional[int] = None,
) -> Tuple[str, str, Dict[str, Any]]:
    """Concrete DRAT/LRAT completeness certificate verifier (domain-agnostic)."""
    meta: Dict[str, Any] = {
        "drat_trim_live": False,
        "builtin_lrat": False,
        "live_proof_verified": False,
        "subprocess_called": False,
        "semantic_encoding_verified": False,
        "upstream_verified": False,
        "verification_level": "INTERNAL_CONSISTENCY_PASS",
        "trust_boundary": TRUST_BOUNDARY_NOTE,
    }
    if not isinstance(cert, Mapping):
        return "REJECTED", "CERT_NOT_MAPPING", meta
    if not _is_valid_positive_timeout(drat_trim_timeout_s):
        return "REJECTED", "INVALID_TIMEOUT_SECONDS", meta

    unknown_keys = sorted(set(cert.keys()) - ALLOWED_CERT_KEYS)
    if unknown_keys:
        return "REJECTED", f"UNKNOWN_CERT_KEYS:{','.join(unknown_keys)}", meta

    # Fail-closed scope guard BEFORE subprocess spawn (no default to exhaustive)
    cert_scope = cert.get("certificate_scope")
    if not isinstance(cert_scope, str) or not cert_scope:
        return (
            "REJECTED",
            "MISSING_CERTIFICATE_SCOPE_FOR_EXHAUSTIVE" if coverage_mode == "exhaustive" else "MISSING_CERTIFICATE_SCOPE",
            meta,
        )
    if cert_scope not in ALLOWED_CERT_SCOPES:
        return "REJECTED", f"INVALID_CERTIFICATE_SCOPE:{cert_scope}", meta
    if coverage_mode == "exhaustive":
        if cert_scope != "exhaustive_missing_orbit":
            return "REJECTED", f"PARTIAL_CERTIFICATE_SCOPE_FOR_EXHAUSTIVE:{cert_scope}", meta
        if cert.get("problem_status") == "BNB_COMPLETE_PARTIAL_LRAT":
            return "REJECTED", "PARTIAL_PROBLEM_STATUS_FOR_EXHAUSTIVE:BNB_COMPLETE_PARTIAL_LRAT", meta
        bnb_only = cert.get("bnb_only_leaves")
        if isinstance(bnb_only, int) and not isinstance(bnb_only, bool) and bnb_only > 0:
            return "REJECTED", f"UNCERTIFIED_BNB_LEAVES_PRESENT:{bnb_only}", meta
        rem_open = cert.get("remaining_open_leaves")
        if isinstance(rem_open, int) and not isinstance(rem_open, bool) and rem_open > 0:
            return "REJECTED", f"OPEN_LEAVES_REMAIN_FOR_EXHAUSTIVE:{rem_open}", meta

    # Fail-closed leaf conservation guard BEFORE subprocess/checker execution
    for opt_int in ("certified_leaves", "bnb_only_leaves", "remaining_open_leaves"):
        if opt_int in cert:
            iv = cert.get(opt_int)
            if not isinstance(iv, int) or isinstance(iv, bool) or iv < 0:
                return "REJECTED", f"INVALID_{opt_int.upper()}:{iv}", meta
    has_leaf_part = any(k in cert for k in ("certified_leaves", "bnb_only_leaves", "remaining_open_leaves"))
    if has_leaf_part and "total_canonical_leaves" not in cert:
        return "REJECTED", "MISSING_TOTAL_CANONICAL_LEAVES_FOR_LEAF_PARTITION", meta
    if "total_canonical_leaves" in cert:
        tv = cert.get("total_canonical_leaves")
        if not isinstance(tv, int) or isinstance(tv, bool) or tv < 1:
            return "REJECTED", f"INVALID_TOTAL_CANONICAL_LEAVES:{tv}", meta
        if not has_leaf_part:
            return "REJECTED", "MISSING_LEAF_PARTITION_FOR_TOTAL_CANONICAL_LEAVES", meta
        if has_leaf_part:
            c_l = cert.get("certified_leaves", 0)
            b_l = cert.get("bnb_only_leaves", 0)
            r_l = cert.get("remaining_open_leaves", 0)
            if (c_l + b_l + r_l) != tv:
                return (
                    "REJECTED",
                    f"LEAF_CONSERVATION_MISMATCH:certified={c_l},bnb_only={b_l},remaining_open={r_l},total={tv}",
                    meta,
                )

    # Fail-closed trusted upstream artifact/pin binding (prevents field-stripping downgrade)
    if "upstream_receipt_sha256" in cert and not is_sha256_hex(cert.get("upstream_receipt_sha256")):
        return "REJECTED", "INVALID_UPSTREAM_RECEIPT_SHA256", meta
    if upstream_pin_sha256 is not None:
        if not is_sha256_hex(upstream_pin_sha256):
            return "REJECTED", "INVALID_UPSTREAM_PIN_SHA256", meta
        rec_up = cert.get("upstream_receipt_sha256")
        if rec_up is None:
            return "REJECTED", "MISSING_UPSTREAM_RECEIPT_SHA256_FOR_PIN", meta
        if rec_up != upstream_pin_sha256:
            return "REJECTED", f"UPSTREAM_RECEIPT_SHA256_MISMATCH:expected={upstream_pin_sha256},got={rec_up}", meta
        meta["upstream_verified"] = True
        meta["upstream_pin_sha256"] = upstream_pin_sha256
    if upstream_artifact_path is not None:
        up_raw, up_err = _read_regular_file_bytes_nofollow(upstream_artifact_path, label="UPSTREAM_ARTIFACT")
        if up_err is not None or up_raw is None:
            return "REJECTED", up_err or "UPSTREAM_ARTIFACT_MISSING", meta
        actual_up_sha = hashlib.sha256(up_raw).hexdigest()
        if upstream_pin_sha256 is not None and actual_up_sha != upstream_pin_sha256:
            return (
                "REJECTED",
                f"UPSTREAM_ARTIFACT_PIN_MISMATCH:expected={upstream_pin_sha256},got={actual_up_sha}",
                meta,
            )
        rec_up = cert.get("upstream_receipt_sha256")
        if rec_up is None:
            return "REJECTED", "MISSING_UPSTREAM_RECEIPT_SHA256_FOR_ARTIFACT", meta
        if rec_up != actual_up_sha:
            return (
                "REJECTED",
                f"UPSTREAM_ARTIFACT_RECEIPT_MISMATCH:expected={actual_up_sha},got={rec_up}",
                meta,
            )
        meta["upstream_verified"] = True
        meta["upstream_artifact_sha256"] = actual_up_sha
    if expected_add_steps is not None:
        if isinstance(expected_add_steps, bool) or not isinstance(expected_add_steps, int) or expected_add_steps < 1:
            return "REJECTED", f"INVALID_EXPECTED_ADD_STEPS_POLICY:{expected_add_steps}", meta
    policy_requested = bool(require_pure_rup) or (expected_add_steps is not None)

    fmt = cert.get("format")
    if fmt not in ("lrat", "drat"):
        return "REJECTED", f"UNSUPPORTED_CERT_FORMAT:{fmt}", meta
    if policy_requested and fmt != "lrat":
        return "REJECTED", f"LRAT_FORMAT_REQUIRED_FOR_POLICY:fmt={fmt}", meta

    cnf_sha = cert.get("cnf_sha256")
    proof_sha = cert.get("proof_sha256")
    verifier_cmd = cert.get("verifier_cmd")
    if not is_sha256_hex(cnf_sha):
        return "REJECTED", "INVALID_CNF_SHA256", meta
    if not is_sha256_hex(proof_sha):
        return "REJECTED", "INVALID_PROOF_SHA256", meta
    if "lrat_sha256" in cert:
        lrat_decl_sha = cert.get("lrat_sha256")
        if not is_sha256_hex(lrat_decl_sha):
            return "REJECTED", "INVALID_LRAT_SHA256", meta
        if fmt == "lrat" and lrat_decl_sha != proof_sha:
            return "REJECTED", f"LRAT_SHA256_PROOF_MISMATCH:expected={proof_sha},got={lrat_decl_sha}", meta

    # Strict format <-> verifier_cmd split BEFORE subprocess spawn
    if fmt == "drat":
        if verifier_cmd not in ALLOWED_DRAT_VERIFIERS:
            return "REJECTED", f"INCOMPATIBLE_VERIFIER_CMD_FOR_DRAT:{verifier_cmd}", meta
        if "lrat_sha256" in cert and verifier_cmd != "drat-trim -L":
            return "REJECTED", f"LRAT_SHA256_REQUIRES_DRAT_TRIM_EMIT_LRAT:{verifier_cmd}", meta
    else:
        if verifier_cmd not in ALLOWED_LRAT_VERIFIERS:
            return "REJECTED", f"INCOMPATIBLE_VERIFIER_CMD_FOR_LRAT:{verifier_cmd}", meta

    if policy_requested and proof_path is None and proof_text is None:
        return "REJECTED", "PROOF_REQUIRED_FOR_LRAT_POLICY", meta

    dual_track_fn = (
        _try_load_dual_track_stream_verifier()
        if (fmt == "lrat" and verifier_cmd in ("builtin-lrat", "cake_lpr", "cake_lsr"))
        else None
    )

    labeled_masks: Optional[List[int]] = None
    bundle = cnf_bundle
    if bundle is None and expand_orbits_fn is not None and build_missing_orbit_cnf_fn is not None:
        labeled_masks = expand_orbits_fn(sorted(seen_reps))
        bundle = build_missing_orbit_cnf_fn(labeled_masks)

    # Fast O(1)-RAM unified dual-track path when proofgate.lrat_dual_track is available
    if dual_track_fn is not None:
        max_prf_out = MAX_ORBIT_ARTIFACT_BYTES if verifier_cmd == "builtin-lrat" else MAX_ORBIT_STREAM_ARTIFACT_BYTES
        prf_disk_sha_pin: Optional[str] = None
        if proof_path is not None:
            prf_info, prf_err = _inspect_regular_file_stream_nofollow(
                proof_path,
                path_label="PROOF_PATH",
                content_label="PROOF",
                max_disk_bytes=MAX_ORBIT_STREAM_ARTIFACT_BYTES,
                max_out_bytes=max_prf_out,
            )
            if prf_err is not None or prf_info is None:
                return "REJECTED", prf_err or "PROOF_PATH_MISSING", meta
            if prf_info["disk_sha256"] != proof_sha:
                return "REJECTED", f"PROOF_SHA256_MISMATCH:expected={proof_sha},got={prf_info['disk_sha256']}", meta
            meta["proof_compressed"] = prf_info["compressed"]
            meta["proof_content_sha256"] = prf_info["content_sha256"]
            prf_disk_sha_pin = prf_info["disk_sha256"]
        elif proof_text is not None:
            actual_proof_sha = sha256_text(proof_text)
            if actual_proof_sha != proof_sha:
                return "REJECTED", f"PROOF_SHA256_MISMATCH:expected={proof_sha},got={actual_proof_sha}", meta

        cnf_disk_sha_pin: Optional[str] = None
        if bundle is not None:
            if not is_sha256_hex(bundle.get("cnf_sha256")):
                return "REJECTED", "MISSING_ORBIT_CNF_BINDING_REQUIRED", meta
            if bundle["cnf_sha256"] != cnf_sha:
                return "REJECTED", f"CNF_NOT_BOUND_TO_MISSING_ORBIT_CNF:expected={bundle['cnf_sha256']},got={cnf_sha}", meta
            if cnf_path is not None:
                cnf_info, cnf_err = _inspect_regular_file_stream_nofollow(
                    cnf_path,
                    path_label="CNF_PATH",
                    content_label="CNF",
                    max_disk_bytes=MAX_ORBIT_STREAM_ARTIFACT_BYTES,
                    max_out_bytes=MAX_ORBIT_STREAM_ARTIFACT_BYTES,
                )
                if cnf_err is not None or cnf_info is None:
                    return "REJECTED", cnf_err or "CNF_PATH_MISSING", meta
                eff_sha = cnf_info["content_sha256"] if cnf_info["compressed"] else cnf_info["disk_sha256"]
                if eff_sha != bundle["cnf_sha256"]:
                    return (
                        "REJECTED",
                        f"CNF_PATH_MISMATCH_WITH_MISSING_ORBIT_CNF:expected={bundle['cnf_sha256']},got={eff_sha}",
                        meta,
                    )
                meta["cnf_compressed"] = cnf_info["compressed"]
                meta["cnf_on_disk_sha256"] = cnf_info["disk_sha256"]
                meta["cnf_content_sha256"] = cnf_info["content_sha256"]
                cnf_disk_sha_pin = cnf_info["disk_sha256"]
        elif coverage_mode == "exhaustive":
            return "REJECTED", "MISSING_ORBIT_CNF_BINDING_REQUIRED", meta
        elif cnf_path is not None:
            cnf_info, cnf_err = _inspect_regular_file_stream_nofollow(
                cnf_path,
                path_label="CNF_PATH",
                content_label="CNF",
                max_disk_bytes=MAX_ORBIT_STREAM_ARTIFACT_BYTES,
                max_out_bytes=MAX_ORBIT_STREAM_ARTIFACT_BYTES,
            )
            if cnf_err is not None or cnf_info is None:
                return "REJECTED", cnf_err or "CNF_PATH_MISSING", meta
            matched_cnf = (cnf_sha == cnf_info["disk_sha256"]) or (
                cnf_info["compressed"] and cnf_sha == cnf_info["content_sha256"]
            )
            if not matched_cnf:
                return "REJECTED", f"CNF_SHA256_MISMATCH:expected={cnf_info['disk_sha256']},got={cnf_sha}", meta
            meta["cnf_compressed"] = cnf_info["compressed"]
            meta["cnf_on_disk_sha256"] = cnf_info["disk_sha256"]
            meta["cnf_content_sha256"] = cnf_info["content_sha256"]
            cnf_disk_sha_pin = cnf_info["disk_sha256"]
        else:
            return "UNVERIFIABLE", "CNF_UNAVAILABLE_FOR_HASH_BINDING", meta

        if challenge_witness_mask is not None and bundle is not None and eval_cnf_on_mask_fn is not None:
            eval_res = eval_cnf_on_mask_fn(challenge_witness_mask, bundle)
            if eval_res.get("satisfies_all_clauses"):
                return (
                    "REJECTED",
                    f"MISSING_ORBIT_CNF_SAT_BY_WITNESS:clauses_sat={eval_res['total_clauses_checked']}/"
                    f"{eval_res['total_clauses_checked']}",
                    meta,
                )

        if proof_path is None and proof_text is None:
            if verifier_cmd == "builtin-lrat":
                return "UNVERIFIABLE", "PROOF_REQUIRED_FOR_BUILTIN_LRAT", meta
            return "UNVERIFIABLE", "PROOF_ARTIFACT_NOT_PROVIDED", meta

        resolved_bin: Optional[str] = None
        if verifier_cmd in ("cake_lpr", "cake_lsr"):
            resolved_bin = find_binary(str(verifier_cmd))

        with tempfile.TemporaryDirectory(prefix="proofgate_orbit_dt_") as tmpdir:
            tmp = Path(tmpdir)
            os.chmod(tmp, 0o700)
            if cnf_path is not None:
                cnf_for_dt = cnf_path
                c_pin = cnf_disk_sha_pin
            elif bundle is not None:
                cnf_for_dt = tmp / "verified_orbit.cnf"
                written_cnf_sha = write_cnf_bundle(cnf_for_dt, bundle)
                if written_cnf_sha != cnf_sha:
                    return "REJECTED", "WRITTEN_CNF_SHA256_MISMATCH", meta
                c_pin = written_cnf_sha
            else:
                return "UNVERIFIABLE", "CNF_UNAVAILABLE_FOR_VERIFIER", meta

            if proof_path is not None:
                prf_for_dt = proof_path
                p_pin = prf_disk_sha_pin
            else:
                prf_for_dt = tmp / "inline_proof.lrat"
                raw_inline = (proof_text or "").encode("utf-8")
                prf_for_dt.write_bytes(raw_inline)
                p_pin = hashlib.sha256(raw_inline).hexdigest()

            target_backend = "python" if (verifier_cmd == "builtin-lrat" or resolved_bin is None) else str(verifier_cmd)
            t_dt0 = time.time()
            dt_res = dual_track_fn(
                cnf_for_dt,
                prf_for_dt,
                backend=target_backend,
                cnf_sha256_pin=c_pin,
                proof_sha256_pin=p_pin,
                cake_lpr_bin=(resolved_bin if verifier_cmd == "cake_lpr" else None),
                cake_lsr_bin=(resolved_bin if verifier_cmd == "cake_lsr" else None),
                require_pure_rup=require_pure_rup,
                expected_add_steps=expected_add_steps,
                timeout_s=float(drat_trim_timeout_s),
                python_max_bytes=MAX_ORBIT_ARTIFACT_BYTES,
            )
            dt_elapsed = round(time.time() - t_dt0, 3)

        meta["proof_wire_format"] = str(dt_res.get("proof_format") or "ascii")
        meta["lrat_add_steps"] = int(dt_res.get("add_steps", 0) or 0)
        meta["lrat_delete_steps"] = int(dt_res.get("delete_steps", 0) or 0)
        meta["lrat_rat_steps"] = int(dt_res.get("rat_steps", 0) or 0)
        meta["pure_rup_verified"] = bool(dt_res.get("pure_rup_verified", False))
        if target_backend == "python":
            meta["builtin_lrat"] = True
        else:
            meta["subprocess_called"] = True
            meta["verifier_cmd"] = verifier_cmd
            meta["verifier_bin"] = resolved_bin
            meta["verifier_rc"] = dt_res.get("raw_backend_rc")
            meta["verifier_elapsed_s"] = dt_elapsed

        if not dt_res.get("verified"):
            rsn = str(dt_res.get("reason") or f"LRAT_VERIFIER_REJECTED:{verifier_cmd}")
            if (
                verifier_cmd in ("cake_lpr", "cake_lsr")
                and resolved_bin is None
                and "PYTHON_TRACK_SIZE_CAP_EXCEEDED" in rsn
            ):
                return "UNVERIFIABLE", f"VERIFIER_BINARY_UNAVAILABLE:{verifier_cmd}", meta
            if rsn.startswith("BACKEND_TIMEOUT"):
                return "UNVERIFIABLE", f"VERIFIER_TIMEOUT:{verifier_cmd}:{drat_trim_timeout_s}s", meta
            if rsn.startswith("PROOF_INVALID_UTF8"):
                rsn = f"UNREADABLE_OR_INVALID_UTF8_PROOF_INPUT:{rsn}"
            elif rsn.startswith("CNF_INVALID_UTF8"):
                rsn = f"UNREADABLE_OR_INVALID_UTF8_CNF_INPUT:{rsn}"
            return "REJECTED", rsn, meta

        if verifier_cmd in ("cake_lpr", "cake_lsr") and resolved_bin is None:
            return "UNVERIFIABLE", f"VERIFIER_BINARY_UNAVAILABLE:{verifier_cmd}", meta

        meta["verifier_cmd"] = verifier_cmd
        meta["live_proof_verified"] = True
        if meta["upstream_verified"]:
            meta["verification_level"] = "UPSTREAM_AND_POLICY_VERIFIED"
        if verifier_cmd == "builtin-lrat":
            return (
                "VERIFIED",
                f"lrat:builtin-lrat_verified:add_steps={meta['lrat_add_steps']}:cnf={cnf_sha[:12]}:proof={proof_sha[:12]}",
                meta,
            )
        return (
            "VERIFIED",
            f"lrat:{verifier_cmd}_live_verified:rc=0:cnf={cnf_sha[:12]}:proof={proof_sha[:12]}",
            meta,
        )

    # Hardened standalone path (DRAT verifiers, lrat-check, or standalone pre-#219 execution)
    proof_payload_bytes: Optional[bytes] = None
    if proof_path is not None:
        proof_disk_raw, prf_err = _read_regular_file_bytes_nofollow(proof_path, label="PROOF_PATH")
        if prf_err is not None or proof_disk_raw is None:
            return "REJECTED", prf_err or "PROOF_PATH_MISSING", meta
        actual_proof_sha = hashlib.sha256(proof_disk_raw).hexdigest()
        if actual_proof_sha != proof_sha:
            return "REJECTED", f"PROOF_SHA256_MISMATCH:expected={proof_sha},got={actual_proof_sha}", meta
        proof_payload_bytes, prf_compressed, prf_dec_err = _decompress_if_compressed(
            proof_disk_raw, proof_path, label="PROOF"
        )
        if prf_dec_err is not None or proof_payload_bytes is None:
            return "REJECTED", prf_dec_err or "CORRUPT_COMPRESSED_PROOF", meta
        meta["proof_compressed"] = prf_compressed
        meta["proof_content_sha256"] = hashlib.sha256(proof_payload_bytes).hexdigest()
    elif proof_text is not None:
        actual_proof_sha = sha256_text(proof_text)
        if actual_proof_sha != proof_sha:
            return "REJECTED", f"PROOF_SHA256_MISMATCH:expected={proof_sha},got={actual_proof_sha}", meta
        proof_payload_bytes = proof_text.encode("utf-8")

    cnf_payload_bytes: Optional[bytes] = None
    if bundle is not None:
        if not is_sha256_hex(bundle.get("cnf_sha256")):
            return "REJECTED", "MISSING_ORBIT_CNF_BINDING_REQUIRED", meta
        if bundle["cnf_sha256"] != cnf_sha:
            return "REJECTED", f"CNF_NOT_BOUND_TO_MISSING_ORBIT_CNF:expected={bundle['cnf_sha256']},got={cnf_sha}", meta
        if cnf_path is not None:
            cnf_disk_raw, cnf_err = _read_regular_file_bytes_nofollow(cnf_path, label="CNF_PATH")
            if cnf_err is not None or cnf_disk_raw is None:
                return "REJECTED", cnf_err or "CNF_PATH_MISSING", meta
            cnf_payload_bytes, cnf_compressed, cnf_dec_err = _decompress_if_compressed(
                cnf_disk_raw, cnf_path, label="CNF"
            )
            if cnf_dec_err is not None or cnf_payload_bytes is None:
                return "REJECTED", cnf_dec_err or "CORRUPT_COMPRESSED_CNF", meta
            cnf_disk_sha = hashlib.sha256(cnf_disk_raw).hexdigest()
            cnf_content_sha = hashlib.sha256(cnf_payload_bytes).hexdigest()
            effective_cnf_sha = cnf_content_sha if cnf_compressed else cnf_disk_sha
            if effective_cnf_sha != bundle["cnf_sha256"]:
                return (
                    "REJECTED",
                    f"CNF_PATH_MISMATCH_WITH_MISSING_ORBIT_CNF:expected={bundle['cnf_sha256']},got={effective_cnf_sha}",
                    meta,
                )
            meta["cnf_compressed"] = cnf_compressed
            meta["cnf_on_disk_sha256"] = cnf_disk_sha
            meta["cnf_content_sha256"] = cnf_content_sha
    elif coverage_mode == "exhaustive":
        return "REJECTED", "MISSING_ORBIT_CNF_BINDING_REQUIRED", meta
    elif cnf_path is not None:
        cnf_disk_raw, cnf_err = _read_regular_file_bytes_nofollow(cnf_path, label="CNF_PATH")
        if cnf_err is not None or cnf_disk_raw is None:
            return "REJECTED", cnf_err or "CNF_PATH_MISSING", meta
        cnf_payload_bytes, cnf_compressed, cnf_dec_err = _decompress_if_compressed(
            cnf_disk_raw, cnf_path, label="CNF"
        )
        if cnf_dec_err is not None or cnf_payload_bytes is None:
            return "REJECTED", cnf_dec_err or "CORRUPT_COMPRESSED_CNF", meta
        cnf_disk_sha = hashlib.sha256(cnf_disk_raw).hexdigest()
        cnf_content_sha = hashlib.sha256(cnf_payload_bytes).hexdigest()
        matched_cnf = (cnf_sha == cnf_disk_sha) or (cnf_compressed and cnf_sha == cnf_content_sha)
        if not matched_cnf:
            return "REJECTED", f"CNF_SHA256_MISMATCH:expected={cnf_disk_sha},got={cnf_sha}", meta
        meta["cnf_compressed"] = cnf_compressed
        meta["cnf_on_disk_sha256"] = cnf_disk_sha
        meta["cnf_content_sha256"] = cnf_content_sha
    else:
        return "UNVERIFIABLE", "CNF_UNAVAILABLE_FOR_HASH_BINDING", meta

    if challenge_witness_mask is not None and bundle is not None and eval_cnf_on_mask_fn is not None:
        eval_res = eval_cnf_on_mask_fn(challenge_witness_mask, bundle)
        if eval_res.get("satisfies_all_clauses"):
            return (
                "REJECTED",
                f"MISSING_ORBIT_CNF_SAT_BY_WITNESS:clauses_sat={eval_res['total_clauses_checked']}/"
                f"{eval_res['total_clauses_checked']}",
                meta,
            )

    if policy_requested and proof_payload_bytes is None:
        return "REJECTED", "PROOF_REQUIRED_FOR_LRAT_POLICY", meta
    if verifier_cmd == "builtin-lrat" and proof_payload_bytes is None:
        return "UNVERIFIABLE", "PROOF_REQUIRED_FOR_BUILTIN_LRAT", meta

    decoded_cnf_str: Optional[str] = None
    decoded_lrat_str: Optional[str] = None
    is_binary_lrat = False
    parsed_nv = 0
    parsed_nc = 0

    if proof_payload_bytes is not None:
        try:
            if cnf_payload_bytes is not None:
                decoded_cnf_str = cnf_payload_bytes.decode("utf-8")
            elif bundle is not None:
                lines = [f"p cnf {bundle['num_vars']} {bundle['num_clauses']}"]
                lines.extend(" ".join(str(lit) for lit in cl) + " 0" for cl in bundle["clauses"])
                decoded_cnf_str = chr(10).join(lines) + chr(10)
                cnf_payload_bytes = decoded_cnf_str.encode("ascii")
            else:
                return "UNVERIFIABLE", "CNF_UNAVAILABLE_FOR_VERIFIER", meta
        except UnicodeDecodeError:
            return "REJECTED", "UNREADABLE_OR_INVALID_UTF8_PROOF_INPUT", meta

        parsed_nv, parsed_nc, hdr_err = _extract_dimacs_header(decoded_cnf_str)
        if hdr_err is not None:
            return "REJECTED", hdr_err, meta

        if fmt == "lrat":
            if _is_probable_binary_lrat(proof_payload_bytes, proof_path):
                is_binary_lrat = True
                meta["proof_wire_format"] = "binary"
                decoded_lrat_str, bin_err = _decode_binary_lrat_bytes_to_ascii(proof_payload_bytes, parsed_nc)
                if bin_err is not None or decoded_lrat_str is None:
                    return "REJECTED", bin_err or "BINARY_LRAT_DECODE_ERROR", meta
            else:
                meta["proof_wire_format"] = "ascii"
                try:
                    decoded_lrat_str = proof_payload_bytes.decode("utf-8")
                except UnicodeDecodeError:
                    return "REJECTED", "UNREADABLE_OR_INVALID_UTF8_PROOF_INPUT", meta

    # Always run strict Python LRAT framing/proof check on standalone fmt=="lrat" (blocks garbage & policy bypass)
    if fmt == "lrat" and decoded_cnf_str is not None and decoded_lrat_str is not None:
        from .lrat_checker import verify_lrat_text

        lrat_res = verify_lrat_text(
            decoded_cnf_str,
            decoded_lrat_str,
            require_pure_rup=require_pure_rup,
            expected_add_steps=expected_add_steps,
        )
        meta["builtin_lrat"] = True
        meta["lrat_add_steps"] = lrat_res.get("add_steps", 0)
        meta["lrat_delete_steps"] = lrat_res.get("delete_steps", 0)
        meta["lrat_rat_steps"] = lrat_res.get("rat_steps", 0)
        meta["pure_rup_verified"] = bool(lrat_res.get("pure_rup_verified", False))
        if not lrat_res.get("verified"):
            return "REJECTED", str(lrat_res.get("reason", "BUILTIN_LRAT_REJECTED")), meta
        if verifier_cmd == "builtin-lrat":
            meta["verifier_cmd"] = "builtin-lrat"
            meta["live_proof_verified"] = True
            if meta["upstream_verified"]:
                meta["verification_level"] = "UPSTREAM_AND_POLICY_VERIFIED"
            return (
                "VERIFIED",
                f"lrat:builtin-lrat_verified:add_steps={meta['lrat_add_steps']}:cnf={cnf_sha[:12]}:proof={proof_sha[:12]}",
                meta,
            )

    bin_name = "drat-trim" if verifier_cmd in ALLOWED_DRAT_VERIFIERS else str(verifier_cmd)
    verifier_bin = find_binary(bin_name)
    if verifier_bin is None and proof_payload_bytes is not None:
        return "UNVERIFIABLE", f"VERIFIER_BINARY_UNAVAILABLE:{verifier_cmd}", meta

    if verifier_bin is not None and proof_payload_bytes is not None:
        with tempfile.TemporaryDirectory(prefix="proofgate_verify_") as tmpdir:
            tmp = Path(tmpdir)
            os.chmod(tmp, 0o700)
            cnf_file = tmp / "verified_orbit.cnf"
            if cnf_payload_bytes is not None:
                cnf_file.write_bytes(cnf_payload_bytes)
            elif bundle is not None:
                written_cnf_sha = write_cnf_bundle(cnf_file, bundle)
                if written_cnf_sha != cnf_sha:
                    return "REJECTED", "WRITTEN_CNF_SHA256_MISMATCH", meta
            else:
                return "UNVERIFIABLE", "CNF_UNAVAILABLE_FOR_VERIFIER", meta

            cake_id_shift = 0
            run_cnf_file = cnf_file
            if fmt == "lrat" and require_pure_rup and verifier_cmd in ("cake_lpr", "cake_lsr"):
                guarded_cnf = tmp / "verified_orbit_pure_rup.cnf"
                g_err = _write_orbit_pure_rup_guarded_cnf(cnf_file, guarded_cnf, parsed_nv, parsed_nc)
                if g_err is not None:
                    return "REJECTED", g_err, meta
                run_cnf_file = guarded_cnf
                cake_id_shift = (2 * parsed_nv) if parsed_nv > 0 else 0

            emit_lrat = verifier_cmd == "drat-trim -L"
            lrat_out = tmp / "verified_core.lrat"
            meta["subprocess_called"] = True
            meta["verifier_cmd"] = verifier_cmd
            meta["verifier_bin"] = verifier_bin
            t_dt = time.time()

            if verifier_cmd == "cake_lsr":
                if is_binary_lrat and cake_id_shift == 0:
                    blrat_stdin = proof_payload_bytes
                else:
                    try:
                        blrat_stdin = _encode_ascii_lrat_to_binary_bytes(
                            decoded_lrat_str or "",
                            id_shift=cake_id_shift,
                            num_clauses=parsed_nc,
                            omit_deletions=bool(require_pure_rup),
                        )
                    except ValueError as exc:
                        return "REJECTED", f"ASCII_TO_BINARY_LRAT_ENCODE_FAILED:{exc}", meta
                v_run = _run_bounded_orbit_verifier(
                    [verifier_bin, "--", str(run_cnf_file)],
                    timeout_s=float(drat_trim_timeout_s),
                    input_bytes=blrat_stdin,
                )
            else:
                if verifier_cmd == "lrat-check" and is_binary_lrat and decoded_lrat_str is not None:
                    p_file = tmp / "verified_proof.lrat"
                    p_file.write_text(decoded_lrat_str, encoding="ascii")
                elif verifier_cmd == "cake_lpr" and cake_id_shift > 0 and decoded_lrat_str is not None:
                    p_file = tmp / "verified_proof.blrat"
                    try:
                        p_file.write_bytes(
                            _encode_ascii_lrat_to_binary_bytes(
                                decoded_lrat_str,
                                id_shift=cake_id_shift,
                                num_clauses=parsed_nc,
                                omit_deletions=True,
                            )
                        )
                    except ValueError as exc:
                        return "REJECTED", f"ASCII_TO_BINARY_LRAT_ENCODE_FAILED:{exc}", meta
                else:
                    ext_sfx = "blrat" if is_binary_lrat else str(fmt)
                    p_file = tmp / f"verified_proof.{ext_sfx}"
                    p_file.write_bytes(proof_payload_bytes)
                argv = [verifier_bin, str(run_cnf_file), str(p_file)]
                if emit_lrat:
                    argv.extend(["-L", str(lrat_out)])
                v_run = _run_bounded_orbit_verifier(
                    argv,
                    timeout_s=float(drat_trim_timeout_s),
                    input_bytes=None,
                )

            dt_elapsed = round(time.time() - t_dt, 3)
            meta["verifier_elapsed_s"] = dt_elapsed
            st_kind = v_run["status"]
            if st_kind == "TIMEOUT":
                return "UNVERIFIABLE", f"VERIFIER_TIMEOUT:{verifier_cmd}:{drat_trim_timeout_s}s", meta
            if st_kind == "EXEC_FAILED":
                return "REJECTED", f"VERIFIER_EXEC_FAILED:{verifier_cmd}", meta
            if st_kind == "STDIO_OVERFLOW":
                return "REJECTED", f"VERIFIER_STDIO_OVERFLOW:{verifier_cmd}", meta
            if st_kind == "PIPE_CLOSED_EARLY":
                return "REJECTED", f"VERIFIER_PIPE_CLOSED_EARLY:{verifier_cmd}", meta
            if st_kind == "INVALID_TIMEOUT":
                return "REJECTED", "INVALID_TIMEOUT_SECONDS", meta

            stdout_txt = v_run["stdout"]
            stderr_txt = v_run["stderr"]
            proc_rc = v_run["rc"]
            meta["verifier_rc"] = proc_rc
            if fmt == "drat":
                meta["drat_trim_bin"] = verifier_bin
                meta["drat_trim_rc"] = proc_rc
                meta["drat_trim_elapsed_s"] = dt_elapsed
            if emit_lrat:
                if proc_rc == 0 and "s VERIFIED" in stdout_txt and lrat_out.is_file() and lrat_out.stat().st_size > 0:
                    lrat_sha = sha256_file(lrat_out)
                    if "lrat_sha256" in cert and lrat_sha != cert.get("lrat_sha256"):
                        return (
                            "REJECTED",
                            f"LRAT_SHA256_MISMATCH:expected={cert.get('lrat_sha256')},got={lrat_sha}",
                            meta,
                        )
                    meta["drat_trim_live"] = True
                    meta["lrat_sha256"] = lrat_sha
                    meta["lrat_bytes"] = lrat_out.stat().st_size
                    meta["live_proof_verified"] = True
                    if meta["upstream_verified"]:
                        meta["verification_level"] = "UPSTREAM_AND_POLICY_VERIFIED"
                    return (
                        "VERIFIED",
                        f"{fmt}:drat-trim_-L_live_verified:rc=0:cnf={cnf_sha[:12]}:proof={proof_sha[:12]}:lrat={lrat_sha[:12]}",
                        meta,
                    )
                return "REJECTED", f"DRAT_TRIM_REJECTED:rc={proc_rc}", meta
            if fmt == "drat":
                if proc_rc == 0 and "s VERIFIED" in stdout_txt:
                    meta["drat_trim_live"] = True
                    meta["live_proof_verified"] = True
                    if meta["upstream_verified"]:
                        meta["verification_level"] = "UPSTREAM_AND_POLICY_VERIFIED"
                    return (
                        "VERIFIED",
                        f"{fmt}:drat-trim_live_verified:rc=0:cnf={cnf_sha[:12]}:proof={proof_sha[:12]}",
                        meta,
                    )
                return "REJECTED", f"DRAT_TRIM_REJECTED:rc={proc_rc}", meta
            if verifier_cmd in ("cake_lpr", "cake_lsr"):
                cake_ok = (
                    proc_rc == 0
                    and stderr_txt.strip() == ""
                    and "NOT VERIFIED" not in stdout_txt.upper()
                    and any(ln.strip() == "s VERIFIED UNSAT" for ln in stdout_txt.splitlines())
                )
                if cake_ok:
                    meta["live_proof_verified"] = True
                    if meta["upstream_verified"]:
                        meta["verification_level"] = "UPSTREAM_AND_POLICY_VERIFIED"
                    return (
                        "VERIFIED",
                        f"{fmt}:{verifier_cmd}_live_verified:rc=0:cnf={cnf_sha[:12]}:proof={proof_sha[:12]}",
                        meta,
                    )
                return "REJECTED", f"LRAT_VERIFIER_REJECTED:{verifier_cmd}:rc={proc_rc}", meta
            if (
                proc_rc == 0
                and "NOT VERIFIED" not in stdout_txt.upper()
                and any(ln.strip() in ("c VERIFIED", "s VERIFIED", "s VERIFIED UNSAT") for ln in stdout_txt.splitlines())
            ):
                meta["live_proof_verified"] = True
                if meta["upstream_verified"]:
                    meta["verification_level"] = "UPSTREAM_AND_POLICY_VERIFIED"
                return (
                    "VERIFIED",
                    f"{fmt}:{verifier_cmd}_live_verified:rc=0:cnf={cnf_sha[:12]}:proof={proof_sha[:12]}",
                    meta,
                )
            return "REJECTED", f"LRAT_VERIFIER_REJECTED:{verifier_cmd}:rc={proc_rc}", meta

    if proof_path is None and proof_text is None:
        return "UNVERIFIABLE", "PROOF_ARTIFACT_NOT_PROVIDED", meta

    return "UNVERIFIABLE", "DRAT_TRIM_BINARY_UNAVAILABLE_AND_NO_EXACT_SPACE_UNSAT", meta


def verify_orbit_exhaustion_receipt(
    receipt: Mapping[str, Any],
    *,
    group_order_expected: int,
    is_valid_fn: Callable[[int], bool],
    canonical_and_stab_fn: Callable[[int], Tuple[int, int]],
    expand_orbits_fn: Optional[Callable[[Sequence[int]], List[int]]] = None,
    build_missing_orbit_cnf_fn: Optional[Callable[[Sequence[int]], Mapping[str, Any]]] = None,
    eval_cnf_on_mask_fn: Optional[Callable[[int, Mapping[str, Any]], Mapping[str, Any]]] = None,
    expected_full_orbits: Optional[Set[int]] = None,
    challenge_witness_mask: Optional[int] = None,
    cnf_bundle: Optional[Mapping[str, Any]] = None,
    cnf_path: Optional[Path] = None,
    exact_valid_space_masks: Optional[Set[int]] = None,
    proof_path: Optional[Path] = None,
    proof_text: Optional[str] = None,
    upstream_pin_sha256: Optional[str] = None,
    upstream_artifact_path: Optional[Path] = None,
    require_pure_rup: bool = False,
    expected_add_steps: Optional[int] = None,
    completeness_certificate_verifier: Optional[
        Callable[[Mapping[str, Any], Set[int], int], Tuple[str, str]]
    ] = None,
) -> Dict[str, Any]:
    """Fail-closed domain-agnostic verifier for `domain_spec.kind == 'finite_orbit_exhaustion'`."""
    if not isinstance(receipt, Mapping):
        return {
            "outcome": "REJECTED",
            "exit_code": 2,
            "qed_accept_allowed": False,
            "trust_boundary": TRUST_BOUNDARY_NOTE,
            "reasons": ["RECEIPT_NOT_OBJECT"],
        }
    errors: List[str] = list(validate_receipt_schema(receipt))
    if receipt.get("qed_accept_allowed") is not False and "EPISTEMIC_VIOLATION_QED_ACCEPT_ALLOWED" not in errors:
        errors.append("EPISTEMIC_VIOLATION_QED_ACCEPT_ALLOWED")

    tb = receipt.get("trust_boundary")
    if tb is not None:
        if not isinstance(tb, Mapping) or tb.get("drat_lrat_proves_cnf_unsat_only") is not True:
            errors.append("INVALID_TRUST_BOUNDARY_UNSAT_ONLY_FLAG")
        elif not isinstance(tb.get("semantic_encoding_verified"), bool):
            errors.append("INVALID_TRUST_BOUNDARY_SEMANTIC_FLAG")
        elif not isinstance(tb.get("scope_note"), str) or not tb.get("scope_note"):
            errors.append("INVALID_TRUST_BOUNDARY_SCOPE_NOTE")

    ds = receipt.get("domain_spec")
    if not isinstance(ds, Mapping) or ds.get("kind") != "finite_orbit_exhaustion":
        return {
            "outcome": "REJECTED",
            "exit_code": 2,
            "qed_accept_allowed": False,
            "trust_boundary": TRUST_BOUNDARY_NOTE,
            "reasons": list(dict.fromkeys(errors + ["INVALID_DOMAIN_KIND"])),
        }

    status = receipt.get("status")
    valid_group_order_expected = (
        not isinstance(group_order_expected, bool)
        and isinstance(group_order_expected, int)
        and group_order_expected >= 1
    )
    if not valid_group_order_expected:
        errors.append(f"INVALID_GROUP_ORDER_EXPECTED:{group_order_expected}")
    group_order = ds.get("group_order")
    if not isinstance(group_order, int) or isinstance(group_order, bool) or group_order != group_order_expected:
        errors.append(f"GROUP_ORDER_MISMATCH:declared={group_order},actual={group_order_expected}")

    coverage_mode = ds.get("coverage_mode")
    gen_method = ds.get("generation_method")
    hereditary_proved = ds.get("hereditary_closure_proved")
    if status == "NO_COUNTEREXAMPLE":
        if coverage_mode != "exhaustive":
            errors.append(f"INCOMPLETE_COVERAGE_MODE_FOR_NO_CE:{coverage_mode}")
        if gen_method == "optimal_base_superset" and hereditary_proved is not True:
            errors.append("NON_HEREDITARY_SUPERSET_PRUNING_UNPROVED")

    reps = ds.get("canonical_orbit_masks")
    declared_orbit_count = ds.get("declared_orbit_count")
    declared_labeled_count = ds.get("declared_labeled_count")
    if not isinstance(reps, list) or len(reps) == 0:
        return {
            "outcome": "REJECTED",
            "exit_code": 2,
            "qed_accept_allowed": False,
            "trust_boundary": TRUST_BOUNDARY_NOTE,
            "reasons": list(dict.fromkeys(errors + ["EMPTY_ORBIT_LIST"])),
        }
    if declared_orbit_count != len(reps):
        errors.append(f"ORBIT_COUNT_MISMATCH:declared={declared_orbit_count},len={len(reps)}")

    seen_reps: Set[int] = set()
    orbit_stab_sum = 0
    invalid_count = 0
    noncanonical_count = 0
    duplicate_count = 0

    for mask in reps:
        if not isinstance(mask, int) or isinstance(mask, bool):
            errors.append("NON_INT_ORBIT_MASK")
            continue
        if not is_valid_fn(mask):
            invalid_count += 1
        canon, stab = canonical_and_stab_fn(mask)
        if canon != mask:
            noncanonical_count += 1
        if (
            isinstance(stab, bool)
            or not isinstance(stab, int)
            or stab < 1
            or not valid_group_order_expected
            or (group_order_expected % stab) != 0
        ):
            errors.append(
                f"LAGRANGE_STABILIZER_VIOLATION:mask={mask},group_order={group_order_expected},stab={stab}"
            )
            continue
        if canon in seen_reps:
            duplicate_count += 1
        else:
            seen_reps.add(canon)
            orbit_stab_sum += group_order_expected // stab

    if invalid_count > 0:
        errors.append(f"INVALID_ORBIT_REPRESENTATIVES:{invalid_count}")
    if noncanonical_count > 0:
        errors.append(f"NONCANONICAL_ORBIT_REPRESENTATIVES:{noncanonical_count}")
    if duplicate_count > 0:
        errors.append(f"DUPLICATE_ORBIT_REPRESENTATIVES:{duplicate_count}")
    if declared_labeled_count != orbit_stab_sum:
        errors.append(
            f"ORBIT_STABILIZER_SUM_MISMATCH:declared={declared_labeled_count},computed={orbit_stab_sum}"
        )

    if challenge_witness_mask is not None and status == "NO_COUNTEREXAMPLE":
        if is_valid_fn(challenge_witness_mask):
            w_canon, _ = canonical_and_stab_fn(challenge_witness_mask)
            if w_canon not in seen_reps:
                errors.append(f"ORBIT_EXHAUSTION_INCOMPLETE_WITNESS_MISSING:canon_mask={w_canon}")

    completeness_proof_source: Optional[str] = None
    unverifiable_reasons: List[str] = []
    cert_meta: Dict[str, Any] = {}

    replay_verified = False
    if expected_full_orbits is not None and status == "NO_COUNTEREXAMPLE":
        try:
            raw_expected = list(expected_full_orbits)
        except TypeError:
            raw_expected = None
        if raw_expected is None or any(isinstance(x, bool) or not isinstance(x, int) or x < 0 for x in raw_expected):
            errors.append("INVALID_EXPECTED_FULL_ORBITS_FROM_ADAPTER")
        else:
            expected_set = set(raw_expected)
            missing = expected_set - seen_reps
            extra = seen_reps - expected_set
            if missing or extra:
                errors.append(
                    f"ORBIT_EXHAUSTION_INCOMPLETE_REPLAY_MISMATCH:missing={len(missing)},extra={len(extra)}"
                )
            else:
                replay_verified = True
                completeness_proof_source = "independent_bounded_replay"

    proof_supplied = (proof_path is not None) or (proof_text is not None)
    lrat_policy_requested = bool(require_pure_rup) or (expected_add_steps is not None)
    trusted_policy_requested = (
        upstream_pin_sha256 is not None
        or upstream_artifact_path is not None
        or lrat_policy_requested
    )
    cert_required_by_caller = trusted_policy_requested or proof_supplied or (cnf_path is not None)
    cert = ds.get("completeness_certificate")
    if cert is None:
        if trusted_policy_requested:
            errors.append("MISSING_COMPLETENESS_CERTIFICATE_FOR_TRUSTED_POLICY")
        elif cert_required_by_caller:
            errors.append(
                "COMPLETENESS_CERTIFICATE_REJECTED:MISSING_COMPLETENESS_CERTIFICATE_FOR_PROOF_OR_CNF"
            )
    elif status in ("NO_COUNTEREXAMPLE", "INCOMPLETE", "COUNTEREXAMPLE_FOUND") or cert_required_by_caller:
        if completeness_certificate_verifier is not None:
            if cert_required_by_caller:
                errors.append(
                    "COMPLETENESS_CERTIFICATE_REJECTED:CUSTOM_VERIFIER_INCOMPATIBLE_WITH_TRUSTED_POLICY"
                )
            elif not replay_verified:
                cert_status, cert_reason = completeness_certificate_verifier(cert, seen_reps, orbit_stab_sum)
                if cert_status == "VERIFIED":
                    completeness_proof_source = f"verified_certificate:{cert_reason}"
                elif cert_status == "REJECTED":
                    errors.append(f"COMPLETENESS_CERTIFICATE_REJECTED:{cert_reason}")
                else:
                    unverifiable_reasons.append(f"COMPLETENESS_CERTIFICATE_UNVERIFIABLE:{cert_reason}")
        else:
            cert_status, cert_reason, cert_meta = verify_drat_lrat_completeness_certificate(
                cert,
                coverage_mode=str(coverage_mode or ""),
                seen_reps=seen_reps,
                expand_orbits_fn=expand_orbits_fn,
                build_missing_orbit_cnf_fn=build_missing_orbit_cnf_fn,
                eval_cnf_on_mask_fn=eval_cnf_on_mask_fn,
                cnf_bundle=cnf_bundle,
                cnf_path=cnf_path,
                challenge_witness_mask=challenge_witness_mask,
                exact_valid_space_masks=exact_valid_space_masks,
                proof_path=proof_path,
                proof_text=proof_text,
                upstream_pin_sha256=upstream_pin_sha256,
                upstream_artifact_path=upstream_artifact_path,
                require_pure_rup=require_pure_rup,
                expected_add_steps=expected_add_steps,
            )
            if cert_status == "VERIFIED":
                if completeness_proof_source is None:
                    completeness_proof_source = f"verified_certificate:{cert_reason}"
                else:
                    completeness_proof_source = f"{completeness_proof_source}+verified_certificate:{cert_reason}"
            elif cert_status == "REJECTED":
                errors.append(f"COMPLETENESS_CERTIFICATE_REJECTED:{cert_reason}")
            else:
                if not replay_verified or proof_supplied or lrat_policy_requested:
                    unverifiable_reasons.append(f"COMPLETENESS_CERTIFICATE_UNVERIFIABLE:{cert_reason}")

    if errors:
        errors = list(dict.fromkeys(errors))
        out: Dict[str, Any] = {
            "outcome": "REJECTED",
            "exit_code": 2,
            "qed_accept_allowed": False,
            "orbit_stabilizer_sum": orbit_stab_sum,
            "trust_boundary": TRUST_BOUNDARY_NOTE,
            "reasons": errors,
        }
        if cert_meta:
            out["cert_meta"] = cert_meta
        return out

    if unverifiable_reasons:
        out = {
            "outcome": "UNVERIFIABLE_LOCAL_DATA",
            "exit_code": 2,
            "qed_accept_allowed": False,
            "orbit_stabilizer_sum": orbit_stab_sum,
            "trust_boundary": TRUST_BOUNDARY_NOTE,
            "reasons": unverifiable_reasons,
        }
        if cert_meta:
            out["cert_meta"] = cert_meta
        return out

    if status == "NO_COUNTEREXAMPLE" and coverage_mode == "exhaustive" and completeness_proof_source is None:
        return {
            "outcome": "UNVERIFIABLE_LOCAL_DATA",
            "exit_code": 2,
            "qed_accept_allowed": False,
            "orbit_stabilizer_sum": orbit_stab_sum,
            "trust_boundary": TRUST_BOUNDARY_NOTE,
            "reasons": ["EXHAUSTIVE_COMPLETENESS_UNPROVED_NO_REPLAY_OR_CERT"],
        }

    if status == "INCOMPLETE":
        inc_out: Dict[str, Any] = {
            "outcome": "INCOMPLETE_VERIFIED_PARTIAL" if completeness_proof_source is not None else "INCOMPLETE_UNPROVED",
            "exit_code": 2,
            "qed_accept_allowed": False,
            "orbit_stabilizer_sum": orbit_stab_sum,
            "completeness_proof": completeness_proof_source,
            "trust_boundary": TRUST_BOUNDARY_NOTE,
            "reasons": [
                f"ORBIT_RECEIPT_INCOMPLETE_NON_EXHAUSTIVE:orbits={len(seen_reps)},labeled={orbit_stab_sum},"
                f"proof={completeness_proof_source}"
            ],
        }
        if cert_meta:
            inc_out["cert_meta"] = cert_meta
        return inc_out

    if status == "COUNTEREXAMPLE_FOUND":
        if challenge_witness_mask is None or not is_valid_fn(challenge_witness_mask):
            ce_rej: Dict[str, Any] = {
                "outcome": "UNVERIFIABLE_LOCAL_DATA",
                "exit_code": 2,
                "qed_accept_allowed": False,
                "orbit_stabilizer_sum": orbit_stab_sum,
                "trust_boundary": TRUST_BOUNDARY_NOTE,
                "reasons": ["COUNTEREXAMPLE_STATUS_REQUIRES_VERIFIED_WITNESS_MASK"],
            }
            if cert_meta:
                ce_rej["cert_meta"] = cert_meta
            return ce_rej
        ce_out: Dict[str, Any] = {
            "outcome": "COUNTEREXAMPLE_VERIFIED",
            "exit_code": 2,
            "qed_accept_allowed": False,
            "orbit_stabilizer_sum": orbit_stab_sum,
            "trust_boundary": TRUST_BOUNDARY_NOTE,
            "reasons": [f"COUNTEREXAMPLE_WITNESS_VERIFIED:mask={challenge_witness_mask}"],
        }
        if cert_meta:
            ce_out["cert_meta"] = cert_meta
        return ce_out

    if status != "NO_COUNTEREXAMPLE" or coverage_mode != "exhaustive" or completeness_proof_source is None:
        return {
            "outcome": "REJECTED",
            "exit_code": 2,
            "qed_accept_allowed": False,
            "orbit_stabilizer_sum": orbit_stab_sum,
            "trust_boundary": TRUST_BOUNDARY_NOTE,
            "reasons": [
                f"NON_EXHAUSTIVE_OR_UNPROVED_TERMINAL_STATE:status={status},coverage_mode={coverage_mode}"
            ],
        }

    res: Dict[str, Any] = {
        "outcome": "VERIFIED",
        "exit_code": 0,
        "qed_accept_allowed": False,
        "orbit_stabilizer_sum": orbit_stab_sum,
        "completeness_proof": completeness_proof_source,
        "trust_boundary": TRUST_BOUNDARY_NOTE,
        "reasons": [
            f"ORBIT_EXHAUSTION_VERIFIED:orbits={len(seen_reps)},labeled={orbit_stab_sum},"
            f"group_order={group_order_expected},proof={completeness_proof_source}"
        ],
    }
    if cert_meta:
        res["cert_meta"] = cert_meta
    return res


def _load_adapter(adapter_path: Path) -> Any:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(str(adapter_path), flags)
    except OSError as exc:
        if exc.errno in (errno.ENOENT, errno.ENOTDIR):
            raise FileNotFoundError(errno.ENOENT, "No such file or directory", str(adapter_path)) from exc
        if exc.errno == getattr(errno, "ELOOP", 40):
            raise ValueError(f"ADAPTER_SYMLINK_FORBIDDEN:{adapter_path}") from exc
        raise OSError(f"ADAPTER_OPEN_FAILED:{exc.strerror or exc}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"ADAPTER_NOT_REGULAR_FILE:{adapter_path}")
        if st.st_size > MAX_ORBIT_RECEIPT_BYTES:
            raise ValueError(f"ADAPTER_TOO_LARGE:{st.st_size}>{MAX_ORBIT_RECEIPT_BYTES}")
        chunks: List[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > MAX_ORBIT_RECEIPT_BYTES:
                raise ValueError(f"ADAPTER_TOO_LARGE:>{MAX_ORBIT_RECEIPT_BYTES}")
            chunks.append(chunk)
        raw_src = b"".join(chunks)
    finally:
        os.close(fd)
    src_text = raw_src.decode("utf-8")
    code_obj = compile(src_text, str(adapter_path), "exec")
    mod = types.ModuleType("proofgate_orbit_adapter")
    mod.__file__ = str(adapter_path)
    sys.modules["proofgate_orbit_adapter"] = mod
    exec(code_obj, mod.__dict__)
    return mod.build_domain_adapter()



MAX_ORBIT_RECEIPT_BYTES: int = 10 * 1024 * 1024
MAX_ORBIT_JSON_DEPTH: int = 64


def _check_json_nesting_depth(text: str, max_depth: int = MAX_ORBIT_JSON_DEPTH) -> None:
    """Iterative O(n) JSON nesting-depth guard (independent of Python C-stack limits)."""
    depth = 0
    in_str = False
    escape = False
    bslash = chr(92)
    dquote = chr(34)
    for ch in text:
        if in_str:
            if escape:
                escape = False
            elif ch == bslash:
                escape = True
            elif ch == dquote:
                in_str = False
            continue
        if ch == dquote:
            in_str = True
        elif ch == "{" or ch == "[":
            depth += 1
            if depth > max_depth:
                raise ValueError(f"RECEIPT_JSON_DEPTH_EXCEEDED:{depth}>{max_depth}")
        elif ch == "}" or ch == "]":
            if depth > 0:
                depth -= 1


def _reject_duplicate_json_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"DUPLICATE_JSON_KEY:{k}")
        out[k] = v
    return out


def _reject_nonfinite_json_constant(token: str) -> Any:
    raise ValueError(f"NONFINITE_JSON_CONSTANT:{token}")


def load_orbit_receipt_json(path: Path, max_bytes: int = MAX_ORBIT_RECEIPT_BYTES) -> Dict[str, Any]:
    """Fail-closed regular-file JSON loader (O_NOFOLLOW, S_ISREG, <=10 MiB, no BOM/dups/NaN)."""
    if max_bytes < 1:
        raise ValueError("INVALID_MAX_BYTES")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        raise OSError(f"RECEIPT_OPEN_FAILED:{exc.strerror or exc}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError("RECEIPT_NOT_REGULAR_FILE")
        if st.st_size > max_bytes:
            raise ValueError(f"RECEIPT_TOO_LARGE:{st.st_size}>{max_bytes}")
        chunks: List[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise ValueError(f"RECEIPT_TOO_LARGE:>{max_bytes}")
            chunks.append(chunk)
        raw = b"".join(chunks)
    finally:
        os.close(fd)

    if raw.startswith(bytes([0xEF, 0xBB, 0xBF])):
        raise ValueError("RECEIPT_UTF8_BOM_FORBIDDEN")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError(f"RECEIPT_INVALID_UTF8:{exc}") from exc
    _check_json_nesting_depth(text)
    try:
        obj = json.loads(
            text,
            object_pairs_hook=_reject_duplicate_json_keys,
            parse_constant=_reject_nonfinite_json_constant,
        )
    except RecursionError as exc:
        raise ValueError("RECEIPT_JSON_DEPTH_EXCEEDED") from exc
    if not isinstance(obj, dict):
        raise ValueError("RECEIPT_NOT_OBJECT")
    return obj


def run_orbit_self_test() -> Dict[str, Any]:
    """Zero-setup built-in self-test using C4 acting on 2-subsets of a 4-element set."""
    def _rot(mask: int, k: int) -> int:
        k = k % 4
        return ((mask << k) | (mask >> (4 - k))) & 0xF

    def _is_valid(mask: int) -> bool:
        return isinstance(mask, int) and 0 <= mask < 16 and bin(mask).count("1") == 2

    def _canon_and_stab(mask: int) -> Tuple[int, int]:
        imgs = [_rot(mask, k) for k in range(4)]
        canon = min(imgs)
        stab = sum(1 for x in imgs if x == mask)
        return canon, stab

    def _expand(reps: Sequence[int]) -> List[int]:
        seen: Set[int] = set()
        for r in reps:
            for k in range(4):
                seen.add(_rot(r, k))
        return sorted(seen)

    full_orbits = {3, 5}
    valid_receipt: Dict[str, Any] = {
        "schema_version": "proofgate.precheck.v2.2",
        "claim_id": "SELF-TEST-C4-K2",
        "status": "NO_COUNTEREXAMPLE",
        "qed_accept_allowed": False,
        "trust_boundary": {
            "drat_lrat_proves_cnf_unsat_only": True,
            "semantic_encoding_verified": False,
            "scope_note": TRUST_BOUNDARY_NOTE,
        },
        "domain_spec": {
            "kind": "finite_orbit_exhaustion",
            "group_order": 4,
            "coverage_mode": "exhaustive",
            "generation_method": "direct_exact",
            "hereditary_closure_proved": True,
            "declared_orbit_count": 2,
            "declared_labeled_count": 6,
            "canonical_orbit_masks": [3, 5],
        },
    }
    r_valid = verify_orbit_exhaustion_receipt(
        valid_receipt,
        group_order_expected=4,
        is_valid_fn=_is_valid,
        canonical_and_stab_fn=_canon_and_stab,
        expand_orbits_fn=_expand,
        expected_full_orbits=full_orbits,
    )

    incomplete_receipt = json.loads(json.dumps(valid_receipt))
    incomplete_receipt["domain_spec"]["canonical_orbit_masks"] = [3]
    incomplete_receipt["domain_spec"]["declared_orbit_count"] = 1
    incomplete_receipt["domain_spec"]["declared_labeled_count"] = 4
    r_incomplete = verify_orbit_exhaustion_receipt(
        incomplete_receipt,
        group_order_expected=4,
        is_valid_fn=_is_valid,
        canonical_and_stab_fn=_canon_and_stab,
        expand_orbits_fn=_expand,
        expected_full_orbits=None,
    )

    tampered_qed = json.loads(json.dumps(valid_receipt))
    tampered_qed["qed_accept_allowed"] = True
    r_qed = verify_orbit_exhaustion_receipt(
        tampered_qed,
        group_order_expected=4,
        is_valid_fn=_is_valid,
        canonical_and_stab_fn=_canon_and_stab,
        expand_orbits_fn=_expand,
        expected_full_orbits=full_orbits,
    )

    checks = [
        {
            "name": "valid_exhaustive_c4_replay",
            "passed": r_valid["outcome"] == "VERIFIED" and r_valid["exit_code"] == 0 and r_valid["orbit_stabilizer_sum"] == 6 and r_valid["qed_accept_allowed"] is False,
            "outcome": r_valid["outcome"],
            "exit_code": r_valid["exit_code"],
        },
        {
            "name": "fail_closed_unproved_exhaustive_without_cert",
            "passed": r_incomplete["outcome"] == "UNVERIFIABLE_LOCAL_DATA" and r_incomplete["exit_code"] == 2,
            "outcome": r_incomplete["outcome"],
            "exit_code": r_incomplete["exit_code"],
        },
        {
            "name": "fail_closed_qed_accept_allowed_true",
            "passed": r_qed["outcome"] == "REJECTED" and r_qed["exit_code"] == 2,
            "outcome": r_qed["outcome"],
            "exit_code": r_qed["exit_code"],
        },
    ]
    return {
        "schema_version": "proofgate.orbit.selftest.v1",
        "all_pass": all(c["passed"] for c in checks),
        "qed_accept_allowed": False,
        "trust_boundary": TRUST_BOUNDARY_NOTE,
        "checks": checks,
    }


def cli_main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="orbit_exhaustion_gate.py",
        description="ProofGate v2.2 finite_orbit_exhaustion single-command verifier CLI.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("self-test", help="Run built-in C4 finite_orbit_exhaustion self-test.")

    p_schema = sub.add_parser("validate-schema", help="Validate receipt JSON against v2.2 schema.")
    p_schema.add_argument("--receipt", type=Path, required=True)

    p_ver = sub.add_parser("verify", help="Verify a finite_orbit_exhaustion receipt with a domain adapter.")
    p_ver.add_argument("--receipt", type=Path, required=True)
    p_ver.add_argument("--adapter", type=Path, required=True, help="Python file exporting build_domain_adapter().")
    p_ver.add_argument("--cnf", type=Path, default=None, help="Optional pre-generated DIMACS CNF file.")
    p_ver.add_argument("--proof", type=Path, default=None, help="Optional DRAT/LRAT proof file for live drat-trim -L.")
    p_ver.add_argument("--witness-mask", type=int, default=None, help="Optional challenge witness mask.")
    p_ver.add_argument(
        "--replay-from-adapter",
        action="store_true",
        help="Run adapter's independent bounded replay (if exported) as completeness proof.",
    )
    p_ver.add_argument(
        "--upstream-pin",
        type=str,
        default=None,
        help="Trusted 64-hex SHA-256 pin that cert.upstream_receipt_sha256 must match.",
    )
    p_ver.add_argument(
        "--upstream-artifact",
        type=Path,
        default=None,
        help="Trusted upstream artifact file whose SHA-256 must match cert.upstream_receipt_sha256.",
    )
    p_ver.add_argument(
        "--require-pure-rup",
        action="store_true",
        help="Trusted policy: reject any LRAT negative/RAT hint.",
    )
    p_ver.add_argument(
        "--expected-add-steps",
        type=int,
        default=None,
        help="Trusted policy: require exact LRAT add-step count.",
    )

    args = parser.parse_args(argv)
    if args.cmd == "self-test":
        st = run_orbit_self_test()
        print(json.dumps(st, indent=2, ensure_ascii=True))
        return 0 if st["all_pass"] else 2

    try:
        receipt = load_orbit_receipt_json(args.receipt)
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(json.dumps({"error": str(exc), "qed_accept_allowed": False, "trust_boundary": TRUST_BOUNDARY_NOTE}, indent=2, ensure_ascii=True))
        return 2

    if args.cmd == "validate-schema":
        errs = validate_receipt_schema(receipt)
        out = {"schema_valid": len(errs) == 0, "errors": errs, "qed_accept_allowed": False, "trust_boundary": TRUST_BOUNDARY_NOTE}
        print(json.dumps(out, indent=2, ensure_ascii=True))
        return 0 if not errs else 2

    try:
        adapter = _load_adapter(args.adapter)
        expected_full = adapter["replay_full_orbits"]() if args.replay_from_adapter else None
        res = verify_orbit_exhaustion_receipt(
            receipt,
            group_order_expected=adapter["group_order"],
            is_valid_fn=adapter["is_valid_fn"],
            canonical_and_stab_fn=adapter["canonical_and_stab_fn"],
            expand_orbits_fn=adapter.get("expand_orbits_fn"),
            build_missing_orbit_cnf_fn=adapter.get("build_missing_orbit_cnf_fn"),
            eval_cnf_on_mask_fn=adapter.get("eval_cnf_on_mask_fn"),
            expected_full_orbits=expected_full,
            challenge_witness_mask=args.witness_mask,
            cnf_path=args.cnf,
            proof_path=args.proof,
            upstream_pin_sha256=args.upstream_pin,
            upstream_artifact_path=args.upstream_artifact,
            require_pure_rup=bool(args.require_pure_rup),
            expected_add_steps=args.expected_add_steps,
        )
    except Exception as exc:
        print(json.dumps({"error": f"{type(exc).__name__}: {exc}", "qed_accept_allowed": False, "trust_boundary": TRUST_BOUNDARY_NOTE}, indent=2, ensure_ascii=True))
        return 2

    print(json.dumps(res, indent=2, ensure_ascii=True))
    return int(res["exit_code"])


if __name__ == "__main__":
    raise SystemExit(cli_main())
