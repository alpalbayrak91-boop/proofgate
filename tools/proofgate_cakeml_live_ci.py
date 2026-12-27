#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""SHA-256-Pinned Live HOL4/CakeML CI Gate (cake_lpr + cake_lsr, >64 MiB stream, fail-closed, RSS).

Executes on GitHub Actions runners without expanding the core check-lrat module:
1. Downloads and verifies SHA-256 of pinned upstream tanyongkiam/cake_lpr archive
   PLUS byte-exact SHA-256 digests of basis_ffi.c, Makefile, cake_lsr(.S), and cake_lpr(.S).
2. Compiles cake_lpr and cake_lsr with gcc and locks runtime --cake-sha256 pins.
3. Streams a real >64 MiB (>67,108,864 B decompressed) Pure-RUP Binary-LRAT (.blrat.gz)
   proof through ProofGate into live cake_lsr stdin while measuring Python & child peak RSS.
4. Proves fail-closed rejection (exit_code == 2, verified == False) on corrupted proofs:
   - CakeML raw_rc=0 fail-open trap (missing empty clause at end of proof),
   - Semantically invalid RUP step reaching live cake_lsr kernel (raw_rc=0 + stderr),
   - M03 truncated final 0x00 framing divergence,
   - Trailing garbage .blrat.xz container tampering,
   - Mismatched --cake-sha256 binary pin.
"""
from __future__ import annotations

import argparse
import gc
import gzip
import hashlib
import io
import json
import lzma
import os
import platform
import resource
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import importlib
import re
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from proofgate import lrat_dual_track as dt

DEFAULT_PINS_PATH = REPO_ROOT / "tools" / "cakeml_pins.json"


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(262144)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _read_proc_status_kib() -> Dict[str, int]:
    out: Dict[str, int] = {}
    p = Path("/proc/self/status")
    if not p.is_file():
        return out
    for ln in p.read_text(encoding="utf-8", errors="ignore").splitlines():
        for key in ("VmRSS:", "VmHWM:"):
            if ln.startswith(key):
                parts = ln.split()
                if len(parts) >= 2 and parts[1].isdigit():
                    out[key[:-1]] = int(parts[1])
    return out


def _ru_maxrss_mib(who: int) -> float:
    val = float(resource.getrusage(who).ru_maxrss)
    if sys.platform == "darwin":
        return round(val / (1024.0 * 1024.0), 3)
    return round(val / 1024.0, 3)


MAX_ARCHIVE_BYTES = 64 * 1024 * 1024
_SAFE_PIN_NAME_RE = re.compile(r"[A-Za-z0-9._-]+")
_HEX64_RE = re.compile(r"[0-9a-f]{64}")


def _write_new_regular_file(path: Path, data: bytes) -> None:
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(str(path), flags, 0o600)
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
    except Exception:
        path.unlink(missing_ok=True)
        raise


def safe_extract_pinned_sources(
    archive_bytes: bytes,
    pins: Dict[str, Any],
    dest_dir: Path,
) -> Dict[str, Path]:
    """Verify archive SHA-256 and safely extract only regular pinned source files."""
    expected_arch = str(pins["archive_sha256"]).lower()
    if not _HEX64_RE.fullmatch(expected_arch):
        raise ValueError(f"INVALID_ARCHIVE_SHA256_PIN:{expected_arch}")
    got_arch = _sha256_bytes(archive_bytes)
    if got_arch != expected_arch:
        raise ValueError(f"CAKEML_ARCHIVE_SHA256_MISMATCH:expected={expected_arch},got={got_arch}")

    src_pins: Dict[str, str] = {}
    for k, v in pins["source_sha256"].items():
        ks, vs = str(k), str(v).lower()
        if not _SAFE_PIN_NAME_RE.fullmatch(ks) or ks in (".", ".."):
            raise ValueError(f"UNSAFE_PIN_FILENAME:{ks}")
        if not _HEX64_RE.fullmatch(vs):
            raise ValueError(f"INVALID_SOURCE_SHA256_PIN:{ks}")
        src_pins[ks] = vs

    extracted: Dict[str, Path] = {}
    dest_dir.mkdir(parents=True, exist_ok=True)

    with tarfile.open(fileobj=io.BytesIO(archive_bytes), mode="r:gz") as tf:
        for member in tf.getmembers():
            raw_name = member.name
            if raw_name.startswith("/") or chr(92) in raw_name or chr(0) in raw_name:
                raise ValueError(f"UNSAFE_TAR_MEMBER_PATH:{raw_name}")
            parts = Path(raw_name).parts
            if ".." in parts:
                raise ValueError(f"UNSAFE_TAR_MEMBER_PATH:{raw_name}")
            if len(parts) != 2:
                continue
            fname = parts[1]
            if fname not in src_pins:
                continue
            if fname in extracted:
                raise ValueError(f"DUPLICATE_TAR_MEMBER:{raw_name}")
            if not member.isfile() or member.issym() or member.islnk():
                raise ValueError(f"NON_REGULAR_TAR_MEMBER:{raw_name}")
            fobj = tf.extractfile(member)
            if fobj is None:
                raise ValueError(f"EMPTY_TAR_MEMBER_HANDLE:{raw_name}")
            raw = fobj.read()
            got_sha = _sha256_bytes(raw)
            if got_sha != src_pins[fname]:
                raise ValueError(
                    f"CAKEML_SOURCE_SHA256_MISMATCH:{fname}:expected={src_pins[fname]},got={got_sha}"
                )
            out_f = dest_dir / fname
            _write_new_regular_file(out_f, raw)
            extracted[fname] = out_f

    missing = sorted(set(src_pins.keys()) - set(extracted.keys()))
    if missing:
        raise ValueError(f"CAKEML_MISSING_PINNED_SOURCES:{missing}")
    return extracted


def bootstrap_cakeml_binaries(
    bin_dir: Path,
    *,
    pins_path: Path = DEFAULT_PINS_PATH,
    local_archive: Optional[Path] = None,
    cc: str = "gcc",
) -> Dict[str, Any]:
    """Download/load pinned CakeML archive, verify source SHA-256s, compile cake_lpr & cake_lsr."""
    pins = json.loads(pins_path.read_text(encoding="utf-8"))
    if local_archive is not None:
        if local_archive.stat().st_size > MAX_ARCHIVE_BYTES:
            raise ValueError(f"ARCHIVE_TOO_LARGE:{local_archive.stat().st_size}")
        archive_bytes = local_archive.read_bytes()
    else:
        url = str(pins["archive_url"])
        parsed = urllib.parse.urlparse(url)
        if parsed.scheme != "https" or parsed.netloc != "codeload.github.com":
            raise ValueError(f"DISALLOWED_ARCHIVE_URL:{url}")
        req = urllib.request.Request(
            url,
            headers={"User-Agent": "ProofGate-CakeML-CI/1.0"},
        )
        with urllib.request.urlopen(req, timeout=60) as resp:
            chunks: List[bytes] = []
            total = 0
            while True:
                blk = resp.read(65536)
                if not blk:
                    break
                total += len(blk)
                if total > MAX_ARCHIVE_BYTES:
                    raise ValueError(f"ARCHIVE_TOO_LARGE:>{MAX_ARCHIVE_BYTES}")
                chunks.append(blk)
            archive_bytes = b"".join(chunks)

    bin_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="pg_cakeml_build_") as td:
        src_dir = Path(td)
        extracted = safe_extract_pinned_sources(archive_bytes, pins, src_dir)
        machine = platform.machine().lower()
        if machine in ("x86_64", "amd64"):
            lpr_asm = extracted["cake_lpr.S"]
            lsr_asm = extracted["cake_lsr.S"]
        elif machine in ("aarch64", "arm64"):
            lpr_asm = extracted["cake_lpr_arm8.S"]
            lsr_asm = extracted["cake_lsr_arm8.S"]
        else:
            raise RuntimeError(f"UNSUPPORTED_ARCH:{machine}")

        basis_c = extracted["basis_ffi.c"]
        out_lpr = bin_dir / "cake_lpr"
        out_lsr = bin_dir / "cake_lsr"

        for asm_p, out_p in ((lpr_asm, out_lpr), (lsr_asm, out_lsr)):
            tmp_p = bin_dir / f".{out_p.name}.tmp.{os.getpid()}"
            cmd = [cc, "-O2", "-g0", "-fno-ident", str(basis_c), str(asm_p), "-o", str(tmp_p)]
            try:
                proc = subprocess.run(cmd, capture_output=True, text=True, timeout=180, check=False)
                if proc.returncode != 0 or not tmp_p.is_file():
                    raise RuntimeError(f"GCC_BUILD_FAILED:{out_p.name}:rc={proc.returncode}:{proc.stderr}")
                tmp_p.chmod(0o755)
                os.replace(tmp_p, out_p)
            except Exception:
                tmp_p.unlink(missing_ok=True)
                raise

    lpr_sha = _sha256_file(out_lpr)
    lsr_sha = _sha256_file(out_lsr)
    manifest = {
        "upstream_commit": pins["upstream_commit"],
        "archive_sha256": pins["archive_sha256"],
        "arch": platform.machine(),
        "cake_lpr_path": str(out_lpr),
        "cake_lpr_sha256": lpr_sha,
        "cake_lpr_bytes": out_lpr.stat().st_size,
        "cake_lsr_path": str(out_lsr),
        "cake_lsr_sha256": lsr_sha,
        "cake_lsr_bytes": out_lsr.stat().st_size,
    }
    (bin_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def synthesize_over_64mib_blrat_gz(cnf_out: Path, gz_out: Path) -> Tuple[int, int]:
    """Generate a real >64 MiB (>67,108,864 B decompressed) valid Pure-RUP .blrat.gz proof."""
    num_vars = 2048
    num_steps = 17200
    cnf_out.write_text(
        f"p cnf {num_vars} 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n",
        encoding="utf-8",
    )
    enc = dt.encode_leb128
    clause_lits = b"".join([enc(2)] + [enc(2 * v) for v in range(3, num_vars + 1)])
    hint_tail = clause_lits + b"\x00" + enc(2) + enc(4) + b"\x00"

    decompressed_bytes = 0
    with gzip.open(gz_out, "wb", compresslevel=1) as gz:
        buf = bytearray()
        for cid in range(5, 5 + num_steps):
            ec = enc(2 * cid)
            buf.extend(b"a" + ec + hint_tail + b"d" + ec + b"\x00")
            if len(buf) >= 1048576:
                decompressed_bytes += len(buf)
                gz.write(buf)
                buf.clear()
        c_pos1 = 5 + num_steps
        buf.extend(b"a" + enc(2 * c_pos1) + enc(2) + b"\x00" + enc(2) + enc(4) + b"\x00")
        c_neg1 = c_pos1 + 1
        buf.extend(b"a" + enc(2 * c_neg1) + enc(3) + b"\x00" + enc(6) + enc(8) + b"\x00")
        c_empty = c_pos1 + 2
        buf.extend(b"a" + enc(2 * c_empty) + b"\x00" + enc(2 * c_pos1) + enc(2 * c_neg1) + b"\x00")
        decompressed_bytes += len(buf)
        gz.write(buf)
    return decompressed_bytes, num_steps + 3


def _gate2_worker_entry(payload_json: str) -> Dict[str, Any]:
    cfg = json.loads(payload_json)
    mod_name, func_name = str(cfg["verify_callable_spec"]).split(":", 1)
    verify_fn = getattr(importlib.import_module(mod_name), func_name)
    gc.collect()
    st_before = _read_proc_status_kib()
    ru_before = _ru_maxrss_mib(resource.RUSAGE_SELF)
    res = verify_fn(
        Path(cfg["big_cnf"]),
        Path(cfg["big_gz"]),
        backend="cake_lsr",
        require_pure_rup=True,
        strict_deletions=True,
        expected_add_steps=int(cfg["expected_adds"]),
        cake_lsr_bin=str(cfg["lsr_bin"]),
        cake_sha256_pin=str(cfg["lsr_sha"]),
        cml_heap_mib=800,
        timeout_s=180.0,
    )
    st_after = _read_proc_status_kib()
    ru_after = _ru_maxrss_mib(resource.RUSAGE_SELF)
    child_peak = _ru_maxrss_mib(resource.RUSAGE_CHILDREN)
    if "VmHWM" in st_before and "VmHWM" in st_after:
        hwm_delta = round(max(0.0, (st_after["VmHWM"] - st_before["VmHWM"]) / 1024.0), 3)
        peak_mib = round(st_after["VmHWM"] / 1024.0, 3)
    else:
        hwm_delta = round(max(0.0, ru_after - ru_before), 3)
        peak_mib = ru_after
    return {
        "result": res,
        "python_hwm_delta_mib": hwm_delta,
        "python_peak_rss_mib": peak_mib,
        "cake_lsr_peak_rss_mib": child_peak,
    }


def _run_gate2_isolated_subprocess(
    *,
    big_cnf: Path,
    big_gz: Path,
    expected_adds: int,
    lsr_bin: str,
    lsr_sha: str,
    verify_callable_spec: str,
) -> Dict[str, Any]:
    payload = json.dumps(
        {
            "big_cnf": str(big_cnf),
            "big_gz": str(big_gz),
            "expected_adds": expected_adds,
            "lsr_bin": lsr_bin,
            "lsr_sha": lsr_sha,
            "verify_callable_spec": verify_callable_spec,
        }
    )
    proc = subprocess.run(
        [sys.executable, str(Path(__file__).resolve()), "--gate2-worker-json", payload],
        capture_output=True,
        text=True,
        timeout=240,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"GATE2_WORKER_FAILED:rc={proc.returncode}:{proc.stderr}")
    return json.loads(proc.stdout)


def run_live_cakeml_gates(
    bin_dir: Path,
    *,
    pins_path: Path = DEFAULT_PINS_PATH,
) -> Dict[str, Any]:
    """Execute SHA-256 pin, real >64 MiB streaming, fail-closed corruption, and RSS budget gates."""
    pins = json.loads(pins_path.read_text(encoding="utf-8"))
    budgets = pins["rss_budgets"]
    lpr_bin = bin_dir / "cake_lpr"
    lsr_bin = bin_dir / "cake_lsr"
    if not lpr_bin.is_file() or not lsr_bin.is_file():
        raise RuntimeError(f"MISSING_CAKEML_BINARIES_IN:{bin_dir}")

    lpr_sha = _sha256_file(lpr_bin)
    lsr_sha = _sha256_file(lsr_bin)
    bad_sha = ("0" if lsr_sha[0] != "0" else "1") + lsr_sha[1:]

    with tempfile.TemporaryDirectory(prefix="pg_cakeml_live_gate_") as td:
        d = Path(td)

        # --- Gate 1: SHA-256 Pinned cake_lsr & cake_lpr + Wrong-Pin Fail-Closed ---
        small_cnf_gz = d / "small.cnf.gz"
        small_cnf_gz.write_bytes(gzip.compress(b"p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"))
        small_lrat_txt = "5 1 0 1 2 0\n6 -1 0 3 4 0\n7 0 5 6 0\n"
        small_lrat_xz = d / "small.lrat.xz"
        small_lrat_xz.write_bytes(lzma.compress(small_lrat_txt.encode("utf-8")))
        small_blrat = dt.ascii_lrat_to_binary(small_lrat_txt)
        small_blrat_gz = d / "small.blrat.gz"
        small_blrat_gz.write_bytes(gzip.compress(small_blrat))

        r_lsr_pin = dt.verify_lrat_stream_files(
            small_cnf_gz,
            small_lrat_xz,
            backend="cake_lsr",
            require_pure_rup=True,
            strict_deletions=True,
            cake_lsr_bin=str(lsr_bin),
            cake_sha256_pin=lsr_sha,
            cml_heap_mib=512,
        )
        if not r_lsr_pin["verified"] or r_lsr_pin["exit_code"] != 0:
            raise RuntimeError(f"GATE1_CAKE_LSR_VALID_FAILED:{r_lsr_pin}")

        r_lpr_pin = dt.verify_lrat_stream_files(
            small_cnf_gz,
            small_blrat_gz,
            backend="cake_lpr",
            require_pure_rup=True,
            strict_deletions=True,
            cake_lpr_bin=str(lpr_bin),
            cake_sha256_pin=lpr_sha,
            cml_heap_mib=512,
        )
        if not r_lpr_pin["verified"] or r_lpr_pin["exit_code"] != 0:
            raise RuntimeError(f"GATE1_CAKE_LPR_VALID_FAILED:{r_lpr_pin}")

        r_bad_pin = dt.verify_lrat_stream_files(
            small_cnf_gz,
            small_blrat_gz,
            backend="cake_lsr",
            cake_lsr_bin=str(lsr_bin),
            cake_sha256_pin=bad_sha,
            cml_heap_mib=512,
        )
        if r_bad_pin["verified"] or r_bad_pin["exit_code"] != 2 or r_bad_pin["reason"] != "CAKE_BINARY_SHA256_MISMATCH":
            raise RuntimeError(f"GATE1_BAD_PIN_FAIL_OPEN:{r_bad_pin}")

        # --- Gate 2: Real >64 MiB Streaming into Live cake_lsr + RSS Budget ---
        big_cnf = d / "over64.cnf"
        big_gz = d / "over64.blrat.gz"
        t_gen0 = time.perf_counter()
        raw_blrat_bytes, expected_adds = synthesize_over_64mib_blrat_gz(big_cnf, big_gz)
        gen_ms = round((time.perf_counter() - t_gen0) * 1000.0, 2)
        min_req_bytes = int(budgets["min_decompressed_blrat_bytes"])
        if raw_blrat_bytes < min_req_bytes:
            raise RuntimeError(f"GATE2_STREAM_UNDER_64MIB:{raw_blrat_bytes}<{min_req_bytes}")

        g2 = _run_gate2_isolated_subprocess(
            big_cnf=big_cnf,
            big_gz=big_gz,
            expected_adds=expected_adds,
            lsr_bin=str(lsr_bin),
            lsr_sha=lsr_sha,
            verify_callable_spec=os.environ.get(
                "PROOFGATE_GATE2_VERIFY_SPEC",
                "proofgate.lrat_dual_track:verify_lrat_stream_files",
            ),
        )
        r_big = g2["result"]
        py_rss_delta_mib = float(g2["python_hwm_delta_mib"])
        py_ru_after = float(g2["python_peak_rss_mib"])
        child_ru_peak_mib = float(g2["cake_lsr_peak_rss_mib"])

        if not r_big["verified"] or r_big["exit_code"] != 0 or r_big["add_steps"] != expected_adds:
            raise RuntimeError(f"GATE2_OVER64MIB_LIVE_CAKE_LSR_FAILED:{r_big}")

        if py_rss_delta_mib > float(budgets["max_python_rss_delta_mib"]):
            raise RuntimeError(f"GATE2_PYTHON_RSS_DELTA_EXCEEDED:{py_rss_delta_mib}")
        if py_ru_after > float(budgets["max_python_peak_rss_mib"]):
            raise RuntimeError(f"GATE2_PYTHON_PEAK_RSS_EXCEEDED:{py_ru_after}")
        if child_ru_peak_mib > float(budgets["max_cake_lsr_peak_rss_mib"]):
            raise RuntimeError(f"GATE2_CAKE_LSR_PEAK_RSS_EXCEEDED:{child_ru_peak_mib}")

        # --- Gate 3: Corrupted Proofs & CakeML raw_rc=0 Fail-Closed Matrix ---
        # 3a. No empty clause derived (raw CakeML returns exit code 0 + stderr!)
        no_empty_blrat = d / "no_empty.blrat"
        no_empty_blrat.write_bytes(dt.ascii_lrat_to_binary("5 1 0 1 2 0\n"))
        raw_probe = subprocess.run(
            [str(lsr_bin), "--CML_HEAP_SIZE=256", "--", str(big_cnf)],
            input=no_empty_blrat.read_bytes(),
            capture_output=True,
            timeout=30,
            check=False,
        )
        r_3a = dt.verify_lrat_stream_files(
            big_cnf, no_empty_blrat, backend="cake_lsr", cake_lsr_bin=str(lsr_bin), cake_sha256_pin=lsr_sha, cml_heap_mib=256
        )
        if raw_probe.returncode != 0:
            raise RuntimeError(f"GATE3A_RAW_PROBE_UNEXPECTED_RC:{raw_probe.returncode}")
        if r_3a["verified"] or r_3a["exit_code"] != 2 or r_3a.get("reason") != "LRAT_NO_EMPTY_CLAUSE_DERIVED":
            raise RuntimeError(f"GATE3A_NO_EMPTY_CLAUSE_FAIL_OPEN:{r_3a}")

        # 3b. Semantically invalid RUP step (passes pregate framing, reaches live cake_lsr, raw_rc=0 + stderr)
        sat_cnf = d / "sat.cnf"
        sat_cnf.write_text("p cnf 2 2\n1 2 0\n-1 -2 0\n", encoding="utf-8")
        bad_rup_blrat = d / "bad_rup.blrat.gz"
        bad_rup_blrat.write_bytes(gzip.compress(dt.ascii_lrat_to_binary("3 0 1 2 0\n")))
        r_3b_lsr = dt.verify_lrat_stream_files(
            sat_cnf, bad_rup_blrat, backend="cake_lsr", cake_lsr_bin=str(lsr_bin), cake_sha256_pin=lsr_sha, cml_heap_mib=256
        )
        r_3b_lpr = dt.verify_lrat_stream_files(
            sat_cnf, bad_rup_blrat, backend="cake_lpr", cake_lpr_bin=str(lpr_bin), cake_sha256_pin=lpr_sha, cml_heap_mib=256
        )
        for tag, r_3b in (("cake_lsr", r_3b_lsr), ("cake_lpr", r_3b_lpr)):
            if r_3b["verified"] or r_3b["exit_code"] != 2 or not r_3b["reason"].startswith("BACKEND_STDERR_NONEMPTY:"):
                raise RuntimeError(f"GATE3B_BAD_RUP_{tag}_FAIL_OPEN:{r_3b}")

        # 3c. M03 truncated final 0x00 byte
        m03_blrat = d / "m03.blrat"
        m03_blrat.write_bytes(small_blrat[:-1])
        r_3c = dt.verify_lrat_stream_files(
            small_cnf_gz, m03_blrat, backend="cake_lsr", cake_lsr_bin=str(lsr_bin), cake_sha256_pin=lsr_sha, cml_heap_mib=256
        )
        if r_3c["verified"] or r_3c["exit_code"] != 2 or "TRUNCATED" not in r_3c["reason"]:
            raise RuntimeError(f"GATE3C_M03_FAIL_OPEN:{r_3c}")

        # 3d. Trailing garbage on .blrat.xz
        garb_xz = d / "garb.blrat.xz"
        garb_xz.write_bytes(lzma.compress(small_blrat) + b"TRAILING_GARBAGE_BYTES")
        r_3d = dt.verify_lrat_stream_files(
            small_cnf_gz, garb_xz, backend="cake_lsr", cake_lsr_bin=str(lsr_bin), cake_sha256_pin=lsr_sha, cml_heap_mib=256
        )
        if r_3d["verified"] or r_3d["exit_code"] != 2 or not r_3d["reason"].startswith("PROOF_DECOMPRESS_ERROR:"):
            raise RuntimeError(f"GATE3D_XZ_GARBAGE_FAIL_OPEN:{r_3d}")

    return {
        "ok": True,
        "verdict": "ALL_LIVE_CAKEML_GATES_PASSED",
        "upstream_commit": pins["upstream_commit"],
        "cake_lpr_sha256": lpr_sha,
        "cake_lsr_sha256": lsr_sha,
        "over_64mib_stream": {
            "decompressed_blrat_bytes": raw_blrat_bytes,
            "decompressed_blrat_mib": round(raw_blrat_bytes / (1024.0 * 1024.0), 3),
            "add_steps": expected_adds,
            "gen_elapsed_ms": gen_ms,
            "verify_elapsed_ms": r_big["elapsed_ms"],
            "python_rss_delta_mib": py_rss_delta_mib,
            "python_peak_rss_mib": py_ru_after,
            "cake_lsr_peak_rss_mib": child_ru_peak_mib,
        },
        "fail_closed_matrix": {
            "raw_cake_lsr_rc_on_no_empty_clause": raw_probe.returncode,
            "gate_3a_no_empty_reason": r_3a["reason"],
            "gate_3b_bad_rup_lsr_reason": r_3b_lsr["reason"],
            "gate_3b_bad_rup_lpr_reason": r_3b_lpr["reason"],
            "gate_3c_m03_reason": r_3c["reason"],
            "gate_3d_xz_trailing_garbage_reason": r_3d["reason"],
            "gate_1_bad_pin_reason": r_bad_pin["reason"],
        },
    }


def _write_step_summary(report: Dict[str, Any]) -> None:
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY", "").strip()
    if not summary_path:
        return
    s = report["over_64mib_stream"]
    fc = report["fail_closed_matrix"]
    md = (
        "## ProofGate Live HOL4/CakeML Runner Gate\n\n"
        f"- **Upstream `tanyongkiam/cake_lpr` commit**: `{report['upstream_commit']}`\n"
        f"- **`cake_lsr` SHA-256**: `{report['cake_lsr_sha256']}`\n"
        f"- **`cake_lpr` SHA-256**: `{report['cake_lpr_sha256']}`\n"
        f"- **Live `>64 MiB` `.blrat.gz` stream**: `{s['decompressed_blrat_mib']} MiB` "
        f"(`{s['decompressed_blrat_bytes']}` B, `{s['add_steps']}` add steps) verified in `{s['verify_elapsed_ms']} ms`\n"
        f"- **RSS Telemetry**: Python delta `{s['python_rss_delta_mib']} MiB`, "
        f"Python peak `{s['python_peak_rss_mib']} MiB`, `cake_lsr` peak `{s['cake_lsr_peak_rss_mib']} MiB`\n"
        f"- **Fail-Closed Neutralization**: 3a raw CakeML `rc={fc['raw_cake_lsr_rc_on_no_empty_clause']}` "
        f"-> `{fc['gate_3a_no_empty_reason']}`; 3b bad RUP -> `{fc['gate_3b_bad_rup_lsr_reason']}` / "
        f"`{fc['gate_3b_bad_rup_lpr_reason']}`; M03 -> `{fc['gate_3c_m03_reason']}`\n"
    )
    with Path(summary_path).open("a", encoding="utf-8") as fh:
        fh.write(md)


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate Live CakeML Runner CI Gate")
    parser.add_argument("--pins", type=Path, default=DEFAULT_PINS_PATH)
    parser.add_argument("--bootstrap-dir", type=Path, default=None)
    parser.add_argument("--local-archive", type=Path, default=None)
    parser.add_argument("--run-gates", action="store_true")
    parser.add_argument("--bin-dir", type=Path, default=None)
    parser.add_argument("--report-out", type=Path, default=None)
    parser.add_argument("--gate2-worker-json", type=str, default=None)
    args = parser.parse_args(argv)

    if args.gate2_worker_json is not None:
        print(json.dumps(_gate2_worker_entry(args.gate2_worker_json)))
        return 0

    if args.bootstrap_dir is not None:
        manifest = bootstrap_cakeml_binaries(
            args.bootstrap_dir,
            pins_path=args.pins,
            local_archive=args.local_archive,
        )
        print(json.dumps(manifest, indent=2))
        if not args.run_gates:
            return 0

    if args.run_gates:
        target_dir = args.bin_dir or args.bootstrap_dir
        if target_dir is None:
            raise SystemExit("Specify --bin-dir or --bootstrap-dir with --run-gates")
        report = run_live_cakeml_gates(target_dir, pins_path=args.pins)
        if args.report_out is not None:
            args.report_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        _write_step_summary(report)
        print(json.dumps(report, indent=2))
        return 0

    parser.error("Specify --bootstrap-dir and/or --run-gates")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
