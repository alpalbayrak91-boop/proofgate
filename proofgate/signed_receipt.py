# SPDX-License-Identifier: MIT
"""Zero-dependency Ed25519 signed kernel-receipt verification and CLI helpers.

Provides fail-closed canonical JSON signing/verification over OpenSSL 3.x CLI,
strict receipt-to-file SHA-256 + byte-length binding (with O_NOFOLLOW),
Ed25519 SPKI public key enforcement, and RFC 8032 scalar malleability checks.
"""

from __future__ import annotations

import base64
import hashlib
import hmac
import json
import os
import pathlib
import re
import shutil
import stat
import subprocess
import tempfile
from typing import Any, Dict, List, Mapping, Optional, Tuple

DOMAIN_PREFIX: bytes = b"proofgate-receipt-v1\n"

# ASN.1 SubjectPublicKeyInfo header for Ed25519 (OID 1.3.101.112, 32-byte key -> 44 bytes DER)
_ED25519_SPKI_HEADER: bytes = bytes.fromhex("302a300506032b6570032100")
_ED25519_SPKI_LEN: int = 44

# Ed25519 group order L (RFC 8032 Section 5.1)
_ED25519_L: int = (1 << 252) + 27742317777372353535851937790883648493

_SHA256_HEX_RE = re.compile(r"[0-9a-f]{64}")
_SIGNATURE_STRIP_KEYS = frozenset({"signature_b64", "signature_alg"})
_OPENSSL_TIMEOUT_SEC: int = 15


def is_strict_int(value: object) -> bool:
    """Return True only for exact Python int (never bool)."""
    return type(value) is int


def _reject_duplicate_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise ValueError(f"Duplicate JSON key detected in receipt: {key!r}")
        out[key] = val
    return out


def _reject_json_constant(token: str) -> Any:
    raise ValueError(f"Non-standard JSON constant rejected: {token!r}")


def parse_receipt_json_strict(raw_bytes: bytes) -> Dict[str, Any]:
    """Strictly decode UTF-8 receipt JSON, rejecting BOM, duplicate keys, and NaN/Infinity."""
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise ValueError("UTF-8 BOM is not permitted in ProofGate receipt JSON.")
    try:
        text = raw_bytes.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"Receipt is not valid UTF-8: {exc}") from exc
    obj = json.loads(
        text,
        object_pairs_hook=_reject_duplicate_keys,
        parse_constant=_reject_json_constant,
    )
    if not isinstance(obj, dict):
        raise ValueError("Receipt JSON top-level value must be an object.")
    return obj


def _assert_ascii_keys(obj: Any) -> None:
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            if not isinstance(k, str) or not k.isascii():
                raise ValueError(f"Receipt JSON keys must be ASCII strings: {k!r}")
            _assert_ascii_keys(v)
    elif isinstance(obj, list):
        for item in obj:
            _assert_ascii_keys(item)


def canonical_receipt_bytes(receipt: Mapping[str, Any]) -> bytes:
    """Return domain-separated canonical JSON bytes for signing/verifying."""
    payload = {k: v for k, v in receipt.items() if k not in _SIGNATURE_STRIP_KEYS}
    _assert_ascii_keys(payload)
    body = json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")
    return DOMAIN_PREFIX + body


def hash_regular_file(path: pathlib.Path) -> Tuple[str, int]:
    """Open a regular file without following symlinks and return (sha256_hex, byte_len)."""
    p = pathlib.Path(path)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(str(p), flags)
    except OSError as exc:
        raise ValueError(f"Cannot open target file safely (symlinks rejected): {p}: {exc}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"Target path is not a regular file: {p}")
        h = hashlib.sha256()
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            h.update(chunk)
            total += len(chunk)
        return h.hexdigest(), total
    finally:
        os.close(fd)


def decode_ed25519_signature_b64(sig_b64: Any) -> bytes:
    """Strictly validate canonical Base64 Ed25519 signature (64 bytes, S < L)."""
    if not isinstance(sig_b64, str) or not sig_b64:
        raise ValueError("signature_b64 must be a non-empty string.")
    try:
        ascii_bytes = sig_b64.encode("ascii")
        raw = base64.b64decode(ascii_bytes, validate=True)
    except Exception as exc:
        raise ValueError(f"Malformed base64 signature_b64: {exc}") from exc
    if base64.b64encode(raw).decode("ascii") != sig_b64:
        raise ValueError("Non-canonical base64 encoding in signature_b64.")
    if len(raw) != 64:
        raise ValueError(f"Ed25519 signature must be exactly 64 bytes, got {len(raw)}.")
    scalar_s = int.from_bytes(raw[32:64], "little")
    if scalar_s >= _ED25519_L:
        raise ValueError("Ed25519 signature scalar S >= L (malleable signature rejected).")
    return raw


def validate_ed25519_pubkey_pem(pem_bytes: bytes) -> bytes:
    """Strictly validate a single Ed25519 SubjectPublicKeyInfo PEM block in pure Python."""
    try:
        text = pem_bytes.decode("ascii").strip()
    except UnicodeDecodeError as exc:
        raise ValueError(f"Public key PEM must be ASCII: {exc}") from exc
    begin = "-----BEGIN PUBLIC KEY-----"
    end = "-----END PUBLIC KEY-----"
    if text.count("-----BEGIN ") != 1 or text.count("-----END ") != 1:
        raise ValueError("Public key file must contain exactly one PEM PUBLIC KEY block.")
    if not (text.startswith(begin) and text.endswith(end)):
        raise ValueError("Public key PEM must use PUBLIC KEY header/footer (private keys rejected).")
    body_lines = [line.strip() for line in text.splitlines()[1:-1] if line.strip()]
    if not body_lines:
        raise ValueError("Empty PUBLIC KEY PEM body.")
    b64_str = "".join(body_lines)
    try:
        der = base64.b64decode(b64_str.encode("ascii"), validate=True)
    except Exception as exc:
        raise ValueError(f"Invalid base64 in PUBLIC KEY PEM: {exc}") from exc
    if len(der) != _ED25519_SPKI_LEN or not der.startswith(_ED25519_SPKI_HEADER):
        raise ValueError(
            "Public key is not a valid Ed25519 SubjectPublicKeyInfo key (OID 1.3.101.112, 44-byte DER)."
        )
    return der


def check_openssl_ed25519_available(openssl_bin: Optional[str] = None) -> Tuple[bool, str]:
    """Verify OpenSSL binary is available and supports Ed25519 (rejecting LibreSSL)."""
    exe = openssl_bin or shutil.which("openssl")
    if not exe:
        return False, "openssl binary not found on PATH; cannot perform Ed25519 operation."
    try:
        proc = subprocess.run(
            [exe, "version"],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=_OPENSSL_TIMEOUT_SEC,
        )
    except Exception as exc:
        return False, f"Failed to execute openssl version: {exc}"
    ver = (proc.stdout or proc.stderr or "").strip()
    if proc.returncode != 0 or not ver:
        return False, f"openssl version failed (rc={proc.returncode}): {ver}"
    if ver.lower().startswith("libressl"):
        return (
            False,
            f"Unsupported {ver}: macOS LibreSSL lacks reliable Ed25519 pkeyutl -rawin support. "
            "Install OpenSSL 3.x (e.g. brew install openssl@3) and pass --openssl-bin or update PATH.",
        )
    return True, exe


def generate_ed25519_keypair(
    priv_out: pathlib.Path,
    pub_out: pathlib.Path,
    *,
    force: bool = False,
    openssl_bin: Optional[str] = None,
) -> Dict[str, Any]:
    """Generate an Ed25519 keypair with 0600 permissions on the private key."""
    ok, exe_or_err = check_openssl_ed25519_available(openssl_bin)
    if not ok:
        raise RuntimeError(exe_or_err)
    exe = exe_or_err
    priv_p = pathlib.Path(priv_out)
    pub_p = pathlib.Path(pub_out)
    if not force and (priv_p.exists() or pub_p.exists()):
        raise FileExistsError("Key output file already exists (pass --force to overwrite).")
    priv_p.parent.mkdir(parents=True, exist_ok=True)
    pub_p.parent.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_priv = pathlib.Path(tmpdir) / "priv.pem"
        tmp_pub = pathlib.Path(tmpdir) / "pub.pem"
        p1 = subprocess.run(
            [exe, "genpkey", "-algorithm", "ED25519", "-out", str(tmp_priv)],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=_OPENSSL_TIMEOUT_SEC,
        )
        if p1.returncode != 0:
            raise RuntimeError(f"openssl genpkey failed: {(p1.stderr or p1.stdout).strip()}")
        p2 = subprocess.run(
            [exe, "pkey", "-in", str(tmp_priv), "-pubout", "-out", str(tmp_pub)],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=_OPENSSL_TIMEOUT_SEC,
        )
        if p2.returncode != 0:
            raise RuntimeError(f"openssl pkey -pubout failed: {(p2.stderr or p2.stdout).strip()}")
        priv_bytes = tmp_priv.read_bytes()
        pub_bytes = tmp_pub.read_bytes()
        validate_ed25519_pubkey_pem(pub_bytes)

        # Atomic 0600 write for private key (never world-readable even under permissive umask)
        if force and priv_p.exists():
            priv_p.unlink()
        fd = os.open(str(priv_p), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        try:
            os.fchmod(fd, 0o600)
            os.write(fd, priv_bytes)
        finally:
            os.close(fd)
        pub_p.write_bytes(pub_bytes)

    return {
        "status": "OK",
        "algorithm": "Ed25519",
        "private_key": str(priv_p),
        "public_key": str(pub_p),
        "public_key_sha256": hashlib.sha256(pub_bytes).hexdigest(),
    }


def sign_receipt_file(
    receipt_path: pathlib.Path,
    privkey_path: pathlib.Path,
    *,
    out_path: Optional[pathlib.Path] = None,
    openssl_bin: Optional[str] = None,
) -> Dict[str, Any]:
    """Sign a ProofGate kernel receipt JSON file with an Ed25519 private key."""
    ok, exe_or_err = check_openssl_ed25519_available(openssl_bin)
    if not ok:
        raise RuntimeError(exe_or_err)
    exe = exe_or_err
    rcpt_p = pathlib.Path(receipt_path)
    priv_p = pathlib.Path(privkey_path)
    if not rcpt_p.is_file():
        raise FileNotFoundError(f"Receipt file not found: {rcpt_p}")
    if not priv_p.is_file():
        raise FileNotFoundError(f"Private key file not found: {priv_p}")

    receipt = parse_receipt_json_strict(rcpt_p.read_bytes())
    msg_bytes = canonical_receipt_bytes(receipt)

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_in = pathlib.Path(tmpdir) / "payload.bin"
        tmp_sig = pathlib.Path(tmpdir) / "sig.bin"
        tmp_in.write_bytes(msg_bytes)
        proc = subprocess.run(
            [
                exe,
                "pkeyutl",
                "-sign",
                "-inkey",
                str(priv_p),
                "-rawin",
                "-in",
                str(tmp_in),
                "-out",
                str(tmp_sig),
            ],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=_OPENSSL_TIMEOUT_SEC,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"openssl pkeyutl -sign failed: {(proc.stderr or proc.stdout).strip()}")
        sig_raw = tmp_sig.read_bytes()
        if len(sig_raw) != 64:
            raise RuntimeError(f"Unexpected Ed25519 signature length: {len(sig_raw)}")

    sig_b64 = base64.b64encode(sig_raw).decode("ascii")
    # Self-verify canonical base64 + scalar S < L
    decode_ed25519_signature_b64(sig_b64)

    signed = {k: v for k, v in receipt.items() if k not in _SIGNATURE_STRIP_KEYS}
    signed["signature_alg"] = "Ed25519"
    signed["signature_b64"] = sig_b64

    dest = pathlib.Path(out_path) if out_path is not None else rcpt_p
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(
        json.dumps(signed, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    return {
        "status": "OK",
        "algorithm": "Ed25519",
        "receipt": str(dest),
        "payload_sha256": hashlib.sha256(msg_bytes).hexdigest(),
        "signature_b64": sig_b64,
    }


def verify_ed25519_receipt_signature(
    receipt: Mapping[str, Any],
    pubkey_path: Optional[pathlib.Path],
    *,
    openssl_bin: Optional[str] = None,
) -> Tuple[bool, str, str]:
    """Verify Ed25519 signature on a parsed receipt dict. Returns (ok, code, message)."""
    if pubkey_path is None:
        return False, "REJECT_PUBKEY_INVALID", "--pubkey is required to verify a signed receipt."
    pub_p = pathlib.Path(pubkey_path)
    try:
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
        fd = os.open(str(pub_p), flags)
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                return False, "REJECT_PUBKEY_INVALID", f"Public key path is not a regular file: {pub_p}"
            pem_bytes = os.read(fd, 65536)
        finally:
            os.close(fd)
    except OSError as exc:
        return False, "REJECT_PUBKEY_INVALID", f"Public key file could not be read safely: {pub_p}: {exc}"

    try:
        validate_ed25519_pubkey_pem(pem_bytes)
    except ValueError as exc:
        return False, "REJECT_PUBKEY_INVALID", str(exc)

    if "signature_b64" not in receipt or receipt.get("signature_b64") in (None, ""):
        return False, "REJECT_SIGNATURE_MISSING", "Receipt is missing mandatory signature_b64 field."

    try:
        sig_raw = decode_ed25519_signature_b64(receipt.get("signature_b64"))
    except ValueError as exc:
        return False, "REJECT_SIGNATURE_MALFORMED", str(exc)

    try:
        msg_bytes = canonical_receipt_bytes(receipt)
    except ValueError as exc:
        return False, "REJECT_RECEIPT_MALFORMED", str(exc)

    ok, exe_or_err = check_openssl_ed25519_available(openssl_bin)
    if not ok:
        return False, "REJECT_OPENSSL_UNAVAILABLE", exe_or_err
    exe = exe_or_err

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_in = pathlib.Path(tmpdir) / "payload.bin"
        tmp_sig = pathlib.Path(tmpdir) / "sig.bin"
        tmp_pub = pathlib.Path(tmpdir) / "pub.pem"
        tmp_in.write_bytes(msg_bytes)
        tmp_sig.write_bytes(sig_raw)
        tmp_pub.write_bytes(pem_bytes)
        try:
            proc = subprocess.run(
                [
                    exe,
                    "pkeyutl",
                    "-verify",
                    "-pubin",
                    "-inkey",
                    str(tmp_pub),
                    "-rawin",
                    "-in",
                    str(tmp_in),
                    "-sigfile",
                    str(tmp_sig),
                ],
                capture_output=True,
                text=True,
                stdin=subprocess.DEVNULL,
                timeout=_OPENSSL_TIMEOUT_SEC,
            )
        except subprocess.TimeoutExpired:
            return False, "REJECT_OPENSSL_UNAVAILABLE", "openssl pkeyutl -verify timed out."
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "signature verification failed").strip()
            return False, "REJECT_SIGNATURE_INVALID", f"Ed25519 signature verification failed: {detail}"
    return True, "SIGNED_KERNEL_VERIFIED", "Ed25519 signature verified against canonical receipt."


def _append_rejection(out_payload: Dict[str, Any], code: str, message: str) -> None:
    prev_verdict = out_payload.get("verdict")
    out_payload["verdict"] = "REJECT"
    viols = list(out_payload.get("violations") or [])
    if code not in viols:
        viols.append(code)
    out_payload["violations"] = viols
    if prev_verdict == "ACCEPT" or not out_payload.get("primary_code"):
        out_payload["primary_code"] = code
    findings = list(out_payload.get("findings") or [])
    findings.append({"code": code, "line": 1, "col": 1, "message": message})
    out_payload["findings"] = findings


def apply_check_lean_evidence_binding(
    out_payload: Dict[str, Any],
    lean_path: pathlib.Path,
    *,
    receipt_path: Optional[pathlib.Path] = None,
    require_receipt: bool = False,
    pubkey_path: Optional[pathlib.Path] = None,
    require_signed_receipt: bool = False,
    openssl_bin: Optional[str] = None,
) -> Dict[str, Any]:
    """Bind a kernel receipt (and optional Ed25519 signature) to a check-lean payload."""
    need_signed = bool(require_signed_receipt or pubkey_path is not None)
    need_receipt = bool(require_receipt or receipt_path is not None or need_signed)
    if not need_receipt:
        return out_payload

    binding_meta: Dict[str, Any] = {
        "receipt_path": str(receipt_path) if receipt_path is not None else None,
        "require_receipt": bool(require_receipt or need_signed),
        "require_signed_receipt": need_signed,
        "pubkey_path": str(pubkey_path) if pubkey_path is not None else None,
        "verified": False,
        "signature_verified": False,
    }
    out_payload["evidence_level"] = "UNVERIFIED_RECEIPT"
    out_payload["receipt_binding"] = binding_meta

    if receipt_path is None:
        _append_rejection(
            out_payload,
            "REJECT_RECEIPT_MALFORMED",
            "Kernel receipt is required (--require-receipt / --require-signed-receipt) but --receipt was not provided.",
        )
        return out_payload

    rcpt_p = pathlib.Path(receipt_path)
    try:
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
        fd = os.open(str(rcpt_p), flags)
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                raise ValueError(f"Receipt path is not a regular file: {rcpt_p}")
            chunks: List[bytes] = []
            while True:
                c = os.read(fd, 65536)
                if not c:
                    break
                chunks.append(c)
            raw_receipt = b"".join(chunks)
        finally:
            os.close(fd)
        receipt = parse_receipt_json_strict(raw_receipt)
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        _append_rejection(out_payload, "REJECT_RECEIPT_MALFORMED", f"Invalid kernel receipt JSON: {exc}")
        return out_payload

    # Signature verification first when requested (fail-closed)
    if need_signed:
        sig_ok, sig_code, sig_msg = verify_ed25519_receipt_signature(
            receipt,
            pubkey_path,
            openssl_bin=openssl_bin,
        )
        if not sig_ok:
            _append_rejection(out_payload, sig_code, sig_msg)
            return out_payload
        binding_meta["signature_verified"] = True

    # File hash + byte length binding (O_NOFOLLOW)
    try:
        actual_sha256, actual_bytes = hash_regular_file(lean_path)
    except ValueError as exc:
        _append_rejection(out_payload, "REJECT_RECEIPT_UNBOUND", str(exc))
        return out_payload

    r_sha = receipt.get("file_sha256")
    r_bytes = receipt.get("file_bytes")
    if not isinstance(r_sha, str) or not _SHA256_HEX_RE.fullmatch(r_sha):
        _append_rejection(
            out_payload,
            "REJECT_RECEIPT_UNBOUND",
            "Receipt file_sha256 must be a lowercase 64-character hex SHA-256 digest.",
        )
        return out_payload
    if not is_strict_int(r_bytes) or r_bytes < 0:
        _append_rejection(
            out_payload,
            "REJECT_RECEIPT_UNBOUND",
            "Receipt file_bytes must be a strict non-negative integer (booleans rejected).",
        )
        return out_payload
    if not hmac.compare_digest(r_sha, actual_sha256) or r_bytes != actual_bytes:
        _append_rejection(
            out_payload,
            "REJECT_RECEIPT_UNBOUND",
            f"Receipt digest/size mismatch: receipt=({r_sha[:12]}..., {r_bytes}B) vs target=({actual_sha256[:12]}..., {actual_bytes}B).",
        )
        return out_payload

    # Kernel verdict, timeout, and exit code policy checks (fail-closed)
    r_verdict = receipt.get("verdict")
    r_timed_out = receipt.get("timed_out")
    if r_verdict not in ("ACCEPT", "pass"):
        _append_rejection(
            out_payload,
            "REJECT_RECEIPT_KERNEL_FAILED",
            f"Receipt verdict is not passing: {r_verdict!r} (expected 'ACCEPT' or 'pass').",
        )
        return out_payload
    if r_timed_out is not False:
        _append_rejection(
            out_payload,
            "REJECT_RECEIPT_KERNEL_FAILED",
            f"Receipt timed_out must be strict False, got {r_timed_out!r}.",
        )
        return out_payload

    # Check exit codes: support either check-kernel schema (lean_rc + leanchecker_rc) or generic exit_code
    has_kernel_rcs = "lean_rc" in receipt or "leanchecker_rc" in receipt
    has_exit_code = "exit_code" in receipt
    if not has_kernel_rcs and not has_exit_code:
        _append_rejection(
            out_payload,
            "REJECT_RECEIPT_KERNEL_FAILED",
            "Receipt is missing kernel exit status (lean_rc/leanchecker_rc or exit_code).",
        )
        return out_payload
    if has_kernel_rcs:
        if not (is_strict_int(receipt.get("lean_rc")) and receipt.get("lean_rc") == 0):
            _append_rejection(
                out_payload,
                "REJECT_RECEIPT_KERNEL_FAILED",
                f"Receipt lean_rc must be strict int 0, got {receipt.get('lean_rc')!r}.",
            )
            return out_payload
        if not (is_strict_int(receipt.get("leanchecker_rc")) and receipt.get("leanchecker_rc") == 0):
            _append_rejection(
                out_payload,
                "REJECT_RECEIPT_KERNEL_FAILED",
                f"Receipt leanchecker_rc must be strict int 0, got {receipt.get('leanchecker_rc')!r}.",
            )
            return out_payload
    if has_exit_code:
        if not (is_strict_int(receipt.get("exit_code")) and receipt.get("exit_code") == 0):
            _append_rejection(
                out_payload,
                "REJECT_RECEIPT_KERNEL_FAILED",
                f"Receipt exit_code must be strict int 0, got {receipt.get('exit_code')!r}.",
            )
            return out_payload

    binding_meta["verified"] = True
    binding_meta["file_sha256"] = actual_sha256
    binding_meta["file_bytes"] = actual_bytes
    out_payload["evidence_level"] = "SIGNED_KERNEL_VERIFIED" if need_signed else "KERNEL_RECEIPT_VERIFIED"
    return out_payload
