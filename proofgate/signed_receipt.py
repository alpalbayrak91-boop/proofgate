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
DOMAIN_PREFIX_V2: bytes = b"proofgate-receipt-v2\n"
SUPPORTED_CANON_VERSIONS = frozenset({1, 2})
SAFE_JSON_INT_MAX: int = (1 << 53) - 1

# ASN.1 SubjectPublicKeyInfo header for Ed25519 (OID 1.3.101.112, 32-byte key -> 44 bytes DER)
_ED25519_SPKI_HEADER: bytes = bytes.fromhex("302a300506032b6570032100")
_ED25519_SPKI_LEN: int = 44

# Ed25519 group order L (RFC 8032 Section 5.1)
_ED25519_L: int = (1 << 252) + 27742317777372353535851937790883648493

_SHA256_HEX_RE = re.compile(r"[0-9a-f]{64}")
_SIGNATURE_STRIP_KEYS = frozenset({"signature_b64", "signature_alg"})
ALLOWED_SIGNATURE_ALGS = frozenset({"Ed25519"})
MAX_RECEIPT_BYTES: int = 10 * 1024 * 1024
MAX_PUBKEY_PEM_BYTES: int = 65536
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


def resolve_canon_version(receipt: Mapping[str, Any]) -> int:
    """Resolve receipt canonicalization version (default 1 when omitted)."""
    if "canon_version" not in receipt:
        return 1
    cv = receipt["canon_version"]
    if not is_strict_int(cv) or cv not in SUPPORTED_CANON_VERSIONS:
        raise ValueError(
            f"Unsupported canon_version {cv!r} (expected strict int in {sorted(SUPPORTED_CANON_VERSIONS)})."
        )
    return cv


def _validate_canon_v2_values(obj: Any, path: str = "root") -> None:
    """Enforce float-free, IEEE-754-safe-int (|n| <= 2^53-1) JSON values for canon_version=2."""
    if obj is None or type(obj) is bool or type(obj) is str:
        return
    if type(obj) is float:
        raise ValueError(
            f"canon_version=2 forbids JSON float at {path}: {obj!r} (use exact decimal string or integer)."
        )
    if type(obj) is int:
        if abs(obj) > SAFE_JSON_INT_MAX:
            raise ValueError(
                f"canon_version=2 forbids unsafe integer (|n| > 2^53-1) at {path}: {obj} (encode as string)."
            )
        return
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            _validate_canon_v2_values(v, f"{path}.{k}")
        return
    if isinstance(obj, list):
        for idx, item in enumerate(obj):
            _validate_canon_v2_values(item, f"{path}[{idx}]")
        return
    raise ValueError(f"Unsupported value type in canon_version=2 receipt at {path}: {type(obj).__name__}")


def canonical_receipt_bytes(receipt: Mapping[str, Any]) -> bytes:
    """Return domain-separated canonical JSON bytes for signing/verifying."""
    payload = {k: v for k, v in receipt.items() if k not in _SIGNATURE_STRIP_KEYS}
    _assert_ascii_keys(payload)
    cv = resolve_canon_version(payload)
    if cv == 2:
        _validate_canon_v2_values(payload)
        prefix = DOMAIN_PREFIX_V2
    else:
        prefix = DOMAIN_PREFIX
    body = json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")
    return prefix + body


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


def _read_regular_file_bounded(
    path: pathlib.Path,
    *,
    max_bytes: int = MAX_RECEIPT_BYTES,
    label: str = "Receipt",
) -> bytes:
    """Read a non-empty regular file without following symlinks up to max_bytes."""
    if not is_strict_int(max_bytes) or max_bytes <= 0:
        raise ValueError("max_bytes must be a strict positive integer.")
    p = pathlib.Path(path)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(str(p), flags)
    except OSError as exc:
        raise ValueError(f"{label} file could not be opened safely (symlinks rejected): {p}: {exc}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"{label} path is not a regular file: {p}")
        if st.st_size <= 0:
            raise ValueError(f"{label} file is empty: {p}")
        if st.st_size > max_bytes:
            raise ValueError(f"{label} file exceeds maximum size ({st.st_size} > {max_bytes} bytes): {p}")
        chunks: List[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, min(65536, max_bytes - total + 1))
            if not buf:
                break
            total += len(buf)
            if total > max_bytes:
                raise ValueError(f"{label} file exceeds maximum size ({max_bytes} bytes): {p}")
            chunks.append(buf)
        if not chunks:
            raise ValueError(f"{label} file is empty: {p}")
        return b"".join(chunks)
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
    if not isinstance(pem_bytes, (bytes, bytearray)):
        raise ValueError("Public key PEM must be raw bytes.")
    try:
        raw_text = bytes(pem_bytes).decode("ascii")
    except UnicodeDecodeError as exc:
        raise ValueError(f"Public key PEM must be ASCII: {exc}") from exc
    begin = "-----BEGIN PUBLIC KEY-----"
    end = "-----END PUBLIC KEY-----"
    if raw_text.count("-----BEGIN ") != 1 or raw_text.count("-----END ") != 1:
        raise ValueError("Public key file must contain exactly one PEM PUBLIC KEY block.")
    raw_lines = raw_text.strip("\r\n").splitlines()
    if len(raw_lines) < 3 or raw_lines[0] != begin or raw_lines[-1] != end:
        raise ValueError(
            "Public key PEM must have exact PUBLIC KEY header/footer lines "
            "(private keys and extra header/footer text rejected)."
        )
    body_lines = raw_lines[1:-1]
    if not body_lines or any(not line or line != line.strip() for line in body_lines):
        raise ValueError("Empty or whitespace-padded line inside PUBLIC KEY PEM body.")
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
    if not rcpt_p.exists() and not rcpt_p.is_symlink():
        raise FileNotFoundError(f"Receipt file not found: {rcpt_p}")
    if not priv_p.is_file():
        raise FileNotFoundError(f"Private key file not found: {priv_p}")

    raw_rcpt = _read_regular_file_bounded(rcpt_p, max_bytes=MAX_RECEIPT_BYTES, label="Receipt")
    receipt = parse_receipt_json_strict(raw_rcpt)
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
        pem_bytes = _read_regular_file_bounded(pub_p, max_bytes=MAX_PUBKEY_PEM_BYTES, label="Public key")
        validate_ed25519_pubkey_pem(pem_bytes)
    except ValueError as exc:
        return False, "REJECT_PUBKEY_INVALID", str(exc)

    if "signature_b64" not in receipt or receipt.get("signature_b64") in (None, ""):
        return False, "REJECT_SIGNATURE_MISSING", "Receipt is missing mandatory signature_b64 field."

    if "signature_alg" in receipt:
        sig_alg = receipt.get("signature_alg")
        if type(sig_alg) is not str or sig_alg not in ALLOWED_SIGNATURE_ALGS:
            return (
                False,
                "REJECT_SIGNATURE_MALFORMED",
                f"Unsupported signature_alg {sig_alg!r} (expected 'Ed25519').",
            )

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


def _envelope_result(
    ok: bool,
    code: str,
    message: str,
    *,
    receipt: Optional[Dict[str, Any]] = None,
    signature_verified: bool = False,
    file_binding_verified: bool = False,
    file_sha256: Optional[str] = None,
    file_bytes: Optional[int] = None,
) -> Dict[str, Any]:
    return {
        "ok": ok,
        "code": code,
        "message": message,
        "receipt": receipt,
        "signature_verified": signature_verified,
        "file_binding_verified": file_binding_verified,
        "file_sha256": file_sha256,
        "file_bytes": file_bytes,
    }


def load_and_verify_signed_receipt(
    receipt_path: Optional[pathlib.Path],
    pubkey_path: Optional[pathlib.Path] = None,
    *,
    require_signed: bool = True,
    target_path: Optional[pathlib.Path] = None,
    require_file_binding: bool = False,
    expected_file_sha256: Optional[str] = None,
    expected_file_bytes: Optional[int] = None,
    sha256_field: str = "file_sha256",
    bytes_field: Optional[str] = "file_bytes",
    max_receipt_bytes: int = MAX_RECEIPT_BYTES,
    openssl_bin: Optional[str] = None,
) -> Dict[str, Any]:
    """Domain-agnostic safe receipt loader, Ed25519 envelope verifier, and optional SHA-256 binder.

    Enforces O_NOFOLLOW, regular-file check, strict max_receipt_bytes cap (default 10 MiB),
    strict UTF-8/duplicate-key/NaN-free JSON parsing (PG-RCPT-001), Ed25519 signature &
    signature_alg validation (PG-SIGN-001..005), and optional artifact SHA-256/size binding
    (PG-RCPT-002) without imposing Lean-specific ACCEPT/rc==0 verdict policy (PG-RCPT-003).
    """
    if not is_strict_int(max_receipt_bytes) or max_receipt_bytes <= 0:
        return _envelope_result(
            False,
            "REJECT_RECEIPT_MALFORMED",
            "max_receipt_bytes must be a strict positive integer.",
        )
    if receipt_path is None:
        return _envelope_result(
            False,
            "REJECT_RECEIPT_MALFORMED",
            "Receipt path is required but was not provided.",
        )

    try:
        raw_receipt = _read_regular_file_bounded(
            pathlib.Path(receipt_path),
            max_bytes=max_receipt_bytes,
            label="Receipt",
        )
        receipt = parse_receipt_json_strict(raw_receipt)
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        return _envelope_result(
            False,
            "REJECT_RECEIPT_MALFORMED",
            f"Invalid receipt JSON: {exc}",
        )

    need_signed = bool(require_signed or pubkey_path is not None)
    sig_verified = False
    if need_signed:
        sig_ok, sig_code, sig_msg = verify_ed25519_receipt_signature(
            receipt,
            pubkey_path,
            openssl_bin=openssl_bin,
        )
        if not sig_ok:
            return _envelope_result(False, sig_code, sig_msg)
        sig_verified = True

    want_binding = bool(
        require_file_binding
        or target_path is not None
        or expected_file_sha256 is not None
        or expected_file_bytes is not None
    )
    bound_verified = False
    actual_sha256: Optional[str] = None
    actual_bytes: Optional[int] = None
    if want_binding:
        if not isinstance(sha256_field, str) or not sha256_field:
            return _envelope_result(
                False,
                "REJECT_RECEIPT_UNBOUND",
                "sha256_field must be a non-empty string.",
                signature_verified=sig_verified,
            )
        if bytes_field is not None and (not isinstance(bytes_field, str) or not bytes_field):
            return _envelope_result(
                False,
                "REJECT_RECEIPT_UNBOUND",
                "bytes_field must be None or a non-empty string.",
                signature_verified=sig_verified,
            )
        if target_path is not None and (expected_file_sha256 is not None or expected_file_bytes is not None):
            return _envelope_result(
                False,
                "REJECT_RECEIPT_UNBOUND",
                "Specify either target_path or expected_file_sha256/expected_file_bytes, not both.",
                signature_verified=sig_verified,
            )
        if target_path is not None:
            try:
                actual_sha256, actual_bytes = hash_regular_file(pathlib.Path(target_path))
            except ValueError as exc:
                return _envelope_result(
                    False,
                    "REJECT_RECEIPT_UNBOUND",
                    str(exc),
                    signature_verified=sig_verified,
                )
        elif expected_file_sha256 is not None:
            if not isinstance(expected_file_sha256, str) or not _SHA256_HEX_RE.fullmatch(expected_file_sha256):
                return _envelope_result(
                    False,
                    "REJECT_RECEIPT_UNBOUND",
                    "expected_file_sha256 must be a lowercase 64-character hex SHA-256 digest.",
                    signature_verified=sig_verified,
                )
            actual_sha256 = expected_file_sha256
            if bytes_field is not None:
                if not is_strict_int(expected_file_bytes) or expected_file_bytes < 0:
                    return _envelope_result(
                        False,
                        "REJECT_RECEIPT_UNBOUND",
                        "expected_file_bytes must be a strict non-negative integer when bytes_field is set.",
                        signature_verified=sig_verified,
                    )
                actual_bytes = expected_file_bytes
        else:
            return _envelope_result(
                False,
                "REJECT_RECEIPT_UNBOUND",
                "File binding required, but neither target_path nor expected_file_sha256 was provided.",
                signature_verified=sig_verified,
            )

        r_sha = receipt.get(sha256_field)
        if not isinstance(r_sha, str) or not _SHA256_HEX_RE.fullmatch(r_sha):
            return _envelope_result(
                False,
                "REJECT_RECEIPT_UNBOUND",
                f"Receipt {sha256_field} must be a lowercase 64-character hex SHA-256 digest.",
                signature_verified=sig_verified,
            )
        if bytes_field is not None:
            r_bytes = receipt.get(bytes_field)
            if not is_strict_int(r_bytes) or r_bytes < 0:
                return _envelope_result(
                    False,
                    "REJECT_RECEIPT_UNBOUND",
                    f"Receipt {bytes_field} must be a strict non-negative integer (booleans rejected).",
                    signature_verified=sig_verified,
                )
            if not hmac.compare_digest(r_sha, actual_sha256) or r_bytes != actual_bytes:
                return _envelope_result(
                    False,
                    "REJECT_RECEIPT_UNBOUND",
                    f"Receipt digest/size mismatch: receipt=({r_sha[:12]}..., {r_bytes}B) vs target=({actual_sha256[:12]}..., {actual_bytes}B).",
                    signature_verified=sig_verified,
                )
        elif not hmac.compare_digest(r_sha, actual_sha256):
            return _envelope_result(
                False,
                "REJECT_RECEIPT_UNBOUND",
                f"Receipt digest mismatch: receipt={r_sha[:12]}... vs target={actual_sha256[:12]}...",
                signature_verified=sig_verified,
            )
        bound_verified = True

    ok_code = "SIGNED_RECEIPT_ENVELOPE_VERIFIED" if need_signed else "RECEIPT_ENVELOPE_VERIFIED"
    return _envelope_result(
        True,
        ok_code,
        "Receipt envelope verified.",
        receipt=receipt,
        signature_verified=sig_verified,
        file_binding_verified=bound_verified,
        file_sha256=actual_sha256,
        file_bytes=actual_bytes,
    )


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

    static_accepted = out_payload.get("verdict") == "ACCEPT"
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

    env_res = load_and_verify_signed_receipt(
        receipt_path,
        pubkey_path,
        require_signed=need_signed,
        target_path=lean_path,
        require_file_binding=True,
        max_receipt_bytes=MAX_RECEIPT_BYTES,
        openssl_bin=openssl_bin,
    )
    if env_res["signature_verified"]:
        binding_meta["signature_verified"] = True
    if not env_res["ok"]:
        _append_rejection(out_payload, str(env_res["code"]), str(env_res["message"]))
        return out_payload

    receipt = env_res["receipt"]
    if not isinstance(receipt, dict):
        _append_rejection(out_payload, "REJECT_RECEIPT_MALFORMED", "Verified receipt payload is missing.")
        return out_payload
    actual_sha256 = str(env_res["file_sha256"])
    actual_bytes = int(env_res["file_bytes"])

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

    is_trust0_schema = receipt.get("schema") == "proofgate.lean_trust0_receipt.v1"
    if is_trust0_schema or "file_name" in receipt:
        expected_name = pathlib.Path(lean_path).name
        if receipt.get("file_name") != expected_name:
            _append_rejection(
                out_payload,
                "REJECT_RECEIPT_KERNEL_FAILED",
                f"Receipt file_name {receipt.get('file_name')!r} does not match target {expected_name!r}.",
            )
            return out_payload
    if is_trust0_schema or "axiom_audit_passed" in receipt:
        if receipt.get("axiom_audit_passed") is not True:
            _append_rejection(
                out_payload,
                "REJECT_RECEIPT_KERNEL_FAILED",
                f"Receipt axiom_audit_passed must be strict True, got {receipt.get('axiom_audit_passed')!r}.",
            )
            return out_payload
    if is_trust0_schema or "static_gate_passed" in receipt:
        if receipt.get("static_gate_passed") is not True:
            _append_rejection(
                out_payload,
                "REJECT_RECEIPT_KERNEL_FAILED",
                f"Receipt static_gate_passed must be strict True, got {receipt.get('static_gate_passed')!r}.",
            )
            return out_payload
    if is_trust0_schema or "lean_cmd" in receipt:
        raw_cmd = receipt.get("lean_cmd")
        if not isinstance(raw_cmd, list) or not all(isinstance(x, str) for x in raw_cmd):
            _append_rejection(
                out_payload,
                "REJECT_RECEIPT_MALFORMED",
                "Receipt lean_cmd must be a list of strings.",
            )
            return out_payload
        cmd_ok, cmd_err = _validate_trust0_lean_cmd(
            raw_cmd,
            expected_lean_path=pathlib.Path(lean_path),
            require_same_resolved_path=False,
        )
        if not cmd_ok:
            _append_rejection(
                out_payload,
                "REJECT_RECEIPT_KERNEL_FAILED",
                f"Receipt lean_cmd failed trust=0 kernel policy: {cmd_err}",
            )
            return out_payload

    binding_meta["file_sha256"] = actual_sha256
    binding_meta["file_bytes"] = actual_bytes
    if not static_accepted or out_payload.get("verdict") != "ACCEPT":
        binding_meta["verified"] = False
        binding_meta["status"] = "SKIPPED_STATIC_REJECT"
        out_payload["evidence_level"] = "STATIC_REJECTED"
        return out_payload

    binding_meta["verified"] = True
    binding_meta["status"] = "VERIFIED"
    out_payload["evidence_level"] = "SIGNED_KERNEL_VERIFIED" if need_signed else "KERNEL_RECEIPT_VERIFIED"
    return out_payload


_FORBIDDEN_TRUST0_D_TRUE = frozenset({
    "debug.skipkerneltc",
    "debug.proofassorry",
    "debug.byassorry",
    "terminaltacticsassorry",
})

_FORBIDDEN_EARLY_EXIT_LEAN_FLAGS = frozenset({
    "--",
    "-v",
    "--version",
    "-V",
    "--short-version",
    "-h",
    "--help",
    "-g",
    "--githash",
    "--deps",
    "--src-deps",
    "--print-prefix",
    "--print-libdir",
    "--features",
    "--stdin",
    "--run",
    "--server",
    "--worker",
    "--plugin",
    "--load-dynlib",
    "--setup",
    "--incr-load",
})

_FORBIDDEN_RECEIPT_LEAN_PREFIXES: Tuple[str, ...] = (
    "--plugin=",
    "--load-dynlib=",
    "--setup=",
    "--incr-load=",
    "--run=",
)

_RECEIPT_ALLOWED_NOARG_FLAGS = frozenset({
    "-q",
    "--quiet",
    "--json",
    "--profile",
    "--stats",
})

_RECEIPT_ALLOWED_VALUE_FLAGS = frozenset({
    "-R",
    "--root",
    "-M",
    "--memory",
    "-T",
    "--timeout",
    "-j",
    "--threads",
    "-s",
    "--tstack",
    "-o",
    "--o",
    "-i",
    "--i",
    "-c",
    "--c",
    "-b",
    "--bc",
    "-E",
    "--error",
    "--incr-save",
    "--incr-header-save",
})

_RECEIPT_ALLOWED_EQ_PREFIXES: Tuple[str, ...] = (
    "--root=",
    "--memory=",
    "--timeout=",
    "--threads=",
    "--tstack=",
    "--o=",
    "--i=",
    "--c=",
    "--bc=",
    "--error=",
    "--incr-save=",
    "--incr-header-save=",
)

_RECEIPT_ALLOWED_GLUED_SHORT_PREFIXES: Tuple[str, ...] = (
    "-R",
    "-M",
    "-T",
    "-j",
    "-s",
    "-o",
    "-i",
    "-c",
    "-b",
    "-E",
)


def _validate_trust0_lean_cmd(
    lean_cmd: List[str] | Tuple[str, ...],
    *,
    expected_lean_path: Optional[pathlib.Path] = None,
    require_same_resolved_path: bool = False,
    cmd_cwd: Optional[pathlib.Path] = None,
) -> Tuple[bool, str]:
    """Verify `lean_cmd` enforces unoverridden `--trust=0`, zero bypass/stdin/early-exit flags, and target binding."""
    cmd_list = [str(tok) for tok in lean_cmd]
    if len(cmd_list) < 3 or not cmd_list[0].strip():
        return False, "lean_cmd must include compiler binary, '--trust=0', and target Lean path."
    saw_trust_zero = False
    positional_targets: List[str] = []
    idx = 1
    n = len(cmd_list)
    while idx < n:
        tok = cmd_list[idx].strip()
        if not tok:
            return False, "Empty argument token is forbidden in kernel receipt lean_cmd."
        if tok in _FORBIDDEN_EARLY_EXIT_LEAN_FLAGS or tok.startswith(_FORBIDDEN_RECEIPT_LEAN_PREFIXES):
            return False, f"Non-kernel, early-exit, stdin, or plugin flag {tok!r} is forbidden in kernel receipts."
        if tok in ("--trust", "-t"):
            if idx + 1 >= n:
                return False, f"Dangling trust flag {tok!r} without level argument."
            val = cmd_list[idx + 1].strip()
            if val != "0":
                return False, f"Non-zero trust level {val!r} in lean_cmd overrides '--trust=0'."
            saw_trust_zero = True
            idx += 2
            continue
        if tok.startswith("--trust=") or tok.startswith("-t="):
            val = tok.split("=", 1)[1].strip()
            if val != "0":
                return False, f"Non-zero trust level {val!r} in lean_cmd overrides '--trust=0'."
            saw_trust_zero = True
            idx += 1
            continue
        if tok.startswith("-t") and not tok.startswith("--") and len(tok) > 2:
            val = tok[2:].strip()
            if val != "0":
                return False, f"Non-zero glued short trust flag {tok!r} in lean_cmd overrides '--trust=0'."
            saw_trust_zero = True
            idx += 1
            continue
        d_expr = ""
        if tok == "-D":
            if idx + 1 >= n or "=" not in cmd_list[idx + 1]:
                return False, "Malformed or dangling '-D' option in kernel receipt lean_cmd."
            d_expr = cmd_list[idx + 1].strip()
            idx += 2
        elif tok.startswith("-D") and len(tok) > 2:
            d_expr = tok[2:].strip()
            if "=" not in d_expr:
                return False, f"Malformed '-D' option {tok!r} missing '=' in kernel receipt lean_cmd."
            idx += 1
        elif tok in _RECEIPT_ALLOWED_NOARG_FLAGS or tok.startswith(_RECEIPT_ALLOWED_EQ_PREFIXES):
            idx += 1
            continue
        elif tok in _RECEIPT_ALLOWED_VALUE_FLAGS:
            if idx + 1 >= n or not cmd_list[idx + 1].strip():
                return False, f"Dangling option {tok!r} without value in kernel receipt lean_cmd."
            idx += 2
            continue
        elif not tok.startswith("--") and len(tok) > 2 and tok[:2] in _RECEIPT_ALLOWED_GLUED_SHORT_PREFIXES:
            idx += 1
            continue
        elif tok.startswith("-"):
            return False, f"Unrecognized Lean CLI option {tok!r} is forbidden in kernel receipts."
        else:
            positional_targets.append(tok)
            idx += 1
            continue

        if d_expr:
            raw_k, raw_v = d_expr.split("=", 1)
            norm_k = raw_k.replace(chr(171), "").replace(chr(187), "").replace(" ", "").lower()
            if norm_k.startswith("weak."):
                norm_k = norm_k[5:]
            norm_v = raw_v.strip()
            while len(norm_v) >= 2 and norm_v[0] == "(" and norm_v[-1] == ")":
                norm_v = norm_v[1:-1].strip()
            norm_v_low = norm_v.lower()
            if any(norm_k == p or norm_k.startswith(p + ".") for p in _FORBIDDEN_TRUST0_D_TRUE) and norm_v_low != "false":
                return False, f"Kernel/sorry bypass flag '-D{raw_k}={raw_v}' is forbidden in kernel receipts."
            if norm_k == "warningaserror" and norm_v_low == "false":
                return False, "Weakened '-DwarningAsError=false' is forbidden in kernel receipts."
            if norm_k in ("autoimplicit", "relaxedautoimplicit") and norm_v_low == "true":
                return False, f"Weakened '-D{raw_k}={raw_v}' is forbidden in kernel receipts."
            if (norm_k == "linter.all" or norm_k.startswith("linter.")) and norm_v_low == "false":
                return False, f"Weakened linter flag '-D{raw_k}={raw_v}' is forbidden in kernel receipts."
            if norm_k in ("maxheartbeats", "synthinstance.maxheartbeats") and norm_v_low == "0":
                return False, f"Unbounded heartbeat flag '-D{raw_k}=0' is forbidden in kernel receipts."
    if not saw_trust_zero:
        return False, "lean_cmd must include '--trust=0' to emit a kernel receipt."
    if len(positional_targets) != 1:
        return (
            False,
            f"lean_cmd must specify exactly 1 target Lean file argument, got {len(positional_targets)}.",
        )
    if expected_lean_path is not None:
        raw_target = positional_targets[0]
        if chr(92) in raw_target:
            cmd_name = raw_target.replace(chr(92), "/").rsplit("/", 1)[-1]
        else:
            cmd_name = pathlib.Path(raw_target).name
        cmd_p = pathlib.Path(raw_target)
        exp_p = pathlib.Path(expected_lean_path)
        if not cmd_name or cmd_name != exp_p.name:
            return (
                False,
                f"lean_cmd target {cmd_name!r} does not match audited Lean file {exp_p.name!r}.",
            )
        if require_same_resolved_path:
            base_cwd = pathlib.Path(cmd_cwd) if cmd_cwd is not None else pathlib.Path.cwd()
            eff_cmd_p = cmd_p if cmd_p.is_absolute() else (base_cwd / cmd_p)
            if cmd_p.is_symlink() or eff_cmd_p.is_symlink() or exp_p.is_symlink():
                return (
                    False,
                    f"lean_cmd target path {raw_target!r} must not traverse a terminal symlink.",
                )
            if eff_cmd_p.resolve() != exp_p.resolve():
                return (
                    False,
                    f"lean_cmd target path {raw_target!r} (resolved {str(eff_cmd_p.resolve())!r}) does not resolve to {str(exp_p.resolve())!r}.",
                )
    return True, ""


def build_lean_trust0_receipt(
    lean_path: pathlib.Path,
    *,
    exit_code: int,
    lean_cmd: List[str] | Tuple[str, ...],
    timed_out: bool = False,
    lean_version: str = "",
    stdout_text: str = "",
    stderr_text: str = "",
    stdout_sha256: Optional[str] = None,
    stderr_sha256: Optional[str] = None,
    olean_path: Optional[pathlib.Path] = None,
    axiom_audit_passed: bool = True,
    static_gate_passed: bool = True,
    cmd_cwd: Optional[pathlib.Path] = None,
    canon_version: int = 2,
) -> Dict[str, Any]:
    """Build a canonical kernel-receipt payload from a real `lean --trust=0` run."""
    if not is_strict_int(exit_code):
        raise ValueError(f"exit_code must be a strict int, got {exit_code!r}.")
    if type(timed_out) is not bool:
        raise ValueError(f"timed_out must be a strict bool, got {timed_out!r}.")
    if type(axiom_audit_passed) is not bool:
        raise ValueError(f"axiom_audit_passed must be a strict bool, got {axiom_audit_passed!r}.")
    if type(static_gate_passed) is not bool:
        raise ValueError(f"static_gate_passed must be a strict bool, got {static_gate_passed!r}.")
    if not is_strict_int(canon_version) or canon_version not in SUPPORTED_CANON_VERSIONS:
        raise ValueError(f"Unsupported canon_version {canon_version!r}.")
    lp = pathlib.Path(lean_path)
    cmd_list = [str(tok) for tok in lean_cmd]
    cmd_ok, cmd_err = _validate_trust0_lean_cmd(
        cmd_list,
        expected_lean_path=lp,
        require_same_resolved_path=True,
        cmd_cwd=cmd_cwd,
    )
    if not cmd_ok:
        raise ValueError(cmd_err)
    file_sha256, file_bytes = hash_regular_file(lp)

    if stdout_sha256 is not None:
        if not isinstance(stdout_sha256, str) or not _SHA256_HEX_RE.fullmatch(stdout_sha256):
            raise ValueError("stdout_sha256 must be a lowercase 64-character hex SHA-256 digest.")
        out_sha = stdout_sha256
    else:
        out_sha = hashlib.sha256(str(stdout_text).encode("utf-8")).hexdigest()

    if stderr_sha256 is not None:
        if not isinstance(stderr_sha256, str) or not _SHA256_HEX_RE.fullmatch(stderr_sha256):
            raise ValueError("stderr_sha256 must be a lowercase 64-character hex SHA-256 digest.")
        err_sha = stderr_sha256
    else:
        err_sha = hashlib.sha256(str(stderr_text).encode("utf-8")).hexdigest()

    eff_axiom_passed = axiom_audit_passed
    if eff_axiom_passed and (stdout_text or stderr_text):
        from .v134_setoption_guard import dynamic_audit_lean_output

        dyn_chk = dynamic_audit_lean_output(0, str(stdout_text), str(stderr_text), timed_out=False)
        if not dyn_chk.passed:
            eff_axiom_passed = False

    passed = (
        (exit_code == 0)
        and (timed_out is False)
        and (eff_axiom_passed is True)
        and (static_gate_passed is True)
    )
    receipt: Dict[str, Any] = {
        "schema": "proofgate.lean_trust0_receipt.v1",
        "canon_version": canon_version,
        "file_name": lp.name,
        "file_sha256": file_sha256,
        "file_bytes": file_bytes,
        "verdict": "ACCEPT" if passed else "REJECT",
        "exit_code": exit_code,
        "timed_out": timed_out,
        "axiom_audit_passed": eff_axiom_passed,
        "static_gate_passed": static_gate_passed,
        "lean_cmd": cmd_list,
        "lean_version": str(lean_version or "").strip(),
        "stdout_sha256": out_sha,
        "stderr_sha256": err_sha,
    }
    if olean_path is not None:
        olean_sha, olean_bytes = hash_regular_file(pathlib.Path(olean_path))
        receipt["olean_sha256"] = olean_sha
        receipt["olean_bytes"] = olean_bytes

    canonical_receipt_bytes(receipt)
    return receipt


def write_lean_trust0_receipt(receipt: Mapping[str, Any], out_path: pathlib.Path) -> pathlib.Path:
    """Write a canonical Lean `--trust=0` receipt JSON file ready for `sign-receipt`."""
    canonical_receipt_bytes(receipt)
    target = pathlib.Path(out_path)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(
        json.dumps(dict(receipt), indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    return target
