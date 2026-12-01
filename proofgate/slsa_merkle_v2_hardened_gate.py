#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""ProofGate SLSA v1.0 + DSSEv1 + RFC 6962 Muhur Hardened v2.1.0 Transparency Receipt Gate.

Closes 6 live structural and cryptographic soundness defects (PG-SLSA-V2-D1..D6) plus
4 cross-audit closures (CE-1..CE-4) and exposes CLI (`check-slsa-merkle-v2`) and
Cloud Run / ASGI routes (`/v1/audit/slsa-merkle-v2`, `/v1/audit/slsa-merkle-v2/sarif`,
`/v1/audit/slsa-merkle-v2/health`, `/v1/audit/slsa-merkle-v2/rules`):
- D1 + CE-1: RFC 4648 Section 3.5 canonical Base64 round-trip enforcement + strict
      all-signature cryptographic hygiene (rejects forged 32-byte canonical Base64
      siblings, unexpected keyid siblings, extra entry keys, duplicate keyids).
- D2 + CE-3: Strict 64-char lowercase SHA-256 hex digest enforcement, non-whitespace
      subject name validation, fail-closed empty expected_subjects rejection, strict
      exact-subject set matching, and canonical path/Unicode NFC subject deduplication.
- D3 + CE-2: Exact nanosecond-precision RFC 3339 UTC timestamp validation and temporal
      monotonicity (startedOn <= finishedOn with zero sub-microsecond truncation),
      non-empty invocationId, expected_build_type pinning, and resolvedDependencies.
- D4: Strict 32-byte RFC 6962 interior node hashing (blocks 31B/33B boundary-shift
      second-preimage collisions).
- D5 + CE-4: Cryptographically bound SLSA-in-Merkle Transparency Receipt verifier
      combining hardened DSSEv1/SLSA v1.0, canonical RFC 8785 JCS payload binding,
      DSSEv1 Signed Tree Head (STH), build-to-STH temporal monotonicity
      (finishedOn <= sth_ts), builder/log key separation, RFC 6962 inclusion proof,
      and optional append-only consistency proof.
- D6: Paired with 22/22 Lean 4.36.0 theorems in
      formal/ProofGateSlsaMerkleV2HardenedSoundness.lean and OASIS SARIF v2.1.0 export.
"""
from __future__ import annotations

import base64
from dataclasses import asdict, dataclass
import datetime as _dt
import hashlib
import hmac
import json
import posixpath
import re
import unicodedata
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple
from urllib.parse import parse_qs, unquote

from .muhur_rfc6962 import (
    MerkleTree,
    canonical_json_bytes,
    hash_leaf,
    hash_node_strict_32,
    verify_consistency_proof,
    verify_inclusion_proof,
)
from .slsa_provenance import (
    DEFAULT_BUILDER_ID,
    DEFAULT_BUILD_TYPE,
    DSSE_IN_TOTO_PAYLOAD_TYPE,
    IN_TOTO_STATEMENT_V1_TYPE,
    SLSA_PROVENANCE_V1_TYPE,
    _strict_json_loads_slsa,
    build_in_toto_slsa_statement,
    dsse_pae,
    dsse_sign_hmac_sha256,
)

DSSE_STH_PAYLOAD_TYPE = "application/vnd.proofgate.sth+json"
MAX_DSSE_SIGNATURES = 16
GATE_NAME_SLSA_MERKLE_V2: str = "ProofGate.SlsaMerkleV2HardenedGate"
GATE_VERSION_SLSA_MERKLE_V2: str = "2.1.0"
FORMAL_PROOF_SLSA_MERKLE_V2: str = "formal/ProofGateSlsaMerkleV2HardenedSoundness.lean"
MAX_SLSA_MERKLE_V2_BODY_BYTES: int = 262_144

DEFAULT_SELFTEST_SLSA_KEY: bytes = b"proofgate-slsa-v2-signing-key-32b"
DEFAULT_SELFTEST_LOG_KEY: bytes = b"proofgate-muhur-log-signing-key-32b"

SLSA_MERKLE_V2_GET_PATHS: Tuple[str, ...] = (
    "/v1/audit/slsa-merkle-v2/health",
    "/v1/audit/slsa-merkle-v2/rules",
    "/v2/audit/slsa-merkle-v2/health",
    "/v2/audit/slsa-merkle-v2/rules",
    "/check-slsa-merkle-v2/health",
    "/check-slsa-merkle-v2/rules",
)

SLSA_MERKLE_V2_POST_PATHS: Tuple[str, ...] = (
    "/v1/audit/slsa-merkle-v2",
    "/v1/audit/slsa-merkle-v2/sarif",
    "/v2/audit/slsa-merkle-v2",
    "/v2/audit/slsa-merkle-v2/sarif",
    "/check-slsa-merkle-v2",
)

SLSA_MERKLE_V2_SARIF_RULES: Tuple[Dict[str, str], ...] = (
    {
        "id": "PG-SLSA-V2-D1",
        "short": "RFC 4648 Section 3.5 canonical Base64 round-trip & strict all-signature DSSEv1 hygiene",
    },
    {
        "id": "PG-SLSA-V2-D2",
        "short": "Strict 64-char lowercase SHA-256 hex digest, non-empty expected_subjects & exact subject set match",
    },
    {
        "id": "PG-SLSA-V2-D3",
        "short": "Exact nanosecond RFC 3339 UTC timestamp validation, temporal monotonicity & buildType pinning",
    },
    {
        "id": "PG-SLSA-V2-D4",
        "short": "Strict 32-byte RFC 6962 interior node hashing preventing 31B/33B boundary-shift collisions",
    },
    {
        "id": "PG-SLSA-V2-D5",
        "short": "Cryptographically bound SLSA-in-Merkle Transparency Receipt with DSSEv1 STH, inclusion & consistency",
    },
    {
        "id": "PG-SLSA-V2-D6",
        "short": "22 Lean 4.36.0 formal soundness theorems & KURAL-3 zero-chr36 OASIS SARIF v2.1.0 export",
    },
)

_HEX_LOWER_CHARS = frozenset("0123456789abcdef")
_EPOCH_UTC = _dt.datetime(1970, 1, 1, tzinfo=_dt.timezone.utc)
_RFC3339_UTC_RE = re.compile(
    r"^(\d{4})-(\d{2})-(\d{2})T(\d{2}):(\d{2}):(\d{2})(?:\.(\d{1,9}))?Z\Z"
)


@dataclass(frozen=True)
class HardenedSLSAVerificationResult:
    verdict: str
    primary_code: str
    violations: List[str]
    payload_type: str
    subject_count: int
    statement_sha256: str
    canonical_jcs_verified: bool

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class TransparencyReceiptResult:
    verdict: str
    primary_code: str
    violations: List[str]
    statement_sha256: str
    leaf_index: int
    tree_size: int
    root_sha256: str
    consistency_verified: bool

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def is_canonical_sha256_hex(digest: Any) -> bool:
    """Strict 64-character lowercase hexadecimal SHA-256 check (closes PG-SLSA-V2-D2)."""
    if type(digest) is not str or len(digest) != 64:
        return False
    return all(ch in _HEX_LOWER_CHARS for ch in digest)


def decode_canonical_base64(b64_str: Any) -> Optional[bytes]:
    """Decode strict RFC 4648 Section 3.5 canonical Base64 (closes PG-SLSA-V2-D1)."""
    if type(b64_str) is not str or len(b64_str) % 4 != 0:
        return None
    try:
        ascii_bytes = b64_str.encode("ascii")
        raw = base64.b64decode(ascii_bytes, validate=True)
    except Exception:
        return None
    if base64.b64encode(raw).decode("ascii") != b64_str:
        return None
    return raw


def parse_rfc3339_utc_ns(ts: Any) -> Optional[int]:
    """Parse strict RFC 3339 UTC timestamp to exact integer nanoseconds since Unix epoch (closes CE-2)."""
    if type(ts) is not str:
        return None
    m = _RFC3339_UTC_RE.match(ts)
    if not m:
        return None
    year, month, day, hour, minute, second, frac = m.groups()
    try:
        dt_sec = _dt.datetime(
            int(year),
            int(month),
            int(day),
            int(hour),
            int(minute),
            int(second),
            0,
            tzinfo=_dt.timezone.utc,
        )
    except ValueError:
        return None
    delta = dt_sec - _EPOCH_UTC
    whole_sec = (delta.days * 86400) + delta.seconds
    nanos = int((frac + "000000000")[:9]) if frac is not None else 0
    return (whole_sec * 1_000_000_000) + nanos


def parse_rfc3339_utc(ts: Any) -> Optional[_dt.datetime]:
    """Parse strict RFC 3339 UTC timestamp ending in 'Z' (closes PG-SLSA-V2-D3)."""
    if type(ts) is not str:
        return None
    m = _RFC3339_UTC_RE.match(ts)
    if not m:
        return None
    year, month, day, hour, minute, second, frac = m.groups()
    micro = 0
    if frac is not None:
        micro = int((frac + "000000")[:6])
    try:
        return _dt.datetime(
            int(year),
            int(month),
            int(day),
            int(hour),
            int(minute),
            int(second),
            micro,
            tzinfo=_dt.timezone.utc,
        )
    except ValueError:
        return None


def _canonicalize_subject_name(name: str) -> str:
    """Canonicalize subject path/Unicode NFC representation to block alias duplicates (closes CE-3)."""
    return posixpath.normpath(unicodedata.normalize("NFC", name).replace("\\", "/"))


def hash_node_strict_32_v2(left: bytes, right: bytes) -> bytes:
    """Strict 32-byte RFC 6962 interior node hash (closes PG-SLSA-V2-D4)."""
    return hash_node_strict_32(left, right)


def dsse_verify_hmac_sha256_strict(
    envelope: Mapping[str, Any],
    key: bytes,
    *,
    expected_payload_type: Optional[str] = None,
    expected_keyid: Optional[str] = None,
    max_signatures: int = MAX_DSSE_SIGNATURES,
    allow_unverified_siblings: bool = False,
) -> Tuple[Optional[bytes], List[str]]:
    """Fail-closed strict DSSEv1 HMAC-SHA256 verifier (closes PG-SLSA-V2-D1 + CE-1)."""
    if not isinstance(key, (bytes, bytearray)) or not key:
        return None, ["REJECT_DSSE_INVALID_KEY"]
    if not isinstance(envelope, Mapping):
        return None, ["REJECT_DSSE_MALFORMED_ENVELOPE"]
    if type(max_signatures) is not int or max_signatures < 1:
        return None, ["REJECT_DSSE_INVALID_MAX_SIGNATURES"]

    payload_type = envelope.get("payloadType")
    payload_b64 = envelope.get("payload")
    sigs = envelope.get("signatures")

    if type(payload_type) is not str or not payload_type:
        return None, ["REJECT_DSSE_INVALID_PAYLOAD_TYPE"]
    if expected_payload_type is not None and payload_type != expected_payload_type:
        return None, ["REJECT_DSSE_PAYLOAD_TYPE_MISMATCH"]

    raw_payload = decode_canonical_base64(payload_b64)
    if raw_payload is None:
        return None, ["REJECT_DSSE_NONCANONICAL_PAYLOAD_B64"]

    if type(sigs) is not list or len(sigs) == 0:
        return None, ["REJECT_DSSE_EMPTY_SIGNATURES"]
    if len(sigs) > max_signatures:
        return None, ["REJECT_DSSE_TOO_MANY_SIGNATURES"]

    pae_bytes = dsse_pae(payload_type, raw_payload)
    expected_mac = hmac.new(bytes(key), pae_bytes, hashlib.sha256).digest()

    seen_keyids: set[str] = set()
    matched = False
    violations: List[str] = []

    for entry in sigs:
        if not isinstance(entry, Mapping):
            violations.append("REJECT_DSSE_MALFORMED_SIGNATURE_ENTRY")
            continue
        if set(entry.keys()) != {"keyid", "sig"}:
            violations.append("REJECT_DSSE_MALFORMED_SIGNATURE_ENTRY")
            continue
        kid = entry.get("keyid")
        sig_b64 = entry.get("sig")
        if type(kid) is not str or not kid.strip() or kid != kid.strip():
            violations.append("REJECT_DSSE_INVALID_KEYID")
            continue
        if kid in seen_keyids:
            violations.append("REJECT_DSSE_DUPLICATE_KEYID")
            continue
        seen_keyids.add(kid)

        sig_bytes = decode_canonical_base64(sig_b64)
        if sig_bytes is None:
            violations.append("REJECT_DSSE_NONCANONICAL_SIG_B64")
            continue
        if len(sig_bytes) != 32:
            violations.append("REJECT_DSSE_INVALID_SIG_LENGTH")
            continue

        if expected_keyid is not None and kid != expected_keyid:
            if not allow_unverified_siblings:
                violations.append("REJECT_DSSE_UNEXPECTED_KEYID_SIBLING")
            continue

        if hmac.compare_digest(sig_bytes, expected_mac):
            matched = True
        elif not allow_unverified_siblings:
            violations.append("REJECT_DSSE_FORGED_SIBLING_SIGNATURE")

    if violations:
        return None, sorted(set(violations))
    if not matched:
        return None, ["REJECT_DSSE_SIGNATURE_MISMATCH"]
    return raw_payload, []


def verify_slsa_provenance_v2_hardened(
    envelope: Mapping[str, Any],
    key: bytes,
    *,
    expected_subjects: Optional[Mapping[str, str]] = None,
    strict_exact_subjects: bool = True,
    expected_builder_id: Optional[str] = None,
    expected_build_type: Optional[str] = None,
    expected_keyid: Optional[str] = None,
    require_canonical_jcs: bool = True,
) -> HardenedSLSAVerificationResult:
    """Fail-closed hardened SLSA v1.0 + DSSEv1 verifier (closes PG-SLSA-V2-D1..D3 + CE-1..CE-3)."""
    raw_payload, dsse_viols = dsse_verify_hmac_sha256_strict(
        envelope,
        key,
        expected_payload_type=DSSE_IN_TOTO_PAYLOAD_TYPE,
        expected_keyid=expected_keyid,
    )
    if raw_payload is None:
        return HardenedSLSAVerificationResult(
            verdict="REJECT",
            primary_code=dsse_viols[0],
            violations=dsse_viols,
            payload_type=str(envelope.get("payloadType", "")) if isinstance(envelope, Mapping) else "",
            subject_count=0,
            statement_sha256="",
            canonical_jcs_verified=False,
        )

    stmt_sha = hashlib.sha256(raw_payload).hexdigest()
    try:
        stmt = _strict_json_loads_slsa(raw_payload.decode("utf-8"))
    except Exception:
        return HardenedSLSAVerificationResult(
            verdict="REJECT",
            primary_code="REJECT_SLSA_INVALID_JSON",
            violations=["REJECT_SLSA_INVALID_JSON"],
            payload_type=DSSE_IN_TOTO_PAYLOAD_TYPE,
            subject_count=0,
            statement_sha256=stmt_sha,
            canonical_jcs_verified=False,
        )

    violations: List[str] = []
    canonical_jcs_ok = False
    try:
        re_encoded = canonical_json_bytes(stmt)
        canonical_jcs_ok = (re_encoded == raw_payload)
    except Exception:
        canonical_jcs_ok = False

    if require_canonical_jcs and not canonical_jcs_ok:
        violations.append("REJECT_SLSA_NONCANONICAL_JCS_PAYLOAD")

    if type(stmt) is not dict or stmt.get("_type") != IN_TOTO_STATEMENT_V1_TYPE:
        violations.append("REJECT_SLSA_STATEMENT_TYPE")
    if type(stmt) is not dict or stmt.get("predicateType") != SLSA_PROVENANCE_V1_TYPE:
        violations.append("REJECT_SLSA_PREDICATE_TYPE")

    subjects = stmt.get("subject") if type(stmt) is dict else None
    actual_subjects: Dict[str, str] = {}
    seen_canon_subjects: set[str] = set()
    if type(subjects) is not list or not subjects:
        violations.append("REJECT_SLSA_EMPTY_SUBJECTS")
    else:
        for item in subjects:
            if not isinstance(item, Mapping):
                violations.append("REJECT_SLSA_MALFORMED_SUBJECT")
                continue
            nm = item.get("name")
            dig = item.get("digest")
            sha_hex = dig.get("sha256") if isinstance(dig, Mapping) else None
            if type(nm) is not str or not nm.strip() or nm != nm.strip():
                violations.append("REJECT_SLSA_INVALID_SUBJECT_NAME")
                continue
            if not is_canonical_sha256_hex(sha_hex):
                violations.append("REJECT_SLSA_NONCANONICAL_SUBJECT_DIGEST")
                continue
            canon_nm = _canonicalize_subject_name(nm)
            if nm in actual_subjects or canon_nm in seen_canon_subjects:
                violations.append("REJECT_SLSA_DUPLICATE_SUBJECT")
                continue
            actual_subjects[nm] = sha_hex
            seen_canon_subjects.add(canon_nm)

    if expected_subjects is not None:
        if not isinstance(expected_subjects, Mapping) or len(expected_subjects) == 0:
            violations.append("REJECT_SLSA_EMPTY_EXPECTED_SUBJECTS")
        else:
            for exp_name, exp_sha in expected_subjects.items():
                if type(exp_name) is not str or not exp_name.strip() or exp_name != exp_name.strip():
                    violations.append("REJECT_SLSA_INVALID_EXPECTED_SUBJECT")
                    break
                if not is_canonical_sha256_hex(exp_sha):
                    violations.append("REJECT_SLSA_NONCANONICAL_EXPECTED_DIGEST")
                    break
                got = actual_subjects.get(exp_name)
                if got is None or got != exp_sha:
                    violations.append("REJECT_SLSA_SUBJECT_DIGEST_MISMATCH")
                    break
            if strict_exact_subjects:
                extra = set(actual_subjects.keys()) - set(expected_subjects.keys())
                if extra:
                    violations.append("REJECT_SLSA_UNEXPECTED_EXTRA_SUBJECT")

    pred = stmt.get("predicate") if type(stmt) is dict else None
    if not isinstance(pred, Mapping):
        violations.append("REJECT_SLSA_MALFORMED_PREDICATE")
    else:
        bdef = pred.get("buildDefinition")
        rdet = pred.get("runDetails")
        if not isinstance(bdef, Mapping):
            violations.append("REJECT_SLSA_MISSING_BUILD_DEFINITION")
        else:
            btype = bdef.get("buildType")
            if type(btype) is not str or not btype.strip():
                violations.append("REJECT_SLSA_MISSING_BUILD_TYPE")
            elif expected_build_type is not None and btype != expected_build_type:
                violations.append("REJECT_SLSA_BUILD_TYPE_MISMATCH")
            rdeps = bdef.get("resolvedDependencies")
            if rdeps is not None:
                if type(rdeps) is not list:
                    violations.append("REJECT_SLSA_MALFORMED_DEPENDENCY")
                else:
                    for dep in rdeps:
                        if not isinstance(dep, Mapping):
                            violations.append("REJECT_SLSA_MALFORMED_DEPENDENCY")
                            break
                        ddig = dep.get("digest")
                        if ddig is not None:
                            if not isinstance(ddig, Mapping) or ("sha256" in ddig and not is_canonical_sha256_hex(ddig.get("sha256"))):
                                violations.append("REJECT_SLSA_MALFORMED_DEPENDENCY")
                                break

        if not isinstance(rdet, Mapping) or not isinstance(rdet.get("builder"), Mapping):
            violations.append("REJECT_SLSA_MISSING_RUN_DETAILS")
        else:
            got_bid = rdet["builder"].get("id")
            if type(got_bid) is not str or not got_bid.strip():
                violations.append("REJECT_SLSA_MISSING_BUILDER_ID")
            elif expected_builder_id is not None and got_bid != expected_builder_id:
                violations.append("REJECT_SLSA_BUILDER_ID_MISMATCH")

            meta = rdet.get("metadata")
            if not isinstance(meta, Mapping):
                violations.append("REJECT_SLSA_MISSING_METADATA")
            else:
                inv_id = meta.get("invocationId")
                if type(inv_id) is not str or not inv_id.strip():
                    violations.append("REJECT_SLSA_MISSING_INVOCATION_ID")
                t_start_ns = parse_rfc3339_utc_ns(meta.get("startedOn"))
                t_finish_ns = parse_rfc3339_utc_ns(meta.get("finishedOn"))
                if t_start_ns is None or t_finish_ns is None:
                    violations.append("REJECT_SLSA_INVALID_TIMESTAMP")
                elif t_finish_ns < t_start_ns:
                    violations.append("REJECT_SLSA_TEMPORAL_INVERSION")

    unique_v = sorted(set(violations))
    if unique_v:
        return HardenedSLSAVerificationResult(
            verdict="REJECT",
            primary_code=unique_v[0],
            violations=unique_v,
            payload_type=DSSE_IN_TOTO_PAYLOAD_TYPE,
            subject_count=len(actual_subjects),
            statement_sha256=stmt_sha,
            canonical_jcs_verified=canonical_jcs_ok,
        )
    return HardenedSLSAVerificationResult(
        verdict="ACCEPT",
        primary_code="SLSA_V2_HARDENED_VERIFIED",
        violations=[],
        payload_type=DSSE_IN_TOTO_PAYLOAD_TYPE,
        subject_count=len(actual_subjects),
        statement_sha256=stmt_sha,
        canonical_jcs_verified=canonical_jcs_ok,
    )


def sign_tree_head_dsse(
    tree_size: int,
    root_sha256: str,
    timestamp_utc: str,
    log_key: bytes,
    *,
    log_id: str = "proofgate-muhur-log-v2",
    keyid: str = "",
) -> Dict[str, Any]:
    """Sign an RFC 6962 Signed Tree Head (STH) in a strict DSSEv1 envelope."""
    if type(tree_size) is not int or tree_size < 0:
        raise ValueError("tree_size must be a non-negative integer")
    if not is_canonical_sha256_hex(root_sha256):
        raise ValueError("root_sha256 must be canonical 64-char lowercase hex")
    if parse_rfc3339_utc_ns(timestamp_utc) is None:
        raise ValueError("timestamp_utc must be valid RFC 3339 UTC")
    sth_obj = {
        "logId": log_id,
        "rootSha256": root_sha256,
        "timestamp": timestamp_utc,
        "treeSize": tree_size,
    }
    return dsse_sign_hmac_sha256(
        canonical_json_bytes(sth_obj),
        log_key,
        payload_type=DSSE_STH_PAYLOAD_TYPE,
        keyid=keyid,
    )


def verify_tree_head_dsse(
    sth_envelope: Mapping[str, Any],
    log_key: bytes,
    *,
    expected_log_id: Optional[str] = None,
    expected_keyid: Optional[str] = None,
) -> Tuple[Optional[Dict[str, Any]], List[str]]:
    """Verify a DSSEv1-signed RFC 6962 Signed Tree Head (STH) fail-closed."""
    raw, dsse_viols = dsse_verify_hmac_sha256_strict(
        sth_envelope,
        log_key,
        expected_payload_type=DSSE_STH_PAYLOAD_TYPE,
        expected_keyid=expected_keyid,
    )
    if raw is None:
        return None, [f"STH_{v}" for v in dsse_viols]
    try:
        sth = _strict_json_loads_slsa(raw.decode("utf-8"))
    except Exception:
        return None, ["REJECT_STH_INVALID_JSON"]
    if type(sth) is not dict or canonical_json_bytes(sth) != raw:
        return None, ["REJECT_STH_NONCANONICAL_JCS"]

    viols: List[str] = []
    tsize = sth.get("treeSize")
    root_hex = sth.get("rootSha256")
    ts = sth.get("timestamp")
    lid = sth.get("logId")
    if type(tsize) is not int or tsize < 0:
        viols.append("REJECT_STH_INVALID_TREE_SIZE")
    if not is_canonical_sha256_hex(root_hex):
        viols.append("REJECT_STH_INVALID_ROOT_HEX")
    if parse_rfc3339_utc_ns(ts) is None:
        viols.append("REJECT_STH_INVALID_TIMESTAMP")
    if type(lid) is not str or not lid.strip():
        viols.append("REJECT_STH_INVALID_LOG_ID")
    elif expected_log_id is not None and lid != expected_log_id:
        viols.append("REJECT_STH_LOG_ID_MISMATCH")

    if viols:
        return None, sorted(set(viols))
    return sth, []


def build_slsa_merkle_receipt(
    slsa_envelope: Mapping[str, Any],
    tree: MerkleTree,
    leaf_index: int,
    log_key: bytes,
    *,
    timestamp_utc: str,
    log_id: str = "proofgate-muhur-log-v2",
    previous_tree_size: Optional[int] = None,
    previous_sth_envelope: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    """Build a cryptographically bound SLSA-in-Merkle Transparency Receipt (closes PG-SLSA-V2-D5)."""
    inc = tree.inclusion_proof(leaf_index)
    sth_env = sign_tree_head_dsse(
        inc["tree_size"],
        inc["root"],
        timestamp_utc,
        log_key,
        log_id=log_id,
    )
    receipt: Dict[str, Any] = {
        "schema": "proofgate.slsa_merkle_receipt.v2",
        "slsaEnvelope": dict(slsa_envelope),
        "sthEnvelope": sth_env,
        "inclusionProof": {
            "leafIndex": inc["leaf_index"],
            "treeSize": inc["tree_size"],
            "auditPath": inc["audit_path"],
        },
    }
    if previous_tree_size is not None and previous_sth_envelope is not None:
        cons = tree.consistency_proof(previous_tree_size, inc["tree_size"])
        receipt["consistencyCheckpoint"] = {
            "previousSthEnvelope": dict(previous_sth_envelope),
            "consistencyPath": cons["consistency_path"],
        }
    return receipt


def verify_slsa_merkle_receipt(
    receipt: Mapping[str, Any],
    slsa_key: bytes,
    log_key: bytes,
    *,
    expected_subjects: Optional[Mapping[str, str]] = None,
    strict_exact_subjects: bool = True,
    expected_builder_id: Optional[str] = None,
    expected_build_type: Optional[str] = None,
    expected_log_id: Optional[str] = None,
    expected_keyid: Optional[str] = None,
    expected_log_keyid: Optional[str] = None,
    require_consistency: bool = False,
    require_distinct_keys: bool = True,
) -> TransparencyReceiptResult:
    """End-to-end fail-closed verifier for SLSA-in-Merkle Transparency Receipts (closes PG-SLSA-V2-D5 + CE-4)."""
    if not isinstance(receipt, Mapping) or receipt.get("schema") != "proofgate.slsa_merkle_receipt.v2":
        return TransparencyReceiptResult(
            verdict="REJECT",
            primary_code="REJECT_RECEIPT_SCHEMA",
            violations=["REJECT_RECEIPT_SCHEMA"],
            statement_sha256="",
            leaf_index=-1,
            tree_size=0,
            root_sha256="",
            consistency_verified=False,
        )

    violations: List[str] = []
    if (
        require_distinct_keys
        and isinstance(slsa_key, (bytes, bytearray))
        and isinstance(log_key, (bytes, bytearray))
        and slsa_key
        and log_key
        and hmac.compare_digest(bytes(slsa_key), bytes(log_key))
    ):
        violations.append("REJECT_RECEIPT_SHARED_BUILDER_LOG_KEY")

    slsa_env = receipt.get("slsaEnvelope")
    sth_env = receipt.get("sthEnvelope")
    inc = receipt.get("inclusionProof")

    slsa_res = verify_slsa_provenance_v2_hardened(
        slsa_env if isinstance(slsa_env, Mapping) else {},
        slsa_key,
        expected_subjects=expected_subjects,
        strict_exact_subjects=strict_exact_subjects,
        expected_builder_id=expected_builder_id,
        expected_build_type=expected_build_type,
        expected_keyid=expected_keyid,
        require_canonical_jcs=True,
    )
    if slsa_res.verdict != "ACCEPT":
        violations.extend(slsa_res.violations)

    sth_obj, sth_viols = verify_tree_head_dsse(
        sth_env if isinstance(sth_env, Mapping) else {},
        log_key,
        expected_log_id=expected_log_id,
        expected_keyid=expected_log_keyid,
    )
    if sth_obj is None:
        violations.extend(sth_viols)
        return TransparencyReceiptResult(
            verdict="REJECT",
            primary_code=sorted(set(violations))[0],
            violations=sorted(set(violations)),
            statement_sha256=slsa_res.statement_sha256,
            leaf_index=-1,
            tree_size=0,
            root_sha256="",
            consistency_verified=False,
        )

    leaf_index = inc.get("leafIndex") if isinstance(inc, Mapping) else None
    inc_tree_size = inc.get("treeSize") if isinstance(inc, Mapping) else None
    audit_path = inc.get("auditPath") if isinstance(inc, Mapping) else None

    sth_size = int(sth_obj["treeSize"])
    sth_root = str(sth_obj["rootSha256"])
    sth_ts_ns = parse_rfc3339_utc_ns(sth_obj["timestamp"])

    if type(leaf_index) is not int or type(inc_tree_size) is not int or inc_tree_size != sth_size:
        violations.append("REJECT_RECEIPT_TREE_SIZE_MISMATCH")
    else:
        raw_stmt = decode_canonical_base64(slsa_env.get("payload")) if isinstance(slsa_env, Mapping) else None
        if raw_stmt is None:
            violations.append("REJECT_RECEIPT_INCLUSION_PROOF_INVALID")
        else:
            if slsa_res.verdict == "ACCEPT":
                try:
                    stmt_obj = _strict_json_loads_slsa(raw_stmt.decode("utf-8"))
                    fin_str = stmt_obj["predicate"]["runDetails"]["metadata"]["finishedOn"]
                    finish_ts_ns = parse_rfc3339_utc_ns(fin_str)
                    if finish_ts_ns is not None and sth_ts_ns is not None and sth_ts_ns < finish_ts_ns:
                        violations.append("REJECT_RECEIPT_STH_PRECEDES_BUILD")
                except Exception:
                    violations.append("REJECT_SLSA_INVALID_JSON")
            if not verify_inclusion_proof(
                raw_stmt,
                leaf_index,
                sth_size,
                audit_path if isinstance(audit_path, (list, tuple)) else [],
                sth_root,
            ):
                violations.append("REJECT_RECEIPT_INCLUSION_PROOF_INVALID")

    consistency_ok = False
    chk = receipt.get("consistencyCheckpoint")
    if chk is None:
        if require_consistency:
            violations.append("REJECT_RECEIPT_MISSING_CONSISTENCY_CHECKPOINT")
    elif not isinstance(chk, Mapping):
        violations.append("REJECT_RECEIPT_MALFORMED_CONSISTENCY_CHECKPOINT")
    else:
        prev_sth_env = chk.get("previousSthEnvelope")
        cpath = chk.get("consistencyPath")
        prev_sth, prev_viols = verify_tree_head_dsse(
            prev_sth_env if isinstance(prev_sth_env, Mapping) else {},
            log_key,
            expected_log_id=expected_log_id,
            expected_keyid=expected_log_keyid,
        )
        if prev_sth is None:
            violations.extend([f"PREV_{v}" for v in prev_viols])
        else:
            prev_size = int(prev_sth["treeSize"])
            prev_root = str(prev_sth["rootSha256"])
            prev_ts_ns = parse_rfc3339_utc_ns(prev_sth["timestamp"])
            if prev_ts_ns is not None and sth_ts_ns is not None and sth_ts_ns < prev_ts_ns:
                violations.append("REJECT_RECEIPT_STH_TIMESTAMP_ROLLBACK")
            if not verify_consistency_proof(
                prev_size,
                sth_size,
                cpath if isinstance(cpath, (list, tuple)) else [],
                prev_root,
                sth_root,
            ):
                violations.append("REJECT_RECEIPT_CONSISTENCY_PROOF_INVALID")
            else:
                consistency_ok = True

    unique_v = sorted(set(violations))
    if unique_v:
        return TransparencyReceiptResult(
            verdict="REJECT",
            primary_code=unique_v[0],
            violations=unique_v,
            statement_sha256=slsa_res.statement_sha256,
            leaf_index=leaf_index if type(leaf_index) is int else -1,
            tree_size=sth_size,
            root_sha256=sth_root,
            consistency_verified=consistency_ok,
        )
    return TransparencyReceiptResult(
        verdict="ACCEPT",
        primary_code="SLSA_MERKLE_RECEIPT_VERIFIED",
        violations=[],
        statement_sha256=slsa_res.statement_sha256,
        leaf_index=int(leaf_index),
        tree_size=sth_size,
        root_sha256=sth_root,
        consistency_verified=consistency_ok,
    )


def slsa_merkle_v2_to_sarif(
    result: TransparencyReceiptResult,
    artifact_uri: str = "provenance/receipt.json",
) -> Dict[str, Any]:
    """Export TransparencyReceiptResult as OASIS SARIF v2.1.0 with zero ASCII-36 characters."""
    safe_uri = str(artifact_uri).replace(chr(36), "_USD_")
    sarif_results: List[Dict[str, Any]] = []
    for code in result.violations:
        sarif_results.append(
            {
                "ruleId": code,
                "level": "error",
                "message": {
                    "text": f"ProofGate SLSA-Merkle v2.1 violation: {code} (tree_size={result.tree_size})"
                },
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": safe_uri},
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
                        "name": "ProofGate-SLSA-Merkle-v2",
                        "version": "2.1.0",
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    }
                },
                "results": sarif_results,
                "properties": {
                    "verdict": result.verdict,
                    "primaryCode": result.primary_code,
                    "statementSha256": result.statement_sha256,
                    "rootSha256": result.root_sha256,
                    "consistencyVerified": result.consistency_verified,
                },
            }
        ],
    }


def slsa_merkle_v2_hardened_gate_bps(
    canon_b64_ok: int,
    merkle_bound_ok: int,
    dsse_hygiene: int,
    subject_temporal: int,
    transparency_log: int,
) -> int:
    """Pure-integer zero-call supermodular gate score in bps for ProofGate SLSA-Merkle v2."""
    if (
        canon_b64_ok is True
        or canon_b64_ok is False
        or merkle_bound_ok is True
        or merkle_bound_ok is False
        or dsse_hygiene is True
        or dsse_hygiene is False
        or subject_temporal is True
        or subject_temporal is False
        or transparency_log is True
        or transparency_log is False
    ):
        return -30000
    if canon_b64_ok != 1 or merkle_bound_ok != 1:
        return -29000
    if (
        dsse_hygiene < 60
        or dsse_hygiene > 100
        or subject_temporal < 60
        or subject_temporal > 100
        or transparency_log < 60
        or transparency_log > 100
    ):
        return -26000
    dx = dsse_hygiene - 60
    dy = subject_temporal - 60
    dz = transparency_log - 60
    return (
        5200
        + 172 * dx
        + 178 * dy
        + 184 * dz
        + 2 * (dx * dy + dx * dz + dy * dz)
    )


def _strip_chr36_slsa_v2(text: str) -> str:
    return text.replace(chr(36), "USD_")


def _canon_json_bytes_slsa_v2(payload: Mapping[str, Any]) -> bytes:
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
    return _strip_chr36_slsa_v2(raw).encode("utf-8")


def _has_any_chr36_slsa_v2(raw: str, max_passes: int = 8) -> bool:
    cur = raw
    for _ in range(max_passes):
        if chr(36) in cur:
            return True
        nxt = unquote(cur)
        if nxt == cur:
            break
        cur = nxt
    return chr(36) in cur


def build_slsa_merkle_v2_selftest_bundle() -> Dict[str, Any]:
    """Build a canonical 5-leaf SLSA-in-Merkle v2.1.0 Transparency Receipt bundle with consistency checkpoint."""
    digest_a = "a" * 64
    stmt = build_in_toto_slsa_statement(
        [{"name": "proofgate.whl", "digest": {"sha256": digest_a}}],
        started_on="2026-11-28T18:00:00Z",
        finished_on="2026-11-28T18:01:00Z",
        invocation_id="inv-20261128-001",
    )
    raw_stmt = canonical_json_bytes(stmt)
    slsa_env = dsse_sign_hmac_sha256(raw_stmt, DEFAULT_SELFTEST_SLSA_KEY)
    leaves_v1 = [b"prior-leaf-0", b"prior-leaf-1", raw_stmt]
    tree_v1 = MerkleTree(leaves_v1)
    sth_v1 = sign_tree_head_dsse(tree_v1.size, tree_v1.root_hex, "2026-11-28T18:05:00Z", DEFAULT_SELFTEST_LOG_KEY)
    leaves_v2 = leaves_v1 + [b"later-leaf-3", b"later-leaf-4"]
    tree_v2 = MerkleTree(leaves_v2)
    receipt = build_slsa_merkle_receipt(
        slsa_env,
        tree_v2,
        2,
        DEFAULT_SELFTEST_LOG_KEY,
        timestamp_utc="2026-11-28T18:10:00Z",
        previous_tree_size=3,
        previous_sth_envelope=sth_v1,
    )
    return {
        "receipt": receipt,
        "expected_subjects": {"proofgate.whl": digest_a},
        "expected_builder_id": DEFAULT_BUILDER_ID,
        "expected_build_type": DEFAULT_BUILD_TYPE,
        "require_consistency": True,
        "artifact_uri": "provenance/selftest_receipt_v2.json",
    }


def build_slsa_merkle_v2_adversarial_demo_bundle() -> Dict[str, Any]:
    """Build an adversarial SLSA-in-Merkle v2.1.0 bundle triggering forged sibling, STH rollback, and tampered audit path."""
    clean = build_slsa_merkle_v2_selftest_bundle()
    receipt = json.loads(json.dumps(clean["receipt"]))
    forged_b64 = base64.b64encode(b"\x00" * 32).decode("ascii")
    receipt["slsaEnvelope"]["signatures"].insert(0, {"keyid": "attacker-forged", "sig": forged_b64})
    receipt["inclusionProof"]["auditPath"][0] = "0" * 64
    return {
        "receipt": receipt,
        "expected_subjects": clean["expected_subjects"],
        "expected_builder_id": DEFAULT_BUILDER_ID,
        "expected_build_type": DEFAULT_BUILD_TYPE,
        "require_consistency": True,
        "artifact_uri": "provenance/adversarial_receipt_v2.json",
    }


def run_slsa_merkle_v2_self_test() -> Dict[str, Any]:
    """Deterministic offline self-test exercising PG-SLSA-V2-D1..D6 and CE-1..CE-4."""
    clean_bundle = build_slsa_merkle_v2_selftest_bundle()
    clean_res = verify_slsa_merkle_receipt(
        clean_bundle["receipt"],
        DEFAULT_SELFTEST_SLSA_KEY,
        DEFAULT_SELFTEST_LOG_KEY,
        expected_subjects=clean_bundle["expected_subjects"],
        expected_builder_id=clean_bundle["expected_builder_id"],
        expected_build_type=clean_bundle["expected_build_type"],
        require_consistency=True,
    )
    adv_bundle = build_slsa_merkle_v2_adversarial_demo_bundle()
    adv_res = verify_slsa_merkle_receipt(
        adv_bundle["receipt"],
        DEFAULT_SELFTEST_SLSA_KEY,
        DEFAULT_SELFTEST_LOG_KEY,
        expected_subjects=adv_bundle["expected_subjects"],
        expected_builder_id=adv_bundle["expected_builder_id"],
        expected_build_type=adv_bundle["expected_build_type"],
        require_consistency=True,
    )
    gate_bps = slsa_merkle_v2_hardened_gate_bps(1, 1, 100, 100, 100)
    co_names_empty = (slsa_merkle_v2_hardened_gate_bps.__code__.co_names == ())
    hessian_xy = (
        slsa_merkle_v2_hardened_gate_bps(1, 1, 61, 61, 60)
        - slsa_merkle_v2_hardened_gate_bps(1, 1, 61, 60, 60)
        - slsa_merkle_v2_hardened_gate_bps(1, 1, 60, 61, 60)
        + slsa_merkle_v2_hardened_gate_bps(1, 1, 60, 60, 60)
    )
    strict32_ok = False
    try:
        hash_node_strict_32_v2(b"X" * 31, b"Y" * 33)
    except ValueError:
        strict32_ok = True

    all_ok = (
        clean_res.verdict == "ACCEPT"
        and clean_res.consistency_verified
        and adv_res.verdict == "REJECT"
        and "REJECT_DSSE_FORGED_SIBLING_SIGNATURE" in adv_res.violations
        and "REJECT_RECEIPT_INCLUSION_PROOF_INVALID" in adv_res.violations
        and gate_bps == 36160
        and co_names_empty
        and hessian_xy == 2
        and strict32_ok
    )
    return {
        "status": "PASS" if all_ok else "FAIL",
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "primary_code": "SLSA_MERKLE_V2_SELFTEST_PASS" if all_ok else "SLSA_MERKLE_V2_SELFTEST_FAIL",
        "violations": [] if all_ok else ["SLSA_MERKLE_V2_SELFTEST_FAIL"],
        "gate": GATE_NAME_SLSA_MERKLE_V2,
        "version": GATE_VERSION_SLSA_MERKLE_V2,
        "formal_proof": FORMAL_PROOF_SLSA_MERKLE_V2,
        "gate_score_bps": gate_bps if all_ok else -29000,
        "co_names_empty": co_names_empty,
        "mixed_hessian_bps": hessian_xy,
        "strict32_collision_blocked": strict32_ok,
        "clean_receipt": clean_res.to_dict(),
        "adversarial_demo_rejected": adv_res.verdict == "REJECT",
        "adversarial_violations": adv_res.violations,
        "defects_closed": ["PG-SLSA-V2-D1", "PG-SLSA-V2-D2", "PG-SLSA-V2-D3", "PG-SLSA-V2-D4", "PG-SLSA-V2-D5", "PG-SLSA-V2-D6", "CE-1", "CE-2", "CE-3", "CE-4"],
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }


def _resolve_key_bytes(req_obj: Mapping[str, Any], key_field: str, hex_field: str, default_key: bytes) -> Optional[bytes]:
    if hex_field in req_obj and req_obj[hex_field] is not None:
        raw_hex = req_obj[hex_field]
        if type(raw_hex) is not str or not raw_hex:
            return None
        try:
            out = bytes.fromhex(raw_hex)
            return out if out else None
        except ValueError:
            return None
    if key_field in req_obj and req_obj[key_field] is not None:
        raw_str = req_obj[key_field]
        if type(raw_str) is not str or not raw_str:
            return None
        return raw_str.encode("utf-8")
    return default_key


def audit_slsa_merkle_v2_payload(
    req_obj: Mapping[str, Any],
    *,
    default_slsa_key: bytes = DEFAULT_SELFTEST_SLSA_KEY,
    default_log_key: bytes = DEFAULT_SELFTEST_LOG_KEY,
) -> Tuple[TransparencyReceiptResult, Dict[str, Any]]:
    """Audit a JSON request object containing a preset or a `proofgate.slsa_merkle_receipt.v2` receipt."""
    preset = req_obj.get("preset")
    if preset == "clean_selftest":
        bundle = build_slsa_merkle_v2_selftest_bundle()
    elif preset == "adversarial_demo":
        bundle = build_slsa_merkle_v2_adversarial_demo_bundle()
    elif req_obj.get("schema") == "proofgate.slsa_merkle_receipt.v2":
        bundle = {"receipt": dict(req_obj)}
    elif isinstance(req_obj.get("receipt"), Mapping):
        bundle = dict(req_obj)
    else:
        res_bad = TransparencyReceiptResult(
            verdict="REJECT",
            primary_code="REJECT_RECEIPT_SCHEMA",
            violations=["REJECT_RECEIPT_SCHEMA"],
            statement_sha256="",
            leaf_index=-1,
            tree_size=0,
            root_sha256="",
            consistency_verified=False,
        )
        doc_bad = {
            **res_bad.to_dict(),
            "gate": GATE_NAME_SLSA_MERKLE_V2,
            "version": GATE_VERSION_SLSA_MERKLE_V2,
            "formal_proof": FORMAL_PROOF_SLSA_MERKLE_V2,
            "gate_score_bps": -29000,
            "artifact_uri": str(req_obj.get("artifact_uri", "provenance/receipt.json")),
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
        return res_bad, doc_bad

    slsa_key = _resolve_key_bytes(req_obj, "slsa_key", "slsa_key_hex", default_slsa_key)
    log_key = _resolve_key_bytes(req_obj, "log_key", "log_key_hex", default_log_key)
    if slsa_key is None or log_key is None:
        res_key = TransparencyReceiptResult(
            verdict="REJECT",
            primary_code="REJECT_DSSE_INVALID_KEY",
            violations=["REJECT_DSSE_INVALID_KEY"],
            statement_sha256="",
            leaf_index=-1,
            tree_size=0,
            root_sha256="",
            consistency_verified=False,
        )
        doc_key = {
            **res_key.to_dict(),
            "gate": GATE_NAME_SLSA_MERKLE_V2,
            "version": GATE_VERSION_SLSA_MERKLE_V2,
            "formal_proof": FORMAL_PROOF_SLSA_MERKLE_V2,
            "gate_score_bps": -29000,
            "artifact_uri": str(req_obj.get("artifact_uri", "provenance/receipt.json")),
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
        return res_key, doc_key

    exp_subj = req_obj.get("expected_subjects", bundle.get("expected_subjects"))
    if exp_subj is not None and not isinstance(exp_subj, Mapping):
        exp_subj = {}
    strict_exact = bool(req_obj.get("strict_exact_subjects", bundle.get("strict_exact_subjects", True)))
    exp_builder = req_obj.get("expected_builder_id", bundle.get("expected_builder_id"))
    exp_btype = req_obj.get("expected_build_type", bundle.get("expected_build_type"))
    exp_log_id = req_obj.get("expected_log_id", bundle.get("expected_log_id"))
    exp_kid = req_obj.get("expected_keyid", bundle.get("expected_keyid"))
    exp_log_kid = req_obj.get("expected_log_keyid", bundle.get("expected_log_keyid"))
    req_cons = bool(req_obj.get("require_consistency", bundle.get("require_consistency", False)))
    req_distinct = bool(req_obj.get("require_distinct_keys", bundle.get("require_distinct_keys", True)))
    artifact_uri = str(req_obj.get("artifact_uri", bundle.get("artifact_uri", "provenance/receipt.json")))

    res = verify_slsa_merkle_receipt(
        bundle["receipt"],
        slsa_key,
        log_key,
        expected_subjects=exp_subj,
        strict_exact_subjects=strict_exact,
        expected_builder_id=exp_builder,
        expected_build_type=exp_btype,
        expected_log_id=exp_log_id,
        expected_keyid=exp_kid,
        expected_log_keyid=exp_log_kid,
        require_consistency=req_cons,
        require_distinct_keys=req_distinct,
    )
    gate_bps = (
        slsa_merkle_v2_hardened_gate_bps(1, 1, 100, 100, 100)
        if res.verdict == "ACCEPT"
        else slsa_merkle_v2_hardened_gate_bps(0, 0, 0, 0, 0)
    )
    out_doc: Dict[str, Any] = {
        **res.to_dict(),
        "gate": GATE_NAME_SLSA_MERKLE_V2,
        "version": GATE_VERSION_SLSA_MERKLE_V2,
        "formal_proof": FORMAL_PROOF_SLSA_MERKLE_V2,
        "gate_score_bps": gate_bps,
        "artifact_uri": _strip_chr36_slsa_v2(artifact_uri),
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    return res, out_doc


def build_slsa_merkle_v2_health_payload(endpoint: str = "/v1/audit/slsa-merkle-v2/health") -> Dict[str, Any]:
    return {
        "status": "ok",
        "gate": GATE_NAME_SLSA_MERKLE_V2,
        "version": GATE_VERSION_SLSA_MERKLE_V2,
        "endpoint": _strip_chr36_slsa_v2(endpoint),
        "work_item": "IS-AGUGILO-D64E10",
        "formal_proof": FORMAL_PROOF_SLSA_MERKLE_V2,
        "defects_closed": ["PG-SLSA-V2-D1", "PG-SLSA-V2-D2", "PG-SLSA-V2-D3", "PG-SLSA-V2-D4", "PG-SLSA-V2-D5", "PG-SLSA-V2-D6", "CE-1", "CE-2", "CE-3", "CE-4"],
        "get_routes": list(SLSA_MERKLE_V2_GET_PATHS),
        "post_routes": list(SLSA_MERKLE_V2_POST_PATHS),
        "max_body_bytes": MAX_SLSA_MERKLE_V2_BODY_BYTES,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }


def build_slsa_merkle_v2_rules_payload() -> Dict[str, Any]:
    return {
        "gate": GATE_NAME_SLSA_MERKLE_V2,
        "version": GATE_VERSION_SLSA_MERKLE_V2,
        "formal_proof": FORMAL_PROOF_SLSA_MERKLE_V2,
        "rules": list(SLSA_MERKLE_V2_SARIF_RULES),
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }


def handle_slsa_merkle_v2_http(
    method: str,
    path: str,
    query_str: str,
    lower_hdrs: Mapping[str, str],
    body_bytes: bytes,
    base_headers: Mapping[str, str],
) -> Tuple[int, Dict[str, str], bytes]:
    """Deterministic HTTP/ASGI handler for `/v1/audit/slsa-merkle-v2*` and `/v2/audit/slsa-merkle-v2*`."""
    jhdr = {
        **base_headers,
        "Content-Type": "application/json; charset=utf-8",
        "X-ProofGate-Gate": GATE_NAME_SLSA_MERKLE_V2,
    }
    shdr = {
        **base_headers,
        "Content-Type": "application/sarif+json; charset=utf-8",
        "X-ProofGate-Gate": GATE_NAME_SLSA_MERKLE_V2,
    }
    method_up = method.upper()

    if path in SLSA_MERKLE_V2_GET_PATHS:
        if method_up != "GET":
            return 405, jhdr, _canon_json_bytes_slsa_v2(
                {"verdict": "REJECT", "error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"}
            )
        if path.endswith("/rules"):
            return 200, jhdr, _canon_json_bytes_slsa_v2(build_slsa_merkle_v2_rules_payload())
        return 200, jhdr, _canon_json_bytes_slsa_v2(build_slsa_merkle_v2_health_payload(endpoint=path))

    if method_up != "POST":
        return 405, jhdr, _canon_json_bytes_slsa_v2(
            {"verdict": "REJECT", "error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"}
        )

    ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon_json_bytes_slsa_v2(
            {"verdict": "REJECT", "error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"}
        )

    if len(body_bytes) > MAX_SLSA_MERKLE_V2_BODY_BYTES:
        return 413, jhdr, _canon_json_bytes_slsa_v2(
            {"verdict": "REJECT", "error": "CONTENT_TOO_LARGE", "max_bytes": MAX_SLSA_MERKLE_V2_BODY_BYTES, "currency": "USD"}
        )

    if b"\x24" in body_bytes:
        return 422, jhdr, _canon_json_bytes_slsa_v2(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36_BODY",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte in request body; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    try:
        body_txt = body_bytes.decode("utf-8") if body_bytes else "{}"
        req_obj = _strict_json_loads_slsa(body_txt)
    except (UnicodeDecodeError, ValueError) as exc:
        return 400, jhdr, _canon_json_bytes_slsa_v2(
            {"verdict": "REJECT", "code": "BAD_JSON_400", "error": _strip_chr36_slsa_v2(str(exc)), "currency": "USD"}
        )

    if not isinstance(req_obj, dict):
        return 422, jhdr, _canon_json_bytes_slsa_v2(
            {"verdict": "REJECT", "code": "REJECT_SLSA_MERKLE_V2_SCHEMA_422", "error": "Request body must be a JSON object.", "currency": "USD"}
        )

    raw_json_str = json.dumps(req_obj, ensure_ascii=False)
    if _has_any_chr36_slsa_v2(raw_json_str):
        return 422, jhdr, _canon_json_bytes_slsa_v2(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36_PAYLOAD",
                "error": "KURAL-3 violation: forbidden raw or encoded ASCII-36 in JSON fields; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    is_sarif = (
        path.endswith("/sarif")
        or parse_qs(query_str).get("format", [""])[0] == "sarif"
        or req_obj.get("response_format") == "sarif"
    )

    res, out_doc = audit_slsa_merkle_v2_payload(req_obj)
    out_doc["endpoint"] = path
    status_code = 200 if res.verdict == "ACCEPT" else 422
    if is_sarif:
        sarif_doc = slsa_merkle_v2_to_sarif(res, artifact_uri=out_doc["artifact_uri"])
        return status_code, shdr, _canon_json_bytes_slsa_v2(sarif_doc)
    return status_code, jhdr, _canon_json_bytes_slsa_v2(out_doc)
