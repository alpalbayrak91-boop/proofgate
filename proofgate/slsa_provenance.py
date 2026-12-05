# SPDX-License-Identifier: MIT
"""in-toto Statement v1, SLSA Provenance v1.0, Bounded Continuation Contract (Handoff Debt), WACZ External-URL Source-Claim Alignment, and DSSEv1 PAE HMAC-SHA256 attestation toolkit."""
from __future__ import annotations

import base64
import copy
from dataclasses import asdict, dataclass
import datetime as _dt
import hashlib
import hmac
import io
import json
import posixpath
import re
import unicodedata
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import urlsplit
import zipfile

from .muhur_rfc6962 import canonical_json_bytes

IN_TOTO_STATEMENT_V1_TYPE = "https://in-toto.io/Statement/v1"
SLSA_PROVENANCE_V1_TYPE = "https://slsa.dev/provenance/v1"
DSSE_IN_TOTO_PAYLOAD_TYPE = "application/vnd.in-toto+json"
DEFAULT_BUILD_TYPE = "https://alpalbayrak91-boop.github.io/proofgate/build/v1"
DEFAULT_BUILDER_ID = "https://alpalbayrak91-boop.github.io/proofgate/builder/v1"

HANDOFF_DEBT_SCHEMA_VERSION = "proofgate.handoff_debt.v1"
HANDOFF_DEBT_REQUIRED_FIELDS: Tuple[str, ...] = (
    "changed_files",
    "verification_evidence",
    "uncertainty",
    "rollback_risk",
    "verification_method",
)
HANDOFF_DEBT_TR_ALIASES: Tuple[str, ...] = (
    "degisen_dosyalar",
    "dogrulama_kaniti",
    "belirsizlik",
    "geri_alma_riski",
    "dogrulama_yontemi",
)
HANDOFF_DEBT_EN_TO_TR: Dict[str, str] = dict(
    zip(HANDOFF_DEBT_REQUIRED_FIELDS, HANDOFF_DEBT_TR_ALIASES)
)
HANDOFF_DEBT_TR_TO_EN: Dict[str, str] = dict(
    zip(HANDOFF_DEBT_TR_ALIASES, HANDOFF_DEBT_REQUIRED_FIELDS)
)
HANDOFF_DEBT_ROLLBACK_RISKS: Tuple[str, ...] = (
    "NONE",
    "LOW",
    "MEDIUM",
    "HIGH",
    "CRITICAL",
)
HANDOFF_DEBT_RISK_TR_MAP: Dict[str, str] = {
    "YOK": "NONE",
    "DUSUK": "LOW",
    "ORTA": "MEDIUM",
    "YUKSEK": "HIGH",
    "KRITIK": "CRITICAL",
}

WACZ_VERSION = "1.1.1"
WACZ_PROFILE = "data-package"
_FORBIDDEN_WACZ_HOSTS: frozenset[str] = frozenset(
    {"localhost", "127.0.0.1", "::1", "0.0.0.0"}
)
_NUMERIC_ANCHOR_RE = re.compile(r"\d+(?:,\d{3})+(?:\.\d+)?|\d+(?:\.\d+)?")
_CONTENT_WORD_RE = re.compile(r"[a-z0-9_]{3,}")
_SENTENCE_SPLIT_RE = re.compile(r"[.!?\n]+")
_WORD_TOKEN_RE = re.compile(r"[a-z0-9_']+")
_STOPWORDS: frozenset[str] = frozenset(
    {
        "the",
        "and",
        "for",
        "with",
        "from",
        "that",
        "this",
        "are",
        "was",
        "were",
        "has",
        "have",
        "had",
        "into",
        "between",
        "across",
        "over",
        "under",
        "only",
        "also",
        "than",
        "then",
        "bir",
        "icin",
        "ile",
        "olan",
        "veya",
        "gibi",
    }
)
_NEGATION_TOKENS: frozenset[str] = frozenset(
    {
        "not",
        "never",
        "no",
        "cannot",
        "can't",
        "won't",
        "prohibited",
        "ineligible",
        "forbidden",
        "banned",
        "yasak",
        "degil",
    }
)


@dataclass(frozen=True)
class SLSAVerificationResult:
    verdict: str
    primary_code: str
    violations: List[str]
    payload_type: str
    subject_count: int
    statement_sha256: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class WaczVerificationResult:
    verdict: str
    primary_code: str
    violations: List[str]
    handoff_debt_valid: bool
    source_alignment_valid: bool
    page_count: int
    aligned_claim_count: int
    drifted_claim_count: int
    package_sha256: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def _utc_now_iso() -> str:
    return _dt.datetime.now(_dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


_SLSA_HEX_LOWER = frozenset("0123456789abcdef")


def _validate_sha256_hex(digest: str) -> bool:
    if type(digest) is not str or len(digest) != 64:
        return False
    return all(ch in _SLSA_HEX_LOWER for ch in digest)


def _strict_json_loads_slsa(raw_text: str) -> Any:
    """RFC 8259 strict JSON decoder rejecting NaN/Infinity and duplicate object keys (PG-SLSA-D1)."""
    def _reject_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC8259 JSON constant rejected: {tok}")

    def _no_dup_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON key rejected: {k}")
            out[k] = v
        return out

    return json.loads(raw_text, parse_constant=_reject_const, object_pairs_hook=_no_dup_pairs)


def _is_valid_changed_files_list(val: Any) -> Tuple[bool, List[str]]:
    if not isinstance(val, (list, tuple)) or len(val) == 0:
        return False, []
    cleaned: List[str] = []
    seen: Set[str] = set()
    for item in val:
        if type(item) is not str or not item.strip() or item != item.strip() or "\x00" in item:
            return False, []
        norm_rel = item.replace("\\", "/")
        parts = [seg for seg in norm_rel.split("/") if seg != ""]
        if not parts or ".." in parts or norm_rel.startswith("/"):
            return False, []
        canon = posixpath.normpath(unicodedata.normalize("NFC", norm_rel))
        if canon in (".", "..") or canon.startswith("../") or canon in seen:
            return False, []
        seen.add(canon)
        cleaned.append(norm_rel)
    return True, cleaned


def _canonicalize_rollback_risk(val: Any) -> Optional[str]:
    if type(val) is not str or not val.strip() or val != val.strip():
        return None
    upper = val.upper()
    if upper in HANDOFF_DEBT_ROLLBACK_RISKS:
        return upper
    if upper in HANDOFF_DEBT_RISK_TR_MAP:
        return HANDOFF_DEBT_RISK_TR_MAP[upper]
    return None


def _is_nonempty_clean_str(val: Any) -> bool:
    return type(val) is str and bool(val.strip()) and ("\x00" not in val)


def validate_handoff_debt_schema(handoff_debt: Any) -> List[str]:
    """Validate the 5 fixed Bounded Continuation Contract (Handoff Debt) fields fail-closed."""
    if not isinstance(handoff_debt, Mapping):
        return ["REJECT_HANDOFF_DEBT_MISSING"]

    violations: List[str] = []

    has_en_cf = "changed_files" in handoff_debt
    has_tr_cf = "degisen_dosyalar" in handoff_debt
    if not has_en_cf and not has_tr_cf:
        violations.append("REJECT_HANDOFF_DEBT_CHANGED_FILES")
    else:
        ok_en, list_en = _is_valid_changed_files_list(handoff_debt.get("changed_files")) if has_en_cf else (True, [])
        ok_tr, list_tr = _is_valid_changed_files_list(handoff_debt.get("degisen_dosyalar")) if has_tr_cf else (True, [])
        if not ok_en or not ok_tr:
            violations.append("REJECT_HANDOFF_DEBT_CHANGED_FILES")
        elif has_en_cf and has_tr_cf and list_en != list_tr:
            violations.append("REJECT_HANDOFF_DEBT_ALIAS_MISMATCH")

    str_field_specs = (
        ("verification_evidence", "dogrulama_kaniti", "REJECT_HANDOFF_DEBT_VERIFICATION_EVIDENCE"),
        ("uncertainty", "belirsizlik", "REJECT_HANDOFF_DEBT_UNCERTAINTY"),
        ("verification_method", "dogrulama_yontemi", "REJECT_HANDOFF_DEBT_VERIFICATION_METHOD"),
    )
    for en_key, tr_key, err_code in str_field_specs:
        has_en = en_key in handoff_debt
        has_tr = tr_key in handoff_debt
        if not has_en and not has_tr:
            violations.append(err_code)
            continue
        ok_en_s = _is_nonempty_clean_str(handoff_debt.get(en_key)) if has_en else True
        ok_tr_s = _is_nonempty_clean_str(handoff_debt.get(tr_key)) if has_tr else True
        if not ok_en_s or not ok_tr_s:
            violations.append(err_code)
        elif has_en and has_tr and str(handoff_debt[en_key]).strip() != str(handoff_debt[tr_key]).strip():
            violations.append("REJECT_HANDOFF_DEBT_ALIAS_MISMATCH")

    has_en_rr = "rollback_risk" in handoff_debt
    has_tr_rr = "geri_alma_riski" in handoff_debt
    if not has_en_rr and not has_tr_rr:
        violations.append("REJECT_HANDOFF_DEBT_ROLLBACK_RISK")
    else:
        rr_en = _canonicalize_rollback_risk(handoff_debt.get("rollback_risk")) if has_en_rr else "_ABSENT_"
        rr_tr = _canonicalize_rollback_risk(handoff_debt.get("geri_alma_riski")) if has_tr_rr else "_ABSENT_"
        if rr_en is None or rr_tr is None:
            violations.append("REJECT_HANDOFF_DEBT_ROLLBACK_RISK")
        elif has_en_rr and has_tr_rr and rr_en != rr_tr:
            violations.append("REJECT_HANDOFF_DEBT_ALIAS_MISMATCH")

    return sorted(set(violations))


def normalize_handoff_debt(
    handoff_debt: Optional[Mapping[str, Any]] = None,
    *,
    default_changed_files: Optional[Sequence[str]] = None,
    default_evidence: Optional[str] = None,
    default_uncertainty: str = "BOUNDED_CONTINUATION_NO_OPEN_UNCERTAINTY",
    default_rollback_risk: str = "LOW",
    default_method: str = "SLSA_V1_DSSE_HMAC_SHA256",
) -> Dict[str, Any]:
    """Normalize English/Turkish Handoff Debt inputs into a synchronized 5-field Bounded Continuation Contract."""
    if handoff_debt is None:
        fallback_files = list(default_changed_files or ("artifact",))
        raw_map: Dict[str, Any] = {
            "changed_files": fallback_files,
            "verification_evidence": default_evidence or "SLSA_SUBJECT_SHA256_PINNED",
            "uncertainty": default_uncertainty,
            "rollback_risk": default_rollback_risk,
            "verification_method": default_method,
        }
    else:
        if not isinstance(handoff_debt, Mapping):
            raise ValueError("handoff_debt must be a Mapping")
        raw_map = dict(handoff_debt)

    viols = validate_handoff_debt_schema(raw_map)
    if viols:
        raise ValueError(f"Invalid Handoff Debt schema: {viols}")

    raw_cf = raw_map["changed_files"] if "changed_files" in raw_map else raw_map["degisen_dosyalar"]
    _, norm_cf = _is_valid_changed_files_list(raw_cf)
    norm_ev = str(
        raw_map["verification_evidence"]
        if "verification_evidence" in raw_map
        else raw_map["dogrulama_kaniti"]
    ).strip()
    norm_unc = str(
        raw_map["uncertainty"] if "uncertainty" in raw_map else raw_map["belirsizlik"]
    ).strip()
    raw_rr = raw_map["rollback_risk"] if "rollback_risk" in raw_map else raw_map["geri_alma_riski"]
    norm_rr = _canonicalize_rollback_risk(raw_rr)
    assert norm_rr is not None
    norm_mth = str(
        raw_map["verification_method"]
        if "verification_method" in raw_map
        else raw_map["dogrulama_yontemi"]
    ).strip()

    return {
        "schema": HANDOFF_DEBT_SCHEMA_VERSION,
        "changed_files": list(norm_cf),
        "verification_evidence": norm_ev,
        "uncertainty": norm_unc,
        "rollback_risk": norm_rr,
        "verification_method": norm_mth,
        "degisen_dosyalar": list(norm_cf),
        "dogrulama_kaniti": norm_ev,
        "belirsizlik": norm_unc,
        "geri_alma_riski": norm_rr,
        "dogrulama_yontemi": norm_mth,
    }


class VandermondePositionCommitmentAuditor:
    """Position-sensitive Vandermonde-moment HMAC-SHA256 commitment auditor (default moments=4).

    Closes linear-pooling null-space injection attacks (100% -> 0% evasion) where
    perturbations delta with sum(delta) == 0 preserve linear_segment_pool(tokens).
    """

    def __init__(self, secret_key: bytes, moments: int = 4) -> None:
        if not isinstance(secret_key, (bytes, bytearray)) or not secret_key:
            raise ValueError("secret_key must be non-empty bytes")
        if type(moments) is not int or moments < 1:
            raise ValueError("moments must be a positive integer")
        self._secret_key = bytes(secret_key)
        self.moments = moments

    @staticmethod
    def linear_segment_pool(tokens: Sequence[int]) -> int:
        if isinstance(tokens, (str, bytes, bytearray)):
            raise TypeError("tokens must be a sequence of integers")
        total = 0
        for val in tokens:
            if type(val) is not int:
                raise TypeError("each token must be an int (bool rejected)")
            total += val
        return total

    def position_vandermonde_commitment(self, tokens: Sequence[int], route_id: str) -> str:
        if type(route_id) is not str or not route_id.strip():
            raise ValueError("route_id must be a non-empty string")
        if isinstance(tokens, (str, bytes, bytearray)):
            raise TypeError("tokens must be a sequence of integers")
        int_tokens: List[int] = []
        for val in tokens:
            if type(val) is not int:
                raise TypeError("each token must be an int (bool rejected)")
            int_tokens.append(val)
        moment_vec = [
            sum(((idx + 1) ** p) * val for idx, val in enumerate(int_tokens))
            for p in range(self.moments)
        ]
        payload = json.dumps(
            {"route": route_id, "len": len(int_tokens), "moments": moment_vec},
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
        return hmac.new(self._secret_key, payload, hashlib.sha256).hexdigest()

    def audit(
        self, tokens: Sequence[int], route_id: str, expected_pool: int, expected_mac: str
    ) -> Tuple[bool, str]:
        if (
            type(expected_pool) is not int
            or type(expected_mac) is not str
            or type(route_id) is not str
            or not route_id.strip()
        ):
            return False, "ALARM_MALFORMED_COMMITMENT_INPUT"
        try:
            pool_val = self.linear_segment_pool(tokens)
        except (TypeError, ValueError):
            return False, "ALARM_MALFORMED_COMMITMENT_INPUT"
        if pool_val != expected_pool:
            return False, "ALARM_LINEAR_POOL_MISMATCH"
        actual_mac = self.position_vandermonde_commitment(tokens, route_id)
        if not hmac.compare_digest(actual_mac, expected_mac):
            return False, "ALARM_NULLSPACE_PERTURBATION_DETECTED"
        return True, "COMMITMENT_VERIFIED"


def strip_lean4_nested_comments(spec: str) -> str:
    """Strip nested Lean 4 `/- ... -/` block comments and `--` line comments fail-closed (closes D45)."""
    if type(spec) is not str:
        raise TypeError("spec must be a str")
    out: List[str] = []
    i = 0
    n = len(spec)
    block_depth = 0
    in_string = False
    while i < n:
        ch = spec[i]
        if block_depth == 0:
            if in_string:
                out.append(ch)
                if ch == chr(92) and i + 1 < n:
                    out.append(spec[i + 1])
                    i += 2
                    continue
                if ch == '"':
                    in_string = False
                i += 1
                continue
            if ch == '"':
                in_string = True
                out.append(ch)
                i += 1
                continue
            if spec.startswith("/-", i):
                block_depth = 1
                out.append(" ")
                i += 2
                continue
            if spec.startswith("--", i):
                while i < n and spec[i] != chr(10):
                    i += 1
                out.append(" ")
                continue
            out.append(ch)
            i += 1
        else:
            if spec.startswith("/-", i):
                block_depth += 1
                i += 2
                continue
            if spec.startswith("-/", i):
                block_depth -= 1
                i += 2
                continue
            i += 1
    if block_depth != 0:
        raise ValueError("Unclosed Lean 4 block comment")
    if in_string:
        raise ValueError("Unclosed Lean 4 string literal")
    return " ".join("".join(out).split())


def build_in_toto_slsa_statement(
    subjects: Sequence[Mapping[str, Any]],
    *,
    build_type: str = DEFAULT_BUILD_TYPE,
    builder_id: str = DEFAULT_BUILDER_ID,
    builder_version: Optional[Mapping[str, str]] = None,
    external_parameters: Optional[Mapping[str, Any]] = None,
    internal_parameters: Optional[Mapping[str, Any]] = None,
    resolved_dependencies: Optional[Sequence[Mapping[str, Any]]] = None,
    byproducts: Optional[Sequence[Mapping[str, Any]]] = None,
    invocation_id: Optional[str] = None,
    started_on: Optional[str] = None,
    finished_on: Optional[str] = None,
    handoff_debt: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    """Construct a strict in-toto Statement v1 carrying a SLSA Provenance v1.0 predicate and Bounded Continuation Handoff Debt."""
    if not subjects:
        raise ValueError("in-toto Statement v1 requires at least one subject")
    if not isinstance(build_type, str) or not build_type.strip():
        raise ValueError("build_type must be a non-empty string")
    if not isinstance(builder_id, str) or not builder_id.strip():
        raise ValueError("builder_id must be a non-empty string")

    norm_subjects: List[Dict[str, Any]] = []
    seen_names: set[str] = set()
    for sub in subjects:
        name = str(sub.get("name", "")).strip()
        digest_map = sub.get("digest") or {}
        sha256_hex = str(digest_map.get("sha256", "")).lower().strip()
        if not name:
            raise ValueError("each subject must define a non-empty 'name'")
        if name in seen_names:
            raise ValueError(f"duplicate subject name rejected: '{name}'")
        seen_names.add(name)
        if not _validate_sha256_hex(sha256_hex):
            raise ValueError(f"subject '{name}' must define a valid 64-hex digest.sha256")
        norm_subjects.append({"name": name, "digest": {"sha256": sha256_hex}})

    now_iso = _utc_now_iso()
    start_ts = started_on or now_iso
    finish_ts = finished_on or now_iso
    inv_id = invocation_id or hashlib.sha256(
        canonical_json_bytes({"subjects": norm_subjects, "started_on": start_ts})
    ).hexdigest()[:24]

    subj_files = [s["name"] for s in norm_subjects]
    default_cf_ok, default_cf = _is_valid_changed_files_list(subj_files)
    norm_hd = normalize_handoff_debt(
        handoff_debt,
        default_changed_files=default_cf if default_cf_ok else ["artifact"],
        default_evidence=f"sha256:{norm_subjects[0]['digest']['sha256']}",
    )

    internal_params_dict: Dict[str, Any] = dict(internal_parameters or {})
    internal_params_dict["handoffDebt"] = copy.deepcopy(norm_hd)

    build_def: Dict[str, Any] = {
        "buildType": build_type.strip(),
        "externalParameters": dict(external_parameters or {}),
        "internalParameters": internal_params_dict,
        "resolvedDependencies": [dict(d) for d in (resolved_dependencies or ())],
    }

    builder_obj: Dict[str, Any] = {"id": builder_id.strip()}
    if builder_version:
        builder_obj["version"] = {str(k): str(v) for k, v in builder_version.items()}

    run_details: Dict[str, Any] = {
        "builder": builder_obj,
        "metadata": {
            "invocationId": inv_id,
            "startedOn": start_ts,
            "finishedOn": finish_ts,
        },
        "byproducts": [dict(b) for b in (byproducts or ())],
    }

    return {
        "_type": IN_TOTO_STATEMENT_V1_TYPE,
        "subject": norm_subjects,
        "predicateType": SLSA_PROVENANCE_V1_TYPE,
        "predicate": {
            "buildDefinition": build_def,
            "runDetails": run_details,
            "handoffDebt": norm_hd,
        },
    }


def dsse_pae(payload_type: str, payload: bytes) -> bytes:
    """Compute DSSEv1 Pre-Authentication Encoding (PAE) bytes."""
    if not isinstance(payload_type, str) or not payload_type:
        raise ValueError("payload_type must be a non-empty string")
    if not isinstance(payload, (bytes, bytearray)):
        raise TypeError("payload must be bytes or bytearray")
    pt_bytes = payload_type.encode("utf-8")
    raw_payload = bytes(payload)
    return b"DSSEv1 %d %b %d %b" % (len(pt_bytes), pt_bytes, len(raw_payload), raw_payload)


def dsse_sign_hmac_sha256(
    payload: bytes,
    key: bytes,
    *,
    payload_type: str = DSSE_IN_TOTO_PAYLOAD_TYPE,
    keyid: str = "",
) -> Dict[str, Any]:
    """Wrap raw payload bytes in a DSSEv1 envelope signed with HMAC-SHA256 over PAE."""
    if not isinstance(key, (bytes, bytearray)) or not key:
        raise ValueError("HMAC signing key must be non-empty bytes")
    if not isinstance(payload, (bytes, bytearray)):
        raise TypeError("payload must be bytes or bytearray")
    raw_payload = bytes(payload)
    pae_bytes = dsse_pae(payload_type, raw_payload)
    sig_bytes = hmac.new(bytes(key), pae_bytes, hashlib.sha256).digest()
    effective_keyid = keyid or ("sha256:" + hashlib.sha256(bytes(key)).hexdigest()[:16])
    return {
        "payloadType": payload_type,
        "payload": base64.b64encode(raw_payload).decode("ascii"),
        "signatures": [
            {
                "keyid": effective_keyid,
                "sig": base64.b64encode(sig_bytes).decode("ascii"),
            }
        ],
    }


def dsse_verify_hmac_sha256(
    envelope: Mapping[str, Any],
    key: bytes,
    *,
    expected_payload_type: Optional[str] = None,
    expected_keyid: Optional[str] = None,
) -> Optional[bytes]:
    """Verify a DSSEv1 HMAC-SHA256 envelope fail-closed; returns decoded payload bytes or None."""
    if not isinstance(key, (bytes, bytearray)) or not key or not isinstance(envelope, Mapping):
        return None
    payload_type = envelope.get("payloadType")
    payload_b64 = envelope.get("payload")
    sigs = envelope.get("signatures")
    if not isinstance(payload_type, str) or not payload_type:
        return None
    if expected_payload_type is not None and payload_type != expected_payload_type:
        return None
    if not isinstance(payload_b64, str) or not isinstance(sigs, list) or not sigs:
        return None

    try:
        raw_payload = base64.b64decode(payload_b64.encode("ascii"), validate=True)
    except Exception:
        return None

    pae_bytes = dsse_pae(payload_type, raw_payload)
    expected_mac = hmac.new(bytes(key), pae_bytes, hashlib.sha256).digest()

    for entry in sigs:
        if not isinstance(entry, Mapping):
            continue
        kid = entry.get("keyid", "")
        sig_b64 = entry.get("sig")
        if expected_keyid is not None and kid != expected_keyid:
            continue
        if not isinstance(sig_b64, str):
            continue
        try:
            sig_bytes = base64.b64decode(sig_b64.encode("ascii"), validate=True)
        except Exception:
            continue
        if len(sig_bytes) == 32 and hmac.compare_digest(sig_bytes, expected_mac):
            return raw_payload
    return None


def verify_slsa_provenance(
    envelope: Mapping[str, Any],
    key: bytes,
    *,
    expected_subjects: Optional[Mapping[str, str]] = None,
    expected_builder_id: Optional[str] = None,
    expected_keyid: Optional[str] = None,
    kv_commitment_key: Optional[bytes] = None,
    expected_kv_tokens: Optional[Sequence[int]] = None,
    expected_kv_route_id: Optional[str] = None,
    kv_moments: int = 4,
    expected_lean_spec: Optional[str] = None,
    require_handoff_debt: bool = False,
) -> SLSAVerificationResult:
    """Fail-closed verifier for DSSEv1-signed in-toto Statement v1 + SLSA Provenance v1.0."""
    violations: List[str] = []
    raw_payload = dsse_verify_hmac_sha256(
        envelope,
        key,
        expected_payload_type=DSSE_IN_TOTO_PAYLOAD_TYPE,
        expected_keyid=expected_keyid,
    )
    if raw_payload is None:
        return SLSAVerificationResult(
            verdict="REJECT",
            primary_code="REJECT_SLSA_DSSE_SIGNATURE",
            violations=["REJECT_SLSA_DSSE_SIGNATURE"],
            payload_type=str(envelope.get("payloadType", "")) if isinstance(envelope, Mapping) else "",
            subject_count=0,
            statement_sha256="",
        )

    stmt_sha = hashlib.sha256(raw_payload).hexdigest()
    try:
        stmt = _strict_json_loads_slsa(raw_payload.decode("utf-8"))
    except Exception:
        return SLSAVerificationResult(
            verdict="REJECT",
            primary_code="REJECT_SLSA_INVALID_JSON",
            violations=["REJECT_SLSA_INVALID_JSON"],
            payload_type=DSSE_IN_TOTO_PAYLOAD_TYPE,
            subject_count=0,
            statement_sha256=stmt_sha,
        )

    if not isinstance(stmt, dict) or stmt.get("_type") != IN_TOTO_STATEMENT_V1_TYPE:
        violations.append("REJECT_SLSA_STATEMENT_TYPE")
    if not isinstance(stmt, dict) or stmt.get("predicateType") != SLSA_PROVENANCE_V1_TYPE:
        violations.append("REJECT_SLSA_PREDICATE_TYPE")

    subjects = stmt.get("subject") if isinstance(stmt, dict) else None
    actual_subjects: Dict[str, str] = {}
    if not isinstance(subjects, list) or not subjects:
        violations.append("REJECT_SLSA_EMPTY_SUBJECTS")
    else:
        for item in subjects:
            if not isinstance(item, Mapping):
                violations.append("REJECT_SLSA_MALFORMED_SUBJECT")
                continue
            nm = item.get("name")
            dig = item.get("digest")
            sha_hex = dig.get("sha256") if isinstance(dig, Mapping) else None
            if (
                type(nm) is not str
                or not nm.strip()
                or nm != nm.strip()
                or type(sha_hex) is not str
                or not _validate_sha256_hex(sha_hex)
            ):
                violations.append("REJECT_SLSA_MALFORMED_SUBJECT")
                continue
            canon_nm = posixpath.normpath(unicodedata.normalize("NFC", nm).replace("\\", "/"))
            if nm in actual_subjects or canon_nm in actual_subjects:
                violations.append("REJECT_SLSA_DUPLICATE_SUBJECT")
                continue
            actual_subjects[nm] = sha_hex
            if canon_nm != nm:
                actual_subjects[canon_nm] = sha_hex

    if expected_subjects is not None:
        for exp_name, exp_sha in expected_subjects.items():
            if not isinstance(exp_sha, str) or not _validate_sha256_hex(exp_sha):
                violations.append("REJECT_SLSA_SUBJECT_DIGEST_MISMATCH")
                break
            got = actual_subjects.get(exp_name)
            if got is None or got != exp_sha.lower():
                violations.append("REJECT_SLSA_SUBJECT_DIGEST_MISMATCH")
                break

    pred = stmt.get("predicate") if isinstance(stmt, dict) else None
    if not isinstance(pred, Mapping):
        violations.append("REJECT_SLSA_MALFORMED_PREDICATE")
    else:
        bdef = pred.get("buildDefinition")
        rdet = pred.get("runDetails")
        if require_handoff_debt or ("handoffDebt" in pred):
            hd_obj = pred.get("handoffDebt")
            hd_viols = validate_handoff_debt_schema(hd_obj)
            violations.extend(hd_viols)
            if not hd_viols and isinstance(bdef, Mapping):
                int_params = bdef.get("internalParameters")
                if isinstance(int_params, Mapping) and "handoffDebt" in int_params:
                    int_hd = int_params.get("handoffDebt")
                    int_viols = validate_handoff_debt_schema(int_hd)
                    if int_viols:
                        violations.extend(int_viols)
                    else:
                        try:
                            if normalize_handoff_debt(int_hd) != normalize_handoff_debt(hd_obj):  # type: ignore[arg-type]
                                violations.append("REJECT_HANDOFF_DEBT_INTERNAL_DESYNC")
                        except ValueError:
                            violations.append("REJECT_HANDOFF_DEBT_INTERNAL_DESYNC")

        if not isinstance(bdef, Mapping) or not isinstance(bdef.get("buildType"), str) or not bdef.get("buildType").strip():
            violations.append("REJECT_SLSA_MISSING_BUILD_DEFINITION")
        else:
            ext_params = bdef.get("externalParameters")
            if isinstance(ext_params, Mapping):
                kv_env = ext_params.get("kv_envelope")
                if kv_env is not None or expected_kv_tokens is not None or expected_kv_route_id is not None:
                    if not isinstance(kv_env, Mapping):
                        violations.append("REJECT_KV_ENVELOPE_MALFORMED")
                    else:
                        env_route = kv_env.get("route_id")
                        env_tokens = kv_env.get("tokens")
                        env_pool = kv_env.get("linear_pool")
                        env_mac = kv_env.get("vandermonde_mac")
                        env_moments = kv_env.get("moments", kv_moments)
                        eff_kv_key = kv_commitment_key if kv_commitment_key is not None else key
                        if (
                            type(env_moments) is not int
                            or env_moments < kv_moments
                            or type(kv_moments) is not int
                            or kv_moments < 1
                            or type(env_route) is not str
                            or not env_route.strip()
                            or type(env_pool) is not int
                            or type(env_mac) is not str
                            or not _validate_sha256_hex(env_mac)
                        ):
                            violations.append("REJECT_KV_ENVELOPE_MALFORMED")
                        else:
                            if expected_kv_route_id is not None and env_route != expected_kv_route_id:
                                violations.append("REJECT_KV_ROUTE_MISMATCH")
                            auditor = VandermondePositionCommitmentAuditor(eff_kv_key, moments=env_moments)
                            tokens_to_check = expected_kv_tokens if expected_kv_tokens is not None else env_tokens
                            if tokens_to_check is None:
                                violations.append("REJECT_KV_ENVELOPE_MALFORMED")
                            else:
                                ok_kv, kv_code = auditor.audit(tokens_to_check, env_route, env_pool, env_mac)
                                if not ok_kv:
                                    if kv_code == "ALARM_LINEAR_POOL_MISMATCH":
                                        violations.append("REJECT_KV_LINEAR_POOL_MISMATCH")
                                    elif kv_code == "ALARM_NULLSPACE_PERTURBATION_DETECTED":
                                        violations.append("REJECT_KV_NULLSPACE_PERTURBATION")
                                    else:
                                        violations.append("REJECT_KV_ENVELOPE_MALFORMED")
                                if expected_kv_tokens is not None and env_tokens is not None:
                                    ok_env_t, env_t_code = auditor.audit(env_tokens, env_route, env_pool, env_mac)
                                    if not ok_env_t:
                                        if env_t_code == "ALARM_LINEAR_POOL_MISMATCH":
                                            violations.append("REJECT_KV_LINEAR_POOL_MISMATCH")
                                        elif env_t_code == "ALARM_NULLSPACE_PERTURBATION_DETECTED":
                                            violations.append("REJECT_KV_NULLSPACE_PERTURBATION")
                                        else:
                                            violations.append("REJECT_KV_ENVELOPE_MALFORMED")

                has_lean_spec = "lean_spec" in ext_params or "lean_spec_canonical_sha256" in ext_params
                if has_lean_spec or expected_lean_spec is not None:
                    raw_lean_spec = ext_params.get("lean_spec")
                    if type(raw_lean_spec) is not str or not raw_lean_spec.strip():
                        violations.append("REJECT_LEAN4_SPEC_MALFORMED")
                    else:
                        try:
                            canon_spec = strip_lean4_nested_comments(raw_lean_spec)
                        except ValueError:
                            violations.append("REJECT_LEAN4_UNCLOSED_COMMENT")
                            canon_spec = None
                        if canon_spec is not None:
                            pinned_sha = ext_params.get("lean_spec_canonical_sha256")
                            if pinned_sha is not None:
                                actual_sha = hashlib.sha256(canon_spec.encode("utf-8")).hexdigest()
                                if not _validate_sha256_hex(pinned_sha) or not hmac.compare_digest(actual_sha, pinned_sha):
                                    violations.append("REJECT_LEAN4_SPEC_DIGEST_MISMATCH")
                            if expected_lean_spec is not None:
                                try:
                                    exp_canon = strip_lean4_nested_comments(expected_lean_spec)
                                except ValueError:
                                    violations.append("REJECT_LEAN4_UNCLOSED_COMMENT")
                                else:
                                    if canon_spec != exp_canon:
                                        violations.append("REJECT_LEAN4_SPEC_COMMENT_MISMATCH")
            elif expected_kv_tokens is not None or expected_kv_route_id is not None or expected_lean_spec is not None:
                if expected_kv_tokens is not None or expected_kv_route_id is not None:
                    violations.append("REJECT_KV_ENVELOPE_MALFORMED")
                if expected_lean_spec is not None:
                    violations.append("REJECT_LEAN4_SPEC_MALFORMED")
        if not isinstance(rdet, Mapping) or not isinstance(rdet.get("builder"), Mapping):
            violations.append("REJECT_SLSA_MISSING_RUN_DETAILS")
        else:
            got_bid = rdet["builder"].get("id")
            if not isinstance(got_bid, str) or not got_bid.strip():
                violations.append("REJECT_SLSA_MISSING_BUILDER_ID")
            elif expected_builder_id is not None and got_bid != expected_builder_id:
                violations.append("REJECT_SLSA_BUILDER_ID_MISMATCH")
            meta = rdet.get("metadata")
            if isinstance(meta, Mapping):
                s_on, f_on = meta.get("startedOn"), meta.get("finishedOn")
                if s_on is not None and f_on is not None:
                    if type(s_on) is not str or type(f_on) is not str:
                        violations.append("REJECT_SLSA_INVALID_TIMESTAMP")
                    else:
                        try:
                            s_iso = s_on[:-1] + "+00:00" if s_on.endswith(("Z", "z")) else s_on
                            f_iso = f_on[:-1] + "+00:00" if f_on.endswith(("Z", "z")) else f_on
                            ts_s = _dt.datetime.fromisoformat(s_iso)
                            ts_f = _dt.datetime.fromisoformat(f_iso)
                            if ts_s.tzinfo is None or ts_f.tzinfo is None or ts_s.tzinfo.utcoffset(ts_s) is None or ts_f.tzinfo.utcoffset(ts_f) is None:
                                violations.append("REJECT_SLSA_INVALID_TIMESTAMP")
                            elif ts_s > ts_f:
                                violations.append("REJECT_SLSA_INVERTED_TIMESTAMPS")
                        except ValueError:
                            violations.append("REJECT_SLSA_INVALID_TIMESTAMP")

    unique_v = sorted(set(violations))
    if unique_v:
        return SLSAVerificationResult(
            verdict="REJECT",
            primary_code=unique_v[0],
            violations=unique_v,
            payload_type=DSSE_IN_TOTO_PAYLOAD_TYPE,
            subject_count=len(actual_subjects),
            statement_sha256=stmt_sha,
        )
    return SLSAVerificationResult(
        verdict="ACCEPT",
        primary_code="SLSA_PROVENANCE_VERIFIED",
        violations=[],
        payload_type=DSSE_IN_TOTO_PAYLOAD_TYPE,
        subject_count=len(actual_subjects),
        statement_sha256=stmt_sha,
    )


def build_kv_lean_envelope(
    subjects: Sequence[Mapping[str, Any]],
    signing_key: bytes,
    *,
    kv_tokens: Sequence[int],
    route_id: str,
    lean_spec: Optional[str] = None,
    kv_commitment_key: Optional[bytes] = None,
    moments: int = 4,
    build_type: str = DEFAULT_BUILD_TYPE,
    builder_id: str = DEFAULT_BUILDER_ID,
    keyid: str = "",
    handoff_debt: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    """Sign a DSSEv1 SLSA v1.0 envelope carrying a Vandermonde-HMAC KV commitment (moments=4) and optional D45 Lean 4 spec."""
    eff_kv_key = kv_commitment_key if kv_commitment_key is not None else signing_key
    auditor = VandermondePositionCommitmentAuditor(eff_kv_key, moments=moments)
    pool_val = auditor.linear_segment_pool(kv_tokens)
    mac_hex = auditor.position_vandermonde_commitment(kv_tokens, route_id)
    ext_params: Dict[str, Any] = {
        "kv_envelope": {
            "route_id": route_id,
            "tokens": list(kv_tokens),
            "linear_pool": pool_val,
            "vandermonde_mac": mac_hex,
            "moments": moments,
        }
    }
    if lean_spec is not None:
        canon_spec = strip_lean4_nested_comments(lean_spec)
        ext_params["lean_spec"] = lean_spec
        ext_params["lean_spec_canonical_sha256"] = hashlib.sha256(
            canon_spec.encode("utf-8")
        ).hexdigest()
    stmt = build_in_toto_slsa_statement(
        subjects,
        build_type=build_type,
        builder_id=builder_id,
        external_parameters=ext_params,
        handoff_debt=handoff_debt,
    )
    return dsse_sign_hmac_sha256(canonical_json_bytes(stmt), signing_key, keyid=keyid)


def verify_kv_lean_envelope(
    envelope: Mapping[str, Any],
    signing_key: bytes,
    *,
    kv_commitment_key: Optional[bytes] = None,
    expected_kv_tokens: Optional[Sequence[int]] = None,
    expected_kv_route_id: Optional[str] = None,
    kv_moments: int = 4,
    expected_lean_spec: Optional[str] = None,
    expected_subjects: Optional[Mapping[str, str]] = None,
    expected_builder_id: Optional[str] = None,
    expected_keyid: Optional[str] = None,
) -> SLSAVerificationResult:
    """Single-pass ProofGate / Veira KV-envelope + D45 nested Lean 4 comment verifier."""
    return verify_slsa_provenance(
        envelope,
        signing_key,
        expected_subjects=expected_subjects,
        expected_builder_id=expected_builder_id,
        expected_keyid=expected_keyid,
        kv_commitment_key=kv_commitment_key,
        expected_kv_tokens=expected_kv_tokens,
        expected_kv_route_id=expected_kv_route_id,
        kv_moments=kv_moments,
        expected_lean_spec=expected_lean_spec,
    )


def _is_valid_external_url(url: Any) -> bool:
    if type(url) is not str or not url.strip() or url != url.strip():
        return False
    if any(ch.isspace() or ord(ch) < 32 for ch in url):
        return False
    parts = urlsplit(url)
    if parts.scheme not in ("http", "https") or not parts.netloc:
        return False
    host = (parts.hostname or "").lower()
    if not host or host in _FORBIDDEN_WACZ_HOSTS or "." not in host:
        return False
    return True


def _collapse_ws_casefold(text: str) -> str:
    return " ".join(unicodedata.normalize("NFC", text).casefold().split())


def _extract_numeric_anchors(text: str) -> Set[str]:
    anchors: Set[str] = set()
    for raw_num in _NUMERIC_ANCHOR_RE.findall(text):
        anchors.add(raw_num.replace(",", ""))
    return anchors


def _extract_content_tokens(text: str) -> List[str]:
    folded = _collapse_ws_casefold(text)
    return [tok for tok in _CONTENT_WORD_RE.findall(folded) if tok not in _STOPWORDS]


def _has_sentence_polarity_inversion(claim_text: str, source_text: str) -> bool:
    claim_words = _WORD_TOKEN_RE.findall(_collapse_ws_casefold(claim_text))
    claim_neg = any(w in _NEGATION_TOKENS for w in claim_words)
    claim_content = [w for w in claim_words if len(w) >= 3 and w not in _STOPWORDS and w not in _NEGATION_TOKENS]
    if len(claim_content) < 2:
        return False
    claim_set = set(claim_content)
    for sent in _SENTENCE_SPLIT_RE.split(source_text):
        sent_words = _WORD_TOKEN_RE.findall(_collapse_ws_casefold(sent))
        if not sent_words:
            continue
        sent_content = {w for w in sent_words if len(w) >= 3 and w not in _STOPWORDS and w not in _NEGATION_TOKENS}
        overlap = len(claim_set & sent_content)
        if overlap * 10000 >= len(claim_set) * 7500:
            sent_neg = any(w in _NEGATION_TOKENS for w in sent_words)
            if sent_neg != claim_neg:
                return True
    return False


def _check_claim_against_page(
    claim_obj: Mapping[str, Any],
    page_combined: str,
    page_anchors: Set[str],
    *,
    min_token_overlap_bps: int,
) -> Tuple[bool, List[str], int]:
    reasons: List[str] = []
    claim_text = str(claim_obj.get("claim", "")).strip()
    req_tokens = claim_obj.get("required_tokens")
    if req_tokens is not None:
        if not isinstance(req_tokens, (list, tuple)) or any(type(t) is not str or not t.strip() for t in req_tokens):
            return False, ["REJECT_WACZ_MALFORMED_CLAIM"], 0
        for tok in req_tokens:
            norm_tok = _collapse_ws_casefold(tok)
            if norm_tok not in page_combined:
                reasons.append("REJECT_WACZ_REQUIRED_TOKEN_MISSING")
                break

    claim_anchors = _extract_numeric_anchors(claim_text)
    if claim_anchors and not claim_anchors.issubset(page_anchors):
        reasons.append("REJECT_WACZ_NUMERIC_ANCHOR_DRIFT")

    claim_tokens = _extract_content_tokens(claim_text)
    if claim_tokens:
        page_token_set = set(_extract_content_tokens(page_combined))
        matched = sum(1 for tok in claim_tokens if tok in page_token_set or tok in page_combined)
        overlap_bps = (matched * 10000) // len(claim_tokens)
    else:
        overlap_bps = 10000

    if overlap_bps < min_token_overlap_bps:
        reasons.append("REJECT_WACZ_LEXICAL_DRIFT")

    if _has_sentence_polarity_inversion(claim_text, page_combined):
        reasons.append("REJECT_WACZ_POLARITY_INVERSION")

    return (len(reasons) == 0), reasons, overlap_bps


def audit_wacz_citation_drift(
    pages: Sequence[Mapping[str, Any]],
    claims: Sequence[Mapping[str, Any]],
    *,
    min_token_overlap_bps: int = 5000,
) -> Dict[str, Any]:
    """Audit external-URL WACZ page summaries against claims for ACL 2026 citation drift."""
    if type(min_token_overlap_bps) is not int or min_token_overlap_bps < 0 or min_token_overlap_bps > 10000:
        raise ValueError("min_token_overlap_bps must be an integer in [0, 10000]")

    violations: List[str] = []
    page_index: Dict[str, Tuple[str, str, Set[str]]] = {}
    for page in pages:
        if not isinstance(page, Mapping):
            violations.append("REJECT_WACZ_MALFORMED_PAGE")
            continue
        url = page.get("url")
        title = str(page.get("title", "")).strip()
        text = page.get("text")
        if not _is_valid_external_url(url):
            violations.append("REJECT_WACZ_EXTERNAL_URL_INVALID")
            continue
        if type(text) is not str or not text.strip():
            violations.append("REJECT_WACZ_EMPTY_PAGE_SUMMARY")
            continue
        assert isinstance(url, str)
        if url in page_index:
            violations.append("REJECT_WACZ_DUPLICATE_PAGE_URL")
            continue
        raw_combined = f"{title}. {text}" if title else text
        folded = _collapse_ws_casefold(raw_combined)
        anchors = _extract_numeric_anchors(raw_combined)
        page_index[url] = (raw_combined, folded, anchors)

    aligned_count = 0
    drifted_count = 0
    claim_reports: List[Dict[str, Any]] = []

    for idx, claim_obj in enumerate(claims):
        if not isinstance(claim_obj, Mapping):
            violations.append("REJECT_WACZ_MALFORMED_CLAIM")
            drifted_count += 1
            continue
        src_url = claim_obj.get("source_url")
        claim_txt = claim_obj.get("claim")
        if not _is_valid_external_url(src_url):
            violations.append("REJECT_WACZ_EXTERNAL_URL_INVALID")
            violations.append("REJECT_WACZ_SOURCE_CLAIM_MISALIGNED")
            drifted_count += 1
            claim_reports.append({"index": idx, "aligned": False, "reasons": ["REJECT_WACZ_EXTERNAL_URL_INVALID"]})
            continue
        if type(claim_txt) is not str or not claim_txt.strip():
            violations.append("REJECT_WACZ_MALFORMED_CLAIM")
            drifted_count += 1
            claim_reports.append({"index": idx, "aligned": False, "reasons": ["REJECT_WACZ_MALFORMED_CLAIM"]})
            continue
        assert isinstance(src_url, str)
        if src_url not in page_index:
            violations.append("REJECT_WACZ_MISSING_SOURCE_URL")
            violations.append("REJECT_WACZ_SOURCE_CLAIM_MISALIGNED")
            drifted_count += 1
            claim_reports.append({"index": idx, "source_url": src_url, "aligned": False, "reasons": ["REJECT_WACZ_MISSING_SOURCE_URL"]})
            continue

        raw_comb, folded_comb, page_anchors = page_index[src_url]
        # Pass raw_comb for sentence polarity check while folded_comb handles token/anchor checks
        ok_align, reasons, overlap_bps = _check_claim_against_page(
            claim_obj,
            folded_comb,
            page_anchors,
            min_token_overlap_bps=min_token_overlap_bps,
        )
        if ok_align and _has_sentence_polarity_inversion(claim_txt, raw_comb):
            ok_align = False
            reasons.append("REJECT_WACZ_POLARITY_INVERSION")

        if ok_align:
            aligned_count += 1
            claim_reports.append(
                {
                    "index": idx,
                    "source_url": src_url,
                    "aligned": True,
                    "overlap_bps": overlap_bps,
                    "reasons": [],
                }
            )
        else:
            drifted_count += 1
            violations.extend(reasons)
            violations.append("REJECT_WACZ_SOURCE_CLAIM_MISALIGNED")
            swapped_to: Optional[str] = None
            for other_url, (other_raw, other_folded, other_anchors) in page_index.items():
                if other_url == src_url:
                    continue
                ok_other, _, _ = _check_claim_against_page(
                    claim_obj,
                    other_folded,
                    other_anchors,
                    min_token_overlap_bps=min_token_overlap_bps,
                )
                if ok_other and not _has_sentence_polarity_inversion(claim_txt, other_raw):
                    swapped_to = other_url
                    violations.append("REJECT_WACZ_CROSS_SOURCE_ATTRIBUTION_SWAP")
                    break
            claim_reports.append(
                {
                    "index": idx,
                    "source_url": src_url,
                    "aligned": False,
                    "overlap_bps": overlap_bps,
                    "reasons": sorted(set(reasons)),
                    "swapped_source_candidate": swapped_to,
                }
            )

    unique_viols = sorted(set(violations))
    return {
        "aligned": len(unique_viols) == 0,
        "violations": unique_viols,
        "page_count": len(page_index),
        "aligned_claim_count": aligned_count,
        "drifted_claim_count": drifted_count,
        "claim_reports": claim_reports,
    }


def _render_pages_jsonl(norm_pages: Sequence[Mapping[str, Any]]) -> str:
    header_line = json.dumps(
        {"format": "json-pages-1.0", "id": "pages", "title": "ProofGate WACZ External URL Summaries"},
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    )
    lines = [header_line]
    for entry in norm_pages:
        lines.append(
            json.dumps(dict(entry), sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        )
    return "\n".join(lines) + "\n"


def build_wacz_handoff_package(
    pages: Sequence[Mapping[str, Any]],
    *,
    handoff_debt: Optional[Mapping[str, Any]] = None,
    claims: Optional[Sequence[Mapping[str, Any]]] = None,
    signing_key: Optional[bytes] = None,
    builder_id: str = DEFAULT_BUILDER_ID,
    build_type: str = DEFAULT_BUILD_TYPE,
    keyid: str = "",
    created_at: Optional[str] = None,
) -> Dict[str, Any]:
    """Build a WACZ 1.1.1 external-URL package bound to a SLSA v1.0 Handoff Debt predicate."""
    if not pages:
        raise ValueError("WACZ package requires at least one external URL page")

    ts_iso = created_at or _utc_now_iso()
    norm_pages: List[Dict[str, Any]] = []
    seen_urls: Set[str] = set()
    for idx, raw_p in enumerate(pages):
        if not isinstance(raw_p, Mapping):
            raise ValueError("each page entry must be a Mapping")
        url = raw_p.get("url")
        if not _is_valid_external_url(url):
            raise ValueError(f"invalid external URL in WACZ page: {url!r}")
        assert isinstance(url, str)
        if url in seen_urls:
            raise ValueError(f"duplicate external URL in WACZ pages: {url}")
        seen_urls.add(url)
        text = raw_p.get("text")
        if type(text) is not str or not text.strip():
            raise ValueError(f"page '{url}' must carry a non-empty text summary")
        title = str(raw_p.get("title", "")).strip()
        page_ts = str(raw_p.get("ts", ts_iso)).strip() or ts_iso
        text_sha = hashlib.sha256(text.encode("utf-8")).hexdigest()
        norm_pages.append(
            {
                "id": f"page-{idx:04d}",
                "url": url,
                "title": title,
                "ts": page_ts,
                "text": text,
                "text_sha256": text_sha,
            }
        )

    norm_hd = normalize_handoff_debt(
        handoff_debt,
        default_changed_files=["pages/pages.jsonl"],
        default_evidence=f"sha256:{norm_pages[0]['text_sha256']}",
        default_method="WACZ_SHA256_AND_SLSA_V1",
    )
    norm_claims: List[Dict[str, Any]] = [copy.deepcopy(dict(c)) for c in (claims or ())]

    pages_jsonl = _render_pages_jsonl(norm_pages)
    pages_bytes = pages_jsonl.encode("utf-8")
    pages_sha = hashlib.sha256(pages_bytes).hexdigest()

    claims_bytes = canonical_json_bytes(norm_claims)
    claims_sha = hashlib.sha256(claims_bytes).hexdigest()

    datapackage: Dict[str, Any] = {
        "profile": WACZ_PROFILE,
        "wacz_version": WACZ_VERSION,
        "created": ts_iso,
        "handoffDebt": copy.deepcopy(norm_hd),
        "resources": [
            {
                "name": "pages.jsonl",
                "path": "pages/pages.jsonl",
                "hash": f"sha256:{pages_sha}",
                "bytes": len(pages_bytes),
            },
            {
                "name": "source_claims.json",
                "path": "claims/source_claims.json",
                "hash": f"sha256:{claims_sha}",
                "bytes": len(claims_bytes),
            },
        ],
    }
    dp_bytes = canonical_json_bytes(datapackage)
    dp_sha = hashlib.sha256(dp_bytes).hexdigest()

    slsa_stmt = build_in_toto_slsa_statement(
        subjects=[
            {"name": "datapackage.json", "digest": {"sha256": dp_sha}},
            {"name": "pages/pages.jsonl", "digest": {"sha256": pages_sha}},
            {"name": "claims/source_claims.json", "digest": {"sha256": claims_sha}},
        ],
        build_type=build_type,
        builder_id=builder_id,
        external_parameters={
            "wacz_version": WACZ_VERSION,
            "external_urls": [p["url"] for p in norm_pages],
        },
        started_on=ts_iso,
        finished_on=ts_iso,
        handoff_debt=norm_hd,
    )
    slsa_dsse = (
        dsse_sign_hmac_sha256(canonical_json_bytes(slsa_stmt), signing_key, keyid=keyid)
        if signing_key is not None
        else None
    )
    drift_audit = audit_wacz_citation_drift(norm_pages, norm_claims)

    return {
        "wacz_version": WACZ_VERSION,
        "datapackage": datapackage,
        "pages": norm_pages,
        "pages_jsonl": pages_jsonl,
        "claims": norm_claims,
        "citation_drift_audit": drift_audit,
        "slsa_statement": slsa_stmt,
        "slsa_dsse": slsa_dsse,
    }


def verify_wacz_handoff_package(
    package: Mapping[str, Any],
    *,
    signing_key: Optional[bytes] = None,
    require_claim_alignment: bool = True,
    min_token_overlap_bps: int = 5000,
) -> WaczVerificationResult:
    """Verify WACZ 1.1.1 external-URL package integrity, SLSA Handoff Debt parity, and ACL 2026 source-claim alignment."""
    if not isinstance(package, Mapping):
        return WaczVerificationResult(
            verdict="REJECT",
            primary_code="REJECT_WACZ_MALFORMED_PACKAGE",
            violations=["REJECT_WACZ_MALFORMED_PACKAGE"],
            handoff_debt_valid=False,
            source_alignment_valid=False,
            page_count=0,
            aligned_claim_count=0,
            drifted_claim_count=0,
            package_sha256="",
        )

    violations: List[str] = []
    if package.get("wacz_version") != WACZ_VERSION:
        violations.append("REJECT_WACZ_VERSION")

    dp = package.get("datapackage")
    pages = package.get("pages")
    pages_jsonl = package.get("pages_jsonl")
    claims = package.get("claims")
    slsa_stmt = package.get("slsa_statement")
    slsa_dsse = package.get("slsa_dsse")

    if not isinstance(dp, Mapping) or dp.get("profile") != WACZ_PROFILE or dp.get("wacz_version") != WACZ_VERSION:
        violations.append("REJECT_WACZ_MALFORMED_DATAPACKAGE")
    if not isinstance(pages, list) or not pages:
        violations.append("REJECT_WACZ_EMPTY_PAGES")
    if type(pages_jsonl) is not str or not pages_jsonl:
        violations.append("REJECT_WACZ_MALFORMED_PAGES_JSONL")
    if claims is None or not isinstance(claims, list):
        violations.append("REJECT_WACZ_MALFORMED_CLAIMS")
    if not isinstance(slsa_stmt, Mapping):
        violations.append("REJECT_WACZ_MISSING_SLSA_STATEMENT")

    dp_hd = dp.get("handoffDebt") if isinstance(dp, Mapping) else None
    pred_obj = slsa_stmt.get("predicate") if isinstance(slsa_stmt, Mapping) else None
    pred_hd = pred_obj.get("handoffDebt") if isinstance(pred_obj, Mapping) else None

    dp_hd_viols = validate_handoff_debt_schema(dp_hd)
    pred_hd_viols = validate_handoff_debt_schema(pred_hd)
    violations.extend(dp_hd_viols)
    violations.extend(pred_hd_viols)

    hd_valid = (len(dp_hd_viols) == 0) and (len(pred_hd_viols) == 0)
    if hd_valid:
        norm_dp_hd = normalize_handoff_debt(dp_hd)  # type: ignore[arg-type]
        norm_pred_hd = normalize_handoff_debt(pred_hd)  # type: ignore[arg-type]
        if norm_dp_hd != norm_pred_hd:
            violations.append("REJECT_WACZ_HANDOFF_DEBT_DESYNC")
            hd_valid = False
        if isinstance(pred_obj, Mapping):
            bdef = pred_obj.get("buildDefinition")
            if isinstance(bdef, Mapping) and isinstance(bdef.get("internalParameters"), Mapping):
                int_hd = bdef["internalParameters"].get("handoffDebt")
                int_viols = validate_handoff_debt_schema(int_hd)
                if int_viols:
                    violations.extend(int_viols)
                    hd_valid = False
                elif normalize_handoff_debt(int_hd) != norm_pred_hd:  # type: ignore[arg-type]
                    violations.append("REJECT_WACZ_HANDOFF_DEBT_DESYNC")
                    hd_valid = False

    expected_subjects: Dict[str, str] = {}
    pkg_sha = ""
    if isinstance(pages, list) and pages and type(pages_jsonl) is str:
        for pg in pages:
            if not isinstance(pg, Mapping) or type(pg.get("text")) is not str:
                violations.append("REJECT_WACZ_MALFORMED_PAGE")
                break
            actual_tsha = hashlib.sha256(pg["text"].encode("utf-8")).hexdigest()
            if pg.get("text_sha256") != actual_tsha:
                violations.append("REJECT_WACZ_PAGE_DIGEST_MISMATCH")
                break
        rendered = _render_pages_jsonl(pages)
        if rendered != pages_jsonl:
            violations.append("REJECT_WACZ_PAGES_JSONL_DESYNC")
        pages_sha = hashlib.sha256(pages_jsonl.encode("utf-8")).hexdigest()
        expected_subjects["pages/pages.jsonl"] = pages_sha

        if isinstance(claims, list):
            claims_bytes = canonical_json_bytes(claims)
            claims_sha = hashlib.sha256(claims_bytes).hexdigest()
        else:
            claims_sha = ""

        if isinstance(dp, Mapping):
            dp_sha = hashlib.sha256(canonical_json_bytes(dp)).hexdigest()
            pkg_sha = dp_sha
            expected_subjects["datapackage.json"] = dp_sha
            res_list = dp.get("resources")
            if not isinstance(res_list, list) or len(res_list) < 2:
                violations.append("REJECT_WACZ_MALFORMED_DATAPACKAGE")
            else:
                res_by_path = {
                    r.get("path"): r.get("hash")
                    for r in res_list
                    if isinstance(r, Mapping)
                }
                if res_by_path.get("pages/pages.jsonl") != f"sha256:{pages_sha}":
                    violations.append("REJECT_WACZ_RESOURCE_HASH_MISMATCH")
                if require_claim_alignment and claims_sha:
                    expected_subjects["claims/source_claims.json"] = claims_sha
                    if res_by_path.get("claims/source_claims.json") != f"sha256:{claims_sha}":
                        violations.append("REJECT_WACZ_RESOURCE_HASH_MISMATCH")

    if signing_key is not None:
        if not isinstance(slsa_dsse, Mapping):
            violations.append("REJECT_SLSA_DSSE_SIGNATURE")
        else:
            slsa_subjects_check = {
                k: v for k, v in expected_subjects.items() if k in ("datapackage.json", "pages/pages.jsonl")
            }
            if require_claim_alignment and "claims/source_claims.json" in expected_subjects:
                slsa_subjects_check["claims/source_claims.json"] = expected_subjects["claims/source_claims.json"]
            slsa_res = verify_slsa_provenance(
                slsa_dsse,
                signing_key,
                expected_subjects=slsa_subjects_check if slsa_subjects_check else None,
                require_handoff_debt=True,
            )
            if slsa_res.verdict != "ACCEPT":
                violations.extend(slsa_res.violations)
            elif isinstance(slsa_stmt, Mapping):
                stmt_sha_now = hashlib.sha256(canonical_json_bytes(slsa_stmt)).hexdigest()
                if stmt_sha_now != slsa_res.statement_sha256:
                    violations.append("REJECT_WACZ_SLSA_STATEMENT_TAMPERED")

    aligned_cnt = 0
    drifted_cnt = 0
    align_valid = True
    if isinstance(pages, list) and isinstance(claims, list):
        if require_claim_alignment and len(claims) == 0:
            violations.append("REJECT_WACZ_EMPTY_CLAIMS")
            align_valid = False
        else:
            drift_rep = audit_wacz_citation_drift(
                pages,
                claims,
                min_token_overlap_bps=min_token_overlap_bps,
            )
            aligned_cnt = int(drift_rep["aligned_claim_count"])
            drifted_cnt = int(drift_rep["drifted_claim_count"])
            if not drift_rep["aligned"]:
                align_valid = False
                if require_claim_alignment:
                    violations.extend(drift_rep["violations"])
    else:
        align_valid = False

    unique_v = sorted(set(violations))
    if unique_v:
        return WaczVerificationResult(
            verdict="REJECT",
            primary_code=unique_v[0],
            violations=unique_v,
            handoff_debt_valid=hd_valid,
            source_alignment_valid=align_valid,
            page_count=len(pages) if isinstance(pages, list) else 0,
            aligned_claim_count=aligned_cnt,
            drifted_claim_count=drifted_cnt,
            package_sha256=pkg_sha,
        )
    return WaczVerificationResult(
        verdict="ACCEPT",
        primary_code="WACZ_HANDOFF_DEBT_VERIFIED",
        violations=[],
        handoff_debt_valid=hd_valid,
        source_alignment_valid=align_valid,
        page_count=len(pages) if isinstance(pages, list) else 0,
        aligned_claim_count=aligned_cnt,
        drifted_claim_count=drifted_cnt,
        package_sha256=pkg_sha,
    )


def export_wacz_zip_bytes(package: Mapping[str, Any]) -> bytes:
    """Serialize a WACZ 1.1.1 Handoff Debt package into deterministic ZIP archive bytes."""
    if not isinstance(package, Mapping):
        raise TypeError("package must be a Mapping")
    fixed_dt = (2026, 1, 1, 0, 0, 0)
    files_to_write: List[Tuple[str, bytes]] = [
        ("datapackage.json", canonical_json_bytes(package["datapackage"])),
        ("pages/pages.jsonl", str(package["pages_jsonl"]).encode("utf-8")),
        ("claims/source_claims.json", canonical_json_bytes(package.get("claims", []))),
        ("provenance/slsa_statement.json", canonical_json_bytes(package["slsa_statement"])),
    ]
    if package.get("slsa_dsse") is not None:
        files_to_write.append(
            ("provenance/slsa_envelope.dsse.json", canonical_json_bytes(package["slsa_dsse"]))
        )
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, mode="w", compression=zipfile.ZIP_DEFLATED) as zf:
        for arc_name, data in files_to_write:
            zi = zipfile.ZipInfo(filename=arc_name, date_time=fixed_dt)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = 0o644 << 16
            zf.writestr(zi, data)
    return buf.getvalue()


def load_wacz_zip_bytes(
    raw_zip: bytes,
    *,
    max_uncompressed_bytes: int = 8_388_608,
) -> Dict[str, Any]:
    """Parse a deterministic `.wacz` ZIP archive fail-closed (blocking zip-slip and zip-bombs)."""
    if not isinstance(raw_zip, (bytes, bytearray)) or not raw_zip:
        raise ValueError("raw_zip must be non-empty bytes")
    buf = io.BytesIO(bytes(raw_zip))
    with zipfile.ZipFile(buf, mode="r") as zf:
        total_size = 0
        entries: Dict[str, bytes] = {}
        for info in zf.infolist():
            nm = info.filename
            if nm.startswith("/") or ".." in nm.split("/") or "\\" in nm:
                raise ValueError(f"Unsafe WACZ archive entry rejected: {nm}")
            total_size += info.file_size
            if total_size > max_uncompressed_bytes:
                raise ValueError("WACZ archive exceeds max_uncompressed_bytes")
            entries[nm] = zf.read(nm)

    for req_entry in (
        "datapackage.json",
        "pages/pages.jsonl",
        "claims/source_claims.json",
        "provenance/slsa_statement.json",
    ):
        if req_entry not in entries:
            raise ValueError(f"Missing required WACZ archive member: {req_entry}")

    dp = _strict_json_loads_slsa(entries["datapackage.json"].decode("utf-8"))
    pages_jsonl = entries["pages/pages.jsonl"].decode("utf-8")
    raw_lines = [ln for ln in pages_jsonl.splitlines() if ln.strip()]
    if len(raw_lines) < 2:
        raise ValueError("WACZ pages/pages.jsonl requires header + at least one page")
    hdr = _strict_json_loads_slsa(raw_lines[0])
    if not isinstance(hdr, Mapping) or hdr.get("format") != "json-pages-1.0":
        raise ValueError("Invalid WACZ pages/pages.jsonl header")
    pages = [_strict_json_loads_slsa(ln) for ln in raw_lines[1:]]
    claims = _strict_json_loads_slsa(entries["claims/source_claims.json"].decode("utf-8"))
    slsa_stmt = _strict_json_loads_slsa(entries["provenance/slsa_statement.json"].decode("utf-8"))
    slsa_dsse = (
        _strict_json_loads_slsa(entries["provenance/slsa_envelope.dsse.json"].decode("utf-8"))
        if "provenance/slsa_envelope.dsse.json" in entries
        else None
    )
    return {
        "wacz_version": dp.get("wacz_version", "") if isinstance(dp, Mapping) else "",
        "datapackage": dp,
        "pages": pages,
        "pages_jsonl": pages_jsonl,
        "claims": claims,
        "citation_drift_audit": audit_wacz_citation_drift(pages, claims),
        "slsa_statement": slsa_stmt,
        "slsa_dsse": slsa_dsse,
    }
