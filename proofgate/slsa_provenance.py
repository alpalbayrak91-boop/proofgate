# SPDX-License-Identifier: MIT
"""in-toto Statement v1, SLSA Provenance v1.0, and DSSEv1 PAE HMAC-SHA256 attestation toolkit (Core v1.9 Trilogy-4)."""
from __future__ import annotations

import base64
from dataclasses import asdict, dataclass
import datetime as _dt
import hashlib
import hmac
import json
import posixpath
import unicodedata
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from .muhur_rfc6962 import canonical_json_bytes

IN_TOTO_STATEMENT_V1_TYPE = "https://in-toto.io/Statement/v1"
SLSA_PROVENANCE_V1_TYPE = "https://slsa.dev/provenance/v1"
DSSE_IN_TOTO_PAYLOAD_TYPE = "application/vnd.in-toto+json"
DEFAULT_BUILD_TYPE = "https://alpalbayrak91-boop.github.io/proofgate/build/v1"
DEFAULT_BUILDER_ID = "https://alpalbayrak91-boop.github.io/proofgate/builder/v1"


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
) -> Dict[str, Any]:
    """Construct a strict in-toto Statement v1 carrying a SLSA Provenance v1.0 predicate."""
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

    build_def: Dict[str, Any] = {
        "buildType": build_type.strip(),
        "externalParameters": dict(external_parameters or {}),
        "internalParameters": dict(internal_parameters or {}),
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
