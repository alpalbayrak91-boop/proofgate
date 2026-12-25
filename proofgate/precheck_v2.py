# SPDX-License-Identifier: MIT
"""ProofGate Pre-Proof v2.1: Independent Replay, Witness Verification & Fail-Closed Core.

Stdlib-only internal integration of the Pre-Proof v2.1 verification engine.
Addresses silent-accept paths found in U204 MVP (precheck_receipt.py v1) and
incorporates U205 SARIF bridge findings (V15-TUR-20261222135601-3F1FDC):
  1. Machine-readable `domain_spec` and `run_manifest` (replaces free-text-only domain).
  2. Canonical JSON serialization and independent `receipt_sha256` verification.
  3. Strict `status <-> exit_code <-> strict_unverifiable` invariant.
  4. Fail-closed empty aggregation (`aggregate_exit_code([]) == 2`) and replay-bound bundle verification
     (unverified NO_COUNTEREXAMPLE / COUNTEREXAMPLE_FOUND never yields BUNDLE_VERIFIED or rc=0,
     even when strict_unverifiable=False; honestly declared UNVERIFIABLE_LOCAL_DATA preserves advisory rc=0).
  5. Status-specific independent witness verifiers (`COUNTEREXAMPLE_FOUND`) and
     bounded independent replay verifiers (`NO_COUNTEREXAMPLE`, `UNVERIFIABLE_LOCAL_DATA`).
  6. Honest `UNVERIFIABLE_LOCAL_DATA` boundary when replay budget is exceeded,
     local snapshot is missing/truncated, or claim/runner is unregistered.
  7. One-way mapping to U205 `evidence_level` model (cannot produce `QED_ACCEPT`
     or `KERNEL_BOUND_VERIFIED` / `SIGNED_KERNEL_BOUND_VERIFIED`).
  8. ProofGate-compatible SARIF 2.1.0 export (`PG-PRE-000/001/002`, `locations`,
     `partialFingerprints`, `kural3_zero_chr36`) + independent SARIF round-trip verifier.

Zero `assert` statements are used in runtime checks (`python3 -O -IB` safe).
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import argparse
import hashlib
import json
import os
import re
import stat
from dataclasses import asdict, dataclass
from enum import Enum
from itertools import combinations
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

SCHEMA_VERSION_V2 = "proofgate.precheck.v2"
DEFAULT_ERDOS11_REPLAY_BUDGET = 250_000
DEFAULT_ERDOS787_MAX_SET_SIZE = 16
DEFAULT_MAX_ERDOS11_WITNESS_N = 10_000_000_000

OEIS_ID_RE = re.compile(r"\AA[0-9]{6}\Z")


class PrecheckStatus(str, Enum):
    NO_COUNTEREXAMPLE = "NO_COUNTEREXAMPLE"
    COUNTEREXAMPLE_FOUND = "COUNTEREXAMPLE_FOUND"
    UNVERIFIABLE_LOCAL_DATA = "UNVERIFIABLE_LOCAL_DATA"


class ReplayOutcome(str, Enum):
    VERIFIED = "VERIFIED"
    REJECTED = "REJECTED"
    UNVERIFIABLE_LOCAL_DATA = "UNVERIFIABLE_LOCAL_DATA"


# ProofGate central _RULE_CATALOG aligned entries (zero collision with 319+8 rules)
PRECHECK_RULE_CATALOG: Dict[str, Tuple[str, str, str, str]] = {
    "PRECHECK_NO_COUNTEREXAMPLE": (
        "PG-PRE-000",
        "Pre-proof check found no counterexample",
        "note",
        "Bounded pre-proof computational scan found no counterexample on the declared domain; this is not a formal QED proof.",
    ),
    "PRECHECK_COUNTEREXAMPLE_FOUND": (
        "PG-PRE-001",
        "Pre-proof check found concrete counterexample",
        "error",
        "Pre-proof computational check produced a concrete counterexample witness refuting the candidate claim before Lean proof generation.",
    ),
    "PRECHECK_UNVERIFIABLE_LOCAL_DATA": (
        "PG-PRE-002",
        "Pre-proof check unverifiable on local data snapshot",
        "warning",
        "Claim lies outside the verified local data snapshot or replay bound; advisory warning by default, error under --strict-unverifiable.",
    ),
}

STATUS_TO_VIOLATION_CODE: Dict[PrecheckStatus, str] = {
    PrecheckStatus.NO_COUNTEREXAMPLE: "PRECHECK_NO_COUNTEREXAMPLE",
    PrecheckStatus.COUNTEREXAMPLE_FOUND: "PRECHECK_COUNTEREXAMPLE_FOUND",
    PrecheckStatus.UNVERIFIABLE_LOCAL_DATA: "PRECHECK_UNVERIFIABLE_LOCAL_DATA",
}

ALLOWED_PRECHECK_RULE_IDS = frozenset(v[0] for v in PRECHECK_RULE_CATALOG.values())

# One-way mapping to U205 evidence_level model: pre-proof is strictly disjoint from QED_ACCEPT
PRECHECK_TO_U205_EVIDENCE_LEVEL: Dict[PrecheckStatus, str] = {
    PrecheckStatus.NO_COUNTEREXAMPLE: "PRECHECK_BOUNDED_NO_COUNTEREXAMPLE",
    PrecheckStatus.COUNTEREXAMPLE_FOUND: "PRECHECK_REFUTED_COUNTEREXAMPLE",
    PrecheckStatus.UNVERIFIABLE_LOCAL_DATA: "PRECHECK_UNVERIFIABLE_LOCAL_DATA",
}

FORBIDDEN_PREPROOF_EVIDENCE_LEVELS = frozenset(
    {
        "KERNEL_BOUND_VERIFIED",
        "SIGNED_KERNEL_BOUND_VERIFIED",
        "QED_ACCEPT",
    }
)

FORBIDDEN_PREPROOF_PRIMARY_CODES = frozenset({"QED_ACCEPT"})


def _is_strict_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def is_hex64(value: Any) -> bool:
    if not isinstance(value, str) or len(value) != 64:
        return False
    for ch in value:
        if ch not in "0123456789abcdef":
            return False
    return True


def expected_exit_code_for(status: PrecheckStatus, strict_unverifiable: bool = False) -> int:
    if status == PrecheckStatus.NO_COUNTEREXAMPLE:
        return 0
    if status == PrecheckStatus.COUNTEREXAMPLE_FOUND:
        return 1
    if status == PrecheckStatus.UNVERIFIABLE_LOCAL_DATA:
        return 2 if strict_unverifiable else 0
    raise ValueError(f"Unsupported status: {status!r}")


def _validate_domain_spec(domain_spec: Any, status: PrecheckStatus) -> Dict[str, Any]:
    if not isinstance(domain_spec, dict) or not domain_spec:
        raise ValueError("domain_spec must be a non-empty dict.")
    kind = domain_spec.get("kind")
    if not isinstance(kind, str) or not kind.strip():
        raise ValueError("domain_spec.kind must be a non-empty string.")
    checked_count = domain_spec.get("checked_count")
    if not _is_strict_int(checked_count) or checked_count < 0:
        raise ValueError("domain_spec.checked_count must be a non-negative integer.")
    if status == PrecheckStatus.NO_COUNTEREXAMPLE and checked_count < 1:
        raise ValueError("NO_COUNTEREXAMPLE requires domain_spec.checked_count >= 1 (empty scan rejected).")

    if kind == "odd_integer_range":
        n_min = domain_spec.get("n_min")
        n_max = domain_spec.get("n_max")
        step = domain_spec.get("step")
        if not (_is_strict_int(n_min) and _is_strict_int(n_max) and _is_strict_int(step)):
            raise ValueError("odd_integer_range requires integer n_min, n_max, step.")
        if n_min < 3 or n_min % 2 != 1 or step != 2:
            raise ValueError("odd_integer_range requires odd n_min >= 3 and step == 2.")
        if n_max < n_min:
            raise ValueError("odd_integer_range requires n_max >= n_min (empty/inverted range rejected).")
        expected_count = ((n_max - n_min) // 2) + 1
        if status == PrecheckStatus.NO_COUNTEREXAMPLE and checked_count != expected_count:
            raise ValueError(
                f"NO_COUNTEREXAMPLE odd_integer_range checked_count={checked_count} != expected={expected_count}."
            )
    elif kind == "finite_subset_exhaustive":
        elements = domain_spec.get("elements")
        claimed_max_f = domain_spec.get("claimed_max_f")
        if not isinstance(elements, list) or len(elements) == 0 or not all(_is_strict_int(x) for x in elements):
            raise ValueError("finite_subset_exhaustive requires non-empty integer list elements.")
        if len(set(elements)) != len(elements):
            raise ValueError("finite_subset_exhaustive elements must be distinct.")
        if not _is_strict_int(claimed_max_f) or claimed_max_f < 0:
            raise ValueError("finite_subset_exhaustive requires non-negative integer claimed_max_f.")
        if status == PrecheckStatus.NO_COUNTEREXAMPLE:
            expected_subsets = sum(
                _comb(len(elements), k) for k in range(claimed_max_f + 1, len(elements) + 1)
            )
            if expected_subsets < 1:
                raise ValueError("NO_COUNTEREXAMPLE requires at least 1 candidate subset above claimed_max_f.")
            if checked_count != expected_subsets:
                raise ValueError(
                    f"NO_COUNTEREXAMPLE finite_subset_exhaustive checked_count={checked_count} != expected={expected_subsets}."
                )
    elif kind == "oeis_prefix_lookup":
        a_number = domain_spec.get("a_number")
        expected_prefix = domain_spec.get("expected_prefix")
        if not isinstance(a_number, str) or not OEIS_ID_RE.match(a_number):
            raise ValueError("oeis_prefix_lookup requires valid a_number (Axxxxxx).")
        if not isinstance(expected_prefix, list) or len(expected_prefix) == 0:
            raise ValueError("oeis_prefix_lookup requires non-empty expected_prefix list (empty prefix rejected).")
        if not all(_is_strict_int(x) for x in expected_prefix):
            raise ValueError("oeis_prefix_lookup expected_prefix must contain only strict integers.")
        if status == PrecheckStatus.NO_COUNTEREXAMPLE and checked_count != len(expected_prefix):
            raise ValueError(
                f"NO_COUNTEREXAMPLE oeis_prefix_lookup checked_count={checked_count} != len(expected_prefix)={len(expected_prefix)}."
            )
    return domain_spec


def _comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def _validate_run_manifest(run_manifest: Any) -> Dict[str, Any]:
    if not isinstance(run_manifest, dict) or not run_manifest:
        raise ValueError("run_manifest must be a non-empty dict.")
    for req in ("runner_version", "input_sha256", "strict_unverifiable"):
        if req not in run_manifest:
            raise ValueError(f"run_manifest missing required field: {req}")
    if not isinstance(run_manifest["runner_version"], str) or not run_manifest["runner_version"].strip():
        raise ValueError("run_manifest.runner_version must be a non-empty string.")
    if not is_hex64(run_manifest["input_sha256"]):
        raise ValueError("run_manifest.input_sha256 must be a 64-char lowercase hex string.")
    if not isinstance(run_manifest["strict_unverifiable"], bool):
        raise ValueError("run_manifest.strict_unverifiable must be a strict bool.")
    return run_manifest


@dataclass(frozen=True)
class PrecheckReceiptV2:
    schema_version: str
    claim_id: str
    job_id: str
    runner: str
    status: str
    tested_domain: str
    domain_spec: Dict[str, Any]
    run_manifest: Dict[str, Any]
    data_snapshot: str
    exit_code: int
    stdout_sha256: str
    summary: str
    witness: Optional[Dict[str, Any]]
    qed_accept_allowed: bool
    evidence_level: str
    receipt_sha256: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def compute_receipt_sha256(payload_without_hash: Mapping[str, Any]) -> str:
    core = {k: v for k, v in payload_without_hash.items() if k != "receipt_sha256"}
    return sha256_text(canonical_json(core))


def map_to_u205_evidence_level(receipt: PrecheckReceiptV2 | Mapping[str, Any]) -> Dict[str, Any]:
    """One-way mapping from Pre-Proof receipt to U205 evidence_level model.

    Invariant: NEVER emits `QED_ACCEPT`, `KERNEL_BOUND_VERIFIED`, or
    `SIGNED_KERNEL_BOUND_VERIFIED`.
    """
    rec = receipt.to_dict() if hasattr(receipt, "to_dict") else dict(receipt)
    if rec.get("qed_accept_allowed") is not False:
        raise ValueError("Epistemic violation: pre-proof receipt cannot set qed_accept_allowed != False.")
    raw_status = rec.get("status")
    try:
        st = PrecheckStatus(raw_status)
    except Exception as exc:
        raise ValueError(f"Unsupported pre-proof status for U205 mapping: {raw_status!r}") from exc

    ev_level = PRECHECK_TO_U205_EVIDENCE_LEVEL[st]
    primary_code = STATUS_TO_VIOLATION_CODE[st]
    if ev_level in FORBIDDEN_PREPROOF_EVIDENCE_LEVELS or primary_code in FORBIDDEN_PREPROOF_PRIMARY_CODES:
        raise ValueError("Internal invariant breach: pre-proof mapped to forbidden QED level.")

    return {
        "evidence_level": ev_level,
        "primary_code": primary_code,
        "qed_accept_allowed": False,
        "can_promote_to_qed_accept": False,
        "requires_lean_kernel_for_qed": True,
        "blocks_lean_stage": st == PrecheckStatus.COUNTEREXAMPLE_FOUND,
    }


def _is_squarefree(n: int) -> bool:
    if not _is_strict_int(n) or n <= 0:
        return False
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def verify_witness(
    claim_id: str,
    domain_spec: Mapping[str, Any],
    witness: Any,
    *,
    local_index: Optional[Mapping[str, Sequence[int]]] = None,
    require_local_index: bool = False,
    max_erdos11_witness_n: int = DEFAULT_MAX_ERDOS11_WITNESS_N,
    erdos787_max_set_size: int = DEFAULT_ERDOS787_MAX_SET_SIZE,
) -> Tuple[bool, str]:
    """Independent status-specific verifier for COUNTEREXAMPLE_FOUND witnesses."""
    if not isinstance(witness, dict) or not witness:
        return False, "WITNESS_EMPTY_OR_NON_DICT"

    kind = domain_spec.get("kind")

    if claim_id == "ERDOS-11-SQUAREFREE-PLUS-POW2" and kind == "odd_integer_range":
        odd_n = witness.get("odd_n")
        if not _is_strict_int(odd_n):
            return False, "ERDOS11_WITNESS_NON_INT"
        if odd_n < 3 or odd_n % 2 != 1:
            return False, f"ERDOS11_WITNESS_NOT_ODD_GE3:{odd_n}"
        n_min = domain_spec.get("n_min")
        n_max = domain_spec.get("n_max")
        if _is_strict_int(n_min) and _is_strict_int(n_max):
            if not (n_min <= odd_n <= n_max):
                return False, f"ERDOS11_WITNESS_OUT_OF_DOMAIN:{odd_n}"
        if odd_n > max_erdos11_witness_n:
            return False, f"WITNESS_BUDGET_EXCEEDED:odd_n={odd_n}>{max_erdos11_witness_n}"
        a = 1
        while (1 << a) < odd_n:
            rem = odd_n - (1 << a)
            if _is_squarefree(rem):
                return False, f"ERDOS11_WITNESS_INVALID_DECOMPOSITION:{odd_n}={rem}+2^{a}"
            a += 1
        return True, "ERDOS11_WITNESS_VERIFIED"

    if claim_id == "OM86-ERDOS-787-A13-SYM-F-LE-3" and kind == "finite_subset_exhaustive":
        A = witness.get("A")
        B = witness.get("B")
        size = witness.get("size")
        claimed_max_f = witness.get("claimed_max_f")
        if not (isinstance(A, list) and isinstance(B, list) and _is_strict_int(size) and _is_strict_int(claimed_max_f)):
            return False, "ERDOS787_WITNESS_MALFORMED_TYPES"
        if len(A) > erdos787_max_set_size or len(B) > erdos787_max_set_size:
            return False, f"WITNESS_BUDGET_EXCEEDED:|A|={len(A)},|B|={len(B)}>{erdos787_max_set_size}"
        if not (all(_is_strict_int(x) for x in A) and all(_is_strict_int(x) for x in B)):
            return False, "ERDOS787_WITNESS_NON_INT_ELEMENTS"
        if domain_spec.get("elements") is not None and sorted(A) != sorted(domain_spec["elements"]):
            return False, "ERDOS787_WITNESS_DOMAIN_MISMATCH"
        if domain_spec.get("claimed_max_f") is not None and claimed_max_f != domain_spec["claimed_max_f"]:
            return False, "ERDOS787_WITNESS_CLAIMED_F_MISMATCH"
        if len(set(B)) != len(B):
            return False, "ERDOS787_WITNESS_DUPLICATE_ELEMENTS"
        if size != len(B):
            return False, f"ERDOS787_WITNESS_SIZE_MISMATCH:{size}!={len(B)}"
        if len(B) <= claimed_max_f:
            return False, f"ERDOS787_WITNESS_TOO_SMALL:{len(B)}<={claimed_max_f}"
        A_set = set(A)
        if not set(B).issubset(A_set):
            return False, "ERDOS787_WITNESS_NOT_SUBSET_OF_A"
        for i in range(len(B)):
            for j in range(i + 1, len(B)):
                if (B[i] + B[j]) in A_set:
                    return False, f"ERDOS787_WITNESS_SUM_CONFLICT:{B[i]}+{B[j]}={B[i]+B[j]}_in_A"
        return True, "ERDOS787_WITNESS_VERIFIED"

    a_num_spec = domain_spec.get("a_number")
    if (
        kind == "oeis_prefix_lookup"
        and isinstance(a_num_spec, str)
        and OEIS_ID_RE.match(a_num_spec)
        and claim_id == f"OEIS-REF-{a_num_spec}"
    ):
        a_number = witness.get("a_number")
        expected = witness.get("expected")
        actual = witness.get("actual")
        mismatch_index = witness.get("mismatch_index")
        if not isinstance(a_number, str) or not OEIS_ID_RE.match(a_number):
            return False, "OEIS_WITNESS_INVALID_A_NUMBER"
        if not (isinstance(expected, list) and isinstance(actual, list) and _is_strict_int(mismatch_index)):
            return False, "OEIS_WITNESS_MALFORMED_TYPES"
        if not expected or not actual:
            return False, "OEIS_WITNESS_EMPTY_SEQUENCE"
        if not (all(_is_strict_int(x) for x in expected) and all(_is_strict_int(x) for x in actual)):
            return False, "OEIS_WITNESS_NON_INT_TERMS"
        if mismatch_index < 0 or mismatch_index >= min(len(expected), len(actual)):
            return False, f"OEIS_WITNESS_INDEX_OUT_OF_RANGE:{mismatch_index}"
        if expected[mismatch_index] == actual[mismatch_index]:
            return False, f"OEIS_WITNESS_NO_MISMATCH_AT_INDEX:{mismatch_index}"
        if domain_spec.get("a_number") and a_number != domain_spec["a_number"]:
            return False, "OEIS_WITNESS_A_NUMBER_DOMAIN_MISMATCH"
        if domain_spec.get("expected_prefix") and expected != domain_spec["expected_prefix"]:
            return False, "OEIS_WITNESS_EXPECTED_PREFIX_MISMATCH"
        if local_index is None:
            if require_local_index:
                return False, "OEIS_REPLAY_LOCAL_INDEX_NOT_PROVIDED"
        else:
            if a_number not in local_index:
                return False, "OEIS_WITNESS_ABSENT_FROM_REPLAY_SNAPSHOT"
            live_actual = local_index[a_number]
            if not isinstance(live_actual, (list, tuple)) or not all(_is_strict_int(x) for x in live_actual):
                return False, "OEIS_REPLAY_SNAPSHOT_CORRUPT"
            if mismatch_index >= len(live_actual) or live_actual[mismatch_index] != actual[mismatch_index]:
                return False, "OEIS_WITNESS_SNAPSHOT_TERM_MISMATCH"
        return True, "OEIS_WITNESS_VERIFIED"

    return False, f"UNKNOWN_WITNESS_VERIFIER:{claim_id}"


def build_receipt_v2(
    *,
    claim_id: str,
    job_id: str,
    runner: str,
    status: PrecheckStatus,
    tested_domain: str,
    domain_spec: Dict[str, Any],
    run_manifest: Dict[str, Any],
    data_snapshot: str,
    exit_code: int,
    raw_stdout: Optional[str] = None,
    stdout_sha256: Optional[str] = None,
    summary: str = "",
    witness: Optional[Dict[str, Any]] = None,
    qed_accept_allowed: bool = False,
) -> PrecheckReceiptV2:
    if qed_accept_allowed is not False:
        raise ValueError("Pre-proof receipts can NEVER set qed_accept_allowed != False.")
    if not isinstance(claim_id, str) or not claim_id.strip():
        raise ValueError("claim_id must be a non-empty string.")
    if not isinstance(job_id, str) or not job_id.strip():
        raise ValueError("job_id must be a non-empty string.")
    if not isinstance(runner, str) or not runner.strip():
        raise ValueError("runner must be a non-empty string.")
    if not isinstance(status, PrecheckStatus):
        raise ValueError(f"Unsupported status: {status!r}")
    if not isinstance(tested_domain, str) or not tested_domain.strip():
        raise ValueError("tested_domain must be a non-empty string.")
    if not isinstance(data_snapshot, str) or not data_snapshot.strip():
        raise ValueError("data_snapshot must be a non-empty string.")
    if not _is_strict_int(exit_code):
        raise ValueError("exit_code must be a strict int.")

    _validate_domain_spec(domain_spec, status)
    _validate_run_manifest(run_manifest)

    strict_unv = run_manifest["strict_unverifiable"]
    expected_rc = expected_exit_code_for(status, strict_unverifiable=strict_unv)
    if exit_code != expected_rc:
        raise ValueError(
            f"Status/exit_code invariant violated: status={status.value} strict_unverifiable={strict_unv} "
            f"requires exit_code={expected_rc}, got {exit_code}."
        )

    if status == PrecheckStatus.COUNTEREXAMPLE_FOUND:
        ok, reason = verify_witness(claim_id.strip(), domain_spec, witness)
        if not ok:
            raise ValueError(f"COUNTEREXAMPLE_FOUND witness rejected: {reason}")
    else:
        if witness is not None:
            raise ValueError(f"{status.value} must not carry a counterexample witness.")

    if raw_stdout is not None:
        digest = sha256_text(raw_stdout)
    elif stdout_sha256 is not None:
        if not is_hex64(stdout_sha256):
            raise ValueError("stdout_sha256 must be a 64-char lowercase hex string.")
        digest = stdout_sha256
    else:
        raise ValueError("Either raw_stdout or stdout_sha256 must be provided.")

    ev_level = PRECHECK_TO_U205_EVIDENCE_LEVEL[status]
    core_payload: Dict[str, Any] = {
        "schema_version": SCHEMA_VERSION_V2,
        "claim_id": claim_id.strip(),
        "job_id": job_id.strip(),
        "runner": runner.strip(),
        "status": status.value,
        "tested_domain": tested_domain.strip(),
        "domain_spec": domain_spec,
        "run_manifest": run_manifest,
        "data_snapshot": data_snapshot.strip(),
        "exit_code": exit_code,
        "stdout_sha256": digest,
        "summary": summary.strip(),
        "witness": witness,
        "qed_accept_allowed": False,
        "evidence_level": ev_level,
    }
    receipt_hash = compute_receipt_sha256(core_payload)
    return PrecheckReceiptV2(receipt_sha256=receipt_hash, **core_payload)


def receipt_exit_code(receipt: PrecheckReceiptV2 | Mapping[str, Any], strict_unverifiable: bool = False) -> int:
    rec = receipt.to_dict() if hasattr(receipt, "to_dict") else dict(receipt)
    st = PrecheckStatus(rec["status"])
    return expected_exit_code_for(st, strict_unverifiable=strict_unverifiable)


def aggregate_exit_code(receipts: Sequence[PrecheckReceiptV2 | Mapping[str, Any]], strict_unverifiable: bool = False) -> int:
    """Fail-closed exit code aggregation: empty receipt list returns 2 (never 0)."""
    if not receipts:
        return 2
    codes = [receipt_exit_code(r, strict_unverifiable=strict_unverifiable) for r in receipts]
    if 1 in codes:
        return 1
    if 2 in codes:
        return 2
    return 0


def verify_receipt_structure_and_hash(receipt: PrecheckReceiptV2 | Mapping[str, Any]) -> Tuple[bool, List[str]]:
    """Independent canonical receipt validator (structure, invariants, SHA-256)."""
    errors: List[str] = []
    rec = receipt.to_dict() if hasattr(receipt, "to_dict") else dict(receipt)

    if rec.get("schema_version") != SCHEMA_VERSION_V2:
        errors.append(f"BAD_SCHEMA_VERSION:{rec.get('schema_version')!r}")

    if rec.get("qed_accept_allowed") is not False:
        errors.append("EPISTEMIC_VIOLATION_QED_ACCEPT_ALLOWED")

    ev = rec.get("evidence_level")
    if ev in FORBIDDEN_PREPROOF_EVIDENCE_LEVELS:
        errors.append(f"EPISTEMIC_VIOLATION_FORBIDDEN_EVIDENCE_LEVEL:{ev}")

    raw_status = rec.get("status")
    try:
        st = PrecheckStatus(raw_status)
    except Exception:
        errors.append(f"INVALID_STATUS:{raw_status!r}")
        return False, errors

    if ev != PRECHECK_TO_U205_EVIDENCE_LEVEL[st]:
        errors.append(f"EVIDENCE_LEVEL_MISMATCH:{ev!r}!={PRECHECK_TO_U205_EVIDENCE_LEVEL[st]!r}")

    for field in ("claim_id", "job_id", "runner", "tested_domain", "data_snapshot"):
        val = rec.get(field)
        if not isinstance(val, str) or not val.strip():
            errors.append(f"EMPTY_FIELD:{field}")

    if "summary" not in rec or not isinstance(rec.get("summary"), str):
        errors.append("INVALID_OR_MISSING_SUMMARY")

    if not is_hex64(rec.get("stdout_sha256")):
        errors.append("INVALID_STDOUT_SHA256")

    given_hash = rec.get("receipt_sha256")
    if not is_hex64(given_hash):
        errors.append("INVALID_RECEIPT_SHA256_FORMAT")
    else:
        recomputed = compute_receipt_sha256(rec)
        if recomputed != given_hash:
            errors.append(f"RECEIPT_SHA256_MISMATCH:expected={recomputed[:16]}..got={given_hash[:16]}..")

    try:
        _validate_domain_spec(rec.get("domain_spec"), st)
    except ValueError as exc:
        errors.append(f"INVALID_DOMAIN_SPEC:{exc}")

    try:
        rm = _validate_run_manifest(rec.get("run_manifest"))
        exp_rc = expected_exit_code_for(st, strict_unverifiable=rm["strict_unverifiable"])
        if not _is_strict_int(rec.get("exit_code")) or rec.get("exit_code") != exp_rc:
            errors.append(f"EXIT_CODE_INVARIANT_MISMATCH:expected={exp_rc},got={rec.get('exit_code')!r}")
    except ValueError as exc:
        errors.append(f"INVALID_RUN_MANIFEST:{exc}")

    if st == PrecheckStatus.COUNTEREXAMPLE_FOUND:
        if not isinstance(rec.get("witness"), dict) or not rec.get("witness"):
            errors.append("MISSING_WITNESS_FOR_COUNTEREXAMPLE")
    else:
        if rec.get("witness") is not None:
            errors.append("UNEXPECTED_WITNESS_FOR_NON_COUNTEREXAMPLE")

    return (len(errors) == 0), errors


def replay_and_verify_receipt(
    receipt: PrecheckReceiptV2 | Mapping[str, Any],
    *,
    local_index: Optional[Mapping[str, Sequence[int]]] = None,
    erdos11_replay_budget: int = DEFAULT_ERDOS11_REPLAY_BUDGET,
    erdos787_max_set_size: int = DEFAULT_ERDOS787_MAX_SET_SIZE,
    max_erdos11_witness_n: int = DEFAULT_MAX_ERDOS11_WITNESS_N,
) -> Dict[str, Any]:
    """Independent replay & verification engine for Pre-Proof v2 receipts.

    Returns dict with:
      outcome: VERIFIED | REJECTED | UNVERIFIABLE_LOCAL_DATA
      reasons: list of diagnostic codes
      u205_mapping: one-way U205 evidence_level mapping (when structurally valid)
    """
    ok_struct, struct_errors = verify_receipt_structure_and_hash(receipt)
    if not ok_struct:
        return {
            "outcome": ReplayOutcome.REJECTED.value,
            "reasons": struct_errors,
            "u205_mapping": None,
        }

    rec = receipt.to_dict() if hasattr(receipt, "to_dict") else dict(receipt)
    st = PrecheckStatus(rec["status"])
    domain_spec = rec["domain_spec"]
    kind = domain_spec["kind"]
    claim_id = rec["claim_id"]
    u205_map = map_to_u205_evidence_level(rec)

    # Case 1: COUNTEREXAMPLE_FOUND -> independent witness verification
    if st == PrecheckStatus.COUNTEREXAMPLE_FOUND:
        ok_w, reason_w = verify_witness(
            claim_id,
            domain_spec,
            rec["witness"],
            local_index=local_index,
            require_local_index=True,
            max_erdos11_witness_n=max_erdos11_witness_n,
            erdos787_max_set_size=erdos787_max_set_size,
        )
        if not ok_w:
            if (
                reason_w.startswith("UNKNOWN_WITNESS_VERIFIER:")
                or reason_w == "OEIS_REPLAY_LOCAL_INDEX_NOT_PROVIDED"
                or reason_w.startswith("WITNESS_BUDGET_EXCEEDED:")
            ):
                return {
                    "outcome": ReplayOutcome.UNVERIFIABLE_LOCAL_DATA.value,
                    "reasons": [reason_w],
                    "u205_mapping": u205_map,
                }
            return {
                "outcome": ReplayOutcome.REJECTED.value,
                "reasons": [reason_w],
                "u205_mapping": u205_map,
            }
        return {
            "outcome": ReplayOutcome.VERIFIED.value,
            "reasons": [reason_w],
            "u205_mapping": u205_map,
        }

    # Case 2: Replay by domain kind for NO_COUNTEREXAMPLE / UNVERIFIABLE_LOCAL_DATA
    if kind == "odd_integer_range" and claim_id == "ERDOS-11-SQUAREFREE-PLUS-POW2":
        n_min = domain_spec["n_min"]
        n_max = domain_spec["n_max"]
        expected_count = ((n_max - n_min) // 2) + 1
        if expected_count > erdos11_replay_budget:
            return {
                "outcome": ReplayOutcome.UNVERIFIABLE_LOCAL_DATA.value,
                "reasons": [f"REPLAY_BUDGET_EXCEEDED:count={expected_count}>budget={erdos11_replay_budget}"],
                "u205_mapping": u205_map,
            }
        found_ce: Optional[int] = None
        for n in range(n_min, n_max + 1, 2):
            ok_n = False
            a = 1
            while (1 << a) < n:
                if _is_squarefree(n - (1 << a)):
                    ok_n = True
                    break
                a += 1
            if not ok_n:
                found_ce = n
                break
        if st == PrecheckStatus.NO_COUNTEREXAMPLE:
            if found_ce is not None:
                return {
                    "outcome": ReplayOutcome.REJECTED.value,
                    "reasons": [f"REPLAY_MISMATCH_COUNTEREXAMPLE_EXISTS:odd_n={found_ce}"],
                    "u205_mapping": u205_map,
                }
            return {
                "outcome": ReplayOutcome.VERIFIED.value,
                "reasons": [f"REPLAY_ERDOS11_OK:checked={expected_count}"],
                "u205_mapping": u205_map,
            }
        return {
            "outcome": ReplayOutcome.UNVERIFIABLE_LOCAL_DATA.value,
            "reasons": ["DECLARED_UNVERIFIABLE_LOCAL_DATA"],
            "u205_mapping": u205_map,
        }

    if kind == "finite_subset_exhaustive" and claim_id == "OM86-ERDOS-787-A13-SYM-F-LE-3":
        elements = domain_spec["elements"]
        claimed_max_f = domain_spec["claimed_max_f"]
        if len(elements) > erdos787_max_set_size:
            return {
                "outcome": ReplayOutcome.UNVERIFIABLE_LOCAL_DATA.value,
                "reasons": [f"REPLAY_BUDGET_EXCEEDED:|A|={len(elements)}>{erdos787_max_set_size}"],
                "u205_mapping": u205_map,
            }
        A_set = set(elements)
        found_witness: Optional[List[int]] = None
        for k in range(len(elements), claimed_max_f, -1):
            for B in combinations(elements, k):
                conflict = False
                for i in range(k):
                    for j in range(i + 1, k):
                        if (B[i] + B[j]) in A_set:
                            conflict = True
                            break
                    if conflict:
                        break
                if not conflict:
                    found_witness = list(B)
                    break
            if found_witness is not None:
                break
        if st == PrecheckStatus.NO_COUNTEREXAMPLE:
            if found_witness is not None:
                return {
                    "outcome": ReplayOutcome.REJECTED.value,
                    "reasons": [f"REPLAY_MISMATCH_COUNTEREXAMPLE_EXISTS:B={found_witness}"],
                    "u205_mapping": u205_map,
                }
            return {
                "outcome": ReplayOutcome.VERIFIED.value,
                "reasons": ["REPLAY_ERDOS787_NO_COUNTEREXAMPLE_OK"],
                "u205_mapping": u205_map,
            }
        return {
            "outcome": ReplayOutcome.UNVERIFIABLE_LOCAL_DATA.value,
            "reasons": ["DECLARED_UNVERIFIABLE_LOCAL_DATA"],
            "u205_mapping": u205_map,
        }

    a_num_spec = domain_spec.get("a_number")
    if (
        kind == "oeis_prefix_lookup"
        and isinstance(a_num_spec, str)
        and OEIS_ID_RE.match(a_num_spec)
        and claim_id == f"OEIS-REF-{a_num_spec}"
    ):
        if local_index is None:
            return {
                "outcome": ReplayOutcome.UNVERIFIABLE_LOCAL_DATA.value,
                "reasons": ["OEIS_REPLAY_LOCAL_INDEX_NOT_PROVIDED"],
                "u205_mapping": u205_map,
            }
        a_number = domain_spec["a_number"]
        expected_prefix = domain_spec["expected_prefix"]
        if a_number not in local_index:
            if st == PrecheckStatus.UNVERIFIABLE_LOCAL_DATA:
                return {
                    "outcome": ReplayOutcome.VERIFIED.value,
                    "reasons": [f"REPLAY_OEIS_ABSENT_CONFIRMED:{a_number}"],
                    "u205_mapping": u205_map,
                }
            return {
                "outcome": ReplayOutcome.REJECTED.value,
                "reasons": [f"REPLAY_OEIS_FAKE_MATCH_ABSENT:{a_number}"],
                "u205_mapping": u205_map,
            }
        actual = local_index[a_number]
        if not isinstance(actual, (list, tuple)) or not all(_is_strict_int(x) for x in actual):
            if st == PrecheckStatus.UNVERIFIABLE_LOCAL_DATA:
                return {
                    "outcome": ReplayOutcome.VERIFIED.value,
                    "reasons": [f"REPLAY_OEIS_CORRUPT_ENTRY_UNVERIFIABLE:{a_number}"],
                    "u205_mapping": u205_map,
                }
            return {
                "outcome": ReplayOutcome.REJECTED.value,
                "reasons": [f"REPLAY_OEIS_CORRUPT_ENTRY_CLAIMED_{st.value}"],
                "u205_mapping": u205_map,
            }
        common_len = min(len(actual), len(expected_prefix))
        for idx in range(common_len):
            if actual[idx] != expected_prefix[idx]:
                return {
                    "outcome": ReplayOutcome.REJECTED.value,
                    "reasons": [f"REPLAY_OEIS_MISMATCH_FOUND_AT:{idx}"],
                    "u205_mapping": u205_map,
                }
        if len(actual) < len(expected_prefix):
            if st == PrecheckStatus.UNVERIFIABLE_LOCAL_DATA:
                return {
                    "outcome": ReplayOutcome.VERIFIED.value,
                    "reasons": [f"REPLAY_OEIS_TRUNCATED_CONFIRMED:actual={len(actual)}<expected={len(expected_prefix)}"],
                    "u205_mapping": u205_map,
                }
            return {
                "outcome": ReplayOutcome.REJECTED.value,
                "reasons": [f"REPLAY_OEIS_TRUNCATED_CANNOT_BE_{st.value}"],
                "u205_mapping": u205_map,
            }
        if st == PrecheckStatus.NO_COUNTEREXAMPLE:
            return {
                "outcome": ReplayOutcome.VERIFIED.value,
                "reasons": [f"REPLAY_OEIS_PREFIX_MATCH_OK:{a_number}:len={len(expected_prefix)}"],
                "u205_mapping": u205_map,
            }
        return {
            "outcome": ReplayOutcome.REJECTED.value,
            "reasons": [f"REPLAY_OEIS_MATCHED_BUT_CLAIMED_{st.value}"],
            "u205_mapping": u205_map,
        }

    # Unknown claim/runner -> fail honest: UNVERIFIABLE_LOCAL_DATA (never silently verified)
    return {
        "outcome": ReplayOutcome.UNVERIFIABLE_LOCAL_DATA.value,
        "reasons": [f"UNKNOWN_CLAIM_VERIFIER:{claim_id}:{kind}"],
        "u205_mapping": u205_map,
    }


def verify_receipt_bundle(
    receipts: Sequence[PrecheckReceiptV2 | Mapping[str, Any]],
    *,
    local_index: Optional[Mapping[str, Sequence[int]]] = None,
    strict_unverifiable: bool = False,
) -> Dict[str, Any]:
    """Replay-bound fail-closed bundle verifier.

    Rules:
      1. Empty receipt list -> bundle_ok=False, exit_code=2 (EMPTY_RECEIPT_LIST).
      2. Any replay REJECTED -> bundle_ok=False, exit_code=2 (RECEIPT_VERIFICATION_REJECTED).
      3. Any receipt claiming NO_COUNTEREXAMPLE or COUNTEREXAMPLE_FOUND whose replay
         returned UNVERIFIABLE_LOCAL_DATA (e.g. REPLAY_BUDGET_EXCEEDED or
         UNKNOWN_CLAIM_VERIFIER) -> bundle_ok=False, exit_code=2 (REPLAY_UNVERIFIED_CLAIM),
         EVEN when strict_unverifiable=False (prevents fail-open BUNDLE_VERIFIED/0).
      4. Receipts honestly declaring UNVERIFIABLE_LOCAL_DATA:
         - If replay confirmed VERIFIED (e.g. REF-03 absent OEIS): bundle_ok=True,
           reason=BUNDLE_VERIFIED, exit_code=0 (advisory) or 2 (strict).
         - If replay itself was UNVERIFIABLE_LOCAL_DATA (e.g. no local_index):
           strict -> bundle_ok=False, exit_code=2 (REPLAY_UNVERIFIABLE_STRICT);
           advisory -> bundle_ok=True, exit_code=0 (or 1 on verified CE),
           reason=BUNDLE_ADVISORY_UNVERIFIABLE (distinct from BUNDLE_VERIFIED).
    """
    if not receipts:
        return {
            "bundle_ok": False,
            "exit_code": 2,
            "reason": "EMPTY_RECEIPT_LIST",
            "per_receipt": [],
        }

    per_receipt = [replay_and_verify_receipt(r, local_index=local_index) for r in receipts]
    any_rejected = any(x["outcome"] == ReplayOutcome.REJECTED.value for x in per_receipt)
    if any_rejected:
        return {
            "bundle_ok": False,
            "exit_code": 2,
            "reason": "RECEIPT_VERIFICATION_REJECTED",
            "per_receipt": per_receipt,
        }

    # Fail-closed gate: any claimed NO_COUNTEREXAMPLE or COUNTEREXAMPLE_FOUND
    # that could NOT be verified by replay can NEVER produce BUNDLE_VERIFIED or rc=0.
    unverified_claim_indices: List[int] = []
    any_unv_replay_declared_unv = False
    for idx, (r_obj, rep) in enumerate(zip(receipts, per_receipt)):
        rec = r_obj.to_dict() if hasattr(r_obj, "to_dict") else dict(r_obj)
        declared_status = rec.get("status")
        if rep["outcome"] != ReplayOutcome.VERIFIED.value:
            if declared_status != PrecheckStatus.UNVERIFIABLE_LOCAL_DATA.value:
                unverified_claim_indices.append(idx)
            else:
                any_unv_replay_declared_unv = True

    if unverified_claim_indices:
        return {
            "bundle_ok": False,
            "exit_code": 2,
            "reason": "REPLAY_UNVERIFIED_CLAIM",
            "unverified_claim_indices": unverified_claim_indices,
            "per_receipt": per_receipt,
        }

    if any_unv_replay_declared_unv:
        if strict_unverifiable:
            return {
                "bundle_ok": False,
                "exit_code": 2,
                "reason": "REPLAY_UNVERIFIABLE_STRICT",
                "per_receipt": per_receipt,
            }
        rc = aggregate_exit_code(receipts, strict_unverifiable=False)
        return {
            "bundle_ok": True,
            "exit_code": rc,
            "reason": "BUNDLE_ADVISORY_UNVERIFIABLE",
            "per_receipt": per_receipt,
        }

    rc = aggregate_exit_code(receipts, strict_unverifiable=strict_unverifiable)
    return {
        "bundle_ok": True,
        "exit_code": rc,
        "reason": "BUNDLE_VERIFIED",
        "per_receipt": per_receipt,
    }


# ---------------------------------------------------------------------------
# Hardened Reference Runners (3 U202/U204/U205 Erdős/OEIS Vectors)
# ---------------------------------------------------------------------------

def run_erdos11_small_odd_check(
    n_max: int = 5001,
    *,
    n_min: int = 3,
    job_id: str = "us5_precheck_v2_erdos11",
    strict_unverifiable: bool = False,
) -> PrecheckReceiptV2:
    if not (_is_strict_int(n_min) and _is_strict_int(n_max)):
        raise ValueError("n_min and n_max must be strict integers.")
    if n_min < 3 or n_min % 2 != 1 or n_max < n_min:
        raise ValueError(f"Invalid odd_integer_range [{n_min}, {n_max}]: must have odd n_min >= 3 and n_max >= n_min.")

    exceptions: List[int] = []
    tested = 0
    for n in range(n_min, n_max + 1, 2):
        tested += 1
        ok = False
        a = 1
        while (1 << a) < n:
            if _is_squarefree(n - (1 << a)):
                ok = True
                break
            a += 1
        if not ok:
            exceptions.append(n)
            break

    input_sha = sha256_text(canonical_json({"claim": "ERDOS-11", "n_min": n_min, "n_max": n_max}))
    manifest = {
        "runner_version": "precheck_v2.1",
        "input_sha256": input_sha,
        "strict_unverifiable": bool(strict_unverifiable),
    }
    domain_spec = {
        "kind": "odd_integer_range",
        "n_min": n_min,
        "n_max": n_max,
        "step": 2,
        "checked_count": tested,
        "full_conjecture_covered": False,
    }

    if exceptions:
        raw = f"COUNTEREXAMPLE odd_n={exceptions[0]} in [{n_min}, {n_max}]"
        return build_receipt_v2(
            claim_id="ERDOS-11-SQUAREFREE-PLUS-POW2",
            job_id=job_id,
            runner="python_sandbox_v2",
            status=PrecheckStatus.COUNTEREXAMPLE_FOUND,
            tested_domain=f"odd {n_min} <= n <= {n_max}",
            domain_spec=domain_spec,
            run_manifest=manifest,
            data_snapshot="none (pure arithmetic)",
            exit_code=1,
            raw_stdout=raw,
            summary=raw,
            witness={"odd_n": exceptions[0]},
        )

    raw = f"NO_COUNTEREXAMPLE tested_odds={tested} range=[{n_min}..{n_max}] exceptions=0"
    return build_receipt_v2(
        claim_id="ERDOS-11-SQUAREFREE-PLUS-POW2",
        job_id=job_id,
        runner="python_sandbox_v2",
        status=PrecheckStatus.NO_COUNTEREXAMPLE,
        tested_domain=f"odd {n_min} <= n <= {n_max} ({tested} odd integers; NOT full conjecture)",
        domain_spec=domain_spec,
        run_manifest=manifest,
        data_snapshot="none (pure arithmetic)",
        exit_code=0,
        raw_stdout=raw,
        summary=f"No counterexample in odd {n_min} <= n <= {n_max} ({tested} checked). Finite precheck only; QED_ACCEPT withheld.",
    )


def run_erdos787_a13_sym_check(
    claimed_max_f: int = 3,
    *,
    elements: Optional[Sequence[int]] = None,
    job_id: str = "us5_precheck_v2_e787_a13sym",
    strict_unverifiable: bool = False,
) -> PrecheckReceiptV2:
    if not _is_strict_int(claimed_max_f) or claimed_max_f < 0:
        raise ValueError("claimed_max_f must be a non-negative integer.")
    A = list(range(-6, 7)) if elements is None else list(elements)
    if not A or not all(_is_strict_int(x) for x in A) or len(set(A)) != len(A):
        raise ValueError("elements must be a non-empty list of distinct integers.")
    A_set = set(A)
    best_witness: Optional[Tuple[int, ...]] = None
    checked_subsets = 0

    for k in range(len(A), claimed_max_f, -1):
        for B in combinations(A, k):
            checked_subsets += 1
            conflict = False
            for i in range(k):
                for j in range(i + 1, k):
                    if (B[i] + B[j]) in A_set:
                        conflict = True
                        break
                if conflict:
                    break
            if not conflict:
                best_witness = B
                break
        if best_witness is not None:
            break

    input_sha = sha256_text(canonical_json({"claim": "ERDOS-787", "A": A, "claimed_max_f": claimed_max_f}))
    manifest = {
        "runner_version": "precheck_v2.1",
        "input_sha256": input_sha,
        "strict_unverifiable": bool(strict_unverifiable),
    }
    domain_spec = {
        "kind": "finite_subset_exhaustive",
        "elements": A,
        "claimed_max_f": claimed_max_f,
        "checked_count": checked_subsets,
        "full_conjecture_covered": False,
    }

    if best_witness is not None:
        raw = f"COUNTEREXAMPLE A_size={len(A)} witness={list(best_witness)} size={len(best_witness)} > claimed_f={claimed_max_f}"
        return build_receipt_v2(
            claim_id="OM86-ERDOS-787-A13-SYM-F-LE-3",
            job_id=job_id,
            runner="python_sandbox_v2",
            status=PrecheckStatus.COUNTEREXAMPLE_FOUND,
            tested_domain=f"exhaustive subsets of A (|A|={len(A)}), claimed_max_f={claimed_max_f}",
            domain_spec=domain_spec,
            run_manifest=manifest,
            data_snapshot="none (exhaustive combinatorics)",
            exit_code=1,
            raw_stdout=raw,
            summary=f"Refuted f(A) <= {claimed_max_f}: valid witness {list(best_witness)} has size {len(best_witness)}.",
            witness={"A": A, "B": list(best_witness), "size": len(best_witness), "claimed_max_f": claimed_max_f},
        )

    raw = f"NO_COUNTEREXAMPLE A_size={len(A)} checked_subsets={checked_subsets} max_size<={claimed_max_f}"
    return build_receipt_v2(
        claim_id="OM86-ERDOS-787-A13-SYM-F-LE-3",
        job_id=job_id,
        runner="python_sandbox_v2",
        status=PrecheckStatus.NO_COUNTEREXAMPLE,
        tested_domain=f"exhaustive subsets of A (|A|={len(A)}), claimed_max_f={claimed_max_f}",
        domain_spec=domain_spec,
        run_manifest=manifest,
        data_snapshot="none (exhaustive combinatorics)",
        exit_code=0,
        raw_stdout=raw,
        summary=f"No subset of size > {claimed_max_f} found in A (checked {checked_subsets} subsets).",
    )


def run_oeis_local_snapshot_check(
    a_number: str,
    local_index: Mapping[str, Any],
    *,
    expected_prefix: Sequence[int],
    snapshot_label: str = "OEIS 2026-01 (392167 series)",
    job_id: str = "us5_precheck_v2_oeis_local",
    strict_unverifiable: bool = False,
) -> PrecheckReceiptV2:
    if not isinstance(a_number, str) or not OEIS_ID_RE.match(a_number):
        raise ValueError(f"Invalid OEIS a_number: {a_number!r}")
    if expected_prefix is None or not isinstance(expected_prefix, (list, tuple)) or len(expected_prefix) == 0:
        raise ValueError("expected_prefix must be a non-empty sequence of integers (empty/None prefix rejected).")
    if not all(_is_strict_int(x) for x in expected_prefix):
        raise ValueError("expected_prefix must contain only strict integers.")

    exp_list = list(expected_prefix)
    input_sha = sha256_text(
        canonical_json({"a_number": a_number, "expected_prefix": exp_list, "snapshot_label": snapshot_label})
    )
    manifest = {
        "runner_version": "precheck_v2.1",
        "input_sha256": input_sha,
        "strict_unverifiable": bool(strict_unverifiable),
    }

    if a_number not in local_index:
        domain_spec = {
            "kind": "oeis_prefix_lookup",
            "a_number": a_number,
            "expected_prefix": exp_list,
            "checked_count": 0,
            "reason": "SERIES_ABSENT_FROM_SNAPSHOT",
        }
        raw = f"UNVERIFIABLE_LOCAL_DATA {a_number} not present in {snapshot_label}"
        return build_receipt_v2(
            claim_id=f"OEIS-REF-{a_number}",
            job_id=job_id,
            runner="oeis_local_v2",
            status=PrecheckStatus.UNVERIFIABLE_LOCAL_DATA,
            tested_domain=f"local index lookup for {a_number} (prefix len {len(exp_list)})",
            domain_spec=domain_spec,
            run_manifest=manifest,
            data_snapshot=snapshot_label,
            exit_code=2 if strict_unverifiable else 0,
            raw_stdout=raw,
            summary=f"{a_number} is absent from {snapshot_label}; marked UNVERIFIABLE_LOCAL_DATA (neither ACCEPT nor REJECT).",
        )

    actual_raw = local_index[a_number]
    if not isinstance(actual_raw, (list, tuple)) or not all(_is_strict_int(x) for x in actual_raw):
        domain_spec = {
            "kind": "oeis_prefix_lookup",
            "a_number": a_number,
            "expected_prefix": exp_list,
            "checked_count": 0,
            "reason": "CORRUPT_LOCAL_SNAPSHOT_ENTRY",
        }
        raw = f"UNVERIFIABLE_LOCAL_DATA {a_number} corrupt non-integer snapshot entry in {snapshot_label}"
        return build_receipt_v2(
            claim_id=f"OEIS-REF-{a_number}",
            job_id=job_id,
            runner="oeis_local_v2",
            status=PrecheckStatus.UNVERIFIABLE_LOCAL_DATA,
            tested_domain=f"local index lookup for {a_number} (corrupt snapshot entry)",
            domain_spec=domain_spec,
            run_manifest=manifest,
            data_snapshot=snapshot_label,
            exit_code=2 if strict_unverifiable else 0,
            raw_stdout=raw,
            summary=f"{a_number} entry in {snapshot_label} is malformed; marked UNVERIFIABLE_LOCAL_DATA.",
        )

    actual = list(actual_raw)
    common_len = min(len(actual), len(exp_list))
    for idx in range(common_len):
        if actual[idx] != exp_list[idx]:
            domain_spec = {
                "kind": "oeis_prefix_lookup",
                "a_number": a_number,
                "expected_prefix": exp_list,
                "checked_count": idx + 1,
            }
            raw = f"COUNTEREXAMPLE {a_number} mismatch_index={idx} expected={exp_list[idx]} actual={actual[idx]}"
            return build_receipt_v2(
                claim_id=f"OEIS-REF-{a_number}",
                job_id=job_id,
                runner="oeis_local_v2",
                status=PrecheckStatus.COUNTEREXAMPLE_FOUND,
                tested_domain=f"prefix length {len(exp_list)} of {a_number} (mismatch at index {idx})",
                domain_spec=domain_spec,
                run_manifest=manifest,
                data_snapshot=snapshot_label,
                exit_code=1,
                raw_stdout=raw,
                summary=f"Prefix mismatch for {a_number} at index {idx}: expected {exp_list[idx]}, actual {actual[idx]}.",
                witness={
                    "a_number": a_number,
                    "expected": exp_list,
                    "actual": actual[: len(exp_list)],
                    "mismatch_index": idx,
                },
            )

    if len(actual) < len(exp_list):
        domain_spec = {
            "kind": "oeis_prefix_lookup",
            "a_number": a_number,
            "expected_prefix": exp_list,
            "checked_count": len(actual),
            "actual_term_count": len(actual),
            "reason": "INSUFFICIENT_ACTUAL_TERMS",
        }
        raw = f"UNVERIFIABLE_LOCAL_DATA {a_number} actual_terms={len(actual)} < expected_prefix={len(exp_list)}"
        return build_receipt_v2(
            claim_id=f"OEIS-REF-{a_number}",
            job_id=job_id,
            runner="oeis_local_v2",
            status=PrecheckStatus.UNVERIFIABLE_LOCAL_DATA,
            tested_domain=f"prefix length {len(exp_list)} of {a_number} (only {len(actual)} terms available)",
            domain_spec=domain_spec,
            run_manifest=manifest,
            data_snapshot=snapshot_label,
            exit_code=2 if strict_unverifiable else 0,
            raw_stdout=raw,
            summary=f"{a_number} has only {len(actual)} local terms (< {len(exp_list)} requested); marked UNVERIFIABLE_LOCAL_DATA.",
        )

    domain_spec = {
        "kind": "oeis_prefix_lookup",
        "a_number": a_number,
        "expected_prefix": exp_list,
        "checked_count": len(exp_list),
    }
    raw = f"NO_COUNTEREXAMPLE {a_number} matched {len(exp_list)} terms in {snapshot_label}"
    return build_receipt_v2(
        claim_id=f"OEIS-REF-{a_number}",
        job_id=job_id,
        runner="oeis_local_v2",
        status=PrecheckStatus.NO_COUNTEREXAMPLE,
        tested_domain=f"prefix length {len(exp_list)} of {a_number} in {snapshot_label}",
        domain_spec=domain_spec,
        run_manifest=manifest,
        data_snapshot=snapshot_label,
        exit_code=0,
        raw_stdout=raw,
        summary=f"{a_number} prefix ({len(exp_list)} terms) matched local snapshot.",
    )


# ---------------------------------------------------------------------------
# ProofGate-Aligned SARIF 2.1.0 Exporter + Independent Round-Trip Verifier
# ---------------------------------------------------------------------------

def _pg33_partial_fingerprint(rule_id: str, claim_id: str, receipt_sha256: str) -> str:
    return sha256_text(f"pg33:v1:{rule_id}:{claim_id}:{receipt_sha256}")[:32]


def to_sarif_210_v2(
    receipts: Sequence[PrecheckReceiptV2 | Mapping[str, Any]],
    *,
    strict_unverifiable: bool = False,
    kural3_zero_chr36: bool = False,
    artifact_uri: str = "precheck_receipt.json",
    tool_version: str = "0.2.1-precheck-v2",
) -> Dict[str, Any]:
    if not receipts:
        raise ValueError("Cannot export SARIF for empty receipt list (fail-closed).")

    rules = []
    for code, (rid, short_desc, default_lvl, full_desc) in PRECHECK_RULE_CATALOG.items():
        rules.append(
            {
                "id": rid,
                "name": code,
                "shortDescription": {"text": short_desc},
                "fullDescription": {"text": full_desc},
                "defaultConfiguration": {"level": default_lvl},
            }
        )

    results = []
    for r in receipts:
        ok, errs = verify_receipt_structure_and_hash(r)
        if not ok:
            raise ValueError(f"Refusing SARIF export for invalid receipt: {errs}")
        rec = r.to_dict() if hasattr(r, "to_dict") else dict(r)
        st = PrecheckStatus(rec["status"])
        code = STATUS_TO_VIOLATION_CODE[st]
        rid, _short, default_lvl, full_desc = PRECHECK_RULE_CATALOG[code]
        level = "error" if (strict_unverifiable and st == PrecheckStatus.UNVERIFIABLE_LOCAL_DATA) else default_lvl
        u205_map = map_to_u205_evidence_level(rec)
        fp = _pg33_partial_fingerprint(rid, rec["claim_id"], rec["receipt_sha256"])
        results.append(
            {
                "ruleId": rid,
                "level": level,
                "message": {"text": rec["summary"] or full_desc},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {
                                "uri": normalize_sarif_artifact_uri_v2(artifact_uri),
                                "uriBaseId": "%SRCROOT%",
                            },
                            "region": {
                                "startLine": 1,
                                "startColumn": 1,
                            },
                        }
                    }
                ],
                "partialFingerprints": {
                    "proofgate/pg33/v1": fp,
                },
                "properties": {
                    "claim_id": rec["claim_id"],
                    "job_id": rec["job_id"],
                    "runner": rec["runner"],
                    "status": rec["status"],
                    "tested_domain": rec["tested_domain"],
                    "domain_spec": rec["domain_spec"],
                    "data_snapshot": rec["data_snapshot"],
                    "stdout_sha256": rec["stdout_sha256"],
                    "receipt_sha256": rec["receipt_sha256"],
                    "qed_accept_allowed": False,
                    "evidence_level": u205_map["evidence_level"],
                    "blocks_lean_stage": (st == PrecheckStatus.COUNTEREXAMPLE_FOUND)
                    or (strict_unverifiable and st == PrecheckStatus.UNVERIFIABLE_LOCAL_DATA),
                    "witness": rec["witness"],
                },
            }
        )

    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate",
                        "version": tool_version,
                        "rules": rules,
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }
    if kural3_zero_chr36:
        sarif_doc["sarif_schema_uri"] = "https://json.schemastore.org/sarif-2.1.0.json"
    else:
        schema_key = chr(36) + "schema"
        sarif_doc[schema_key] = "https://json.schemastore.org/sarif-2.1.0.json"
    return sarif_doc


def verify_sarif_roundtrip(
    sarif_doc: Mapping[str, Any],
    receipts: Sequence[PrecheckReceiptV2 | Mapping[str, Any]],
    *,
    strict_unverifiable: bool = False,
    kural3_zero_chr36: bool = False,
) -> Tuple[bool, List[str]]:
    """Independent SARIF 2.1.0 round-trip verifier against catalog & receipts."""
    errors: List[str] = []
    if not receipts:
        return False, ["EMPTY_RECEIPT_LIST"]
    if not isinstance(sarif_doc, Mapping) or sarif_doc.get("version") != "2.1.0":
        return False, ["INVALID_SARIF_VERSION"]

    if kural3_zero_chr36:
        serialized = json.dumps(sarif_doc, sort_keys=True)
        if serialized.count(chr(36)) > 0:
            errors.append("KURAL3_CHR36_LEAK_DETECTED")
        if "sarif_schema_uri" not in sarif_doc:
            errors.append("KURAL3_MISSING_SARIF_SCHEMA_URI")

    runs = sarif_doc.get("runs")
    if not isinstance(runs, list) or len(runs) != 1:
        return False, errors + ["INVALID_SARIF_RUNS"]

    run0 = runs[0]
    driver = run0.get("tool", {}).get("driver", {})
    driver_rules = driver.get("rules", [])
    declared_rule_ids = {r.get("id") for r in driver_rules if isinstance(r, Mapping)}
    if not ALLOWED_PRECHECK_RULE_IDS.issubset(declared_rule_ids):
        errors.append(f"MISSING_CATALOG_RULES_IN_DRIVER:{sorted(ALLOWED_PRECHECK_RULE_IDS - declared_rule_ids)}")

    results = run0.get("results")
    if not isinstance(results, list) or len(results) != len(receipts):
        errors.append(f"SARIF_RESULT_COUNT_MISMATCH:sarif={len(results) if isinstance(results, list) else -1},receipts={len(receipts)}")
        return False, errors

    for idx, (res, r_obj) in enumerate(zip(results, receipts)):
        rec = r_obj.to_dict() if hasattr(r_obj, "to_dict") else dict(r_obj)
        ok_r, r_errs = verify_receipt_structure_and_hash(rec)
        if not ok_r:
            errors.append(f"RESULT_{idx}_INVALID_RECEIPT:{r_errs}")
            continue

        rid = res.get("ruleId")
        if rid not in ALLOWED_PRECHECK_RULE_IDS:
            errors.append(f"RESULT_{idx}_UNCATALOGUED_RULE_ID:{rid!r}")
        if rid not in declared_rule_ids:
            errors.append(f"RESULT_{idx}_UNDECLARED_DRIVER_RULE_ID:{rid!r}")

        st = PrecheckStatus(rec["status"])
        code = STATUS_TO_VIOLATION_CODE[st]
        exp_rid, _s, default_lvl, _f = PRECHECK_RULE_CATALOG[code]
        exp_lvl = "error" if (strict_unverifiable and st == PrecheckStatus.UNVERIFIABLE_LOCAL_DATA) else default_lvl

        if rid != exp_rid:
            errors.append(f"RESULT_{idx}_RULE_ID_MISMATCH:expected={exp_rid},got={rid!r}")
        if res.get("level") != exp_lvl:
            errors.append(f"RESULT_{idx}_LEVEL_MISMATCH:expected={exp_lvl},got={res.get('level')!r}")

        locs = res.get("locations")
        if not isinstance(locs, list) or not locs:
            errors.append(f"RESULT_{idx}_MISSING_LOCATIONS")
        else:
            art = locs[0].get("physicalLocation", {}).get("artifactLocation", {})
            if art.get("uriBaseId") != "%SRCROOT%":
                errors.append(f"RESULT_{idx}_BAD_URI_BASE_ID:{art.get('uriBaseId')!r}")

        pfp = res.get("partialFingerprints")
        if not isinstance(pfp, Mapping) or "proofgate/pg33/v1" not in pfp:
            errors.append(f"RESULT_{idx}_MISSING_PARTIAL_FINGERPRINT")
        else:
            exp_fp = _pg33_partial_fingerprint(exp_rid, rec["claim_id"], rec["receipt_sha256"])
            if pfp.get("proofgate/pg33/v1") != exp_fp:
                errors.append(f"RESULT_{idx}_PARTIAL_FINGERPRINT_MISMATCH")

        props = res.get("properties")
        if not isinstance(props, Mapping):
            errors.append(f"RESULT_{idx}_MISSING_PROPERTIES")
            continue
        if props.get("qed_accept_allowed") is not False:
            errors.append(f"RESULT_{idx}_EPISTEMIC_VIOLATION_QED_ACCEPT")
        if props.get("evidence_level") in FORBIDDEN_PREPROOF_EVIDENCE_LEVELS:
            errors.append(f"RESULT_{idx}_FORBIDDEN_EVIDENCE_LEVEL:{props.get('evidence_level')!r}")
        if props.get("evidence_level") != PRECHECK_TO_U205_EVIDENCE_LEVEL[st]:
            errors.append(f"RESULT_{idx}_EVIDENCE_LEVEL_MISMATCH")
        if props.get("receipt_sha256") != rec["receipt_sha256"]:
            errors.append(f"RESULT_{idx}_RECEIPT_SHA256_MISMATCH")
        if props.get("claim_id") != rec["claim_id"]:
            errors.append(f"RESULT_{idx}_CLAIM_ID_MISMATCH")

    return (len(errors) == 0), errors


# ---------------------------------------------------------------------------
# Hardened Bounded Bundle & Snapshot Loaders (PR #150 O_NOFOLLOW + 10 MiB)
# ---------------------------------------------------------------------------

MAX_RECEIPT_BUNDLE_BYTES = 10 * 1024 * 1024

try:
    from .precheck_receipt import (
        MAX_OEIS_SNAPSHOT_BYTES,
        load_oeis_snapshot_json,
        parse_expected_prefix,
        validate_oeis_id,
    )
except ImportError:  # pragma: no cover - standalone script execution
    MAX_OEIS_SNAPSHOT_BYTES = MAX_RECEIPT_BUNDLE_BYTES
    load_oeis_snapshot_json = None  # type: ignore[assignment]
    parse_expected_prefix = None  # type: ignore[assignment]
    validate_oeis_id = None  # type: ignore[assignment]


def _reject_duplicate_json_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    obj: Dict[str, Any] = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"Duplicate JSON key in receipt bundle: {k!r}")
        obj[k] = v
    return obj


def _reject_nonfinite_json_constant(val: str) -> Any:
    raise ValueError(f"Non-finite JSON constant not allowed in receipt bundle: {val!r}")


def load_receipt_bundle_json(
    path: Path,
    *,
    max_bytes: int = MAX_RECEIPT_BUNDLE_BYTES,
) -> List[Dict[str, Any]]:
    """Load and strictly validate a Pre-Proof v2.1 receipt bundle JSON file.

    Enforces PR #150 file-opening invariants:
      - O_NOFOLLOW (rejects symlinks)
      - S_ISREG (rejects directories, FIFOs, devices)
      - 10 MiB default size cap (both stat and bounded chunked read)
      - UTF-8 without BOM
      - Strict JSON (rejects duplicate keys and NaN/Infinity constants)
    Accepts either a JSON list of receipt dicts or an object with a `receipts` list.
    """
    if type(max_bytes) is not int or max_bytes <= 0:
        raise ValueError("max_bytes must be a positive integer")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        raise ValueError(f"Cannot open receipt bundle {path}: {exc}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"Receipt bundle must be a regular file: {path}")
        if st.st_size <= 0:
            raise ValueError(f"Receipt bundle file is empty: {path}")
        if st.st_size > max_bytes:
            raise ValueError(
                f"Receipt bundle exceeds maximum size ({st.st_size} > {max_bytes} bytes)"
            )
        chunks: List[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, min(65536, max_bytes - total + 1))
            if not buf:
                break
            total += len(buf)
            if total > max_bytes:
                raise ValueError(f"Receipt bundle exceeds maximum size ({max_bytes} bytes)")
            chunks.append(buf)
        raw_bytes = b"".join(chunks)
    finally:
        os.close(fd)

    if raw_bytes.startswith(bytes([0xEF, 0xBB, 0xBF])):
        raise ValueError("Receipt bundle must be UTF-8 without BOM")
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError(f"Receipt bundle is not valid UTF-8: {exc}") from exc

    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_reject_duplicate_json_keys,
            parse_constant=_reject_nonfinite_json_constant,
        )
    except json.JSONDecodeError as exc:
        raise ValueError(f"Malformed JSON in receipt bundle: {exc}") from exc

    if isinstance(parsed, dict):
        if "receipts" not in parsed or not isinstance(parsed["receipts"], list):
            raise ValueError("Receipt bundle object must contain a 'receipts' list")
        items = parsed["receipts"]
    elif isinstance(parsed, list):
        items = parsed
    else:
        raise ValueError("Receipt bundle root must be a JSON list or an object with 'receipts'")

    out: List[Dict[str, Any]] = []
    for idx, item in enumerate(items):
        if not isinstance(item, dict):
            raise ValueError(f"Receipt bundle entry {idx} must be a JSON object")
        out.append(item)
    return out


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate Pre-Proof v2 Engine (Independent Replay & Fail-Closed)")
    parser.add_argument("--demo", action="store_true", help="Run the 3 U202/U205 reference vectors and replay-verify them.")
    parser.add_argument("--strict-unverifiable", action="store_true", help="Fail-closed (exit 2) on UNVERIFIABLE_LOCAL_DATA.")
    parser.add_argument("--kural3-zero-chr36", action="store_true", help="Emit KURAL-3 zero-chr36 SARIF.")
    parser.add_argument("--sarif-out", type=str, default="", help="Optional path to write SARIF 2.1.0 JSON.")
    args = parser.parse_args(argv)

    if not args.demo:
        parser.print_help()
        return 2

    sample_index = {"A000045": [0, 1, 1, 2, 3, 5, 8, 13]}
    receipts = [
        run_erdos11_small_odd_check(n_max=5001, strict_unverifiable=args.strict_unverifiable),
        run_erdos787_a13_sym_check(claimed_max_f=3, strict_unverifiable=args.strict_unverifiable),
        run_oeis_local_snapshot_check(
            "A403678",
            sample_index,
            expected_prefix=[2, 2, 2, 3, 3, 3, 3, 3, 3, 4],
            strict_unverifiable=args.strict_unverifiable,
        ),
    ]
    bundle = verify_receipt_bundle(receipts, local_index=sample_index, strict_unverifiable=args.strict_unverifiable)
    sarif = to_sarif_210_v2(
        receipts,
        strict_unverifiable=args.strict_unverifiable,
        kural3_zero_chr36=args.kural3_zero_chr36,
    )
    sarif_ok, sarif_errs = verify_sarif_roundtrip(
        sarif,
        receipts,
        strict_unverifiable=args.strict_unverifiable,
        kural3_zero_chr36=args.kural3_zero_chr36,
    )
    if args.sarif_out:
        Path(args.sarif_out).write_text(json.dumps(sarif, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")

    out = {
        "schema_version": SCHEMA_VERSION_V2,
        "bundle_verification": bundle,
        "sarif_roundtrip_ok": sarif_ok,
        "sarif_roundtrip_errors": sarif_errs,
        "receipts": [r.to_dict() for r in receipts],
    }
    print(json.dumps(out, indent=2, ensure_ascii=True))
    if not bundle["bundle_ok"] or not sarif_ok:
        return 2
    return int(bundle["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
