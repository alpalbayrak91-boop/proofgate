# SPDX-License-Identifier: MIT
"""ProofGate Pre-Proof 3-State Receipt & SARIF 2.1.0 MVP (stdlib-only).

Origin:
  - U202 (`killa_bees/takvim/teslim/U202/hak-6647e7f3-2612221109.md`): finite check vs proof, fast counterexample, offline OEIS snapshot gap.
  - U205 (`killa_bees/takvim/teslim/U205/bag-a0c1d271-2612221326.md`): 3-state Pre-Proof design proposal.
  - U204 (`killa_bees/takvim/teslim/U204/uygulamaya-koy-2612221550.md`): working isolated prototype & tests.

Epistemic boundary:
  - Pre-proof checks NEVER grant QED_ACCEPT (`qed_accept_allowed` is strictly False).
  - NO_COUNTEREXAMPLE requires a non-empty `tested_domain`.
  - COUNTEREXAMPLE_FOUND requires a concrete `witness` and returns exit code 1.
  - UNVERIFIABLE_LOCAL_DATA returns exit code 0 in advisory mode and 2 under `--strict-unverifiable`.
"""

from __future__ import annotations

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
from typing import Any, Dict, List, Optional, Sequence, Tuple


class PrecheckStatus(str, Enum):
    NO_COUNTEREXAMPLE = "NO_COUNTEREXAMPLE"
    COUNTEREXAMPLE_FOUND = "COUNTEREXAMPLE_FOUND"
    UNVERIFIABLE_LOCAL_DATA = "UNVERIFIABLE_LOCAL_DATA"


SARIF_RULES: Dict[PrecheckStatus, Dict[str, str]] = {
    PrecheckStatus.NO_COUNTEREXAMPLE: {
        "id": "PG-PRE-000",
        "name": "PrecheckNoCounterexample",
        "level": "note",
        "shortDescription": "Finite pre-proof check found no counterexample within tested_domain (NOT QED_ACCEPT).",
    },
    PrecheckStatus.COUNTEREXAMPLE_FOUND: {
        "id": "PG-PRE-001",
        "name": "PrecheckCounterexampleFound",
        "level": "error",
        "shortDescription": "Pre-proof check found a concrete counterexample; halt before Lean/DRAT stage.",
    },
    PrecheckStatus.UNVERIFIABLE_LOCAL_DATA: {
        "id": "PG-PRE-002",
        "name": "PrecheckUnverifiableLocalData",
        "level": "warning",
        "shortDescription": "Claim could not be verified against local offline snapshot (SINANAMAZ).",
    },
}


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def is_hex64(value: str) -> bool:
    if not isinstance(value, str) or len(value) != 64:
        return False
    for ch in value:
        if ch not in "0123456789abcdef":
            return False
    return True


@dataclass(frozen=True)
class PrecheckReceipt:
    schema_version: str
    claim_id: str
    job_id: str
    runner: str
    status: str
    tested_domain: str
    data_snapshot: str
    exit_code: int
    stdout_sha256: str
    summary: str
    witness: Optional[Dict[str, Any]]
    qed_accept_allowed: bool
    receipt_sha256: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def build_receipt(
    *,
    claim_id: str,
    job_id: str,
    runner: str,
    status: PrecheckStatus,
    tested_domain: str,
    data_snapshot: str,
    exit_code: int,
    raw_stdout: Optional[str] = None,
    stdout_sha256: Optional[str] = None,
    summary: str = "",
    witness: Optional[Dict[str, Any]] = None,
    qed_accept_allowed: bool = False,
) -> PrecheckReceipt:
    if qed_accept_allowed:
        raise ValueError("Pre-proof receipts can NEVER set qed_accept_allowed=True.")
    if not claim_id or not claim_id.strip():
        raise ValueError("claim_id must be a non-empty string.")
    if not job_id or not job_id.strip():
        raise ValueError("job_id must be a non-empty string.")
    if not runner or not runner.strip():
        raise ValueError("runner must be a non-empty string.")
    if not isinstance(status, PrecheckStatus):
        raise ValueError(f"Unsupported status: {status!r}")
    if status == PrecheckStatus.NO_COUNTEREXAMPLE and (not tested_domain or not tested_domain.strip()):
        raise ValueError("NO_COUNTEREXAMPLE requires a non-empty tested_domain.")
    if status == PrecheckStatus.COUNTEREXAMPLE_FOUND and not witness:
        raise ValueError("COUNTEREXAMPLE_FOUND requires a concrete witness dict.")

    if raw_stdout is not None:
        digest = sha256_text(raw_stdout)
    elif stdout_sha256 is not None:
        if not is_hex64(stdout_sha256):
            raise ValueError("stdout_sha256 must be a 64-char lowercase hex string.")
        digest = stdout_sha256
    else:
        raise ValueError("Either raw_stdout or stdout_sha256 must be provided.")

    core_payload = {
        "schema_version": "proofgate.precheck.v1",
        "claim_id": claim_id.strip(),
        "job_id": job_id.strip(),
        "runner": runner.strip(),
        "status": status.value,
        "tested_domain": tested_domain.strip(),
        "data_snapshot": data_snapshot.strip(),
        "exit_code": int(exit_code),
        "stdout_sha256": digest,
        "summary": summary.strip(),
        "witness": witness,
        "qed_accept_allowed": False,
    }
    canonical = json.dumps(core_payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return PrecheckReceipt(receipt_sha256=sha256_text(canonical), **core_payload)


def receipt_exit_code(receipt: PrecheckReceipt, strict_unverifiable: bool = False) -> int:
    st = PrecheckStatus(receipt.status)
    if st == PrecheckStatus.COUNTEREXAMPLE_FOUND:
        return 1
    if st == PrecheckStatus.UNVERIFIABLE_LOCAL_DATA:
        return 2 if strict_unverifiable else 0
    return 0


def aggregate_exit_code(receipts: Sequence[PrecheckReceipt], strict_unverifiable: bool = False) -> int:
    codes = [receipt_exit_code(r, strict_unverifiable=strict_unverifiable) for r in receipts]
    if 1 in codes:
        return 1
    if 2 in codes:
        return 2
    return 0


def to_sarif_210(
    receipts: Sequence[PrecheckReceipt],
    *,
    strict_unverifiable: bool = False,
    tool_version: str = "0.1.0-precheck-mvp",
) -> Dict[str, Any]:
    rules = []
    for st in (
        PrecheckStatus.NO_COUNTEREXAMPLE,
        PrecheckStatus.COUNTEREXAMPLE_FOUND,
        PrecheckStatus.UNVERIFIABLE_LOCAL_DATA,
    ):
        meta = SARIF_RULES[st]
        rules.append(
            {
                "id": meta["id"],
                "name": meta["name"],
                "shortDescription": {"text": meta["shortDescription"]},
                "defaultConfiguration": {"level": meta["level"]},
            }
        )

    results = []
    for r in receipts:
        st = PrecheckStatus(r.status)
        meta = SARIF_RULES[st]
        level = "error" if (strict_unverifiable and st == PrecheckStatus.UNVERIFIABLE_LOCAL_DATA) else meta["level"]
        results.append(
            {
                "ruleId": meta["id"],
                "level": level,
                "message": {"text": r.summary or meta["shortDescription"]},
                "properties": {
                    "claim_id": r.claim_id,
                    "job_id": r.job_id,
                    "runner": r.runner,
                    "status": r.status,
                    "tested_domain": r.tested_domain,
                    "data_snapshot": r.data_snapshot,
                    "stdout_sha256": r.stdout_sha256,
                    "receipt_sha256": r.receipt_sha256,
                    "qed_accept_allowed": False,
                    "blocks_lean_stage": (st == PrecheckStatus.COUNTEREXAMPLE_FOUND)
                    or (strict_unverifiable and st == PrecheckStatus.UNVERIFIABLE_LOCAL_DATA),
                    "witness": r.witness,
                },
            }
        )

    schema_key = chr(36) + "schema"
    return {
        "version": "2.1.0",
        schema_key: "https://json.schemastore.org/sarif-2.1.0.json",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate Pre-Proof Check",
                        "version": tool_version,
                        "rules": rules,
                    }
                },
                "results": results,
            }
        ],
    }


def _is_squarefree(n: int) -> bool:
    if n <= 0:
        return False
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def run_erdos11_small_odd_check(n_max: int = 5001, job_id: str = "u204_precheck_erdos11") -> PrecheckReceipt:
    exceptions: List[int] = []
    tested = 0
    for n in range(3, n_max + 1, 2):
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

    if exceptions:
        raw = f"COUNTEREXAMPLE odd_n={exceptions[0]} in [3, {n_max}]"
        return build_receipt(
            claim_id="ERDOS-11-SQUAREFREE-PLUS-POW2",
            job_id=job_id,
            runner="python_sandbox",
            status=PrecheckStatus.COUNTEREXAMPLE_FOUND,
            tested_domain=f"odd 3 <= n <= {n_max}",
            data_snapshot="none (pure arithmetic)",
            exit_code=1,
            raw_stdout=raw,
            summary=raw,
            witness={"odd_n": exceptions[0]},
        )

    raw = f"NO_COUNTEREXAMPLE tested_odds={tested} range=[3..{n_max}] exceptions=0"
    return build_receipt(
        claim_id="ERDOS-11-SQUAREFREE-PLUS-POW2",
        job_id=job_id,
        runner="python_sandbox",
        status=PrecheckStatus.NO_COUNTEREXAMPLE,
        tested_domain=f"odd 3 <= n <= {n_max} ({tested} odd integers; NOT full conjecture)",
        data_snapshot="none (pure arithmetic)",
        exit_code=0,
        raw_stdout=raw,
        summary=f"No counterexample in odd 3 <= n <= {n_max} ({tested} checked). Finite precheck only; QED_ACCEPT withheld.",
    )


def run_erdos787_a13_sym_check(claimed_max_f: int = 3, job_id: str = "u204_precheck_e787_a13sym") -> PrecheckReceipt:
    A = list(range(-6, 7))
    A_set = set(A)
    best_witness: Optional[Tuple[int, ...]] = None

    for k in range(len(A), claimed_max_f, -1):
        for B in combinations(A, k):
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

    if best_witness is not None:
        raw = f"COUNTEREXAMPLE A13_sym={{-6..6}} witness={list(best_witness)} size={len(best_witness)} > claimed_f={claimed_max_f}"
        return build_receipt(
            claim_id="OM86-ERDOS-787-A13-SYM-F-LE-3",
            job_id=job_id,
            runner="python_sandbox",
            status=PrecheckStatus.COUNTEREXAMPLE_FOUND,
            tested_domain="exhaustive subsets of A13_sym = {-6..6}, |A|=13",
            data_snapshot="none (exhaustive combinatorics)",
            exit_code=1,
            raw_stdout=raw,
            summary=f"Refuted f(A13_sym) <= {claimed_max_f}: valid witness {list(best_witness)} has size {len(best_witness)}.",
            witness={"A": A, "B": list(best_witness), "size": len(best_witness), "claimed_max_f": claimed_max_f},
        )

    raw = f"NO_COUNTEREXAMPLE A13_sym={{-6..6}} max_size<={claimed_max_f}"
    return build_receipt(
        claim_id="OM86-ERDOS-787-A13-SYM-F-LE-3",
        job_id=job_id,
        runner="python_sandbox",
        status=PrecheckStatus.NO_COUNTEREXAMPLE,
        tested_domain="exhaustive subsets of A13_sym = {-6..6}, |A|=13",
        data_snapshot="none (exhaustive combinatorics)",
        exit_code=0,
        raw_stdout=raw,
        summary=f"No subset of size > {claimed_max_f} found in A13_sym.",
    )


MAX_OEIS_SNAPSHOT_BYTES = 10 * 1024 * 1024
_OEIS_ID_RE = re.compile(r"A[0-9]{6}")
_INT_TOKEN_RE = re.compile(r"-?[0-9]+")


def validate_oeis_id(raw: str) -> str:
    if not isinstance(raw, str):
        raise ValueError("OEIS ID must be a string")
    s = raw.strip()
    if not _OEIS_ID_RE.fullmatch(s):
        raise ValueError(f"Invalid OEIS ID {raw!r}: expected format A###### (e.g. A000045)")
    return s


def parse_expected_prefix(raw: str) -> List[int]:
    if not isinstance(raw, str):
        raise ValueError("expected-prefix must be a non-empty comma-separated integer list")
    s = raw.strip()
    if not s:
        raise ValueError("expected-prefix must be non-empty")
    parts = s.split(",")
    out: List[int] = []
    for idx, part in enumerate(parts):
        tok = part.strip()
        if not tok or not _INT_TOKEN_RE.fullmatch(tok):
            raise ValueError(f"Invalid integer token at position {idx} in expected-prefix: {part!r}")
        out.append(int(tok))
    if not out:
        raise ValueError("expected-prefix must contain at least one integer")
    return out


def _reject_duplicate_json_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    obj: Dict[str, Any] = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"Duplicate JSON key in OEIS snapshot: {k!r}")
        obj[k] = v
    return obj


def _reject_nonfinite_json_constant(val: str) -> Any:
    raise ValueError(f"Non-finite JSON constant not allowed in OEIS snapshot: {val!r}")


def load_oeis_snapshot_json(
    path: Path,
    *,
    max_bytes: int = MAX_OEIS_SNAPSHOT_BYTES,
) -> Dict[str, List[int]]:
    """Load and strictly validate a local OEIS JSON snapshot (no symlinks, size-bounded, strict schema)."""
    if type(max_bytes) is not int or max_bytes <= 0:
        raise ValueError("max_bytes must be a positive integer")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        raise ValueError(f"Cannot open OEIS snapshot {path}: {exc}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"OEIS snapshot must be a regular file: {path}")
        if st.st_size <= 0:
            raise ValueError(f"OEIS snapshot file is empty: {path}")
        if st.st_size > max_bytes:
            raise ValueError(f"OEIS snapshot exceeds maximum size ({st.st_size} > {max_bytes} bytes)")
        chunks: List[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, min(65536, max_bytes - total + 1))
            if not buf:
                break
            total += len(buf)
            if total > max_bytes:
                raise ValueError(f"OEIS snapshot exceeds maximum size ({max_bytes} bytes)")
            chunks.append(buf)
        raw_bytes = b"".join(chunks)
    finally:
        os.close(fd)

    if raw_bytes.startswith(bytes([0xEF, 0xBB, 0xBF])):
        raise ValueError("OEIS snapshot must be UTF-8 without BOM")
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError(f"OEIS snapshot is not valid UTF-8: {exc}") from exc

    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_reject_duplicate_json_keys,
            parse_constant=_reject_nonfinite_json_constant,
        )
    except json.JSONDecodeError as exc:
        raise ValueError(f"Malformed JSON in OEIS snapshot: {exc}") from exc

    if not isinstance(parsed, dict):
        raise ValueError("OEIS snapshot root must be a JSON object mapping A###### IDs to integer lists")

    validated: Dict[str, List[int]] = {}
    for key, val in parsed.items():
        if not isinstance(key, str) or not _OEIS_ID_RE.fullmatch(key):
            raise ValueError(f"Invalid OEIS snapshot key {key!r}: expected format A######")
        if not isinstance(val, list) or len(val) == 0:
            raise ValueError(f"OEIS snapshot entry {key} must be a non-empty list of integers")
        seq: List[int] = []
        for idx, item in enumerate(val):
            if type(item) is not int:
                raise ValueError(f"OEIS snapshot entry {key}[{idx}] must be a strict integer, got {type(item).__name__}")
            seq.append(item)
        validated[key] = seq
    return validated


def run_oeis_local_snapshot_check(
    a_number: str,
    local_index: Dict[str, List[int]],
    snapshot_label: str = "OEIS 2026-01 (392167 series)",
    expected_prefix: Optional[Sequence[int]] = None,
    job_id: str = "u204_precheck_oeis_local",
) -> PrecheckReceipt:
    if a_number not in local_index:
        raw = f"UNVERIFIABLE_LOCAL_DATA {a_number} not present in {snapshot_label}"
        return build_receipt(
            claim_id=f"OEIS-REF-{a_number}",
            job_id=job_id,
            runner="oeis_local",
            status=PrecheckStatus.UNVERIFIABLE_LOCAL_DATA,
            tested_domain=f"local index lookup for {a_number}",
            data_snapshot=snapshot_label,
            exit_code=0,
            raw_stdout=raw,
            summary=f"{a_number} is absent from {snapshot_label}; marked UNVERIFIABLE_LOCAL_DATA (neither ACCEPT nor REJECT).",
        )

    actual = local_index[a_number]
    if expected_prefix is not None:
        exp_list = list(expected_prefix)
        overlap = min(len(actual), len(exp_list))
        for idx in range(overlap):
            if actual[idx] != exp_list[idx]:
                raw = (
                    f"COUNTEREXAMPLE {a_number} index={idx} "
                    f"expected={exp_list[idx]} actual={actual[idx]}"
                )
                return build_receipt(
                    claim_id=f"OEIS-REF-{a_number}",
                    job_id=job_id,
                    runner="oeis_local",
                    status=PrecheckStatus.COUNTEREXAMPLE_FOUND,
                    tested_domain=f"prefix length {len(exp_list)} of {a_number}",
                    data_snapshot=snapshot_label,
                    exit_code=1,
                    raw_stdout=raw,
                    summary=f"Prefix mismatch for {a_number} at index {idx}: expected {exp_list[idx]}, observed {actual[idx]}.",
                    witness={
                        "a_number": a_number,
                        "mismatch_index": idx,
                        "expected_value": exp_list[idx],
                        "actual_value": actual[idx],
                        "expected": exp_list,
                        "actual": actual[: len(exp_list)],
                    },
                )
        if len(actual) < len(exp_list):
            raw = (
                f"UNVERIFIABLE_LOCAL_DATA {a_number} snapshot has {len(actual)} terms < "
                f"expected prefix length {len(exp_list)} in {snapshot_label}"
            )
            return build_receipt(
                claim_id=f"OEIS-REF-{a_number}",
                job_id=job_id,
                runner="oeis_local",
                status=PrecheckStatus.UNVERIFIABLE_LOCAL_DATA,
                tested_domain=f"prefix length {len(exp_list)} of {a_number} (snapshot has {len(actual)} terms)",
                data_snapshot=snapshot_label,
                exit_code=0,
                raw_stdout=raw,
                summary=f"{a_number} matched all {len(actual)} available terms in {snapshot_label}, but requested prefix length is {len(exp_list)}.",
            )

    raw = f"NO_COUNTEREXAMPLE {a_number} matched in {snapshot_label}"
    return build_receipt(
        claim_id=f"OEIS-REF-{a_number}",
        job_id=job_id,
        runner="oeis_local",
        status=PrecheckStatus.NO_COUNTEREXAMPLE,
        tested_domain=f"prefix match for {a_number} in {snapshot_label}",
        data_snapshot=snapshot_label,
        exit_code=0,
        raw_stdout=raw,
        summary=f"{a_number} prefix matched local snapshot.",
    )


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate Pre-Proof 3-State Receipt & SARIF 2.1.0 MVP")
    parser.add_argument("--demo", action="store_true", help="Run the 3 U202/U205 reference vectors.")
    parser.add_argument("--strict-unverifiable", action="store_true", help="Fail-closed (exit 2) on UNVERIFIABLE_LOCAL_DATA.")
    parser.add_argument("--sarif-out", type=str, default="", help="Optional path to write SARIF 2.1.0 JSON.")
    args = parser.parse_args(argv)

    if not args.demo:
        parser.print_help()
        return 0

    receipts = [
        run_erdos11_small_odd_check(n_max=5001),
        run_erdos787_a13_sym_check(claimed_max_f=3),
        run_oeis_local_snapshot_check("A403678", local_index={"A000045": [0, 1, 1, 2, 3, 5]}),
    ]
    sarif = to_sarif_210(receipts, strict_unverifiable=args.strict_unverifiable)
    if args.sarif_out:
        Path(args.sarif_out).write_text(json.dumps(sarif, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")

    print(json.dumps({"receipts": [r.to_dict() for r in receipts], "exit_code": aggregate_exit_code(receipts, args.strict_unverifiable)}, indent=2, ensure_ascii=True))
    return aggregate_exit_code(receipts, strict_unverifiable=args.strict_unverifiable)


if __name__ == "__main__":
    raise SystemExit(main())
