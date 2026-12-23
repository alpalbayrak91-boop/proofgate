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
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple

TRUST_BOUNDARY_NOTE: str = (
    "DRAT/LRAT proves ONLY UNSAT of the bound DIMACS CNF (cnf_sha256); it does NOT "
    "prove faithful semantic encoding of the 'missing orbit exists' query. Without "
    "independent semantic encoding verification, qed_accept_allowed remains false and "
    "scope remains open."
)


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


def validate_receipt_schema(receipt: Any) -> List[str]:
    """Stdlib validator matching `orbit_exhaustion_receipt.schema.json`."""
    errs: List[str] = []
    if not isinstance(receipt, Mapping):
        return ["RECEIPT_NOT_OBJECT"]
    if receipt.get("schema_version") not in ("proofgate.precheck.v2", "proofgate.precheck.v2.2"):
        errs.append(f"INVALID_SCHEMA_VERSION:{receipt.get('schema_version')}")
    if not isinstance(receipt.get("claim_id"), str) or not receipt.get("claim_id"):
        errs.append("MISSING_CLAIM_ID")
    if receipt.get("status") not in ("NO_COUNTEREXAMPLE", "COUNTEREXAMPLE_FOUND", "INCOMPLETE"):
        errs.append(f"INVALID_STATUS:{receipt.get('status')}")
    if receipt.get("qed_accept_allowed") is not False:
        errs.append("EPISTEMIC_VIOLATION_QED_ACCEPT_ALLOWED")

    ds = receipt.get("domain_spec")
    if not isinstance(ds, Mapping) or ds.get("kind") != "finite_orbit_exhaustion":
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
            if cert.get("format") not in ("drat", "lrat"):
                errs.append(f"UNSUPPORTED_CERT_FORMAT:{cert.get('format')}")
            if not is_sha256_hex(cert.get("cnf_sha256")):
                errs.append("INVALID_CNF_SHA256")
            if not is_sha256_hex(cert.get("proof_sha256")):
                errs.append("INVALID_PROOF_SHA256")
            if cert.get("verifier_cmd") != "drat-trim -L":
                errs.append(f"INVALID_VERIFIER_CMD:{cert.get('verifier_cmd')}")
    return errs


def verify_drat_lrat_completeness_certificate(
    cert: Mapping[str, Any],
    *,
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
) -> Tuple[str, str, Dict[str, Any]]:
    """Concrete DRAT/LRAT completeness certificate verifier (domain-agnostic)."""
    meta: Dict[str, Any] = {
        "drat_trim_live": False,
        "semantic_encoding_verified": False,
        "trust_boundary": TRUST_BOUNDARY_NOTE,
    }
    if not isinstance(cert, Mapping):
        return "REJECTED", "CERT_NOT_MAPPING", meta

    fmt = cert.get("format")
    if fmt not in ("lrat", "drat"):
        return "REJECTED", f"UNSUPPORTED_CERT_FORMAT:{fmt}", meta

    cnf_sha = cert.get("cnf_sha256")
    proof_sha = cert.get("proof_sha256")
    verifier_cmd = cert.get("verifier_cmd")
    if not is_sha256_hex(cnf_sha):
        return "REJECTED", "INVALID_CNF_SHA256", meta
    if not is_sha256_hex(proof_sha):
        return "REJECTED", "INVALID_PROOF_SHA256", meta
    if verifier_cmd != "drat-trim -L":
        return "REJECTED", f"INVALID_VERIFIER_CMD:{verifier_cmd}", meta

    if proof_path is not None:
        if not proof_path.is_file():
            return "REJECTED", "PROOF_PATH_MISSING", meta
        actual_proof_sha = sha256_file(proof_path)
        if actual_proof_sha != proof_sha:
            return "REJECTED", f"PROOF_SHA256_MISMATCH:expected={proof_sha},got={actual_proof_sha}", meta
    elif proof_text is not None:
        actual_proof_sha = sha256_text(proof_text)
        if actual_proof_sha != proof_sha:
            return "REJECTED", f"PROOF_SHA256_MISMATCH:expected={proof_sha},got={actual_proof_sha}", meta

    labeled_masks: Optional[List[int]] = None
    bundle = cnf_bundle
    if bundle is None and expand_orbits_fn is not None and build_missing_orbit_cnf_fn is not None:
        labeled_masks = expand_orbits_fn(sorted(seen_reps))
        bundle = build_missing_orbit_cnf_fn(labeled_masks)

    if bundle is not None:
        if bundle["cnf_sha256"] != cnf_sha:
            return "REJECTED", f"CNF_SHA256_MISMATCH:expected={bundle['cnf_sha256']},got={cnf_sha}", meta
    elif cnf_path is not None:
        if not cnf_path.is_file():
            return "REJECTED", "CNF_PATH_MISSING", meta
        actual_cnf_sha = sha256_file(cnf_path)
        if actual_cnf_sha != cnf_sha:
            return "REJECTED", f"CNF_SHA256_MISMATCH:expected={actual_cnf_sha},got={cnf_sha}", meta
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

    drat_bin = find_binary("drat-trim")
    if drat_bin is not None and (proof_path is not None or proof_text is not None):
        with tempfile.TemporaryDirectory(prefix="proofgate_drat_") as tmpdir:
            tmp = Path(tmpdir)
            if cnf_path is not None and cnf_path.is_file():
                cnf_file = cnf_path
            elif bundle is not None:
                cnf_file = tmp / "missing_orbit.cnf"
                written_cnf_sha = write_cnf_bundle(cnf_file, bundle)
                if written_cnf_sha != cnf_sha:
                    return "REJECTED", "WRITTEN_CNF_SHA256_MISMATCH", meta
            else:
                return "UNVERIFIABLE", "CNF_UNAVAILABLE_FOR_DRAT_TRIM", meta

            if proof_path is not None:
                p_file = proof_path
            else:
                p_file = tmp / f"proof.{fmt}"
                p_file.write_text(proof_text or "", encoding="ascii")
            lrat_out = tmp / "verified_core.lrat"
            t_dt = time.time()
            try:
                proc = subprocess.run(
                    [drat_bin, str(cnf_file), str(p_file), "-L", str(lrat_out)],
                    capture_output=True,
                    text=True,
                    timeout=drat_trim_timeout_s,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                return "UNVERIFIABLE", f"DRAT_TRIM_TIMEOUT:{drat_trim_timeout_s}s", meta
            dt_elapsed = round(time.time() - t_dt, 3)
            meta["drat_trim_bin"] = drat_bin
            meta["drat_trim_rc"] = proc.returncode
            meta["drat_trim_elapsed_s"] = dt_elapsed
            if proc.returncode == 0 and "s VERIFIED" in proc.stdout and lrat_out.is_file() and lrat_out.stat().st_size > 0:
                lrat_sha = sha256_file(lrat_out)
                meta["drat_trim_live"] = True
                meta["lrat_sha256"] = lrat_sha
                meta["lrat_bytes"] = lrat_out.stat().st_size
                return (
                    "VERIFIED",
                    f"{fmt}:drat-trim_-L_live_verified:rc=0:cnf={cnf_sha[:12]}:proof={proof_sha[:12]}:lrat={lrat_sha[:12]}",
                    meta,
                )
            return "REJECTED", f"DRAT_TRIM_REJECTED:rc={proc.returncode}", meta

    if exact_valid_space_masks is not None and expand_orbits_fn is not None:
        if labeled_masks is None:
            labeled_masks = expand_orbits_fn(sorted(seen_reps))
        unblocked = exact_valid_space_masks - set(labeled_masks)
        if unblocked:
            if bundle is not None and eval_cnf_on_mask_fn is not None:
                eval_res = eval_cnf_on_mask_fn(min(unblocked), bundle)
                if eval_res.get("satisfies_all_clauses"):
                    return "REJECTED", f"MISSING_ORBIT_CNF_SAT_UNBLOCKED_MODELS:{len(unblocked)}", meta
            return "REJECTED", f"UNBLOCKED_MODELS_REMAIN:{len(unblocked)}", meta
        return (
            "VERIFIED",
            f"{fmt}:cnf_sha256_bound+exact_space_unsat({len(exact_valid_space_masks)}/"
            f"{len(exact_valid_space_masks)}):drat_trim_offline",
            meta,
        )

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
    completeness_certificate_verifier: Optional[
        Callable[[Mapping[str, Any], Set[int], int], Tuple[str, str]]
    ] = None,
) -> Dict[str, Any]:
    """Fail-closed domain-agnostic verifier for `domain_spec.kind == 'finite_orbit_exhaustion'`."""
    errors: List[str] = []
    if receipt.get("qed_accept_allowed") is not False:
        errors.append("EPISTEMIC_VIOLATION_QED_ACCEPT_ALLOWED")

    ds = receipt.get("domain_spec")
    if not isinstance(ds, Mapping) or ds.get("kind") != "finite_orbit_exhaustion":
        return {
            "outcome": "REJECTED",
            "exit_code": 2,
            "qed_accept_allowed": False,
            "trust_boundary": TRUST_BOUNDARY_NOTE,
            "reasons": errors + ["INVALID_DOMAIN_KIND"],
        }

    status = receipt.get("status")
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
            "reasons": errors + ["EMPTY_ORBIT_LIST"],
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

    if expected_full_orbits is not None and status == "NO_COUNTEREXAMPLE":
        missing = expected_full_orbits - seen_reps
        extra = seen_reps - expected_full_orbits
        if missing or extra:
            errors.append(
                f"ORBIT_EXHAUSTION_INCOMPLETE_REPLAY_MISMATCH:missing={len(missing)},extra={len(extra)}"
            )
        else:
            completeness_proof_source = "independent_bounded_replay"

    if completeness_proof_source is None and status == "NO_COUNTEREXAMPLE":
        cert = ds.get("completeness_certificate")
        if cert is not None:
            if completeness_certificate_verifier is not None:
                cert_status, cert_reason = completeness_certificate_verifier(cert, seen_reps, orbit_stab_sum)
            else:
                cert_status, cert_reason, cert_meta = verify_drat_lrat_completeness_certificate(
                    cert,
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
                )
            if cert_status == "VERIFIED":
                completeness_proof_source = f"verified_certificate:{cert_reason}"
            elif cert_status == "REJECTED":
                errors.append(f"COMPLETENESS_CERTIFICATE_REJECTED:{cert_reason}")
            else:
                unverifiable_reasons.append(f"COMPLETENESS_CERTIFICATE_UNVERIFIABLE:{cert_reason}")

    if errors:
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
    spec = importlib.util.spec_from_file_location("proofgate_orbit_adapter", str(adapter_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load adapter module: {adapter_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["proofgate_orbit_adapter"] = mod
    spec.loader.exec_module(mod)
    return mod.build_domain_adapter()


def cli_main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="orbit_exhaustion_gate.py",
        description="ProofGate v2.2 finite_orbit_exhaustion single-command verifier CLI.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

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

    args = parser.parse_args(argv)
    receipt = json.loads(args.receipt.read_text(encoding="utf-8"))

    if args.cmd == "validate-schema":
        errs = validate_receipt_schema(receipt)
        out = {"schema_valid": len(errs) == 0, "errors": errs, "trust_boundary": TRUST_BOUNDARY_NOTE}
        print(json.dumps(out, indent=2, ensure_ascii=True))
        return 0 if not errs else 2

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
    )
    print(json.dumps(res, indent=2, ensure_ascii=True))
    return int(res["exit_code"])


if __name__ == "__main__":
    raise SystemExit(cli_main())
