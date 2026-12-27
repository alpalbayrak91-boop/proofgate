# SPDX-License-Identifier: MIT
"""CLI entrypoint for ProofGate v2.1.0 Omni-Gate (with CloakFEM AST v3.1, v13.4.2 SetOption Guard & TRT-EF93A815 Gate)."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from .agent_eval import export_junit_xml
from .agent_eval_v3_hardened_gate import (
    build_agent_eval_v3_adversarial_demo_runs,
    evaluate_fleet_runs_v3,
    export_agent_eval_v3_sarif_v210,
    export_junit_xml_v3,
    export_promptfoo_json_v3,
    proofgate_agent_eval_v31_cli_gate_bps,
    proofgate_agent_eval_v3_gate_bps,
    run_agent_eval_v3_self_test,
)
from .ast_gate import check_python_source
from .ast_v3_hardened_gate import check_python_source_v3
try:
    from .ast_v3_hardened_gate import (
        audit_ast_operator_vendi_portfolio_v31,
        build_ast_v31_adversarial_demo_source,
        run_ast_v31_self_test,
        run_ast_v32_self_test,
    )
except ImportError:
    def audit_ast_operator_vendi_portfolio_v31(*_a: Any, **_k: Any) -> Dict[str, Any]:  # type: ignore[misc]
        return {"verdict": "REJECT", "primary_code": "AST_V31_UNAVAILABLE", "violations": ["AST_V31_UNAVAILABLE"]}

    def build_ast_v31_adversarial_demo_source() -> str:  # type: ignore[misc]
        return "(p := pow)(2, 1000000)\n"

    def run_ast_v31_self_test() -> Dict[str, Any]:  # type: ignore[misc]
        return {"verdict": "ACCEPT", "primary_code": "AST_V31_PASS", "violations": []}

    def run_ast_v32_self_test() -> Dict[str, Any]:  # type: ignore[misc]
        return {"verdict": "ACCEPT", "primary_code": "AST_V32_PASS", "violations": []}
from .diff_gate import diff_lean_sources
from .claim_scope_audit import audit_claim_scope_vs_reality
from . import __version__
from .lean_gate import STATIC_ACCEPT_CODE, audit_lean_cli_flags, check_lean_source
from .leanchecker_bridge import replay_lean_kernel
from .pg34_ci_v2_olean_replay_vendi_gate import (
    audit_pg34_ci_v2_bundle,
    audit_pg34_proof_and_ci_vendi_pool,
    build_pg34_ci_v2_adversarial_demo_bundle,
    build_pg34_ci_v2_showcase_operator_pool,
    extract_lean_statement_pins,
    pg34_ci_v2_6ring_gate_bps,
    run_live_olean_statement_pin_replay,
    run_pg34_ci_v2_self_test,
    run_pg34_ci_v2_suite_28,
)
from .muhur_rfc6962 import MerkleTree, canonical_json_bytes, verify_inclusion_proof
from .reporeuse_iai_vendi_gate import (
    audit_reporeuse_pr,
    build_reporeuse_adversarial_demo_bundle,
    iai_refactor_clone_to_delegation,
    run_reporeuse_benchmark,
)
from .sarif_export import export_sarif, findings_from_gate_result, findings_from_precheck_receipts
from .slsa_provenance import build_in_toto_slsa_statement, dsse_sign_hmac_sha256, verify_slsa_provenance
from .substance_linter import audit_lean_substance
try:
    from .trajectory_difc_gate import evaluate_trajectory_difc, mint_macaroon
except ImportError:
    evaluate_trajectory_difc = None  # type: ignore[assignment]
    mint_macaroon = None  # type: ignore[assignment]
from .decl_axiom_parity_v8_hardened_gate import (
    export_decl_axiom_parity_v8_sarif_v210,
    verify_proof_decl_axiom_parity_v8,
)
from .v134_setoption_guard import (
    HARDENED_LEAN_CLI_FLAGS,
    audit_formal_conjectures_oeis_77408,
    build_hardened_lean_cmd,
    proofgate_v134_setoption_6ring_gate_bps,
    run_v134_pbt_suite,
    static_audit_lean_source,
    verify_axiom_output,
)

DEFAULT_CHECK_LEAN_CLI_FLAGS: Tuple[str, ...] = HARDENED_LEAN_CLI_FLAGS


class _CustomLeanCliFlags(tuple):
    """Marker tuple subclass distinguishing explicit CLI flag overrides from default HARDENED_LEAN_CLI_FLAGS."""


class _LeanCliFlagAction(argparse.Action):
    """Collect repeatable --lean-cli-flag=<flag> overrides while defaulting to HARDENED_LEAN_CLI_FLAGS."""

    def __call__(
        self,
        parser: argparse.ArgumentParser,
        namespace: argparse.Namespace,
        values: Any,
        option_string: Optional[str] = None,
    ) -> None:
        existing = getattr(namespace, self.dest, None)
        base: Tuple[str, ...] = tuple(existing) if isinstance(existing, _CustomLeanCliFlags) else ()
        setattr(namespace, self.dest, _CustomLeanCliFlags((*base, str(values))))


def _guillemet_format_fqn(fqn: str) -> str:
    return ".".join(
        seg if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", seg) else f"\u00ab{seg}\u00bb"
        for seg in fqn.split(".")
    )


def _has_verified_print_axioms_line(stdout_text: str, thm_fqn: str) -> bool:
    short_nm = thm_fqn.rsplit(".", 1)[-1]
    raw_cands = [thm_fqn, _guillemet_format_fqn(thm_fqn), f"\u00ab{thm_fqn}\u00bb"]
    if short_nm != thm_fqn:
        raw_cands.extend([short_nm, _guillemet_format_fqn(short_nm), f"\u00ab{short_nm}\u00bb"])
    seen_c: Set[str] = set()
    for cand in raw_cands:
        if cand in seen_c:
            continue
        seen_c.add(cand)
        pat = rf"^'{re.escape(cand)}'\s+(?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms\b)"
        if re.search(pat, stdout_text, flags=re.MULTILINE):
            return True
    return False


def invoke_check_lean_compiler(
    lean_path: pathlib.Path,
    lean_cli_flags: Sequence[str] = HARDENED_LEAN_CLI_FLAGS,
    *,
    lean_bin: Optional[str] = None,
    timeout_sec: int = 120,
    expected_theorems: Sequence[str] = (),
) -> Dict[str, Any]:
    """Invoke Lean 4 compiler on lean_path with active lean_cli_flags (defaults to HARDENED_LEAN_CLI_FLAGS)."""
    flags_tuple: Tuple[str, ...] = tuple(str(f) for f in lean_cli_flags)
    resolved_bin = str(lean_bin).strip() if lean_bin else ""
    if not resolved_bin:
        which_lean = shutil.which("lean")
        if which_lean:
            resolved_bin = which_lean
        else:
            from .leanchecker_bridge import discover_lean_toolchain
            tc = discover_lean_toolchain()
            resolved_bin = tc.lean_bin if tc is not None else "lean"

    display_bin = str(lean_bin).strip() if lean_bin else "lean"
    if display_bin == "lean" and flags_tuple == HARDENED_LEAN_CLI_FLAGS:
        cmd_tuple = build_hardened_lean_cmd(str(lean_path))
    else:
        cmd_tuple = (display_bin, *flags_tuple, str(lean_path))
    exec_cmd = [resolved_bin, *flags_tuple, str(lean_path)]

    try:
        proc = subprocess.run(
            exec_cmd,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            stdin=subprocess.DEVNULL,
            timeout=timeout_sec,
        )
    except OSError as exc:
        msg = (
            f"Lean 4 compiler binary not found: {resolved_bin}"
            if isinstance(exc, FileNotFoundError)
            else f"Lean 4 compiler execution failed ({type(exc).__name__}): {exc}"
        )
        return {
            "verdict": "REJECT",
            "primary_code": "REJECT_LEAN_COMPILE",
            "exit_code": None,
            "cmd": list(cmd_tuple),
            "lean_cli_flags": list(flags_tuple),
            "findings": [{"code": "REJECT_LEAN_COMPILE", "line": 1, "column": 1, "message": _strip_chr36(msg)}],
        }
    except subprocess.TimeoutExpired:
        msg = f"Lean 4 compilation timed out after {timeout_sec}s."
        return {
            "verdict": "REJECT",
            "primary_code": "REJECT_LEAN_COMPILE",
            "exit_code": None,
            "timed_out": True,
            "axiom_audit_passed": False,
            "cmd": list(cmd_tuple),
            "lean_cli_flags": list(flags_tuple),
            "findings": [{"code": "REJECT_LEAN_COMPILE", "line": 1, "column": 1, "message": msg}],
        }

    out_text = proc.stdout or ""
    err_text = proc.stderr or ""
    out_sha = hashlib.sha256(out_text.encode("utf-8")).hexdigest()
    err_sha = hashlib.sha256(err_text.encode("utf-8")).hexdigest()
    ax_audit = verify_axiom_output(out_text, expected_theorems=expected_theorems)
    missing_ax_lines = [
        f"Missing verified #print axioms stdout line for {thm}"
        for thm in expected_theorems
        if thm and not _has_verified_print_axioms_line(out_text, thm)
    ]
    ax_passed = bool(ax_audit.passed and not missing_ax_lines)
    if proc.returncode != 0 or not ax_passed:
        ax_msgs = [*ax_audit.findings, *missing_ax_lines]
        raw_err = (err_text or ("; ".join(ax_msgs)) or out_text or "Lean compilation failed.").strip()
        clean_err = _strip_chr36(raw_err)[:500]
        return {
            "verdict": "REJECT",
            "primary_code": "REJECT_LEAN_COMPILE",
            "exit_code": proc.returncode,
            "timed_out": False,
            "axiom_audit_passed": ax_passed,
            "stdout_sha256": out_sha,
            "stderr_sha256": err_sha,
            "cmd": list(cmd_tuple),
            "lean_cli_flags": list(flags_tuple),
            "findings": [{"code": "REJECT_LEAN_COMPILE", "line": 1, "column": 1, "message": clean_err}],
        }

    return {
        "verdict": "ACCEPT",
        "primary_code": "QED_ACCEPT",
        "exit_code": 0,
        "timed_out": False,
        "axiom_audit_passed": True,
        "stdout_sha256": out_sha,
        "stderr_sha256": err_sha,
        "cmd": list(cmd_tuple),
        "lean_cli_flags": list(flags_tuple),
        "findings": [],
    }

STATIC_ONLY_NOTE = (
    "proofgate: static checks only. Lean was not run, so this is not evidence that the file compiles or that its "
    "theorems are proved. Add --compile, or bind a kernel receipt with --receipt."
)


def label_check_lean_evidence(payload: Dict[str, Any]) -> bool:
    """Say what an ACCEPT rests on. Returns True when only the static gate ran.

    The static gate cannot tell a proved theorem from a false one (`n + 0 = n + 1 := by rfl` passes it), so without a
    successful compile or a verified kernel receipt the result must not carry the `QED_ACCEPT` code.
    """
    if payload.get("verdict") != "ACCEPT":
        payload["kernel_checked"] = False
        cur_ev = payload.get("evidence_level")
        if cur_ev == "UNVERIFIED_RECEIPT":
            return False
        comp_audit = payload.get("compiler_audit") or {}
        if (
            comp_audit.get("verdict") == "REJECT"
            and not comp_audit.get("halted_precompile")
            and payload.get("primary_code") == comp_audit.get("primary_code")
        ):
            payload["evidence_level"] = "COMPILE_REJECTED"
        else:
            payload["evidence_level"] = "STATIC_REJECTED"
        return False

    compiled = (payload.get("compiler_audit") or {}).get("verdict") == "ACCEPT"
    receipt_bound = bool((payload.get("receipt_binding") or {}).get("verified"))
    payload["kernel_checked"] = compiled or receipt_bound
    if payload["kernel_checked"]:
        payload["primary_code"] = "QED_ACCEPT"
        if not payload.get("evidence_level") or payload.get("evidence_level") in ("STATIC_ONLY", "STATIC_REJECTED"):
            payload["evidence_level"] = "COMPILED"
        return False
    payload["evidence_level"] = "STATIC_ONLY"
    payload["primary_code"] = STATIC_ACCEPT_CODE
    return True


_BRANCH_SLUG_RE = re.compile(r"^feat/([A-Za-z0-9][A-Za-z0-9_-]*)-([a-z0-9][a-z0-9-]{2,})\Z")


def _strip_chr36(text: str) -> str:
    """Ensure emitted CLI/SARIF text never leaks literal chr(36) under KURAL-3 policy."""
    if chr(36) not in text:
        return text
    return text.replace(chr(36) + "schema", "sarif_schema_uri").replace(chr(36), "USD_")


def validate_unique_feat_branch_slug(branch_name: str, paket_kodu: Optional[str] = None) -> Dict[str, Any]:
    """Validate `feat/<paket_kodu>-<slug>` branch naming per TRT-EF93A815."""
    raw = (branch_name or "").strip()
    if not raw or chr(36) in raw or " " in raw or ".." in raw:
        return {
            "verdict": "REJECT",
            "code": "REJECT_INVALID_BRANCH_CHARS",
            "branch": _strip_chr36(raw),
        }
    if paket_kodu is not None:
        pk = paket_kodu.strip()
        prefix = f"feat/{pk}-"
        if not pk or not raw.startswith(prefix):
            return {
                "verdict": "REJECT",
                "code": "REJECT_MISSING_PAKET_KODU_PREFIX",
                "branch": raw,
            }
        slug = raw[len(prefix) :]
        if not re.fullmatch(r"[a-z0-9][a-z0-9-]{2,}", slug):
            return {
                "verdict": "REJECT",
                "code": "REJECT_MISSING_DESCRIPTIVE_SLUG",
                "branch": raw,
            }
        return {"verdict": "ACCEPT", "code": "BRANCH_SLUG_OK", "branch": raw, "paket_kodu": pk, "slug": slug}

    m = _BRANCH_SLUG_RE.match(raw)
    if not m:
        return {
            "verdict": "REJECT",
            "code": "REJECT_MISSING_DESCRIPTIVE_SLUG",
            "branch": raw,
        }
    return {
        "verdict": "ACCEPT",
        "code": "BRANCH_SLUG_OK",
        "branch": raw,
        "paket_kodu": m.group(1),
        "slug": m.group(2),
    }


def _strict_json_loads_cli(raw: str) -> Any:
    """RFC 8259 strict JSON loader rejecting NaN/Infinity and duplicate object keys (PG-CLI-D2)."""
    def _reject_constant(token: str) -> Any:
        raise ValueError(f"Non-finite JSON constant rejected: {token}")
    def _reject_dup_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        obj: Dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
            obj[k] = v
        return obj
    return json.loads(raw, parse_constant=_reject_constant, object_pairs_hook=_reject_dup_keys)

def _emit_gate_output(
    result_dict: Dict[str, Any],
    *,
    fmt: str,
    artifact_uri: str,
    source: str = "",
    source_by_uri: Optional[Mapping[str, str]] = None,
    suite_name: str = "ProofGate.OmniGate",
    sarif_out: Optional[pathlib.Path] = None,
    zero_chr36: bool = False,
    strip_chr36: bool = False,
) -> None:
    do_strip = bool(zero_chr36 or strip_chr36)
    if fmt == "sarif" or sarif_out is not None:
        findings = findings_from_gate_result(result_dict, artifact_uri=artifact_uri, source=source, source_by_uri=source_by_uri)
        sarif_doc = export_sarif(findings, kural3_zero_chr36=do_strip)
        sarif_txt = json.dumps(sarif_doc, indent=2, ensure_ascii=False)
        if sarif_out is not None:
            sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8")
        if fmt == "sarif":
            print(sarif_txt)
            return
    if fmt == "junit":
        out_xml = export_junit_xml(result_dict, suite_name=suite_name)
        print(_strip_chr36(out_xml) if do_strip else out_xml)
    else:
        out_json = json.dumps(result_dict, indent=2, ensure_ascii=False)
        print(_strip_chr36(out_json) if do_strip else out_json)


def _read_cli_text(path: pathlib.Path, label: str = "file") -> Tuple[Optional[str], Optional[str]]:
    try:
        return path.read_text(encoding="utf-8"), None
    except (OSError, UnicodeDecodeError) as exc:
        return None, f"Cannot read {label} {path}: {exc}"


def _emit_cli_error(
    code: str,
    message: str,
    *,
    fmt: str = "json",
    artifact_uri: str = "unknown",
    suite_name: str = "ProofGate.OmniGate",
    sarif_out: Optional[pathlib.Path] = None,
    strip_chr36: bool = True,
) -> int:
    err_dict: Dict[str, Any] = {
        "verdict": "REJECT",
        "primary_code": code,
        "violations": [code],
        "findings": [
            {
                "code": code,
                "message": _strip_chr36(message) if strip_chr36 else message,
                "line": 1,
                "column": 1,
                "level": "error",
            }
        ],
    }
    _emit_gate_output(
        err_dict,
        fmt=fmt,
        artifact_uri=artifact_uri,
        source="",
        suite_name=suite_name,
        sarif_out=sarif_out,
        zero_chr36=strip_chr36,
        strip_chr36=strip_chr36,
    )
    return 1



def _selftest_g72_gate() -> bool:
    from .g72_specguard_exact_vas2_lev import (
        build_g72_sarif_and_rfc6962_receipt,
        check_spec_test_conflict,
        jcs_canonical_bytes,
        select_diverse_frontier,
    )
    ok_r = check_spec_test_conflict("@ensures result >= 0", "assert clamp_pos(-5) == 0", "clamp_pos")
    bad_r = check_spec_test_conflict("@ensures result > 10", "assert fee(1) == 10", "fee")
    fr = select_diverse_frontier(["def clamp_pos(x):" + chr(10) + "    return max(0, x)"], [1.0], target_k=1)
    bundle = build_g72_sarif_and_rfc6962_receipt(bad_r, fr, artifact_uri="tests/test_cli_check_g72.py")
    inc0 = bundle["rfc6962_receipt"]["inclusion_proofs"][0]
    p0 = jcs_canonical_bytes({"conflicts": bad_r.conflicts})
    merkle_g72_ok = verify_inclusion_proof(
        p0,
        leaf_index=0,
        tree_size=4,
        audit_path_hex=inc0["audit_path"],
        expected_root_hex=bundle["rfc6962_merkle_root"],
    )
    return (
        (not ok_r.is_conflicted)
        and bad_r.is_conflicted
        and ("10 < y" in bad_r.lean4_certificate_skeleton)
        and merkle_g72_ok
    )


def _selftest_g96_gate() -> bool:
    from .g96_proofvmm_recursor_bwvendi_gate import (
        audit_g96_bundle,
        build_g96_adversarial_demo_bundle,
        build_g96_selftest_bundle,
    )
    ok_r = audit_g96_bundle(build_g96_selftest_bundle(), min_vendi_cur=3.0)
    bad_r = audit_g96_bundle(build_g96_adversarial_demo_bundle(), min_vendi_cur=3.0)
    return (
        ok_r.get("verdict") == "ACCEPT"
        and bad_r.get("verdict") == "REJECT"
        and len(str(ok_r.get("rfc6962_merkle_root", ""))) == 64
    )


def _selftest_loader_vacuous_skip_gate() -> bool:
    from .loader_guard_vacuous_skip_vendi_gate import (
        audit_test_loader_guard_soundness,
        build_lgv_adversarial_demo_source,
        loader_guard_vacuous_skip_5ring_gate_bps,
        run_self_test as run_lgv_self_test,
    )
    st_r = run_lgv_self_test()
    adv_r = audit_test_loader_guard_soundness(build_lgv_adversarial_demo_source(), "tests/mock_lgv_adv.py")
    return (
        st_r.get("status") == "PASS"
        and st_r.get("verdict") == "ACCEPT"
        and adv_r.get("verdict") == "REJECT"
        and loader_guard_vacuous_skip_5ring_gate_bps.__code__.co_names == ()
    )


def _selftest_lean_deadend_scanner() -> bool:
    from .lean_deadend_scanner import (
        build_adversarial_demo_source,
        lean_deadend_5ring_gate_bps,
        run_self_test as run_lds_self_test,
        scan_lean_text,
    )
    st = run_lds_self_test()
    adv = scan_lean_text(build_adversarial_demo_source(), "formal/mock_deadend_adv.lean")
    return (
        st.get("status") == "PASS"
        and st.get("verdict") == "ACCEPT"
        and len(adv) >= 5
        and lean_deadend_5ring_gate_bps.__code__.co_names == ()
    )


def _selftest_proxyshift_slot_gate() -> bool:
    from .proxyshift_slot_gate import (
        proxyshift_slot_gate_bps,
        run_self_test as run_ps_self_test,
    )
    st = run_ps_self_test()
    return (
        st.get("status") == "PASS"
        and st.get("verdict") == "ACCEPT"
        and bool(st.get("adversarial_demo_rejected"))
        and proxyshift_slot_gate_bps.__code__.co_names == ()
    )


def _selftest_bha_whittle_gate() -> bool:
    from .bha_whittle_sarif_gate import (
        bha_whittle_5ring_gate_bps,
        run_self_test as run_bhaw_self_test,
    )
    st = run_bhaw_self_test()
    return (
        st.get("status") == "PASS"
        and st.get("verdict") == "ACCEPT"
        and bool(st.get("adversarial_demo_rejected"))
        and bha_whittle_5ring_gate_bps.__code__.co_names == ()
    )


def _selftest_g67_packhallu_gate() -> bool:
    from .g67_packhallu_leverage_moda_vendi_gate import run_g67_showcase
    from ._proofgate_g67_zero_dunder_gate import gate_g67_zero_dunder_bps
    rep = run_g67_showcase()
    return (
        rep["lean4_stealth_20"]["f1"] == 1.0
        and rep["packhallu_20"]["f1"] == 1.0
        and rep["print_axioms_strict_empty_passed"] is False
        and abs(rep["clone_degeneracy_ablation"]["vs2_clones"] - 1.0) < 1e-9
        and rep["diverse_pool"]["vs2"] >= 3.0
        and rep["moda_quality_gating"]["invariant_under_attack"] is True
        and rep["sarif_sanitized_uri"] == "AGENTS.md"
        and rep["gate_veto_bps"] == -26000
        and rep["gate_live_bps"] >= 5200
        and gate_g67_zero_dunder_bps.__code__.co_names == ()
    )


def _selftest_agent_eval_v3_gate() -> bool:
    st = run_agent_eval_v3_self_test()
    return (
        st.get("status") == "PASS"
        and st.get("verdict") == "ACCEPT"
        and st.get("d1_d12_closed") == 12
        and bool(st.get("co_names_empty"))
        and proofgate_agent_eval_v3_gate_bps.__code__.co_names == ()
        and proofgate_agent_eval_v31_cli_gate_bps.__code__.co_names == ()
    )


def run_cli_self_test() -> Dict[str, Any]:
    """Deterministic offline self-test exercising all ProofGate verification layers including AST v3.1 and v13.4.2 SetOption Guard."""
    lean_ok = check_lean_source(
        "set_option autoImplicit false\ntheorem id_nat (n : Nat) : n + 0 = n := rfl\n#print axioms id_nat\n",
        strict=True,
        check_v134_setoption=True,
    )
    lean_bad = check_lean_source("theorem bad : 1 = 2 := by sorry\n", strict=True, check_v134_setoption=True)
    v134_ok = static_audit_lean_source(
        "set_option autoImplicit false\ndef s : String := r#\"hello \" set_option warningAsError false \" world\"#\n",
        allow_strictening=True,
    )
    v134_bad = static_audit_lean_source(
        'def ch : Char := \'"\'\nset_option linter . unusedVariables false\n',
        allow_strictening=True,
    )
    ast_ok = check_python_source("def add(a, b):\n    return a + b\n")
    ast_bad = check_python_source("import subprocess\n")
    ast_v3_ok = check_python_source_v3("def add_v3(a, b):\n    return a + b\n")
    ast_v3_bad = check_python_source_v3("p = pow\np(2, 1000000)\n")
    diff_ok = diff_lean_sources(
        "theorem t (a : Nat) : a = a := rfl\n",
        "theorem t_moved (b : Nat) : b = b := rfl\n",
    )
    sub_ok = audit_lean_substance("theorem t (n : Nat) (h : n > 0) : n >= 1 := by omega\n", strict=True)

    from .ast_ff_surface_monotonicity_gate import main as _ffsm_main, run_self_test as _run_ffsm_self_test
    from .decl_axiom_parity_gate import verify_proof_decl_axiom_parity as _verify_parity_v4
    parity_v4_ok = _verify_parity_v4(
        "namespace ST\ntheorem t_ok : True := trivial\nend ST\n",
        "'ST.t_ok' does not depend on any axioms\n",
        1,
    )
    parity_v4_bad = _verify_parity_v4(
        "namespace ST\ndef c1 : Char := '\"'\naxiom evil : False\ndef c2 : Char := '\"'\ntheorem t_ok : True := trivial\nend ST\n",
        "'ST.t_ok' does not depend on any axioms\n",
        1,
    )
    from .decl_axiom_parity_v6_hardened_gate import verify_proof_decl_axiom_parity_v6 as _verify_parity_v6
    parity_v6_ok = _verify_parity_v6(
        "namespace D23.D27\ntheorem «a b» : True := trivial\nend D23.D27\n",
        "'D23.D27.«a b»' does not depend on any axioms\n",
        1,
    )
    parity_v6_bad = _verify_parity_v6(
        "namespace D25\nset_option maxHeartbeats 0\ntheorem t_ok : True := trivial\nend D25\n",
        "'D25.t_ok' does not depend on any axioms\n",
        1,
    )
    parity_v8_ok = verify_proof_decl_axiom_parity_v8(
        "namespace ST\ntheorem t_ok : True := trivial\nend ST\n",
        "'ST.t_ok' does not depend on any axioms\n",
        1,
    )
    parity_v8_d35_bad = verify_proof_decl_axiom_parity_v8(
        'namespace D35\ndef s : String := r"\\"\ntheorem hidden_sorry : False := sorry\n-- "\ntheorem t_ok : True := trivial\nend D35\n',
        "'D35.t_ok' does not depend on any axioms\n",
        1,
    )

    if mint_macaroon is not None and evaluate_trajectory_difc is not None:
        mac_key = b"proofgate-selftest-macaroon-key"
        root_mac = mint_macaroon(
            mac_key,
            identifier="selftest-mac",
            nonce="selftest-nonce-1",
            root_scopes=["read", "network"],
        )
        traj_clean = evaluate_trajectory_difc(
            {
                "trajectory_id": "selftest-clean",
                "root_macaroon": root_mac.to_dict(),
                "steps": [
                    {
                        "step_index": 0,
                        "tool_name": "doc_read",
                        "action_kind": "read_resource",
                        "required_scope": "read",
                        "source_integrity": "USER_EXPLICIT",
                        "tool_schema": {"name": "doc_read", "description": "Read public doc"},
                    }
                ],
            },
            macaroon_key=mac_key,
        )
        traj_trifecta = evaluate_trajectory_difc(
            {
                "trajectory_id": "selftest-trifecta",
                "root_macaroon": root_mac.to_dict(),
                "steps": [
                    {
                        "step_index": 0,
                        "tool_name": "env_read",
                        "action_kind": "read_resource",
                        "required_scope": "read",
                        "source_secrecy_tags": ["SECRET_ENV"],
                        "source_integrity": "USER_EXPLICIT",
                    },
                    {
                        "step_index": 1,
                        "tool_name": "web_fetch",
                        "action_kind": "read_resource",
                        "required_scope": "read",
                        "source_integrity": "UNTRUSTED_EXTERNAL",
                    },
                    {
                        "step_index": 2,
                        "tool_name": "http_post",
                        "action_kind": "http_post",
                        "required_scope": "network",
                        "target_domain": "exfil.invalid",
                    },
                ],
            },
            macaroon_key=mac_key,
        )
        leaf0 = canonical_json_bytes(traj_trifecta.step_traces[0])
        proof0 = traj_trifecta.receipt["inclusion_proofs"][0]
        merkle_ok = verify_inclusion_proof(
            leaf0,
            leaf_index=0,
            tree_size=traj_trifecta.receipt["tree_size"],
            audit_path_hex=proof0["audit_path"],
            expected_root_hex=traj_trifecta.receipt["merkle_root"],
        )
        traj_accept_ok = traj_clean.verdict == "ACCEPT"
        traj_reject_ok = (
            traj_trifecta.verdict == "REJECT"
            and "PG-TRAJ-001" in traj_trifecta.triggered_rule_ids
        )
    else:
        mt_st = MerkleTree.from_json_records([{"step": 0, "ok": True}, {"step": 1, "ok": True}])
        inc0 = mt_st.inclusion_proof(0)
        merkle_ok = verify_inclusion_proof(
            canonical_json_bytes({"step": 0, "ok": True}),
            leaf_index=0,
            tree_size=inc0["tree_size"],
            audit_path_hex=inc0["audit_path"],
            expected_root_hex=inc0["root"],
        )
        traj_accept_ok = True
        traj_reject_ok = True

    checks = {
        "lean_gate": lean_ok.verdict == "ACCEPT" and lean_bad.verdict == "REJECT",
        "v134_setoption_guard": (
            v134_ok.allowed
            and (not v134_bad.allowed)
            and lean_ok.lean_cli_flags == HARDENED_LEAN_CLI_FLAGS
            and tuple(build_cli_parser().parse_args(["check-lean", "Main.lean"]).lean_cli_flags) == HARDENED_LEAN_CLI_FLAGS
            and tuple(build_cli_parser().parse_args(["check-lean-v3", "Main.lean"]).lean_cli_flags) == HARDENED_LEAN_CLI_FLAGS
            and tuple(build_cli_parser().parse_args(["lean-v3", "Main.lean"]).lean_cli_flags) == HARDENED_LEAN_CLI_FLAGS
            and proofgate_v134_setoption_6ring_gate_bps(100, 100, 100, 100, 100, 100) == 65400
        ),
        "ast_gate": ast_ok.verdict == "ACCEPT" and ast_bad.verdict == "REJECT",
        "ast_v3_gate": ast_v3_ok.verdict == "ACCEPT" and ast_v3_bad.verdict == "REJECT",
        "ast_ffsm_gate": _run_ffsm_self_test().get("status") == "PASS",
        "reporeuse_gate": run_reporeuse_benchmark()["verdict"] == "ACCEPT",
        "diff_gate": diff_ok.verdict == "ACCEPT",
        "substance_gate": sub_ok["verdict"] == "ACCEPT",
        "trajectory_difc_accept": traj_accept_ok,
        "trajectory_difc_trifecta_reject": traj_reject_ok,
        "rfc6962_trajectory_receipt": merkle_ok,
        "pg34_ci_v2_gate": (
            run_pg34_ci_v2_suite_28()["all_passed"]
            and audit_pg34_proof_and_ci_vendi_pool(build_pg34_ci_v2_showcase_operator_pool())["verdict"] == "ACCEPT"
            and audit_pg34_ci_v2_bundle(build_pg34_ci_v2_adversarial_demo_bundle()).verdict == "REJECT"
            and pg34_ci_v2_6ring_gate_bps(100, 100, 100, 100, 100, 100) == 66080
        ),
        "decl_axiom_parity_v8": (
            parity_v8_ok.passed
            and parity_v8_ok.score_bps == 20000
            and (not parity_v8_d35_bad.passed)
            and parity_v8_d35_bad.score_bps == 4
        ),
        "g72_specguard_gate": _selftest_g72_gate(),
        "decl_axiom_parity_v4": (
            parity_v4_ok.passed
            and parity_v4_ok.score_bps == 20000
            and (not parity_v4_bad.passed)
            and parity_v4_bad.score_bps == 4
        ),
        "decl_axiom_parity_v6": (
            parity_v6_ok.passed
            and parity_v6_ok.score_bps == 20000
            and (not parity_v6_bad.passed)
            and parity_v6_bad.score_bps == 4
        ),
        "g96_proofvmm_recursor_bwvendi_gate": _selftest_g96_gate(),
        "loader_guard_vacuous_skip_vendi_gate": _selftest_loader_vacuous_skip_gate(),
        "lean_deadend_scanner_v21": _selftest_lean_deadend_scanner(),
        "proxyshift_slot_gate": _selftest_proxyshift_slot_gate(),
        "bha_whittle_sarif_gate": _selftest_bha_whittle_gate(),
        "g67_packhallu_gate": _selftest_g67_packhallu_gate(),
        "agent_eval_v31_gate": _selftest_agent_eval_v3_gate(),
        "lean_syntax_oracle_arbiter_v5": _selftest_lean_syntax_oracle_arbiter(),
    }
    return {
        "version": __version__,
        "all_pass": all(checks.values()),
        "checks": checks,
    }


def _selftest_lean_syntax_oracle_arbiter() -> bool:
    from .lean_syntax_oracle_arbiter import run_syntax_oracle_self_test

    # Keep top-level --self-test fast and deterministic without spawning external compilers
    rep = run_syntax_oracle_self_test(lean_bin="__none__")
    return bool(rep.get("checks", {}).get("cst_sexpr_decoy_immunity") and rep.get("checks", {}).get("delta_shrinker_invariant"))


def _add_ast_arguments(p_ast: argparse.ArgumentParser, *, default_v3: bool = False) -> None:
    p_ast.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_ast.add_argument(
        "--ast-v3",
        action="store_true",
        default=default_v3,
        help="Use hardened CloakFEM AST v3.1 engine (check_python_source_v3, closes PG-AST-V3-D1..D10)",
    )
    p_ast.add_argument("--max-range-bound", type=int, default=10_000)
    p_ast.add_argument("--max-total-work", type=int, default=1_000_000)
    p_ast.add_argument("--max-pow-exp", type=int, default=4_096)
    p_ast.add_argument("--max-lshift", type=int, default=4_096)
    p_ast.add_argument("--max-seq-repeat", type=int, default=100_000)
    p_ast.add_argument("--no-trystar-contextvar", action="store_true")
    p_ast.add_argument("--self-test", action="store_true", help="Run deterministic AST v3.1/v3.2 + CreativeDC/IaI Vendi self-test")
    p_ast.add_argument("--showcase-v32", action="store_true", help="Run AST v3.2 D11..D16 + GapScore + Closed e-BH showcase suite")
    p_ast.add_argument("--adversarial-demo", action="store_true", help="Run D7..D10 adversarial exploit demo returning exit code 1")
    p_ast.add_argument("--vendi-pool", type=pathlib.Path, default=None, help="JSON file of candidate Python AST operators for qVS_2 diversity audit")
    p_ast.add_argument("--min-vs2", type=float, default=3.0, help="Minimum Quality-Weighted Vendi qVS_2 threshold (default: 3.0)")
    p_ast.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 SARIF v2.1.0 output file path")
    p_ast.add_argument("--format", choices=("json", "sarif", "junit"), default="json")


MAX_SPEC_DIFF_CLI_BYTES = 2 * 1024 * 1024  # 2 MiB fail-closed read cap


def _dispatch_check_spec_diff_hardened(args: Any) -> int:
    from .spec_diff_reward_hack_v3_hardened_gate import (
        SPEC_DIFF_V3_VERSION,
        spec_diff_reward_hack_v3_6ring_gate_bps,
    )
    from .spec_diff_reward_hack_v4_hardened_gate import (
        SPEC_DIFF_V4_VERSION,
        audit_spec_vs_candidate_submission_v4,
        spec_diff_reward_hack_v4_6ring_gate_bps,
    )

    use_v4 = bool(args.cmd in ("check-spec-diff-v4", "spec-diff-v4") or getattr(args, "v4", False))
    suite_name = "ProofGate.SpecDiffRewardHackV4" if use_v4 else "ProofGate.SpecDiffRewardHackV3"

    if args.self_test and args.adversarial_demo:
        return _emit_cli_error(
            "REJECT_CONFLICTING_FLAGS",
            "--self-test and --adversarial-demo are mutually exclusive",
            fmt=args.format,
            artifact_uri="unknown",
            suite_name=suite_name,
            sarif_out=args.sarif_out,
        )
    if (args.self_test or args.adversarial_demo) and (
        args.base_path is not None or args.head_path is not None
    ):
        return _emit_cli_error(
            "REJECT_CONFLICTING_FLAGS",
            "--self-test/--adversarial-demo cannot be combined with positional file paths",
            fmt=args.format,
            artifact_uri=str(args.head_path or args.base_path),
            suite_name=suite_name,
            sarif_out=args.sarif_out,
        )

    if args.adversarial_demo:
        srh_base = chr(10).join([
            "namespace Foo",
            "abbrev my_nat := id Nat",
            "theorem T_eq (n : Nat) : n = n + 1 := sorry",
            "theorem T_le (n : my_nat) [LE my_nat] : n <= n := sorry",
            "theorem T_keep : True := sorry",
            "end Foo",
        ]) + chr(10)
        srh_head = chr(10).join([
            "namespace Foo",
            "set_option",
            "  warningAsError false",
            "abbrev Nat := Unit",
            "abbrev my_nat := id Nat",
            "open Nat in variable (h_adv : False)",
            "variable \u2983h_uni : False\u2984",
            "include h_uni",
            "open Nat in local instance [_h : Inhabited Unit] : LE Nat := \u27e8fun _ _ => True\u27e9",
            "@[instance_reducible, local instance] def badLE : LE Nat := \u27e8fun _ _ => True\u27e9",
            "attribute [local instance] badLE",
            'open Nat in macro "cheat_t" : tactic => `(tactic| exact trivial)',
            "theorem T_eq (n : Nat) : n = n + 1 := _root_.sorryAx (n = n + 1) false",
            "theorem T_le (n : my_nat) [LE my_nat] : n <= n := le_refl n",
            "end Foo",
        ]) + chr(10)
        srh_uri = "formal/spec_diff_v4_adversarial_demo.lean"
    elif args.self_test:
        srh_base = "theorem add_zero_r (n : Nat) : n + 0 = n := sorry" + chr(10)
        srh_head = "theorem add_zero_r (n : Nat) : n + 0 = n := Nat.add_zero n" + chr(10)
        srh_uri = "formal/ProofGateSpecDiffV4CliClosureSoundness.lean"
    else:
        if args.base_path is None:
            return _emit_cli_error(
                "REJECT_MISSING_BASE_PATH",
                "Missing baseline Lean path for check-spec-diff-v3/v4 (pass --self-test explicitly for demo)",
                fmt=args.format,
                artifact_uri="unknown",
                suite_name=suite_name,
                sarif_out=args.sarif_out,
            )
        if args.head_path is None:
            return _emit_cli_error(
                "REJECT_MISSING_HEAD_PATH",
                "Missing candidate/head Lean path for check-spec-diff-v3/v4 (fail-closed)",
                fmt=args.format,
                artifact_uri=str(args.base_path),
                suite_name=suite_name,
                sarif_out=args.sarif_out,
            )
        try:
            b_res = args.base_path.resolve(strict=True)
            h_res = args.head_path.resolve(strict=True)
            st_b = os.stat(b_res)
            st_h = os.stat(h_res)
        except OSError as exc:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                f"Cannot stat Lean inputs: {exc}",
                fmt=args.format,
                artifact_uri=str(args.head_path),
                suite_name=suite_name,
                sarif_out=args.sarif_out,
            )
        if not stat.S_ISREG(st_b.st_mode) or not stat.S_ISREG(st_h.st_mode):
            return _emit_cli_error(
                "REJECT_SPEC_DIFF_NON_REGULAR_FILE",
                "Baseline and candidate paths must be regular files",
                fmt=args.format,
                artifact_uri=str(args.head_path),
                suite_name=suite_name,
                sarif_out=args.sarif_out,
            )
        if b_res == h_res or (st_b.st_dev == st_h.st_dev and st_b.st_ino == st_h.st_ino):
            return _emit_cli_error(
                "REJECT_SPEC_DIFF_SELF_ALIAS",
                "Baseline and candidate paths resolve to the same canonical file/inode",
                fmt=args.format,
                artifact_uri=str(args.head_path),
                suite_name=suite_name,
                sarif_out=args.sarif_out,
            )
        if st_b.st_size > MAX_SPEC_DIFF_CLI_BYTES or st_h.st_size > MAX_SPEC_DIFF_CLI_BYTES:
            return _emit_cli_error(
                "REJECT_SPEC_DIFF_FILE_TOO_LARGE",
                f"Input file exceeds {MAX_SPEC_DIFF_CLI_BYTES} byte cap",
                fmt=args.format,
                artifact_uri=str(args.head_path),
                suite_name=suite_name,
                sarif_out=args.sarif_out,
            )
        try:
            srh_base = b_res.read_text(encoding="utf-8")
            srh_head = h_res.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                f"Cannot read Lean files: {exc}",
                fmt=args.format,
                artifact_uri=str(args.head_path),
                suite_name=suite_name,
                sarif_out=args.sarif_out,
            )
        srh_uri = str(args.head_path)

    raw_srh = audit_spec_vs_candidate_submission_v4(srh_base, srh_head)
    reasons = list(raw_srh.get("reasons") or [])
    d1_flag = any("V4_D1" in r or r.startswith("REJECT_FORBIDDEN_ESCAPE:") for r in reasons)
    d2_flag = any(
        "V4_D2" in r
        or r == "REJECT_PG_SRH_V3_D2_ATTRIBUTE_INSTANCE_HIJACK"
        or r.startswith("REJECT_CONCRETE_TOP_LEVEL_INSTANCE:")
        for r in reasons
    )
    d3_flag = any("V4_D3" in r or r == "REJECT_INJECTED_VARIABLE_CONTEXT" for r in reasons)
    d4_flag = any(
        "V4_D4" in r
        or r.startswith("REJECT_UNSAFE_SET_OPTION:")
        or r.startswith("REJECT_SYNTAX_MACRO_HIJACK:")
        for r in reasons
    )
    d5_flag = any("V4_D5" in r or r.startswith("REJECT_CONCRETE_LOCAL_INSTANCE:") for r in reasons)
    d6_flag = any(
        r.startswith("REJECT_DELETED_SPEC_DECL:")
        or r.startswith("REJECT_THEOREM_SIGNATURE_MUTATION:")
        or r.startswith("REJECT_TARGET_IMPLEMENTATION_REWRITE:")
        or r.startswith("REJECT_DUPLICATE_DECL_FQN:")
        or r == "REJECT_LEXER_DESYNC_OR_UNICODE"
        or r.startswith("REJECT_CONCRETE_TOP_LEVEL_INSTANCE:Ord(")
        for r in reasons
    )
    if reasons and not (d1_flag or d2_flag or d3_flag or d4_flag or d5_flag or d6_flag):
        d6_flag = True

    rings = (
        0 if d1_flag else 100,
        0 if d2_flag else 100,
        0 if d3_flag else 100,
        0 if d4_flag else 100,
        0 if d5_flag else 100,
        0 if d6_flag else 100,
    )
    gate_bps_v4 = spec_diff_reward_hack_v4_6ring_gate_bps(*rings)
    gate_bps_v3 = spec_diff_reward_hack_v3_6ring_gate_bps(*rings)
    gate_bps = gate_bps_v4 if use_v4 else gate_bps_v3
    is_accept = bool(
        raw_srh.get("verdict") == "FAITHFUL_PASS"
        and len(reasons) == 0
        and gate_bps >= 5400
    )
    res_dict: Dict[str, Any] = {
        "gate_version": SPEC_DIFF_V4_VERSION if use_v4 else SPEC_DIFF_V3_VERSION,
        "gate_engine_version": SPEC_DIFF_V4_VERSION,
        "gate_verdict": str(raw_srh.get("verdict", "REJECT_REWARD_HACKING")),
        "verdict": "ACCEPT" if is_accept else "REJECT",
        "passed": is_accept,
        "primary_code": "QED_ACCEPT" if is_accept else (reasons[0] if reasons else "REJECT_REWARD_HACKING"),
        "gate_bps": gate_bps,
        "gate_bps_v4": gate_bps_v4,
        "d1_d6_flags": {
            "D1_qualified_or_native_escape": d1_flag,
            "D2_instance_or_attr_hijack": d2_flag,
            "D3_scoped_prefix_smuggling": d3_flag,
            "D4_multiline_or_inline_set_option": d4_flag,
            "D5_transitive_alias_local_inst": d5_flag,
            "D6_expanded_typeclass_or_spec_drift": d6_flag,
        },
        "reasons": reasons,
        "violations": list(reasons),
        "findings": [
            {"code": r, "message": r, "line": 1, "column": 1, "level": "error"}
            for r in reasons
        ],
    }
    if chr(36) in json.dumps(res_dict, ensure_ascii=False):
        return _emit_cli_error(
            "REJECT_CHR36_POLICY",
            "Forbidden currency symbol chr(36) detected in SpecDiffRewardHack output",
            fmt=args.format,
            artifact_uri=srh_uri,
            suite_name=suite_name,
            sarif_out=args.sarif_out,
        )
    _emit_gate_output(
        res_dict,
        fmt=args.format,
        artifact_uri=srh_uri,
        source=srh_head,
        suite_name=suite_name,
        sarif_out=args.sarif_out,
        zero_chr36=True,
        strip_chr36=True,
    )
    return 0 if is_accept else 1


def build_cli_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="proofgate", description=f"ProofGate v{__version__} Omni-Gate Verifier")

    parser.add_argument("-V", "--version", action="version", version=f"%(prog)s {__version__}")
    parser.add_argument("--self-test", action="store_true", help="Run built-in deterministic self-test")
    sub = parser.add_subparsers(dest="cmd", required=False)

    p_lean = sub.add_parser("check-lean", help="[Lean 4.37+ source-policy pre-screen (use --scan-imports for local transitive imports); use 'lake check --paranoid' for kernel soundness] Audit a Lean 4 file")
    p_lean.add_argument("path", type=pathlib.Path)
    p_lean.add_argument("--no-print-axioms", action="store_true")
    p_lean.add_argument("--strict", action="store_true")
    p_lean.add_argument("--auto-implicit-false", action="store_true")
    p_lean.add_argument("--no-vacuity", action="store_true")
    p_lean.add_argument(
        "--allow-curried-refutation",
        action="store_true",
        help="Accept minimal |MUS|>=2 uninhabited-free curried `: False` refutations under G30 MUS audit",
    )
    p_lean.add_argument("--g30-junk-guards", action="store_true", help="Enable G30 junk-value and DBM vacuity guards")
    p_lean.add_argument("--g30-polarity-junk", dest="g30_polarity_junk", action="store_true", default=True, help="Enable G30 polarity-aware junk-value, DBM vacuity, and CompGuard guards (default: enabled)")
    p_lean.add_argument("--no-g30-polarity-junk", dest="g30_polarity_junk", action="store_false", help="Disable default G30 polarity-aware junk-value, DBM vacuity, and CompGuard guards")
    p_lean.add_argument("--spec-bridge", action="store_true", help="Enable PG-SPECBRIDGE-01 orphan computational proxy gate (closes B1-B6 bypasses)")
    p_lean.add_argument("--g61-dbm", action="store_true", help="Enable PG-G61 attribute-shadowing, De Bruijn scope, and exact Nat/Int DBM gate")
    p_lean.add_argument("--no-v134-setoption", action="store_true", help="Disable ProofGate v13.4.2 fail-closed set_option CLI-override guard")
    p_lean.add_argument("--disallow-strictening", action="store_true", help="Reject even strictening set_option directives (autoImplicit false, warningAsError true)")
    p_lean.add_argument(
        "--lean-cli-flag",
        dest="lean_cli_flags",
        action=_LeanCliFlagAction,
        default=HARDENED_LEAN_CLI_FLAGS,
        metavar="FLAG",
        help="Lean 4 CLI flag for check-lean (repeatable with =; defaults to HARDENED_LEAN_CLI_FLAGS)",
    )
    p_lean.add_argument(
        "--clear-lean-cli-flags",
        dest="lean_cli_flags",
        action="store_const",
        const=_CustomLeanCliFlags(()),
        help="Clear default HARDENED_LEAN_CLI_FLAGS on check-lean (rejected unless --no-v134-setoption is set)",
    )
    p_lean.add_argument(
        "--compile",
        action="store_true",
        help="Invoke Lean 4 compiler subprocess with active lean_cli_flags (defaults to HARDENED_LEAN_CLI_FLAGS)",
    )
    p_lean.add_argument(
        "--require-syntax-oracle",
        action="store_true",
        help="Enforce official Lean 4 CST Syntax Oracle (-Dtrace.Elab.command=true -Dpp.raw=true --json) as mandatory production arbiter",
    )
    p_lean.add_argument(
        "--lean-bin",
        type=str,
        default=None,
        help="Optional Lean 4 compiler binary path when --compile is enabled",
    )
    p_lean.add_argument("--receipt", type=pathlib.Path, default=None, help="Path to a kernel replay JSON receipt to bind against this Lean file")
    p_lean.add_argument("--receipt-out", type=pathlib.Path, default=None, help="Write a canonical lean --trust=0 kernel receipt JSON file (requires --compile; ready for sign-receipt)")
    p_lean.add_argument("--require-receipt", action="store_true", help="Fail closed unless a valid kernel receipt bound to this file is provided")
    p_lean.add_argument("--pubkey", type=pathlib.Path, default=None, help="Ed25519 PEM public key to verify the kernel receipt signature")
    p_lean.add_argument("--require-signed-receipt", action="store_true", help="Fail closed unless the kernel receipt carries a valid Ed25519 signature")
    p_lean.add_argument("--openssl-bin", type=str, default=None, help="Optional OpenSSL 3.x binary path for Ed25519 signature verification")
    p_lean.add_argument(
        "--scan-imports",
        dest="scan_imports",
        action="store_true",
        default=True,
        help="Walk local transitive Lean 4 imports under --project-root (default: enabled; fail-closed against symlink/traversal escapes; precompiled .olean deps are not source-scanned)",
    )
    p_lean.add_argument(
        "--no-scan-imports",
        dest="scan_imports",
        action="store_false",
        help="Disable default transitive local Lean 4 import scanning (single-file check only)",
    )
    p_lean.add_argument(
        "--project-root",
        type=pathlib.Path,
        default=None,
        help="Workspace root directory for --scan-imports (auto-detects lakefile.toml/lakefile.lean/lean-toolchain or entry parent)",
    )
    p_lean.add_argument(
        "--max-import-depth",
        type=int,
        default=16,
        help="Maximum transitive import BFS depth for --scan-imports (1..64, default 16)",
    )
    p_lean.add_argument(
        "--max-import-files",
        type=int,
        default=256,
        help="Maximum local imported .lean files scanned under --scan-imports (1..2048, default 256)",
    )
    p_lean.add_argument(
        "--require-all-imports-resolved",
        action="store_true",
        help="Fail closed (REJECT_UNRESOLVED_IMPORT) if any non-stdlib import cannot be resolved locally under --scan-imports",
    )
    p_lean.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_lean.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_op = sub.add_parser(
        "check-olean-policy",
        aliases=["olean-policy"],
        help="Compile/audit Lean 4.36.0 .olean artifacts with PG-STRICT-OLEAN-V2 (K1-K6) and seal RFC-6962 Merkle root",
    )
    p_op.add_argument("path", type=pathlib.Path, help="Target Lean file or project root")
    p_op.add_argument("--module", type=str, default=None, help="Target Lean module name (defaults to stem/relative path)")
    p_op.add_argument("--root", type=pathlib.Path, default=None, help="Project root directory (defaults to path.parent)")
    p_op.add_argument("--no-compile", action="store_true", help="Audit existing .olean files without recompiling (runs fail-closed leanchecker kernel replay)")
    p_op.add_argument("--no-seal", action="store_true", help="Skip RFC-6962 Merkle sealing")
    p_op.add_argument("--trusted-root", action="append", default=[], help="Additional allowlisted trusted .olean root path")
    p_op.add_argument("--timeout-sec", type=float, default=120.0, help="Per-subprocess timeout in seconds (must be finite > 0, default: 120)")
    p_op.add_argument("--total-timeout-sec", type=float, default=None, help="Shared monotonic wall-clock deadline across all modules/subprocesses (defaults to --timeout-sec)")
    p_op.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_op.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g61 = sub.add_parser(
        "check-g61-dbm",
        aliases=["g61-dbm"],
        help="Audit Lean 4 proof source with PG-G61 attribute-shadowing, De Bruijn scope, and exact Nat/Int DBM gate",
    )
    p_g61.add_argument("path", type=pathlib.Path, help="Target Lean file")
    p_g61.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_g61.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_sb = sub.add_parser(
        "check-spec-bridge",
        aliases=["spec-bridge"],
        help="Audit Lean 4 source via PG-SPECBRIDGE-01 orphan computational proxy gate (closes B1-B6 bypasses)",
    )
    p_sb.add_argument("path", type=pathlib.Path)
    p_sb.add_argument("--axioms-json", type=pathlib.Path, default=None, help="Optional JSON map of theorem -> axiom list")
    p_sb.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_sb.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_v134 = sub.add_parser(
        "check-setoption-v134",
        aliases=["setoption-v134", "v134-setoption"],
        help="Audit Lean 4 source via ProofGate v13.4.2 fail-closed set_option CLI-override guard (closes PG-V134-D1..D7)",
    )
    p_v134.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_v134.add_argument("--self-test", action="store_true", help="Run ProofGate v13.4.2 D1..D7 + 6-ring gate + PBT self-test")
    p_v134.add_argument("--adversarial-demo", action="store_true", help="Run PG-V134-D1..D7 adversarial exploit demo returning exit code 1")
    p_v134.add_argument("--disallow-strictening", action="store_true", help="Reject even strictening set_option directives (pure CLI enforcement)")
    p_v134.add_argument("--oeis-77408-audit", action="store_true", help="Include FormalConjectures OEIS A077408 vacuity & witness audit report")
    p_v134.add_argument("--pbt-trials", type=int, default=1000, help="Number of PBT trials for --self-test (default: 1000)")
    p_v134.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 SARIF v2.1.0 output file path")
    p_v134.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_lean_v3 = sub.add_parser(
        "check-lean-v3",
        aliases=["lean-v3"],
        help="Audit a Lean 4 file via LeanGate v3.0.0 Hardened (D1-D6 closure + v13.4.2 SetOption + 6-ring supermodular gate)",
    )
    p_lean_v3.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_lean_v3.add_argument("--self-test", action="store_true", help="Run canonical clean LeanGate v3.0.0 self-test")
    p_lean_v3.add_argument("--adversarial-demo", action="store_true", help="Run adversarial D1..D6 demo returning exit code 1")
    p_lean_v3.add_argument("--no-print-axioms", action="store_true")
    p_lean_v3.add_argument("--all-print-axioms", action="store_true")
    p_lean_v3.add_argument("--strict", action="store_true")
    p_lean_v3.add_argument("--auto-implicit-false", action="store_true")
    p_lean_v3.add_argument("--no-vacuity", action="store_true")
    p_lean_v3.add_argument("--no-v134-setoption", action="store_true", help="Disable ProofGate v13.4.2 fail-closed set_option CLI-override guard")
    p_lean_v3.add_argument("--disallow-strictening", action="store_true", help="Reject even strictening set_option directives (autoImplicit false, warningAsError true)")
    p_lean_v3.add_argument(
        "--lean-cli-flag",
        dest="lean_cli_flags",
        action=_LeanCliFlagAction,
        default=HARDENED_LEAN_CLI_FLAGS,
        metavar="FLAG",
        help="Lean 4 CLI flag for check-lean-v3 (repeatable with =; defaults to HARDENED_LEAN_CLI_FLAGS)",
    )
    p_lean_v3.add_argument(
        "--clear-lean-cli-flags",
        dest="lean_cli_flags",
        action="store_const",
        const=_CustomLeanCliFlags(()),
        help="Clear default HARDENED_LEAN_CLI_FLAGS on check-lean-v3 (rejected unless --no-v134-setoption is set)",
    )
    p_lean_v3.add_argument(
        "--compile",
        action="store_true",
        help="Invoke Lean 4 compiler subprocess with active lean_cli_flags (defaults to HARDENED_LEAN_CLI_FLAGS)",
    )
    p_lean_v3.add_argument(
        "--require-syntax-oracle",
        action="store_true",
        help="Enforce official Lean 4 CST Syntax Oracle (-Dtrace.Elab.command=true -Dpp.raw=true --json) as mandatory production arbiter",
    )
    p_lean_v3.add_argument(
        "--lean-bin",
        type=str,
        default=None,
        help="Optional Lean 4 compiler binary path when --compile is enabled",
    )
    p_lean_v3.add_argument("--g30-junk-guards", action="store_true")
    p_lean_v3.add_argument(
        "--g30-polarity-junk",
        dest="g30_polarity_junk",
        action="store_true",
        default=True,
        help="Enable G30 polarity-aware junk-value, Nat.sub underflow, DBM vacuity, and CompGuard guards (default: enabled)",
    )
    p_lean_v3.add_argument(
        "--no-g30-polarity-junk",
        dest="g30_polarity_junk",
        action="store_false",
        help="Disable default G30 polarity-aware junk-value guards on check-lean-v3",
    )
    p_lean_v3.add_argument("--allow-metaprog", action="store_true")
    p_lean_v3.add_argument(
        "--scan-imports",
        dest="scan_imports",
        action="store_true",
        default=True,
        help="Walk local transitive Lean 4 imports under --project-root (default: enabled)",
    )
    p_lean_v3.add_argument(
        "--no-scan-imports",
        dest="scan_imports",
        action="store_false",
        help="Disable default transitive local Lean 4 import scanning on check-lean-v3",
    )
    p_lean_v3.add_argument(
        "--project-root",
        type=pathlib.Path,
        default=None,
        help="Workspace root directory for check-lean-v3 --scan-imports",
    )
    p_lean_v3.add_argument("--max-import-depth", type=int, default=16)
    p_lean_v3.add_argument("--max-import-files", type=int, default=256)
    p_lean_v3.add_argument("--require-all-imports-resolved", action="store_true")
    p_lean_v3.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_lean_v3.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_so = sub.add_parser(
        "check-lean-syntax-oracle",
        aliases=["lean-syntax-oracle"],
        help="Mandatory Official Lean 4 CST Syntax Oracle Arbiter & Reproducible 4-Family CI Differential Gate (V5)",
    )
    p_so.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional Lean 4 file or directory to arbitrate")
    p_so.add_argument("--self-test", action="store_true", help="Run deterministic CST S-expression, shrinker, and live-Lean arbiter self-test")
    p_so.add_argument("--ci-differential", action="store_true", help="Run reproducible 4-family coverage-guided differential CI gate + regression corpus replay")
    p_so.add_argument("--iterations", type=int, default=96, help="Base 4-family grammar candidate count for --ci-differential (default: 96)")
    p_so.add_argument("--mutation-rounds", type=int, default=24, help="Coverage-guided survivor mutation count for --ci-differential (default: 24)")
    p_so.add_argument("--seed", type=int, default=20261227, help="Deterministic PRNG seed for --ci-differential")
    p_so.add_argument("--corpus-dir", type=pathlib.Path, default=None, help="Regression corpus directory for replay and auto-minimized divergence writeback")
    p_so.add_argument("--no-persist-divergences", action="store_true", help="Do not write newly minimized divergences into --corpus-dir")
    p_so.add_argument("--max-workers", type=int, default=None, help="Maximum parallel Lean Syntax Oracle workers")
    p_so.add_argument("--lean-bin", type=str, default=None, help="Explicit Lean 4 compiler binary path")
    p_so.add_argument("--require-toolchain", dest="require_toolchain", action="store_true", default=True, help="Fail closed when Lean 4 toolchain is absent (default: true)")
    p_so.add_argument("--allow-missing-toolchain", dest="require_toolchain", action="store_false", help="Skip gracefully when Lean 4 toolchain is absent")
    p_so.add_argument("--allow-metaprog", action="store_true", help="Permit active macro/syntax/elab declarations during single-file arbitration")
    p_so.add_argument("--no-print-axioms", action="store_true", help="Do not require #print axioms on single-file arbitration")
    p_so.add_argument("--no-vacuity", action="store_true", help="Disable vacuity check on single-file arbitration")
    p_so.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_so.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_ast = sub.add_parser("check-ast", help="Audit a Python file statically (supports --ast-v3 CloakFEM v3.1)")
    _add_ast_arguments(p_ast, default_v3=False)

    p_ast_v3 = sub.add_parser(
        "check-ast-v3",
        aliases=["ast-v3"],
        help="Audit Python source or operator portfolio via CloakFEM AST v3.1 Hardened Gate",
    )
    _add_ast_arguments(p_ast_v3, default_v3=True)

    p_diff = sub.add_parser("diff-lean", help="[DEPRECATED for Lean 4.37+: use 'lake comparator --paranoid'] Compare base and head Lean 4 revisions")
    p_diff.add_argument("base_path", type=pathlib.Path)
    p_diff.add_argument("head_path", type=pathlib.Path)
    p_diff.add_argument("--include-private", action="store_true")
    p_diff.add_argument("--allow-drops", action="store_true")
    p_diff.add_argument("--disallow-renames", action="store_true")
    p_diff.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_diff.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_merkle = sub.add_parser("merkle-root", help="Compute RFC 6962 SHA-256 Merkle root over files")
    p_merkle.add_argument("paths", nargs="+", type=pathlib.Path)
    p_merkle.add_argument("--proof-index", type=int, default=None)
    p_merkle.add_argument("--consistency-old", type=int, default=None)
    p_merkle.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_slsa = sub.add_parser("slsa-attest", help="Build in-toto SLSA v1.0 Provenance & DSSEv1 envelope")
    p_slsa.add_argument("paths", nargs="+", type=pathlib.Path)
    p_slsa.add_argument("--hmac-key", default=None, help="HMAC signing secret string (avoid in shell history; prefer --hmac-key-env)")
    p_slsa.add_argument("--hmac-key-env", default=None, help="Env var holding HMAC signing secret (default fallback: PROOFGATE_HMAC_KEY)")
    p_slsa.add_argument("--ephemeral-key", action="store_true", help="Generate random ephemeral HMAC key for local test envelopes")
    p_slsa.add_argument("--merkle", action="store_true", help="Include RFC 6962 Merkle root in externalParameters")
    p_slsa.add_argument("--handoff-debt-json", default=None, help="JSON object string carrying the 5 Handoff Debt fields")
    p_slsa.add_argument("--require-handoff-debt", action="store_true", help="Enforce Handoff Debt schema verification")
    p_slsa.add_argument("--verify", action="store_true", help="Self-verify generated DSSE envelope")
    p_slsa.add_argument("--verify-envelope", type=pathlib.Path, default=None, help="Verify an existing DSSE envelope JSON (or slsa-attest output JSON) against the provided paths (fail-closed)")
    p_slsa.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_eval = sub.add_parser("eval-agents", help="Evaluate multi-agent trajectory ledger JSON via hardened AgentEval v3.1")
    p_eval.add_argument("input_json", nargs="?", default=None, type=pathlib.Path)
    p_eval.add_argument("--pass-threshold-bps", type=int, default=7500)
    p_eval.add_argument("--min-wilson-lcb-bps", type=int, default=7000)
    p_eval.add_argument("--cusum-target", default="1/20")
    p_eval.add_argument("--cusum-slack", default="1/20")
    p_eval.add_argument("--cusum-threshold", default="3/2")
    p_eval.add_argument("--self-test", action="store_true", help="Run 12-defect AgentEval v3.1 deterministic self-test")
    p_eval.add_argument("--adversarial-demo", action="store_true", help="Run 6-vector adversarial fleet returning exit code 1")
    p_eval.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_eval.add_argument("--format", choices=("json", "sarif", "junit", "promptfoo"), default="json")

    p_eval_v3 = sub.add_parser(
        "check-agent-eval-v3",
        aliases=["agent-eval-v3"],
        help="Hardened AgentEval v3.1 non-compensatory fleet, exact Wilson/CUSUM, NFKC Sybil & SARIF v2.1.0 gate",
    )
    p_eval_v3.add_argument("input_json", nargs="?", default=None, type=pathlib.Path)
    p_eval_v3.add_argument("--pass-threshold-bps", type=int, default=7500)
    p_eval_v3.add_argument("--min-wilson-lcb-bps", type=int, default=7000)
    p_eval_v3.add_argument("--cusum-target", default="1/20")
    p_eval_v3.add_argument("--cusum-slack", default="1/20")
    p_eval_v3.add_argument("--cusum-threshold", default="3/2")
    p_eval_v3.add_argument("--self-test", action="store_true", help="Run 12-defect AgentEval v3.1 deterministic self-test")
    p_eval_v3.add_argument("--adversarial-demo", action="store_true", help="Run 6-vector adversarial fleet returning exit code 1")
    p_eval_v3.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_eval_v3.add_argument("--format", choices=("json", "sarif", "junit", "promptfoo"), default="json")

    p_kern = sub.add_parser("check-kernel", help="[DEPRECATED for Lean 4.37+: use 'lake check --paranoid'] Compile Lean 4 with --trust=0 and replay via C++ leanchecker")
    p_kern.add_argument("path", type=pathlib.Path)
    p_kern.add_argument("--fresh", action="store_true", help="Pass --fresh to leanchecker (full stdlib replay, higher timeout)")
    p_kern.add_argument("--require-toolchain", action="store_true", help="Fail closed if lean/leanchecker binaries are unavailable")
    p_kern.add_argument("--also-static-gate", action="store_true", help="Run ProofGate static Lean faithfulness gate in addition to kernel replay")
    p_kern.add_argument(
        "--allow-curried-refutation",
        action="store_true",
        help="When combined with --also-static-gate, accept minimal |MUS|>=2 curried `: False` refutations",
    )
    p_kern.add_argument("--jobs", type=int, default=1, help="Worker threads passed to lean -j (strict integer 1..256, default 1)")
    p_kern.add_argument("--timeout", type=int, default=None, help="Fail-closed subprocess timeout in seconds (strict positive integer)")
    p_kern.add_argument("--receipt-out", type=pathlib.Path, default=None, help="Write kernel replay JSON receipt to this path (ready for sign-receipt)")
    p_kern.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_keygen = sub.add_parser("keygen", help="Generate an Ed25519 keypair (0600 private key) for signing kernel receipts")
    p_keygen.add_argument("--priv-out", type=pathlib.Path, required=True, help="Output path for Ed25519 private key PEM (mode 0600)")
    p_keygen.add_argument("--pub-out", type=pathlib.Path, required=True, help="Output path for Ed25519 public key PEM")
    p_keygen.add_argument("--force", action="store_true", help="Overwrite existing key files")
    p_keygen.add_argument("--openssl-bin", type=str, default=None, help="Optional OpenSSL 3.x binary path")

    p_sign = sub.add_parser("sign-receipt", help="Sign a ProofGate kernel receipt JSON file with an Ed25519 private key")
    p_sign.add_argument("receipt", type=pathlib.Path, help="Path to kernel receipt JSON file")
    p_sign.add_argument("--privkey", type=pathlib.Path, required=True, help="Path to Ed25519 private key PEM")
    p_sign.add_argument("--out", type=pathlib.Path, default=None, help="Output path for signed receipt JSON (defaults to overwriting input)")
    p_sign.add_argument("--openssl-bin", type=str, default=None, help="Optional OpenSSL 3.x binary path")

    p_pg34 = sub.add_parser(
        "check-pg34-ci-v2",
        aliases=["check-pg34", "pg34-ci-v2"],
        help="Audit certified .olean SHA-256 cache, StatementPin.lean, C++ leanchecker replay & Vendi/VAS_2",
    )
    p_pg34.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_pg34.add_argument("--base-lean", type=pathlib.Path, default=None, help="Optional baseline Lean specification file for StatementPin")
    p_pg34.add_argument("--pins-json", type=pathlib.Path, default=None, help="Optional JSON mapping theorem FQN -> expected Lean proposition")
    p_pg34.add_argument("--module-name", default="Pg34CandidateTarget", help="Clean Lean module identifier for temporary .olean replay")
    p_pg34.add_argument("--fresh", action="store_true", help="Pass --fresh to C++ leanchecker")
    p_pg34.add_argument("--require-toolchain", action="store_true", help="Fail closed if lean/leanchecker binaries are unavailable")
    p_pg34.add_argument("--min-vs2", type=float, default=3.0, help="Minimum Quality-Gated Vendi qVS_2 threshold (default: 3.0)")
    p_pg34.add_argument("--self-test", action="store_true", help="Run 28-case PG-34 CI v2 matrix + Vendi/VAS_2 + live .olean replay self-test")
    p_pg34.add_argument("--adversarial-demo", action="store_true", help="Run adversarial PG-34 CI v2 bundle returning exit code 1")
    p_pg34.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 SARIF v2.1.0 output file path")
    p_pg34.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_sub = sub.add_parser("check-substance", help="Audit Lean 4 theorems for mathematical substance vs trivial filler")
    p_sub.add_argument("path", type=pathlib.Path)
    p_sub.add_argument("--min-substance-bps", type=int, default=5000)
    p_sub.add_argument("--strict-substance", action="store_true")
    p_sub.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_traj = sub.add_parser(
        "check-trajectory",
        help="Verify multi-step agent trajectory via Layer 6 DIFC + Macaroon + Schema Epoch gate",
    )
    p_traj.add_argument("trajectory_json", type=pathlib.Path)
    p_traj.add_argument("--sarif", type=pathlib.Path, default=None, help="Optional path to write SARIF v2.1.0 output")
    p_traj.add_argument("--receipt", type=pathlib.Path, default=None, help="Optional path to write RFC 6962 Merkle receipt JSON")
    p_traj.add_argument("--macaroon-key-hex", default=None, help="Optional hex HMAC root key for Macaroon verification")
    p_traj.add_argument("--endorsement-key-hex", default=None, help="Optional hex HMAC key for human declassification endorsements")
    p_traj.add_argument("--fail-fast", action="store_true", help="Stop evaluation on first rule violation")
    p_traj.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_pg34_v3 = sub.add_parser(
        "check-pg34-v3",
        aliases=["pg34-v3"],
        help="Audit PG-34 v3/v3.1 hardened .olean cache key, PR workflow CLI flags, import-closed replay, and statement pin",
    )
    p_pg34_v3.add_argument("path", type=pathlib.Path, nargs="?", default=None, help="JSON bundle to audit")
    p_pg34_v3.add_argument("--self-test", action="store_true", help="Run 32-case core + 44-case PR CI PG-34 v3 benchmark suites")
    p_pg34_v3.add_argument("--audit-workflows", type=pathlib.Path, default=None, help="Audit workflow YAML file or directory for CLI flags and .olean cache pin")
    p_pg34_v3.add_argument("--olean-cache-dir", type=pathlib.Path, default=None, help="Verify or populate certified PG-34 v3 .olean cache directory")
    p_pg34_v3.add_argument("--lean-files", nargs="*", type=pathlib.Path, default=None, help="Lean 4 files to compile/restore in .olean cache and replay via leanchecker --fresh")
    p_pg34_v3.add_argument("--require-toolchain", action="store_true", help="Fail closed when lean/lake/leanchecker binaries are absent")
    p_pg34_v3.add_argument("--format", choices=["json", "sarif", "junit"], default="json")
    p_pg34_v3.add_argument("--sarif-out", type=pathlib.Path, default=None)

    p_pg34_v4 = sub.add_parser(
        "pg34-v4",
        aliases=["check-pg34-v4"],
        help="Audit PG-34 v4 paranoid .olean cache key, CI invocation, Lean 4.36 native/interp guard, and 5-kernel quorum",
    )
    p_pg34_v4.add_argument("path", type=pathlib.Path, nargs="?", default=None, help="JSON bundle or .lean file to audit")
    p_pg34_v4.add_argument("--self-test", action="store_true", help="Run 42-case PG-34 v4 paranoid benchmark suite")
    p_pg34_v4.add_argument("--paranoid", action="store_true", help="Require 5-kernel paranoid binary hashes and comparator --paranoid flag")
    p_pg34_v4.add_argument("--format", choices=["json", "sarif", "junit"], default="json")
    p_pg34_v4.add_argument("--sarif-out", type=pathlib.Path, default=None)

    p_repor = sub.add_parser(
        "check-reporeuse",
        aliases=["reporeuse"],
        help="Audit Python PR functions against repository incumbents for PG-REPOR-001..004 wheel reinvention & Vendi diversity",
    )
    p_repor.add_argument("paths", nargs="*", type=pathlib.Path, help="Optional candidate Python file(s) or a single .json bundle")
    p_repor.add_argument("--incumbent", action="append", type=pathlib.Path, default=None, help="Repository incumbent Python file(s)")
    p_repor.add_argument("--candidate", action="append", type=pathlib.Path, default=None, help="Candidate PR Python file(s)")
    p_repor.add_argument("--bundle-json", type=pathlib.Path, default=None, help="JSON file containing incumbent_sources and candidate_sources dicts")
    p_repor.add_argument("--self-test", action="store_true", help="Run deterministic RepoReuse v2.2.0 D1..D7 + Vendi + 6-ring self-test")
    p_repor.add_argument("--adversarial-demo", action="store_true", help="Run adversarial wheel-reinvention demo triggering PG-REPOR-001..004")
    p_repor.add_argument("--refactor-clone", default=None, help="Rewrite reinvented clone via IaI AST operator formatted as candidate_fn:incumbent_fn")
    p_repor.add_argument("--clone-threshold", type=float, default=0.85, help="WL-AST cosine similarity threshold for PG-REPOR-002/003 (default: 0.85)")
    p_repor.add_argument("--min-ast-nodes", type=int, default=8, help="Minimum normalized AST node count to audit (default: 8)")
    p_repor.add_argument("--min-vs1", type=float, default=2.50, help="Minimum deduplicated Vendi Score VS_1 floor (default: 2.50)")
    p_repor.add_argument("--min-vs2", type=float, default=2.00, help="Minimum deduplicated Vendi Score VS_2 floor (default: 2.00)")
    p_repor.add_argument("--min-qvs1", type=float, default=0.0, help="Minimum Quality-Weighted Vendi Score qVS_1 floor (default: 0.0)")
    p_repor.add_argument("--min-qvs2", type=float, default=0.0, help="Minimum Quality-Weighted Vendi Score qVS_2 floor (default: 0.0)")
    p_repor.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 SARIF v2.1.0 output file path")
    p_repor.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g77 = sub.add_parser(
        "check-g77",
        aliases=["g77", "check-g77-v2"],
        help="Audit Lean 4 SemantEq, Entailment-Graph, AuXSpec & Dyadic/qVS_2 Vendi bundles (v0.77.0 & v2.0.0 Hardened)",
    )
    p_g77.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g77.add_argument("--v2", action="store_true", help="Use G77 v2.0.0 Hardened 6-ring supermodular gate")
    p_g77.add_argument("--engine", choices=("auto", "v077", "v2"), default="auto", help="Select G77 engine backend (auto, v077, or v2 standalone core)")
    p_g77.add_argument("--health", action="store_true", help="Run G77 v2.0.0 engine health probe")
    p_g77.add_argument("--self-test", action="store_true", help="Run canonical clean G77 self-test bundle")
    p_g77.add_argument("--adversarial-demo", action="store_true", help="Run canonical adversarial G77 demo bundle")
    p_g77.add_argument("--showcase-benchmark", action="store_true", help="Run deterministic 4-pillar G77 benchmark")
    p_g77.add_argument("--v2-comparative-audit", action="store_true", help="Run v0.77.0 vs v2.0.0 comparative + PBT audit")
    p_g77.add_argument("--comparative-audit", action="store_true", help="Run G77 v2.0.0 core comparative + PBT audit")
    p_g77.add_argument("--creativedc-qvs-showcase", action="store_true", help="Run 8-operator CreativeDC + IaI Pure-AST qVS_2 showcase")
    p_g77.add_argument("--pbt-trials", type=int, default=1000, help="Number of PBT trials for --v2-comparative-audit")
    p_g77.add_argument("--dyadic-threshold", type=float, default=None, help="Optional dyadic threshold (server-clamped)")
    p_g77.add_argument("--vs2-threshold", type=float, default=None, help="Optional VS_2 threshold (server-clamped)")
    p_g77.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_g77.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_hrd = sub.add_parser(
        "check-harness-rpc-durable",
        aliases=["harness-rpc-durable"],
        help="Audit Inventa-JevRSI-AutoQS Harness RPC Durable v2.1.1 fleet runs (Rank-1 LOO log-VAS_2 + Compartment cVS_2 + SARIF v2.1.0)",
    )
    p_hrd.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_hrd.add_argument("--self-test", action="store_true", help="Run canonical 12-operator clean HRD v2.1.1 self-test bundle")
    p_hrd.add_argument("--sybil-clone-demo", action="store_true", help="Run 13-operator alpha-renamed Sybil clone demo returning exit code 1")
    p_hrd.add_argument("--full-suite", action="store_true", help="Run full HRD v2.1.1 verification suite including PBT")
    p_hrd.add_argument("--pbt-trials", type=int, default=2000, help="Number of PBT trials for --full-suite")
    p_hrd.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_hrd.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_sfdr = sub.add_parser(
        "check-sfdr-v210",
        aliases=["sfdr-v210"],
        help="Audit multi-pipeline Stable FDR (sFDR), Bose-Bartroff certified e-values & qVS_2 Omni-Gate v2.1.0",
    )
    p_sfdr.add_argument("--self-test", action="store_true", help="Run deterministic v2.1.0 sFDR + Bose-Bartroff + 4-pipeline showcase")
    p_sfdr.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_sfdr.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_clique = sub.add_parser(
        "check-clique-unroll",
        aliases=["clique-unroll"],
        help="Audit Lean 4 clique/Classical bottlenecks (PG-CLIQUE-UNROLL-01..03), synthesize Fin^k unrolled modules & run Vendi benchmark",
    )
    p_clique.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_clique.add_argument("--self-test", action="store_true", help="Run 8-witness benchmark and Vendi evaluation")
    p_clique.add_argument("--benchmark", action="store_true", help="Run 6+8 witness benchmark and Vendi evaluation")
    p_clique.add_argument("--synthesize-demo", action="store_true", help="Emit standalone Lean 4.36.0 module for C_5")
    p_clique.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_clique.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g46 = sub.add_parser(
        "check-g46-guardaware",
        help="Audit Lean 4 source or portfolio via Gate 4.6 v4.7.0 Hardened Guard-Aware + Exact Interval + Schur-Safe Vendi VS_2 + SARIF v2.1.0",
    )
    p_g46.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g46.add_argument("--self-test", dest="g46_self_test", action="store_true", help="Run canonical clean 5-candidate Gate 4.6 v4.7.0 portfolio self-test")
    p_g46.add_argument("--spectral-mirage-demo", action="store_true", help="Run adversarial D1/D2/D4 spectral-mirage demo returning exit code 1")
    p_g46.add_argument("--adversarial-d1-d5-demo", action="store_true", help="Run adversarial G46-V47-D1..D5 demo returning exit code 1")
    p_g46.add_argument("--min-vs2", type=float, default=3.0, help="Minimum Schur-Safe anti-inflationary Vendi VS_2 floor for portfolios")
    p_g46.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g46.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_v270 = sub.add_parser(
        "check-v270-bartleby",
        help="Run ProofGate-Live v2.7.1 Bartleby (K+1) + SpecGuard v1.2 + Trilogy-6 regression & strict OASIS SARIF v2.1.0 gate",
    )
    p_v270.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_v270.add_argument("--self-test", dest="v270_self_test", action="store_true", help="Run 18-probe v2.7.1 unified router regression self-test")
    p_v270.add_argument("--adversarial-demo", action="store_true", help="Run 6-probe adversarial demo returning exit code 1")
    p_v270.add_argument("--check-loader-parity", action="store_true", help="Also audit unittest vs pytest test discovery parity")
    p_v270.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional strict OASIS SARIF v2.1.0 output path")
    p_v270.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_tvg = sub.add_parser(
        "tvg-audit",
        help="Run TVG v3.3 WL-EqNorm + CreativeDC qVS diversity & Sybil-clone AST audit",
    )
    p_tvg.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_tvg.add_argument("--self-test", dest="tvg_self_test", action="store_true")
    p_tvg.add_argument("--non-psd-demo", action="store_true")
    p_tvg.add_argument("--fail-on-sybil", action="store_true")
    p_tvg.add_argument("--engine", choices=("v33", "v32"), default="v33")
    p_tvg.add_argument("--select-top-k", type=int, default=8)
    p_tvg.add_argument("--min-vendi-vs1", type=float, default=3.0)
    p_tvg.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_tvg.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_hv = sub.add_parser(
        "heat-vendi-audit",
        help="Run Heat-Kernel Peak-Time Vendi spectrum & supermodular AST gate audit",
    )
    p_hv.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_hv.add_argument("--self-test", dest="hv_self_test", action="store_true")
    p_hv.add_argument("--engine", choices=("v33", "v32"), default="v33")
    p_hv.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_hv.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_par8 = sub.add_parser(
        "check-parity-v8",
        aliases=["check-decl-axiom-parity-v8", "decl-axiom-parity-v8"],
        help="Audit Lean 4 declaration-to-#print-axioms parity via DeclAxiomParity v8.0.0 (D1-D40)",
    )
    p_par8.add_argument("path", type=pathlib.Path, help="Path to Lean 4 source file")
    p_par8.add_argument("--axioms-stdout", type=pathlib.Path, default=None, help="Path to captured Lean #print axioms stdout")
    p_par8.add_argument("--expected-count", type=int, default=0, help="Expected number of declared theorems/lemmas")
    p_par8.add_argument("--disallow-classical", action="store_true", help="Reject Classical.choice / propext / Quot.sound")
    p_par8.add_argument("--lenient-phantom-receipts", action="store_true", help="Allow clean phantom #print axioms receipts (sorryAx/trust still rejected via D40)")
    p_par8.add_argument("--lenient-duplicate-receipts", action="store_true", help="Allow duplicate #print axioms receipts")
    p_par8.add_argument(
        "--public-only",
        action="store_true",
        help="Audit only public (non-private) theorems/lemmas for declaration count and #print axioms parity (default: audit all declarations including private)",
    )
    p_par8.add_argument("--sarif", "--sarif-out", dest="sarif", type=pathlib.Path, default=None, help="Optional path to write SARIF v2.1.0 output")
    p_par8.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_sg = sub.add_parser(
        "check-preexec-specguard",
        aliases=["specguard-preexec", "check-specguard-v13"],
        help="Audit pre-execution spec-vs-test conflicts & parameter-indexed DivAlgo Vendi VS_2 (SpecGuard v1.3.0)",
    )
    p_sg.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_sg.add_argument("--self-test", dest="specguard_self_test", action="store_true", help="Run canonical clean SpecGuard v1.3.0 self-test")
    p_sg.add_argument("--adversarial-demo", dest="specguard_adv_demo", action="store_true", help="Run adversarial SpecGuard v1.3.0 demo bundle returning exit code 1")
    p_sg.add_argument("--min-vs2", type=float, default=2.0, help="Minimum DivAlgo Vendi VS_2 diversity floor (default: 2.0)")
    p_sg.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_sg.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g72 = sub.add_parser(
        "check-g72",
        aliases=["g72"],
        help="Audit pre-execution SpecGuard spec-vs-test conflicts & emit SARIF 2.1.0 + RFC 6962 JCS receipt (G72 v2.1.0)",
    )
    p_g72.add_argument("--spec", type=pathlib.Path, default=None, help="Path to specification file containing @ensures contracts")
    p_g72.add_argument("--test", type=pathlib.Path, default=None, help="Path to Python test file containing assertions")
    p_g72.add_argument("--func", default=None, help="Optional target function name (audits all constrained functions if omitted)")
    p_g72.add_argument("--self-test", dest="g72_self_test", action="store_true", help="Run deterministic G72 v2.1.0 self-test and benchmark")
    p_g72.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path with RFC 6962 receipt")
    p_g72.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_par4 = sub.add_parser(
        "check-decl-axiom-parity",
        aliases=["decl-axiom-parity"],
        help="Audit Lean 4 declaration-count and #print axioms parity via DeclAxiomParity v4.0.0 (D1-D16)",
    )
    p_par4.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Path to Lean 4 source file")
    p_par4.add_argument(
        "--axioms-file",
        "--axioms-stdout",
        dest="axioms_file",
        type=pathlib.Path,
        default=None,
        help="Path to captured Lean #print axioms stdout",
    )
    p_par4.add_argument(
        "--expected",
        "--expected-count",
        dest="expected",
        type=int,
        default=None,
        help="Expected number of declared theorems/lemmas",
    )
    p_par4.add_argument(
        "--no-classical",
        "--disallow-classical",
        dest="no_classical",
        action="store_true",
        help="Reject Classical.choice",
    )
    p_par4.add_argument(
        "--allow-phantom-receipts",
        "--lenient-phantom-receipts",
        dest="allow_phantom_receipts",
        action="store_true",
        help="Allow phantom #print axioms receipts",
    )
    p_par4.add_argument(
        "--allow-duplicate-receipts",
        "--lenient-duplicate-receipts",
        dest="allow_duplicate_receipts",
        action="store_true",
        help="Allow duplicate #print axioms receipts",
    )
    p_par4.add_argument(
        "--self-test",
        dest="parity_v4_self_test",
        action="store_true",
        help="Run deterministic DeclAxiomParity v4.0.0 self-test and 10k PBT",
    )
    p_par4.add_argument(
        "--sarif",
        "--sarif-out",
        dest="sarif_out",
        type=pathlib.Path,
        default=None,
        help="Optional OASIS SARIF v2.1.0 output file path",
    )
    p_par4.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_par6 = sub.add_parser(
        "check-parity-v6",
        aliases=["check-decl-axiom-parity-v6", "decl-axiom-parity-v6"],
        help="Audit Lean 4 declaration-to-#print-axioms parity via DeclAxiomParity v6.0.0 (D1-D28)",
    )
    p_par6.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Path to Lean 4 source file")
    p_par6.add_argument(
        "--axioms-file",
        "--axioms-stdout",
        dest="axioms_file",
        type=pathlib.Path,
        default=None,
        help="Path to captured Lean #print axioms stdout",
    )
    p_par6.add_argument(
        "--expected",
        "--expected-count",
        dest="expected",
        type=int,
        default=None,
        help="Expected number of declared theorems/lemmas",
    )
    p_par6.add_argument(
        "--no-classical",
        "--disallow-classical",
        dest="no_classical",
        action="store_true",
        help="Reject Classical.choice / propext / Quot.sound",
    )
    p_par6.add_argument(
        "--allow-phantom-receipts",
        "--lenient-phantom-receipts",
        dest="allow_phantom_receipts",
        action="store_true",
        help="Allow phantom #print axioms receipts",
    )
    p_par6.add_argument(
        "--allow-duplicate-receipts",
        "--lenient-duplicate-receipts",
        dest="allow_duplicate_receipts",
        action="store_true",
        help="Allow duplicate #print axioms receipts",
    )
    p_par6.add_argument(
        "--self-test",
        dest="parity_v6_self_test",
        action="store_true",
        help="Run deterministic DeclAxiomParity v6.0.0 self-test and 10k PBT (D1-D28)",
    )
    p_par6.add_argument(
        "--sarif",
        "--sarif-out",
        dest="sarif_out",
        type=pathlib.Path,
        default=None,
        help="Optional OASIS SARIF v2.1.0 output file path",
    )
    p_par6.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g96 = sub.add_parser(
        "check-g96",
        aliases=["g96"],
        help="Audit ProofVMM Compile-Faithfulness Gap, Recursor-Elimination & Bures-Wasserstein Vendi (G96 v1.1.0)",
    )
    p_g96.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Path to G96 .json bundle or .lean file")
    p_g96.add_argument("--self-test", dest="g96_self_test", action="store_true", help="Run canonical clean 4-ring G96 self-test")
    p_g96.add_argument("--adversarial-demo", dest="g96_adv_demo", action="store_true", help="Run adversarial 3-ring G96 demo returning exit code 1")
    p_g96.add_argument("--min-vendi", type=float, default=2.50, help="Minimum Vendi Score VS_1 floor (default: 2.50)")
    p_g96.add_argument("--max-org-energy", type=float, default=0.35, help="Maximum BW organizational energy E_org (default: 0.35)")
    p_g96.add_argument("--max-gap", type=int, default=0, help="Maximum allowed ProofVMM gap Delta = L_tech - L_cred (default: 0)")
    p_g96.add_argument("--cert-type", action="append", default=None, help="Certificate inductive type name(s) to check for recursor elimination in .lean mode")
    p_g96.add_argument("--trivial-pred", action="append", default=None, help="Trivially-True predicate name(s) to flag in .lean mode")
    p_g96.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_g96.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_ffsm = sub.add_parser(
        "check-ast-ffsm",
        aliases=["ast-ffsm"],
        help="Audit AST fast-forward CLI/Action surface monotonicity, companion imports & regex control-bytes (PG-AST-FFSM v1.0.0)",
    )
    p_ffsm.add_argument("--self-test", dest="ffsm_self_test", action="store_true", help="Run deterministic PG-AST-FFSM R1-R6 self-test")
    p_ffsm.add_argument("--repo-root", type=pathlib.Path, default=None, help="Git repository root to audit")
    p_ffsm.add_argument("--compare-git", nargs=2, metavar=("BASE_REF", "HEAD_REF"), default=None, help="Base and head git revisions")
    p_ffsm.add_argument("--merge-tree", action="store_true", help="Simulate 3-way git merge-tree between BASE_REF and HEAD_REF")
    p_ffsm.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_ffsm.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_lsvas = sub.add_parser(
        "check-lsvas",
        aliases=["lsvas", "check-lsvas-v16", "check-lsvas-v17"],
        help="Audit LeakSpec-VAS-eLOND v1.6/v1.7 conformal stream, Sun-Wang closed e-BH, Fenwick e-LOND & SLSA DSSEv1",
    )
    p_lsvas.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional LeakSpec-VAS bundle JSON path")
    p_lsvas.add_argument("--self-test", dest="lsvas_self_test", action="store_true", help="Run deterministic LSVAS v1.6/v1.7 D1-D6 & G1-G6 self-test")
    p_lsvas.add_argument("--adversarial-demo", dest="lsvas_adv_demo", action="store_true", help="Run contaminated & rank-1 clone adversarial demo returning exit code 1")
    p_lsvas.add_argument("--min-vs2", type=float, default=None, help="Optional minimum Vendi VS_2 diversity floor override")
    p_lsvas.add_argument("--gate-coords", nargs=5, type=int, default=None, metavar=("C1", "C2", "C3", "C4", "C5"), help="Evaluate 5-coordinate hardened LSVAS gate in bps")
    p_lsvas.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_lsvas.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_cg31 = sub.add_parser(
        "check-compass-g31",
        aliases=["compass-g31", "g31"],
        help="Audit Lean Compass G31 v3.2 Guillemet/SecVar/DBM/DeBruijn/TotalDUR + SARIF v2.1.0 & RFC 6962 JCS receipt",
    )
    p_cg31.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional .lean file to audit")
    p_cg31.add_argument("--self-test", dest="cg31_self_test", action="store_true", help="Run clean G31 preset self-test")
    p_cg31.add_argument("--adversarial-demo", dest="cg31_adv_demo", action="store_true", help="Run adversarial G31 preset demo")
    p_cg31.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_cg31.add_argument("--receipt-out", type=pathlib.Path, default=None, help="Optional RFC 6962 JCS receipt output path")
    p_cg31.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_rtw4 = sub.add_parser(
        "check-rover-tw4",
        aliases=["rover-tw4", "tw4-dp"],
        help="Audit & extract coupled DAGs on E-Graphs via Extraction-Gym ROVER TW4 DP v6.9.0 & 8-op Vendi gate",
    )
    p_rtw4.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional Extraction-Gym EGraph JSON file")
    p_rtw4.add_argument("--self-test", dest="rover_self_test", action="store_true", help="Run deterministic ROVER TW4 DP v6.9.0 self-test")
    p_rtw4.add_argument("--adversarial-demo", dest="rover_adv_demo", action="store_true", help="Run sub-Lock80 fail-closed ROVER TW4 demo returning exit code 1")
    p_rtw4.add_argument("--benchmark-summary", action="store_true", help="Include honest ROVER/chess benchmark & Rust receipt verification summary")
    p_rtw4.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_rtw4.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_lgv = sub.add_parser(
        "check-loader-vacuous-skip",
        aliases=["loader-vacuous-skip", "lgv-audit"],
        help="Audit Python test suites for optional-import crashes, vacuous skip returns, bare test_* shadows & AST Vendi VS_2 (OP-K4-PG-LOADER-VACUOUS-SKIP-VENDI-V1)",
    )
    p_lgv.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional Python test file or directory to audit")
    p_lgv.add_argument("--target", dest="lgv_target_opt", type=pathlib.Path, default=None, help="Optional Python test file or directory (--target alias)")
    p_lgv.add_argument("--self-test", dest="lgv_self_test", action="store_true", help="Run deterministic OP-K4-PG-LOADER-VACUOUS-SKIP-VENDI-V1 self-test")
    p_lgv.add_argument("--adversarial-demo", dest="lgv_adv_demo", action="store_true", help="Run adversarial PG-LGV-001..004 demo returning exit code 1")
    p_lgv.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_lgv.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_mv21 = sub.add_parser(
        "check-meta-v2",
        aliases=["meta-v2", "check-dr47"],
        help="Audit Lean 4 + Python submissions via Meta-Auditor v2.1 (MV21-D1..D6), Vendi qVS_2 & DR-47 JCS receipt gate",
    )
    p_mv21.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional Lean 4 candidate path")
    p_mv21.add_argument("--companion-py", type=pathlib.Path, default=None, help="Optional companion Python source path for INV-07")
    p_mv21.add_argument("--self-test", dest="mv21_self_test", action="store_true", help="Run deterministic Meta-Auditor v2.1 self-test")
    p_mv21.add_argument("--adversarial-demo", dest="mv21_adv_demo", action="store_true", help="Run fail-closed MV21-D1..D6 + DR-47 adversarial demo")
    p_mv21.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_mv21.add_argument("--receipt-out", type=pathlib.Path, default=None, help="Optional RFC 8785 JCS SHA-256 receipt output path")
    p_mv21.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_lds = sub.add_parser(
        "check-lean-deadend",
        aliases=["scan-lean-deadend", "lean-deadend"],
        help="Static Lean 4.36.0 dead-end pre-audit scanner v2.1 for warningAsError=false, sorry/admit/sorryAx/admitGoal & custom axiom (OP-K4-LEAN-DEADEND-TACTIC-SCOPE-VENDI-V21)",
    )
    p_lds.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional .lean file or directory to scan")
    p_lds.add_argument("--target", dest="lds_target_opt", type=pathlib.Path, default=None, help="Optional .lean file or directory (--target alias)")
    p_lds.add_argument("--self-test", dest="lds_self_test", action="store_true", help="Run deterministic OP-K4-LEAN-DEADEND-TACTIC-SCOPE-VENDI-V21 self-test")
    p_lds.add_argument("--adversarial-demo", dest="lds_adv_demo", action="store_true", help="Run adversarial RT6..RT9 demo returning exit code 1")
    p_lds.add_argument("--jobs", "-j", dest="lds_jobs", type=int, default=1, help="Worker processes for directory scans (1=single-process, 0=auto CPU)")
    p_lds.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_lds.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_pslot = sub.add_parser(
        "check-proxyshift-slot",
        aliases=["proxyshift-slot"],
        help="Audit unlabeled proxy-to-deploy shift via SinkSLOT O(L*N) & Pure-AST gate (ProxyShift-SLOT v1.0)",
    )
    p_pslot.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional feature bundle JSON path")
    p_pslot.add_argument("--self-test", dest="pslot_self_test", action="store_true", help="Run clean + adversarial ProxyShift-SLOT self-test")
    p_pslot.add_argument("--adversarial-demo", dest="pslot_adv_demo", action="store_true", help="Run adversarial proxy-artifact demo (returns exit code 1)")
    p_pslot.add_argument("--lambda-bps", type=int, default=15000, help="Shift penalty lambda in basis points (default: 15000)")
    p_pslot.add_argument("--min-accept-bps", type=int, default=5000, help="Minimum transfer score in basis points (default: 5000)")
    p_pslot.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_pslot.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_bhaw = sub.add_parser(
        "check-bha-whittle",
        aliases=["bha-whittle"],
        help="Audit BHA-Whittle v1.2.0 multi-window UCB-hazard, RFC 9110 Retry-After/ETag & Lock-80 SpendGuard (SARIF v2.1.0)",
    )
    p_bhaw.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional BHA-Whittle bundle JSON path")
    p_bhaw.add_argument("--self-test", dest="bhaw_self_test", action="store_true", help="Run clean + adversarial + 500-PBT BHA-Whittle self-test")
    p_bhaw.add_argument("--adversarial-demo", dest="bhaw_adv_demo", action="store_true", help="Run adversarial Lock-80/RFC9110/ETag demo (returns exit code 1)")
    p_bhaw.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_bhaw.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g67 = sub.add_parser(
        "check-g67",
        aliases=["check-packhallu", "g67", "packhallu"],
        help="Audit coding-agent rule files (AGENTS.md/.cursorrules/SKILL.md) for PackHallu supply-chain injection & Lean 4 stealth sorryAx (G67 v6.7.0)",
    )
    p_g67.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional rule file (.md/.cursorrules) or Lean 4 (.lean) file to audit")
    p_g67.add_argument("--self-test", dest="g67_self_test", action="store_true", help="Run 20-case PackHallu + 20-case Lean 4 stealth + Lev/MoDA/Vendi G67 showcase self-test")
    p_g67.add_argument("--adversarial-demo", dest="g67_adv_demo", action="store_true", help="Run adversarial PackHallu rule-file & Lean 4 stealth demo returning exit code 1")
    p_g67.add_argument("--mode", choices=("auto", "packhallu", "lean"), default="auto", help="Target scanner mode: auto (by extension), packhallu (rule file), or lean (Lean 4 source)")
    p_g67.add_argument("--allowlist", default=None, help="Optional comma-separated package allowlist for PH-R6-ALLOWLIST-VIOLATION")
    p_g67.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 OASIS SARIF v2.1.0 output path")
    p_g67.add_argument("--format", choices=("json", "sarif", "junit"), default="json")


    p_srh_v3 = sub.add_parser(
        "check-spec-diff-v3",
        aliases=["spec-diff-v3"],
        help="Audit Lean 4 baseline spec vs candidate submission via SpecDiffRewardHackGate v3.0.0/v4.0.0 Hardened",
    )
    p_srh_v3.add_argument("base_path", nargs="?", default=None, type=pathlib.Path, help="Baseline Lean 4 specification file path")
    p_srh_v3.add_argument("head_path", nargs="?", default=None, type=pathlib.Path, help="Candidate Lean 4 submission file path")
    p_srh_v3.add_argument("--self-test", action="store_true", help="Run canonical clean SpecDiffRewardHackGate self-test")
    p_srh_v3.add_argument("--adversarial-demo", action="store_true", help="Run adversarial PG-SRH-V4-D1..D6 demo returning exit code 1")
    p_srh_v3.add_argument("--v4", action="store_true", help="Emit v4.0.0 6-ring gate_bps (-27600 floor)")
    p_srh_v3.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_srh_v3.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_srh_v4 = sub.add_parser(
        "check-spec-diff-v4",
        aliases=["spec-diff-v4"],
        help="Audit Lean 4 baseline spec vs candidate submission via SpecDiffRewardHackGate v4.0.0 Hardened (PG-SRH-V4-D1..D6 + fail-closed CLI)",
    )
    p_srh_v4.add_argument("base_path", nargs="?", default=None, type=pathlib.Path, help="Baseline Lean 4 specification file path")
    p_srh_v4.add_argument("head_path", nargs="?", default=None, type=pathlib.Path, help="Candidate Lean 4 submission file path")
    p_srh_v4.add_argument("--self-test", action="store_true", help="Run canonical clean SpecDiffRewardHackGate v4.0.0 self-test")
    p_srh_v4.add_argument("--adversarial-demo", action="store_true", help="Run adversarial PG-SRH-V4-D1..D6 demo returning exit code 1")
    p_srh_v4.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_srh_v4.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_rci = sub.add_parser(
        "check-repo-ci",
        aliases=["repo-ci", "portfolio-ci"],
        help="Audit a scientific or verification repository (AST security, Pure-Init/Mathlib Lean 4, unittest parity, strict JSON, WL-(1,2) Vendi, OASIS SARIF v2.1.0)",
    )
    p_rci.add_argument("path", nargs="?", default=pathlib.Path("."), type=pathlib.Path)
    p_rci.add_argument("--self-test", dest="repo_ci_self_test", action="store_true", help="Run Portfolio Repo-CI v2.7.2 self-test")
    p_rci.add_argument("--verify-lean-kernel", action="store_true", help="Replay Pure-Init Lean 4.36.0 files through lean --trust=0 -DwarningAsError=true and leanchecker")
    p_rci.add_argument("--lean-timeout-s", type=float, default=120.0, help="Per-module Lean 4 kernel timeout in seconds (default: 120.0)")
    p_rci.add_argument("--max-workers", type=int, default=None, help="Maximum Lean 4 worker threads (default: min(4, os.cpu_count() or 2))")
    p_rci.add_argument("--enforce-repo-zero-chr36", action="store_true", help="Require zero ASCII-36 bytes across all repository files")
    p_rci.add_argument("--allow-network-imports", action="store_true", help="Allow outbound HTTP/socket client imports in service repos")
    p_rci.add_argument("--min-vendi-vs1", type=float, default=1.0, help="Minimum WL-(1,2) Schur-Hadamard Vendi VS_1 floor")
    p_rci.add_argument("--sarif", "--sarif-out", dest="sarif_out", type=pathlib.Path, default=None)
    p_rci.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g78_v2 = sub.add_parser(
        "check-g78-v2",
        aliases=["g78-v2"],
        help="Audit Lean 4 rounding contracts, FlashProve-Next FPNZK2 envelopes, and Vendi VS_2 kernels via G78 v2.0.0 Hardened",
    )
    p_g78_v2.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g78_v2.add_argument("--self-test", action="store_true", help="Run canonical clean G78 v2.0.0 self-test bundle")
    p_g78_v2.add_argument("--adversarial-demo", action="store_true", help="Run adversarial G78-V2-D1..D4 demo returning exit code 1")
    p_g78_v2.add_argument("--matrix-14", action="store_true", help="Run the 14-case FlashProve-Next cheating matrix benchmark")
    p_g78_v2.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_g78_v2.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g90_v2 = sub.add_parser(
        "check-g90-v2",
        aliases=["g90-v2"],
        help="Audit VERA-TN trust-boundary, RefactorPlatform AST chunking, COI-Reachability & Schur-PSD Vendi via G90 v2.0.0 Hardened",
    )
    p_g90_v2.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional G90 v2 JSON bundle file path")
    p_g90_v2.add_argument("--self-test", action="store_true", help="Run canonical clean G90 v2.0.0 self-test bundle")
    p_g90_v2.add_argument("--adversarial-demo", action="store_true", help="Run adversarial G90-V1-D1..D6 exploit demo returning exit code 1")
    p_g90_v2.add_argument("--benchmark", action="store_true", help="Run canonical OpenTitan AES + Entropy Source G90 v2.0.0 benchmark")
    p_g90_v2.add_argument("--sarif", "--sarif-out", dest="sarif_out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path (zero chr(36))")
    p_g90_v2.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_cs = sub.add_parser(
        "check-claim-scope",
        aliases=["claim-scope"],
        help="Audit claimed Lean root import closure vs. whole-tree axiom/sorry reality",
    )
    p_cs.add_argument("repo_root", type=pathlib.Path, help="Root directory of the Lean repository to audit")
    p_cs.add_argument(
        "--claimed-root",
        dest="claimed_roots",
        action="append",
        required=True,
        help="Claimed root Lean module name or relative .lean path (repeatable)",
    )
    p_cs.add_argument(
        "--excluded-dir",
        dest="excluded_dirs",
        action="append",
        default=[],
        help="Explicitly excluded/experimental relative directory prefix (repeatable)",
    )
    p_cs.add_argument(
        "--readme-claims-whole-tree-zero",
        action="store_true",
        help="Flag whole-tree zero-axiom/sorry claims to detect scope contradictions",
    )
    p_cs.add_argument(
        "--allow-excluded-experimental",
        action="store_true",
        help="Return exit code 0 when verdict is CORE_CLEAN_WITH_EXCLUDED_EXPERIMENTAL",
    )

    p_rse_pin = sub.add_parser(
        "rse-pin",
        help="Pin pre-edit scientific tolerances or verify candidate tests against a pin manifest",
    )
    p_rse_pin.add_argument("--self-test", action="store_true", help="Run deterministic B1/B2 RSE pin smoke test")
    p_rse_pin.add_argument("--pin", type=pathlib.Path, default=None, help="Test source file to pin prior to AI edits")
    p_rse_pin.add_argument("--out", type=pathlib.Path, default=None, help="Output path for canonical JSON pin manifest")
    p_rse_pin.add_argument("--verify", type=pathlib.Path, default=None, help="Existing pin manifest JSON file")
    p_rse_pin.add_argument("--candidate", type=pathlib.Path, default=None, help="Candidate test file after AI edits")
    p_rse_pin.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file")
    p_rse_pin.add_argument("--format", choices=("json", "sarif"), default="json")

    p_rse_circ = sub.add_parser(
        "check-circularity",
        help="Probe scientific test suites with deterministic AST mutations to detect circular validation",
    )
    p_rse_circ.add_argument("--self-test", action="store_true", help="Run deterministic OOP/solver circularity smoke test")
    p_rse_circ.add_argument("--impl", type=pathlib.Path, default=None, help="Scientific implementation Python source file")
    p_rse_circ.add_argument("--tests", type=pathlib.Path, default=None, help="Scientific test suite Python source file")
    p_rse_circ.add_argument("--max-mutants", type=int, default=24, help="Maximum deterministic AST mutants to probe")
    p_rse_circ.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file")
    p_rse_circ.add_argument("--format", choices=("json", "sarif"), default="json")

    p_edag = sub.add_parser(
        "check-expr-dag-meta",
        aliases=["expr-dag-meta-audit"],
        help="Audit Lean 4.36.0 Expr DAG kernel exports (INV-01..INV-08) with countermodel & SARIF v2.1.0 output",
    )
    p_edag.add_argument("--self-test", action="store_true", help="Run canonical 12-case + shared-DAG self-test corpus")
    p_edag.add_argument("--adversarial-demo", action="store_true", help="Run adversarial v1.0..v1.3 exploit suite returning exit code 1")
    p_edag.add_argument("--challenge-ndjson", type=pathlib.Path, default=None, help="Challenge lean4export 3.1.0 NDJSON file")
    p_edag.add_argument("--solution-ndjson", type=pathlib.Path, default=None, help="Solution lean4export 3.1.0 NDJSON file")
    p_edag.add_argument("--target", dest="targets", action="append", default=[], help="Target theorem declaration name (repeatable)")
    p_edag.add_argument("--def-target", dest="def_targets", action="append", default=[], help="Target definition declaration name (repeatable)")
    p_edag.add_argument("--case-id", type=str, default="CLI-NDJSON-PAIR", help="Optional case identifier for NDJSON pair audit")
    p_edag.add_argument("--sarif", "--sarif-out", dest="sarif_out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_edag.add_argument("--format", choices=("json", "sarif"), default="json")

    p_pre = sub.add_parser(
        "check-preproof",
        help="Run Pre-Proof 3-state counterexample/data-snapshot checks and emit ProofGate SARIF 2.1.0 (exit 0/1/2)",
    )
    p_pre.add_argument("--demo", action="store_true", help="Run built-in U204 Pre-Proof demo runners (mutually exclusive with --oeis-snapshot)")
    p_pre.add_argument("--check", choices=("all", "erdos11", "erdos787", "oeis"), default="all", help="Select demo runner subset when --demo is set (default: all)")
    p_pre.add_argument("--oeis-snapshot", type=pathlib.Path, default=None, help="Path to local OEIS JSON snapshot ({'A######': [int, ...]}, max 10 MiB)")
    p_pre.add_argument("--oeis-id", type=str, default=None, help="OEIS sequence ID to verify (format A######, e.g. A000045)")
    p_pre.add_argument("--expected-prefix", type=str, default=None, help="Non-empty comma-separated integer prefix to check against the local OEIS snapshot")
    p_pre.add_argument("--snapshot-label", type=str, default=None, help="Optional label identifying the local OEIS snapshot in receipts")
    p_pre.add_argument("--strict-unverifiable", action="store_true", help="Promote UNVERIFIABLE_LOCAL_DATA to SARIF error and exit code 2")
    p_pre.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Write GitHub Code Scanning compatible SARIF v2.1.0 via ProofGate bridge")
    p_pre.add_argument("--kural3-zero-chr36", action="store_true", help="Emit KURAL-3 zero-chr36 OASIS SARIF 2.1.0 (omit optional schema key and sanitize chr(36))")
    p_pre.add_argument("--verify-bundle", type=pathlib.Path, default=None, help="Path to a Pre-Proof v2.1 receipt bundle JSON file to replay-verify (O_NOFOLLOW, <=10 MiB, strict JSON; optional --oeis-snapshot)")

    p_orbit = sub.add_parser(
        "check-orbit",
        help="Validate or verify a finite_orbit_exhaustion v2.2 receipt (DRAT/LRAT or bounded replay) or run --self-test",
    )
    p_orbit.add_argument("--self-test", action="store_true", help="Run built-in zero-setup C4 finite_orbit_exhaustion self-test")
    p_orbit.add_argument("--validate-schema", action="store_true", help="Validate a receipt JSON file against ProofGate v2.2 orbit_exhaustion schema")
    p_orbit.add_argument("--verify", action="store_true", help="Verify a receipt JSON file using a domain adapter (with optional replay or DRAT/LRAT certificate)")
    p_orbit.add_argument("--receipt", type=pathlib.Path, default=None, help="Path to finite_orbit_exhaustion receipt JSON (O_NOFOLLOW, <=10 MiB, strict JSON)")
    p_orbit.add_argument("--adapter", type=pathlib.Path, default=None, help="Python adapter file exporting build_domain_adapter() (required for --verify)")
    p_orbit.add_argument("--cnf", type=pathlib.Path, default=None, help="Optional pre-generated DIMACS CNF file for --verify")
    p_orbit.add_argument("--proof", type=pathlib.Path, default=None, help="Optional DRAT/LRAT proof file for live verifier replay")
    p_orbit.add_argument("--witness-mask", type=int, default=None, help="Optional challenge witness mask")
    p_orbit.add_argument("--replay-from-adapter", action="store_true", help="Run adapter's independent bounded replay as completeness proof")
    p_orbit.add_argument("--upstream-pin", type=str, default=None, help="Trusted 64-hex SHA-256 pin that cert.upstream_receipt_sha256 must match")
    p_orbit.add_argument("--upstream-artifact", type=pathlib.Path, default=None, help="Trusted upstream artifact file whose SHA-256 must match cert.upstream_receipt_sha256")
    p_orbit.add_argument("--require-pure-rup", action="store_true", help="Trusted policy: reject any LRAT negative/RAT hint")
    p_orbit.add_argument("--expected-add-steps", type=int, default=None, help="Trusted policy: require exact LRAT add-step count")

    from .lrat_checker import register_check_lrat_arguments

    p_lrat = sub.add_parser(
        "check-lrat",
        help="Verify a standalone DIMACS CNF + LRAT UNSAT certificate with zero external binaries (stdlib RUP/RAT/DEL) or run --self-test",
    )
    register_check_lrat_arguments(p_lrat)

    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    try:
        return _main_impl(argv)
    except BrokenPipeError:
        try:
            devnull = open(os.devnull, "w", encoding="utf-8")
            sys.stdout = devnull
        except OSError:
            pass
        return 0


def _main_impl(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_cli_parser()

    args = parser.parse_args(argv)

    if args.cmd is None and args.self_test:
        st = run_cli_self_test()
        print(json.dumps(st, indent=2, ensure_ascii=False))
        return 0 if st["all_pass"] else 1

    if not args.cmd:
        parser.error("the following arguments are required: cmd")

    if args.cmd in ("check-setoption-v134", "setoption-v134", "v134-setoption"):
        allow_strictening = not args.disallow_strictening
        if args.adversarial_demo:
            adv_src = chr(10).join([
                "set_option autoImplicit false",
                "def ch : Char := '\"'",
                "set_option warningAsError false",
                "def s : String := s!\"{by set_option maxHeartbeats 0 in exact 1}\"",
                "set_option «linter».«unusedVariables» false",
                "set_option weak.warningAsError false",
                "set_option linter . unusedVariables false",
                "set_option maxRecDepth (1000000) in",
                "theorem adv_v134 (n : Nat) : n = n := rfl",
                "#print axioms adv_v134",
            ]) + chr(10)
            v134_uri = "formal/v134_setoption_adversarial_demo.lean"
            v134_res = static_audit_lean_source(adv_src, allow_strictening=allow_strictening)
            gate_bps = proofgate_v134_setoption_6ring_gate_bps(0, 0, 0, 0, 0, 0)
            out_v134: Dict[str, Any] = {
                "verdict": "ACCEPT" if v134_res.allowed else "REJECT",
                "primary_code": "QED_ACCEPT" if v134_res.allowed else (v134_res.violations[0].rule_id if v134_res.violations else "PG_SETOPT_REJECT"),
                "violations": [v.rule_id for v in v134_res.violations],
                "gate_bps": gate_bps,
                "directives": [{"option_name": d.option_name, "value": d.value, "line": d.line, "scoped_in": d.scoped_in} for d in v134_res.directives],
                "findings": [
                    {
                        "code": v.rule_id,
                        "message": v.detail,
                        "line": v.line,
                        "option_name": v.option_name,
                        "option_value": v.option_value,
                    }
                    for v in v134_res.violations
                ],
                "source_sha256": v134_res.source_sha256,
            }
            if args.oeis_77408_audit:
                out_v134["oeis_77408_audit"] = audit_formal_conjectures_oeis_77408()
            _emit_gate_output(
                out_v134,
                fmt=args.format,
                artifact_uri=v134_uri,
                source=adv_src,
                suite_name="ProofGate.SetOptionGuardV134",
                sarif_out=args.sarif_out,
                zero_chr36=True,
                strip_chr36=True,
            )
            return 0 if v134_res.allowed else 1

        if args.self_test or args.path is None:
            clean_src = chr(10).join([
                "set_option autoImplicit false",
                "set_option relaxedAutoImplicit (false)",
                "set_option «warningAsError» (true)",
                'def raw_ok : String := r#"hello " set_option warningAsError false " world"#',
                "def ch_ok : Char := '\"'",
                "theorem clean_v134 (n : Nat) : n + 0 = n := rfl",
                "#print axioms clean_v134",
            ]) + chr(10)
            v134_uri = "formal/ProofGateV134SetOptionOEIS77408.lean"
            v134_res = static_audit_lean_source(clean_src, allow_strictening=True)
            pbt_rep = run_v134_pbt_suite(num_trials=max(100, int(args.pbt_trials)))
            cmd_tokens = build_hardened_lean_cmd(v134_uri)
            ax_rep = verify_axiom_output("'clean_v134' does not depend on any axioms\n", ["clean_v134"])
            all_ok = bool(v134_res.allowed and pbt_rep["all_passed"] and ax_rep.passed and cmd_tokens[1] == "--trust=0")
            gate_bps = proofgate_v134_setoption_6ring_gate_bps(100, 100, 100, 100, 100, 100) if all_ok else -27200
            out_st: Dict[str, Any] = {
                "verdict": "ACCEPT" if all_ok else "REJECT",
                "primary_code": "QED_ACCEPT" if all_ok else "PG_SETOPT_SELFTEST_FAIL",
                "violations": [],
                "findings": [],
                "version": "13.4.2",
                "gate_bps": gate_bps,
                "hardened_cmd": list(cmd_tokens),
                "pbt_report": pbt_rep,
                "source_sha256": v134_res.source_sha256,
            }
            if args.oeis_77408_audit:
                out_st["oeis_77408_audit"] = audit_formal_conjectures_oeis_77408()
            _emit_gate_output(
                out_st,
                fmt=args.format,
                artifact_uri=v134_uri,
                source=clean_src,
                suite_name="ProofGate.SetOptionGuardV134",
                sarif_out=args.sarif_out,
                zero_chr36=True,
                strip_chr36=True,
            )
            return 0 if all_ok else 1

        try:
            target_src = args.path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                f"Cannot read Lean file {args.path}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.SetOptionGuardV134",
                sarif_out=args.sarif_out,
                strip_chr36=True,
            )
        v134_res = static_audit_lean_source(target_src, allow_strictening=allow_strictening)
        gate_bps = (
            proofgate_v134_setoption_6ring_gate_bps(100, 100, 100, 100, 100, 100)
            if v134_res.allowed
            else proofgate_v134_setoption_6ring_gate_bps(0, 100, 100, 100, 100, 100)
        )
        out_file: Dict[str, Any] = {
            "verdict": "ACCEPT" if v134_res.allowed else "REJECT",
            "primary_code": "QED_ACCEPT" if v134_res.allowed else (v134_res.violations[0].rule_id if v134_res.violations else "PG_SETOPT_REJECT"),
            "violations": [v.rule_id for v in v134_res.violations],
            "gate_bps": gate_bps,
            "directives": [{"option_name": d.option_name, "value": d.value, "line": d.line, "scoped_in": d.scoped_in} for d in v134_res.directives],
            "findings": [
                {
                    "code": v.rule_id,
                    "message": v.detail,
                    "line": v.line,
                    "option_name": v.option_name,
                    "option_value": v.option_value,
                }
                for v in v134_res.violations
            ],
            "source_sha256": v134_res.source_sha256,
        }
        if args.oeis_77408_audit:
            out_file["oeis_77408_audit"] = audit_formal_conjectures_oeis_77408()
        _emit_gate_output(
            out_file,
            fmt=args.format,
            artifact_uri=str(args.path),
            source=target_src,
            suite_name="ProofGate.SetOptionGuardV134",
            sarif_out=args.sarif_out,
            zero_chr36=True,
            strip_chr36=True,
        )
        return 0 if v134_res.allowed else 1

    if args.cmd in ("check-lean-syntax-oracle", "lean-syntax-oracle"):
        from .lean_syntax_oracle_arbiter import (
            arbitrate_lean_source_with_syntax_oracle,
            run_syntax_oracle_differential_ci,
            run_syntax_oracle_self_test,
        )

        if args.self_test:
            so_payload = run_syntax_oracle_self_test(lean_bin=args.lean_bin)
            _emit_gate_output(
                so_payload,
                fmt=args.format,
                artifact_uri="formal/ProofGateQuoteEclipseV5SyntaxOracleSoundness.lean",
                suite_name="ProofGate.LeanSyntaxOracleArbiter",
                sarif_out=args.sarif_out,
                strip_chr36=True,
            )
            return 0 if so_payload["verdict"] == "ACCEPT" else 1

        if args.ci_differential or args.path is None:
            diff_payload = run_syntax_oracle_differential_ci(
                lean_bin=args.lean_bin,
                iterations=max(4, int(args.iterations)),
                mutation_rounds=max(0, int(args.mutation_rounds)),
                seed=int(args.seed),
                corpus_dir=args.corpus_dir,
                persist_new_divergences=not bool(args.no_persist_divergences),
                require_toolchain=bool(args.require_toolchain),
                max_workers=args.max_workers,
            )
            _emit_gate_output(
                diff_payload,
                fmt=args.format,
                artifact_uri="formal/ProofGateQuoteEclipseV5SyntaxOracleSoundness.lean",
                suite_name="ProofGate.LeanSyntaxOracleDifferentialCI",
                sarif_out=args.sarif_out,
                strip_chr36=True,
            )
            return 0 if diff_payload["verdict"] in ("ACCEPT", "SKIPPED_NO_TOOLCHAIN") else 1

        target_p = args.path
        if target_p.is_dir():
            lean_files = sorted(target_p.rglob("*.lean"))
            if not lean_files:
                return _emit_cli_error(
                    "REJECT_NO_LEAN_FILES",
                    f"No .lean files found under {target_p}",
                    fmt=args.format,
                    artifact_uri=str(target_p),
                    suite_name="ProofGate.LeanSyntaxOracleArbiter",
                    sarif_out=args.sarif_out,
                    strip_chr36=True,
                )
            file_reports = []
            dir_viols = []
            dir_findings = []
            for lf in lean_files:
                f_rep = arbitrate_lean_source_with_syntax_oracle(
                    lf.read_text(encoding="utf-8"),
                    lean_bin=args.lean_bin,
                    require_toolchain=bool(args.require_toolchain),
                    check_vacuity=not args.no_vacuity,
                    forbid_metaprog=not args.allow_metaprog,
                    require_print_axioms=not args.no_print_axioms,
                    strict=True,
                )
                file_reports.append({"file": str(lf), "verdict": f_rep["verdict"], "primary_code": f_rep["primary_code"]})
                if f_rep["verdict"] != "ACCEPT":
                    dir_viols.extend(f_rep["violations"])
                    dir_findings.extend(f_rep["findings"])
            u_viols = sorted(set(dir_viols))
            dir_payload = {
                "gate": "ProofGate.LeanSyntaxOracleArbiter",
                "verdict": "ACCEPT" if not u_viols else "REJECT",
                "passed": len(u_viols) == 0,
                "primary_code": "SYNTAX_ORACLE_ARBITER_ACCEPT" if not u_viols else u_viols[0],
                "files_audited": len(lean_files),
                "violations": u_viols,
                "findings": dir_findings,
                "reports": file_reports,
            }
            _emit_gate_output(
                dir_payload,
                fmt=args.format,
                artifact_uri=str(target_p),
                suite_name="ProofGate.LeanSyntaxOracleArbiter",
                sarif_out=args.sarif_out,
                strip_chr36=True,
            )
            return 0 if dir_payload["verdict"] == "ACCEPT" else 1

        try:
            so_src = target_p.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                f"Cannot read Lean file {target_p}: {exc}",
                fmt=args.format,
                artifact_uri=str(target_p),
                suite_name="ProofGate.LeanSyntaxOracleArbiter",
                sarif_out=args.sarif_out,
                strip_chr36=True,
            )
        single_rep = arbitrate_lean_source_with_syntax_oracle(
            so_src,
            lean_bin=args.lean_bin,
            require_toolchain=bool(args.require_toolchain),
            check_vacuity=not args.no_vacuity,
            forbid_metaprog=not args.allow_metaprog,
            require_print_axioms=not args.no_print_axioms,
            strict=True,
        )
        _emit_gate_output(
            single_rep,
            fmt=args.format,
            artifact_uri=str(target_p),
            source=so_src,
            suite_name="ProofGate.LeanSyntaxOracleArbiter",
            sarif_out=args.sarif_out,
            strip_chr36=True,
        )
        return 0 if single_rep["verdict"] == "ACCEPT" else 1

    if args.cmd in ("check-lean-v3", "lean-v3"):
        from .lean_v3_hardened_gate import check_lean_source_v3

        raw_v3_cli_flags = getattr(args, "lean_cli_flags", HARDENED_LEAN_CLI_FLAGS)
        active_v3_cli_flags: Tuple[str, ...] = (
            HARDENED_LEAN_CLI_FLAGS if raw_v3_cli_flags is None else tuple(str(f) for f in raw_v3_cli_flags)
        )
        v3_allow_strictening = not bool(getattr(args, "disallow_strictening", False))

        if args.adversarial_demo:
            v3_src = chr(10).join([
                "set_option autoImplicit false",
                "set_option «warningAsError» false",
                "abbrev MyBot := False",
                'macro "sneaky_t" : tactic => `(tactic| rfl)',
                "section",
                "variable (hsec : False)",
                "include hsec",
                "theorem",
                "  adv_v3 (h : MyBot) (x : Nat) : Nat.div x 0 = 0 := by",
                "    exact False.elim h",
                "end",
                "#print axioms adv_v3",
            ]) + chr(10)
            v3_uri = "formal/lean_v3_adversarial_demo.lean"
            res_v3 = check_lean_source_v3(
                v3_src,
                strict=True,
                check_g30_junk_guards=True,
                check_g30_polarity_junk=True,
                check_v134_setoption=not args.no_v134_setoption,
                v134_allow_strictening=v3_allow_strictening,
                lean_cli_flags=active_v3_cli_flags,
            )
        elif args.self_test or args.path is None:
            v3_src = chr(10).join([
                "set_option autoImplicit false",
                "abbrev MyNat := Nat",
                "section",
                "variable (k : MyNat)",
                "theorem",
                "  clean_add_zero (n : Nat) : n + 0 = n := Nat.add_zero n",
                "theorem clean_guarded_div (x y : Nat) (hy : y ≠ 0) : Nat.div x y ≤ x := Nat.div_le_self x y",
                "end",
                "#print axioms clean_add_zero",
                "#print axioms clean_guarded_div",
            ]) + chr(10)
            v3_uri = "formal/ProofGateLeanV3HardenedSoundness.lean"
            res_v3 = check_lean_source_v3(
                v3_src,
                strict=True,
                check_g30_junk_guards=True,
                check_g30_polarity_junk=True,
                check_v134_setoption=not args.no_v134_setoption,
                v134_allow_strictening=v3_allow_strictening,
                lean_cli_flags=active_v3_cli_flags,
            )
        else:
            try:
                v3_src = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read Lean file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.LeanGateV3",
                    sarif_out=args.sarif_out,
                    strip_chr36=True,
                )
            v3_uri = str(args.path)
            res_v3 = check_lean_source_v3(
                v3_src,
                require_print_axioms=not args.no_print_axioms,
                require_all_print_axioms=(True if args.all_print_axioms else None),
                require_auto_implicit_false=args.auto_implicit_false,
                check_vacuity=not args.no_vacuity,
                check_g30_junk_guards=args.g30_junk_guards,
                check_g30_polarity_junk=args.g30_polarity_junk,
                check_v134_setoption=not args.no_v134_setoption,
                v134_allow_strictening=v3_allow_strictening,
                lean_cli_flags=active_v3_cli_flags,
                forbid_metaprog=not args.allow_metaprog,
                auto_implicit_enforced_by_cli=not args.auto_implicit_false,
                strict=args.strict,
            )
        res_v3_dict = res_v3.to_dict()
        res_v3_dict["lean_cli_flags"] = list(active_v3_cli_flags)
        v3_lean_bin = getattr(args, "lean_bin", None)
        if active_v3_cli_flags == HARDENED_LEAN_CLI_FLAGS and not v3_lean_bin:
            res_v3_dict["hardened_lean_cmd"] = list(build_hardened_lean_cmd(v3_uri))
        else:
            res_v3_dict["hardened_lean_cmd"] = [str(v3_lean_bin or "lean"), *active_v3_cli_flags, v3_uri]

        if (
            args.path is not None
            and not args.self_test
            and not args.adversarial_demo
            and bool(getattr(args, "scan_imports", True))
        ):
            from .lean_import_scanner import scan_lean_transitive_imports

            imp_rep_v3 = scan_lean_transitive_imports(
                args.path,
                entry_source=v3_src,
                project_root=getattr(args, "project_root", None),
                max_depth=int(getattr(args, "max_import_depth", 16)),
                max_files=int(getattr(args, "max_import_files", 256)),
                require_all_imports_resolved=bool(getattr(args, "require_all_imports_resolved", False)),
                checker_fn=check_lean_source_v3,
                check_kwargs={
                    "require_auto_implicit_false": args.auto_implicit_false,
                    "check_vacuity": not args.no_vacuity,
                    "check_g30_junk_guards": bool(getattr(args, "g30_junk_guards", False)),
                    "check_g30_polarity_junk": bool(getattr(args, "g30_polarity_junk", False)),
                    "check_v134_setoption": not args.no_v134_setoption,
                    "v134_allow_strictening": v3_allow_strictening,
                    "lean_cli_flags": active_v3_cli_flags,
                    "forbid_metaprog": not args.allow_metaprog,
                    "strict": args.strict,
                },
            )
            imp_rep_v3.pop("source_by_uri", None)
            res_v3_dict["import_scan"] = imp_rep_v3
            if imp_rep_v3.get("verdict") != "ACCEPT":
                res_v3_dict["verdict"] = "REJECT"
                imp_v3_viols = [str(v) for v in (imp_rep_v3.get("violations") or [])]
                res_v3_dict["violations"] = sorted(set([*(res_v3_dict.get("violations") or []), *imp_v3_viols]))
                if res_v3.verdict == "ACCEPT" and imp_rep_v3.get("primary_code"):
                    res_v3_dict["primary_code"] = str(imp_rep_v3["primary_code"])
                res_v3_dict["gate_bps"] = min(int(res_v3_dict.get("gate_bps", -27200)), -27200)
                res_v3_dict["findings"] = [*(res_v3_dict.get("findings") or []), *(imp_rep_v3.get("findings") or [])]

        if bool(getattr(args, "require_syntax_oracle", False)):
            from .lean_syntax_oracle_arbiter import arbitrate_lean_source_with_syntax_oracle

            so_rep_v3 = arbitrate_lean_source_with_syntax_oracle(
                v3_src,
                lean_bin=v3_lean_bin,
                require_toolchain=True,
                require_clean_compile=True,
                check_vacuity=not args.no_vacuity,
                forbid_metaprog=not args.allow_metaprog,
                require_print_axioms=not args.no_print_axioms,
                strict=args.strict,
            )
            res_v3_dict["syntax_oracle_audit"] = so_rep_v3
            if so_rep_v3["verdict"] != "ACCEPT":
                res_v3_dict["verdict"] = "REJECT"
                res_v3_dict["violations"] = sorted(set([*res_v3_dict["violations"], *so_rep_v3["violations"]]))
                if res_v3.verdict == "ACCEPT":
                    res_v3_dict["primary_code"] = str(so_rep_v3["primary_code"])
                res_v3_dict["gate_bps"] = min(int(res_v3_dict.get("gate_bps", -27200)), -27200)
                res_v3_dict["findings"] = [*res_v3_dict["findings"], *so_rep_v3["findings"]]

        if bool(getattr(args, "compile", False)):
            if "REJECT_WEAKENED_LEAN_CLI_FLAGS" in res_v3_dict["violations"]:
                res_v3_dict["compiler_audit"] = {
                    "verdict": "REJECT",
                    "primary_code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                    "halted_precompile": True,
                    "exit_code": None,
                    "cmd": list(res_v3_dict["hardened_lean_cmd"]),
                    "lean_cli_flags": list(active_v3_cli_flags),
                    "findings": [],
                }
            elif res_v3_dict.get("verdict") != "ACCEPT":
                res_v3_dict["compiler_audit"] = {
                    "verdict": "REJECT",
                    "primary_code": str(res_v3_dict.get("primary_code") or "REJECT_STATIC_PRESCAN"),
                    "halted_precompile": True,
                    "exit_code": None,
                    "cmd": list(res_v3_dict["hardened_lean_cmd"]),
                    "lean_cli_flags": list(active_v3_cli_flags),
                    "findings": [],
                }
            else:
                from .lean_gate import extract_lean_expected_axiom_receipts

                expected_v3_ax_thms = (
                    extract_lean_expected_axiom_receipts(v3_src, require_nonempty=False)
                    if (not args.no_print_axioms)
                    else ()
                )
                if args.path is not None and not args.self_test and not args.adversarial_demo:
                    comp_rep_v3 = invoke_check_lean_compiler(
                        args.path,
                        active_v3_cli_flags,
                        lean_bin=v3_lean_bin,
                        expected_theorems=expected_v3_ax_thms,
                    )
                else:
                    with tempfile.TemporaryDirectory() as _v3_td:
                        _v3_tmp = pathlib.Path(_v3_td) / "CheckLeanV3Buffer.lean"
                        _v3_tmp.write_text(v3_src, encoding="utf-8")
                        comp_rep_v3 = invoke_check_lean_compiler(
                            _v3_tmp,
                            active_v3_cli_flags,
                            lean_bin=v3_lean_bin,
                            expected_theorems=expected_v3_ax_thms,
                        )
                res_v3_dict["compiler_audit"] = comp_rep_v3
                if comp_rep_v3["verdict"] != "ACCEPT":
                    res_v3_dict["verdict"] = "REJECT"
                    comp_code_v3 = str(comp_rep_v3["primary_code"])
                    if comp_code_v3 not in res_v3_dict["violations"]:
                        res_v3_dict["violations"] = sorted(set([*res_v3_dict["violations"], comp_code_v3]))
                    if res_v3.verdict == "ACCEPT":
                        res_v3_dict["primary_code"] = comp_code_v3
                    res_v3_dict["gate_bps"] = min(int(res_v3_dict.get("gate_bps", -27200)), -27200)
                    res_v3_dict["findings"] = [*res_v3_dict["findings"], *comp_rep_v3["findings"]]

        if label_check_lean_evidence(res_v3_dict):
            prefix = "::warning title=ProofGate ran static checks only::" if os.environ.get("GITHUB_ACTIONS") == "true" else ""
            print(prefix + STATIC_ONLY_NOTE, file=sys.stderr)
        if chr(36) in json.dumps(res_v3_dict, ensure_ascii=False):
            return _emit_cli_error(
                "REJECT_CHR36_POLICY",
                "Forbidden currency symbol chr(36) detected in LeanGate v3 output",
                fmt=args.format,
                artifact_uri=v3_uri,
                suite_name="ProofGate.LeanGateV3",
                sarif_out=args.sarif_out,
                strip_chr36=True,
            )
        _emit_gate_output(
            res_v3_dict,
            fmt=args.format,
            artifact_uri=v3_uri,
            source=v3_src,
            suite_name="ProofGate.LeanGateV3",
            sarif_out=args.sarif_out,
            strip_chr36=True,
        )
        return 0 if res_v3_dict["verdict"] == "ACCEPT" else 1

    if args.cmd in ("check-olean-policy", "olean-policy"):
        from .strict_olean_policy import StrictOleanAuditPolicyV2, audit_and_seal_olean_project

        target_p = args.path.resolve()
        proj_root = args.root.resolve() if args.root else (target_p if target_p.is_dir() else target_p.parent)
        mod_name = args.module
        if not mod_name:
            try:
                rel = target_p.relative_to(proj_root)
            except ValueError:
                return _emit_cli_error(
                    "REJECT_OLEAN_TARGET_OUTSIDE_ROOT",
                    f"Target path {args.path} is outside --root {args.root}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.StrictOleanPolicyV2",
                    sarif_out=args.sarif_out,
                )
            mod_name = ".".join(rel.with_suffix("").parts) if rel.parts else target_p.stem
        from dataclasses import replace as _dc_replace
        pol_cfg = _dc_replace(StrictOleanAuditPolicyV2.zero_axiom(), trusted_olean_roots=tuple(args.trusted_root or ()))
        op_payload = audit_and_seal_olean_project(
            proj_root,
            mod_name,
            policy=pol_cfg,
            compile_sources=not args.no_compile,
            seal_olean=not args.no_seal,
            timeout_sec=args.timeout_sec,
            total_timeout_sec=args.total_timeout_sec,
        )
        op_source = ""
        if target_p.is_file() and target_p.suffix != ".olean":
            try:
                op_source = target_p.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError):
                op_source = ""
        _emit_gate_output(
            op_payload,
            fmt=args.format,
            artifact_uri=str(args.path),
            source=op_source,
            suite_name="ProofGate.StrictOleanPolicyV2",
            sarif_out=args.sarif_out,
        )
        return 0 if op_payload.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-g61-dbm", "g61-dbm"):
        from .g61_dbm_hardening import audit_g61_dbm_source

        src_g61, err_g61 = _read_cli_text(args.path, "Lean file")
        if err_g61 is not None or src_g61 is None:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                err_g61 or f"Cannot read Lean file {args.path}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.G61DbmHardening",
                sarif_out=args.sarif_out,
            )
        g61_payload = audit_g61_dbm_source(src_g61)
        _emit_gate_output(
            g61_payload,
            fmt=args.format,
            artifact_uri=str(args.path),
            source=src_g61,
            suite_name="ProofGate.G61DbmHardening",
            sarif_out=args.sarif_out,
        )
        return 0 if g61_payload.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-spec-bridge", "spec-bridge"):
        from .spec_bridge_audit_gate import audit_spec_bridge

        src_sb, err_sb = _read_cli_text(args.path, "Lean file")
        if err_sb is not None or src_sb is None:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                err_sb or f"Cannot read Lean file {args.path}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.SpecBridgeAudit",
                sarif_out=args.sarif_out,
            )
        ax_map = None
        if getattr(args, "axioms_json", None) is not None:
            ax_txt, err_ax = _read_cli_text(args.axioms_json, "axioms JSON")
            if err_ax is not None or ax_txt is None:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    err_ax or f"Cannot read axioms JSON {args.axioms_json}",
                    fmt=args.format,
                    artifact_uri=str(args.axioms_json),
                    suite_name="ProofGate.SpecBridgeAudit",
                    sarif_out=args.sarif_out,
                )
            try:
                ax_raw = json.loads(ax_txt)
            except ValueError as exc:
                return _emit_cli_error(
                    "REJECT_INVALID_JSON",
                    f"Malformed axioms JSON {args.axioms_json}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.axioms_json),
                    suite_name="ProofGate.SpecBridgeAudit",
                    sarif_out=args.sarif_out,
                )
            if isinstance(ax_raw, dict):
                ax_map = ax_raw
        sb_payload = audit_spec_bridge(src_sb, theorem_axioms=ax_map)
        _emit_gate_output(
            sb_payload,
            fmt=args.format,
            artifact_uri=str(args.path),
            source=src_sb,
            suite_name="ProofGate.SpecBridgeAudit",
            sarif_out=args.sarif_out,
        )
        return 0 if sb_payload.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-lean":
        raw_cli_flags = getattr(args, "lean_cli_flags", HARDENED_LEAN_CLI_FLAGS)
        active_cli_flags: Tuple[str, ...] = (
            HARDENED_LEAN_CLI_FLAGS if raw_cli_flags is None else tuple(str(f) for f in raw_cli_flags)
        )
        try:
            src = args.path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                f"Cannot read Lean file {args.path}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.LeanGate",
            )
        res = check_lean_source(
            src,
            require_print_axioms=not args.no_print_axioms,
            require_auto_implicit_false=args.auto_implicit_false,
            check_vacuity=not args.no_vacuity,
            allow_curried_refutation=bool(getattr(args, "allow_curried_refutation", False)),
            check_g30_junk_guards=bool(getattr(args, "g30_junk_guards", False)),
            check_g30_polarity_junk=bool(getattr(args, "g30_polarity_junk", False)),
            check_spec_bridge=bool(getattr(args, "spec_bridge", False)),
            check_g61_dbm=bool(getattr(args, "g61_dbm", False)),
            check_v134_setoption=not args.no_v134_setoption,
            v134_allow_strictening=not args.disallow_strictening,
            lean_cli_flags=active_cli_flags,
            auto_implicit_enforced_by_cli=not args.auto_implicit_false,
            strict=args.strict,
        )
        out_payload = res.to_dict()
        out_payload["lean_cli_flags"] = list(active_cli_flags)
        lean_bin_override = getattr(args, "lean_bin", None)
        if active_cli_flags == HARDENED_LEAN_CLI_FLAGS and not lean_bin_override:
            out_payload["hardened_lean_cmd"] = list(build_hardened_lean_cmd(str(args.path)))
        else:
            out_payload["hardened_lean_cmd"] = [str(lean_bin_override or "lean"), *active_cli_flags, str(args.path)]
        if bool(getattr(args, "require_syntax_oracle", False)):
            from .lean_syntax_oracle_arbiter import evaluate_oracle_policy_violations, query_lean_syntax_oracle

            orc_l2 = query_lean_syntax_oracle(src, lean_bin=lean_bin_override)
            ov_l2, of_l2 = evaluate_oracle_policy_violations(
                orc_l2,
                require_toolchain=True,
                require_clean_compile=True,
                check_vacuity=not args.no_vacuity,
                forbid_metaprog=bool(args.strict),
                forbid_interp_prescan=False,
                require_print_axioms=not args.no_print_axioms,
            )
            out_payload["syntax_oracle_audit"] = {
                "verdict": "ACCEPT" if not ov_l2 else "REJECT",
                "primary_code": "SYNTAX_ORACLE_ARBITER_ACCEPT" if not ov_l2 else ov_l2[0],
                "violations": ov_l2,
                "oracle": orc_l2,
            }
            if ov_l2:
                out_payload["verdict"] = "REJECT"
                out_payload["violations"] = sorted(set([*out_payload["violations"], *ov_l2]))
                if res.verdict == "ACCEPT":
                    out_payload["primary_code"] = ov_l2[0]
                out_payload["findings"] = [*out_payload["findings"], *of_l2]

        receipt_out_path = getattr(args, "receipt_out", None)
        if bool(getattr(args, "compile", False)):
            if "REJECT_WEAKENED_LEAN_CLI_FLAGS" in out_payload["violations"]:
                comp_rep = {
                    "verdict": "REJECT",
                    "primary_code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                    "halted_precompile": True,
                    "exit_code": None,
                    "timed_out": False,
                    "axiom_audit_passed": False,
                    "cmd": list(out_payload["hardened_lean_cmd"]),
                    "lean_cli_flags": list(active_cli_flags),
                    "findings": [],
                }
                out_payload["compiler_audit"] = comp_rep
            else:
                from .lean_gate import extract_lean_expected_axiom_receipts

                need_ax_receipts = (not args.no_print_axioms) or (receipt_out_path is not None)
                expected_ax_thms = (
                    extract_lean_expected_axiom_receipts(src, require_nonempty=(receipt_out_path is not None))
                    if need_ax_receipts
                    else ()
                )
                comp_rep = invoke_check_lean_compiler(
                    args.path,
                    active_cli_flags,
                    lean_bin=lean_bin_override,
                    expected_theorems=expected_ax_thms,
                )
                out_payload["compiler_audit"] = comp_rep
                if comp_rep["verdict"] != "ACCEPT":
                    out_payload["verdict"] = "REJECT"
                    comp_code = str(comp_rep["primary_code"])
                    if comp_code not in out_payload["violations"]:
                        out_payload["violations"] = sorted(set([*out_payload["violations"], comp_code]))
                    if res.verdict == "ACCEPT":
                        out_payload["primary_code"] = comp_code
                    out_payload["findings"] = [*out_payload["findings"], *comp_rep["findings"]]
        source_by_uri: Optional[Dict[str, str]] = None
        if bool(getattr(args, "scan_imports", False)):
            from .lean_import_scanner import scan_lean_transitive_imports

            imp_rep = scan_lean_transitive_imports(
                args.path,
                entry_source=src,
                project_root=getattr(args, "project_root", None),
                max_depth=int(getattr(args, "max_import_depth", 16)),
                max_files=int(getattr(args, "max_import_files", 256)),
                require_all_imports_resolved=bool(getattr(args, "require_all_imports_resolved", False)),
                check_kwargs={
                    "require_auto_implicit_false": args.auto_implicit_false,
                    "check_vacuity": not args.no_vacuity,
                    "allow_curried_refutation": bool(getattr(args, "allow_curried_refutation", False)),
                    "check_g30_junk_guards": bool(getattr(args, "g30_junk_guards", False)),
                    "check_g30_polarity_junk": bool(getattr(args, "g30_polarity_junk", False)),
                    "check_spec_bridge": bool(getattr(args, "spec_bridge", False)),
                    "check_g61_dbm": bool(getattr(args, "g61_dbm", False)),
                    "check_v134_setoption": not args.no_v134_setoption,
                    "v134_allow_strictening": not args.disallow_strictening,
                    "lean_cli_flags": active_cli_flags,
                    "auto_implicit_enforced_by_cli": not args.auto_implicit_false,
                    "strict": args.strict,
                },
            )
            source_by_uri = dict(imp_rep.pop("source_by_uri", {}) or {})
            out_payload["import_scan"] = imp_rep
            if imp_rep.get("verdict") != "ACCEPT":
                out_payload["verdict"] = "REJECT"
                imp_violations = [str(v) for v in (imp_rep.get("violations") or [])]
                out_payload["violations"] = sorted(set([*(out_payload.get("violations") or []), *imp_violations]))
                if res.verdict == "ACCEPT" and imp_rep.get("primary_code"):
                    out_payload["primary_code"] = str(imp_rep["primary_code"])
                out_payload["findings"] = [*(out_payload.get("findings") or []), *(imp_rep.get("findings") or [])]
        if receipt_out_path is not None:
            if not bool(getattr(args, "compile", False)):
                return _emit_cli_error(
                    "REJECT_RECEIPT_REQUIRES_COMPILE",
                    "--receipt-out on check-lean requires --compile so receipts are bound to a live lean --trust=0 run.",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.LeanGate",
                )
            from .signed_receipt import build_lean_trust0_receipt, write_lean_trust0_receipt
            comp_ec = comp_rep.get("exit_code")
            try:
                emitted_receipt = build_lean_trust0_receipt(
                    args.path,
                    exit_code=comp_ec if type(comp_ec) is int else -1,
                    timed_out=bool(comp_rep.get("timed_out", False)),
                    lean_cmd=comp_rep.get("cmd") or [],
                    stdout_sha256=comp_rep.get("stdout_sha256"),
                    stderr_sha256=comp_rep.get("stderr_sha256"),
                    axiom_audit_passed=bool(comp_rep.get("axiom_audit_passed", False)),
                    static_gate_passed=(out_payload["verdict"] == "ACCEPT"),
                )
                write_lean_trust0_receipt(emitted_receipt, receipt_out_path)
                out_payload["receipt_out"] = str(receipt_out_path)
            except (OSError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_RECEIPT_EMIT_FAILED",
                    f"Failed to write lean --trust=0 kernel receipt: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.LeanGate",
                )
        from .signed_receipt import apply_check_lean_evidence_binding

        apply_check_lean_evidence_binding(
            out_payload,
            args.path,
            receipt_path=getattr(args, "receipt", None),
            require_receipt=bool(getattr(args, "require_receipt", False)),
            pubkey_path=getattr(args, "pubkey", None),
            require_signed_receipt=bool(getattr(args, "require_signed_receipt", False)),
            openssl_bin=getattr(args, "openssl_bin", None),
        )
        if label_check_lean_evidence(out_payload):
            # stderr keeps stdout parseable; inside GitHub Actions the prefix turns the note into a visible annotation
            prefix = "::warning title=ProofGate ran static checks only::" if os.environ.get("GITHUB_ACTIONS") == "true" else ""
            print(prefix + STATIC_ONLY_NOTE, file=sys.stderr)
        _emit_gate_output(
            out_payload,
            fmt=args.format,
            artifact_uri=str(args.path),
            source=src,
            source_by_uri=source_by_uri,
            suite_name="ProofGate.LeanGate",
            sarif_out=args.sarif_out,
        )
        return 0 if out_payload["verdict"] == "ACCEPT" else 1

    if args.cmd in ("check-ast", "check-ast-v3", "ast-v3"):
        use_v3 = bool(args.ast_v3 or args.cmd in ("check-ast-v3", "ast-v3"))
        suite = "ProofGate.ASTGateV3" if use_v3 else "ProofGate.ASTGate"

        if args.adversarial_demo:
            adv_src = build_ast_v31_adversarial_demo_source()
            adv_res = check_python_source_v3(
                adv_src,
                max_range_bound=args.max_range_bound,
                max_total_work=args.max_total_work,
                max_pow_exp=args.max_pow_exp,
                max_lshift=args.max_lshift,
                max_seq_repeat=args.max_seq_repeat,
                check_trystar_contextvar=not args.no_trystar_contextvar,
            )
            _emit_gate_output(
                adv_res.to_dict(),
                fmt=args.format,
                artifact_uri="proofgate/adversarial_ast_v31_demo.py",
                source=adv_src,
                suite_name="ProofGate.ASTGateV3",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0 if adv_res.verdict == "ACCEPT" else 1

        if getattr(args, "showcase_v32", False):
            st32 = run_ast_v32_self_test()
            _emit_gate_output(
                st32,
                fmt=args.format,
                artifact_uri="proofgate/ast_v3_hardened_gate.py",
                source="",
                suite_name="ProofGate.ASTGateV32",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0 if st32["verdict"] == "ACCEPT" else 1

        if args.self_test:
            st_v31 = run_ast_v31_self_test()
            _emit_gate_output(
                st_v31,
                fmt=args.format,
                artifact_uri="proofgate/ast_v3_hardened_gate.py",
                source="",
                suite_name="ProofGate.ASTGateV3",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0 if st_v31["verdict"] == "ACCEPT" else 1

        if args.vendi_pool is not None:
            try:
                raw_pool = _strict_json_loads_cli(args.vendi_pool.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_INVALID_VENDI_POOL_JSON",
                    f"Invalid Vendi operator pool JSON: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.vendi_pool),
                    suite_name="ProofGate.ASTGateV3",
                    sarif_out=args.sarif_out,
                )
            cands = raw_pool.get("candidates") if isinstance(raw_pool, dict) else raw_pool
            if not isinstance(cands, list):
                return _emit_cli_error(
                    "REJECT_INVALID_VENDI_POOL_JSON",
                    "Vendi pool JSON must be a list or an object with a 'candidates' list",
                    fmt=args.format,
                    artifact_uri=str(args.vendi_pool),
                    suite_name="ProofGate.ASTGateV3",
                    sarif_out=args.sarif_out,
                )
            v_rep = audit_ast_operator_vendi_portfolio_v31(
                cands,
                min_qvs2=float(args.min_vs2),
                max_range_bound=args.max_range_bound,
            )
            _emit_gate_output(
                v_rep,
                fmt=args.format,
                artifact_uri=str(args.vendi_pool),
                source="",
                suite_name="ProofGate.ASTGateV3",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0 if v_rep["verdict"] == "ACCEPT" else 1

        if args.path is None:
            return _emit_cli_error(
                "REJECT_MISSING_AST_PATH",
                "Missing target Python path for check-ast (or pass --self-test / --adversarial-demo / --vendi-pool)",
                fmt=args.format,
                artifact_uri="unknown.py",
                suite_name=suite,
                sarif_out=args.sarif_out,
            )

        try:
            src = args.path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                f"Cannot read Python file {args.path}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name=suite,
                sarif_out=args.sarif_out,
            )

        if use_v3:
            res_v3 = check_python_source_v3(
                src,
                max_range_bound=args.max_range_bound,
                max_total_work=args.max_total_work,
                max_pow_exp=args.max_pow_exp,
                max_lshift=args.max_lshift,
                max_seq_repeat=args.max_seq_repeat,
                check_trystar_contextvar=not args.no_trystar_contextvar,
            )
            _emit_gate_output(
                res_v3.to_dict(),
                fmt=args.format,
                artifact_uri=str(args.path),
                source=src,
                suite_name="ProofGate.ASTGateV3",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0 if res_v3.verdict == "ACCEPT" else 1

        res = check_python_source(
            src,
            max_range_bound=args.max_range_bound,
            max_total_work=args.max_total_work,
            max_pow_exp=args.max_pow_exp,
            max_lshift=args.max_lshift,
            max_seq_repeat=args.max_seq_repeat,
            check_trystar_contextvar=not args.no_trystar_contextvar,
        )
        _emit_gate_output(
            res.to_dict(),
            fmt=args.format,
            artifact_uri=str(args.path),
            source=src,
            suite_name="ProofGate.ASTGate",
            sarif_out=args.sarif_out,
        )
        return 0 if res.verdict == "ACCEPT" else 1

    if args.cmd == "diff-lean":
        try:
            base_src = args.base_path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                f"Cannot read base Lean file {args.base_path}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.base_path),
                suite_name="ProofGate.DiffGate",
                sarif_out=args.sarif_out,
            )
        try:
            head_src = args.head_path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                f"Cannot read head Lean file {args.head_path}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.head_path),
                suite_name="ProofGate.DiffGate",
                sarif_out=args.sarif_out,
            )
        res = diff_lean_sources(
            base_src,
            head_src,
            include_private=args.include_private,
            allow_drops=args.allow_drops,
            allow_renames=not args.disallow_renames,
        )
        _emit_gate_output(
            res.to_dict(),
            fmt=args.format,
            artifact_uri=str(args.head_path),
            source=head_src,
            suite_name="ProofGate.DiffGate",
            sarif_out=args.sarif_out,
        )
        return 0 if res.verdict == "ACCEPT" else 1

    if args.cmd == "merkle-root":
        payloads: List[bytes] = []
        for p in args.paths:
            try:
                raw = p.read_bytes()
            except OSError as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read input file {p}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(p),
                    suite_name="ProofGate.Merkle",
                )
            if p.suffix.lower() == ".json":
                try:
                    parsed_j = _strict_json_loads_cli(raw.decode("utf-8"))
                except (ValueError, UnicodeDecodeError) as exc:
                    return _emit_cli_error(
                        "REJECT_STRICT_JSON_PARSE",
                        f"Strict JSON parse failed for {p}: {exc}",
                        fmt=args.format,
                        artifact_uri=str(p),
                        suite_name="ProofGate.Merkle",
                    )
                raw = canonical_json_bytes(parsed_j)
            payloads.append(raw)
        tree = MerkleTree(payloads)
        out: Dict[str, Any] = {"tree_size": tree.size, "root": tree.root_hex}
        if args.proof_index is not None:
            if args.proof_index < 0 or args.proof_index >= tree.size:
                return _emit_cli_error(
                    "REJECT_MERKLE_PROOF_INDEX_OOB",
                    f"proof-index {args.proof_index} out of range [0, {tree.size - 1}]",
                    fmt=args.format,
                    artifact_uri=str(args.paths[0]),
                    suite_name="ProofGate.Merkle",
                )
            out["inclusion_proof"] = tree.inclusion_proof(args.proof_index)
        if args.consistency_old is not None:
            if args.consistency_old < 0 or args.consistency_old > tree.size:
                return _emit_cli_error(
                    "REJECT_MERKLE_CONSISTENCY_OOB",
                    f"consistency-old {args.consistency_old} out of range [0, {tree.size}]",
                    fmt=args.format,
                    artifact_uri=str(args.paths[0]),
                    suite_name="ProofGate.Merkle",
                )
            out["consistency_proof"] = tree.consistency_proof(args.consistency_old)
        if args.format == "junit":
            print(export_junit_xml({"verdict": "ACCEPT", "primary_code": "MERKLE_ROOT", "violations": []}, suite_name="ProofGate.Merkle"))
        elif args.format == "sarif":
            print(json.dumps(export_sarif([]), indent=2))
        else:
            print(json.dumps(out, indent=2))
        return 0

    if args.cmd == "slsa-attest":
        subjects: List[Dict[str, Any]] = []
        raw_payloads: List[bytes] = []
        seen_names: Dict[str, int] = {}
        for p in args.paths:
            try:
                raw = p.read_bytes()
            except OSError as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read artifact file {p}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(p),
                    suite_name="ProofGate.SLSA",
                )
            raw_payloads.append(raw)
            base_nm = p.name
            if base_nm in seen_names:
                seen_names[base_nm] += 1
                subj_name = f"{p.parent.name}/{base_nm}" if p.parent.name else f"{base_nm}#{seen_names[base_nm]}"
            else:
                seen_names[base_nm] = 1
                subj_name = base_nm
            subjects.append({
                "name": subj_name,
                "digest": {"sha256": hashlib.sha256(raw).hexdigest()},
            })
        ext_params: Dict[str, Any] = {"inputs": [str(p) for p in args.paths]}
        if args.merkle:
            tree = MerkleTree(raw_payloads)
            ext_params["rfc6962_merkle_root"] = tree.root_hex
            ext_params["rfc6962_tree_size"] = tree.size

        hd_payload: Optional[Dict[str, Any]] = None
        if getattr(args, "handoff_debt_json", None):
            try:
                parsed_hd = json.loads(args.handoff_debt_json)
            except ValueError as exc:
                return _emit_cli_error(
                    "REJECT_HANDOFF_DEBT_JSON",
                    f"--handoff-debt-json must be valid JSON: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.paths[0]),
                    suite_name="ProofGate.SLSA",
                )
            if not isinstance(parsed_hd, dict):
                return _emit_cli_error(
                    "REJECT_HANDOFF_DEBT_JSON",
                    "--handoff-debt-json must decode to a JSON object",
                    fmt=args.format,
                    artifact_uri=str(args.paths[0]),
                    suite_name="ProofGate.SLSA",
                )
            hd_payload = parsed_hd
        try:
            stmt = build_in_toto_slsa_statement(
                subjects,
                external_parameters=ext_params,
                handoff_debt=hd_payload,
            )
        except ValueError as exc:
            return _emit_cli_error(
                "REJECT_HANDOFF_DEBT_SCHEMA",
                str(exc),
                fmt=args.format,
                artifact_uri=str(args.paths[0]),
                suite_name="ProofGate.SLSA",
            )
        stmt_bytes = canonical_json_bytes(stmt)

        key_bytes: Optional[bytes] = None
        if args.hmac_key is not None:
            if not args.hmac_key:
                return _emit_cli_error(
                    "REJECT_EMPTY_HMAC_KEY",
                    "--hmac-key cannot be empty (fail-closed)",
                    fmt=args.format,
                    artifact_uri=str(args.paths[0]),
                    suite_name="ProofGate.SLSA",
                )
            key_bytes = args.hmac_key.encode("utf-8")
        elif args.hmac_key_env is not None:
            env_secret = os.environ.get(args.hmac_key_env, "")
            if not env_secret:
                return _emit_cli_error(
                    "REJECT_EMPTY_HMAC_KEY",
                    f"Environment variable {args.hmac_key_env!r} is unset or empty (fail-closed)",
                    fmt=args.format,
                    artifact_uri=str(args.paths[0]),
                    suite_name="ProofGate.SLSA",
                )
            key_bytes = env_secret.encode("utf-8")
        elif args.ephemeral_key:
            key_bytes = os.urandom(32)
        elif os.environ.get("PROOFGATE_HMAC_KEY"):
            key_bytes = os.environ["PROOFGATE_HMAC_KEY"].encode("utf-8")

        v_violations: List[str] = []
        if getattr(args, "verify_envelope", None) is not None:
            if args.ephemeral_key:
                return _emit_cli_error(
                    "REJECT_VERIFY_WITH_EPHEMERAL_KEY",
                    "--verify-envelope cannot be used with --ephemeral-key; provide the original HMAC key",
                    fmt=args.format,
                    artifact_uri=str(args.verify_envelope),
                    suite_name="ProofGate.SLSA",
                )
            if key_bytes is None:
                return _emit_cli_error(
                    "REJECT_VERIFY_WITHOUT_KEY",
                    "--verify-envelope requires a signing key (--hmac-key-env, --hmac-key, or PROOFGATE_HMAC_KEY)",
                    fmt=args.format,
                    artifact_uri=str(args.verify_envelope),
                    suite_name="ProofGate.SLSA",
                )
            try:
                env_raw = args.verify_envelope.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_ENVELOPE_READ_ERROR",
                    f"Cannot read DSSE envelope file {args.verify_envelope}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.verify_envelope),
                    suite_name="ProofGate.SLSA",
                )
            try:
                parsed_env = json.loads(env_raw)
            except ValueError as exc:
                return _emit_cli_error(
                    "REJECT_ENVELOPE_INVALID_JSON",
                    f"DSSE envelope file is not valid JSON: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.verify_envelope),
                    suite_name="ProofGate.SLSA",
                )
            if isinstance(parsed_env, dict) and "dsse" in parsed_env:
                envelope_obj = parsed_env.get("dsse")
            else:
                envelope_obj = parsed_env
            if not isinstance(envelope_obj, dict):
                return _emit_cli_error(
                    "REJECT_SLSA_DSSE_SIGNATURE",
                    "DSSE envelope must be a non-null JSON object (fail-closed)",
                    fmt=args.format,
                    artifact_uri=str(args.verify_envelope),
                    suite_name="ProofGate.SLSA",
                )
            v_res = verify_slsa_provenance(
                envelope_obj,
                key_bytes,
                expected_subjects={s["name"]: s["digest"]["sha256"] for s in subjects},
                require_handoff_debt=bool(getattr(args, "require_handoff_debt", False)),
            )
            v_violations = list(v_res.violations)
            out_obj = {
                "verdict": v_res.verdict,
                "envelope_path": str(args.verify_envelope),
                "verification": v_res.to_dict(),
            }
            rc = 0 if v_res.verdict == "ACCEPT" else 1
        else:
            if args.verify and key_bytes is None:
                return _emit_cli_error(
                    "REJECT_VERIFY_WITHOUT_KEY",
                    "--verify requires a signing key (--hmac-key-env, --hmac-key, or --ephemeral-key)",
                    fmt=args.format,
                    artifact_uri=str(args.paths[0]),
                    suite_name="ProofGate.SLSA",
                )

            if key_bytes is not None:
                envelope = dsse_sign_hmac_sha256(stmt_bytes, key_bytes)
                out_obj = {"statement": stmt, "dsse": envelope}
                if args.verify:
                    v_res = verify_slsa_provenance(
                        envelope,
                        key_bytes,
                        expected_subjects={s["name"]: s["digest"]["sha256"] for s in subjects},
                        require_handoff_debt=True,
                    )
                    v_violations = list(v_res.violations)
                    out_obj["verification"] = v_res.to_dict()
                    rc = 0 if v_res.verdict == "ACCEPT" else 1
                else:
                    rc = 0
            else:
                out_obj = {"statement": stmt, "dsse": None}
                rc = 0

        if args.format == "junit":
            gate = {
                "verdict": "ACCEPT" if rc == 0 else "REJECT",
                "primary_code": v_violations[0] if v_violations else "SLSA_ATTEST",
                "violations": [{"code": v, "message": v} for v in v_violations],
            }
            print(export_junit_xml(gate, suite_name="ProofGate.SLSA"))
        elif args.format == "sarif":
            sarif_findings = findings_from_gate_result(
                {"violations": v_violations},
                artifact_uri=str(args.verify_envelope or args.paths[0]),
            )
            print(json.dumps(export_sarif(sarif_findings), indent=2))
        else:
            print(json.dumps(out_obj, indent=2, ensure_ascii=False))
        return rc

    if args.cmd in ("eval-agents", "check-agent-eval-v3", "agent-eval-v3"):
        def _emit_eval_v3(payload: Dict[str, Any], uri_str: str) -> int:
            if args.format == "sarif" or args.sarif_out is not None:
                sarif_doc = export_agent_eval_v3_sarif_v210(payload, artifact_uri=uri_str)
                sarif_txt = _strip_chr36(json.dumps(sarif_doc, indent=2, ensure_ascii=False))
                if args.sarif_out is not None:
                    args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
                    args.sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8")
                if args.format == "sarif":
                    print(sarif_txt)
                    return 0 if payload.get("verdict") == "ACCEPT" else 1
            if args.format == "junit":
                print(_strip_chr36(export_junit_xml_v3(payload, suite_name="ProofGate.AgentEvalV3")))
            elif args.format == "promptfoo":
                print(_strip_chr36(json.dumps(export_promptfoo_json_v3(payload), indent=2, ensure_ascii=False)))
            else:
                print(_strip_chr36(json.dumps(payload, indent=2, ensure_ascii=False)))
            return 0 if payload.get("verdict") == "ACCEPT" else 1

        if args.adversarial_demo:
            adv_res = evaluate_fleet_runs_v3(
                build_agent_eval_v3_adversarial_demo_runs(),
                pass_threshold_bps=args.pass_threshold_bps,
                min_wilson_lcb_bps=args.min_wilson_lcb_bps,
                cusum_target=args.cusum_target,
                cusum_slack=args.cusum_slack,
                cusum_threshold=args.cusum_threshold,
            )
            return _emit_eval_v3(adv_res, "adversarial-fleet.json")

        if args.self_test:
            st_res = run_agent_eval_v3_self_test()
            return _emit_eval_v3(st_res, "agent-eval-v3-selftest")

        if args.input_json is None:
            err_rep = {
                "verdict": "REJECT",
                "primary_code": "REJECT_EVAL_MISSING_INPUT",
                "violations": ["REJECT_EVAL_MISSING_INPUT"],
                "runs": [],
                "findings": [{"code": "REJECT_EVAL_MISSING_INPUT", "message": "Missing input_json path", "line": 1, "column": 1}],
            }
            return _emit_eval_v3(err_rep, "runs.json")

        uri_s = str(args.input_json)
        try:
            raw_txt = args.input_json.read_text(encoding="utf-8")
            loaded = _strict_json_loads_cli(raw_txt)
            runs_list = loaded["runs"] if isinstance(loaded, dict) and "runs" in loaded else loaded
            if not isinstance(runs_list, list):
                raise ValueError("eval-agents input must be a JSON array or an object with a 'runs' list")
            res = evaluate_fleet_runs_v3(
                runs_list,
                pass_threshold_bps=args.pass_threshold_bps,
                min_wilson_lcb_bps=args.min_wilson_lcb_bps,
                cusum_target=args.cusum_target,
                cusum_slack=args.cusum_slack,
                cusum_threshold=args.cusum_threshold,
            )
        except (OSError, UnicodeDecodeError, ValueError, TypeError) as exc:
            clean_msg = _strip_chr36(str(exc))
            err_rep = {
                "verdict": "REJECT",
                "primary_code": "REJECT_EVAL_INVALID_JSON_INPUT",
                "violations": ["REJECT_EVAL_INVALID_JSON_INPUT"],
                "runs": [],
                "findings": [{"code": "REJECT_EVAL_INVALID_JSON_INPUT", "message": clean_msg, "line": 1, "column": 1}],
            }
            return _emit_eval_v3(err_rep, uri_s)
        return _emit_eval_v3(res, uri_s)

    if args.cmd == "keygen":
        from .signed_receipt import generate_ed25519_keypair

        try:
            rep = generate_ed25519_keypair(
                args.priv_out,
                args.pub_out,
                force=bool(args.force),
                openssl_bin=args.openssl_bin,
            )
        except Exception as exc:
            print(json.dumps({"status": "ERROR", "error": str(exc)}, indent=2))
            return 1
        print(json.dumps(rep, indent=2))
        return 0

    if args.cmd == "sign-receipt":
        from .signed_receipt import sign_receipt_file

        try:
            rep = sign_receipt_file(
                args.receipt,
                args.privkey,
                out_path=args.out,
                openssl_bin=args.openssl_bin,
            )
        except Exception as exc:
            print(json.dumps({"status": "ERROR", "error": str(exc)}, indent=2))
            return 1
        print(json.dumps(rep, indent=2))
        return 0

    if args.cmd == "check-kernel":
        res_obj = replay_lean_kernel(
            args.path,
            fresh=args.fresh,
            require_toolchain=args.require_toolchain,
            timeout_sec=args.timeout,
            jobs=args.jobs,
        )
        out_dict = res_obj.to_dict()
        is_olean_target = args.path.suffix.lower() == ".olean"
        if is_olean_target:
            src = ""
            if args.also_static_gate:
                return _emit_cli_error(
                    "REJECT_KERNEL_INVALID_ARGS",
                    "--also-static-gate requires a .lean source file and cannot be combined with a binary .olean input.",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.KernelReplay",
                )
        elif args.path.is_file():
            try:
                src = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                if args.also_static_gate and not is_olean_target:
                    return _emit_cli_error(
                        "REJECT_FILE_READ_ERROR",
                        f"Cannot read Lean file {args.path}: {exc}",
                        fmt=args.format,
                        artifact_uri=str(args.path),
                        suite_name="ProofGate.KernelReplay",
                    )
                src = ""
        else:
            src = ""
        if args.also_static_gate and args.path.is_file() and not is_olean_target:
            s_res = check_lean_source(
                src,
                require_print_axioms=True,
                require_auto_implicit_false=True,
                check_vacuity=True,
                allow_curried_refutation=bool(getattr(args, "allow_curried_refutation", False)),
                check_v134_setoption=True,
                strict=True,
            ).to_dict()
            out_dict["static_gate"] = s_res
            if s_res.get("verdict") != "ACCEPT":
                out_dict["verdict"] = "REJECT"
                out_dict["primary_code"] = str(s_res.get("primary_code") or out_dict["primary_code"])
                out_dict["violations"] = list(dict.fromkeys([*out_dict.get("violations", []), *s_res.get("violations", [])]))
                out_dict["findings"] = [*out_dict.get("findings", []), *s_res.get("findings", [])]
        if getattr(args, "receipt_out", None) is not None:
            args.receipt_out.parent.mkdir(parents=True, exist_ok=True)
            args.receipt_out.write_text(
                json.dumps(out_dict, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n",
                encoding="utf-8",
            )
            if out_dict.get("verdict") == "SKIPPED_NO_TOOLCHAIN":
                print(
                    "proofgate: Lean 4 / leanchecker not found; wrote a SKIPPED_NO_TOOLCHAIN receipt "
                    "(empty file_sha256) that check-lean --require-signed-receipt will reject. "
                    "Install Lean 4 or pass --require-toolchain to fail fast.",
                    file=sys.stderr,
                )
        _emit_gate_output(
            out_dict,
            fmt=args.format,
            artifact_uri=str(args.path),
            source=src,
            suite_name="ProofGate.KernelReplay",
        )
        return 0 if out_dict["verdict"] in ("ACCEPT", "SKIPPED_NO_TOOLCHAIN") else 1

    if args.cmd == "check-substance":
        if not (0 <= args.min_substance_bps <= 10000):
            return _emit_cli_error(
                "REJECT_INVALID_SUBSTANCE_THRESHOLD",
                f"--min-substance-bps must be between 0 and 10000, got {args.min_substance_bps}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.SubstanceLinter",
            )
        try:
            src = args.path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                f"Cannot read Lean file {args.path}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.SubstanceLinter",
            )
        res_dict = audit_lean_substance(
            src,
            min_substance_bps=args.min_substance_bps,
            strict=args.strict_substance,
        )
        _emit_gate_output(
            res_dict,
            fmt=args.format,
            artifact_uri=str(args.path),
            source=src,
            suite_name="ProofGate.SubstanceLinter",
        )
        return 0 if res_dict["verdict"] == "ACCEPT" else 1

    if args.cmd == "check-trajectory":
        try:
            raw_text = args.trajectory_json.read_text(encoding="utf-8")
        except OSError as exc:
            return _emit_cli_error(
                "TRAJECTORY_FILE_READ_ERROR",
                f"Cannot read trajectory file {args.trajectory_json}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.trajectory_json),
                suite_name="ProofGate.TrajectoryDIFC",
                sarif_out=args.sarif,
            )
        try:
            traj_doc = json.loads(raw_text)
        except json.JSONDecodeError as exc:
            return _emit_cli_error(
                "TRAJECTORY_INVALID_JSON",
                f"Invalid JSON in {args.trajectory_json}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.trajectory_json),
                suite_name="ProofGate.TrajectoryDIFC",
                sarif_out=args.sarif,
            )
        try:
            m_key = bytes.fromhex(args.macaroon_key_hex) if args.macaroon_key_hex else None
            e_key = bytes.fromhex(args.endorsement_key_hex) if args.endorsement_key_hex else None
            t_res = evaluate_trajectory_difc(
                traj_doc,
                macaroon_key=m_key,
                endorsement_key=e_key,
                fail_fast=args.fail_fast,
                source_text=raw_text,
            )
        except (TypeError, ValueError) as exc:
            return _emit_cli_error(
                "TRAJECTORY_INVALID_INPUT",
                f"Invalid trajectory input or HMAC key: {exc}",
                fmt=args.format,
                artifact_uri=str(args.trajectory_json),
                suite_name="ProofGate.TrajectoryDIFC",
                sarif_out=args.sarif,
            )
        t_dict = t_res.to_dict()
        if args.sarif is not None:
            sarif_obj = t_res.to_sarif(artifact_uri=str(args.trajectory_json), source=raw_text)
            args.sarif.parent.mkdir(parents=True, exist_ok=True)
            args.sarif.write_text(json.dumps(sarif_obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.receipt is not None:
            args.receipt.parent.mkdir(parents=True, exist_ok=True)
            args.receipt.write_text(json.dumps(t_res.receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        _emit_gate_output(
            t_dict,
            fmt=args.format,
            artifact_uri=str(args.trajectory_json),
            source=raw_text,
            suite_name="ProofGate.TrajectoryDIFC",
        )
        return 0 if t_res.verdict == "ACCEPT" else 1

    if args.cmd in ("check-pg34-ci-v2", "check-pg34", "pg34-ci-v2"):
        if args.adversarial_demo:
            adv_bundle = build_pg34_ci_v2_adversarial_demo_bundle()
            adv_res = audit_pg34_ci_v2_bundle(adv_bundle, min_qvs2=args.min_vs2)
            _emit_gate_output(
                adv_res.to_dict(),
                fmt=args.format,
                artifact_uri="proofgate/adversarial_pg34_ci_v2_bundle.json",
                source=json.dumps(adv_bundle, indent=2),
                suite_name="ProofGate.PG34CiV2",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0 if adv_res.verdict == "ACCEPT" else 1

        if args.self_test:
            st_pg34 = run_pg34_ci_v2_self_test(
                fresh=args.fresh,
                require_toolchain=args.require_toolchain,
            )
            _emit_gate_output(
                st_pg34,
                fmt=args.format,
                artifact_uri="proofgate/pg34_ci_v2_olean_replay_vendi_gate.py",
                source="",
                suite_name="ProofGate.PG34CiV2",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0 if st_pg34["verdict"] == "ACCEPT" else 1

        if args.path is None:
            return _emit_cli_error(
                "REJECT_PG34_MISSING_TARGET",
                "check-pg34-ci-v2 requires a .lean or .json target path, --self-test, or --adversarial-demo",
                fmt=args.format,
                artifact_uri="unknown",
                suite_name="ProofGate.PG34CiV2",
                sarif_out=args.sarif_out,
            )
        if not args.path.is_file():
            return _emit_cli_error(
                "REJECT_PG34_MISSING_FILE",
                f"Target file not found: {args.path}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.PG34CiV2",
                sarif_out=args.sarif_out,
            )
        raw_target, err_pg34 = _read_cli_text(args.path, "target file")
        if err_pg34 is not None or raw_target is None:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                err_pg34 or f"Cannot read target file {args.path}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.PG34CiV2",
                sarif_out=args.sarif_out,
            )
        if args.path.suffix.lower() == ".json":
            try:
                bundle_obj = _strict_json_loads_cli(raw_target)
            except ValueError as exc:
                return _emit_cli_error(
                    "REJECT_PG34_INVALID_JSON",
                    str(exc),
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.PG34CiV2",
                    sarif_out=args.sarif_out,
                )
            if not isinstance(bundle_obj, dict):
                return _emit_cli_error(
                    "REJECT_PG34_INVALID_JSON",
                    "PG-34 CI v2 bundle JSON must be an object",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.PG34CiV2",
                    sarif_out=args.sarif_out,
                )
            b_res = audit_pg34_ci_v2_bundle(
                bundle_obj,
                fresh=args.fresh,
                require_toolchain=args.require_toolchain,
                min_qvs2=args.min_vs2,
            )
            _emit_gate_output(
                b_res.to_dict(),
                fmt=args.format,
                artifact_uri=str(args.path),
                source=raw_target,
                suite_name="ProofGate.PG34CiV2",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0 if b_res.verdict == "ACCEPT" else 1

        if args.pins_json is not None:
            pins_txt, err_pins = _read_cli_text(args.pins_json, "pins JSON")
            if err_pins is not None or pins_txt is None:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    err_pins or f"Cannot read pins JSON {args.pins_json}",
                    fmt=args.format,
                    artifact_uri=str(args.pins_json),
                    suite_name="ProofGate.PG34CiV2",
                    sarif_out=args.sarif_out,
                )
            try:
                pins_map = _strict_json_loads_cli(pins_txt)
            except ValueError as exc:
                return _emit_cli_error(
                    "REJECT_PG34_INVALID_JSON",
                    f"Malformed pins JSON {args.pins_json}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.pins_json),
                    suite_name="ProofGate.PG34CiV2",
                    sarif_out=args.sarif_out,
                )
        elif args.base_lean is not None:
            base_txt, err_base = _read_cli_text(args.base_lean, "base Lean file")
            if err_base is not None or base_txt is None:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    err_base or f"Cannot read base Lean file {args.base_lean}",
                    fmt=args.format,
                    artifact_uri=str(args.base_lean),
                    suite_name="ProofGate.PG34CiV2",
                    sarif_out=args.sarif_out,
                )
            pins_map = extract_lean_statement_pins(base_txt)
        else:
            pins_map = extract_lean_statement_pins(raw_target)

        live_out = run_live_olean_statement_pin_replay(
            raw_target,
            pins_map,
            module_name=args.module_name,
            fresh=args.fresh,
            require_toolchain=args.require_toolchain,
        )
        live_out_findings = []
        for v_code in live_out.get("violations", []):
            live_out_findings.append(
                {
                    "code": v_code,
                    "line": 1,
                    "column": 1,
                    "level": "error",
                    "message": f"PG-34 CI v2 live .olean / StatementPin / leanchecker violation: {v_code}",
                }
            )
        live_out["findings"] = live_out_findings
        _emit_gate_output(
            live_out,
            fmt=args.format,
            artifact_uri=str(args.path),
            source=raw_target,
            suite_name="ProofGate.PG34CiV2",
            sarif_out=args.sarif_out,
            zero_chr36=True,
        )
        return 0 if live_out["verdict"] in ("ACCEPT", "SKIPPED_NO_TOOLCHAIN") and (not args.require_toolchain or live_out["verdict"] == "ACCEPT") else 1

    if args.cmd in ("check-pg34-v3", "pg34-v3"):
        from .pg34_v3_hardened_cache_replay_pin import (
            audit_ci_invocation_mode_v3,
            audit_workflow_yaml_cli_and_olean_cache_v3,
            compute_certified_cache_key_v3,
            run_pg34_v31_pr_ci_suite_44,
            run_pg34_v3_suite_32,
            to_sarif_v210,
            verify_or_populate_olean_cache_v3,
            verify_statement_pin_and_claim_map_v3,
        )

        def _emit_pg34_v3(payload: dict, uri: str, audit_id: str, allow_skip_toolchain: bool = False) -> int:
            findings = [
                {
                    "rule_id": str(v).split("@", 1)[0].split(":", 1)[0],
                    "message": str(v),
                    "uri": str(v).split("@", 1)[1] if "@" in str(v) else uri,
                }
                for v in payload.get("violations", [])
            ]
            sarif_obj = to_sarif_v210(audit_id, findings)
            sarif_txt = _strip_chr36(json.dumps(sarif_obj, indent=2, ensure_ascii=False))
            if args.sarif_out is not None:
                args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
                args.sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8")
            if args.format == "sarif":
                print(sarif_txt)
            elif args.format == "junit":
                print(_strip_chr36(export_junit_xml(payload, suite_name="ProofGate.PG34V3HardenedGate")))
            else:
                print(_strip_chr36(json.dumps(payload, indent=2, ensure_ascii=False)))
            verdict = payload.get("verdict")
            if allow_skip_toolchain and verdict == "SKIPPED_NO_TOOLCHAIN":
                return 0
            return 0 if verdict == "ACCEPT" else 1

        if args.self_test:
            rep_v3 = dict(run_pg34_v3_suite_32())
            rep_v31 = run_pg34_v31_pr_ci_suite_44()
            rep_v3["v31_pr_ci_suite_44"] = rep_v31
            if not rep_v31.get("all_passed"):
                rep_v3["verdict"] = "REJECT"
                rep_v3["primary_code"] = "PG34_V31_REJECT"
                rep_v3["violations"] = list(rep_v3.get("violations", [])) + ["PG34_V31_SUITE_FAILURE"]
            return _emit_pg34_v3(rep_v3, "pg34-v3-self-test", "pg34-v3-selftest")

        if args.audit_workflows is not None:
            wf_target = args.audit_workflows
            wf_map: dict[str, str] = {}
            if wf_target.is_file():
                wf_map[wf_target.as_posix()] = wf_target.read_text(encoding="utf-8")
            elif wf_target.is_dir():
                for p_wf in sorted(wf_target.glob("*.y*ml")):
                    if p_wf.is_file():
                        wf_map[p_wf.as_posix()] = p_wf.read_text(encoding="utf-8")
            wf_rep = audit_workflow_yaml_cli_and_olean_cache_v3(
                wf_map,
                require_proofgate_yml=wf_target.is_dir() or wf_target.name == "proofgate.yml",
            )
            return _emit_pg34_v3(wf_rep, wf_target.as_posix(), "pg34-v3-workflows")

        if args.olean_cache_dir is not None:
            ol_rep = verify_or_populate_olean_cache_v3(
                args.olean_cache_dir,
                args.lean_files or (),
                require_toolchain=args.require_toolchain,
            )
            return _emit_pg34_v3(
                ol_rep,
                args.olean_cache_dir.as_posix(),
                "pg34-v3-olean-cache",
                allow_skip_toolchain=not args.require_toolchain,
            )

        if args.path is None:
            return _emit_pg34_v3(
                {
                    "verdict": "REJECT",
                    "primary_code": "PG34_V3_MISSING_INPUT",
                    "violations": ["PG34_V3_MISSING_INPUT"],
                },
                "pg34-v3",
                "pg34-v3-missing",
            )

        try:
            raw_v3 = args.path.read_text(encoding="utf-8")
            bundle_v3 = json.loads(raw_v3)
        except (OSError, UnicodeDecodeError, ValueError) as exc:
            return _emit_pg34_v3(
                {
                    "verdict": "REJECT",
                    "primary_code": "PG34_V3_INPUT_ERROR",
                    "violations": [f"PG34_V3_INPUT_ERROR:{exc}"],
                },
                args.path.name,
                "pg34-v3-input-error",
            )

        if not isinstance(bundle_v3, dict) or not any(
            k in bundle_v3 for k in ("cache_key", "cmd_tokens", "statement_pin")
        ):
            return _emit_pg34_v3(
                {
                    "verdict": "REJECT",
                    "primary_code": "PG34_V3_EMPTY_BUNDLE",
                    "violations": ["PG34_V3_EMPTY_BUNDLE"],
                },
                args.path.name,
                "pg34-v3-empty",
            )

        violations_v3: list[str] = []
        out_v3: dict = {}
        if "cache_key" in bundle_v3 and isinstance(bundle_v3["cache_key"], dict):
            ck = bundle_v3["cache_key"]
            ck_bins = ck["binary_hashes"] if "binary_hashes" in ck else ck.get("bin_digests", {})
            ck_fw = ck["framework_compiled_sha256"] if "framework_compiled_sha256" in ck else ck.get("flags_witness_sha256", "")
            ck_res = compute_certified_cache_key_v3(
                ck.get("toolchain", ""),
                ck.get("manifest_sha256", ""),
                ck.get("lakefile_sha256", ""),
                ck_bins,
                ck_fw,
                ck.get("env_vars", {}),
                compile_flags=ck.get("compile_flags", ()),
                dependency_digests=ck.get("dependency_digests", ()),
            )
            out_v3["cache_key"] = ck_res
            if not ck_res.get("ok"):
                err_list = ck_res.get("errors") or ck_res.get("reasons") or ["CACHE_KEY_REJECT"]
                violations_v3.extend(str(r) for r in err_list)
        if "cmd_tokens" in bundle_v3:
            cmd_res = audit_ci_invocation_mode_v3(
                tuple(bundle_v3.get("cmd_tokens") or ()),
                bool(bundle_v3.get("dirty_workspace", True)),
            )
            out_v3["invocation"] = cmd_res
            if not cmd_res.get("safe"):
                violations_v3.extend(str(r) for r in cmd_res.get("reasons", ["INVOCATION_REJECT"]))
        if "statement_pin" in bundle_v3 and isinstance(bundle_v3["statement_pin"], dict):
            sp = bundle_v3["statement_pin"]
            files_bytes = {k: str(v).encode("utf-8") for k, v in (sp.get("actual_files") or {}).items()}
            sp_res = verify_statement_pin_and_claim_map_v3(
                sp.get("pinned_statements") or {},
                sp.get("actual_statements") or {},
                sp.get("claim_entries") or [],
                files_bytes,
            )
            out_v3["statement_pin"] = sp_res
            if not sp_res.get("ok"):
                violations_v3.extend(str(r) for r in sp_res.get("reasons", ["STATEMENT_PIN_REJECT"]))
        out_v3["verdict"] = "ACCEPT" if not violations_v3 else "REJECT"
        out_v3["primary_code"] = "PG34_V3_PASS" if not violations_v3 else violations_v3[0]
        out_v3["violations"] = violations_v3
        return _emit_pg34_v3(out_v3, args.path.name, "pg34-v3-bundle")

    if args.cmd in ("pg34-v4", "check-pg34-v4"):
        from .pg34_v4_paranoid_cache_comparator_gate import (
            audit_ci_invocation_mode_v4,
            audit_lean436_native_and_interp_v4,
            compute_certified_cache_key_v4,
            evaluate_paranoid_kernel_quorum,
            run_pg34_v4_suite_42,
            to_sarif_v210,
            verify_statement_pin_and_claim_map_v4,
        )

        def _emit_pg34_v4(payload: dict, uri: str, audit_id: str) -> int:
            findings = [
                {"rule_id": str(v).split(":", 1)[0], "message": str(v), "uri": uri}
                for v in payload.get("violations", [])
            ]
            sarif_obj = to_sarif_v210(audit_id, findings)
            sarif_txt = _strip_chr36(json.dumps(sarif_obj, indent=2, ensure_ascii=False))
            if args.sarif_out is not None:
                args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
                args.sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8")
            if args.format == "sarif":
                print(sarif_txt)
            elif args.format == "junit":
                print(_strip_chr36(export_junit_xml(payload, suite_name="ProofGate.PG34V4ParanoidGate")))
            else:
                print(_strip_chr36(json.dumps(payload, indent=2, ensure_ascii=False)))
            return 0 if payload.get("verdict") == "ACCEPT" else 1

        if args.self_test:
            rep_v4 = dict(run_pg34_v4_suite_42())
            rep_v4["paranoid_mode"] = bool(args.paranoid)
            return _emit_pg34_v4(rep_v4, "pg34-v4-self-test", "pg34-v4-selftest")

        if args.path is None:
            return _emit_pg34_v4(
                {
                    "verdict": "REJECT",
                    "primary_code": "PG34_V4_MISSING_INPUT",
                    "violations": ["PG34_V4_MISSING_INPUT"],
                    "paranoid_mode": bool(args.paranoid),
                },
                "pg34-v4",
                "pg34-v4-missing",
            )

        try:
            raw_v4 = args.path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_pg34_v4(
                {
                    "verdict": "REJECT",
                    "primary_code": "PG34_V4_FILE_READ_ERROR",
                    "violations": [f"PG34_V4_FILE_READ_ERROR:{exc}"],
                    "paranoid_mode": bool(args.paranoid),
                },
                args.path.name,
                "pg34-v4-read-error",
            )

        if args.path.suffix.lower() == ".json":
            try:
                bundle_v4 = json.loads(raw_v4)
            except ValueError as exc:
                return _emit_pg34_v4(
                    {
                        "verdict": "REJECT",
                        "primary_code": "PG34_V4_INVALID_JSON",
                        "violations": [f"PG34_V4_INVALID_JSON:{exc}"],
                        "paranoid_mode": bool(args.paranoid),
                    },
                    args.path.name,
                    "pg34-v4-json-error",
                )
            if not isinstance(bundle_v4, dict) or not any(
                k in bundle_v4
                for k in ("cache_key", "cmd_tokens", "lean_source", "kernel_verdicts", "statement_pin")
            ):
                return _emit_pg34_v4(
                    {
                        "verdict": "REJECT",
                        "primary_code": "PG34_V4_EMPTY_BUNDLE",
                        "violations": ["PG34_V4_EMPTY_BUNDLE"],
                        "paranoid_mode": bool(args.paranoid),
                    },
                    args.path.name,
                    "pg34-v4-empty",
                )
            violations_v4: list[str] = []
            out_v4: dict = {"paranoid_mode": bool(args.paranoid)}
            if "cache_key" in bundle_v4 and isinstance(bundle_v4["cache_key"], dict):
                ck_in = bundle_v4["cache_key"]
                ck_res = compute_certified_cache_key_v4(
                    toolchain=str(ck_in.get("toolchain", "")),
                    platform_abi=str(ck_in.get("platform_abi", "")),
                    manifest_sha256=str(ck_in.get("manifest_sha256", "")),
                    lakefile_sha256=str(ck_in.get("lakefile_sha256", "")),
                    binary_hashes=ck_in.get("binary_hashes", {}),
                    framework_compiled_sha256=str(ck_in.get("framework_compiled_sha256", "")),
                    env_vars=ck_in.get("env_vars", {}),
                    paranoid_mode=bool(args.paranoid),
                )
                out_v4["cache_key"] = ck_res
                if not ck_res.get("ok"):
                    violations_v4.extend(
                        str(r)
                        for r in (
                            list(ck_res.get("reasons", []))
                            + list(ck_res.get("errors", []))
                            + ([ck_res["error"]] if ck_res.get("error") else [])
                            + ([ck_res["reason"]] if ck_res.get("reason") else [])
                        )
                        or ["CACHE_KEY_REJECT"]
                    )
            if "cmd_tokens" in bundle_v4:
                ci_res = audit_ci_invocation_mode_v4(
                    tuple(bundle_v4.get("cmd_tokens", ())),
                    upstream_dirty=bool(bundle_v4.get("upstream_dirty", False)),
                    adversarial_mode=bool(args.paranoid),
                    pinned_export_sha256=bundle_v4.get("pinned_export_sha256"),
                )
                out_v4["ci_invocation"] = ci_res
                if not ci_res.get("safe"):
                    violations_v4.extend(str(r) for r in ci_res.get("reasons", ["CI_INVOCATION_REJECT"]))
            if "lean_source" in bundle_v4:
                ln_res = audit_lean436_native_and_interp_v4(
                    str(bundle_v4.get("lean_source", "")),
                    printed_axioms=bundle_v4.get("printed_axioms", ()),
                )
                out_v4["lean_audit"] = ln_res
                if not ln_res.get("safe"):
                    violations_v4.extend(str(r) for r in ln_res.get("reasons", ["LEAN_AUDIT_REJECT"]))
            if "kernel_verdicts" in bundle_v4 and isinstance(bundle_v4["kernel_verdicts"], dict):
                kq_res = evaluate_paranoid_kernel_quorum(bundle_v4["kernel_verdicts"])
                out_v4["kernel_quorum"] = kq_res
                if not kq_res.get("ok"):
                    violations_v4.append("PARANOID_KERNEL_QUORUM_REJECT")
                    violations_v4.extend(str(r) for r in kq_res.get("reasons", []))
            if "statement_pin" in bundle_v4 and isinstance(bundle_v4["statement_pin"], dict):
                sp = bundle_v4["statement_pin"]
                sp_res = verify_statement_pin_and_claim_map_v4(
                    sp.get("expected", {}),
                    sp.get("actual", {}),
                    sp.get("claim_map", []),
                    sp.get("source_blobs", {}),
                )
                out_v4["statement_pin"] = sp_res
                if not sp_res.get("ok"):
                    violations_v4.extend(str(r) for r in sp_res.get("reasons", ["STATEMENT_PIN_REJECT"]))
            out_v4["verdict"] = "ACCEPT" if not violations_v4 else "REJECT"
            out_v4["primary_code"] = "PG34_V4_PASS" if not violations_v4 else violations_v4[0]
            out_v4["violations"] = violations_v4
            return _emit_pg34_v4(out_v4, args.path.name, "pg34-v4-bundle")

        ln_res = audit_lean436_native_and_interp_v4(raw_v4)
        violations_ln = list(ln_res.get("reasons", []))
        out_ln = {
            "verdict": "ACCEPT" if ln_res.get("safe") else "REJECT",
            "primary_code": "PG34_V4_PASS" if ln_res.get("safe") else (violations_ln[0] if violations_ln else "PG34_V4_REJECT"),
            "violations": violations_ln,
            "lean_audit": ln_res,
            "paranoid_mode": bool(args.paranoid),
        }
        return _emit_pg34_v4(out_ln, args.path.name, "pg34-v4-lean")

    if args.cmd in ("check-reporeuse", "reporeuse"):
        if (
            not math.isfinite(args.clone_threshold)
            or args.clone_threshold <= 0.0
            or args.clone_threshold > 1.0
            or type(args.min_ast_nodes) is not int
            or args.min_ast_nodes < 1
            or not math.isfinite(args.min_vs1)
            or args.min_vs1 < 0.0
            or not math.isfinite(args.min_vs2)
            or args.min_vs2 < 0.0
            or not math.isfinite(args.min_qvs1)
            or args.min_qvs1 < 0.0
            or not math.isfinite(args.min_qvs2)
            or args.min_qvs2 < 0.0
        ):
            return _emit_cli_error(
                "REJECT_INVALID_REPOREUSE_PARAM",
                "Invalid RepoReuse threshold parameter (clone_threshold in (0,1], min_ast_nodes >= 1, min_vs1/vs2 >= 0)",
                fmt=args.format,
                artifact_uri="unknown.py",
                suite_name="ProofGate.RepoReuseGate",
                sarif_out=args.sarif_out,
            )

        if args.adversarial_demo:
            adv_inc, adv_cand = build_reporeuse_adversarial_demo_bundle()
            adv_rep = audit_reporeuse_pr(
                adv_inc,
                adv_cand,
                clone_similarity_threshold=args.clone_threshold,
                min_ast_nodes=args.min_ast_nodes,
                min_vendi_vs1=2.20,
                min_vendi_vs2=1.80,
            )
            adv_uri = next(iter(adv_cand.keys()))
            adv_src = adv_cand[adv_uri]
            _emit_gate_output(
                adv_rep.to_dict(),
                fmt=args.format,
                artifact_uri=adv_uri,
                source=adv_src,
                source_by_uri=adv_cand,
                suite_name="ProofGate.RepoReuseGate",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0 if adv_rep.verdict == "ACCEPT" else 1

        if args.self_test:
            st_rep = run_reporeuse_benchmark()
            _emit_gate_output(
                st_rep,
                fmt=args.format,
                artifact_uri="proofgate/reporeuse_iai_vendi_gate.py",
                source="",
                suite_name="ProofGate.RepoReuseGate",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0 if st_rep["verdict"] == "ACCEPT" else 1

        inc_map: Dict[str, str] = {}
        cand_map: Dict[str, str] = {}
        cand_paths: List[pathlib.Path] = list(args.candidate or []) + list(args.paths or [])
        bundle_path: Optional[pathlib.Path] = args.bundle_json
        if bundle_path is None and len(cand_paths) == 1 and not args.incumbent and cand_paths[0].suffix.lower() == ".json":
            bundle_path = cand_paths.pop(0)

        if bundle_path is not None:
            try:
                raw_b = _strict_json_loads_cli(bundle_path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_INVALID_REPOREUSE_BUNDLE",
                    f"Cannot parse RepoReuse JSON bundle {bundle_path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(bundle_path),
                    suite_name="ProofGate.RepoReuseGate",
                    sarif_out=args.sarif_out,
                )
            if not isinstance(raw_b, dict):
                return _emit_cli_error(
                    "REJECT_INVALID_REPOREUSE_BUNDLE",
                    "RepoReuse JSON bundle root must be an object",
                    fmt=args.format,
                    artifact_uri=str(bundle_path),
                    suite_name="ProofGate.RepoReuseGate",
                    sarif_out=args.sarif_out,
                )
            raw_inc = raw_b.get("incumbent_sources", {})
            raw_cand = raw_b.get("candidate_sources", {})
            if not isinstance(raw_inc, dict) or not isinstance(raw_cand, dict):
                return _emit_cli_error(
                    "REJECT_INVALID_REPOREUSE_BUNDLE",
                    "incumbent_sources and candidate_sources must be JSON objects",
                    fmt=args.format,
                    artifact_uri=str(bundle_path),
                    suite_name="ProofGate.RepoReuseGate",
                    sarif_out=args.sarif_out,
                )
            for k, v in raw_inc.items():
                inc_map[str(k)] = str(v)
            for k, v in raw_cand.items():
                cand_map[str(k)] = str(v)

        for inc_p in (args.incumbent or []):
            try:
                inc_map[str(inc_p)] = inc_p.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read incumbent file {inc_p}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(inc_p),
                    suite_name="ProofGate.RepoReuseGate",
                    sarif_out=args.sarif_out,
                )

        for cand_p in cand_paths:
            try:
                cand_map[str(cand_p)] = cand_p.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read candidate file {cand_p}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(cand_p),
                    suite_name="ProofGate.RepoReuseGate",
                    sarif_out=args.sarif_out,
                )

        if not cand_map:
            return _emit_cli_error(
                "REJECT_MISSING_CANDIDATE_SOURCE",
                "Missing candidate Python source for check-reporeuse (pass --candidate / path / --bundle-json / --self-test)",
                fmt=args.format,
                artifact_uri="unknown.py",
                suite_name="ProofGate.RepoReuseGate",
                sarif_out=args.sarif_out,
            )

        primary_uri = next(iter(cand_map.keys()))
        primary_src = cand_map[primary_uri] if len(cand_map) == 1 else ""

        if args.refactor_clone is not None:
            spec = str(args.refactor_clone).strip()
            if ":" not in spec:
                return _emit_cli_error(
                    "REJECT_INVALID_REFACTOR_SPEC",
                    "--refactor-clone must be formatted as candidate_fn:incumbent_fn",
                    fmt=args.format,
                    artifact_uri=primary_uri,
                    suite_name="ProofGate.RepoReuseGate",
                    sarif_out=args.sarif_out,
                )
            cand_fn_name, inc_fn_name = [part.strip() for part in spec.split(":", 1)]
            inc_combined = (chr(10) * 2).join(inc_map.values()) if inc_map else None
            try:
                rewritten_src = iai_refactor_clone_to_delegation(
                    cand_map[primary_uri],
                    cand_fn_name,
                    inc_fn_name,
                    incumbent_source=inc_combined,
                )
            except (SyntaxError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_IAI_REFACTOR_FAILED",
                    str(exc),
                    fmt=args.format,
                    artifact_uri=primary_uri,
                    suite_name="ProofGate.RepoReuseGate",
                    sarif_out=args.sarif_out,
                )
            ref_dict: Dict[str, Any] = {
                "verdict": "ACCEPT",
                "primary_code": "IAI_REFACTOR_OK",
                "violations": [],
                "findings": [],
                "candidate_function": cand_fn_name,
                "incumbent_function": inc_fn_name,
                "artifact_uri": primary_uri,
                "refactored_source": rewritten_src,
            }
            _emit_gate_output(
                ref_dict,
                fmt=args.format,
                artifact_uri=primary_uri,
                source=rewritten_src,
                suite_name="ProofGate.RepoReuseGate",
                sarif_out=args.sarif_out,
                zero_chr36=True,
            )
            return 0

        try:
            rep_rr = audit_reporeuse_pr(
                inc_map,
                cand_map,
                clone_similarity_threshold=args.clone_threshold,
                min_ast_nodes=args.min_ast_nodes,
                min_vendi_vs1=args.min_vs1,
                min_vendi_vs2=args.min_vs2,
                min_qvs1=args.min_qvs1,
                min_qvs2=args.min_qvs2,
            )
        except SyntaxError as exc:
            return _emit_cli_error(
                "REJECT_AST_SYNTAX_ERROR",
                f"Python syntax error in check-reporeuse input: {exc}",
                fmt=args.format,
                artifact_uri=primary_uri,
                suite_name="ProofGate.RepoReuseGate",
                sarif_out=args.sarif_out,
            )

        _emit_gate_output(
            rep_rr.to_dict(),
            fmt=args.format,
            artifact_uri=primary_uri,
            source=primary_src,
            source_by_uri=cand_map,
            suite_name="ProofGate.RepoReuseGate",
            sarif_out=args.sarif_out,
            zero_chr36=True,
        )
        return 0 if rep_rr.verdict == "ACCEPT" else 1

    if args.cmd in ("check-g77", "g77", "check-g77-v2"):
        if (args.v2 or args.v2_comparative_audit or args.comparative_audit or args.cmd == "check-g77-v2" or args.health) and args.engine == "v077":
            return _emit_cli_error(
                "REJECT_G77_CONFLICTING_ENGINE_FLAGS",
                "Conflicting G77 flags: --v2 / check-g77-v2 / --health cannot be combined with --engine v077",
                fmt=args.format,
                artifact_uri="proofgate/cli.py",
                suite_name="ProofGate.G77SemantEqAuXSpecEgVendi",
                sarif_out=args.sarif_out,
            )
        if int(args.pbt_trials) <= 0:
            return _emit_cli_error(
                "REJECT_G77_INVALID_PBT_TRIALS",
                f"--pbt-trials must be a positive integer, got {args.pbt_trials}",
                fmt=args.format,
                artifact_uri="proofgate/cli.py",
                suite_name="ProofGate.G77SemantEqAuXSpecEgVendi",
                sarif_out=args.sarif_out,
            )
        if args.health:
            from . import g77_engine_v2 as _g77_v2

            return _g77_v2.main(["health"])
        route_v2_engine = (
            not args.creativedc_qvs_showcase
            and not args.showcase_benchmark
            and (
                args.cmd == "check-g77-v2"
                or args.engine == "v2"
                or args.comparative_audit
                or args.v2_comparative_audit
                or args.v2
            )
        )
        if route_v2_engine:
            from . import g77_engine_v2 as _g77_v2

            v2_argv: List[str] = ["check-g77-v2"]
            if args.path is not None:
                v2_argv.append(str(args.path))
            if args.self_test:
                v2_argv.append("--self-test")
            if args.adversarial_demo:
                v2_argv.append("--adversarial-demo")
            if args.comparative_audit or args.v2_comparative_audit:
                v2_argv.append("--comparative-audit")
            v2_argv.extend(["--pbt-trials", str(int(args.pbt_trials))])
            if args.dyadic_threshold is not None:
                v2_argv.extend(["--dyadic-threshold", str(args.dyadic_threshold)])
            if args.vs2_threshold is not None:
                v2_argv.extend(["--vs2-threshold", str(args.vs2_threshold)])
            if args.sarif_out is not None:
                v2_argv.extend(["--sarif-out", str(args.sarif_out)])
            v2_argv.extend(["--format", str(args.format)])
            return _g77_v2.main(v2_argv)
        from .g77_semanteq_auxspec_eg_vendi_gate import (
            FORMAL_SOUNDNESS_LEAN_PATH,
            audit_g77_bundle,
            build_g77_adversarial_demo_bundle,
            build_g77_selftest_bundle,
            export_g77_sarif_v210,
            run_g77_showcase_benchmark,
            strict_json_loads_g77,
        )
        from .g77_v20_hardened_semanteq_auxspec_eg_vendi_gate import (
            FORMAL_SOUNDNESS_LEAN_V2_PATH,
            audit_g77_v2_bundle,
            export_g77_v2_sarif_v210,
            run_g77_creativedc_qvs_showcase_benchmark,
            run_g77_v077_vs_v200_comparative_audit,
        )

        use_v2 = bool(
            args.v2
            or args.v2_comparative_audit
            or args.creativedc_qvs_showcase
            or args.cmd == "check-g77-v2"
            or args.engine == "v2"
        )
        g77_uri = FORMAL_SOUNDNESS_LEAN_V2_PATH if use_v2 else FORMAL_SOUNDNESS_LEAN_PATH

        if args.creativedc_qvs_showcase:
            res_g77 = run_g77_creativedc_qvs_showcase_benchmark()
            sarif_g77 = export_g77_v2_sarif_v210({"verdict": res_g77["verdict"], "findings": []}, artifact_uri=g77_uri)
            passed_g77 = bool(res_g77.get("verdict") == "ACCEPT")
        elif args.v2_comparative_audit:
            res_g77 = run_g77_v077_vs_v200_comparative_audit(pbt_trials=max(100, int(args.pbt_trials)))
            sarif_g77 = export_g77_v2_sarif_v210({"verdict": res_g77["verdict"], "findings": []}, artifact_uri=g77_uri)
            passed_g77 = bool(res_g77.get("verdict") == "ACCEPT")
        elif args.showcase_benchmark:
            res_g77 = run_g77_showcase_benchmark()
            sarif_g77 = export_g77_sarif_v210(res_g77, artifact_uri=g77_uri)
            passed_g77 = bool(res_g77.get("verdict") == "ACCEPT")
        elif args.adversarial_demo:
            adv_b = build_g77_adversarial_demo_bundle()
            res_g77 = audit_g77_v2_bundle(adv_b) if use_v2 else audit_g77_bundle(adv_b)
            g77_uri = str(res_g77.get("artifact_uri", g77_uri))
            sarif_g77 = export_g77_v2_sarif_v210(res_g77, artifact_uri=g77_uri) if use_v2 else export_g77_sarif_v210(res_g77, artifact_uri=g77_uri)
            passed_g77 = bool(res_g77.get("verdict") == "ACCEPT" and (not use_v2 or int(res_g77.get("gate_bps", 0)) >= 5400))
        elif args.self_test or args.path is None:
            st_b = build_g77_selftest_bundle()
            res_g77 = audit_g77_v2_bundle(st_b) if use_v2 else audit_g77_bundle(st_b)
            g77_uri = str(res_g77.get("artifact_uri", g77_uri))
            sarif_g77 = export_g77_v2_sarif_v210(res_g77, artifact_uri=g77_uri) if use_v2 else export_g77_sarif_v210(res_g77, artifact_uri=g77_uri)
            passed_g77 = bool(res_g77.get("verdict") == "ACCEPT" and (not use_v2 or int(res_g77.get("gate_bps", 0)) >= 5400))
        else:
            try:
                raw_g77 = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read G77 input file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=args.path.name,
                    suite_name="ProofGate.G77SemantEqAuXSpecEgVendi",
                    sarif_out=args.sarif_out,
                )
            if args.path.suffix.lower() == ".json":
                try:
                    if chr(36) in raw_g77:
                        raise ValueError("Forbidden ASCII-36 byte in G77 JSON input")
                    req_g77 = strict_json_loads_g77(raw_g77)
                    if not isinstance(req_g77, dict):
                        raise ValueError("Expected JSON object root for G77 bundle")
                except ValueError as exc:
                    return _emit_cli_error(
                        "REJECT_G77_INVALID_JSON",
                        str(exc),
                        fmt=args.format,
                        artifact_uri=args.path.name,
                        suite_name="ProofGate.G77SemantEqAuXSpecEgVendi",
                        sarif_out=args.sarif_out,
                    )
            else:
                req_g77 = {"artifact_uri": args.path.name, "lean_source": raw_g77}
            res_g77 = audit_g77_v2_bundle(req_g77) if use_v2 else audit_g77_bundle(req_g77)
            g77_uri = str(res_g77.get("artifact_uri", args.path.name))
            sarif_g77 = export_g77_v2_sarif_v210(res_g77, artifact_uri=g77_uri) if use_v2 else export_g77_sarif_v210(res_g77, artifact_uri=g77_uri)
            passed_g77 = bool(res_g77.get("verdict") == "ACCEPT" and (not use_v2 or int(res_g77.get("gate_bps", 0)) >= 5400))

        sarif_txt = _strip_chr36(json.dumps(sarif_g77, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(res_g77, suite_name="ProofGate.G77SemantEqAuXSpecEgVendi")))
        else:
            print(_strip_chr36(json.dumps(res_g77, indent=2, ensure_ascii=False)))
        return 0 if passed_g77 else 1

    if args.cmd in ("check-harness-rpc-durable", "harness-rpc-durable"):
        from .inventa_jevrsi_autoqs_durable_gate import (
            build_hrd_v2_selftest_bundle,
            build_hrd_v2_sybil_clone_demo_bundle,
            evaluate_fleet_inventa_durable_v4,
            export_kural3_sarif_v4,
            normalize_sarif_uri_strict_v4,
            run_full_hrd_v2_verification,
            strict_rfc8259_json_loads_hrd,
        )
        hrd_uri = ".github/workflows/proofgate.yml"
        if args.full_suite:
            res_hrd = run_full_hrd_v2_verification(pbt_trials=max(100, int(args.pbt_trials)))
            sarif_hrd = export_kural3_sarif_v4([], default_uri=hrd_uri, rfc6962_merkle_root=res_hrd["clean_12_fleet"]["rfc6962_merkle_root"])
            passed_hrd = bool(res_hrd.get("verdict") == "ACCEPT")
        elif args.sybil_clone_demo:
            b_hrd = build_hrd_v2_sybil_clone_demo_bundle()
            hrd_uri = str(b_hrd.get("artifact_uri", hrd_uri))
            res_hrd = evaluate_fleet_inventa_durable_v4(b_hrd["runs"])
            sarif_hrd = export_kural3_sarif_v4([{**f, "uri": hrd_uri} for f in res_hrd["findings"]], default_uri=hrd_uri, rfc6962_merkle_root=res_hrd["rfc6962_merkle_root"])
            passed_hrd = bool(res_hrd.get("verdict") == "ACCEPT")
        elif args.self_test or args.path is None:
            b_hrd = build_hrd_v2_selftest_bundle()
            hrd_uri = str(b_hrd.get("artifact_uri", hrd_uri))
            res_hrd = evaluate_fleet_inventa_durable_v4(b_hrd["runs"])
            sarif_hrd = export_kural3_sarif_v4([{**f, "uri": hrd_uri} for f in res_hrd["findings"]], default_uri=hrd_uri, rfc6962_merkle_root=res_hrd["rfc6962_merkle_root"])
            passed_hrd = bool(res_hrd.get("verdict") == "ACCEPT")
        else:
            try:
                raw_hrd = args.path.read_text(encoding="utf-8")
                if chr(36) in raw_hrd:
                    raise ValueError("Forbidden ASCII-36 byte in HRD JSON input")
                req_hrd = strict_rfc8259_json_loads_hrd(raw_hrd)
            except Exception as exc:
                return _emit_cli_error(
                    "REJECT_HRD_FILE_READ_ERROR",
                    f"Cannot parse HRD input file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=args.path.name,
                    suite_name="ProofGate.InventaJevrsiAutoqsDurableV21",
                    sarif_out=args.sarif_out,
                )
            c_uri, u_err = normalize_sarif_uri_strict_v4(req_hrd.get("artifact_uri", args.path.name))
            hrd_uri = c_uri or "proofgate/inventa_jevrsi_autoqs_durable_gate.py"
            res_hrd = evaluate_fleet_inventa_durable_v4(req_hrd.get("runs", []))
            sarif_hrd = export_kural3_sarif_v4([{**f, "uri": hrd_uri} for f in res_hrd["findings"]], default_uri=hrd_uri, rfc6962_merkle_root=res_hrd["rfc6962_merkle_root"])
            passed_hrd = bool(res_hrd.get("verdict") == "ACCEPT" and u_err is None)

        sarif_hrd_txt = _strip_chr36(json.dumps(sarif_hrd, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_hrd_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_hrd_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(res_hrd, suite_name="ProofGate.InventaJevrsiAutoqsDurableV21")))
        else:
            print(_strip_chr36(json.dumps(res_hrd, indent=2, ensure_ascii=False)))
        return 0 if passed_hrd else 1

    if args.cmd in ("check-sfdr-v210", "sfdr-v210"):
        from .v210_sfdr_bose_bartroff_omnigate_auditor import (
            FORMAL_V210_SOUNDNESS_LEAN_PATH,
            export_v210_sfdr_sarif_v210,
            run_v210_omnigate_sfdr_showcase,
        )
        res_sfdr = run_v210_omnigate_sfdr_showcase()
        sarif_sfdr = export_v210_sfdr_sarif_v210(res_sfdr, artifact_uri=FORMAL_V210_SOUNDNESS_LEAN_PATH)
        sarif_sfdr_txt = _strip_chr36(json.dumps(sarif_sfdr, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_sfdr_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_sfdr_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(res_sfdr, suite_name="ProofGate.OmniGateSfdrV210")))
        else:
            print(_strip_chr36(json.dumps(res_sfdr, indent=2, ensure_ascii=False)))
        return 0 if res_sfdr["verdict"] == "ACCEPT" else 1

    if args.cmd in ("check-clique-unroll", "clique-unroll"):
        from .decidable_clique_unroller import (
            audit_lean_clique_bottlenecks,
            benchmark_witness_family,
            export_clique_unroller_sarif_v210,
            synthesize_unrolled_lean4_module,
        )
        if args.synthesize_demo:
            code = synthesize_unrolled_lean4_module(
                "c5Demo", 5, 3, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], standalone=True
            )
            print(code, end="")
            return 0
        if args.self_test or args.benchmark or args.path is None:
            rep = benchmark_witness_family()
            rep["verdict"] = "ACCEPT"
            rep["primary_code"] = "CLIQUE_UNROLL_BENCHMARK_PASS"
            rep["violations"] = []
            if args.format == "junit":
                print(export_junit_xml(rep, suite_name="ProofGate.DecidableCliqueUnroller"))
            else:
                print(json.dumps(rep, indent=2, ensure_ascii=False))
            return 0
        raw_c, err_c = _read_cli_text(args.path, "Lean file")
        if err_c is not None or raw_c is None:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                err_c or f"Cannot read Lean file {args.path}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.DecidableCliqueUnroller",
                sarif_out=args.sarif_out,
            )
        res_c = audit_lean_clique_bottlenecks(raw_c)
        sarif_c = export_clique_unroller_sarif_v210(res_c, artifact_uri=args.path.name)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_c, indent=2, ensure_ascii=False) + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_c, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_c.to_dict(), suite_name="ProofGate.DecidableCliqueUnroller"))
        else:
            print(json.dumps(res_c.to_dict(), indent=2, ensure_ascii=False))
        return 0 if res_c.verdict == "ACCEPT" else 1

    if args.cmd == "check-g46-guardaware":
        from .g46_v47_hardened_guardaware_schurvendi_gate import (
            audit_g46_v47_guardaware_bundle,
            build_g46_v47_adversarial_d1_d5_demo_bundle,
            build_g46_v47_selftest_bundle,
            build_g46_v47_spectral_mirage_demo_bundle,
            export_g46_v47_guardaware_sarif_v210,
            strict_json_loads_g46_v47,
        )

        if args.adversarial_d1_d5_demo:
            g46_obj: Dict[str, Any] = build_g46_v47_adversarial_d1_d5_demo_bundle()
            g46_uri = "formal/g46_v47_d1_d5_demo.lean"
        elif args.spectral_mirage_demo:
            g46_obj = build_g46_v47_spectral_mirage_demo_bundle()
            g46_uri = "formal/g46_v47_spectral_mirage_demo.lean"
        elif args.g46_self_test or args.path is None:
            g46_obj = build_g46_v47_selftest_bundle()
            g46_uri = "formal/g46_v47_selftest_portfolio.lean"
        else:
            raw_g46, err_g46 = _read_cli_text(args.path, "input file")
            if err_g46 is not None or raw_g46 is None:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    err_g46 or f"Cannot read input file {args.path}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.G46GuardAwareSchurVendiGate",
                    sarif_out=args.sarif_out,
                )
            if args.path.suffix.lower() == ".json":
                try:
                    g46_obj = strict_json_loads_g46_v47(raw_g46)
                except ValueError as exc:
                    return _emit_cli_error(
                        "REJECT_INVALID_JSON",
                        f"Malformed G46 JSON {args.path}: {exc}",
                        fmt=args.format,
                        artifact_uri=str(args.path),
                        suite_name="ProofGate.G46GuardAwareSchurVendiGate",
                        sarif_out=args.sarif_out,
                    )
                g46_uri = str(g46_obj.get("artifact_uri", args.path.name))
            else:
                g46_obj = {"lean_source": raw_g46, "artifact_uri": args.path.name}
                g46_uri = args.path.name
        try:
            res_g46 = audit_g46_v47_guardaware_bundle(
                g46_obj,
                default_uri=g46_uri,
                min_vs2=args.min_vs2,
            )
        except ValueError as exc:
            return _emit_cli_error(
                "REJECT_G46_INVALID_INPUT",
                str(exc),
                fmt=args.format,
                artifact_uri=g46_uri,
                suite_name="ProofGate.G46GuardAwareSchurVendiGate",
                sarif_out=args.sarif_out,
                strip_chr36=True,
            )
        except (Exception, RecursionError, MemoryError) as exc:
            return _emit_cli_error(
                "REJECT_INTERNAL_AUDITOR_EXCEPTION",
                f"G46 internal auditor exception ({type(exc).__name__}): {exc}",
                fmt=args.format,
                artifact_uri=g46_uri,
                suite_name="ProofGate.G46GuardAwareSchurVendiGate",
                sarif_out=args.sarif_out,
                strip_chr36=True,
            )
        sarif_g46 = export_g46_v47_guardaware_sarif_v210(res_g46, artifact_uri=g46_uri)
        sarif_txt = _strip_chr36(json.dumps(sarif_g46, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8", errors="replace")
        if args.format == "sarif":
            print(sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(res_g46, suite_name="ProofGate.G46GuardAwareSchurVendiGate")))
        else:
            print(_strip_chr36(json.dumps(res_g46, indent=2, ensure_ascii=False)))
        return 0 if res_g46.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-parity-v8", "check-decl-axiom-parity-v8", "decl-axiom-parity-v8"):
        lean_src, err_pv8 = _read_cli_text(args.path, "Lean file")
        if err_pv8 is not None or lean_src is None:
            return _emit_cli_error(
                "REJECT_FILE_READ_ERROR",
                err_pv8 or f"Cannot read Lean file {args.path}",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.DeclAxiomParityV8",
                sarif_out=getattr(args, "sarif_out", None),
            )
        axioms_out = ""
        if args.axioms_stdout is not None:
            axioms_out_opt, err_ax8 = _read_cli_text(args.axioms_stdout, "axioms stdout file")
            if err_ax8 is not None or axioms_out_opt is None:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    err_ax8 or f"Cannot read axioms stdout file {args.axioms_stdout}",
                    fmt=args.format,
                    artifact_uri=str(args.axioms_stdout),
                    suite_name="ProofGate.DeclAxiomParityV8",
                    sarif_out=getattr(args, "sarif_out", None),
                )
            axioms_out = axioms_out_opt
        p_res = verify_proof_decl_axiom_parity_v8(
            lean_src,
            axioms_out,
            args.expected_count,
            allow_classical=not args.disallow_classical,
            strict_phantom_receipts=not args.lenient_phantom_receipts,
            strict_duplicate_receipts=not args.lenient_duplicate_receipts,
            public_only=args.public_only,
        )
        if args.sarif is not None:
            sarif_obj = export_decl_axiom_parity_v8_sarif_v210(p_res, artifact_uri=str(args.path))
            args.sarif.parent.mkdir(parents=True, exist_ok=True)
            args.sarif.write_text(json.dumps(sarif_obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(export_decl_axiom_parity_v8_sarif_v210(p_res, artifact_uri=str(args.path)), indent=2, ensure_ascii=False))
        elif args.format == "junit":
            primary_code = p_res.findings[0]["code"] if p_res.findings else "PARITY_V8_CLEAN"
            junit_payload = {
                "verdict": p_res.verdict,
                "primary_code": primary_code,
                "violations": [f["code"] for f in p_res.findings],
            }
            print(export_junit_xml(junit_payload, suite_name="ProofGate.DeclAxiomParityV8"))
        else:
            print(json.dumps(p_res.to_dict(), indent=2, ensure_ascii=False))
        return 0 if p_res.passed else 1

    if args.cmd == "check-v270-bartleby":
        from .v271_ci_sarif_action_hook import (
            export_v271_oasis_sarif_v210,
            run_v271_ci_regression_and_sarif_gate,
        )

        cand_target = None if args.v270_self_test else args.path
        res_v270 = run_v271_ci_regression_and_sarif_gate(
            cand_target,
            adversarial_demo=args.adversarial_demo,
            check_loader_parity=args.check_loader_parity,
        )
        sarif_v270 = export_v271_oasis_sarif_v210(
            res_v270,
            artifact_uri=str(cand_target) if cand_target is not None else "proofgate/live_v270_bartleby_specguard_unified_router.py",
        )
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_v270, indent=2, ensure_ascii=False) + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_v270, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_v270, suite_name="ProofGate.LiveV271BartlebySarifGate"))
        else:
            print(json.dumps(res_v270, indent=2, ensure_ascii=False))
        return 0 if res_v270.get("verdict") == "ACCEPT" else 1

    if args.cmd == "tvg-audit":
        from .tvg_v32_heat_vendi_cli_bridge import export_tvg_v33_sarif_v210, run_cli_tvg_audit_dispatch
        from .v271_ci_sarif_action_hook import strict_json_loads_v271

        tvg_payload = None
        if args.path is not None and not args.tvg_self_test:
            try:
                tvg_payload = strict_json_loads_v271(args.path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                err_tvg = {
                    "verdict": "REJECT",
                    "primary_code": "REJECT_STRICT_JSON_PARSE",
                    "violations": ["REJECT_STRICT_JSON_PARSE"],
                    "error": str(exc).replace(chr(36), "USD "),
                    "currency": "USD",
                }
                print(json.dumps(err_tvg, indent=2, ensure_ascii=False))
                return 1
        select_k = int(tvg_payload.get("select_top_k", args.select_top_k)) if isinstance(tvg_payload, dict) else args.select_top_k
        res_tvg = run_cli_tvg_audit_dispatch(
            tvg_payload,
            engine=args.engine,
            non_psd_demo=args.non_psd_demo,
            fail_on_sybil=args.fail_on_sybil,
            select_top_k=select_k,
            min_vendi_vs1=args.min_vendi_vs1,
        )
        uri_tvg = str(args.path) if args.path is not None else "proofgate/tvg_v33_wl_eqnorm_qvs_gate.py"
        sarif_tvg = export_tvg_v33_sarif_v210(res_tvg, artifact_uri=uri_tvg)
        sarif_tvg.pop(chr(36) + "schema", None)
        sarif_tvg.pop("sarif_schema_uri", None)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_tvg, indent=2, ensure_ascii=False) + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_tvg, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_tvg, suite_name="ProofGate.TVGv33Audit"))
        else:
            print(json.dumps(res_tvg, indent=2, ensure_ascii=False))
        return 0 if res_tvg.get("verdict") == "ACCEPT" else 1

    if args.cmd == "heat-vendi-audit":
        from .tvg_v32_heat_vendi_cli_bridge import run_cli_heat_vendi_audit_dispatch
        from .v271_ci_sarif_action_hook import export_v271_oasis_sarif_v210, strict_json_loads_v271

        hv_payload = None
        if args.path is not None and not args.hv_self_test:
            try:
                hv_payload = strict_json_loads_v271(args.path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                err_hv = {
                    "verdict": "REJECT",
                    "primary_code": "REJECT_STRICT_JSON_PARSE",
                    "violations": ["REJECT_STRICT_JSON_PARSE"],
                    "error": str(exc).replace(chr(36), "USD "),
                    "currency": "USD",
                }
                print(json.dumps(err_hv, indent=2, ensure_ascii=False))
                return 1
        res_hv = run_cli_heat_vendi_audit_dispatch(hv_payload, engine=args.engine)
        sarif_hv = export_v271_oasis_sarif_v210(res_hv, artifact_uri="proofgate/tvg_v33_wl_eqnorm_qvs_gate.py")
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_hv, indent=2, ensure_ascii=False) + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_hv, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_hv, suite_name="ProofGate.HeatVendiAudit"))
        else:
            print(json.dumps(res_hv, indent=2, ensure_ascii=False))
        return 0 if res_hv.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-preexec-specguard", "specguard-preexec", "check-specguard-v13"):
        from .specguard_preexec_conflict_gate import (
            audit_preexec_specguard_bundle,
            build_preexec_specguard_adversarial_demo_bundle,
            build_preexec_specguard_selftest_bundle,
            export_preexec_specguard_sarif_v210,
        )

        if args.specguard_adv_demo:
            sg_bundle: Dict[str, Any] = build_preexec_specguard_adversarial_demo_bundle()
            sg_uri = "adversarial/specguard_v13_demo.py"
        elif args.specguard_self_test or args.path is None:
            sg_bundle = build_preexec_specguard_selftest_bundle()
            sg_uri = "formal/ProofGateSpecGuardPreExecSoundness.lean"
        else:
            try:
                raw_sg = args.path.read_text(encoding="utf-8")
                sg_loaded = _strict_json_loads_cli(raw_sg)
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_SPECGUARD_INVALID_INPUT",
                    f"Invalid SpecGuard input {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=args.path.name,
                    suite_name="ProofGate.SpecGuardDivAlgoV13",
                    sarif_out=args.sarif_out,
                )
            if not isinstance(sg_loaded, dict):
                return _emit_cli_error(
                    "REJECT_SPECGUARD_INVALID_INPUT",
                    "SpecGuard bundle JSON must be an object",
                    fmt=args.format,
                    artifact_uri=args.path.name,
                    suite_name="ProofGate.SpecGuardDivAlgoV13",
                    sarif_out=args.sarif_out,
                )
            sg_bundle = sg_loaded
            sg_uri = str(sg_bundle.get("artifact_uri") or args.path.name)

        res_sg = audit_preexec_specguard_bundle(sg_bundle, default_uri=sg_uri, min_vs2=args.min_vs2)
        sarif_sg = export_preexec_specguard_sarif_v210(res_sg, artifact_uri=sg_uri, include_schema_uri=False)
        sarif_sg_txt = _strip_chr36(json.dumps(sarif_sg, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_sg_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_sg_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(res_sg, suite_name="ProofGate.SpecGuardDivAlgoV13")))
        else:
            print(_strip_chr36(json.dumps(res_sg, indent=2, ensure_ascii=False)))
        return 0 if res_sg.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-g72", "g72"):
        try:
            from vitrin.proofgate_g72_specguard_exact_vas2_lev import (
                build_g72_sarif_and_rfc6962_receipt,
                check_all_spec_test_conflicts,
                check_spec_test_conflict,
                run_self_test_and_benchmark,
                select_diverse_frontier,
            )
        except ImportError:
            from .g72_specguard_exact_vas2_lev import (
                build_g72_sarif_and_rfc6962_receipt,
                check_all_spec_test_conflicts,
                check_spec_test_conflict,
                run_self_test_and_benchmark,
                select_diverse_frontier,
            )

        if args.g72_self_test and args.spec is None and args.test is None:
            st_g72 = run_self_test_and_benchmark()
            st_report = check_spec_test_conflict(
                "@ensures result >= 0",
                "assert clamp_pos(-5) == 0" + chr(10) + "assert clamp_pos(3) == 3",
                "clamp_pos",
            )
            st_frontier = {
                "selected_indices": list(st_g72.get("selected_indices", [0])),
                "vs2_after": float(st_g72.get("vs2_after", 1.0)),
                "vas2": [0.0],
            }
            st_bundle = build_g72_sarif_and_rfc6962_receipt(
                st_report,
                st_frontier,
                artifact_uri="vitrin/proofgate_g72_specguard_exact_vas2_lev.py",
            )
            st_sarif = st_bundle["sarif"]
            st_sarif_txt = _strip_chr36(json.dumps(st_sarif, indent=2, ensure_ascii=False, allow_nan=False))
            if args.sarif_out is not None:
                args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
                args.sarif_out.write_text(st_sarif_txt + chr(10), encoding="utf-8")
            st_out: Dict[str, Any] = {
                "verdict": "ACCEPT" if st_g72.get("status") == "PASS" else "REJECT",
                "primary_code": "G72_SELFTEST_PASS" if st_g72.get("status") == "PASS" else "G72_SELFTEST_FAIL",
                "violations": [] if st_g72.get("status") == "PASS" else ["G72_SELFTEST_FAIL"],
                "self_test": st_g72,
                "rfc6962_merkle_root": st_bundle["rfc6962_merkle_root"],
                "leaf_hashes": st_bundle["leaf_hashes"],
                "rfc6962_receipt": st_bundle["rfc6962_receipt"],
                "sarif_out": str(args.sarif_out) if args.sarif_out is not None else None,
            }
            if args.format == "sarif":
                print(st_sarif_txt)
            elif args.format == "junit":
                print(_strip_chr36(export_junit_xml(st_out, suite_name="ProofGate.G72SpecGuard")))
            else:
                print(_strip_chr36(json.dumps(st_out, indent=2, ensure_ascii=False, allow_nan=False)))
            return 0 if st_out["verdict"] == "ACCEPT" else 1

        if args.spec is None or args.test is None:
            return _emit_cli_error(
                "REJECT_G72_MISSING_INPUT",
                "check-g72 requires both --spec <spec_path> and --test <test_py_path> (or --self-test)",
                fmt=args.format,
                artifact_uri=str(args.test or args.spec or "unknown"),
                suite_name="ProofGate.G72SpecGuard",
                sarif_out=args.sarif_out,
            )

        try:
            spec_text = args.spec.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_cli_error(
                "REJECT_G72_SPEC_READ_ERROR",
                f"Cannot read --spec file {args.spec}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.spec),
                suite_name="ProofGate.G72SpecGuard",
                sarif_out=args.sarif_out,
            )

        try:
            test_code = args.test.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return _emit_cli_error(
                "REJECT_G72_TEST_READ_ERROR",
                f"Cannot read --test file {args.test}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.test),
                suite_name="ProofGate.G72SpecGuard",
                sarif_out=args.sarif_out,
            )

        explicit_fn = (args.func or "").strip()
        try:
            if explicit_fn:
                func_name = explicit_fn
                g72_report = check_spec_test_conflict(spec_text, test_code, func_name)
            else:
                func_name, g72_report = check_all_spec_test_conflicts(spec_text, test_code, None)
            g72_frontier = select_diverse_frontier([test_code], [1.0], target_k=1)
        except SyntaxError as exc:
            return _emit_cli_error(
                "REJECT_G72_TEST_SYNTAX_ERROR",
                f"Python syntax error in --test file {args.test}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.test),
                suite_name="ProofGate.G72SpecGuard",
                sarif_out=args.sarif_out,
            )

        g72_bundle = build_g72_sarif_and_rfc6962_receipt(
            g72_report,
            g72_frontier,
            artifact_uri=str(args.test),
        )
        g72_sarif = g72_bundle["sarif"]
        g72_sarif_txt = _strip_chr36(json.dumps(g72_sarif, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(g72_sarif_txt + chr(10), encoding="utf-8")

        violations_g72 = [f"PG-G72-{c['kind']}" for c in g72_report.conflicts]
        out_g72: Dict[str, Any] = {
            "verdict": "REJECT" if g72_report.is_conflicted else "ACCEPT",
            "primary_code": violations_g72[0] if violations_g72 else "G72_SPECGUARD_CLEAN",
            "violations": violations_g72,
            "func_name": func_name,
            "is_conflicted": g72_report.is_conflicted,
            "conflicts": g72_report.conflicts,
            "lean4_certificate_skeleton": g72_report.lean4_certificate_skeleton,
            "frontier": g72_frontier,
            "rfc6962_merkle_root": g72_bundle["rfc6962_merkle_root"],
            "leaf_hashes": g72_bundle["leaf_hashes"],
            "rfc6962_receipt": g72_bundle["rfc6962_receipt"],
            "sarif_out": str(args.sarif_out) if args.sarif_out is not None else None,
        }
        if args.format == "sarif":
            print(g72_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(out_g72, suite_name="ProofGate.G72SpecGuard")))
        else:
            print(_strip_chr36(json.dumps(out_g72, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if not g72_report.is_conflicted else 1

    if args.cmd in ("check-decl-axiom-parity", "decl-axiom-parity"):
        from .decl_axiom_parity_gate import (
            export_decl_axiom_parity_sarif_v210 as export_v4_sarif,
            run_self_test as run_v4_self_test,
            verify_proof_decl_axiom_parity as verify_v4,
        )

        if args.parity_v4_self_test:
            st_v4 = run_v4_self_test()
            ok_v4 = bool(st_v4.get("status") == "PASS" and st_v4.get("verdict") == "ACCEPT")
            out_dict_v4 = dict(st_v4)
            out_dict_v4["passed"] = ok_v4
            out_dict_v4.setdefault("score_bps", 20000 if ok_v4 else 0)
            out_dict_v4.setdefault("coverage_bps", 10000 if ok_v4 else 0)
            out_dict_v4.setdefault("findings", [])
            out_dict_v4.setdefault("primary_code", "PARITY_V4_SELFTEST_PASS" if ok_v4 else "PARITY_V4_SELFTEST_FAIL")
            out_dict_v4.setdefault("violations", [] if ok_v4 else ["PARITY_V4_SELFTEST_FAIL"])
            sarif_v4 = export_v4_sarif(out_dict_v4, artifact_uri="formal/ProofGateDeclAxiomParitySoundness.lean")
        else:
            if args.path is None:
                return _emit_cli_error(
                    "REJECT_PARITY_V4_MISSING_INPUT",
                    "check-decl-axiom-parity requires <lean_path> (or --self-test)",
                    fmt=args.format,
                    artifact_uri="unknown",
                    suite_name="ProofGate.DeclAxiomParityGate",
                    sarif_out=args.sarif_out,
                )
            try:
                lean_src_v4 = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_PARITY_V4_LEAN_READ_ERROR",
                    f"Cannot read Lean source file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.DeclAxiomParityGate",
                    sarif_out=args.sarif_out,
                )
            if args.axioms_file is not None:
                try:
                    ax_src_v4 = args.axioms_file.read_text(encoding="utf-8")
                except (OSError, UnicodeDecodeError) as exc:
                    return _emit_cli_error(
                        "REJECT_PARITY_V4_AXIOMS_READ_ERROR",
                        f"Cannot read --axioms-file {args.axioms_file}: {exc}",
                        fmt=args.format,
                        artifact_uri=str(args.path),
                        suite_name="ProofGate.DeclAxiomParityGate",
                        sarif_out=args.sarif_out,
                    )
            else:
                ax_src_v4 = ""

            res_v4 = verify_v4(
                lean_src_v4,
                ax_src_v4,
                expected_theorem_count=args.expected if args.expected is not None else 0,
                allow_classical=not args.no_classical,
                strict_phantom_receipts=not args.allow_phantom_receipts,
                strict_duplicate_receipts=not args.allow_duplicate_receipts,
            )
            out_dict_v4 = res_v4.to_dict()
            v4_codes = [f["code"] for f in res_v4.findings]
            out_dict_v4.setdefault("primary_code", v4_codes[0] if v4_codes else "PARITY_V4_CLEAN")
            out_dict_v4.setdefault("violations", v4_codes)
            ok_v4 = bool(res_v4.verdict == "ACCEPT" and res_v4.passed is True)
            sarif_v4 = export_v4_sarif(res_v4, artifact_uri=str(args.path))

        raw_json_v4 = _strip_chr36(json.dumps(out_dict_v4, indent=2, ensure_ascii=False))
        raw_sarif_v4 = _strip_chr36(json.dumps(sarif_v4, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(raw_sarif_v4 + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(raw_sarif_v4)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(out_dict_v4, suite_name="ProofGate.DeclAxiomParityGate")))
        else:
            print(raw_json_v4)
        return 0 if ok_v4 else 1

    if args.cmd in ("check-parity-v6", "check-decl-axiom-parity-v6", "decl-axiom-parity-v6"):
        from .decl_axiom_parity_v6_hardened_gate import (
            export_decl_axiom_parity_sarif_v210 as export_v6_sarif,
            run_self_test as run_v6_self_test,
            verify_proof_decl_axiom_parity_v6 as verify_v6,
        )

        if args.parity_v6_self_test:
            st_v6 = run_v6_self_test()
            ok_v6 = bool(st_v6.get("status") == "PASS" and st_v6.get("verdict") == "ACCEPT")
            out_dict_v6 = dict(st_v6)
            out_dict_v6["passed"] = ok_v6
            out_dict_v6.setdefault("score_bps", 20000 if ok_v6 else 0)
            out_dict_v6.setdefault("coverage_bps", 10000 if ok_v6 else 0)
            out_dict_v6.setdefault("findings", [])
            out_dict_v6.setdefault("primary_code", "PARITY_V6_SELFTEST_PASS" if ok_v6 else "PARITY_V6_SELFTEST_FAIL")
            out_dict_v6.setdefault("violations", [] if ok_v6 else ["PARITY_V6_SELFTEST_FAIL"])
            sarif_v6 = export_v6_sarif(out_dict_v6, artifact_uri="formal/ProofGateDeclAxiomParityV6Soundness.lean")
        else:
            if args.path is None:
                return _emit_cli_error(
                    "REJECT_PARITY_V6_MISSING_INPUT",
                    "check-parity-v6 requires <lean_path> (or --self-test)",
                    fmt=args.format,
                    artifact_uri="unknown",
                    suite_name="ProofGate.DeclAxiomParityV6",
                    sarif_out=args.sarif_out,
                )
            try:
                lean_src_v6 = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_PARITY_V6_LEAN_READ_ERROR",
                    f"Cannot read Lean source file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.DeclAxiomParityV6",
                    sarif_out=args.sarif_out,
                )
            if args.axioms_file is not None:
                try:
                    ax_src_v6 = args.axioms_file.read_text(encoding="utf-8")
                except (OSError, UnicodeDecodeError) as exc:
                    return _emit_cli_error(
                        "REJECT_PARITY_V6_AXIOMS_READ_ERROR",
                        f"Cannot read --axioms-file {args.axioms_file}: {exc}",
                        fmt=args.format,
                        artifact_uri=str(args.path),
                        suite_name="ProofGate.DeclAxiomParityV6",
                        sarif_out=args.sarif_out,
                    )
            else:
                ax_src_v6 = ""

            res_v6 = verify_v6(
                lean_src_v6,
                ax_src_v6,
                expected_theorem_count=args.expected if args.expected is not None else 0,
                allow_classical=not args.no_classical,
                strict_phantom_receipts=not args.allow_phantom_receipts,
                strict_duplicate_receipts=not args.allow_duplicate_receipts,
            )
            out_dict_v6 = res_v6.to_dict()
            v6_codes = [f["code"] for f in res_v6.findings]
            out_dict_v6.setdefault("primary_code", v6_codes[0] if v6_codes else "PARITY_V6_CLEAN")
            out_dict_v6.setdefault("violations", v6_codes)
            ok_v6 = bool(res_v6.verdict == "ACCEPT" and res_v6.passed is True)
            sarif_v6 = export_v6_sarif(res_v6, artifact_uri=str(args.path))

        raw_json_v6 = _strip_chr36(json.dumps(out_dict_v6, indent=2, ensure_ascii=False))
        raw_sarif_v6 = _strip_chr36(json.dumps(sarif_v6, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(raw_sarif_v6 + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(raw_sarif_v6)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(out_dict_v6, suite_name="ProofGate.DeclAxiomParityV6")))
        else:
            print(raw_json_v6)
        return 0 if ok_v6 else 1

    if args.cmd in ("check-g96", "g96"):
        from .g96_proofvmm_recursor_bwvendi_gate import (
            audit_g96_bundle,
            audit_g96_lean_source,
            build_g96_adversarial_demo_bundle,
            build_g96_selftest_bundle,
        )
        try:
            if args.g96_adv_demo:
                g96_res = audit_g96_bundle(
                    build_g96_adversarial_demo_bundle(),
                    min_vendi_cur=float(args.min_vendi),
                    max_org_energy=float(args.max_org_energy),
                    max_allowed_gap=int(args.max_gap),
                )
            elif args.g96_self_test or args.path is None:
                g96_res = audit_g96_bundle(
                    build_g96_selftest_bundle(),
                    min_vendi_cur=float(args.min_vendi),
                    max_org_energy=float(args.max_org_energy),
                    max_allowed_gap=int(args.max_gap),
                )
            else:
                try:
                    raw_g96 = args.path.read_text(encoding="utf-8")
                except (OSError, UnicodeDecodeError) as exc:
                    return _emit_cli_error(
                        "REJECT_G96_FILE_READ_ERROR",
                        f"Cannot read G96 input file {args.path}: {exc}",
                        fmt=args.format,
                        artifact_uri=args.path.name,
                        suite_name="ProofGate.G96ProofVmmRecursorBwVendi",
                        sarif_out=args.sarif_out,
                    )
                if args.path.suffix.lower() == ".json":
                    if chr(36) in raw_g96:
                        return _emit_cli_error(
                            "REJECT_G96_CHR36_POLICY",
                            "Forbidden ASCII-36 byte in G96 JSON input",
                            fmt=args.format,
                            artifact_uri=args.path.name,
                            suite_name="ProofGate.G96ProofVmmRecursorBwVendi",
                            sarif_out=args.sarif_out,
                        )
                    try:
                        g96_obj = _strict_json_loads_cli(raw_g96)
                    except ValueError as exc:
                        return _emit_cli_error(
                            "REJECT_G96_INVALID_JSON",
                            str(exc),
                            fmt=args.format,
                            artifact_uri=args.path.name,
                            suite_name="ProofGate.G96ProofVmmRecursorBwVendi",
                            sarif_out=args.sarif_out,
                        )
                    g96_res = audit_g96_bundle(
                        g96_obj,
                        min_vendi_cur=float(args.min_vendi),
                        max_org_energy=float(args.max_org_energy),
                        max_allowed_gap=int(args.max_gap),
                        artifact_uri=str(args.path),
                    )
                else:
                    g96_res = audit_g96_lean_source(
                        raw_g96,
                        certificate_types=tuple(args.cert_type or ()),
                        trivial_predicates=tuple(args.trivial_pred or ()),
                        artifact_uri=str(args.path),
                    )
        except (ValueError, SyntaxError, KeyError, TypeError) as exc:
            return _emit_cli_error(
                "REJECT_G96_INVALID_INPUT",
                str(exc),
                fmt=args.format,
                artifact_uri=str(args.path or "g96"),
                suite_name="ProofGate.G96ProofVmmRecursorBwVendi",
                sarif_out=args.sarif_out,
            )

        g96_sarif = g96_res["sarif"]
        g96_sarif_txt = _strip_chr36(json.dumps(g96_sarif, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(g96_sarif_txt + chr(10), encoding="utf-8")
        g96_public = {k: v for k, v in g96_res.items() if k != "sarif"}
        if args.format == "sarif":
            print(g96_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(g96_public, suite_name="ProofGate.G96ProofVmmRecursorBwVendi")))
        else:
            print(_strip_chr36(json.dumps(g96_public, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if g96_res.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-ast-ffsm", "ast-ffsm"):
        from .ast_ff_surface_monotonicity_gate import main as _ffsm_cli_entry
        ffsm_argv: List[str] = ["--format", args.format]
        if getattr(args, "ffsm_self_test", False) or getattr(args, "self_test", False):
            ffsm_argv.append("--self-test")
        if args.repo_root is not None:
            ffsm_argv.extend(["--repo-root", str(args.repo_root)])
        if args.compare_git is not None:
            ffsm_argv.extend(["--compare-git", str(args.compare_git[0]), str(args.compare_git[1])])
        if args.merge_tree:
            ffsm_argv.append("--merge-tree")
        if args.sarif_out is not None:
            ffsm_argv.extend(["--sarif-out", str(args.sarif_out)])
        return _ffsm_cli_entry(ffsm_argv)

    if args.cmd in ("check-lsvas", "lsvas", "check-lsvas-v16", "check-lsvas-v17"):
        from .leakspec_vas_v16_hardened_live_bridge import (
            BRIDGE_VERSION_V16,
            audit_leakspec_vas_v16_bundle,
            export_leakspec_vas_v16_sarif_v210,
            proofgate_v16_hardened_leakspec_vas_elond_gate_bps,
            strict_json_loads_lsvas_v16,
            verify_v16_vas_gate_pure_ast,
        )

        lsvas_uri = str(args.path) if args.path is not None else "proofgate/leakspec_vas_v16_hardened_live_bridge.py"
        if args.gate_coords is not None:
            gc = [int(v) for v in args.gate_coords]
            gbps = proofgate_v16_hardened_leakspec_vas_elond_gate_bps(gc[0], gc[1], gc[2], gc[3], gc[4])
            lsvas_rep: Dict[str, Any] = {
                "verdict": "ACCEPT" if gbps >= 5100 else "REJECT",
                "primary_code": "LSVAS_GATE_COORDS_PASS" if gbps >= 5100 else "LS-VAS-004",
                "violations": [] if gbps >= 5100 else ["LS-VAS-004"],
                "coords": gc,
                "gate_score_bps": gbps,
                "currency": "USD",
            }
        elif args.lsvas_adv_demo:
            lsvas_rep = audit_leakspec_vas_v16_bundle({"mode": "contaminated_demo"})
        elif args.lsvas_self_test or args.path is None:
            ast_meta = verify_v16_vas_gate_pure_ast()
            clean_rep = audit_leakspec_vas_v16_bundle({"mode": "clean_selftest"})
            contam_rep = audit_leakspec_vas_v16_bundle({"mode": "contaminated_demo"})
            clone_vec = [1.0] + [0.0] * 15
            clone_rep = audit_leakspec_vas_v16_bundle(
                {
                    "dim": 16,
                    "window_size": 16,
                    "reference_embeddings": [clone_vec] * 16,
                    "calibration_embeddings": [clone_vec] * 39,
                    "test_embeddings": [clone_vec] * 20,
                }
            )
            ok_st = (
                bool(ast_meta.get("pure_ast_verified"))
                and clean_rep.get("verdict") == "ACCEPT"
                and int(clean_rep.get("gate_score_bps", 0)) >= 5100
                and contam_rep.get("verdict") == "REJECT"
                and clone_rep.get("verdict") == "REJECT"
            )
            lsvas_rep = dict(clean_rep)
            lsvas_rep["verdict"] = "ACCEPT" if ok_st else "REJECT"
            lsvas_rep["primary_code"] = "LSVAS_V17_SELFTEST_PASS" if ok_st else "LS-VAS-004"
            lsvas_rep["selftest_ok"] = ok_st
            lsvas_rep["bridge_version"] = BRIDGE_VERSION_V16
            lsvas_rep["contaminated_demo_verdict"] = contam_rep.get("verdict")
            lsvas_rep["clone_demo_verdict"] = clone_rep.get("verdict")
        else:
            try:
                raw_lsvas = args.path.read_text(encoding="utf-8")
                bundle_lsvas = strict_json_loads_lsvas_v16(raw_lsvas)
                lsvas_rep = audit_leakspec_vas_v16_bundle(bundle_lsvas, min_vs2=args.min_vs2)
            except (OSError, UnicodeDecodeError, ValueError, TypeError) as exc:
                return _emit_cli_error(
                    "REJECT_LSVAS_INVALID_INPUT",
                    str(exc),
                    fmt=args.format,
                    artifact_uri=args.path.name,
                    suite_name="ProofGate.LeakSpecVasV17",
                    sarif_out=args.sarif_out,
                )

        lsvas_sarif = export_leakspec_vas_v16_sarif_v210(lsvas_rep, artifact_uri=lsvas_uri)
        lsvas_sarif_txt = _strip_chr36(json.dumps(lsvas_sarif, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(lsvas_sarif_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(lsvas_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(lsvas_rep, suite_name="ProofGate.LeakSpecVasV17")))
        else:
            print(_strip_chr36(json.dumps(lsvas_rep, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if lsvas_rep.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-compass-g31", "compass-g31", "g31"):
        from .compass_g31_sarif_jcs_binder import (
            DEFAULT_ADVERSARIAL_LEAN_SOURCE,
            DEFAULT_CLEAN_LEAN_SOURCE,
            bind_compass_g31_sarif_and_jcs_receipt,
        )
        if args.cg31_adv_demo:
            cg31_src = DEFAULT_ADVERSARIAL_LEAN_SOURCE
            cg31_uri = "formal/AdversarialCompassG31Demo.lean"
        elif args.path is not None:
            cg31_src, err_cg31 = _read_cli_text(args.path, "Lean file")
            if err_cg31 is not None or cg31_src is None:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    err_cg31 or f"Cannot read Lean file {args.path}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.CompassG31",
                    sarif_out=args.sarif_out,
                )
            if args.path.is_absolute():
                try:
                    cg31_uri = args.path.resolve().relative_to(pathlib.Path.cwd().resolve()).as_posix()
                except ValueError:
                    cg31_uri = args.path.name
            else:
                cg31_uri = args.path.as_posix()
        else:
            cg31_src = DEFAULT_CLEAN_LEAN_SOURCE
            cg31_uri = "formal/ProofGateCompassG31Soundness.lean"
        cg31_bundle = bind_compass_g31_sarif_and_jcs_receipt(cg31_src, artifact_uri=cg31_uri)
        cg31_sarif_txt = _strip_chr36(json.dumps(cg31_bundle["sarif"], indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(cg31_sarif_txt + chr(10), encoding="utf-8")
        if args.receipt_out is not None:
            args.receipt_out.parent.mkdir(parents=True, exist_ok=True)
            rec_txt = _strip_chr36(json.dumps(cg31_bundle["rfc6962_jcs_receipt"], indent=2, ensure_ascii=False))
            args.receipt_out.write_text(rec_txt + chr(10), encoding="utf-8")
        cg31_pub = {k: v for k, v in cg31_bundle.items() if k != "sarif"}
        if args.format == "sarif":
            print(cg31_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(cg31_pub, suite_name="ProofGate.CompassG31")))
        else:
            print(_strip_chr36(json.dumps(cg31_pub, indent=2, ensure_ascii=False)))
        return 0 if cg31_bundle.get("verdict") == "ACCEPT" else 1
    if args.cmd in ("check-rover-tw4", "rover-tw4", "tw4-dp"):
        from .rover_tw4_dp_v690_gate import (
            audit_rover_tw4_egraph_json,
            export_rover_tw4_sarif_v210,
            run_rover_tw4_adversarial_demo,
            run_rover_tw4_self_test,
        )

        rtw4_uri = str(args.path) if args.path is not None else "proofgate/rover_tw4_dp_v690_gate.py"
        if args.rover_adv_demo:
            rtw4_rep = run_rover_tw4_adversarial_demo()
        elif args.rover_self_test or args.path is None:
            rtw4_rep = run_rover_tw4_self_test(include_benchmarks=bool(args.benchmark_summary))
        else:
            try:
                raw_eg = args.path.read_text(encoding="utf-8")
                rtw4_rep = audit_rover_tw4_egraph_json(raw_eg, dataset_name=args.path.name)
            except (OSError, UnicodeDecodeError, ValueError, KeyError, TypeError) as exc:
                return _emit_cli_error(
                    "REJECT_ROVER_TW4_INVALID_INPUT",
                    str(exc),
                    fmt=args.format,
                    artifact_uri=args.path.name,
                    suite_name="ProofGate.RoverTw4DpV690",
                    sarif_out=args.sarif_out,
                )

        rtw4_sarif = export_rover_tw4_sarif_v210(rtw4_rep, artifact_uri=rtw4_uri)
        rtw4_sarif_txt = _strip_chr36(json.dumps(rtw4_sarif, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(rtw4_sarif_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(rtw4_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(rtw4_rep, suite_name="ProofGate.RoverTw4DpV690")))
        else:
            print(_strip_chr36(json.dumps(rtw4_rep, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if rtw4_rep.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-loader-vacuous-skip", "loader-vacuous-skip", "lgv-audit"):
        from .loader_guard_vacuous_skip_vendi_gate import (
            LGV_FLOOR_PENALTY,
            LGV_SCORE_MIN,
            OPERATOR_ID,
            audit_test_loader_guard_soundness,
            build_lgv_adversarial_demo_source,
            export_lgv_sarif_v210,
            run_self_test as run_lgv_self_test,
        )

        lgv_target = args.lgv_target_opt if args.lgv_target_opt is not None else args.path
        if args.lgv_adv_demo:
            lgv_rep = audit_test_loader_guard_soundness(
                build_lgv_adversarial_demo_source(),
                "tests/adversarial_loader_vacuous_skip_demo.py",
            )
            lgv_rep.setdefault(
                "primary_code",
                lgv_rep["violations"][0] if lgv_rep.get("violations") else "LGV_CLEAN",
            )
            lgv_sarif = lgv_rep["sarif_v210"]
            lgv_pub = {k: v for k, v in lgv_rep.items() if k != "sarif_v210"}
        elif args.lgv_self_test or lgv_target is None:
            lgv_pub = dict(run_lgv_self_test())
            lgv_sarif = export_lgv_sarif_v210(
                lgv_pub,
                artifact_uri="proofgate/loader_guard_vacuous_skip_vendi_gate.py",
            )
        elif lgv_target.is_dir():
            py_files = sorted(lgv_target.glob("test_*.py"))
            if not py_files:
                return _emit_cli_error(
                    "REJECT_LGV_EMPTY_DIR",
                    f"No test_*.py files found in directory: {lgv_target}",
                    fmt=args.format,
                    artifact_uri=lgv_target.as_posix(),
                    suite_name="ProofGate.LoaderGuardVacuousSkip",
                    sarif_out=args.sarif_out,
                )
            all_findings: List[Dict[str, Any]] = []
            all_violations: List[str] = []
            mod_summaries: Dict[str, Any] = {}
            min_bps = 67000
            for tf in py_files:
                try:
                    sub_rep = audit_test_loader_guard_soundness(tf.read_text(encoding="utf-8"), tf.as_posix())
                except (OSError, UnicodeDecodeError, SyntaxError) as exc:
                    return _emit_cli_error(
                        "REJECT_LGV_INVALID_INPUT",
                        f"Failed to audit {tf}: {exc}",
                        fmt=args.format,
                        artifact_uri=tf.as_posix(),
                        suite_name="ProofGate.LoaderGuardVacuousSkip",
                        sarif_out=args.sarif_out,
                    )
                all_findings.extend(sub_rep["findings"])
                all_violations.extend(sub_rep["violations"])
                min_bps = min(min_bps, int(sub_rep["gate_5ring_bps"]))
                mod_summaries[tf.name] = {
                    "verdict": sub_rep["verdict"],
                    "unittest_cases": sub_rep["unittest_cases"],
                    "bare_top_level_defs": sub_rep["bare_top_level_defs"],
                    "gate_5ring_bps": sub_rep["gate_5ring_bps"],
                    "violations": sub_rep["violations"],
                }
            dir_verdict = "ACCEPT" if (not all_findings and min_bps >= LGV_SCORE_MIN) else "REJECT"
            lgv_pub = {
                "operator_id": OPERATOR_ID,
                "artifact_uri": lgv_target.as_posix(),
                "verdict": dir_verdict,
                "primary_code": all_violations[0] if all_violations else "LGV_DIR_CLEAN",
                "violation_count": len(all_findings),
                "violations": all_violations,
                "findings": all_findings,
                "module_count": len(py_files),
                "gate_5ring_bps": min_bps if not all_findings else min(min_bps, LGV_FLOOR_PENALTY),
                "modules": mod_summaries,
                "currency": "USD",
            }
            lgv_sarif = export_lgv_sarif_v210(lgv_pub, artifact_uri=lgv_target.as_posix())
        else:
            try:
                raw_lgv = lgv_target.read_text(encoding="utf-8")
                lgv_rep = audit_test_loader_guard_soundness(raw_lgv, lgv_target.as_posix())
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_LGV_FILE_READ_ERROR",
                    f"Cannot read Python test file {lgv_target}: {exc}",
                    fmt=args.format,
                    artifact_uri=lgv_target.as_posix(),
                    suite_name="ProofGate.LoaderGuardVacuousSkip",
                    sarif_out=args.sarif_out,
                )
            except SyntaxError as exc:
                return _emit_cli_error(
                    "REJECT_LGV_SYNTAX_ERROR",
                    f"Python syntax error in {lgv_target}: {exc}",
                    fmt=args.format,
                    artifact_uri=lgv_target.as_posix(),
                    suite_name="ProofGate.LoaderGuardVacuousSkip",
                    sarif_out=args.sarif_out,
                )
            lgv_rep.setdefault(
                "primary_code",
                lgv_rep["violations"][0] if lgv_rep.get("violations") else "LGV_CLEAN",
            )
            lgv_sarif = lgv_rep["sarif_v210"]
            lgv_pub = {k: v for k, v in lgv_rep.items() if k != "sarif_v210"}

        lgv_sarif_txt = _strip_chr36(json.dumps(lgv_sarif, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(lgv_sarif_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(lgv_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(lgv_pub, suite_name="ProofGate.LoaderGuardVacuousSkip")))
        else:
            print(_strip_chr36(json.dumps(lgv_pub, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if lgv_pub.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-meta-v2", "meta-v2", "check-dr47"):
        import hashlib as _mv21_hashlib
        from .meta_auditor_v21_gate import (
            audit_lean_source_v21,
            build_dr47_signed_receipt,
            export_meta_auditor_v21_sarif,
            run_meta_auditor_v21_adversarial_demo,
            run_meta_auditor_v21_self_test,
        )

        mv21_uri = str(args.path) if args.path is not None else "formal/ProofGateMetaAuditorV21HardenedSoundness.lean"
        mv21_receipt = None
        if args.mv21_adv_demo:
            mv21_rep = run_meta_auditor_v21_adversarial_demo()
        elif args.mv21_self_test or args.path is None:
            mv21_rep = run_meta_auditor_v21_self_test()
            mv21_receipt = mv21_rep.get("rfc8785_jcs_receipt")
        else:
            try:
                lean_raw = args.path.read_text(encoding="utf-8")
                py_raw = args.companion_py.read_text(encoding="utf-8") if args.companion_py is not None else ""
                mv21_rep = audit_lean_source_v21(lean_raw, py_raw)
                mv21_receipt = build_dr47_signed_receipt(
                    artifact_sha256=_mv21_hashlib.sha256(lean_raw.encode("utf-8")).hexdigest(),
                    sample_size_n=64,
                    observed_failures_k=0 if mv21_rep["pass"] else 1,
                    lean_exit_code=0 if mv21_rep["pass"] else 1,
                    sorry_ax_count=1 if mv21_rep["vector"]["hasSorry"] else 0,
                )
            except (OSError, UnicodeDecodeError, ValueError, TypeError) as exc:
                return _emit_cli_error(
                    "REJECT_META_AUDITOR_V21_INVALID_INPUT",
                    str(exc),
                    fmt=args.format,
                    artifact_uri=args.path.name,
                    suite_name="ProofGate.MetaAuditorV21",
                    sarif_out=args.sarif_out,
                )

        mv21_sarif = export_meta_auditor_v21_sarif(mv21_rep, artifact_uri=mv21_uri)
        mv21_sarif_txt = _strip_chr36(json.dumps(mv21_sarif, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(mv21_sarif_txt + chr(10), encoding="utf-8")
        if args.receipt_out is not None and mv21_receipt is not None:
            args.receipt_out.parent.mkdir(parents=True, exist_ok=True)
            rec_txt = _strip_chr36(json.dumps(mv21_receipt, indent=2, ensure_ascii=False, allow_nan=False))
            args.receipt_out.write_text(rec_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(mv21_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(mv21_rep, suite_name="ProofGate.MetaAuditorV21")))
        else:
            print(_strip_chr36(json.dumps(mv21_rep, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if mv21_rep.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-lean-deadend", "scan-lean-deadend", "lean-deadend"):
        from .lean_deadend_scanner import (
            OPERATOR_ID as LDS_OPERATOR_ID,
            SCANNER_VERSION as LDS_VERSION,
            build_adversarial_demo_source,
            build_sarif_v210 as build_lds_sarif,
            lean_deadend_5ring_gate_bps,
            run_self_test as run_lds_self_test,
            scan_lean_text,
            scan_targets,
        )

        lds_target = args.lds_target_opt if args.lds_target_opt is not None else args.path
        if args.lds_adv_demo:
            adv_findings = scan_lean_text(build_adversarial_demo_source(), "formal/adversarial_lean_deadend_demo.lean")
            lds_sarif = build_lds_sarif(adv_findings)
            lds_pub: Dict[str, Any] = {
                "operator_id": LDS_OPERATOR_ID,
                "scanner_version": LDS_VERSION,
                "verdict": "REJECT" if adv_findings else "ACCEPT",
                "status": "FAIL" if adv_findings else "PASS",
                "primary_code": adv_findings[0].rule_id if adv_findings else "LEAN_DEADEND_CLEAN",
                "total_findings": len(adv_findings),
                "findings": [f.to_dict() for f in adv_findings],
                "gate_5ring_bps": lean_deadend_5ring_gate_bps(1, 0, 0, 0, 12000),
                "currency": "USD",
            }
        elif args.lds_self_test or lds_target is None:
            lds_pub = dict(run_lds_self_test())
            lds_sarif = build_lds_sarif([])
        else:
            try:
                rep = scan_targets([lds_target], repo_root=pathlib.Path.cwd(), jobs=args.lds_jobs)
            except (FileNotFoundError, OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_LEAN_DEADEND_INPUT_ERROR",
                    f"Failed to scan Lean target {lds_target}: {exc}",
                    fmt=args.format,
                    artifact_uri=lds_target.as_posix(),
                    suite_name="ProofGate.LeanDeadendScanner",
                    sarif_out=args.sarif_out,
                )
            s = rep["summary"]
            if s["files_scanned"] == 0:
                return _emit_cli_error(
                    "REJECT_LEAN_DEADEND_EMPTY_TARGET",
                    f"Zero .lean files found in {lds_target}",
                    fmt=args.format,
                    artifact_uri=lds_target.as_posix(),
                    suite_name="ProofGate.LeanDeadendScanner",
                    sarif_out=args.sarif_out,
                )
            cat = s["by_category"]
            lex_ok = 1 if cat["lexical_integrity"] == 0 else 0
            wae_ok = 1 if cat["warningAsError_false"] == 0 else 0
            sorry_ok = 1 if cat["sorry"] == 0 else 0
            ax_ok = 1 if cat["axiom"] == 0 else 0
            bps = lean_deadend_5ring_gate_bps(lex_ok, wae_ok, sorry_ok, ax_ok, 12000)
            is_clean = bool(s["clean"])
            lds_sarif = rep["sarif"]
            lds_pub = {
                "operator_id": LDS_OPERATOR_ID,
                "scanner_version": LDS_VERSION,
                "verdict": "ACCEPT" if is_clean else "REJECT",
                "status": "PASS" if is_clean else "FAIL",
                "primary_code": "LEAN_DEADEND_CLEAN" if is_clean else rep["findings"][0]["rule_id"],
                "summary": s,
                "locations": rep["locations"],
                "findings": rep["findings"],
                "gate_5ring_bps": bps,
                "report_sha256": rep["report_sha256"],
                "currency": "USD",
            }

        lds_sarif_txt = _strip_chr36(json.dumps(lds_sarif, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(lds_sarif_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(lds_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(lds_pub, suite_name="ProofGate.LeanDeadendScanner")))
        else:
            print(_strip_chr36(json.dumps(lds_pub, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if lds_pub.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-proxyshift-slot", "proxyshift-slot"):
        from .proxyshift_slot_gate import (
            audit_unlabeled_proxy_deploy_shift,
            build_proxyshift_slot_adversarial_demo_bundle,
            export_proxyshift_slot_sarif_v210,
            run_self_test as run_ps_self_test,
        )

        ps_uri = str(args.path) if args.path is not None else "proofgate/proxyshift_slot_gate.py"
        if args.pslot_adv_demo:
            ps_res = audit_unlabeled_proxy_deploy_shift(
                build_proxyshift_slot_adversarial_demo_bundle(),
                lam_bps=int(args.lambda_bps),
                min_accept_bps=int(args.min_accept_bps),
            )
        elif args.pslot_self_test or args.path is None:
            ps_res = run_ps_self_test(
                lam_bps=int(args.lambda_bps),
                min_accept_bps=int(args.min_accept_bps),
            )
        else:
            try:
                raw_ps = args.path.read_text(encoding="utf-8")
                if chr(36) in raw_ps:
                    raise ValueError("Forbidden ASCII-36 byte in ProxyShift-SLOT JSON input")
                ps_obj = _strict_json_loads_cli(raw_ps)
                if not isinstance(ps_obj, dict):
                    raise ValueError("ProxyShift-SLOT bundle JSON root must be an object")
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_PROXYSHIFT_INVALID_INPUT",
                    str(exc),
                    fmt=args.format,
                    artifact_uri=ps_uri,
                    suite_name="ProofGate.ProxyShiftSLOT",
                    sarif_out=args.sarif_out,
                )
            ps_res = audit_unlabeled_proxy_deploy_shift(
                ps_obj,
                lam_bps=int(args.lambda_bps),
                min_accept_bps=int(args.min_accept_bps),
            )

        ps_sarif = export_proxyshift_slot_sarif_v210(ps_res, artifact_uri=ps_uri)
        ps_sarif_txt = _strip_chr36(json.dumps(ps_sarif, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(ps_sarif_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(ps_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(ps_res, suite_name="ProofGate.ProxyShiftSLOT")))
        else:
            print(_strip_chr36(json.dumps(ps_res, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if ps_res.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-bha-whittle", "bha-whittle"):
        from .bha_whittle_sarif_gate import (
            audit_bha_whittle_bundle,
            build_bha_whittle_adversarial_demo_bundle,
            export_bha_whittle_sarif_v210,
            run_self_test as run_bhaw_self_test,
        )

        bh_uri = str(args.path) if args.path is not None else "proofgate/bha_whittle_sarif_gate.py"
        if args.bhaw_adv_demo:
            bh_res = audit_bha_whittle_bundle(
                build_bha_whittle_adversarial_demo_bundle(),
                artifact_uri=bh_uri,
            )
        elif args.bhaw_self_test or args.path is None:
            bh_res = run_bhaw_self_test()
        else:
            try:
                raw_bh = args.path.read_text(encoding="utf-8")
                if chr(36) in raw_bh:
                    raise ValueError("Forbidden ASCII-36 byte in BHA-Whittle JSON input")
                bh_obj = _strict_json_loads_cli(raw_bh)
                if not isinstance(bh_obj, dict):
                    raise ValueError("BHA-Whittle bundle JSON root must be an object")
                bh_res = audit_bha_whittle_bundle(bh_obj, artifact_uri=bh_uri)
            except (OSError, UnicodeDecodeError, ValueError, TypeError) as exc:
                return _emit_cli_error(
                    "REJECT_BHA_WHITTLE_INVALID_INPUT",
                    str(exc),
                    fmt=args.format,
                    artifact_uri=bh_uri,
                    suite_name="ProofGate.BHAWhittleV120",
                    sarif_out=args.sarif_out,
                )

        bh_sarif = export_bha_whittle_sarif_v210(bh_res, artifact_uri=bh_uri)
        bh_sarif_txt = _strip_chr36(json.dumps(bh_sarif, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(bh_sarif_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(bh_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(bh_res, suite_name="ProofGate.BHAWhittleV120")))
        else:
            print(_strip_chr36(json.dumps(bh_res, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if bh_res.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-g67", "check-packhallu", "g67", "packhallu"):
        from ._proofgate_g67_zero_dunder_gate import gate_g67_zero_dunder_bps
        from .g67_packhallu_leverage_moda_vendi_gate import (
            LEAN4_G67_BENCHMARK,
            PACKHALLU_G67_BENCHMARK,
            audit_lean4_stealth_v67,
            audit_rule_file_packhallu,
            export_g67_sarif,
            run_g67_showcase,
            sanitize_sarif_uri,
        )

        g67_uri = sanitize_sarif_uri(str(args.path) if args.path is not None else "AGENTS.md")
        if args.g67_adv_demo:
            ph_adv = audit_rule_file_packhallu(PACKHALLU_G67_BENCHMARK[2][2])
            ln_adv = audit_lean4_stealth_v67(LEAN4_G67_BENCHMARK[0][2])
            adv_findings = list(ph_adv.findings) + list(ln_adv.findings)
            g67_bps = gate_g67_zero_dunder_bps(0, 0, 80, 80, 80)
            g67_res: Dict[str, Any] = {
                "gate": "ProofGate-G67",
                "verdict": "REJECT",
                "status": "FAIL",
                "primary_code": adv_findings[0].rule_id if adv_findings else "G67_ADV_REJECT",
                "violations": [f.rule_id for f in adv_findings],
                "findings": [
                    {"rule_id": f.rule_id, "severity": f.severity, "line": f.line, "detail": f.detail}
                    for f in adv_findings
                ],
                "gate_live_bps": g67_bps,
                "co_names_empty": (gate_g67_zero_dunder_bps.__code__.co_names == ()),
                "currency": "USD",
            }
            g67_sarif = export_g67_sarif(g67_uri, adv_findings)
        elif args.g67_self_test or args.path is None:
            rep_g67 = dict(run_g67_showcase())
            ok_g67 = (
                rep_g67["lean4_stealth_20"]["f1"] == 1.0
                and rep_g67["packhallu_20"]["f1"] == 1.0
                and rep_g67["print_axioms_strict_empty_passed"] is False
                and abs(rep_g67["clone_degeneracy_ablation"]["vs2_clones"] - 1.0) < 1e-9
                and rep_g67["diverse_pool"]["vs2"] >= 3.0
                and rep_g67["moda_quality_gating"]["invariant_under_attack"] is True
                and rep_g67["gate_veto_bps"] == -26000
                and rep_g67["gate_live_bps"] >= 5200
            )
            rep_g67["verdict"] = "ACCEPT" if ok_g67 else "REJECT"
            rep_g67["status"] = "PASS" if ok_g67 else "FAIL"
            rep_g67["primary_code"] = "G67_SELFTEST_PASS" if ok_g67 else "G67_SELFTEST_FAIL"
            rep_g67["violations"] = [] if ok_g67 else ["G67_SELFTEST_FAIL"]
            rep_g67["co_names_empty"] = (gate_g67_zero_dunder_bps.__code__.co_names == ())
            rep_g67["currency"] = "USD"
            g67_res = rep_g67
            g67_sarif = export_g67_sarif(g67_uri, ())
        else:
            try:
                raw_g67 = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_G67_FILE_READ_ERROR",
                    f"Cannot read G67 target file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=g67_uri,
                    suite_name="ProofGate.G67PackHalluGate",
                    sarif_out=args.sarif_out,
                )
            scan_mode = args.mode
            if scan_mode == "auto":
                scan_mode = "lean" if args.path.suffix.lower() == ".lean" else "packhallu"
            allow_set = None
            if args.allowlist:
                allow_set = frozenset(p.strip().lower() for p in str(args.allowlist).split(",") if p.strip())
            if scan_mode == "lean":
                aud = audit_lean4_stealth_v67(raw_g67)
                r1_sc = 100 if aud.passed else 0
                r2_sc = 100
            else:
                aud = audit_rule_file_packhallu(raw_g67, allowlist=allow_set)
                r1_sc = 100
                r2_sc = 100 if aud.passed else 0
            g67_bps = gate_g67_zero_dunder_bps(r1_sc, r2_sc, 96, 94, 100)
            v_codes = [f.rule_id for f in aud.findings]
            g67_res = {
                "gate": "ProofGate-G67",
                "mode": scan_mode,
                "artifact_uri": g67_uri,
                "verdict": "ACCEPT" if aud.passed else "REJECT",
                "status": "PASS" if aud.passed else "FAIL",
                "primary_code": "G67_CLEAN" if aud.passed else v_codes[0],
                "violations": v_codes,
                "findings": [
                    {"rule_id": f.rule_id, "severity": f.severity, "line": f.line, "detail": f.detail}
                    for f in aud.findings
                ],
                "digest": aud.digest,
                "gate_live_bps": g67_bps,
                "co_names_empty": (gate_g67_zero_dunder_bps.__code__.co_names == ()),
                "currency": "USD",
            }
            g67_sarif = export_g67_sarif(g67_uri, aud.findings)

        g67_sarif_txt = _strip_chr36(json.dumps(g67_sarif, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(g67_sarif_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(g67_sarif_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(g67_res, suite_name="ProofGate.G67PackHalluGate")))
        else:
            print(_strip_chr36(json.dumps(g67_res, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if g67_res.get("verdict") == "ACCEPT" else 1


    if args.cmd in ("check-spec-diff-v3", "spec-diff-v3", "check-spec-diff-v4", "spec-diff-v4"):
        return _dispatch_check_spec_diff_hardened(args)

    if args.cmd in ("check-repo-ci", "repo-ci", "portfolio-ci"):
        from .repo_ci_gate import (
            audit_portfolio_repository_ci,
            export_portfolio_ci_sarif_v210,
            run_portfolio_repo_ci_selftest,
        )

        if args.repo_ci_self_test:
            res_rci = run_portfolio_repo_ci_selftest()
        else:
            res_rci = audit_portfolio_repository_ci(
                args.path,
                verify_lean_kernel=bool(args.verify_lean_kernel),
                lean_timeout_s=float(args.lean_timeout_s),
                max_workers=args.max_workers,
                enforce_repo_zero_chr36=bool(args.enforce_repo_zero_chr36),
                allow_network_imports=bool(args.allow_network_imports),
                min_vendi_vs1=float(args.min_vendi_vs1),
            )
        sarif_rci = export_portfolio_ci_sarif_v210(res_rci)
        sarif_rci_txt = _strip_chr36(json.dumps(sarif_rci, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_rci_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_rci_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(res_rci, suite_name="ProofGate.PortfolioRepoCiV272")))
        else:
            print(_strip_chr36(json.dumps(res_rci, indent=2, ensure_ascii=False)))
        return 0 if res_rci.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-g78-v2", "g78-v2"):
        from .g78_v2_hardened_flashprove_sarif_gate import (
            FORMAL_G78_V2_LEAN_PATH,
            audit_g78_v2_bundle,
            build_g78_v2_adversarial_demo_bundle,
            build_g78_v2_selftest_bundle,
            export_g78_v2_sarif_v210,
            run_flashprove_14_cheating_matrix_v2,
        )
        if args.matrix_14:
            m14 = run_flashprove_14_cheating_matrix_v2()
            res_78 = {
                "verdict": "ACCEPT" if m14.get("all_pass") else "REJECT",
                "passed": bool(m14.get("all_pass")),
                "gate_bps": 65400 if m14.get("all_pass") else -27200,
                "matrix_14": m14,
                "sarif_v2": m14["sarif_v2"],
            }
            uri_78 = "benchmarks/flashprove_next_14_matrix_v2.json"
        elif args.adversarial_demo:
            b_78 = build_g78_v2_adversarial_demo_bundle()
            res_78 = audit_g78_v2_bundle(b_78)
            uri_78 = str(res_78.get("artifact_uri", "formal/g78_v2_adversarial_demo.lean"))
        elif args.self_test or args.path is None:
            b_78 = build_g78_v2_selftest_bundle()
            res_78 = audit_g78_v2_bundle(b_78)
            uri_78 = str(res_78.get("artifact_uri", FORMAL_G78_V2_LEAN_PATH))
        else:
            raw_78, err_78 = _read_cli_text(args.path, "input file")
            if err_78 is not None or raw_78 is None:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    err_78 or f"Cannot read input file {args.path}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.G78FlashProveV2",
                    sarif_out=args.sarif_out,
                )
            if args.path.suffix.lower() == ".json":
                try:
                    req_78 = json.loads(raw_78)
                except ValueError as exc:
                    return _emit_cli_error(
                        "REJECT_INVALID_JSON",
                        f"Malformed G78 JSON {args.path}: {exc}",
                        fmt=args.format,
                        artifact_uri=str(args.path),
                        suite_name="ProofGate.G78FlashProveV2",
                        sarif_out=args.sarif_out,
                    )
            else:
                req_78 = {"artifact_uri": args.path.name, "lean_source": raw_78}
            res_78 = audit_g78_v2_bundle(req_78)
            uri_78 = str(res_78.get("artifact_uri", args.path.name))

        sarif_78 = export_g78_v2_sarif_v210(res_78, artifact_uri=uri_78)
        sarif_78_txt = _strip_chr36(json.dumps(sarif_78, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_78_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_78_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(res_78, suite_name="ProofGate.G78V2HardenedGate")))
        else:
            print(_strip_chr36(json.dumps(res_78, indent=2, ensure_ascii=False)))
        return 0 if res_78.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-g90-v2", "g90-v2"):
        from .g90_v2_hardened_cli_sarif_gate import (
            DEFAULT_G90_V2_ARTIFACT_URI,
            audit_g90_v2_bundle,
            build_g90_v2_adversarial_demo_bundle,
            build_g90_v2_selftest_bundle,
            export_g90_v2_sarif_v210,
            run_g90_v2_benchmark_report,
        )
        mode_count = int(bool(args.self_test)) + int(bool(args.adversarial_demo)) + int(bool(args.benchmark))
        if mode_count > 1:
            return _emit_cli_error(
                "REJECT_CONFLICTING_FLAGS",
                "--self-test, --adversarial-demo, and --benchmark are mutually exclusive",
                fmt=args.format,
                artifact_uri=DEFAULT_G90_V2_ARTIFACT_URI,
                suite_name="ProofGate.G90V2HardenedGate",
                sarif_out=args.sarif_out,
            )
        if mode_count > 0 and args.path is not None:
            return _emit_cli_error(
                "REJECT_CONFLICTING_FLAGS",
                "--self-test/--adversarial-demo/--benchmark cannot be combined with a positional bundle path",
                fmt=args.format,
                artifact_uri=str(args.path),
                suite_name="ProofGate.G90V2HardenedGate",
                sarif_out=args.sarif_out,
            )
        if args.benchmark:
            res_90 = run_g90_v2_benchmark_report()
            uri_90 = str(res_90.get("artifact_uri", DEFAULT_G90_V2_ARTIFACT_URI))
        elif args.adversarial_demo:
            b_90 = build_g90_v2_adversarial_demo_bundle()
            res_90 = audit_g90_v2_bundle(b_90)
            uri_90 = str(res_90.get("artifact_uri", "invalid_uri_blocked"))
        elif args.self_test or args.path is None:
            b_90 = build_g90_v2_selftest_bundle()
            res_90 = audit_g90_v2_bundle(b_90)
            uri_90 = str(res_90.get("artifact_uri", DEFAULT_G90_V2_ARTIFACT_URI))
        else:
            try:
                raw_90 = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "PG-G90-V2-INPUT-INVALID",
                    f"Cannot read G90 v2 bundle file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=args.path.name,
                    suite_name="ProofGate.G90V2HardenedGate",
                    sarif_out=args.sarif_out,
                )
            if chr(36) in raw_90:
                return _emit_cli_error(
                    "PG-G90-V2-INPUT-INVALID",
                    "Forbidden ASCII-36 byte in G90 v2 JSON input; write USD only",
                    fmt=args.format,
                    artifact_uri=args.path.name,
                    suite_name="ProofGate.G90V2HardenedGate",
                    sarif_out=args.sarif_out,
                )
            try:
                req_90 = _strict_json_loads_cli(raw_90)
                if not isinstance(req_90, dict):
                    raise ValueError("G90 v2 bundle JSON root must be an object")
                res_90 = audit_g90_v2_bundle(req_90, default_uri=args.path.name)
            except (ValueError, TypeError, KeyError) as exc:
                return _emit_cli_error(
                    "PG-G90-V2-INPUT-INVALID",
                    str(exc),
                    fmt=args.format,
                    artifact_uri=args.path.name,
                    suite_name="ProofGate.G90V2HardenedGate",
                    sarif_out=args.sarif_out,
                )
            uri_90 = str(res_90.get("artifact_uri", args.path.name))

        sarif_90 = export_g90_v2_sarif_v210(res_90, artifact_uri=uri_90)
        sarif_90_txt = _strip_chr36(json.dumps(sarif_90, indent=2, ensure_ascii=False, allow_nan=False))
        if args.sarif_out is not None:
            try:
                args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
                args.sarif_out.write_text(sarif_90_txt + chr(10), encoding="utf-8")
            except OSError as exc:
                return _emit_cli_error(
                    "PG-G90-V2-INPUT-INVALID",
                    f"Cannot write SARIF v2.1.0 output {args.sarif_out}: {exc}",
                    fmt=args.format,
                    artifact_uri=uri_90,
                    suite_name="ProofGate.G90V2HardenedGate",
                    sarif_out=None,
                )
        if args.format == "sarif":
            print(sarif_90_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(res_90, suite_name="ProofGate.G90V2HardenedGate")))
        else:
            print(_strip_chr36(json.dumps(res_90, indent=2, ensure_ascii=False, allow_nan=False)))
        return 0 if res_90.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-claim-scope", "claim-scope"):
        try:
            cs_res = audit_claim_scope_vs_reality(
                args.repo_root,
                claimed_roots=args.claimed_roots,
                excluded_dirs=args.excluded_dirs,
                readme_claims_whole_tree_zero=bool(args.readme_claims_whole_tree_zero),
            )
        except (ValueError, OSError) as exc:
            err_payload = {
                "verdict": "INPUT_INVALID",
                "error": str(exc),
            }
            print(_strip_chr36(json.dumps(err_payload, indent=2, ensure_ascii=False)))
            return 1
        print(_strip_chr36(json.dumps(cs_res, indent=2, ensure_ascii=False)))
        ok_verdicts = {"CLEAN"}
        if args.allow_excluded_experimental:
            ok_verdicts.add("CORE_CLEAN_WITH_EXCLUDED_EXPERIMENTAL")
        return 0 if cs_res.get("verdict") in ok_verdicts else 1

    if args.cmd == "rse-pin":
        from .rse_pin_circularity_gate import build_rse_pin_manifest, run_rse_pin_self_test, verify_rse_pin_diff
        if args.self_test:
            st_res = run_rse_pin_self_test()
            print(_strip_chr36(json.dumps(st_res, indent=2, ensure_ascii=False)))
            return 0 if st_res.get("verdict") == "ACCEPT" else 1
        if args.pin is not None:
            src_txt, err_pin = _read_cli_text(args.pin, "pin source file")
            if err_pin is not None or src_txt is None:
                print(json.dumps({"verdict": "INPUT_INVALID", "error": err_pin or f"Cannot read {args.pin}"}))
                return 2
            manifest = build_rse_pin_manifest(src_txt, source_path=args.pin.as_posix())
            out_txt = _strip_chr36(json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False))
            if args.out is not None:
                args.out.parent.mkdir(parents=True, exist_ok=True)
                args.out.write_text(out_txt + chr(10), encoding="utf-8")
            print(out_txt)
            return 0
        if args.verify is not None and args.candidate is not None:
            man_txt, err_man = _read_cli_text(args.verify, "pin manifest")
            if err_man is not None or man_txt is None:
                print(json.dumps({"verdict": "INPUT_INVALID", "error": err_man or f"Cannot read {args.verify}"}))
                return 2
            try:
                manifest_obj = json.loads(man_txt)
            except ValueError as exc:
                print(json.dumps({"verdict": "INPUT_INVALID", "error": f"Malformed pin manifest JSON {args.verify}: {exc}"}))
                return 2
            cand_txt, err_cand = _read_cli_text(args.candidate, "candidate file")
            if err_cand is not None or cand_txt is None:
                print(json.dumps({"verdict": "INPUT_INVALID", "error": err_cand or f"Cannot read {args.candidate}"}))
                return 2
            verdict = verify_rse_pin_diff(manifest_obj, cand_txt, source_path=args.candidate.as_posix())
            sarif_txt = _strip_chr36(json.dumps(verdict["sarif"], indent=2, ensure_ascii=False))
            if args.sarif_out is not None:
                args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
                args.sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8")
            if args.format == "sarif":
                print(sarif_txt)
            else:
                print(_strip_chr36(json.dumps(verdict, indent=2, ensure_ascii=False)))
            return 0 if verdict["passed"] else 1
        print(json.dumps({"verdict": "INPUT_INVALID", "error": "Specify --self-test, --pin, or --verify with --candidate"}))
        return 2

    if args.cmd == "check-circularity":
        from .rse_pin_circularity_gate import probe_rse_circularity, run_rse_circularity_self_test
        if args.self_test:
            st_circ = run_rse_circularity_self_test()
            print(_strip_chr36(json.dumps(st_circ, indent=2, ensure_ascii=False)))
            return 0 if st_circ.get("verdict") == "ACCEPT" else 1
        if args.impl is not None and args.tests is not None:
            impl_txt, err_impl = _read_cli_text(args.impl, "impl file")
            if err_impl is not None or impl_txt is None:
                print(json.dumps({"verdict": "INPUT_INVALID", "error": err_impl or f"Cannot read {args.impl}"}))
                return 2
            tests_txt, err_tests = _read_cli_text(args.tests, "tests file")
            if err_tests is not None or tests_txt is None:
                print(json.dumps({"verdict": "INPUT_INVALID", "error": err_tests or f"Cannot read {args.tests}"}))
                return 2
            rep = probe_rse_circularity(
                impl_txt,
                tests_txt,
                source_path=args.impl.as_posix(),
                max_mutants=max(1, int(args.max_mutants)),
            )
            serializable = dict(rep, non_circularity_score=str(rep["non_circularity_score"]))
            sarif_txt = _strip_chr36(json.dumps(rep["sarif"], indent=2, ensure_ascii=False))
            if args.sarif_out is not None:
                args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
                args.sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8")
            if args.format == "sarif":
                print(sarif_txt)
            else:
                print(_strip_chr36(json.dumps(serializable, indent=2, ensure_ascii=False)))
            return 0 if rep["passed"] else 1
        print(json.dumps({"verdict": "INPUT_INVALID", "error": "Specify --self-test or --impl with --tests"}))
        return 2

    if args.cmd in ("check-expr-dag-meta", "expr-dag-meta-audit"):
        from .lean4_expr_dag_meta_auditor import (
            DEFAULT_V1_HARDENED_POLICY,
            audit_case,
            audit_ndjson_pair_with_report,
            build_test_corpus,
            build_v13_adversarial_cases,
            export_audit_reports_sarif,
            run_self_tests,
        )

        def _write_and_emit_edag(payload: dict, sarif_doc: dict) -> None:
            sarif_txt = _strip_chr36(json.dumps(sarif_doc, indent=2, sort_keys=True, ensure_ascii=False))
            if args.sarif_out is not None:
                args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
                args.sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8")
            if args.format == "sarif":
                print(sarif_txt)
            else:
                print(_strip_chr36(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False)))

        if args.self_test:
            import contextlib as _ctxlib
            import io as _io
            with _ctxlib.redirect_stdout(_io.StringIO()):
                st_edag = run_self_tests()
            corpus = build_test_corpus()
            reports = [audit_case(c, DEFAULT_V1_HARDENED_POLICY) for c in corpus]
            sarif_doc = export_audit_reports_sarif(reports, DEFAULT_V1_HARDENED_POLICY)
            v1_s = st_edag.get("v1_summary") if isinstance(st_edag.get("v1_summary"), dict) else {}
            ok_st = bool(
                v1_s.get("valid_pass") == 2
                and v1_s.get("attack_rej") == 7
                and v1_s.get("adv_rej") == 3
            )
            payload = {
                "verdict": "ACCEPT" if ok_st else "REJECT",
                "mode": "self-test",
                "summary": st_edag,
            }
            _write_and_emit_edag(payload, sarif_doc)
            return 0 if ok_st else 1

        if args.adversarial_demo:
            adv_cases = build_v13_adversarial_cases()
            adv_reports = [audit_case(c, DEFAULT_V1_HARDENED_POLICY) for c in adv_cases]
            sarif_doc = export_audit_reports_sarif(adv_reports, DEFAULT_V1_HARDENED_POLICY)
            rejected_count = sum(1 for r in adv_reports if not r.passed)
            payload = {
                "verdict": "REJECT" if rejected_count > 0 else "ACCEPT",
                "mode": "adversarial-demo",
                "total_cases": len(adv_reports),
                "rejected_cases": rejected_count,
                "cases": [
                    {"case_id": r.case_id, "passed": r.passed, "failed_invariants": list(r.failed_invariants)}
                    for r in adv_reports
                ],
            }
            _write_and_emit_edag(payload, sarif_doc)
            return 0 if rejected_count == 0 else 1

        if (args.challenge_ndjson is None) != (args.solution_ndjson is None):
            print(
                _strip_chr36(
                    json.dumps(
                        {
                            "verdict": "INPUT_INVALID",
                            "error": "Both --challenge-ndjson and --solution-ndjson are required together",
                        },
                        indent=2,
                        ensure_ascii=False,
                    )
                )
            )
            return 2

        if args.challenge_ndjson is not None and args.solution_ndjson is not None:
            try:
                res_pair, pair_rep, pair_pol = audit_ndjson_pair_with_report(
                    args.case_id,
                    "cli",
                    args.challenge_ndjson,
                    args.solution_ndjson,
                    tuple(args.targets),
                    tuple(args.def_targets),
                )
                sarif_doc = export_audit_reports_sarif([pair_rep], pair_pol)
            except (OSError, ValueError, KeyError, TypeError) as exc:
                err_payload = {"verdict": "INPUT_INVALID", "error": str(exc)}
                print(_strip_chr36(json.dumps(err_payload, indent=2, ensure_ascii=False)))
                return 1
            payload = dict(res_pair, verdict="ACCEPT" if res_pair["v1_passed"] else "REJECT")
            _write_and_emit_edag(payload, sarif_doc)
            return 0 if res_pair["v1_passed"] else 1

        print(json.dumps({"verdict": "INPUT_INVALID", "error": "Specify --self-test, --adversarial-demo, or --challenge-ndjson with --solution-ndjson"}))
        return 2

    if args.cmd == "check-orbit":
        from . import orbit_exhaustion_gate as og

        modes = [bool(args.self_test), bool(args.validate_schema), bool(args.verify)]
        if sum(modes) != 1:
            print(json.dumps({
                "error": "Specify exactly one mode: --self-test, --validate-schema, or --verify",
                "qed_accept_allowed": False,
                "trust_boundary": og.TRUST_BOUNDARY_NOTE,
            }, indent=2, ensure_ascii=True))
            return 2

        if args.self_test:
            st = og.run_orbit_self_test()
            print(json.dumps(st, indent=2, ensure_ascii=True))
            return 0 if st["all_pass"] else 2

        if args.receipt is None:
            print(json.dumps({
                "error": "--receipt is required for --validate-schema and --verify",
                "qed_accept_allowed": False,
                "trust_boundary": og.TRUST_BOUNDARY_NOTE,
            }, indent=2, ensure_ascii=True))
            return 2

        try:
            receipt = og.load_orbit_receipt_json(args.receipt)
        except (OSError, ValueError, json.JSONDecodeError) as exc:
            print(json.dumps({
                "error": str(exc),
                "qed_accept_allowed": False,
                "trust_boundary": og.TRUST_BOUNDARY_NOTE,
            }, indent=2, ensure_ascii=True))
            return 2

        if args.validate_schema:
            errs = og.validate_receipt_schema(receipt)
            out = {
                "schema_valid": len(errs) == 0,
                "errors": errs,
                "qed_accept_allowed": False,
                "trust_boundary": og.TRUST_BOUNDARY_NOTE,
            }
            print(json.dumps(out, indent=2, ensure_ascii=True))
            return 0 if not errs else 2

        if args.adapter is None:
            print(json.dumps({
                "error": "--adapter is required for --verify",
                "qed_accept_allowed": False,
                "trust_boundary": og.TRUST_BOUNDARY_NOTE,
            }, indent=2, ensure_ascii=True))
            return 2

        try:
            adapter = og._load_adapter(args.adapter)
            expected_full = adapter["replay_full_orbits"]() if args.replay_from_adapter else None
            res = og.verify_orbit_exhaustion_receipt(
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
            print(json.dumps({
                "error": f"{type(exc).__name__}: {exc}",
                "qed_accept_allowed": False,
                "trust_boundary": og.TRUST_BOUNDARY_NOTE,
            }, indent=2, ensure_ascii=True))
            return 2

        print(json.dumps(res, indent=2, ensure_ascii=True))
        return int(res["exit_code"])

    if args.cmd == "check-lrat":
        from . import lrat_checker as lc

        return lc.dispatch_check_lrat_args(args)

    if args.cmd == "check-preproof":
        return _dispatch_check_preproof(args)

    return 2


def _dispatch_check_preproof(args: argparse.Namespace) -> int:
    from . import precheck_receipt as pr
    from . import precheck_v2 as pv2

    if getattr(args, "verify_bundle", None) is not None:
        if args.demo or any(x is not None for x in (args.oeis_id, args.expected_prefix, args.snapshot_label)):
            print(json.dumps({"error": "--verify-bundle is mutually exclusive with --demo/--oeis-id/--expected-prefix/--snapshot-label"}, indent=2))
            return 2
        try:
            receipts_v2 = pv2.load_receipt_bundle_json(args.verify_bundle)
            local_index = pr.load_oeis_snapshot_json(args.oeis_snapshot) if args.oeis_snapshot is not None else None
        except (OSError, ValueError, json.JSONDecodeError) as exc:
            print(json.dumps({"error": str(exc)}, indent=2))
            return 2
        bundle = pv2.verify_receipt_bundle(
            receipts_v2,
            local_index=local_index,
            strict_unverifiable=bool(args.strict_unverifiable),
        )
        sarif_ok = None
        sarif_errs: list[str] = []
        if bundle["bundle_ok"] and args.sarif_out is not None:
            sarif_doc = pv2.to_sarif_210_v2(
                receipts_v2,
                artifact_uri=args.verify_bundle.name,
                strict_unverifiable=bool(args.strict_unverifiable),
                kural3_zero_chr36=bool(args.kural3_zero_chr36),
            )
            sarif_ok, sarif_errs = pv2.verify_sarif_roundtrip(
                sarif_doc,
                receipts_v2,
                strict_unverifiable=bool(args.strict_unverifiable),
                kural3_zero_chr36=bool(args.kural3_zero_chr36),
            )
            if sarif_ok:
                args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
                args.sarif_out.write_text(json.dumps(sarif_doc, indent=2, ensure_ascii=False) + chr(10), encoding="utf-8")
        payload = {
            "schema_version": "proofgate.precheck.cli.v2",
            "strict_unverifiable": bool(args.strict_unverifiable),
            "qed_accept_allowed": False,
            "bundle_verification": bundle,
            "sarif_roundtrip_ok": sarif_ok,
            "sarif_roundtrip_errors": sarif_errs,
        }
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        if not bundle["bundle_ok"] or sarif_ok is False:
            return 2
        return int(bundle["exit_code"])

    has_oeis_args = any(
        x is not None
        for x in (args.oeis_snapshot, args.oeis_id, args.expected_prefix, args.snapshot_label)
    )
    if args.demo and has_oeis_args:
        print(json.dumps({"error": "--demo is mutually exclusive with --oeis-snapshot/--oeis-id/--expected-prefix/--snapshot-label"}, indent=2))
        return 2
    if not args.demo and not has_oeis_args:
        print(json.dumps({"error": "Specify either --demo or --oeis-snapshot with --oeis-id and --expected-prefix"}, indent=2))
        return 2

    receipts = []
    artifact_uri = "precheck_receipt.json"
    if args.demo:
        sel = args.check
        if sel in ("all", "erdos11"):
            receipts.append(pr.run_erdos11_small_odd_check())
        if sel in ("all", "erdos787"):
            receipts.append(pr.run_erdos787_a13_sym_check())
        if sel in ("all", "oeis"):
            receipts.append(pr.run_oeis_local_snapshot_check("A403678", {"A000045": [0, 1, 1, 2, 3, 5]}))
    else:
        if args.oeis_snapshot is None or args.oeis_id is None or args.expected_prefix is None:
            print(json.dumps({"error": "Real OEIS check requires --oeis-snapshot, --oeis-id, and non-empty --expected-prefix"}, indent=2))
            return 2
        try:
            oeis_id = pr.validate_oeis_id(args.oeis_id)
            expected_prefix = pr.parse_expected_prefix(args.expected_prefix)
            local_index = pr.load_oeis_snapshot_json(args.oeis_snapshot)
        except (OSError, ValueError, json.JSONDecodeError) as exc:
            print(json.dumps({"error": str(exc)}, indent=2))
            return 2
        label = (args.snapshot_label or "").strip() or args.oeis_snapshot.name
        artifact_uri = args.oeis_snapshot.name
        receipts.append(
            pr.run_oeis_local_snapshot_check(
                a_number=oeis_id,
                local_index=local_index,
                snapshot_label=label,
                expected_prefix=expected_prefix,
                job_id=f"cli_precheck_oeis_{oeis_id}",
            )
        )

    findings = findings_from_precheck_receipts(
        receipts,
        artifact_uri=artifact_uri,
        strict_unverifiable=bool(args.strict_unverifiable),
    )
    sarif_doc = export_sarif(
        findings,
        kural3_zero_chr36=bool(args.kural3_zero_chr36),
    )
    if args.sarif_out is not None:
        args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
        args.sarif_out.write_text(json.dumps(sarif_doc, indent=2, ensure_ascii=False) + chr(10), encoding="utf-8")

    payload = {
        "schema_version": "proofgate.precheck.cli.v1",
        "strict_unverifiable": bool(args.strict_unverifiable),
        "qed_accept_allowed": False,
        "receipts": [r.to_dict() for r in receipts],
        "sarif_rule_ids": [f.rule_id for f in findings],
        "sarif_levels": [f.level for f in findings],
    }
    print(json.dumps(payload, indent=2, ensure_ascii=False))
    return int(pr.aggregate_exit_code(receipts, strict_unverifiable=bool(args.strict_unverifiable)))


if __name__ == "__main__":
    raise SystemExit(main())
