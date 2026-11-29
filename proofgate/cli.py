"""CLI entrypoint for ProofGate v2.0.0 Omni-Gate (with CloakFEM AST v3.1 --ast-v3 & TRT-EF93A815 Gate)."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence

from .agent_eval import evaluate_fleet_runs, export_junit_xml, export_promptfoo_json
from .ast_gate import check_python_source
from .ast_v3_hardened_gate import (
    audit_ast_operator_vendi_portfolio_v31,
    build_ast_v31_adversarial_demo_source,
    check_python_source_v3,
    run_ast_v31_self_test,
)
from .diff_gate import diff_lean_sources
from .lean_gate import check_lean_source
from .leanchecker_bridge import replay_lean_kernel
import math

from .muhur_rfc6962 import MerkleTree, canonical_json_bytes, verify_inclusion_proof
from .reporeuse_iai_vendi_gate import (
    audit_reporeuse_pr,
    build_reporeuse_adversarial_demo_bundle,
    iai_refactor_clone_to_delegation,
    run_reporeuse_benchmark,
)
from .sarif_export import export_sarif, findings_from_gate_result
from .slsa_provenance import build_in_toto_slsa_statement, dsse_sign_hmac_sha256, verify_slsa_provenance
from .substance_linter import audit_lean_substance
from .trajectory_difc_gate import evaluate_trajectory_difc, mint_macaroon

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
    if chr(36) in raw:
        raise ValueError("Forbidden ASCII-36 byte in JSON input")

    def _bad_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 float token rejected: {tok}")

    return json.loads(raw, parse_constant=_bad_const)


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
) -> None:
    if fmt == "sarif" or sarif_out is not None:
        findings = findings_from_gate_result(result_dict, artifact_uri=artifact_uri, source=source, source_by_uri=source_by_uri)
        sarif_raw = json.dumps(export_sarif(findings), indent=2, ensure_ascii=False)
        sarif_txt = _strip_chr36(sarif_raw) if (zero_chr36 or sarif_out is not None) else sarif_raw
        if sarif_out is not None:
            sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_out.write_text(_strip_chr36(sarif_raw) + "\n", encoding="utf-8")
        if fmt == "sarif":
            print(sarif_txt)
            return
    if fmt == "junit":
        out_xml = export_junit_xml(result_dict, suite_name=suite_name)
        print(_strip_chr36(out_xml) if zero_chr36 else out_xml)
    else:
        out_json = json.dumps(result_dict, indent=2, ensure_ascii=False)
        print(_strip_chr36(out_json) if zero_chr36 else out_json)


def _emit_cli_error(
    code: str,
    message: str,
    *,
    fmt: str = "json",
    artifact_uri: str = "unknown",
    suite_name: str = "ProofGate.OmniGate",
    sarif_out: Optional[pathlib.Path] = None,
) -> int:
    err_dict: Dict[str, Any] = {
        "verdict": "REJECT",
        "primary_code": code,
        "violations": [code],
        "findings": [
            {
                "code": code,
                "message": _strip_chr36(message),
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
        zero_chr36=True,
    )
    return 1


def run_cli_self_test() -> Dict[str, Any]:
    """Deterministic offline self-test exercising all ProofGate verification layers including AST v3.1."""
    lean_ok = check_lean_source(
        "set_option autoImplicit false\ntheorem id_nat (n : Nat) : n + 0 = n := rfl\n#print axioms id_nat\n",
        strict=True,
    )
    lean_bad = check_lean_source("theorem bad : 1 = 2 := by sorry\n", strict=True)
    ast_ok = check_python_source("def add(a, b):\n    return a + b\n")
    ast_bad = check_python_source("import subprocess\n")
    ast_v3_ok = check_python_source_v3("def add_v3(a, b):\n    return a + b\n")
    ast_v3_bad = check_python_source_v3("(p := pow)(2, 1000000)\n")
    diff_ok = diff_lean_sources(
        "theorem t (a : Nat) : a = a := rfl\n",
        "theorem t_moved (b : Nat) : b = b := rfl\n",
    )
    sub_ok = audit_lean_substance("theorem t (n : Nat) (h : n > 0) : n >= 1 := by omega\n", strict=True)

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

    checks = {
        "lean_gate": lean_ok.verdict == "ACCEPT" and lean_bad.verdict == "REJECT",
        "ast_gate": ast_ok.verdict == "ACCEPT" and ast_bad.verdict == "REJECT",
        "ast_v3_gate": ast_v3_ok.verdict == "ACCEPT" and ast_v3_bad.verdict == "REJECT",
        "reporeuse_gate": run_reporeuse_benchmark()["verdict"] == "ACCEPT",
        "diff_gate": diff_ok.verdict == "ACCEPT",
        "substance_gate": sub_ok["verdict"] == "ACCEPT",
        "trajectory_difc_accept": traj_clean.verdict == "ACCEPT",
        "trajectory_difc_trifecta_reject": (
            traj_trifecta.verdict == "REJECT"
            and "PG-TRAJ-001" in traj_trifecta.triggered_rule_ids
        ),
        "rfc6962_trajectory_receipt": merkle_ok,
    }
    return {
        "version": "2.0.0",
        "all_pass": all(checks.values()),
        "checks": checks,
    }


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
    p_ast.add_argument("--self-test", action="store_true", help="Run deterministic AST v3.1 + CreativeDC/IaI Vendi self-test")
    p_ast.add_argument("--adversarial-demo", action="store_true", help="Run D7..D10 adversarial exploit demo returning exit code 1")
    p_ast.add_argument("--vendi-pool", type=pathlib.Path, default=None, help="JSON file of candidate Python AST operators for qVS_2 diversity audit")
    p_ast.add_argument("--min-vs2", type=float, default=3.0, help="Minimum Quality-Weighted Vendi qVS_2 threshold (default: 3.0)")
    p_ast.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 SARIF v2.1.0 output file path")
    p_ast.add_argument("--format", choices=("json", "sarif", "junit"), default="json")


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="proofgate", description="ProofGate v2.0.0 Omni-Gate Verifier")
    parser.add_argument("--self-test", action="store_true", help="Run built-in deterministic self-test")
    sub = parser.add_subparsers(dest="cmd", required=False)

    p_lean = sub.add_parser("check-lean", help="Audit a Lean 4 file")
    p_lean.add_argument("path", type=pathlib.Path)
    p_lean.add_argument("--no-print-axioms", action="store_true")
    p_lean.add_argument("--strict", action="store_true")
    p_lean.add_argument("--auto-implicit-false", action="store_true")
    p_lean.add_argument("--no-vacuity", action="store_true")
    p_lean.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_lean.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_ast = sub.add_parser("check-ast", help="Audit a Python file statically (supports --ast-v3 CloakFEM v3.1)")
    _add_ast_arguments(p_ast, default_v3=False)

    p_ast_v3 = sub.add_parser(
        "check-ast-v3",
        aliases=["ast-v3"],
        help="Audit Python source or operator portfolio via CloakFEM AST v3.1 Hardened Gate",
    )
    _add_ast_arguments(p_ast_v3, default_v3=True)

    p_diff = sub.add_parser("diff-lean", help="Compare base and head Lean 4 revisions")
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
    p_slsa.add_argument("--hmac-key-env", default="PROOFGATE_HMAC_KEY", help="Env var holding HMAC signing secret")
    p_slsa.add_argument("--ephemeral-key", action="store_true", help="Generate random ephemeral HMAC key for local test envelopes")
    p_slsa.add_argument("--merkle", action="store_true", help="Include RFC 6962 Merkle root in externalParameters")
    p_slsa.add_argument("--verify", action="store_true", help="Self-verify generated DSSE envelope")
    p_slsa.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_eval = sub.add_parser("eval-agents", help="Evaluate multi-agent trajectory ledger JSON")
    p_eval.add_argument("input_json", type=pathlib.Path)
    p_eval.add_argument("--min-wilson-lcb-bps", type=int, default=7000)
    p_eval.add_argument("--cusum-threshold", type=float, default=1.5)
    p_eval.add_argument("--format", choices=("json", "sarif", "junit", "promptfoo"), default="json")

    p_kern = sub.add_parser("check-kernel", help="Compile Lean 4 with --trust=0 and replay via C++ leanchecker")
    p_kern.add_argument("path", type=pathlib.Path)
    p_kern.add_argument("--fresh", action="store_true", help="Pass --fresh to leanchecker (full stdlib replay, higher timeout)")
    p_kern.add_argument("--require-toolchain", action="store_true", help="Fail closed if lean/leanchecker binaries are unavailable")
    p_kern.add_argument("--also-static-gate", action="store_true", help="Run ProofGate static Lean faithfulness gate in addition to kernel replay")
    p_kern.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_sub = sub.add_parser("check-substance", help="Audit Lean 4 theorems for mathematical substance vs trivial filler")
    p_sub.add_argument("path", type=pathlib.Path)
    p_sub.add_argument("--min-substance-bps", type=int, default=5000)
    p_sub.add_argument("--strict-substance", action="store_true")
    p_sub.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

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

    args = parser.parse_args(argv)

    if args.cmd is None and args.self_test:
        st = run_cli_self_test()
        print(json.dumps(st, indent=2, ensure_ascii=False))
        return 0 if st["all_pass"] else 1

    if not args.cmd:
        parser.error("the following arguments are required: cmd")

    if args.cmd == "check-lean":
        src = args.path.read_text(encoding="utf-8")
        res = check_lean_source(
            src,
            require_print_axioms=not args.no_print_axioms,
            require_auto_implicit_false=args.auto_implicit_false,
            check_vacuity=not args.no_vacuity,
            strict=args.strict,
        )
        _emit_gate_output(
            res.to_dict(),
            fmt=args.format,
            artifact_uri=str(args.path),
            source=src,
            suite_name="ProofGate.LeanGate",
            sarif_out=args.sarif_out,
        )
        return 0 if res.verdict == "ACCEPT" else 1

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
        base_src = args.base_path.read_text(encoding="utf-8")
        head_src = args.head_path.read_text(encoding="utf-8")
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
            raw = p.read_bytes()
            if p.suffix.lower() == ".json":
                raw = canonical_json_bytes(json.loads(raw.decode("utf-8")))
            payloads.append(raw)
        tree = MerkleTree(payloads)
        out: Dict[str, Any] = {"tree_size": tree.size, "root": tree.root_hex}
        if args.proof_index is not None:
            out["inclusion_proof"] = tree.inclusion_proof(args.proof_index)
        if args.consistency_old is not None:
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
        for p in args.paths:
            raw = p.read_bytes()
            raw_payloads.append(raw)
            subjects.append({
                "name": p.name,
                "digest": {"sha256": hashlib.sha256(raw).hexdigest()},
            })
        ext_params: Dict[str, Any] = {"inputs": [str(p) for p in args.paths]}
        if args.merkle:
            tree = MerkleTree(raw_payloads)
            ext_params["rfc6962_merkle_root"] = tree.root_hex
            ext_params["rfc6962_tree_size"] = tree.size

        stmt = build_in_toto_slsa_statement(subjects, external_parameters=ext_params)
        stmt_bytes = canonical_json_bytes(stmt)

        key_bytes: Optional[bytes] = None
        if args.hmac_key is not None:
            key_bytes = args.hmac_key.encode("utf-8")
        elif args.hmac_key_env and os.environ.get(args.hmac_key_env):
            key_bytes = os.environ[args.hmac_key_env].encode("utf-8")
        elif args.ephemeral_key:
            key_bytes = os.urandom(32)

        if key_bytes is not None:
            envelope = dsse_sign_hmac_sha256(stmt_bytes, key_bytes)
            out_obj: Dict[str, Any] = {"statement": stmt, "dsse": envelope}
            if args.verify:
                v_res = verify_slsa_provenance(
                    envelope,
                    key_bytes,
                    expected_subjects={s["name"]: s["digest"]["sha256"] for s in subjects},
                )
                out_obj["verification"] = v_res.to_dict()
                rc = 0 if v_res.verdict == "ACCEPT" else 1
            else:
                rc = 0
        else:
            out_obj = {"statement": stmt, "dsse": None}
            rc = 0

        if args.format == "junit":
            gate = {"verdict": "ACCEPT" if rc == 0 else "REJECT", "primary_code": "SLSA_ATTEST", "violations": []}
            print(export_junit_xml(gate, suite_name="ProofGate.SLSA"))
        elif args.format == "sarif":
            print(json.dumps(export_sarif([]), indent=2))
        else:
            print(json.dumps(out_obj, indent=2, ensure_ascii=False))
        return rc

    if args.cmd == "eval-agents":
        loaded = json.loads(args.input_json.read_text(encoding="utf-8"))
        runs_list = loaded["runs"] if isinstance(loaded, dict) and "runs" in loaded else loaded
        if not isinstance(runs_list, list):
            raise ValueError("eval-agents input must be a JSON array or an object with a 'runs' list")
        res = evaluate_fleet_runs(
            runs_list,
            min_wilson_lcb_bps=args.min_wilson_lcb_bps,
            cusum_threshold=args.cusum_threshold,
        )
        if args.format == "promptfoo":
            print(json.dumps(export_promptfoo_json(res), indent=2, ensure_ascii=False))
        else:
            _emit_gate_output(res, fmt=args.format, artifact_uri=str(args.input_json), suite_name="ProofGate.AgentEval")
        return 0 if res["verdict"] == "ACCEPT" else 1

    if args.cmd == "check-kernel":
        res_obj = replay_lean_kernel(
            args.path,
            fresh=args.fresh,
            require_toolchain=args.require_toolchain,
        )
        out_dict = res_obj.to_dict()
        src = args.path.read_text(encoding="utf-8") if args.path.is_file() else ""
        if args.also_static_gate and args.path.is_file():
            s_res = check_lean_source(
                src,
                require_print_axioms=True,
                require_auto_implicit_false=True,
                check_vacuity=True,
                strict=True,
            ).to_dict()
            out_dict["static_gate"] = s_res
            if s_res.get("verdict") != "ACCEPT":
                out_dict["verdict"] = "REJECT"
                out_dict["primary_code"] = str(s_res.get("primary_code") or out_dict["primary_code"])
                out_dict["violations"] = list(dict.fromkeys([*out_dict.get("violations", []), *s_res.get("violations", [])]))
                out_dict["findings"] = [*out_dict.get("findings", []), *s_res.get("findings", [])]
        _emit_gate_output(
            out_dict,
            fmt=args.format,
            artifact_uri=str(args.path),
            source=src,
            suite_name="ProofGate.KernelReplay",
        )
        return 0 if out_dict["verdict"] in ("ACCEPT", "SKIPPED_NO_TOOLCHAIN") else 1

    if args.cmd == "check-substance":
        src = args.path.read_text(encoding="utf-8")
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
        raw_text = args.trajectory_json.read_text(encoding="utf-8")
        traj_doc = json.loads(raw_text)
        m_key = bytes.fromhex(args.macaroon_key_hex) if args.macaroon_key_hex else None
        e_key = bytes.fromhex(args.endorsement_key_hex) if args.endorsement_key_hex else None
        t_res = evaluate_trajectory_difc(
            traj_doc,
            macaroon_key=m_key,
            endorsement_key=e_key,
            fail_fast=args.fail_fast,
            source_text=raw_text,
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

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
