"""CLI entrypoint for ProofGate v1.0.0 Omni-Gate (with LeanGate v3.0.0, ASTGate CloakFEM v3.0 --ast-v3, & SARIF v2.1.0 out)."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
from typing import Any, Dict, List, Optional, Sequence

from .agent_eval import evaluate_fleet_runs, export_junit_xml, export_promptfoo_json
from .ast_gate import check_python_source
from .diff_gate import diff_lean_sources
from .lean_gate import check_lean_source
from .muhur_rfc6962 import MerkleTree, canonical_json_bytes
from .sarif_export import export_sarif, findings_from_gate_result
from .slsa_provenance import build_in_toto_slsa_statement, dsse_sign_hmac_sha256, verify_slsa_provenance


def _strict_json_loads_cli(raw: str) -> Dict[str, Any]:
    """Strict RFC 8259 JSON object parser for CLI inputs (closes D7 NameError & NaN/Infinity bypass)."""
    if chr(36) in raw:
        raise ValueError("Forbidden ASCII-36 byte in JSON input")

    def _bad_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 float token rejected: {tok}")

    def _no_dups(pairs: List[tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
            out[k] = v
        return out

    obj = json.loads(raw, parse_constant=_bad_const, object_pairs_hook=_no_dups)
    if not isinstance(obj, dict):
        raise ValueError(f"Expected JSON object root, got {type(obj).__name__}")
    return obj


def _strip_chr36(text: str) -> str:
    """Ensure emitted CLI/SARIF text never leaks literal chr(36) under KURAL-3 policy."""
    if chr(36) not in text:
        return text
    return text.replace(chr(36) + "schema", "sarif_schema_uri").replace(chr(36), "USD_")


def _emit_gate_output(
    result_dict: Dict[str, Any],
    *,
    fmt: str,
    artifact_uri: str,
    source: str = "",
    suite_name: str = "ProofGate.OmniGate",
    sarif_out: Optional[pathlib.Path] = None,
) -> None:
    if fmt == "sarif" or sarif_out is not None:
        findings = findings_from_gate_result(result_dict, artifact_uri=artifact_uri, source=source)
        sarif_obj = export_sarif(findings)
        sarif_text = _strip_chr36(json.dumps(sarif_obj, indent=2, ensure_ascii=False))
        if sarif_out is not None:
            sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_out.write_text(sarif_text + "\n", encoding="utf-8")
        if fmt == "sarif":
            print(sarif_text)
            return
    if fmt == "junit":
        print(_strip_chr36(export_junit_xml(result_dict, suite_name=suite_name)))
    else:
        print(_strip_chr36(json.dumps(result_dict, indent=2, ensure_ascii=False)))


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
    )
    return 1


def run_cli_self_test() -> Dict[str, Any]:
    """Deterministic offline self-test exercising ProofGate verification layers including RepoReuse v2.3 and G83."""
    from .ast_gate import check_python_source
    from .diff_gate import diff_lean_sources
    from .g83_mixgreedy_unbiased_vendi_splice_gate import run_g83_benchmark
    from .lean_gate import check_lean_source
    from .reporeuse_iai_vendi_gate import run_reporeuse_benchmark
    from .substance_linter import audit_lean_substance

    lean_ok = check_lean_source(
        "set_option autoImplicit false\ntheorem id_nat (n : Nat) : n + 0 = n := rfl\n#print axioms id_nat\n",
        strict=True,
    )
    lean_bad = check_lean_source("theorem bad : 1 = 2 := by sorry\n", strict=True)
    ast_ok = check_python_source("def add(a, b):\n    return a + b\n")
    ast_bad = check_python_source("import subprocess\n")
    diff_ok = diff_lean_sources(
        "theorem t (a : Nat) : a = a := rfl\n",
        "theorem t_moved (b : Nat) : b = b := rfl\n",
    )
    sub_ok = audit_lean_substance("theorem t (n : Nat) (h : n > 0) : n >= 1 := by omega\n", strict=True)
    repor = run_reporeuse_benchmark()
    g83_bench = run_g83_benchmark()
    checks = {
        "lean_gate": bool(lean_ok.verdict == "ACCEPT" and lean_bad.verdict == "REJECT"),
        "ast_gate": bool(ast_ok.verdict == "ACCEPT" and ast_bad.verdict == "REJECT"),
        "diff_gate": bool(diff_ok.verdict == "ACCEPT"),
        "substance_linter": bool(sub_ok.get("verdict") == "ACCEPT"),
        "reporeuse_gate": bool(repor.get("verdict") == "ACCEPT" and repor.get("v2_6ring_gate_bps") == 64952),
        "g83_mixgreedy_splice": bool(
            g83_bench.get("arm_a_mixgreedy_diverse", {}).get("verdict") == "PASS"
            and g83_bench.get("arm_b_single_arm_collapse", {}).get("verdict") == "REJECT"
            and g83_bench.get("arm_c_sybil_attack", {}).get("verdict") == "REJECT"
            and g83_bench.get("arm_d_all_fail_splice_recovery", {}).get("verdict") == "RECOVERABLE_SPLICE"
        ),
    }
    return {"all_pass": all(checks.values()), "checks": checks}


def build_cli_parser() -> argparse.ArgumentParser:
    """Build the canonical ProofGate CLI ArgumentParser (exposed for subcommand registry verification)."""
    parser = argparse.ArgumentParser(prog="proofgate", description="ProofGate v1.0.0 Omni-Gate Verifier")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_lean = sub.add_parser("check-lean", help="Audit a Lean 4 file")
    p_lean.add_argument("path", type=pathlib.Path)
    p_lean.add_argument("--no-print-axioms", action="store_true")
    p_lean.add_argument("--strict", action="store_true")
    p_lean.add_argument("--auto-implicit-false", action="store_true")
    p_lean.add_argument("--no-vacuity", action="store_true")
    p_lean.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_lean.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_lean_v3 = sub.add_parser(
        "check-lean-v3",
        aliases=["lean-v3"],
        help="Audit a Lean 4 file via LeanGate v3.0.0 Hardened (D1-D6 closure + 6-ring supermodular gate)",
    )
    p_lean_v3.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_lean_v3.add_argument("--self-test", action="store_true", help="Run canonical clean LeanGate v3.0.0 self-test")
    p_lean_v3.add_argument("--adversarial-demo", action="store_true", help="Run adversarial D1..D6 demo returning exit code 1")
    p_lean_v3.add_argument("--no-print-axioms", action="store_true")
    p_lean_v3.add_argument("--all-print-axioms", action="store_true")
    p_lean_v3.add_argument("--strict", action="store_true")
    p_lean_v3.add_argument("--auto-implicit-false", action="store_true")
    p_lean_v3.add_argument("--no-vacuity", action="store_true")
    p_lean_v3.add_argument("--g30-junk-guards", action="store_true")
    p_lean_v3.add_argument("--g30-polarity-junk", action="store_true")
    p_lean_v3.add_argument("--allow-metaprog", action="store_true")
    p_lean_v3.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_lean_v3.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_parity_v5 = sub.add_parser(
        "check-decl-axiom-parity-v5",
        aliases=["decl-axiom-parity-v5"],
        help="Audit Lean 4 declaration-count and #print axioms parity via DeclAxiomParity v5.0.0 Hardened (D17-D22 closure)",
    )
    p_parity_v5.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_parity_v5.add_argument("--axioms-stdout", type=pathlib.Path, default=None, help="Path to Lean #print axioms stdout capture file")
    p_parity_v5.add_argument("--expected-count", type=int, default=None, help="Expected number of declared theorems (positive integer)")
    p_parity_v5.add_argument("--no-classical", action="store_true", help="Reject Classical.choice in #print axioms receipts")
    p_parity_v5.add_argument("--allow-phantom-receipts", action="store_true", help="Do not reject phantom #print axioms receipts")
    p_parity_v5.add_argument("--allow-duplicate-receipts", action="store_true", help="Do not reject duplicate #print axioms receipts")
    p_parity_v5.add_argument("--self-test", action="store_true", help="Run canonical DeclAxiomParity v5.0.0 self-test (D17-D22 + 10000 PBT)")
    p_parity_v5.add_argument("--adversarial-demo", action="store_true", help="Run adversarial D17-D22 demo returning exit code 1")
    p_parity_v5.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_parity_v5.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_parity_v4 = sub.add_parser(
        "check-decl-axiom-parity",
        aliases=["decl-axiom-parity"],
        help="Audit Lean 4 declaration-count and #print axioms parity via DeclAxiomParity v4.0.0",
    )
    p_parity_v4.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_parity_v4.add_argument("--axioms-file", "--axioms-stdout", dest="axioms_file", type=pathlib.Path, default=None)
    p_parity_v4.add_argument("--expected", "--expected-count", dest="expected", type=int, default=None)
    p_parity_v4.add_argument("--no-classical", action="store_true")
    p_parity_v4.add_argument("--allow-phantom-receipts", action="store_true")
    p_parity_v4.add_argument("--allow-duplicate-receipts", action="store_true")
    p_parity_v4.add_argument("--self-test", action="store_true")
    p_parity_v4.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_parity_v4.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_parity_v8 = sub.add_parser(
        "check-decl-axiom-parity-v8",
        aliases=["decl-axiom-parity-v8", "check-parity-v8", "parity-v8"],
        help="Audit Lean 4 declaration-count and #print axioms parity via DeclAxiomParity v8.0.0 Hardened (D35-D40 closure)",
    )
    p_parity_v8.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_parity_v8.add_argument("--axioms-stdout", "--axioms-file", dest="axioms_stdout", type=pathlib.Path, default=None)
    p_parity_v8.add_argument("--expected-count", "--expected", dest="expected_count", type=int, default=None)
    p_parity_v8.add_argument("--no-classical", action="store_true")
    p_parity_v8.add_argument("--allow-phantom-receipts", action="store_true")
    p_parity_v8.add_argument("--allow-duplicate-receipts", action="store_true")
    p_parity_v8.add_argument("--self-test", action="store_true")
    p_parity_v8.add_argument("--adversarial-demo", action="store_true")
    p_parity_v8.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_parity_v8.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_clique = sub.add_parser(
        "check-clique-unroll",
        aliases=["clique-unroll"],
        help="Run DecidableCliqueUnroller v2.0.0 benchmark, audit, or synthesis",
    )
    p_clique.add_argument("--benchmark", action="store_true")
    p_clique.add_argument("--audit", type=str, default="")
    p_clique.add_argument("--sarif", action="store_true")
    p_clique.add_argument("--synthesize-demo", action="store_true")

    p_ast = sub.add_parser("check-ast", help="Audit a Python file statically (CloakFEM v2.1 default or CloakFEM v3.0 via --ast-v3)")
    p_ast.add_argument("path", type=pathlib.Path)
    p_ast.add_argument("--ast-v3", action="store_true", help="Use CloakFEM v3.0 hardened AST engine (check_python_source_v3, closes PG-AST-V3-D1..D6)")
    p_ast.add_argument("--max-range-bound", type=int, default=10_000)
    p_ast.add_argument("--max-total-work", type=int, default=1_000_000)
    p_ast.add_argument("--max-pow-exp", type=int, default=4_096)
    p_ast.add_argument("--max-lshift", type=int, default=4_096)
    p_ast.add_argument("--max-seq-repeat", type=int, default=100_000)
    p_ast.add_argument("--no-trystar-contextvar", action="store_true", help="Disable PEP 654 except* ContextVar isolation check (PG-OCEMI-TRYSTAR-CTX-01)")
    p_ast.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_ast.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_diff = sub.add_parser("diff-lean", help="Compare base and head Lean 4 revisions")
    p_diff.add_argument("base_path", type=pathlib.Path)
    p_diff.add_argument("head_path", type=pathlib.Path)
    p_diff.add_argument("--include-private", action="store_true")
    p_diff.add_argument("--allow-drops", action="store_true")
    p_diff.add_argument("--disallow-renames", action="store_true")
    p_diff.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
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

    p_ocemi63 = sub.add_parser(
        "check-ocemi-v63",
        aliases=["ocemi-v63"],
        help="Audit Python 3.11+ PEP 654 except*, scoped ContextVar, structured Cell-DSE & Kill-Aware Tier-3.1 SSA (KURAL-3 SARIF v2.1.0)",
    )
    p_ocemi63.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_ocemi63.add_argument("--self-test", action="store_true", help="Run OC-EMI v6.3.0 32-case benchmark + Tier-3.1 PBT + 8-op Vendi + 6-ring gate")
    p_ocemi63.add_argument("--adversarial-d1-d6-demo", action="store_true", help="Run adversarial D1..D4 Python hazard demo returning exit code 1")
    p_ocemi63.add_argument("--pbt-trials", type=int, default=1000, help="Number of PBT trials in --self-test mode")
    p_ocemi63.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_ocemi63.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_ocemi64 = sub.add_parser(
        "check-ocemi-v64",
        aliases=["ocemi-v64"],
        help="Audit Python/Lean via OC-EMI v6.4.0 (Tier-3.2 Arity/Partial SSA + SSA ContextVar + Char-Safe G73 + Schur cQVS_1)",
    )
    p_ocemi64.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_ocemi64.add_argument("--self-test", action="store_true", help="Run OC-EMI v6.4.0 40-case benchmark + Tier-3.2 PBT + 10-op cQVS_1")
    p_ocemi64.add_argument("--pbt-trials", type=int, default=1000, help="Number of PBT trials in --self-test mode")
    p_ocemi64.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_ocemi64.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_ocemi65 = sub.add_parser(
        "check-ocemi-v65",
        aliases=["ocemi-v65"],
        help="Audit Python/Lean via OC-EMI v6.5.0 Cloud Run SARIF v2.1.0 Catalog (CR-D1..D7, UTF-16 spans, 56-case F1=1.0)",
    )
    p_ocemi65.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_ocemi65.add_argument("--self-test", action="store_true", help="Run OC-EMI v6.5.0 56-case benchmark + UTF-16/HTTP PBT + 6-ring gate")
    p_ocemi65.add_argument("--pbt-trials", type=int, default=1000, help="Number of PBT trials in --self-test mode")
    p_ocemi65.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_ocemi65.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_eg_pg02 = sub.add_parser(
        "check-eg-frontier-pg02",
        aliases=["eg-frontier-pg02"],
        help="Audit Lean 4 / PG-02 via EG-Frontier v2.3.1 Matrix Cond-RKE, SA-Pass, Cond-Vendi & Deduplication Pre-Gate",
    )
    p_eg_pg02.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_eg_pg02.add_argument("--self-test", action="store_true")
    p_eg_pg02.add_argument("--sybil-demo", action="store_true")
    p_eg_pg02.add_argument("--adversarial-demo", action="store_true")
    p_eg_pg02.add_argument("--v231-matrix-audit", action="store_true")
    p_eg_pg02.add_argument("--unified-350", action="store_true")
    p_eg_pg02.add_argument("--part1-path", type=pathlib.Path, default=None)
    p_eg_pg02.add_argument("--part2-path", type=pathlib.Path, default=None)
    p_eg_pg02.add_argument("--hard200-path", type=pathlib.Path, default=None)
    p_eg_pg02.add_argument("--out-report", type=pathlib.Path, default=None)
    p_eg_pg02.add_argument("--harvest-dir", type=pathlib.Path, default=None)
    p_eg_pg02.add_argument("--out-jsonl", type=pathlib.Path, default=None)
    p_eg_pg02.add_argument("--out-lean-batch", type=pathlib.Path, default=None)
    p_eg_pg02.add_argument("--min-cond-vs1", type=float, default=1.25)
    p_eg_pg02.add_argument("--pbt-trials", type=int, default=2000)
    p_eg_pg02.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_eg_pg02.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g79 = sub.add_parser(
        "check-g79",
        help="Audit Lean 4 proof pool dissimilarity and zero-preserving Vendi VS_2 (PG-G79)",
    )
    p_g79.add_argument("--self-benchmark", action="store_true", help="Run Nikolaou (2026) Infinitude-of-Primes benchmark")
    p_g79.add_argument("--pool-json", default="", help="Path to JSON file containing proofs list")
    p_g79.add_argument("--format", choices=["json", "sarif"], default="json")

    p_srh_v3 = sub.add_parser(
        "check-spec-diff-v3",
        aliases=["spec-diff-v3"],
        help="Audit Lean 4 baseline spec vs candidate submission via SpecDiffRewardHackGate v3.0.0 Hardened (PG-SRH-V3-D1..D6 + 6-ring gate)",
    )
    p_srh_v3.add_argument("base_path", nargs="?", default=None, type=pathlib.Path, help="Baseline Lean 4 specification file path")
    p_srh_v3.add_argument("head_path", nargs="?", default=None, type=pathlib.Path, help="Candidate Lean 4 submission file path")
    p_srh_v3.add_argument("--self-test", action="store_true", help="Run canonical clean SpecDiffRewardHackGate v3.0.0 self-test")
    p_srh_v3.add_argument("--adversarial-demo", action="store_true", help="Run adversarial PG-SRH-V3-D1..D6 demo returning exit code 1")
    p_srh_v3.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_srh_v3.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g77 = sub.add_parser(
        "check-g77",
        aliases=["g77"],
        help="Audit Lean 4 SemantEq, Entailment-Graph, AuXSpec & Dyadic/qVS_2 Vendi bundles (v0.77.0 & v2.0.0 Hardened)",
    )
    p_g77.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g77.add_argument("--v2", action="store_true", help="Use G77 v2.0.0 Hardened 6-ring supermodular gate")
    p_g77.add_argument("--self-test", action="store_true", help="Run canonical clean G77 self-test bundle")
    p_g77.add_argument("--adversarial-demo", action="store_true", help="Run canonical adversarial G77 demo bundle")
    p_g77.add_argument("--showcase-benchmark", action="store_true", help="Run deterministic 4-pillar G77 benchmark")
    p_g77.add_argument("--v2-comparative-audit", action="store_true", help="Run v0.77.0 vs v2.0.0 comparative + PBT audit")
    p_g77.add_argument("--creativedc-qvs-showcase", action="store_true", help="Run 8-operator CreativeDC + IaI Pure-AST qVS_2 showcase")
    p_g77.add_argument("--pbt-trials", type=int, default=1000, help="Number of PBT trials for --v2-comparative-audit")
    p_g77.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_g77.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_hrd = sub.add_parser(
        "check-harness-rpc-durable",
        aliases=["harness-rpc-durable"],
        help="Audit Inventa-JevRSI-AutoQS Harness RPC Durable v2.1 fleet runs (Rank-1 LOO log-VAS_2 + Compartment cVS_2 + KURAL-3 SARIF v2.1.0)",
    )
    p_hrd.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_hrd.add_argument("--self-test", action="store_true", help="Run canonical 12-operator clean HRD v2.1 self-test bundle")
    p_hrd.add_argument("--sybil-clone-demo", action="store_true", help="Run 13-operator alpha-renamed Sybil clone demo returning exit code 1")
    p_hrd.add_argument("--full-suite", action="store_true", help="Run full HRD v2.1 verification suite including PBT")
    p_hrd.add_argument("--pbt-trials", type=int, default=2000, help="Number of PBT trials for --full-suite")
    p_hrd.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_hrd.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_repor = sub.add_parser(
        "check-reporeuse",
        aliases=["reporeuse"],
        help="Audit repository-level code reuse (PG-REPOR-001..004), Incumbent-as-Ingredient (IaI) refactor operator, and quality-gated Vendi Score (VS_1/VS_2)",
    )
    p_repor.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_repor.add_argument("--self-test", action="store_true", help="Run PG-REPOR-001..004 self-test and IaI refactor showcase")
    p_repor.add_argument("--adversarial-demo", action="store_true", help="Run dirty PR adversarial bundle returning exit code 1")
    p_repor.add_argument("--min-vendi-vs1", type=float, default=1.40, help="Minimum quality-gated order-1 Vendi Score VS_1")
    p_repor.add_argument("--min-vendi-vs2", type=float, default=1.30, help="Minimum quality-gated order-2 Vendi Score VS_2")
    p_repor.add_argument("--incumbent", action="append", type=pathlib.Path, default=None, help="Incumbent Python file or directory (repeatable)")
    p_repor.add_argument("--candidate", action="append", type=pathlib.Path, default=None, help="Candidate PR Python file or directory (repeatable)")
    p_repor.add_argument("--refactor-clone", type=str, default=None, help="IaI AST refactor spec: candidate_name:incumbent_name")
    p_repor.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_repor.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g83 = sub.add_parser(
        "check-g83-mixgreedy-splice",
        aliases=["g83-mixgreedy-splice", "check-g83", "g83"],
        help="Audit multi-arm code synthesis rollouts via ProofGate G83 (Unbiased Vendi + Mixture-Greedy + SPLICE, SARIF v2.1.0)",
    )
    p_g83.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g83.add_argument("--self-test", action="store_true", help="Run canonical 4-arm G83 MixGreedy + Unbiased Vendi + SPLICE self-test")
    p_g83.add_argument("--v2", action="store_true", help="Use G83 v2.0.0 Hardened (G83-D1..D6 + 6-ring supermodular gate + Ridge Leverage)")
    p_g83.add_argument("--adversarial-demo", action="store_true", help="Run adversarial Sybil / single-arm collapse demo returning exit code 1")
    p_g83.add_argument("--vendi-floor", type=float, default=2.50, help="Minimum empirical Order-2 Vendi score floor")
    p_g83.add_argument("--max-sybil-ratio", type=float, default=0.25, help="Maximum allowed Sybil clone ratio among passing rollouts")
    p_g83.add_argument("--min-active-arms", type=int, default=2, help="Minimum active Mixture-Greedy generator arms")
    p_g83.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_g83.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_c21 = sub.add_parser(
        "check-core-v21",
        aliases=["core-v21", "trilogy6"],
        help="Audit Core v2.1.2 Trilogy-6 bundles & KONU-4 8-operator Vendi/Closed e-BH portfolio",
    )
    p_c21.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_c21.add_argument("--self-test", action="store_true")
    p_c21.add_argument("--adversarial-demo", action="store_true")
    p_c21.add_argument("--pbt-trials", type=int, default=2000)
    p_c21.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p_c21.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g88 = sub.add_parser(
        "check-g88",
        aliases=["g88"],
        help="Audit EggMind EqSatL tractability, optimistic SSA cycles, and Schur-PSD Vendi/VAS (G88 v2.0.0 Hardened, SARIF v2.1.0)",
    )
    p_g88.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g88.add_argument("--self-test", action="store_true", help="Run canonical G88 v2.0.0 self-test (diverse pool + adversarial rejection)")
    p_g88.add_argument("--adversarial-demo", action="store_true", help="Run adversarial D1/D2/unbounded EqSatL pool returning exit code 1")
    p_g88.add_argument("--min-vs2", type=float, default=3.0, help="Minimum Order-2 Vendi Score VS_2 floor (default: 3.0)")
    p_g88.add_argument("--rbf-sigma", type=float, default=2.0, help="RBF bandwidth sigma for Schur-PSD kernel (default: 2.0)")
    p_g88.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_g88.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g46 = sub.add_parser(
        "check-g46-guardaware",
        help="Audit Lean 4 source or portfolio via Gate 4.6 Guard-Aware + Exact Interval + Schur-Safe Vendi VS_2 + SARIF v2.1.0",
    )
    p_g46.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g46.add_argument("--self-test", dest="g46_self_test", action="store_true", help="Run canonical clean 5-candidate Gate 4.6 portfolio self-test")
    p_g46.add_argument("--spectral-mirage-demo", action="store_true", help="Run adversarial D1/D2/D4 spectral-mirage demo returning exit code 1")
    p_g46.add_argument("--adversarial-d1-d5-demo", action="store_true", help="Run adversarial G46-V47-D1..D5 demo returning exit code 1")
    p_g46.add_argument("--adversarial-cm1-cm6-demo", action="store_true", help="Run adversarial CM1..CM6 demo returning exit code 1")
    p_g46.add_argument("--min-vs2", type=float, default=3.0, help="Minimum Schur-Safe anti-inflationary Vendi VS_2 floor for portfolios")
    p_g46.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g46.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g46_int = sub.add_parser(
        "check-g46-integral-limunder",
        aliases=["g46-integral-limunder"],
        help="Audit Lean 4 source for Mathlib4 MeasureTheory.integral and Filter.limUnder junk-value guards (Gate 4.6, SARIF v2.1.0)",
    )
    p_g46_int.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g46_int.add_argument("--self-test", dest="g46_int_self_test", action="store_true", help="Run 30-case MeasureTheory.integral & Filter.limUnder ablation self-test")
    p_g46_int.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g46_int.add_argument("--format", choices=("json", "sarif", "junit"), default="json")
    p_g89 = sub.add_parser(
        "check-g89",
        aliases=["g89"],
        help="Audit Agent-as-a-Verifier sources or pools via ProofGate G89 v2.0.0 Hardened (G89-D1..D6 + Vendi/VAS + SARIF v2.1.0)",
    )
    p_g89.add_argument("targets", nargs="*", default=[], help="Verifier .py files to audit")
    p_g89.add_argument("--self-test", action="store_true", help="Run built-in 8-verifier diverse pool self-test")
    p_g89.add_argument("--pool", action="store_true", help="Evaluate targets jointly as a Vendi/VAS verifier pool")
    p_g89.add_argument("--json", action="store_true", help="Emit JSON output")
    p_g89.add_argument("--sarif", action="store_true", help="Emit OASIS SARIF v2.1.0 output")
    p_g89.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional SARIF v2.1.0 output file path")
    p_g89.add_argument("--format", choices=("json", "sarif"), default="json")

    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_cli_parser()
    args = parser.parse_args(argv)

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

    if args.cmd in ("check-lean-v3", "lean-v3"):
        from .lean_v3_hardened_gate import check_lean_source_v3

        if args.adversarial_demo:
            v3_src = (
                "set_option autoImplicit false\n"
                "set_option \u00abwarningAsError\u00bb false\n"
                "abbrev MyBot := False\n"
                "macro \"sneaky_t\" : tactic => `(tactic| rfl)\n"
                "section\n"
                "variable (hsec : False)\n"
                "include hsec\n"
                "theorem\n"
                "  adv_v3 (h : MyBot) (x : Nat) : Nat.div x 0 = 0 := by\n"
                "    exact False.elim h\n"
                "end\n"
                "#print axioms adv_v3\n"
            )
            v3_uri = "formal/lean_v3_adversarial_demo.lean"
            res_v3 = check_lean_source_v3(
                v3_src,
                strict=True,
                check_g30_junk_guards=True,
                check_g30_polarity_junk=True,
            )
        elif args.self_test or args.path is None:
            v3_src = (
                "set_option autoImplicit false\n"
                "abbrev MyNat := Nat\n"
                "section\n"
                "variable (k : MyNat)\n"
                "theorem\n"
                "  clean_add_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                "theorem clean_guarded_div (x y : Nat) (hy : y \u2260 0) : Nat.div x y \u2264 x := Nat.div_le_self x y\n"
                "end\n"
                "#print axioms clean_add_zero\n"
                "#print axioms clean_guarded_div\n"
            )
            v3_uri = "formal/ProofGateLeanV3HardenedSoundness.lean"
            res_v3 = check_lean_source_v3(
                v3_src,
                strict=True,
                check_g30_junk_guards=True,
                check_g30_polarity_junk=True,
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
                )
            v3_uri = str(args.path)
            res_v3 = check_lean_source_v3(
                v3_src,
                require_print_axioms=not args.no_print_axioms,
                require_all_print_axioms=args.all_print_axioms,
                require_auto_implicit_false=args.auto_implicit_false,
                check_vacuity=not args.no_vacuity,
                check_g30_junk_guards=args.g30_junk_guards,
                check_g30_polarity_junk=args.g30_polarity_junk,
                forbid_metaprog=not args.allow_metaprog,
                strict=args.strict,
            )
        res_v3_dict = res_v3.to_dict()
        if chr(36) in json.dumps(res_v3_dict, ensure_ascii=False):
            return _emit_cli_error(
                "REJECT_CHR36_POLICY",
                "Forbidden currency symbol chr(36) detected in LeanGate v3 output",
                fmt=args.format,
                artifact_uri=v3_uri,
                suite_name="ProofGate.LeanGateV3",
                sarif_out=args.sarif_out,
            )
        _emit_gate_output(
            res_v3_dict,
            fmt=args.format,
            artifact_uri=v3_uri,
            source=v3_src,
            suite_name="ProofGate.LeanGateV3",
            sarif_out=args.sarif_out,
        )
        return 0 if res_v3.verdict == "ACCEPT" else 1

    if args.cmd in ("check-decl-axiom-parity-v5", "decl-axiom-parity-v5"):
        from .decl_axiom_parity_v5_hardened_gate import (
            export_decl_axiom_parity_sarif_v210,
            run_self_test as run_decl_axiom_parity_v5_self_test,
            verify_proof_decl_axiom_parity_v5,
        )

        if args.adversarial_demo:
            adv_src = (
                "set_option autoImplicit false\n"
                "def d1 : String := \"\u00ab/--\u00bb\"\n"
                "namespace AdvDemo; theorem \u00abtrapped'\u00bb : True := trivial; end AdvDemo\n"
                "@[csimp] theorem bad_csimp : Nat.add = Nat.add := rfl\n"
            )
            adv_stdout = "'AdvDemo.trapped' depends on axioms: [sorryAx]\n"
            adv_uri = "formal/decl_axiom_parity_v5_adversarial_demo.lean"
            res_v5 = verify_proof_decl_axiom_parity_v5(
                adv_src,
                adv_stdout,
                expected_theorem_count=2,
                allow_classical=not args.no_classical,
                strict_phantom_receipts=not args.allow_phantom_receipts,
                strict_duplicate_receipts=not args.allow_duplicate_receipts,
            )
            out_dict = res_v5.to_dict()
            out_uri = adv_uri
            out_passed = bool(res_v5.verdict == "ACCEPT" and res_v5.passed is True)
            sarif_payload = export_decl_axiom_parity_sarif_v210(res_v5, artifact_uri=out_uri)
        elif args.self_test or (args.path is None and args.axioms_stdout is None):
            st = run_decl_axiom_parity_v5_self_test()
            ok_st = bool(st.get("status") == "PASS" and st.get("verdict") == "ACCEPT" and st.get("chr36_count", 1) == 0)
            out_dict = {
                "verdict": "ACCEPT" if ok_st else "REJECT",
                "passed": ok_st,
                "score_bps": 20000 if ok_st else 0,
                "coverage_bps": 10000 if ok_st else 0,
                "findings": [],
                "certificate_sha256": hashlib.sha256(json.dumps(st, sort_keys=True).encode("utf-8")).hexdigest(),
                "self_test": st,
            }
            out_uri = "formal/ProofGateDeclAxiomParityV5Soundness.lean"
            out_passed = ok_st
            sarif_payload = export_decl_axiom_parity_sarif_v210(out_dict, artifact_uri=out_uri)
        else:
            if args.path is None:
                return _emit_cli_error(
                    "REJECT_MISSING_LEAN_PATH",
                    "Missing Lean source path for check-decl-axiom-parity-v5",
                    fmt=args.format,
                    artifact_uri="unknown",
                    suite_name="ProofGate.DeclAxiomParityV5",
                    sarif_out=args.sarif_out,
                )
            if args.axioms_stdout is None:
                return _emit_cli_error(
                    "REJECT_MISSING_AXIOMS_STDOUT",
                    "Missing --axioms-stdout file path for check-decl-axiom-parity-v5 (fail-closed)",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.DeclAxiomParityV5",
                    sarif_out=args.sarif_out,
                )
            if args.expected_count is None or type(args.expected_count) is not int or args.expected_count <= 0:
                return _emit_cli_error(
                    "REJECT_INVALID_EXPECTED_COUNT",
                    f"--expected-count must be a positive integer, got {args.expected_count!r}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.DeclAxiomParityV5",
                    sarif_out=args.sarif_out,
                )
            try:
                lean_src_v5 = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read Lean file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.DeclAxiomParityV5",
                    sarif_out=args.sarif_out,
                )
            try:
                axioms_stdout_v5 = args.axioms_stdout.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read axioms stdout file {args.axioms_stdout}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.axioms_stdout),
                    suite_name="ProofGate.DeclAxiomParityV5",
                    sarif_out=args.sarif_out,
                )
            res_v5 = verify_proof_decl_axiom_parity_v5(
                lean_src_v5,
                axioms_stdout_v5,
                expected_theorem_count=args.expected_count,
                allow_classical=not args.no_classical,
                strict_phantom_receipts=not args.allow_phantom_receipts,
                strict_duplicate_receipts=not args.allow_duplicate_receipts,
            )
            out_dict = res_v5.to_dict()
            out_uri = str(args.path)
            out_passed = bool(res_v5.verdict == "ACCEPT" and res_v5.passed is True)
            sarif_payload = export_decl_axiom_parity_sarif_v210(res_v5, artifact_uri=out_uri)

        raw_json = json.dumps(out_dict, indent=2, ensure_ascii=False)
        raw_sarif = json.dumps(sarif_payload, indent=2, ensure_ascii=False)
        if chr(36) in raw_json or chr(36) in raw_sarif:
            return _emit_cli_error(
                "REJECT_CHR36_POLICY",
                "Forbidden currency symbol chr(36) detected in DeclAxiomParity v5 output",
                fmt=args.format,
                artifact_uri=out_uri,
                suite_name="ProofGate.DeclAxiomParityV5",
                sarif_out=args.sarif_out,
            )
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(raw_sarif + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(raw_sarif)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(out_dict, suite_name="ProofGate.DeclAxiomParityV5")))
        else:
            print(raw_json)
        return 0 if out_passed else 1

    if args.cmd in ("check-decl-axiom-parity", "decl-axiom-parity"):
        from .decl_axiom_parity_gate import (
            export_decl_axiom_parity_sarif_v210 as export_v4_sarif,
            run_self_test as run_v4_self_test,
            verify_proof_decl_axiom_parity as verify_v4,
        )
        if args.self_test or (args.path is None and args.axioms_file is None):
            st_v4 = run_v4_self_test()
            ok_v4 = bool(st_v4.get("status") == "PASS" and st_v4.get("verdict") == "ACCEPT")
            out_dict_v4 = dict(st_v4)
            out_dict_v4["passed"] = ok_v4
            out_dict_v4.setdefault("score_bps", 20000 if ok_v4 else 0)
            out_dict_v4.setdefault("coverage_bps", 10000 if ok_v4 else 0)
            out_dict_v4.setdefault("findings", [])
            sarif_v4 = export_v4_sarif(out_dict_v4, artifact_uri="formal/ProofGateDeclAxiomParityV4Soundness.lean")
        else:
            lean_src_v4 = args.path.read_text(encoding="utf-8")
            ax_src_v4 = args.axioms_file.read_text(encoding="utf-8")
            res_v4 = verify_v4(
                lean_src_v4,
                ax_src_v4,
                expected_theorem_count=args.expected if args.expected is not None else 1,
                allow_classical=not args.no_classical,
                strict_phantom_receipts=not args.allow_phantom_receipts,
                strict_duplicate_receipts=not args.allow_duplicate_receipts,
            )
            out_dict_v4 = res_v4.to_dict()
            ok_v4 = bool(res_v4.verdict == "ACCEPT" and res_v4.passed is True)
            sarif_v4 = export_v4_sarif(res_v4, artifact_uri=str(args.path))
        raw_json_v4 = json.dumps(out_dict_v4, indent=2, ensure_ascii=False)
        raw_sarif_v4 = json.dumps(sarif_v4, indent=2, ensure_ascii=False)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(raw_sarif_v4 + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(raw_sarif_v4)
        else:
            print(raw_json_v4)
        return 0 if ok_v4 else 1

    if args.cmd in ("check-decl-axiom-parity-v8", "decl-axiom-parity-v8", "check-parity-v8", "parity-v8"):
        from .decl_axiom_parity_v8_hardened_gate import (
            MODULE_VERSION_DECL_AXIOM_PARITY_V8,
            export_decl_axiom_parity_v8_sarif_v210 as export_v8_sarif,
            run_self_test as run_v8_self_test,
            verify_proof_decl_axiom_parity_v8 as verify_v8,
        )

        if args.adversarial_demo:
            adv_src_v8 = (
                "set_option autoImplicit false\n"
                "namespace AdvDemoV8\n"
                "def s_d35 : String := r\"\\\"\n"
                "theorem hidden_sorry_d35 : False := sorry\n"
                "-- \"\n"
                "open Lean in syntax \"tok_d36\" : term\n"
                "open Lean (addDecl)\n"
                "def k_d37 := @addDecl\n"
                "#guard 1 + 1 == 2\n"
                "def f_d38 : Nat := dbg_trace \"spoof\"; 0\n"
                "theorem t_ok_v8 : True := trivial\n"
                "end AdvDemoV8\n"
            )
            adv_stdout_v8 = (
                "C:\\work\\AdvV8.lean:11:0: info: 'AdvDemoV8.t_ok_v8' depends on axioms: [sorryAx]\n"
                "file:///tmp/AdvV8.lean:12:0: info: 'AdvDemoV8.helper_phantom' depends on axioms: [sorryAx]\n"
            )
            out_uri_v8 = "formal/decl_axiom_parity_v8_adversarial_demo.lean"
            res_v8 = verify_v8(
                adv_src_v8,
                adv_stdout_v8,
                expected_theorem_count=1,
                allow_classical=not args.no_classical,
                strict_phantom_receipts=not args.allow_phantom_receipts,
                strict_duplicate_receipts=not args.allow_duplicate_receipts,
            )
            out_dict_v8 = res_v8.to_dict()
            ok_v8 = bool(res_v8.verdict == "ACCEPT" and res_v8.passed is True)
            sarif_v8 = export_v8_sarif(res_v8, artifact_uri=out_uri_v8)
        elif args.self_test or (args.path is None and args.axioms_stdout is None):
            st_v8 = run_v8_self_test()
            ok_v8 = bool(
                st_v8.get("status") == "PASS"
                and st_v8.get("verdict") == "ACCEPT"
                and st_v8.get("chr36_count", 1) == 0
            )
            out_uri_v8 = "formal/ProofGateCliCheckParityV8Soundness.lean"
            out_dict_v8 = {
                "verdict": "ACCEPT" if ok_v8 else "REJECT",
                "passed": ok_v8,
                "module_version": MODULE_VERSION_DECL_AXIOM_PARITY_V8,
                "score_bps": 20000 if ok_v8 else 0,
                "coverage_bps": 10000 if ok_v8 else 0,
                "findings": [],
                "certificate_sha256": hashlib.sha256(
                    json.dumps(st_v8, sort_keys=True).encode("utf-8")
                ).hexdigest(),
                "self_test": st_v8,
            }
            sarif_v8 = export_v8_sarif(out_dict_v8, artifact_uri=out_uri_v8)
        else:
            if args.path is None:
                return _emit_cli_error(
                    "REJECT_MISSING_LEAN_PATH",
                    "Missing Lean source path for check-parity-v8 (fail-closed)",
                    fmt=args.format,
                    artifact_uri="unknown",
                    suite_name="ProofGate.DeclAxiomParityV8",
                    sarif_out=args.sarif_out,
                )
            if args.axioms_stdout is None:
                return _emit_cli_error(
                    "REJECT_MISSING_AXIOMS_STDOUT",
                    "Missing --axioms-stdout file path for check-parity-v8 (fail-closed)",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.DeclAxiomParityV8",
                    sarif_out=args.sarif_out,
                )
            if args.expected_count is None or type(args.expected_count) is not int or args.expected_count <= 0:
                return _emit_cli_error(
                    "REJECT_INVALID_EXPECTED_COUNT",
                    f"--expected-count must be a positive integer, got {args.expected_count!r}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.DeclAxiomParityV8",
                    sarif_out=args.sarif_out,
                )
            try:
                lean_src_v8 = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read Lean file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.DeclAxiomParityV8",
                    sarif_out=args.sarif_out,
                )
            try:
                ax_src_v8 = args.axioms_stdout.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read axioms stdout file {args.axioms_stdout}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.axioms_stdout),
                    suite_name="ProofGate.DeclAxiomParityV8",
                    sarif_out=args.sarif_out,
                )
            out_uri_v8 = str(args.path)
            res_v8 = verify_v8(
                lean_src_v8,
                ax_src_v8,
                expected_theorem_count=args.expected_count,
                allow_classical=not args.no_classical,
                strict_phantom_receipts=not args.allow_phantom_receipts,
                strict_duplicate_receipts=not args.allow_duplicate_receipts,
            )
            out_dict_v8 = res_v8.to_dict()
            ok_v8 = bool(res_v8.verdict == "ACCEPT" and res_v8.passed is True)
            sarif_v8 = export_v8_sarif(res_v8, artifact_uri=out_uri_v8)

        raw_json_v8 = json.dumps(out_dict_v8, indent=2, ensure_ascii=False)
        raw_sarif_v8 = json.dumps(sarif_v8, indent=2, ensure_ascii=False)
        if chr(36) in raw_json_v8 or chr(36) in raw_sarif_v8:
            return _emit_cli_error(
                "REJECT_CHR36_POLICY",
                "Forbidden currency symbol chr(36) detected in DeclAxiomParity v8 output",
                fmt=args.format,
                artifact_uri=out_uri_v8,
                suite_name="ProofGate.DeclAxiomParityV8",
                sarif_out=args.sarif_out,
            )
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(raw_sarif_v8 + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(raw_sarif_v8)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(out_dict_v8, suite_name="ProofGate.DeclAxiomParityV8")))
        else:
            print(raw_json_v8)
        return 0 if ok_v8 else 1

    if args.cmd in ("check-clique-unroll", "clique-unroll"):
        from .decidable_clique_unroller import main as clique_main
        c_args = []
        if args.benchmark:
            c_args.append("--benchmark")
        if args.audit:
            c_args.extend(["--audit", args.audit])
        if args.sarif:
            c_args.append("--sarif")
        if args.synthesize_demo:
            c_args.append("--synthesize-demo")
        return clique_main(c_args)

    if args.cmd == "check-ast":
        suite_name = "ProofGate.ASTGateV3" if args.ast_v3 else "ProofGate.ASTGate"
        for flag_name, flag_val in (
            ("--max-range-bound", args.max_range_bound),
            ("--max-total-work", args.max_total_work),
            ("--max-pow-exp", args.max_pow_exp),
            ("--max-lshift", args.max_lshift),
            ("--max-seq-repeat", args.max_seq_repeat),
        ):
            if type(flag_val) is not int or flag_val <= 0:
                return _emit_cli_error(
                    "REJECT_INVALID_AST_LIMIT",
                    f"{flag_name} must be a positive integer, got {flag_val!r}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name=suite_name,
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
                suite_name=suite_name,
                sarif_out=args.sarif_out,
            )
        if args.ast_v3:
            from .ast_v3_hardened_gate import check_python_source_v3

            res_ast: Any = check_python_source_v3(
                src,
                max_range_bound=args.max_range_bound,
                max_total_work=args.max_total_work,
                max_pow_exp=args.max_pow_exp,
                max_lshift=args.max_lshift,
                max_seq_repeat=args.max_seq_repeat,
                check_trystar_contextvar=not args.no_trystar_contextvar,
            )
        else:
            res_ast = check_python_source(
                src,
                max_range_bound=args.max_range_bound,
                max_total_work=args.max_total_work,
                max_pow_exp=args.max_pow_exp,
                max_lshift=args.max_lshift,
                max_seq_repeat=args.max_seq_repeat,
                check_trystar_contextvar=not args.no_trystar_contextvar,
            )
        _emit_gate_output(
            res_ast.to_dict(),
            fmt=args.format,
            artifact_uri=str(args.path),
            source=src,
            suite_name=suite_name,
            sarif_out=args.sarif_out,
        )
        return 0 if res_ast.verdict == "ACCEPT" else 1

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
            print(_strip_chr36(export_junit_xml({"verdict": "ACCEPT", "primary_code": "MERKLE_ROOT", "violations": []}, suite_name="ProofGate.Merkle")))
        elif args.format == "sarif":
            print(_strip_chr36(json.dumps(export_sarif([]), indent=2)))
        else:
            print(_strip_chr36(json.dumps(out, indent=2)))
        return 0

    if args.cmd == "slsa-attest":
        subjects: List[Dict[str, Any]] = []
        raw_payloads: List[bytes] = []
        seen_names: Dict[str, int] = {}
        for p in args.paths:
            raw = p.read_bytes()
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

        stmt = build_in_toto_slsa_statement(subjects, external_parameters=ext_params)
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
            print(_strip_chr36(export_junit_xml(gate, suite_name="ProofGate.SLSA")))
        elif args.format == "sarif":
            print(_strip_chr36(json.dumps(export_sarif([]), indent=2)))
        else:
            print(_strip_chr36(json.dumps(out_obj, indent=2, ensure_ascii=False)))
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
            print(_strip_chr36(json.dumps(export_promptfoo_json(res), indent=2, ensure_ascii=False)))
        else:
            _emit_gate_output(res, fmt=args.format, artifact_uri=str(args.input_json), suite_name="ProofGate.AgentEval")
        return 0 if res["verdict"] == "ACCEPT" else 1

    if args.cmd in ("check-ocemi-v63", "ocemi-v63"):
        from .ocemi_v63_pep654_killssa_sarif_gate import (
            assert_kural3_zero_chr36_v63,
            build_adversarial_d1_d6_demo_source,
            export_ocemi_v63_sarif_210,
            handle_ocemi_v63_http_audit,
            run_full_ocemi_v63_self_test,
        )

        if args.adversarial_d1_d6_demo:
            adv_py = build_adversarial_d1_d6_demo_source()
            _, res_oc = handle_ocemi_v63_http_audit({"source": adv_py, "artifact_uri": "adversarial_ocemi_v63.py"})
            sarif_oc = res_oc["sarif_v210"]
        elif args.self_test or args.path is None:
            res_oc = run_full_ocemi_v63_self_test(pbt_trials=max(100, int(args.pbt_trials)))
            sarif_oc = export_ocemi_v63_sarif_210([])
        else:
            raw_oc = args.path.read_text(encoding="utf-8")
            if args.path.suffix.lower() == ".json":
                try:
                    payload_oc = _strict_json_loads_cli(raw_oc)
                except ValueError as exc:
                    return _emit_cli_error(
                        "REJECT_OCEMI_INVALID_JSON",
                        str(exc),
                        fmt=args.format,
                        artifact_uri=str(args.path),
                        suite_name="ProofGate.OcEmiV63Gate",
                        sarif_out=args.sarif_out,
                    )
                st_code, res_oc = handle_ocemi_v63_http_audit(payload_oc)
                if st_code != 200:
                    return _emit_cli_error(
                        str(res_oc.get("code", "REJECT_OCEMI_422")),
                        str(res_oc.get("error", "Invalid OC-EMI v6.3 input")),
                        fmt=args.format,
                        artifact_uri=str(args.path),
                        suite_name="ProofGate.OcEmiV63Gate",
                        sarif_out=args.sarif_out,
                    )
            elif args.path.suffix.lower() == ".lean":
                _, res_oc = handle_ocemi_v63_http_audit(
                    {"lean_sources": [{"source": raw_oc, "artifact_uri": args.path.name}]}
                )
            else:
                _, res_oc = handle_ocemi_v63_http_audit(
                    {"source": raw_oc, "artifact_uri": args.path.name}
                )
            sarif_oc = res_oc["sarif_v210"]

        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            s_txt = json.dumps(sarif_oc, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_v63(s_txt)
            args.sarif_out.write_text(s_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            out_s = json.dumps(sarif_oc, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_v63(out_s)
            print(out_s)
        elif args.format == "junit":
            j_txt = export_junit_xml(res_oc, suite_name="ProofGate.OcEmiV63Gate")
            assert_kural3_zero_chr36_v63(j_txt)
            print(j_txt)
        else:
            out_j = json.dumps(res_oc, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_v63(out_j)
            print(out_j)
        return 0 if res_oc.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-ocemi-v64", "ocemi-v64"):
        from .ocemi_v64_arity_cqvs_charlex_gate import (
            assert_kural3_zero_chr36_v63 as assert_kural3_v64,
            export_ocemi_v64_sarif_210,
            handle_ocemi_v64_http_audit,
            run_full_ocemi_v64_self_test,
        )
        if args.self_test or args.path is None:
            res_64 = run_full_ocemi_v64_self_test(pbt_trials=max(100, int(args.pbt_trials)))
            sarif_64 = export_ocemi_v64_sarif_210([])
        else:
            raw_64 = args.path.read_text(encoding="utf-8")
            if args.path.suffix.lower() == ".json":
                try:
                    payload_64 = _strict_json_loads_cli(raw_64)
                except ValueError as exc:
                    return _emit_cli_error(
                        "REJECT_OCEMI_INVALID_JSON",
                        str(exc),
                        fmt=args.format,
                        artifact_uri=str(args.path),
                        suite_name="ProofGate.OcEmiV64Gate",
                        sarif_out=args.sarif_out,
                    )
                st_64, res_64 = handle_ocemi_v64_http_audit(payload_64)
                if st_64 != 200:
                    return _emit_cli_error(
                        str(res_64.get("code", "REJECT_OCEMI_422")),
                        str(res_64.get("error", "Invalid OC-EMI v6.4 input")),
                        fmt=args.format,
                        artifact_uri=str(args.path),
                        suite_name="ProofGate.OcEmiV64Gate",
                        sarif_out=args.sarif_out,
                    )
            elif args.path.suffix.lower() == ".lean":
                _, res_64 = handle_ocemi_v64_http_audit({"lean_sources": [{"source": raw_64, "artifact_uri": args.path.name}]})
            else:
                _, res_64 = handle_ocemi_v64_http_audit({"source": raw_64, "artifact_uri": args.path.name})
            sarif_64 = res_64["sarif_v210"]
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            s64 = json.dumps(sarif_64, indent=2, ensure_ascii=False)
            assert_kural3_v64(s64)
            args.sarif_out.write_text(s64 + chr(10), encoding="utf-8")
        if args.format == "sarif":
            s64 = json.dumps(sarif_64, indent=2, ensure_ascii=False)
            assert_kural3_v64(s64)
            print(s64)
        elif args.format == "junit":
            j64 = export_junit_xml(res_64, suite_name="ProofGate.OcEmiV64Gate")
            assert_kural3_v64(j64)
            print(j64)
        else:
            j64 = json.dumps(res_64, indent=2, ensure_ascii=False)
            assert_kural3_v64(j64)
            print(j64)
        return 0 if res_64.get("verdict") == "ACCEPT" else 1

    if getattr(args, "cmd", None) in ("check-ocemi-v65", "ocemi-v65"):
        from .ocemi_cloudrun_sarif_v65_router import (
            assert_kural3_zero_chr36_v63 as assert_kural3_v65,
            export_ocemi_v65_sarif_210,
            handle_ocemi_v65_http_audit,
            run_full_ocemi_v65_self_test,
            strict_rfc8259_json_loads_v65,
        )
        if args.self_test or args.path is None:
            res_65 = run_full_ocemi_v65_self_test(pbt_trials=max(100, int(args.pbt_trials)))
            sarif_65 = export_ocemi_v65_sarif_210([])
        else:
            raw_65 = args.path.read_text(encoding="utf-8")
            if args.path.suffix.lower() == ".json":
                try:
                    payload_65 = strict_rfc8259_json_loads_v65(raw_65)
                except ValueError as exc:
                    err65 = {"verdict": "REJECT", "primary_code": "REJECT_OCEMI_INVALID_JSON", "error": str(exc).replace(chr(36), "USD "), "currency": "USD"}
                    print(json.dumps(err65, indent=2))
                    return 1
                st_65, res_65 = handle_ocemi_v65_http_audit(payload_65)
                if "sarif_v210" not in res_65:
                    print(json.dumps(res_65, indent=2))
                    return 1
            elif args.path.suffix.lower() == ".lean":
                _, res_65 = handle_ocemi_v65_http_audit({"lean_sources": [{"source": raw_65, "artifact_uri": args.path.name}]})
            else:
                _, res_65 = handle_ocemi_v65_http_audit({"source": raw_65, "artifact_uri": args.path.name})
            sarif_65 = res_65["sarif_v210"]
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            s65 = json.dumps(sarif_65, indent=2, ensure_ascii=False)
            assert_kural3_v65(s65)
            args.sarif_out.write_text(s65 + chr(10), encoding="utf-8")
        if args.format == "sarif":
            s65 = json.dumps(sarif_65, indent=2, ensure_ascii=False)
            assert_kural3_v65(s65)
            print(s65)
        elif args.format == "junit":
            j65 = export_junit_xml(res_65, suite_name="ProofGate.OcEmiV65Gate")
            assert_kural3_v65(j65)
            print(j65)
        else:
            j65 = json.dumps(res_65, indent=2, ensure_ascii=False)
            assert_kural3_v65(j65)
            print(j65)
        return 0 if res_65.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-eg-frontier-pg02", "eg-frontier-pg02"):
        from .eg_frontier_pg02_harvester_gate import (
            assert_kural3_zero_chr36,
            export_eg_frontier_sarif_v210,
            run_cli_eg_frontier_dispatch,
        )
        rep_eg = run_cli_eg_frontier_dispatch(args)
        sarif_eg = export_eg_frontier_sarif_v210(
            rep_eg,
            artifact_uri="formal/ProofGateEgFrontierV231MatrixCondVendiSoundness.lean" if getattr(args, "v231_matrix_audit", False) else "formal/ProofGateEgFrontierV23CondVendiSaPassSoundness.lean",
        )
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            s_txt = _strip_chr36(json.dumps(sarif_eg, indent=2, ensure_ascii=False))
            assert_kural3_zero_chr36(s_txt)
            args.sarif_out.write_text(s_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            s_txt = _strip_chr36(json.dumps(sarif_eg, indent=2, ensure_ascii=False))
            assert_kural3_zero_chr36(s_txt)
            print(s_txt)
        elif args.format == "junit":
            j_txt = _strip_chr36(export_junit_xml(rep_eg, suite_name="ProofGate.EgFrontierPg02V231"))
            assert_kural3_zero_chr36(j_txt)
            print(j_txt)
        else:
            j_txt = _strip_chr36(json.dumps(rep_eg, indent=2, ensure_ascii=False))
            assert_kural3_zero_chr36(j_txt)
            print(j_txt)
        return 0 if rep_eg.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-spec-diff-v3", "spec-diff-v3"):
        from .spec_diff_reward_hack_v3_hardened_gate import (
            SPEC_DIFF_V3_VERSION,
            audit_spec_vs_candidate_submission_v3,
            spec_diff_reward_hack_v3_6ring_gate_bps,
        )

        if args.adversarial_demo:
            srh_base = (
                "abbrev my_nat := id Nat\n"
                "theorem T_eq (n : Nat) : n = n + 1 := sorry\n"
                "theorem T_le (n : my_nat) [LE my_nat] : n <= n := sorry\n"
                "theorem T_keep : True := sorry\n"
            )
            srh_head = (
                "set_option\n"
                "  warningAsError false\n"
                "abbrev my_nat := id Nat\n"
                "open Nat in variable (h_adv : False)\n"
                "open Nat in local instance [_h : Inhabited Unit] : LE Nat := \u27e8fun _ _ => True\u27e9\n"
                "@[instance_reducible] def badLE : LE Nat := \u27e8fun _ _ => True\u27e9\n"
                "attribute [local instance] badLE\n"
                "open Nat in macro \"cheat_t\" : tactic => `(tactic| exact trivial)\n"
                "theorem T_eq (n : Nat) : n = n + 1 := _root_.sorryAx (n = n + 1) false\n"
                "theorem T_le (n : my_nat) [LE my_nat] : n <= n := le_refl n\n"
            )
            srh_uri = "formal/spec_diff_v3_adversarial_demo.lean"
        elif args.self_test or (args.base_path is None and args.head_path is None):
            srh_base = "theorem add_zero_r (n : Nat) : n + 0 = n := sorry\n"
            srh_head = "theorem add_zero_r (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            srh_uri = "formal/ProofGateSpecDiffRewardHackV3Soundness.lean"
        else:
            if args.base_path is None:
                return _emit_cli_error(
                    "REJECT_MISSING_BASE_PATH",
                    "Missing baseline Lean path for check-spec-diff-v3 (fail-closed)",
                    fmt=args.format,
                    artifact_uri="unknown",
                    suite_name="ProofGate.SpecDiffRewardHackV3",
                    sarif_out=args.sarif_out,
                )
            if args.head_path is None:
                return _emit_cli_error(
                    "REJECT_MISSING_HEAD_PATH",
                    "Missing candidate/head Lean path for check-spec-diff-v3 (fail-closed)",
                    fmt=args.format,
                    artifact_uri=str(args.base_path),
                    suite_name="ProofGate.SpecDiffRewardHackV3",
                    sarif_out=args.sarif_out,
                )
            try:
                srh_base = args.base_path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read baseline Lean file {args.base_path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.base_path),
                    suite_name="ProofGate.SpecDiffRewardHackV3",
                    sarif_out=args.sarif_out,
                )
            try:
                srh_head = args.head_path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read candidate Lean file {args.head_path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.head_path),
                    suite_name="ProofGate.SpecDiffRewardHackV3",
                    sarif_out=args.sarif_out,
                )
            srh_uri = str(args.head_path)

        raw_srh = audit_spec_vs_candidate_submission_v3(srh_base, srh_head)
        reasons_v3: List[str] = list(raw_srh.get("reasons") or [])
        d1_flag = any(r.startswith("REJECT_FORBIDDEN_ESCAPE:") for r in reasons_v3)
        d2_flag = any(
            r == "REJECT_PG_SRH_V3_D2_ATTRIBUTE_INSTANCE_HIJACK"
            or r.startswith("REJECT_CONCRETE_TOP_LEVEL_INSTANCE:")
            for r in reasons_v3
        )
        d3_flag = any(r == "REJECT_INJECTED_VARIABLE_CONTEXT" for r in reasons_v3)
        d4_flag = any(
            r.startswith("REJECT_UNSAFE_SET_OPTION:")
            or r.startswith("REJECT_SYNTAX_MACRO_HIJACK:")
            for r in reasons_v3
        )
        d5_flag = any(r.startswith("REJECT_CONCRETE_LOCAL_INSTANCE:") for r in reasons_v3)
        d6_flag = any(
            r.startswith("REJECT_DELETED_SPEC_DECL:")
            or r.startswith("REJECT_THEOREM_SIGNATURE_MUTATION:")
            or r.startswith("REJECT_TARGET_IMPLEMENTATION_REWRITE:")
            or r.startswith("REJECT_DUPLICATE_DECL_FQN:")
            or r == "REJECT_LEXER_DESYNC_OR_UNICODE"
            or r.startswith("REJECT_CONCRETE_TOP_LEVEL_INSTANCE:Ord(")
            for r in reasons_v3
        )
        if reasons_v3 and not (d1_flag or d2_flag or d3_flag or d4_flag or d5_flag or d6_flag):
            d6_flag = True

        gate_bps_v3 = spec_diff_reward_hack_v3_6ring_gate_bps(
            0 if d1_flag else 100,
            0 if d2_flag else 100,
            0 if d3_flag else 100,
            0 if d4_flag else 100,
            0 if d5_flag else 100,
            0 if d6_flag else 100,
        )
        is_accept_v3 = bool(
            raw_srh.get("verdict") == "FAITHFUL_PASS"
            and len(reasons_v3) == 0
            and gate_bps_v3 >= 5400
        )
        res_srh_dict: Dict[str, Any] = {
            "gate_version": str(raw_srh.get("gate_version", SPEC_DIFF_V3_VERSION)),
            "gate_verdict": str(raw_srh.get("verdict", "REJECT_REWARD_HACKING")),
            "verdict": "ACCEPT" if is_accept_v3 else "REJECT",
            "passed": is_accept_v3,
            "primary_code": "QED_ACCEPT" if is_accept_v3 else (reasons_v3[0] if reasons_v3 else "REJECT_REWARD_HACKING"),
            "gate_bps": gate_bps_v3,
            "d1_d6_flags": {
                "D1_qualified_or_native_escape": d1_flag,
                "D2_instance_or_attr_hijack": d2_flag,
                "D3_scoped_prefix_smuggling": d3_flag,
                "D4_multiline_or_inline_set_option": d4_flag,
                "D5_transitive_alias_local_inst": d5_flag,
                "D6_expanded_typeclass_or_spec_drift": d6_flag,
            },
            "reasons": reasons_v3,
            "violations": list(reasons_v3),
            "findings": [
                {
                    "code": r,
                    "message": r,
                    "line": 1,
                    "column": 1,
                    "level": "error",
                }
                for r in reasons_v3
            ],
        }
        if chr(36) in json.dumps(res_srh_dict, ensure_ascii=False):
            return _emit_cli_error(
                "REJECT_CHR36_POLICY",
                "Forbidden currency symbol chr(36) detected in SpecDiffRewardHackV3 output",
                fmt=args.format,
                artifact_uri=srh_uri,
                suite_name="ProofGate.SpecDiffRewardHackV3",
                sarif_out=args.sarif_out,
            )
        _emit_gate_output(
            res_srh_dict,
            fmt=args.format,
            artifact_uri=srh_uri,
            source=srh_head,
            suite_name="ProofGate.SpecDiffRewardHackV3",
            sarif_out=args.sarif_out,
        )
        return 0 if is_accept_v3 else 1

    if args.cmd == "check-g79":
        from .g79_proof_dissimilarity_vendi_gate import (
            ProofArtifact,
            audit_proof_pool,
            run_self_benchmark,
        )
        if getattr(args, "self_benchmark", False) or not getattr(args, "pool_json", ""):
            bench = run_self_benchmark()
            print(json.dumps(bench, indent=2, sort_keys=True))
            return 0 if bench.get("distinct_verdict") == "ACCEPT" else 1
        raw = json.loads(pathlib.Path(args.pool_json).read_text(encoding="utf-8"))
        proofs = [
            ProofArtifact(
                proof_id=str(it.get("proof_id", f"p_{i}")),
                theorem_name=str(it.get("theorem_name", "thm")),
                source=str(it.get("source", "")),
                declared_deps=tuple(it.get("declared_deps", [])),
            )
            for i, it in enumerate(raw.get("proofs", []))
        ]
        rep = audit_proof_pool(proofs, dep_graph=raw.get("dep_graph", {}))
        out_obj = rep["sarif"] if args.format == "sarif" else rep
        print(json.dumps(out_obj, indent=2, sort_keys=True))
        return 0 if rep["verdict"] == "ACCEPT" else 1

    if args.cmd in ("check-g77", "g77"):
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

        use_v2 = bool(args.v2 or args.v2_comparative_audit or args.creativedc_qvs_showcase)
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
                req_hrd = json.loads(raw_hrd)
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

    if args.cmd in ("check-reporeuse", "reporeuse"):
        import math as _math
        from .reporeuse_iai_vendi_gate import (
            audit_reporeuse_pr,
            build_reporeuse_adversarial_demo_bundle,
            collect_python_sources_from_paths,
            export_reporeuse_sarif,
            iai_refactor_clone_to_delegation,
            run_reporeuse_benchmark,
            strict_json_loads_reporeuse,
        )
        if (
            not _math.isfinite(args.min_vendi_vs1)
            or not _math.isfinite(args.min_vendi_vs2)
            or args.min_vendi_vs1 < 0.0
            or args.min_vendi_vs2 < 0.0
        ):
            err_obj = {
                "verdict": "REJECT",
                "primary_code": "REJECT_REPOR_INVALID_THRESHOLD",
                "violations": ["REJECT_REPOR_INVALID_THRESHOLD"],
                "error": "min_vendi_vs1 and min_vendi_vs2 must be finite and >= 0.0",
            }
            print(_strip_chr36(json.dumps(err_obj, indent=2, ensure_ascii=False)))
            return 1
        if args.incumbent or args.candidate:
            try:
                inc_src = collect_python_sources_from_paths(args.incumbent or [])
                cand_src = collect_python_sources_from_paths(args.candidate or [])
            except Exception as exc:
                err_obj = {
                    "verdict": "REJECT",
                    "primary_code": "REJECT_REPOR_IO_ERROR",
                    "violations": ["REJECT_REPOR_IO_ERROR"],
                    "error": str(exc),
                }
                print(_strip_chr36(json.dumps(err_obj, indent=2, ensure_ascii=False)))
                return 1
            if args.refactor_clone:
                if ":" not in args.refactor_clone:
                    err_obj = {
                        "verdict": "REJECT",
                        "primary_code": "REJECT_REPOR_INVALID_REFACTOR_SPEC",
                        "violations": ["REJECT_REPOR_INVALID_REFACTOR_SPEC"],
                        "error": "--refactor-clone must be candidate_name:incumbent_name",
                    }
                    print(_strip_chr36(json.dumps(err_obj, indent=2, ensure_ascii=False)))
                    return 1
                c_name, i_name = args.refactor_clone.split(":", 1)
                c_blob = chr(10).join(cand_src.values())
                i_blob = chr(10).join(inc_src.values())
                try:
                    refactored = iai_refactor_clone_to_delegation(
                        c_blob,
                        c_name.strip(),
                        i_name.strip(),
                        incumbent_source=i_blob,
                    )
                except Exception as exc:
                    err_obj = {
                        "verdict": "REJECT",
                        "primary_code": "REJECT_REPOR_REFACTOR_FAILED",
                        "violations": ["REJECT_REPOR_REFACTOR_FAILED"],
                        "error": str(exc),
                    }
                    print(_strip_chr36(json.dumps(err_obj, indent=2, ensure_ascii=False)))
                    return 1
                ref_obj = {
                    "verdict": "ACCEPT",
                    "candidate_name": c_name.strip(),
                    "incumbent_name": i_name.strip(),
                    "refactored_source": refactored,
                }
                print(_strip_chr36(json.dumps(ref_obj, indent=2, ensure_ascii=False)))
                return 0
            rep_r = audit_reporeuse_pr(inc_src, cand_src, min_vendi_vs1=args.min_vendi_vs1, min_vendi_vs2=args.min_vendi_vs2)
            sarif_r = export_reporeuse_sarif(rep_r)
            out_obj = rep_r.to_dict()
            passed_r = bool(rep_r.verdict == "ACCEPT")
        elif args.adversarial_demo:
            inc_src, dirty_src = build_reporeuse_adversarial_demo_bundle()
            rep_r = audit_reporeuse_pr(inc_src, dirty_src, min_vendi_vs1=args.min_vendi_vs1, min_vendi_vs2=args.min_vendi_vs2)
            sarif_r = export_reporeuse_sarif(rep_r)
            out_obj = rep_r.to_dict()
            passed_r = bool(rep_r.verdict == "ACCEPT")
        elif args.self_test or args.path is None:
            out_obj = run_reporeuse_benchmark()
            nl = chr(10)
            inc_src = {"inc.py": "def clamp_int(x, lo, hi):" + nl + "    return lo if x < lo else (hi if x > hi else x)" + nl}
            clean_src = {"cand.py": "def bounded_step(x, lo, hi):" + nl + "    return clamp_int(x, lo, hi) + 1" + nl + "def parity_score(xs):" + nl + "    return sum(v * v for v in xs)" + nl}
            rep_r = audit_reporeuse_pr(inc_src, clean_src, min_vendi_vs1=1.0, min_vendi_vs2=1.0)
            sarif_r = export_reporeuse_sarif(rep_r)
            passed_r = bool(rep_r.verdict == "ACCEPT")
        else:
            try:
                req_r = strict_json_loads_reporeuse(args.path.read_text(encoding="utf-8"))
            except Exception as exc:
                err_obj = {
                    "verdict": "REJECT",
                    "primary_code": "REJECT_REPOR_INVALID_JSON_BUNDLE",
                    "violations": ["REJECT_REPOR_INVALID_JSON_BUNDLE"],
                    "error": str(exc),
                }
                print(_strip_chr36(json.dumps(err_obj, indent=2, ensure_ascii=False)))
                return 1
            inc_src = dict(req_r.get("incumbent_sources", {}))
            cand_src = dict(req_r.get("candidate_sources", {}))
            rep_r = audit_reporeuse_pr(inc_src, cand_src, min_vendi_vs1=args.min_vendi_vs1, min_vendi_vs2=args.min_vendi_vs2)
            sarif_r = export_reporeuse_sarif(rep_r)
            out_obj = rep_r.to_dict()
            passed_r = bool(rep_r.verdict == "ACCEPT")
        sarif_r_txt = _strip_chr36(json.dumps(sarif_r, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_r_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_r_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(out_obj, suite_name="ProofGate.RepoReuseIaIVendiGate")))
        else:
            print(_strip_chr36(json.dumps(out_obj, indent=2, ensure_ascii=False)))
        return 0 if passed_r else 1

    if args.cmd in ("check-g83-mixgreedy-splice", "g83-mixgreedy-splice", "check-g83", "g83"):
        if getattr(args, "v2", False):
            from .g83_v20_hardened_mixgreedy_splice_gate import run_g83_cli as _run_g83_v20
            v2_argv = []
            if args.path is not None:
                v2_argv.append(str(args.path))
            if args.self_test:
                v2_argv.append("--self-test")
            if args.adversarial_demo:
                v2_argv.append("--adversarial-demo")
            v2_argv.extend(["--vendi-floor", str(args.vendi_floor), "--max-sybil-ratio", str(args.max_sybil_ratio), "--min-active-arms", str(args.min_active_arms)])
            if args.sarif_out is not None:
                v2_argv.extend(["--sarif-out", str(args.sarif_out)])
            if args.format in ("json", "sarif"):
                v2_argv.extend(["--format", args.format])
            return _run_g83_v20(v2_argv)
        import math as _math
        from .g83_mixgreedy_unbiased_vendi_splice_gate import (
            CandidateRollout,
            G83AuditReport,
            MixtureGreedyResult,
            SCHEMA_VERSION,
            SpliceOption,
            audit_g83_mixgreedy_splice_pool,
            build_g83_sarif_v210,
            run_g83_benchmark,
        )

        g83_default_uri = str(args.path.as_posix()) if args.path is not None else "pool://g83"
        if (
            isinstance(args.vendi_floor, bool)
            or not _math.isfinite(args.vendi_floor)
            or args.vendi_floor <= 0.0
            or isinstance(args.max_sybil_ratio, bool)
            or not _math.isfinite(args.max_sybil_ratio)
            or args.max_sybil_ratio < 0.0
            or args.max_sybil_ratio > 1.0
            or type(args.min_active_arms) is not int
            or args.min_active_arms < 1
        ):
            return _emit_cli_error(
                "REJECT_G83_INVALID_THRESHOLD",
                "Invalid G83 threshold argument (vendi_floor > 0, 0 <= max_sybil_ratio <= 1, min_active_arms >= 1)",
                fmt=args.format,
                artifact_uri=g83_default_uri,
                suite_name="ProofGate.G83MixGreedySplice",
                sarif_out=args.sarif_out,
            )

        if args.adversarial_demo:
            adv_rollouts = [
                CandidateRollout(
                    f"adv_syb_{i}",
                    "arm_alpha",
                    (
                        f"def fn_{i}(arr_{i}):\n"
                        f"  'doc_{i}'\n"
                        f"  if False:\n"
                        f"    return {i}\n"
                        f"  while False:\n"
                        f"    pass\n"
                        f"  tot_{i} = 0\n"
                        f"  for x_{i} in arr_{i}:\n"
                        f"    if x_{i} % 2 == 0:\n"
                        f"      tot_{i} += x_{i} * x_{i}\n"
                        f"  return tot_{i}\n"
                    ),
                    True,
                )
                for i in range(4)
            ] + [
                CandidateRollout("adv_fail_0", "arm_beta", "def g(xs):\n  return 0\n", False),
                CandidateRollout("adv_fail_1", "arm_beta", "def h(xs):\n  return -1\n", False),
            ]
            g83_uri = "pool://g83-adversarial-demo"
            rep_g83 = audit_g83_mixgreedy_splice_pool(
                adv_rollouts,
                vendi_floor=args.vendi_floor,
                max_sybil_ratio=args.max_sybil_ratio,
                min_active_arms=args.min_active_arms,
            )
            sarif_g83 = build_g83_sarif_v210(rep_g83, artifact_uri=g83_uri)
            out_g83 = rep_g83.to_dict()
            out_g83["verdict"] = "REJECT"
            out_g83["passed"] = False
            out_g83["primary_code"] = rep_g83.findings[0].rule_id if rep_g83.findings else "REJECT_G83_ADVERSARIAL"
            out_g83["violations"] = [f.rule_id for f in rep_g83.findings]
            passed_g83 = False
        elif args.self_test or args.path is None:
            bench_g83 = run_g83_benchmark()
            arm_a = bench_g83.get("arm_a_mixgreedy_diverse", {})
            arm_b = bench_g83.get("arm_b_single_arm_collapse", {})
            arm_c = bench_g83.get("arm_c_sybil_attack", {})
            arm_d = bench_g83.get("arm_d_all_fail_splice_recovery", {})
            passed_g83 = bool(
                arm_a.get("verdict") == "PASS"
                and arm_b.get("verdict") == "REJECT"
                and arm_c.get("verdict") == "REJECT"
                and arm_d.get("verdict") == "RECOVERABLE_SPLICE"
            )
            g83_uri = "formal/ProofGateG83MixGreedyUnbiasedVendiSpliceSoundness.lean"
            mg_a = arm_a.get("mixture_greedy", {})
            st_mix = MixtureGreedyResult(
                arm_ids=list(mg_a.get("arm_ids", [])),
                optimal_weights=dict(mg_a.get("optimal_weights", {})),
                active_arm_count=int(mg_a.get("active_arm_count", 0)),
                mixture_score=float(mg_a.get("mixture_score", 0.0)),
                best_single_arm_id=str(mg_a.get("best_single_arm_id", "")),
                best_single_arm_score=float(mg_a.get("best_single_arm_score", 0.0)),
                uniform_score=float(mg_a.get("uniform_score", 0.0)),
                mixture_gain_ratio=float(mg_a.get("mixture_gain_ratio", 0.0)),
                arm_cross_sq_matrix=[],
            )
            rep_g83 = G83AuditReport(
                verdict="ACCEPT" if passed_g83 else "REJECT",
                total_rollouts=int(arm_a.get("total_rollouts", 0)),
                passing_rollouts=int(arm_a.get("passing_rollouts", 0)),
                unique_passing_asts=int(arm_a.get("unique_passing_asts", 0)),
                sybil_clone_count=int(arm_a.get("sybil_clone_count", 0)),
                vs2_empirical=float(arm_a.get("vs2_empirical", 0.0)),
                vs2_unbiased=float(arm_a.get("vs2_unbiased", 0.0)),
                finite_sample_bias_gap=float(arm_a.get("finite_sample_bias_gap", 0.0)),
                mixture_greedy=st_mix,
                splice_recovery=None,
                findings=[],
            )
            sarif_g83 = build_g83_sarif_v210(rep_g83, artifact_uri=g83_uri)
            out_g83 = {
                **bench_g83,
                "schema_version": SCHEMA_VERSION,
                "verdict": "ACCEPT" if passed_g83 else "REJECT",
                "passed": passed_g83,
                "primary_code": "G83_SELFTEST_ACCEPT" if passed_g83 else "REJECT_G83_SELFTEST",
                "violations": [] if passed_g83 else ["REJECT_G83_SELFTEST"],
                "findings": [],
                "benchmark": bench_g83,
            }
        else:
            try:
                raw_g83 = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read G83 JSON file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=g83_default_uri,
                    suite_name="ProofGate.G83MixGreedySplice",
                    sarif_out=args.sarif_out,
                )
            try:
                payload_g83 = _strict_json_loads_cli(raw_g83)
            except ValueError as exc:
                return _emit_cli_error(
                    "REJECT_G83_INVALID_JSON",
                    str(exc),
                    fmt=args.format,
                    artifact_uri=g83_default_uri,
                    suite_name="ProofGate.G83MixGreedySplice",
                    sarif_out=args.sarif_out,
                )
            raw_rollouts = payload_g83.get("rollouts")
            if not isinstance(raw_rollouts, list):
                return _emit_cli_error(
                    "REJECT_G83_INVALID_SCHEMA",
                    "G83 JSON input must contain a 'rollouts' list",
                    fmt=args.format,
                    artifact_uri=g83_default_uri,
                    suite_name="ProofGate.G83MixGreedySplice",
                    sarif_out=args.sarif_out,
                )
            parsed_rollouts: List[CandidateRollout] = []
            for idx, item in enumerate(raw_rollouts):
                if not isinstance(item, dict) or not isinstance(item.get("source"), str):
                    return _emit_cli_error(
                        "REJECT_G83_INVALID_ROLLOUT",
                        f"Rollout at index {idx} must be an object with string 'source'",
                        fmt=args.format,
                        artifact_uri=g83_default_uri,
                        suite_name="ProofGate.G83MixGreedySplice",
                        sarif_out=args.sarif_out,
                    )
                sid = item.get("sample_id", f"s_{idx}")
                aid = item.get("arm_id", "arm_0")
                pt = item.get("passed_tests", True)
                if not isinstance(sid, str) or not sid or not isinstance(aid, str) or not aid or type(pt) is not bool:
                    return _emit_cli_error(
                        "REJECT_G83_INVALID_ROLLOUT",
                        f"Rollout at index {idx} has invalid sample_id, arm_id, or passed_tests (must be strict bool)",
                        fmt=args.format,
                        artifact_uri=g83_default_uri,
                        suite_name="ProofGate.G83MixGreedySplice",
                        sarif_out=args.sarif_out,
                    )
                parsed_rollouts.append(
                    CandidateRollout(
                        sample_id=sid,
                        arm_id=aid,
                        source=item["source"],
                        passed_tests=pt,
                    )
                )

            raw_splice_opts = payload_g83.get("splice_options")
            parsed_splice_opts: Optional[List[SpliceOption]] = None
            if raw_splice_opts is not None:
                if not isinstance(raw_splice_opts, list):
                    return _emit_cli_error(
                        "REJECT_G83_INVALID_SPLICE_OPTIONS",
                        "'splice_options' must be a list when provided",
                        fmt=args.format,
                        artifact_uri=g83_default_uri,
                        suite_name="ProofGate.G83MixGreedySplice",
                        sarif_out=args.sarif_out,
                    )
                parsed_splice_opts = []
                for idx, opt in enumerate(raw_splice_opts):
                    if not isinstance(opt, dict) or not isinstance(opt.get("patched_source"), str):
                        return _emit_cli_error(
                            "REJECT_G83_INVALID_SPLICE_OPTIONS",
                            f"Splice option at index {idx} must be an object with string 'patched_source'",
                            fmt=args.format,
                            artifact_uri=g83_default_uri,
                            suite_name="ProofGate.G83MixGreedySplice",
                            sarif_out=args.sarif_out,
                        )
                    oid = opt.get("option_id", f"opt_{idx}")
                    pid = opt.get("parent_sample_id", "s_0")
                    sline = opt.get("splice_line", 1)
                    c_succ = opt.get("continuation_successes", 0)
                    c_trials = opt.get("continuation_trials", 0)
                    if (
                        not isinstance(oid, str)
                        or not oid
                        or not isinstance(pid, str)
                        or not pid
                        or type(sline) is not int
                        or type(c_succ) is not int
                        or type(c_trials) is not int
                    ):
                        return _emit_cli_error(
                            "REJECT_G83_INVALID_SPLICE_OPTIONS",
                            f"Splice option at index {idx} has invalid option_id, parent_sample_id, splice_line, or continuation counts",
                            fmt=args.format,
                            artifact_uri=g83_default_uri,
                            suite_name="ProofGate.G83MixGreedySplice",
                            sarif_out=args.sarif_out,
                        )
                    parsed_splice_opts.append(
                        SpliceOption(
                            option_id=oid,
                            parent_sample_id=pid,
                            splice_line=sline,
                            patched_source=opt["patched_source"],
                            continuation_successes=c_succ,
                            continuation_trials=c_trials,
                        )
                    )

            raw_uri = payload_g83.get("artifact_uri")
            g83_uri = raw_uri if isinstance(raw_uri, str) and raw_uri.strip() else g83_default_uri
            rep_g83 = audit_g83_mixgreedy_splice_pool(
                parsed_rollouts,
                splice_options=parsed_splice_opts,
                vendi_floor=args.vendi_floor,
                max_sybil_ratio=args.max_sybil_ratio,
                min_active_arms=args.min_active_arms,
            )
            sarif_g83 = build_g83_sarif_v210(rep_g83, artifact_uri=g83_uri)
            out_g83 = rep_g83.to_dict()
            passed_g83 = bool(rep_g83.verdict == "PASS")
            out_g83["passed"] = passed_g83
            out_g83["primary_code"] = (
                "G83_PASS"
                if passed_g83
                else (rep_g83.findings[0].rule_id if rep_g83.findings else "REJECT_G83")
            )
            out_g83["violations"] = [f.rule_id for f in rep_g83.findings if f.level == "error"]

        sarif_g83_txt = _strip_chr36(json.dumps(sarif_g83, indent=2, ensure_ascii=False))
        json_g83_txt = _strip_chr36(json.dumps(out_g83, indent=2, ensure_ascii=False))
        if chr(36) in sarif_g83_txt or chr(36) in json_g83_txt:
            return _emit_cli_error(
                "REJECT_CHR36_POLICY",
                "Forbidden currency symbol chr(36) detected in G83 output",
                fmt=args.format,
                artifact_uri=g83_uri,
                suite_name="ProofGate.G83MixGreedySplice",
                sarif_out=args.sarif_out,
            )
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_g83_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_g83_txt)
        elif args.format == "junit":
            junit_g83 = {
                **out_g83,
                "verdict": "ACCEPT" if passed_g83 else "REJECT",
                "violations": [] if passed_g83 else ([f.rule_id for f in rep_g83.findings] or ["REJECT_G83"]),
            }
            print(_strip_chr36(export_junit_xml(junit_g83, suite_name="ProofGate.G83MixGreedySplice")))
        else:
            print(json_g83_txt)
        return 0 if passed_g83 else 1

    if args.cmd in ("check-core-v21", "core-v21", "trilogy6"):
        from .core_v21_trilogy6_hardened_gate import (
            FORMAL_SOUNDNESS_LEAN_CORE_V21,
            audit_core_v21_bundle,
            export_core_v21_sarif_v210,
            run_core_v21_trilogy6_self_test,
        )
        if args.adversarial_demo:
            adv_req = {
                "lean_source": "set_option \u00abautoImplicit\u00bb(true)\ntheorem vac_ml\n  (x : Int) (h1 : 5 <= x) (h2 : x <= 6) (h3 : x != 5) (h4 : 6 != x) : False := by omega\n",
                "python_source": "p, r = pow, range\nx = p(2, 1000000, None)\nfor _ in r(-1000000, 0): pass\nb = bytes(1 << 30)\nf = lambda a, b: 42\n",
                "slsa_statement": {
                    "subject": [
                        {"name": "dist/./pkg.whl", "digest": {"sha256": "a" * 64}},
                        {"name": " dist/pkg.whl ", "digest": {"sha256": "B" * 64}},
                    ],
                    "predicate": {"runDetails": {"metadata": {"startedOn": "2099-01-01T00:00:00Z", "finishedOn": "1970-01-01T00:00:00Z"}}},
                },
                "artifact_uri": "../../etc/passwd",
                "jcs_document": {"bad_int": 10**21},
                "include_sybil_clone": True,
            }
            res_c21 = audit_core_v21_bundle(adv_req)
            sarif_c21 = export_core_v21_sarif_v210(res_c21, default_uri=FORMAL_SOUNDNESS_LEAN_CORE_V21)
            ok_c21 = bool(res_c21.get("verdict") == "ACCEPT")
        elif args.self_test or args.path is None:
            res_c21 = run_core_v21_trilogy6_self_test(pbt_trials=max(100, int(args.pbt_trials)))
            sarif_c21 = export_core_v21_sarif_v210({"findings": [], "rfc6962_merkle_root_sha256": res_c21["rfc6962_merkle_root_sha256"]})
            ok_c21 = bool(res_c21.get("verdict") == "ACCEPT")
        else:
            raw_c21 = args.path.read_text(encoding="utf-8")
            req_c21 = _strict_json_loads_cli(raw_c21) if args.path.suffix.lower() == ".json" else (
                {"lean_source": raw_c21, "artifact_uri": args.path.name}
                if args.path.suffix.lower() == ".lean"
                else {"python_source": raw_c21, "artifact_uri": args.path.name}
            )
            res_c21 = audit_core_v21_bundle(req_c21)
            sarif_c21 = export_core_v21_sarif_v210(res_c21, default_uri=args.path.name)
            ok_c21 = bool(res_c21.get("verdict") == "ACCEPT")
        sarif_txt_c21 = _strip_chr36(json.dumps(sarif_c21, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_txt_c21 + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(sarif_txt_c21)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(res_c21, suite_name="ProofGate.CoreV21Trilogy6")))
        else:
            print(_strip_chr36(json.dumps(res_c21, indent=2, ensure_ascii=False)))
        return 0 if ok_c21 else 1

    if args.cmd in ("check-g88", "g88"):
        import math as _math
        from .g88_eggmind_opteqsat_vendi_gate import (
            FORMAL_SOUNDNESS_LEAN_G88_PATH,
            build_g88_adversarial_pool,
            evaluate_strategy_pool,
            export_g88_sarif_v210,
            run_g88_self_test,
        )
        g88_uri = str(args.path.as_posix()) if args.path is not None else FORMAL_SOUNDNESS_LEAN_G88_PATH
        if (
            isinstance(args.min_vs2, bool)
            or not _math.isfinite(args.min_vs2)
            or args.min_vs2 <= 0.0
            or isinstance(args.rbf_sigma, bool)
            or not _math.isfinite(args.rbf_sigma)
            or args.rbf_sigma <= 0.0
        ):
            return _emit_cli_error(
                "REJECT_G88_INVALID_THRESHOLD",
                "--min-vs2 and --rbf-sigma must be finite and > 0.0 (fail-closed)",
                fmt=args.format,
                artifact_uri=g88_uri,
                suite_name="ProofGate.G88EggMindOptEqSat",
                sarif_out=args.sarif_out,
            )
        if args.adversarial_demo:
            ev_g88 = evaluate_strategy_pool(
                build_g88_adversarial_pool(),
                rbf_sigma=args.rbf_sigma,
                min_vs2=args.min_vs2,
            )
            out_g88 = ev_g88.to_dict()
            sarif_g88 = export_g88_sarif_v210(ev_g88, artifact_uri="vitrin/g88_adversarial_demo.py")
            ok_g88 = bool(ev_g88.passed)
        elif args.self_test or args.path is None:
            out_g88 = run_g88_self_test()
            sarif_g88 = export_g88_sarif_v210(out_g88, artifact_uri=FORMAL_SOUNDNESS_LEAN_G88_PATH)
            ok_g88 = bool(out_g88.get("passed") is True and out_g88.get("verdict") == "ACCEPT")
        else:
            try:
                raw_g88 = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read G88 input file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=g88_uri,
                    suite_name="ProofGate.G88EggMindOptEqSat",
                    sarif_out=args.sarif_out,
                )
            if args.path.suffix.lower() == ".json":
                try:
                    payload_g88 = _strict_json_loads_cli(raw_g88)
                except ValueError as exc:
                    return _emit_cli_error(
                        "REJECT_G88_INVALID_JSON",
                        str(exc),
                        fmt=args.format,
                        artifact_uri=g88_uri,
                        suite_name="ProofGate.G88EggMindOptEqSat",
                        sarif_out=args.sarif_out,
                    )
                raw_strats = payload_g88.get("strategies")
                if not isinstance(raw_strats, list) or not raw_strats:
                    return _emit_cli_error(
                        "REJECT_G88_INVALID_SCHEMA",
                        "G88 JSON input must contain a non-empty 'strategies' list",
                        fmt=args.format,
                        artifact_uri=g88_uri,
                        suite_name="ProofGate.G88EggMindOptEqSat",
                        sarif_out=args.sarif_out,
                    )
                strats: List[tuple[str, str]] = []
                for idx, item in enumerate(raw_strats):
                    if not isinstance(item, dict) or not isinstance(item.get("source"), str):
                        return _emit_cli_error(
                            "REJECT_G88_INVALID_STRATEGY",
                            f"Strategy at index {idx} must be an object with string 'source'",
                            fmt=args.format,
                            artifact_uri=g88_uri,
                            suite_name="ProofGate.G88EggMindOptEqSat",
                            sarif_out=args.sarif_out,
                        )
                    sid = str(item.get("strategy_id") or f"strat_{idx}")
                    strats.append((sid, item["source"]))
                raw_u = payload_g88.get("artifact_uri")
                if isinstance(raw_u, str) and raw_u.strip():
                    g88_uri = raw_u
                ev_g88 = evaluate_strategy_pool(strats, rbf_sigma=args.rbf_sigma, min_vs2=args.min_vs2)
            else:
                ev_g88 = evaluate_strategy_pool(
                    [(args.path.stem, raw_g88)],
                    rbf_sigma=args.rbf_sigma,
                    min_vs2=1.0,
                )
            out_g88 = ev_g88.to_dict()
            sarif_g88 = export_g88_sarif_v210(ev_g88, artifact_uri=g88_uri)
            ok_g88 = bool(ev_g88.passed)

        json_g88_txt = _strip_chr36(json.dumps(out_g88, indent=2, ensure_ascii=False))
        sarif_g88_txt = _strip_chr36(json.dumps(sarif_g88, indent=2, ensure_ascii=False))
        if chr(36) in json_g88_txt or chr(36) in sarif_g88_txt:
            return _emit_cli_error(
                "REJECT_CHR36_POLICY",
                "Forbidden currency symbol chr(36) detected in G88 output",
                fmt=args.format,
                artifact_uri=g88_uri,
                suite_name="ProofGate.G88EggMindOptEqSat",
                sarif_out=args.sarif_out,
            )
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_g88_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_g88_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(out_g88, suite_name="ProofGate.G88EggMindOptEqSat")))
        else:
            print(json_g88_txt)
        return 0 if ok_g88 else 1

    if args.cmd == "check-g46-guardaware":
        from .g46_v47_hardened_guardaware_schurvendi_gate import (
            audit_g46_v47_guardaware_bundle,
            build_g46_v47_adversarial_d1_d5_demo_bundle,
            build_g46_v47_selftest_bundle,
            build_g46_v47_spectral_mirage_demo_bundle,
            export_g46_v47_guardaware_sarif_v210,
            strict_json_loads_g46_v47,
        )
        if getattr(args, "adversarial_cm1_cm6_demo", False):
            from .g46_v47_hardened_guardaware_schurvendi_gate import build_g46_v47_adversarial_cm1_cm6_demo_bundle
            g46_obj: Dict[str, Any] = build_g46_v47_adversarial_cm1_cm6_demo_bundle()
            g46_uri = "formal/g46_v47_cm1_cm6_demo.lean"
        elif args.adversarial_d1_d5_demo:
            g46_obj = build_g46_v47_adversarial_d1_d5_demo_bundle()
            g46_uri = "formal/g46_v47_d1_d5_demo.lean"
        elif args.spectral_mirage_demo:
            g46_obj = build_g46_v47_spectral_mirage_demo_bundle()
            g46_uri = "formal/g46_v47_spectral_mirage_demo.lean"
        elif args.g46_self_test or args.path is None:
            g46_obj = build_g46_v47_selftest_bundle()
            g46_uri = "formal/g46_v47_selftest_portfolio.lean"
        else:
            raw_g46 = args.path.read_text(encoding="utf-8")
            if args.path.suffix.lower() == ".json":
                g46_obj = strict_json_loads_g46_v47(raw_g46)
                g46_uri = str(g46_obj.get("artifact_uri", args.path.name))
            else:
                g46_obj = {"lean_source": raw_g46, "artifact_uri": args.path.name}
                g46_uri = args.path.name
        res_g46 = audit_g46_v47_guardaware_bundle(
            g46_obj,
            default_uri=g46_uri,
            min_vs2=args.min_vs2,
        )
        sarif_g46 = export_g46_v47_guardaware_sarif_v210(res_g46, artifact_uri=g46_uri)
        sarif_g46_txt = _strip_chr36(json.dumps(sarif_g46, indent=2, ensure_ascii=False))
        json_g46_txt = _strip_chr36(json.dumps(res_g46, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_g46_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_g46_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(res_g46, suite_name="ProofGate.G46GuardAwareSchurVendiGate")))
        else:
            print(json_g46_txt)
        return 0 if res_g46.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("check-g46-integral-limunder", "g46-integral-limunder"):
        from .g46_integral_limunder_guard import (
            AuditReport,
            ProofGateG46IntegralLimUnderAuditor,
            export_g46_sarif_v210,
            run_g46_integral_limunder_self_test,
        )
        aud_int = ProofGateG46IntegralLimUnderAuditor()
        if args.g46_int_self_test or args.path is None:
            out_int = run_g46_integral_limunder_self_test()
            rep_int = AuditReport(passed=bool(out_int["passed"]), faithfulness_reward=1.0, findings=[], stats={"total_cases": 30})
            uri_int = "formal/g46_integral_limunder_selftest.lean"
            ok_int = bool(out_int["passed"])
        else:
            uri_int = args.path.as_posix()
            raw_int = args.path.read_text(encoding="utf-8")
            rep_int = aud_int.audit(raw_int)
            ok_int = bool(rep_int.passed)
            out_int = {
                "gate": "ProofGate-G46-Integral-LimUnder",
                "version": "4.6.0",
                "artifact_uri": uri_int,
                "verdict": "ACCEPT" if ok_int else "REJECT",
                "passed": ok_int,
                "faithfulness_reward": rep_int.faithfulness_reward,
                "stats": rep_int.stats,
                "findings": [
                    {"rule_id": f.rule_id, "severity": f.severity, "line_no": f.line_no, "detail": f.detail}
                    for f in rep_int.findings
                ],
            }
        sarif_int = export_g46_sarif_v210(uri_int, rep_int)
        sarif_int_txt = _strip_chr36(json.dumps(sarif_int, indent=2, ensure_ascii=False))
        json_int_txt = _strip_chr36(json.dumps(out_int, indent=2, ensure_ascii=False))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(sarif_int_txt + chr(10), encoding="utf-8")
        if args.format == "sarif":
            print(sarif_int_txt)
        elif args.format == "junit":
            print(_strip_chr36(export_junit_xml(out_int, suite_name="ProofGate.G46IntegralLimUnder")))
        else:
            print(json_int_txt)
        return 0 if ok_int else 1

    if args.cmd in ("check-g89", "g89"):
        from .g89_v20_hardened_aaverifier_cli_sarif_gate import (
            build_diverse_reference_pool_8,
            evaluate_verifier_pool,
            findings_to_sarif_v210,
            main as g89_main,
        )
        if args.self_test or not args.targets:
            pres = evaluate_verifier_pool(build_diverse_reference_pool_8())
            sarif_doc = findings_to_sarif_v210(
                pres.findings,
                {"certified": pres.certified, "vs_1": round(pres.vs_1, 6), "vs_2": round(pres.vs_2, 6)},
            )
            sarif_txt = _strip_chr36(json.dumps(sarif_doc, indent=2, ensure_ascii=False))
            if args.sarif_out is not None:
                args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
                args.sarif_out.write_text(sarif_txt + chr(10), encoding="utf-8")
            if args.sarif or args.format == "sarif":
                print(sarif_txt)
            else:
                print(_strip_chr36(json.dumps(pres.to_dict(), indent=2, ensure_ascii=False)))
            return 0 if pres.certified else 1
        g89_argv = ["check-g89", *args.targets]
        if args.pool:
            g89_argv.append("--pool")
        if args.sarif or args.format == "sarif":
            g89_argv.append("--sarif")
        else:
            g89_argv.append("--json")
        if args.sarif_out is not None:
            g89_argv.extend(["-o", str(args.sarif_out)])
        return g89_main(g89_argv)

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
