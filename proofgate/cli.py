"""CLI entrypoint for ProofGate v1.9 Omni-Gate (Core v1.8 Trilogy-3 Hardened + PG-34 v4.0 Paranoid Gate + Gate 2.6+ Hardened v4 VAS/EMI + Gate 2.7 Collusion/VERNA + Gate 5.6 BitVec/Finset/DUR-Vendi + Gate 5.7 ExprCast/SignAware/Antipodal-Vendi SARIF + EG-Frontier v2.3 SA-Pass/Cond-Vendi/PG-02 Harvester + SpecGuard v2.0.0 Hardened Pre-Execution Conflict Gate)."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
import pathlib
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .agent_eval import evaluate_fleet_runs, export_junit_xml, export_promptfoo_json
from .ast_gate import check_python_source
from .diff_gate import diff_lean_sources
from .lean_gate import check_lean_source
from .muhur_rfc6962 import MerkleTree, canonical_json_bytes
from .sarif_export import export_sarif, findings_from_gate_result
from .slsa_provenance import build_in_toto_slsa_statement, dsse_sign_hmac_sha256, verify_slsa_provenance


def _strict_json_loads_cli(raw_text: str) -> Any:
    """RFC 8259 strict JSON loader rejecting NaN/Infinity and duplicate object keys (PG-CLI-D2)."""

    def _reject_constant(token: str) -> Any:
        raise ValueError(f"Non-standard JSON constant rejected: {token}")

    def _reject_duplicate_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        obj: Dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
            obj[k] = v
        return obj

    return json.loads(
        raw_text,
        parse_constant=_reject_constant,
        object_pairs_hook=_reject_duplicate_keys,
    )


def _emit_cli_error(
    code: str,
    message: str,
    *,
    fmt: str,
    artifact_uri: str,
    suite_name: str,
    sarif_out: Optional[pathlib.Path] = None,
) -> int:
    res_err: Dict[str, Any] = {
        "verdict": "REJECT",
        "primary_code": code,
        "violations": [code],
        "error": message,
        "findings": [{"code": code, "message": message, "line": 1}],
    }
    _emit_gate_output(res_err, fmt=fmt, artifact_uri=artifact_uri, suite_name=suite_name, sarif_out=sarif_out)
    return 1


def _emit_gate_output(
    result_dict: Dict[str, Any],
    *,
    fmt: str,
    artifact_uri: str,
    source: str = "",
    suite_name: str = "ProofGate.OmniGate",
    sarif_out: Optional[pathlib.Path] = None,
) -> None:
    if sarif_out is not None or fmt == "sarif":
        findings = findings_from_gate_result(result_dict, artifact_uri=artifact_uri, source=source)
        sarif_doc = export_sarif(findings)
        if sarif_out is not None:
            sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_out.write_text(json.dumps(sarif_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if fmt == "sarif":
            print(json.dumps(sarif_doc, indent=2, ensure_ascii=False))
            return
    if fmt == "junit":
        print(export_junit_xml(result_dict, suite_name=suite_name))
    else:
        print(json.dumps(result_dict, indent=2, ensure_ascii=False))


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="proofgate", description="ProofGate Omni-Gate Verifier")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_lean = sub.add_parser("check-lean", help="Audit a Lean 4 file")
    p_lean.add_argument("path", type=pathlib.Path)
    p_lean.add_argument("--no-print-axioms", action="store_true")
    p_lean.add_argument("--strict", action="store_true")
    p_lean.add_argument("--auto-implicit-false", action="store_true")
    p_lean.add_argument("--no-vacuity", action="store_true")
    p_lean.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_lean.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_ast = sub.add_parser("check-ast", help="Audit a Python file statically")
    p_ast.add_argument("path", type=pathlib.Path)
    p_ast.add_argument("--max-range-bound", type=int, default=10_000)
    p_ast.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_ast.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_diff = sub.add_parser("diff-lean", help="Compare base and head Lean 4 revisions")
    p_diff.add_argument("base_path", type=pathlib.Path)
    p_diff.add_argument("head_path", type=pathlib.Path)
    p_diff.add_argument("--include-private", action="store_true")
    p_diff.add_argument("--allow-drops", action="store_true")
    p_diff.add_argument("--disallow-renames", action="store_true")
    p_diff.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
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

    p_bhdago = sub.add_parser("synth-bhdago-dag", help="Audit EGraph-BHDAGO AST candidate bundle & emit JSON/SARIF v2.1.0")
    p_bhdago.add_argument("input_json", type=pathlib.Path)
    p_bhdago.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_dagcost = sub.add_parser("synth-dagcost-kbc-sql3vl", help="Transpile Python AST into SSA-DAG + Finite-3VL PG17 SQL + Lean 4 certificate")
    p_dagcost.add_argument("input_path", type=pathlib.Path)
    p_dagcost.add_argument("--null-policy", choices=("FAIL_CLOSED_FLOOR", "STRICT_NULL"), default="FAIL_CLOSED_FLOOR")
    p_dagcost.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_crc = sub.add_parser(
        "check-caliburn-crc",
        help="Audit PR anomaly bundle via CALIBURN PAV-CRC + SRE dual-window burn-rate gate",
    )
    p_crc.add_argument("input_json", type=pathlib.Path)
    p_crc.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_opteq = sub.add_parser(
        "check-opteqsat-isospec",
        help="Audit Lean 4 v11.2 (48-escape), Optimistic-EqSat, IsoSpec/VNS/Gamma-XCC & Causal Conservation bundle",
    )
    p_opteq.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_opteq.add_argument("--self-test", action="store_true", help="Run full 6-pillar ProofGate v1.3.0 verification suite")
    p_opteq.add_argument("--strict", action="store_true", help="Enable strict autoImplicit/#print axioms check on .lean input")
    p_opteq.add_argument("--no-strict", action="store_true", help="Disable strict autoImplicit/#print axioms check on .lean input")
    p_opteq.add_argument("--pbt-trials", type=int, default=2000, help="Number of PBT trials when running verification suite")
    p_opteq.add_argument("--min-vendi-d10", type=int, default=30, help="Minimum 10x Dual-Vendi floor (default 30 => Vendi >= 3.0)")
    p_opteq.add_argument("--label-horizon", type=int, default=0, help="Label horizon bars for causal split purging")
    p_opteq.add_argument("--min-embargo", type=int, default=0, help="Minimum post-test embargo bars")
    p_opteq.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_joint = sub.add_parser(
        "check-leakspec-opteqsat-ci",
        help="Run ProofGate v1.4 + LeakSpec CPCV + Ville Martingale + Dual-Vendi + RFC 6962 + SLSA DSSE joint CI gate",
    )
    p_joint.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_joint.add_argument("--self-test", action="store_true", help="Run canonical clean ProofGate + LeakSpec joint CI verification")
    p_joint.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_vas04 = sub.add_parser(
        "check-leakspec-vas-v04",
        help="Audit streaming Sherman-Morrison Stieltjes-VAS_q + Exact Sun-Wang Closed e-BH + RFC 6962 + SLSA DSSEv1 bundle",
    )
    p_vas04.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_vas04.add_argument("--self-test", action="store_true", help="Run deterministic clean SM-VAS_q + Sun-Wang e-Closure verification")
    p_vas04.add_argument("--contaminated-demo", action="store_true", help="Run deterministic contaminated demo returning exit code 1")
    p_vas04.add_argument("--alpha", type=float, default=0.05, help="Target FDR control level alpha in (0, 1)")
    p_vas04.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_pdist = sub.add_parser(
        "check-proofdist-cache",
        help="Audit HardenedProofCacheV2 (BLG-38607F03 D12/D13) & ProofSpaceAnalyzer distinct-proof@k CI bundle",
    )
    p_pdist.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_pdist.add_argument("--self-test", action="store_true", help="Run canonical D12/D13 cache + distinct-proof@k self-test")
    p_pdist.add_argument("--k", type=int, default=3, help="Target k for distinct-proof@k selection")
    p_pdist.add_argument("--min-dist", type=float, default=0.15, help="Minimum quotient Jaccard distance between selected proofs")
    p_pdist.add_argument("--min-distinct", type=int, default=None, help="Minimum required distinct non-circular proofs (defaults to k)")
    p_pdist.add_argument("--fail-on-circular", action="store_true", help="Reject bundle if any candidate proof is circular")
    p_pdist.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g45 = sub.add_parser(
        "check-g45-autoip",
        help="Audit Lean 4 source or portfolio via Gate 4.5 AutoIP InfDim Finrank + RefMix RW-VS_2 + SARIF v2.1.0",
    )
    p_g45.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g45.add_argument("--self-test", action="store_true", help="Run canonical clean 6-candidate Gate 4.5 portfolio self-test")
    p_g45.add_argument("--junk-mirage-demo", action="store_true", help="Run adversarial junk-diverse mirage demo returning exit code 1")
    p_g45.add_argument("--tau", type=float, default=1.0, help="RefMix RW-VS_2 shrinkage parameter tau >= 1.0")
    p_g45.add_argument("--min-rw-vs2", type=float, default=3.0, help="Minimum reward-aware RW-VS_2 floor for portfolios")
    p_g45.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g46 = sub.add_parser(
        "check-g46-guardaware",
        help="Audit Lean 4 source or portfolio via Gate 4.6 Guard-Aware + Exact Interval + Schur-Safe Vendi VS_2 + SARIF v2.1.0",
    )
    p_g46.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g46.add_argument("--self-test", action="store_true", help="Run canonical clean 5-candidate Gate 4.6 portfolio self-test")
    p_g46.add_argument("--spectral-mirage-demo", action="store_true", help="Run adversarial D1/D2/D4 spectral-mirage demo returning exit code 1")
    p_g46.add_argument("--adversarial-d1-d5-demo", action="store_true", help="Run adversarial G46-V47-D1..D5 demo returning exit code 1")
    p_g46.add_argument("--min-vs2", type=float, default=3.0, help="Minimum Schur-Safe anti-inflationary Vendi VS_2 floor for portfolios")
    p_g46.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g46.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_sg2 = sub.add_parser(
        "check-specguard-v2",
        help="Audit pre-execution specifications, tests & candidate diversity via SpecGuard v2.0.0 Hardened Gate (SARIF v2.1.0)",
    )
    p_sg2.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_sg2.add_argument("--self-test", action="store_true", help="Run canonical clean SpecGuard v2.0.0 bundle self-test")
    p_sg2.add_argument("--adversarial-d1-d6-demo", action="store_true", help="Run adversarial SG-V20-D1..D6 demo returning exit code 1")
    p_sg2.add_argument("--min-vs2", type=float, default=1.25, help="Minimum DivAlgo Vendi VS_2 diversity floor")
    p_sg2.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_sg2.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_dw5 = sub.add_parser(
        "check-driftwatch-v5",
        help="Run Drift-Watch v5.0 Anytime Ville MMD, Credit-Weighted Sun-Wang Closed e-BH & Pure-AST Verifier (SARIF v2.1.0)",
    )
    p_dw5.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional SARIF v2.1.0 output path")
    p_dw5.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g29 = sub.add_parser(
        "check-g29-claimcert",
        help="Audit Lean 4 COC DAG, Swarm Quarantine Redaction, Exposure Predictor & Vendi VS_2/VAS_2 (SARIF v2.1.0)",
    )
    p_g29.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g29.add_argument("--self-test", action="store_true", help="Run canonical clean Gate 2.9 COC + Vendi self-test")
    p_g29.add_argument("--quarantine-demo", action="store_true", help="Run adversarial quarantine redaction demo returning exit code 1")
    p_g29.add_argument("--min-vs2", type=float, default=3.0, help="Minimum canonical Vendi VS_2 floor for AST portfolios")
    p_g29.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g29.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_v114 = sub.add_parser(
        "check-v114-strict-receipt",
        help="Audit Lean 4 source and KENV_V114_JSON receipt via ProofGate v11.4 (V299..V304 + Strict-Receipt + Full-OOD Zero-Dunder Gate)",
    )
    p_v114.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_v114.add_argument("--self-test", action="store_true", help="Run canonical clean ProofGate v11.4 self-test")
    p_v114.add_argument("--adversarial-demo", action="store_true", help="Run adversarial V113-S01/S02/S03 demo returning exit code 1")
    p_v114.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_v114.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_hrd = sub.add_parser(
        "check-harness-rpc-durable",
        help="Audit Inventa-JevRSI-AutoQS multi-agent harness fleet via Dual-Vendi + Behavioral Probes + Zero-Dunder Gate (SARIF v2.1.0)",
    )
    p_hrd.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_hrd.add_argument("--self-test", action="store_true", help="Run full Harness-RPC-Durable v2.0 self-test + PBT suite")
    p_hrd.add_argument("--sybil-demo", action="store_true", help="Run 40-clone dead-store Sybil demo returning exit code 1")
    p_hrd.add_argument("--pbt-trials", type=int, default=2000, help="Number of PBT trials in --self-test mode")
    p_hrd.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_hrd.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_pg34 = sub.add_parser(
        "check-pg34-v3",
        help="Audit Lean 4 .olean cache key, CLI invocation mode, transitive replay closure & statement pins via PG-34 v3 (SARIF v2.1.0)",
    )
    p_pg34.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_pg34.add_argument("--self-test", action="store_true", help="Run 32-case PG-34 v3 hardened self-test suite")
    p_pg34.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_pg34.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_pg34_v4 = sub.add_parser(
        "pg34-v4",
        aliases=["check-pg34-v4"],
        help="Audit Lean 4.35/4.36 paranoid multi-kernel cache key, comparator CLI, nativeEqTrue/decide+native & 5-kernel quorum via PG-34 v4 (SARIF v2.1.0)",
    )
    p_pg34_v4.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_pg34_v4.add_argument("--self-test", action="store_true", help="Run 42-case PG-34 v4 paranoid suite")
    p_pg34_v4.add_argument("--paranoid", action="store_true", help="Enforce 5-kernel paranoid cache key and comparator --paranoid checks")
    p_pg34_v4.add_argument("--no-paranoid", action="store_true", help="Disable paranoid 5-kernel requirement when explicitly requested")
    p_pg34_v4.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_pg34_v4.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g27 = sub.add_parser(
        "check-compass-g27",
        help="Audit Lean 4 source via Gate 2.7 Lean-Compass Pruner, Guarded Junk-Value & Exact Interval SAT Auditor (SARIF v2.1.0)",
    )
    p_g27.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g27.add_argument("--self-test", action="store_true", help="Run canonical clean Gate 2.7 self-test")
    p_g27.add_argument("--target-theorem", action="append", default=None, help="Optional target theorem root(s) for Lean Compass cone extraction")
    p_g27.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g27.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g28 = sub.add_parser(
        "check-compass-g28",
        help="Audit Lean 4 source via Gate 2.8 String-Safe Lexer, Attribute-Aware Lean-Compass, DBM SAT & Scope-Stack De Bruijn Auditor (SARIF v2.1.0)",
    )
    p_g28.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g28.add_argument("--self-test", action="store_true", help="Run canonical clean Gate 2.8 10-decl self-test")
    p_g28.add_argument("--target-theorem", action="append", default=None, help="Optional target theorem root(s) for Lean Compass cone extraction")
    p_g28.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g28.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g27_cv = sub.add_parser(
        "check-g27-collusion-verna",
        help="Audit Cross-Agent Collusion, VERNA QR stability & De Bruijn VS_2/VAS_2 (SARIF v2.1.0)",
    )
    p_g27_cv.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g27_cv.add_argument("--self-test", action="store_true", help="Run canonical clean Gate 2.7 Collusion+VERNA+Vendi self-test")
    p_g27_cv.add_argument("--adversarial-demo", action="store_true", help="Run adversarial collusion+CGS+clone demo returning exit code 1")
    p_g27_cv.add_argument("--min-vs2", type=float, default=3.0, help="Minimum canonical De Bruijn VS_2 floor")
    p_g27_cv.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g27_cv.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g26_vas = sub.add_parser(
        "check-g26-vas",
        help="Audit Lean 4 source or AST portfolio via Gate 2.6+ Hardened v4, 2N Octagon DBM, LOO-VAS_2 & OC-EMI (SARIF v2.1.0)",
    )
    p_g26_vas.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g26_vas.add_argument("--self-test", action="store_true", help="Run canonical clean Gate 2.6+ v4 + BLG-BF595DAC 6-op self-test")
    p_g26_vas.add_argument("--adversarial-demo", action="store_true", help="Run adversarial D1..D6 + Sybil EMI clone demo returning exit code 1")
    p_g26_vas.add_argument("--tau", type=float, default=1.0, help="Shrinkage parameter tau >= 1.0 for Vendi VS_2")
    p_g26_vas.add_argument("--min-vs2", type=float, default=3.0, help="Minimum zero-preserving Vendi VS_2 floor")
    p_g26_vas.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g26_vas.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g56 = sub.add_parser(
        "check-g56",
        help="Audit Lean 4 source or bundle via Gate 5.6 Reciprocal/Cast/CtorIff/BitVec/Finset.max' + DUR-Vendi (SARIF v2.1.0)",
    )
    p_g56.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g56.add_argument("--self-test", action="store_true", help="Run canonical clean Gate 5.6 + BitVec/Finset.max' self-test")
    p_g56.add_argument("--adversarial-demo", action="store_true", help="Run adversarial G56 + BitVec/Finset.max' + DUR collapse demo returning exit code 1")
    p_g56.add_argument("--min-vs2", type=float, default=3.0, help="Minimum zero-preserving Vendi VS_2 floor")
    p_g56.add_argument("--min-dur", type=float, default=0.50, help="Minimum Diversity Utilization Ratio (DUR = VS_2 / N) floor")
    p_g56.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g56.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_g57 = sub.add_parser(
        "check-g57-sarif",
        help="Audit Lean 4 source, bundle, or 13-case benchmark via Gate 5.7 ExprCast/SignAware/Antipodal-Vendi (SARIF v2.1.0)",
    )
    p_g57.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g57.add_argument("--self-test", action="store_true", help="Run canonical clean Gate 5.7 self-test")
    p_g57.add_argument("--benchmark-13", action="store_true", help="Run canonical 13-case Lean 4 benchmark and emit SARIF v2.1.0 report")
    p_g57.add_argument("--adversarial-demo", action="store_true", help="Run adversarial G57 + antipodal Sybil demo returning exit code 1")
    p_g57.add_argument("--min-vs2", type=float, default=3.0, help="Minimum zero-preserving Vendi VS_2 floor")
    p_g57.add_argument("--min-dur", type=float, default=0.50, help="Minimum Diversity Utilization Ratio (DUR = VS_2 / N) floor")
    p_g57.add_argument("--min-eff-disorder", type=float, default=0.40, help="Minimum antipodal-resistant effective disorder floor")
    p_g57.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional OASIS SARIF v2.1.0 output file path")
    p_g57.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_eg_pg02 = sub.add_parser(
        "check-eg-frontier-pg02",
        help="Run EG-Frontier v2.3, SHADOWBENCH SA-Pass, Schur-PSD Conditional-Vendi & Universe-Polymorphic PG-02 Harvester (KURAL-3 SARIF v2.1.0)",
    )
    p_eg_pg02.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_eg_pg02.add_argument("--self-test", action="store_true", help="Run full EG-Frontier v2.3 + U1..U7 + SA-Pass + Cond-Vendi + PBT self-test")
    p_eg_pg02.add_argument("--sybil-demo", action="store_true", help="Run 18-domain Sybil clone mirage demo returning exit code 1")
    p_eg_pg02.add_argument("--pbt-trials", type=int, default=2000, help="Number of PBT supermodularity trials")
    p_eg_pg02.add_argument("--harvest-dir", type=pathlib.Path, default=None, help="Directory of proofgate_is_pg_02_*.jsonl slices to harvest")
    p_eg_pg02.add_argument("--out-jsonl", type=pathlib.Path, default=None, help="Output path for canonical harvested JSONL")
    p_eg_pg02.add_argument("--out-lean-batch", type=pathlib.Path, default=None, help="Output path for single-flight Mathlib4 Prop batch Lean file")
    p_eg_pg02.add_argument("--min-cond-vs1", type=float, default=1.25, help="Minimum Conditional Vendi VS_1 threshold")
    p_eg_pg02.add_argument("--adversarial-demo", action="store_true", help="Run 6-domain mode-collapsed Conditional Vendi illusion demo")
    p_eg_pg02.add_argument("--unified-350", action="store_true", help="Run unified 350-theorem PG-02 regression (150 filo + 200 hard200)")
    p_eg_pg02.add_argument("--part1-path", type=pathlib.Path, default=None, help="Path to pg02_filo_v1_part1.jsonl (75 rows)")
    p_eg_pg02.add_argument("--part2-path", type=pathlib.Path, default=None, help="Path to pg02_filo_v1_part2.jsonl (75 rows)")
    p_eg_pg02.add_argument("--hard200-path", type=pathlib.Path, default=None, help="Path to proofgate_hard200_v35_canonical.jsonl (200 rows)")
    p_eg_pg02.add_argument("--out-report", type=pathlib.Path, default=None, help="Output JSON path for unified 350 regression report")
    p_eg_pg02.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_eg_pg02.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_tvg = sub.add_parser(
        "tvg-audit",
        aliases=["check-tvg-audit"],
        help="Audit Python AST candidates or similarity matrices via TVG v3.3 WL-EqNorm + Heat-qVS + CreativeDC (KURAL-3 SARIF v2.1.0)",
    )
    p_tvg.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_tvg.add_argument("--self-test", action="store_true", help="Run canonical 18-operator TVG v3.3 + v3.2 ablation self-test")
    p_tvg.add_argument("--non-psd-demo", action="store_true", help="Run hollow non-PSD matrix rejection demo (HTTP 422, exit 1)")
    p_tvg.add_argument("--fail-on-sybil", action="store_true", help="Return exit code 1 when any Sybil clone is flagged")
    p_tvg.add_argument("--engine", choices=("v33", "v32"), default="v33", help="Select TVG v3.3 WL-EqNorm (default) or legacy v3.2 engine")
    p_tvg.add_argument("--select-top-k", type=int, default=8, help="Target subset size k for CreativeDC qVS_1 selection")
    p_tvg.add_argument("--min-vendi-vs1", type=float, default=3.0, help="Minimum WL-3 Vendi VS_1 floor on selected subset")
    p_tvg.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_tvg.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    p_hv = sub.add_parser(
        "heat-vendi-audit",
        aliases=["check-heat-vendi-audit"],
        help="Audit Heat-Kernel Vendi spectral entropy dD/dt peak window t* and 5-ring supermodular gate (KURAL-3 SARIF v2.1.0)",
    )
    p_hv.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_hv.add_argument("--self-test", action="store_true", help="Run canonical Heat-Kernel Vendi peak-time verification")
    p_hv.add_argument("--engine", choices=("v33", "v32"), default="v33", help="Select standalone v3.3 or workspace v3.2 router")
    p_hv.add_argument("--pbt-trials", type=int, default=400, help="Number of supermodular PBT trials")
    p_hv.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional KURAL-3 zero-chr36 SARIF v2.1.0 output file path")
    p_hv.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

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

    if args.cmd == "check-ast":
        src = args.path.read_text(encoding="utf-8")
        res = check_python_source(src, max_range_bound=args.max_range_bound)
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
                try:
                    parsed_json = _strict_json_loads_cli(raw.decode("utf-8"))
                except (UnicodeDecodeError, ValueError) as exc:
                    return _emit_cli_error(
                        "REJECT_STRICT_JSON_PARSE",
                        f"Invalid strict JSON in {p}: {exc}",
                        fmt=args.format,
                        artifact_uri=str(p),
                        suite_name="ProofGate.Merkle",
                    )
                raw = canonical_json_bytes(parsed_json)
            payloads.append(raw)
        tree = MerkleTree(payloads)
        if args.proof_index is not None and (args.proof_index < 0 or args.proof_index >= tree.size):
            return _emit_cli_error(
                "REJECT_MERKLE_PROOF_INDEX_OOB",
                f"--proof-index {args.proof_index} out of bounds [0, {tree.size - 1}]",
                fmt=args.format,
                artifact_uri=str(args.paths[0]),
                suite_name="ProofGate.Merkle",
            )
        if args.consistency_old is not None and (args.consistency_old < 0 or args.consistency_old > tree.size):
            return _emit_cli_error(
                "REJECT_MERKLE_CONSISTENCY_OOB",
                f"--consistency-old {args.consistency_old} out of bounds [0, {tree.size}]",
                fmt=args.format,
                artifact_uri=str(args.paths[0]),
                suite_name="ProofGate.Merkle",
            )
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
        basename_counts = Counter(p.name for p in args.paths)
        subjects: List[Dict[str, Any]] = []
        raw_payloads: List[bytes] = []
        seen_subject_names: set[str] = set()
        for idx_p, p in enumerate(args.paths):
            raw = p.read_bytes()
            raw_payloads.append(raw)
            subj_name = p.as_posix() if basename_counts[p.name] > 1 else p.name
            if subj_name in seen_subject_names:
                subj_name = f"{subj_name}#{idx_p}"
            seen_subject_names.add(subj_name)
            subjects.append({"name": subj_name, "digest": {"sha256": hashlib.sha256(raw).hexdigest()}})
        ext_params: Dict[str, Any] = {"inputs": [str(p) for p in args.paths]}
        if args.merkle:
            tree = MerkleTree(raw_payloads)
            ext_params["rfc6962_merkle_root"] = tree.root_hex
            ext_params["rfc6962_tree_size"] = tree.size
        stmt = build_in_toto_slsa_statement(subjects, external_parameters=ext_params)
        stmt_bytes = canonical_json_bytes(stmt)
        key_bytes: Optional[bytes] = None
        if args.hmac_key is not None:
            if args.hmac_key == "":
                return _emit_cli_error(
                    "REJECT_EMPTY_HMAC_KEY",
                    "Empty --hmac-key is forbidden for SLSA DSSE signing",
                    fmt=args.format,
                    artifact_uri=str(args.paths[0]),
                    suite_name="ProofGate.SLSA",
                )
            key_bytes = args.hmac_key.encode("utf-8")
        elif args.hmac_key_env and args.hmac_key_env in os.environ:
            env_secret = os.environ[args.hmac_key_env]
            if env_secret == "":
                return _emit_cli_error(
                    "REJECT_EMPTY_HMAC_KEY",
                    f"Environment variable {args.hmac_key_env} is set to an empty string",
                    fmt=args.format,
                    artifact_uri=str(args.paths[0]),
                    suite_name="ProofGate.SLSA",
                )
            key_bytes = env_secret.encode("utf-8")
        elif args.ephemeral_key:
            key_bytes = os.urandom(32)
        v_dict: Optional[Dict[str, Any]] = None
        if key_bytes is not None:
            envelope = dsse_sign_hmac_sha256(stmt_bytes, key_bytes)
            out_obj: Dict[str, Any] = {"statement": stmt, "dsse": envelope}
            if args.verify:
                v_res = verify_slsa_provenance(envelope, key_bytes, expected_subjects={s["name"]: s["digest"]["sha256"] for s in subjects})
                v_dict = v_res.to_dict()
                out_obj["verification"] = v_dict
                rc = 0 if v_res.verdict == "ACCEPT" else 1
            else:
                rc = 0
        else:
            out_obj = {"statement": stmt, "dsse": None}
            rc = 0
        if args.format == "junit":
            if v_dict is not None and rc != 0:
                gate = v_dict
            else:
                gate = {"verdict": "ACCEPT" if rc == 0 else "REJECT", "primary_code": "SLSA_ATTEST", "violations": [] if rc == 0 else ["SLSA_VERIFY_FAILED"]}
            print(export_junit_xml(gate, suite_name="ProofGate.SLSA"))
        elif args.format == "sarif":
            if v_dict is not None and rc != 0:
                s_findings = findings_from_gate_result(v_dict, artifact_uri=str(args.paths[0]))
                print(json.dumps(export_sarif(s_findings), indent=2, ensure_ascii=False))
            else:
                print(json.dumps(export_sarif([]), indent=2))
        else:
            print(json.dumps(out_obj, indent=2, ensure_ascii=False))
        return rc

    if args.cmd == "eval-agents":
        try:
            loaded = _strict_json_loads_cli(args.input_json.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, ValueError) as exc:
            return _emit_cli_error(
                "REJECT_STRICT_JSON_PARSE",
                f"Invalid strict JSON in {args.input_json}: {exc}",
                fmt="json" if args.format == "promptfoo" else args.format,
                artifact_uri=str(args.input_json),
                suite_name="ProofGate.AgentEval",
            )
        runs_list = loaded["runs"] if isinstance(loaded, dict) and "runs" in loaded else loaded
        if not isinstance(runs_list, list):
            raise ValueError("eval-agents input must be a JSON array or an object with a 'runs' list")
        res = evaluate_fleet_runs(runs_list, min_wilson_lcb_bps=args.min_wilson_lcb_bps, cusum_threshold=args.cusum_threshold)
        if args.format == "promptfoo":
            print(json.dumps(export_promptfoo_json(res), indent=2, ensure_ascii=False))
        else:
            _emit_gate_output(res, fmt=args.format, artifact_uri=str(args.input_json), suite_name="ProofGate.AgentEval")
        return 0 if res["verdict"] == "ACCEPT" else 1

    if args.cmd == "synth-bhdago-dag":
        from .bhdago_dag_sarif_gate import audit_bhdago_dag_bundle, export_bhdago_dag_sarif_v210

        try:
            loaded_b = _strict_json_loads_cli(args.input_json.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, ValueError) as exc:
            return _emit_cli_error(
                "REJECT_STRICT_JSON_PARSE",
                f"Invalid strict JSON in {args.input_json}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.input_json),
                suite_name="ProofGate.BhdagoDagGate",
            )
        res_b = audit_bhdago_dag_bundle(loaded_b)
        if args.format == "sarif":
            uri_b = str(loaded_b.get("artifact_uri", args.input_json.name))
            print(json.dumps(export_bhdago_dag_sarif_v210(res_b, artifact_uri=uri_b), indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_b, suite_name="ProofGate.BhdagoDagGate"))
        else:
            print(json.dumps(res_b, indent=2, ensure_ascii=False))
        return 0 if res_b["verdict"] == "ACCEPT" else 1

    if args.cmd == "synth-dagcost-kbc-sql3vl":
        from .bhdago_dag_sarif_gate import export_bhdago_dag_sarif_v210
        from .dagcost_kbc_sql3vl_gate import transpile_dagcost_kbc_sql3vl_proofgate

        raw_txt = args.input_path.read_text(encoding="utf-8")
        if args.input_path.suffix.lower() == ".json":
            try:
                obj_in = _strict_json_loads_cli(raw_txt)
            except ValueError as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid strict JSON in {args.input_path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.input_path),
                    suite_name="ProofGate.DagCostKbcSql3vlGate",
                )
            code_src = str(obj_in.get("code", ""))
            null_pol = str(obj_in.get("null_policy", args.null_policy))
        else:
            code_src = raw_txt
            null_pol = args.null_policy
        try:
            res_d = transpile_dagcost_kbc_sql3vl_proofgate(code_src, null_policy=null_pol)
            rc_d = 0
        except Exception as exc:
            res_d = {
                "verdict": "REJECT",
                "primary_code": "PG-PCAT-REJECT",
                "error": str(exc),
                "violations": ["PG-PCAT-REJECT"],
                "findings": [{"rule_id": "PG-PCAT-001", "line": 1, "level": "error", "message": str(exc)}],
            }
            rc_d = 1
        if args.format == "sarif":
            print(json.dumps(export_bhdago_dag_sarif_v210(res_d, artifact_uri=args.input_path.name), indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_d, suite_name="ProofGate.DagCostKbcSql3vlGate"))
        else:
            print(json.dumps(res_d, indent=2, ensure_ascii=False))
        return rc_d

    if args.cmd == "check-caliburn-crc":
        from .caliburn_crc_sarif_gate import audit_caliburn_crc_bundle, export_caliburn_crc_sarif_v210

        try:
            loaded_crc = _strict_json_loads_cli(args.input_json.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, ValueError) as exc:
            return _emit_cli_error(
                "REJECT_STRICT_JSON_PARSE",
                f"Invalid strict JSON in {args.input_json}: {exc}",
                fmt=args.format,
                artifact_uri=str(args.input_json),
                suite_name="ProofGate.CaliburnCrcGate",
            )
        res_crc = audit_caliburn_crc_bundle(loaded_crc)
        if args.format == "sarif":
            print(json.dumps(export_caliburn_crc_sarif_v210(res_crc, default_uri=str(args.input_json.name)), indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_crc, suite_name="ProofGate.CaliburnCrcGate"))
        else:
            print(json.dumps(res_crc, indent=2, ensure_ascii=False))
        return 0 if res_crc["verdict"] == "ACCEPT" else 1

    if args.cmd == "check-opteqsat-isospec":
        from .cli_opteqsat_v112_causal_v13 import export_v13_opteqsat_sarif_v210, run_cli_check_opteqsat_isospec, run_full_proofgate_v13_verification
        t_path = None if args.self_test else args.path
        strict_mode = True if args.strict else (not args.no_strict)
        if t_path is None:
            res_opt = run_full_proofgate_v13_verification(pbt_trials=max(10, int(args.pbt_trials)))
        else:
            res_opt = run_cli_check_opteqsat_isospec(
                t_path,
                strict=strict_mode,
                min_vendi_d10=args.min_vendi_d10,
                min_embargo=args.min_embargo,
                label_horizon=args.label_horizon,
            )
        uri_opt = "self_test_v13.json" if t_path is None else str(t_path)
        if args.format == "sarif":
            s_findings = res_opt.get("sarif_findings", [])
            merkle_hex = str(res_opt.get("rfc6962_merkle_root", ""))
            print(
                json.dumps(
                    export_v13_opteqsat_sarif_v210(
                        s_findings,
                        default_uri=uri_opt,
                        rfc6962_merkle_root=merkle_hex,
                    ),
                    indent=2,
                    ensure_ascii=False,
                )
            )
        elif args.format == "junit":
            print(export_junit_xml(res_opt, suite_name="ProofGate.OptEqSatIsoSpecGate"))
        else:
            print(json.dumps(res_opt, indent=2, ensure_ascii=False))
        return 0 if res_opt.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-leakspec-opteqsat-ci":
        from .leakspec_opteqsat_ci_bridge import (
            export_joint_multi_run_sarif_v210,
            run_joint_leakspec_opteqsat_ci_pipeline,
        )

        j_path = None if args.self_test else args.path
        if j_path is None:
            bundle_obj = None
        else:
            try:
                bundle_obj = _strict_json_loads_cli(j_path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid strict JSON in {j_path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(j_path),
                    suite_name="ProofGate.LeakSpecOptEqSatJointCI",
                )
        res_j = run_joint_leakspec_opteqsat_ci_pipeline(bundle_obj)
        uri_j = "joint_ci_selftest_v14.json" if j_path is None else str(j_path)
        if args.format == "sarif":
            print(json.dumps(export_joint_multi_run_sarif_v210(res_j, artifact_uri=uri_j), indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_j, suite_name="ProofGate.LeakSpecOptEqSatJointCI"))
        else:
            print(json.dumps(res_j, indent=2, ensure_ascii=False))
        return 0 if res_j.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-leakspec-vas-v04":
        from .leakspec_vas_v04_live_bridge import (
            audit_leakspec_vas_v04_bundle,
            export_leakspec_vas_v04_sarif_v210,
        )

        v_path = None if (args.self_test or args.contaminated_demo) else args.path
        if v_path is not None:
            try:
                v_bundle: Dict[str, Any] = _strict_json_loads_cli(v_path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid strict JSON in {v_path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(v_path),
                    suite_name="ProofGate.LeakSpecVasV04Gate",
                )
            v_uri = str(v_path)
        elif args.contaminated_demo:
            v_bundle = {"mode": "contaminated_demo", "alpha": args.alpha}
            v_uri = "vas_v04_contaminated_demo.json"
        else:
            v_bundle = {"mode": "clean_selftest", "alpha": args.alpha}
            v_uri = "vas_v04_selftest.json"
        v_bundle.setdefault("alpha", args.alpha)
        res_v = audit_leakspec_vas_v04_bundle(v_bundle)
        if args.format == "sarif":
            print(json.dumps(export_leakspec_vas_v04_sarif_v210(res_v, artifact_uri=v_uri), indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_v, suite_name="ProofGate.LeakSpecVasV04Gate"))
        else:
            print(json.dumps(res_v, indent=2, ensure_ascii=False))
        return 0 if res_v.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-proofdist-cache":
        from .proofdist_cache_ci_gate import audit_proofdist_ci_bundle, export_proofdist_ci_sarif_v210

        pd_path = None if args.self_test else args.path
        if pd_path is None:
            pd_bundle = None
        else:
            try:
                pd_bundle = _strict_json_loads_cli(pd_path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid strict JSON in {pd_path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(pd_path),
                    suite_name="ProofGate.ProofDistCacheCIGate",
                )
        pd_uri = "proofdist_ci_selftest.json" if pd_path is None else str(pd_path)
        res_pd = audit_proofdist_ci_bundle(
            pd_bundle,
            k=args.k,
            min_dist=args.min_dist,
            min_distinct=args.min_distinct,
            fail_on_circular=args.fail_on_circular,
        )
        if args.format == "sarif":
            print(json.dumps(export_proofdist_ci_sarif_v210(res_pd, artifact_uri=pd_uri), indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_pd, suite_name="ProofGate.ProofDistCacheCIGate"))
        else:
            print(json.dumps(res_pd, indent=2, ensure_ascii=False))
        return 0 if res_pd.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-g45-autoip":
        from .g45_autoip_refmix_sarif_gate import (
            audit_g45_autoip_bundle,
            build_g45_junk_mirage_bundle,
            build_g45_selftest_bundle,
            export_g45_autoip_sarif_v210,
            strict_json_loads_g45,
        )

        if args.junk_mirage_demo:
            g45_obj: Dict[str, Any] = build_g45_junk_mirage_bundle()
            g45_uri = "formal/g45_junk_mirage.lean"
        elif args.self_test or args.path is None:
            g45_obj = build_g45_selftest_bundle()
            g45_uri = "formal/g45_selftest_portfolio.lean"
        else:
            raw_g45 = args.path.read_text(encoding="utf-8")
            if args.path.suffix.lower() == ".json":
                g45_obj = strict_json_loads_g45(raw_g45)
                g45_uri = str(g45_obj.get("artifact_uri", args.path.name))
            else:
                g45_obj = {"lean_source": raw_g45, "artifact_uri": args.path.name}
                g45_uri = args.path.name
        res_g45 = audit_g45_autoip_bundle(
            g45_obj,
            default_uri=g45_uri,
            tau=args.tau,
            min_rw_vs2=args.min_rw_vs2,
        )
        if args.format == "sarif":
            print(json.dumps(export_g45_autoip_sarif_v210(res_g45, artifact_uri=g45_uri), indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_g45, suite_name="ProofGate.G45AutoIPRefMixGate"))
        else:
            print(json.dumps(res_g45, indent=2, ensure_ascii=False))
        return 0 if res_g45.get("verdict") == "ACCEPT" else 1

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
        elif args.self_test or args.path is None:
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
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_txt = json.dumps(sarif_g46, indent=2, ensure_ascii=False)
            args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_g46, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_g46, suite_name="ProofGate.G46GuardAwareSchurVendiGate"))
        else:
            print(json.dumps(res_g46, indent=2, ensure_ascii=False))
        return 0 if res_g46.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-specguard-v2":
        from .specguard_v2_hardened_preexec_conflict_gate import (
            audit_preexec_specguard_v2_bundle,
            build_specguard_v2_adversarial_d1_d6_demo_bundle,
            build_specguard_v2_selftest_bundle,
            export_preexec_specguard_v2_sarif,
            strict_json_loads_specguard_v2,
        )

        if args.adversarial_d1_d6_demo:
            sg2_obj: Dict[str, Any] = build_specguard_v2_adversarial_d1_d6_demo_bundle()
            sg2_uri = "specguard_v2_adversarial_d1_d6_demo.py"
        elif args.self_test or args.path is None:
            sg2_obj = build_specguard_v2_selftest_bundle()
            sg2_uri = "specguard_v2_selftest_bundle.py"
        else:
            try:
                raw_sg2 = args.path.read_text(encoding="utf-8")
                if args.path.suffix.lower() == ".json":
                    sg2_obj = strict_json_loads_specguard_v2(raw_sg2)
                    sg2_uri = str(sg2_obj.get("artifact_uri", args.path.name))
                else:
                    sg2_obj = {"test_source": raw_sg2, "artifact_uri": args.path.name, "require_candidates": False}
                    sg2_uri = args.path.name
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid input in {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.SpecGuardV2HardenedGate",
                    sarif_out=args.sarif_out,
                )
        req_cands = bool(sg2_obj.get("require_candidates", "candidates" in sg2_obj))
        res_sg2 = audit_preexec_specguard_v2_bundle(
            sg2_obj,
            default_uri=sg2_uri,
            min_vs2=args.min_vs2,
            require_candidates=req_cands,
        )
        sarif_sg2 = export_preexec_specguard_v2_sarif(res_sg2, artifact_uri=sg2_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_txt = json.dumps(sarif_sg2, indent=2, ensure_ascii=False)
            args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_sg2, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_sg2, suite_name="ProofGate.SpecGuardV2HardenedGate"))
        else:
            print(json.dumps(res_sg2, indent=2, ensure_ascii=False))
        return 0 if res_sg2.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-driftwatch-v5":
        from .drift_watch_v5_ville_wmebh_pureast_zerodunder import (
            assert_kural3_zero_chr36_dw5,
            emit_driftwatch_v5_sarif_v210,
            run_full_driftwatch_v5_verification,
        )

        rep_dw5 = run_full_driftwatch_v5_verification()
        sarif_dw5 = emit_driftwatch_v5_sarif_v210(rep_dw5)
        dw5_passed = rep_dw5.get("live_gate_score_bps", 0) >= 4200
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_txt = json.dumps(sarif_dw5, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_dw5(sarif_txt)
            args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            out_dw5 = json.dumps(sarif_dw5, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_dw5(out_dw5)
            print(out_dw5)
        elif args.format == "junit":
            gate_dw5 = {
                "verdict": "ACCEPT" if dw5_passed else "REJECT",
                "primary_code": "DRIFTWATCH_V5_PASS" if dw5_passed else "DRIFTWATCH_V5_REJECT",
                "violations": [] if dw5_passed else ["DRIFTWATCH_V5_REJECT"],
            }
            print(export_junit_xml(gate_dw5, suite_name="ProofGate.DriftWatchV5"))
        else:
            out_dw5 = json.dumps(rep_dw5, indent=2, sort_keys=True, ensure_ascii=False)
            assert_kural3_zero_chr36_dw5(out_dw5)
            print(out_dw5)
        return 0 if dw5_passed else 1

    if args.cmd == "check-g29-claimcert":
        from .g29_claimcert_quarantine_sarif_gate import (
            audit_g29_claimcert_bundle,
            build_g29_quarantine_demo_bundle,
            build_g29_selftest_bundle,
            export_g29_claimcert_sarif_v210,
            strict_json_loads_g29,
        )

        if args.quarantine_demo:
            g29_obj: Dict[str, Any] = build_g29_quarantine_demo_bundle()
            g29_uri = "formal/g29_quarantine_demo.lean"
        elif args.self_test or args.path is None:
            g29_obj = build_g29_selftest_bundle()
            g29_uri = "formal/g29_selftest_coc.lean"
        else:
            raw_g29 = args.path.read_text(encoding="utf-8")
            if args.path.suffix.lower() == ".json":
                g29_obj = strict_json_loads_g29(raw_g29)
                g29_uri = str(g29_obj.get("artifact_uri", args.path.name))
            else:
                g29_obj = {"lean_source": raw_g29, "artifact_uri": args.path.name}
                g29_uri = args.path.name
        res_g29 = audit_g29_claimcert_bundle(
            g29_obj,
            default_uri=g29_uri,
            min_vs2=args.min_vs2,
        )
        sarif_g29 = export_g29_claimcert_sarif_v210(res_g29, artifact_uri=g29_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_txt = json.dumps(sarif_g29, indent=2, ensure_ascii=False)
            args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_g29, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_g29, suite_name="ProofGate.G29ClaimCertQuarantineGate"))
        else:
            print(json.dumps(res_g29, indent=2, ensure_ascii=False))
        return 0 if res_g29.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-v114-strict-receipt":
        from .v114_arrow_alias_offset_ne_subtype_strict_receipt_gate import (
            _strict_json_loads_v114,
            audit_v114_strict_receipt_bundle,
            build_v114_adversarial_demo_bundle,
            build_v114_selftest_bundle,
            export_v114_strict_receipt_sarif_v210,
        )

        if args.adversarial_demo:
            v114_obj: Dict[str, Any] = build_v114_adversarial_demo_bundle()
            v114_uri = "formal/v114_adversarial_demo.lean"
        elif args.self_test or args.path is None:
            v114_obj = build_v114_selftest_bundle()
            v114_uri = "formal/ProofGateV114ArrowAliasOffsetNeSubtypeStrictReceiptSoundness.lean"
        else:
            raw_v114 = args.path.read_text(encoding="utf-8")
            if args.path.suffix.lower() == ".json":
                v114_obj = _strict_json_loads_v114(raw_v114)
                v114_uri = str(v114_obj.get("artifact_uri", args.path.name))
            else:
                v114_obj = {"lean_source": raw_v114, "artifact_uri": args.path.name}
                v114_uri = args.path.name
        res_v114 = audit_v114_strict_receipt_bundle(
            v114_obj,
            default_uri=v114_uri,
        )
        sarif_v114 = export_v114_strict_receipt_sarif_v210(res_v114, artifact_uri=v114_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_txt = json.dumps(sarif_v114, indent=2, ensure_ascii=False)
            args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_v114, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_v114, suite_name="ProofGate.V114StrictReceiptGate"))
        else:
            print(json.dumps(res_v114, indent=2, ensure_ascii=False))
        return 0 if res_v114.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-harness-rpc-durable":
        from .harness_rpc_durable_gate import (
            build_hrd_sybil_demo_bundle,
            evaluate_fleet_inventa_durable_v4,
            export_hrd_sarif_v210,
            run_full_harness_rpc_durable_v2_verification,
            strict_json_loads_hrd,
        )

        if args.sybil_demo:
            hrd_in = build_hrd_sybil_demo_bundle()
            hrd_uri = str(hrd_in.get("artifact_uri", ".github/workflows/proofgate.yml"))
            res_hrd = evaluate_fleet_inventa_durable_v4(hrd_in["runs"], artifact_uri=hrd_uri)
        elif args.self_test or args.path is None:
            res_hrd = run_full_harness_rpc_durable_v2_verification(pbt_trials=max(100, int(args.pbt_trials)))
            hrd_uri = ".github/workflows/proofgate.yml"
        else:
            raw_hrd = args.path.read_text(encoding="utf-8")
            hrd_in = strict_json_loads_hrd(raw_hrd)
            hrd_uri = str(hrd_in.get("artifact_uri", args.path.name))
            res_hrd = evaluate_fleet_inventa_durable_v4(
                hrd_in.get("runs", []),
                min_wilson_lcb_bps=int(hrd_in.get("min_wilson_lcb_bps", 7000)),
                min_dual_vendi=float(hrd_in.get("min_dual_vendi", 3.0)),
                artifact_uri=hrd_uri,
            )
        sarif_hrd = export_hrd_sarif_v210(res_hrd, default_uri=hrd_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_txt = json.dumps(sarif_hrd, indent=2, ensure_ascii=False)
            args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_hrd, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_hrd, suite_name="ProofGate.HarnessRpcDurableV2"))
        else:
            print(json.dumps(res_hrd, indent=2, ensure_ascii=False))
        return 0 if res_hrd.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-pg34-v3":
        from .pg34_v3_hardened_cache_replay_pin import (
            audit_ci_invocation_mode_v3,
            run_pg34_v3_suite_32,
            to_sarif_v210,
        )

        if args.self_test or args.path is None:
            res_pg34 = run_pg34_v3_suite_32()
            pg34_uri = "formal/ProofGatePg34V3HardenedCacheReplayPinSoundness.lean"
            sarif_pg34 = to_sarif_v210("pg34-v3-selftest", [])
        else:
            try:
                loaded_pg34 = _strict_json_loads_cli(args.path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid strict JSON in {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.PG34V3CacheReplayPin",
                    sarif_out=args.sarif_out,
                )
            pg34_uri = str(args.path)
            cmd_tokens = tuple(str(x) for x in loaded_pg34.get("cmd_tokens", ("lake", "build")))
            upstream_dirty = bool(loaded_pg34.get("upstream_dirty", False))
            inv_res = audit_ci_invocation_mode_v3(cmd_tokens, upstream_dirty)
            ok_inv = bool(inv_res["safe"])
            res_pg34 = {
                "verdict": "ACCEPT" if ok_inv else "REJECT",
                "primary_code": "PG34_V3_PASS" if ok_inv else (inv_res["reasons"][0] if inv_res["reasons"] else "PG34_V3_REJECT"),
                "violations": inv_res["reasons"],
                "invocation": inv_res,
            }
            sarif_pg34 = to_sarif_v210(
                "pg34-v3-cli",
                [{"rule_id": r, "message": r, "uri": pg34_uri} for r in inv_res["reasons"]],
            )
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_pg34, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_pg34, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_pg34, suite_name="ProofGate.PG34V3CacheReplayPin"))
        else:
            print(json.dumps(res_pg34, indent=2, ensure_ascii=False))
        return 0 if res_pg34.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("pg34-v4", "check-pg34-v4"):
        from .pg34_v4_paranoid_cache_comparator_gate import (
            audit_ci_invocation_mode_v4,
            audit_lean436_native_and_interp_v4,
            compute_certified_cache_key_v4,
            evaluate_paranoid_kernel_quorum,
            run_pg34_v4_suite_42,
            to_sarif_v210 as to_sarif_v210_v4,
            verify_statement_pin_and_claim_map_v4,
        )

        use_paranoid = True if args.paranoid else (not args.no_paranoid)
        if args.self_test or args.path is None:
            res_v4 = run_pg34_v4_suite_42()
            res_v4["paranoid_mode"] = use_paranoid
            pg34_v4_uri = "formal/ProofGatePg34V4CiIntegrationSoundness.lean"
            sarif_v4 = to_sarif_v210_v4("pg34-v4-selftest", [])
        elif args.path.suffix.lower() == ".lean":
            from .lean_gate import lex_lean_source

            raw_lean_v4 = args.path.read_text(encoding="utf-8")
            lex_v4 = lex_lean_source(raw_lean_v4)
            nat_code = audit_lean436_native_and_interp_v4(lex_v4["code_only"])
            nat_ws = audit_lean436_native_and_interp_v4(lex_v4["with_strings"])
            reasons_v4 = sorted(
                set(nat_code["reasons"])
                | (
                    {"INTERP_STRING_SORRY_OR_ADMIT_EVASION"}
                    if "INTERP_STRING_SORRY_OR_ADMIT_EVASION" in nat_ws["reasons"]
                    else set()
                )
            )
            ok_v4 = len(reasons_v4) == 0
            pg34_v4_uri = str(args.path)
            res_v4 = {
                "verdict": "ACCEPT" if ok_v4 else "REJECT",
                "primary_code": "PG34_V4_PASS" if ok_v4 else reasons_v4[0],
                "violations": reasons_v4,
                "paranoid_mode": use_paranoid,
                "native_audit": {"safe": ok_v4, "reasons": reasons_v4},
            }
            sarif_v4 = to_sarif_v210_v4(
                "pg34-v4-lean",
                [{"rule_id": r, "message": r, "uri": pg34_v4_uri} for r in reasons_v4],
            )
        else:
            try:
                loaded_v4 = _strict_json_loads_cli(args.path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid strict JSON in {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.PG34V4ParanoidGate",
                    sarif_out=args.sarif_out,
                )
            if not isinstance(loaded_v4, dict):
                return _emit_cli_error(
                    "REJECT_INVALID_BUNDLE",
                    "PG-34 v4 JSON input must be an object",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.PG34V4ParanoidGate",
                    sarif_out=args.sarif_out,
                )
            pg34_v4_uri = str(args.path)
            violations_v4: List[str] = []
            details_v4: Dict[str, Any] = {"paranoid_mode": use_paranoid}
            checks_run = 0

            ck_obj = loaded_v4.get("cache_key")
            if isinstance(ck_obj, dict):
                checks_run += 1
                ck_res = compute_certified_cache_key_v4(
                    toolchain=str(ck_obj.get("toolchain", "")),
                    platform_abi=str(ck_obj.get("platform_abi", "")),
                    manifest_sha256=str(ck_obj.get("manifest_sha256", "")),
                    lakefile_sha256=str(ck_obj.get("lakefile_sha256", "")),
                    binary_hashes=ck_obj.get("binary_hashes", {}),
                    framework_compiled_sha256=str(ck_obj.get("framework_compiled_sha256", "")),
                    env_vars=ck_obj.get("env_vars", {}),
                    paranoid_mode=use_paranoid,
                    extra_cache_env=tuple(str(x) for x in ck_obj.get("extra_cache_env", ())),
                )
                details_v4["cache_key"] = ck_res
                if not ck_res["ok"]:
                    violations_v4.extend(ck_res["errors"])

            if "cmd_tokens" in loaded_v4:
                checks_run += 1
                cmd_toks = tuple(str(x) for x in loaded_v4.get("cmd_tokens", ()))
                inv_v4 = audit_ci_invocation_mode_v4(
                    cmd_toks,
                    bool(loaded_v4.get("upstream_dirty", False)),
                    adversarial_mode=use_paranoid,
                    pinned_export_sha256=loaded_v4.get("pinned_export_sha256"),
                )
                details_v4["invocation"] = inv_v4
                if not inv_v4["safe"]:
                    violations_v4.extend(inv_v4["reasons"])

            if "lean_source" in loaded_v4 or "printed_axioms" in loaded_v4:
                checks_run += 1
                nat_v4 = audit_lean436_native_and_interp_v4(
                    str(loaded_v4.get("lean_source", "")),
                    printed_axioms=loaded_v4.get("printed_axioms", ()),
                )
                details_v4["native_audit"] = nat_v4
                if not nat_v4["safe"]:
                    violations_v4.extend(nat_v4["reasons"])

            if "kernel_verdicts" in loaded_v4 and isinstance(loaded_v4["kernel_verdicts"], dict):
                checks_run += 1
                q_v4 = evaluate_paranoid_kernel_quorum(loaded_v4["kernel_verdicts"])
                details_v4["kernel_quorum"] = q_v4
                if not q_v4["ok"]:
                    violations_v4.append(
                        f"PARANOID_KERNEL_QUORUM_REJECT:missing={q_v4['missing_kernels']},rejected={q_v4['rejected_kernels']}"
                    )

            if "pinned_statements" in loaded_v4 and "claim_map" in loaded_v4:
                checks_run += 1
                repo_raw = loaded_v4.get("repo_files", {})
                repo_bytes = (
                    {
                        str(k): (v.encode("utf-8") if isinstance(v, str) else bytes(v))
                        for k, v in repo_raw.items()
                    }
                    if isinstance(repo_raw, dict)
                    else {}
                )
                pin_v4 = verify_statement_pin_and_claim_map_v4(
                    loaded_v4.get("pinned_statements", {}),
                    loaded_v4.get("candidate_statements", {}),
                    loaded_v4.get("claim_map", []),
                    repo_bytes,
                )
                details_v4["statement_pin"] = pin_v4
                if not pin_v4["ok"]:
                    violations_v4.extend(pin_v4["reasons"])

            if checks_run == 0:
                violations_v4.append("PG34_V4_EMPTY_BUNDLE")

            uniq_v4 = sorted(set(violations_v4))
            ok_v4 = len(uniq_v4) == 0
            res_v4 = {
                "verdict": "ACCEPT" if ok_v4 else "REJECT",
                "primary_code": "PG34_V4_PASS" if ok_v4 else uniq_v4[0],
                "violations": uniq_v4,
                **details_v4,
            }
            sarif_v4 = to_sarif_v210_v4(
                "pg34-v4-cli",
                [{"rule_id": r, "message": r, "uri": pg34_v4_uri} for r in uniq_v4],
            )

        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_v4, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_v4, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_v4, suite_name="ProofGate.PG34V4ParanoidGate"))
        else:
            print(json.dumps(res_v4, indent=2, ensure_ascii=False))
        return 0 if res_v4.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-compass-g27":
        from .compass_g27_semantic_vendi_gate import ProofGateG27CompassAuditor

        if args.self_test or args.path is None:
            g27_src = (
                "def core_metric (x : Int) : Int := x + 1\n"
                "theorem helper_lemma (x : Int) : x = x := rfl\n"
                "theorem main_target (x : Int) (h1 : x > 2) (h2 : x < 5) : core_metric x >= 4 := by\n"
                "  have _ := helper_lemma x\n"
                "  omega\n"
            )
            g27_uri = "formal/ProofGateCompassG27Soundness.lean"
            g27_targets = args.target_theorem or ["main_target"]
        else:
            g27_src = args.path.read_text(encoding="utf-8")
            g27_uri = str(args.path)
            g27_targets = args.target_theorem
        rep27 = ProofGateG27CompassAuditor().audit(g27_src, target_theorems=g27_targets)
        res27 = rep27.to_dict()
        sarif27 = rep27.to_sarif(g27_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif27, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif27, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res27, suite_name="ProofGate.CompassG27Gate"))
        else:
            print(json.dumps(res27, indent=2, ensure_ascii=False))
        return 0 if rep27.passed else 1

    if args.cmd == "check-compass-g28":
        from .compass_g28_dbm_scope_vendi_gate import ProofGateG28CompassAuditor

        if args.self_test or args.path is None:
            g28_src = (
                "def core_metric (x : Real) : Real := x + 1\n"
                "theorem helper_1 (x : Real) : x = x := rfl\n"
                "theorem helper_2 (x : Real) : x = x := rfl\n"
                "theorem helper_3 (x : Real) : x = x := rfl\n"
                "theorem helper_4 (x : Real) : x = x := rfl\n"
                "theorem helper_5 (x : Real) : x = x := rfl\n"
                "theorem helper_6 (x : Real) : x = x := rfl\n"
                "theorem helper_7 (x : Real) : x = x := rfl\n"
                "theorem helper_8 (x : Real) : x = x := rfl\n"
                "@[simp]\n"
                "theorem main_theorem (x : Real) (h : 0 < x) : core_metric (Real.log x) >= 0 := by\n"
                "  have _ := helper_1 x\n"
                "  have _ := helper_2 x\n"
                "  have _ := helper_3 x\n"
                "  have _ := helper_4 x\n"
                "  have _ := helper_5 x\n"
                "  have _ := helper_6 x\n"
                "  have _ := helper_7 x\n"
                "  have _ := helper_8 x\n"
                "  rfl\n"
            )
            g28_uri = "formal/ProofGateCompassG28Soundness.lean"
            g28_targets = args.target_theorem or ["main_theorem"]
        else:
            g28_src = args.path.read_text(encoding="utf-8")
            g28_uri = str(args.path)
            g28_targets = args.target_theorem
        rep28 = ProofGateG28CompassAuditor().audit(g28_src, target_theorems=g28_targets)
        res28 = rep28.to_dict()
        sarif28 = rep28.to_sarif(g28_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif28, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif28, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res28, suite_name="ProofGate.CompassG28Gate"))
        else:
            print(json.dumps(res28, indent=2, ensure_ascii=False))
        return 0 if rep28.passed else 1

    if args.cmd == "check-g27-collusion-verna":
        from .g27_crossagent_collusion_verna_vendi_gate import (
            audit_g27_collusion_verna_bundle,
            build_g27_collusion_verna_adversarial_demo_bundle,
            build_g27_collusion_verna_selftest_bundle,
            export_g27_collusion_verna_sarif_v210,
        )

        if args.adversarial_demo:
            g27_cv_obj: Dict[str, Any] = build_g27_collusion_verna_adversarial_demo_bundle()
            g27_cv_uri = str(g27_cv_obj.get("artifact_uri", "adversarial/g27_collusion_cgs_demo.py"))
        elif args.self_test or args.path is None:
            g27_cv_obj = build_g27_collusion_verna_selftest_bundle()
            g27_cv_uri = str(g27_cv_obj.get("artifact_uri", "formal/ProofGateG27CrossAgentCollusionVernaVendiSoundness.lean"))
        else:
            try:
                g27_cv_obj = _strict_json_loads_cli(args.path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid strict JSON in {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.G27CollusionVernaVendi",
                    sarif_out=args.sarif_out,
                )
            if not isinstance(g27_cv_obj, dict):
                return _emit_cli_error(
                    "REJECT_INVALID_BUNDLE",
                    "Gate 2.7 Collusion/VERNA JSON input must be an object",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.G27CollusionVernaVendi",
                    sarif_out=args.sarif_out,
                )
            g27_cv_uri = str(g27_cv_obj.get("artifact_uri", args.path.name))
        res_g27_cv = audit_g27_collusion_verna_bundle(
            g27_cv_obj,
            default_uri=g27_cv_uri,
            min_vs2=args.min_vs2,
        )
        sarif_g27_cv = export_g27_collusion_verna_sarif_v210(res_g27_cv, artifact_uri=g27_cv_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_g27_cv, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_g27_cv, indent=2, ensure_ascii=False))
        elif args.format == "junit":
            print(export_junit_xml(res_g27_cv, suite_name="ProofGate.G27CollusionVernaVendi"))
        else:
            print(json.dumps(res_g27_cv, indent=2, ensure_ascii=False))
        return 0 if res_g27_cv.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-g26-vas":
        from .g26_v4_hardened_vas_emi_sarif_gate import (
            assert_kural3_zero_chr36_g26,
            audit_g26_vas_bundle,
            build_g26_v4_adversarial_demo_bundle,
            build_g26_v4_selftest_bundle,
            export_g26_vas_sarif_v210,
            strict_json_loads_g26,
        )

        if args.adversarial_demo:
            g26_obj: Dict[str, Any] = build_g26_v4_adversarial_demo_bundle()
            g26_uri = str(g26_obj.get("artifact_uri", "formal/g26_adversarial_demo.lean"))
        elif args.self_test or args.path is None:
            g26_obj = build_g26_v4_selftest_bundle()
            g26_uri = str(g26_obj.get("artifact_uri", "formal/ProofGateG26V4HardenedVasEmiSoundness.lean"))
        else:
            try:
                raw_g26 = args.path.read_text(encoding="utf-8")
                if args.path.suffix.lower() == ".json":
                    loaded_g26 = strict_json_loads_g26(raw_g26)
                    if not isinstance(loaded_g26, dict):
                        raise ValueError("Gate 2.6+ JSON input must be an object")
                    g26_obj = loaded_g26
                    g26_uri = str(g26_obj.get("artifact_uri", args.path.name))
                else:
                    g26_obj = {"lean_source": raw_g26, "artifact_uri": args.path.name}
                    g26_uri = args.path.name
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid input in {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.G26HardenedV4VasEmi",
                    sarif_out=args.sarif_out,
                )
        res_g26 = audit_g26_vas_bundle(
            g26_obj,
            default_uri=g26_uri,
            tau=args.tau,
            min_vs2=args.min_vs2,
        )
        sarif_g26 = export_g26_vas_sarif_v210(res_g26, artifact_uri=g26_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_txt = json.dumps(sarif_g26, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_g26(sarif_txt)
            args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            out_s = json.dumps(sarif_g26, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_g26(out_s)
            print(out_s)
        elif args.format == "junit":
            print(export_junit_xml(res_g26, suite_name="ProofGate.G26HardenedV4VasEmi"))
        else:
            out_j = json.dumps(res_g26, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_g26(out_j)
            print(out_j)
        return 0 if res_g26.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-g56":
        from .g56_reciprocal_cast_ctoriff_dur_vendi import (
            assert_kural3_zero_chr36_g56,
            audit_g56_bundle,
            build_g56_adversarial_demo_bundle,
            build_g56_selftest_bundle,
            export_sarif_v210_g56,
            strict_json_loads_g56,
        )

        if args.adversarial_demo:
            g56_obj: Dict[str, Any] = build_g56_adversarial_demo_bundle()
            g56_uri = str(g56_obj.get("artifact_uri", "formal/g56_adversarial_demo.lean"))
        elif args.self_test or args.path is None:
            g56_obj = build_g56_selftest_bundle()
            g56_uri = str(g56_obj.get("artifact_uri", "formal/ProofGateG56BitVecFinsetSoundness.lean"))
        else:
            try:
                raw_g56 = args.path.read_text(encoding="utf-8")
                if args.path.suffix.lower() == ".json":
                    loaded_g56 = strict_json_loads_g56(raw_g56)
                    if not isinstance(loaded_g56, dict):
                        raise ValueError("Gate 5.6 JSON input must be an object")
                    g56_obj = loaded_g56
                    g56_uri = str(g56_obj.get("artifact_uri", args.path.name))
                else:
                    g56_obj = {"lean_source": raw_g56, "artifact_uri": args.path.name}
                    g56_uri = args.path.name
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid input in {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.G56ReciprocalCastCtorIffBitVecFinsetDurVendi",
                    sarif_out=args.sarif_out,
                )
        res_g56 = audit_g56_bundle(
            g56_obj,
            default_uri=g56_uri,
            min_vs2=args.min_vs2,
            min_dur=args.min_dur,
        )
        sarif_g56 = export_sarif_v210_g56(res_g56, artifact_uri=g56_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_txt = json.dumps(sarif_g56, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_g56(sarif_txt)
            args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            out_s56 = json.dumps(sarif_g56, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_g56(out_s56)
            print(out_s56)
        elif args.format == "junit":
            print(export_junit_xml(res_g56, suite_name="ProofGate.G56ReciprocalCastCtorIffBitVecFinsetDurVendi"))
        else:
            out_j56 = json.dumps(res_g56, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_g56(out_j56)
            print(out_j56)
        return 0 if res_g56.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-g57-sarif":
        from .g57_exprcast_signaware_antipodal_vendi import (
            assert_kural3_zero_chr36_g57,
            audit_g57_bundle,
            build_g57_adversarial_demo_bundle,
            build_g57_selftest_bundle,
            export_sarif_v210_g57,
            run_g57_benchmark_13_sarif,
            strict_json_loads_g57,
        )

        if args.benchmark_13:
            res_g57 = run_g57_benchmark_13_sarif()
            sarif_g57 = res_g57["sarif_v210"]
        else:
            if args.adversarial_demo:
                g57_obj: Dict[str, Any] = build_g57_adversarial_demo_bundle()
                g57_uri = str(g57_obj.get("artifact_uri", "formal/g57_adversarial_demo.lean"))
            elif args.self_test or args.path is None:
                g57_obj = build_g57_selftest_bundle()
                g57_uri = str(g57_obj.get("artifact_uri", "formal/ProofGateG57ExprCastSignAwareAntipodalVendiSoundness.lean"))
            else:
                try:
                    raw_g57 = args.path.read_text(encoding="utf-8")
                    if args.path.suffix.lower() == ".json":
                        loaded_g57 = strict_json_loads_g57(raw_g57)
                        if not isinstance(loaded_g57, dict):
                            raise ValueError("Gate 5.7 JSON input must be an object")
                        g57_obj = loaded_g57
                        g57_uri = str(g57_obj.get("artifact_uri", args.path.name))
                    else:
                        g57_obj = {"lean_source": raw_g57, "artifact_uri": args.path.name}
                        g57_uri = args.path.name
                except (OSError, UnicodeDecodeError, ValueError) as exc:
                    return _emit_cli_error(
                        "REJECT_STRICT_JSON_PARSE",
                        f"Invalid input in {args.path}: {exc}",
                        fmt=args.format,
                        artifact_uri=str(args.path),
                        suite_name="ProofGate.G57ExprCastSignAwareAntipodalVendi",
                        sarif_out=args.sarif_out,
                    )
            res_g57 = audit_g57_bundle(
                g57_obj,
                default_uri=g57_uri,
                min_vs2=args.min_vs2,
                min_dur=args.min_dur,
                min_eff_disorder=args.min_eff_disorder,
            )
            sarif_g57 = export_sarif_v210_g57(res_g57, artifact_uri=g57_uri)

        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            sarif_txt = json.dumps(sarif_g57, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_g57(sarif_txt)
            args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            out_s57 = json.dumps(sarif_g57, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_g57(out_s57)
            print(out_s57)
        elif args.format == "junit":
            print(export_junit_xml(res_g57, suite_name="ProofGate.G57ExprCastSignAwareAntipodalVendi"))
        else:
            out_j57 = json.dumps(res_g57, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36_g57(out_j57)
            print(out_j57)
        return 0 if res_g57.get("verdict") == "ACCEPT" else 1

    if args.cmd == "check-eg-frontier-pg02":
        from .eg_frontier_pg02_harvester_gate import (
            assert_kural3_zero_chr36,
            export_eg_frontier_sarif_v210,
            run_cli_eg_frontier_dispatch,
        )

        eg_uri = "formal/ProofGateEgFrontierV23CondVendiSaPassSoundness.lean" if args.path is None else str(args.path)
        res_eg = run_cli_eg_frontier_dispatch(args)

        sarif_eg = export_eg_frontier_sarif_v210(res_eg, artifact_uri=eg_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            s_eg_txt = json.dumps(sarif_eg, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36(s_eg_txt)
            args.sarif_out.write_text(s_eg_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            out_seg = json.dumps(sarif_eg, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36(out_seg)
            print(out_seg)
        elif args.format == "junit":
            junit_txt = export_junit_xml(res_eg, suite_name="ProofGate.EgFrontierV23Pg02Gate")
            assert_kural3_zero_chr36(junit_txt)
            print(junit_txt)
        else:
            out_jeg = json.dumps(res_eg, indent=2, ensure_ascii=False)
            assert_kural3_zero_chr36(out_jeg)
            print(out_jeg)
        return 0 if res_eg.get("verdict") == "ACCEPT" else 1

    if args.cmd in ("tvg-audit", "check-tvg-audit"):
        from .tvg_v32_heat_vendi_cli_bridge import (
            assert_kural3_zero_chr36 as assert_kural3_tvg,
            export_tvg_v33_sarif_v210,
            run_cli_tvg_audit_dispatch,
        )

        tvg_payload = None
        tvg_uri = "proofgate/tvg_v33_wl_eqnorm_qvs_gate.py"
        if args.path is not None and not args.self_test and not args.non_psd_demo:
            try:
                loaded_tvg = _strict_json_loads_cli(args.path.read_text(encoding="utf-8"))
                if not isinstance(loaded_tvg, dict):
                    raise ValueError("tvg-audit input JSON must be an object")
                tvg_payload = loaded_tvg
                tvg_uri = str(loaded_tvg.get("artifact_uri", args.path.name))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid strict JSON in {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.TVGv33WlEqNormQvsGate",
                    sarif_out=args.sarif_out,
                )
        res_tvg = run_cli_tvg_audit_dispatch(
            tvg_payload,
            engine=args.engine,
            non_psd_demo=args.non_psd_demo,
            fail_on_sybil=args.fail_on_sybil,
            select_top_k=args.select_top_k,
            min_vendi_vs1=args.min_vendi_vs1,
        )
        sarif_tvg = res_tvg.get("sarif_v210") or export_tvg_v33_sarif_v210(res_tvg, artifact_uri=tvg_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            s_txt = json.dumps(sarif_tvg, indent=2, ensure_ascii=False)
            assert_kural3_tvg(s_txt)
            args.sarif_out.write_text(s_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            out_s = json.dumps(sarif_tvg, indent=2, ensure_ascii=False)
            assert_kural3_tvg(out_s)
            print(out_s)
        elif args.format == "junit":
            j_txt = export_junit_xml(res_tvg, suite_name="ProofGate.TVGv33WlEqNormQvsGate")
            assert_kural3_tvg(j_txt)
            print(j_txt)
        else:
            out_j = json.dumps(res_tvg, indent=2, ensure_ascii=False)
            assert_kural3_tvg(out_j)
            print(out_j)
        return 0 if res_tvg.get("verdict") == "ACCEPT" and int(res_tvg.get("http_status", 200)) == 200 else 1

    if args.cmd in ("heat-vendi-audit", "check-heat-vendi-audit"):
        from .tvg_v32_heat_vendi_cli_bridge import (
            assert_kural3_zero_chr36 as assert_kural3_hv,
            export_tvg_v33_sarif_v210,
            run_cli_heat_vendi_audit_dispatch,
        )

        hv_payload = {"pbt_trials": int(args.pbt_trials)}
        hv_uri = "proofgate/tvg_v33_wl_eqnorm_qvs_gate.py"
        if args.path is not None and not args.self_test:
            try:
                loaded_hv = _strict_json_loads_cli(args.path.read_text(encoding="utf-8"))
                if not isinstance(loaded_hv, dict):
                    raise ValueError("heat-vendi-audit input JSON must be an object")
                hv_payload = loaded_hv
                hv_uri = str(loaded_hv.get("artifact_uri", args.path.name))
            except (OSError, UnicodeDecodeError, ValueError) as exc:
                return _emit_cli_error(
                    "REJECT_STRICT_JSON_PARSE",
                    f"Invalid strict JSON in {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=str(args.path),
                    suite_name="ProofGate.HeatVendiPeakTimeGate",
                    sarif_out=args.sarif_out,
                )
        res_hv = run_cli_heat_vendi_audit_dispatch(hv_payload, engine=args.engine)
        sarif_hv = res_hv.get("sarif_v210") or export_tvg_v33_sarif_v210(res_hv, artifact_uri=hv_uri)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            s_txt = json.dumps(sarif_hv, indent=2, ensure_ascii=False)
            assert_kural3_hv(s_txt)
            args.sarif_out.write_text(s_txt + "\n", encoding="utf-8")
        if args.format == "sarif":
            out_s = json.dumps(sarif_hv, indent=2, ensure_ascii=False)
            assert_kural3_hv(out_s)
            print(out_s)
        elif args.format == "junit":
            j_txt = export_junit_xml(res_hv, suite_name="ProofGate.HeatVendiPeakTimeGate")
            assert_kural3_hv(j_txt)
            print(j_txt)
        else:
            out_j = json.dumps(res_hv, indent=2, ensure_ascii=False)
            assert_kural3_hv(out_j)
            print(out_j)
        return 0 if res_hv.get("verdict") == "ACCEPT" else 1

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
