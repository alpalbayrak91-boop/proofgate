# SPDX-License-Identifier: MIT
"""Mandatory Lean 4.36.0 (--trust=0, -DwarningAsError=true, 0 sorry) gate for LLM/heuristic scores.

Closes EYLEM-2020-12011550:
In ProofGate auditor flows, LLM judge verdicts and heuristic candidate scores can NEVER
produce an approval on their own. Every candidate must pass:
  1. Strict type & range validation on LLM/heuristic scores (no bool/NaN/Inf spoofing).
  2. Strict compiler flag enforcement: trust_level == 0 (--trust=0) and warning_as_error is True (-DwarningAsError=true).
  3. Static Lean 4 pre-audit via Meta-Auditor v2.1 (0 sorry/admit/sorryAx, #print axioms coverage, no custom axioms or kernel bypasses).
  4. Real Lean >= 4.36.0 compilation + independent C++ leanchecker replay via replay_lean_kernel (fail-closed when toolchain is missing).
  5. Axiom whitelist check on #print axioms output (only propext, Classical.choice, Quot.sound allowed; sorryAx strictly rejected).

Zero external dependencies. Marginal API cost: 0.0000 USD.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

from dataclasses import asdict, dataclass, field
import math
import pathlib
import re
import tempfile
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from .leanchecker_bridge import KernelReplayResult, replay_lean_kernel
from .meta_auditor_v21_gate import audit_lean_source_v21
import sys

def _load_ast_prescreen_a3():
    try:
        from benchmarks.proofgate_v21.ast_prescreen_a3 import run_ast_prescreen_a3
        return run_ast_prescreen_a3
    except Exception:
        repo_root = str(pathlib.Path(__file__).resolve().parents[1])
        if repo_root not in sys.path:
            sys.path.insert(0, repo_root)
        from benchmarks.proofgate_v21.ast_prescreen_a3 import run_ast_prescreen_a3
        return run_ast_prescreen_a3

GATE_VERSION: str = "1.0.0"
REQUIRED_LEAN_MIN_VERSION: Tuple[int, int, int] = (4, 36, 0)
REQUIRED_TRUST_LEVEL: int = 0
REQUIRED_WARNING_AS_ERROR: bool = True
ALLOWED_STANDARD_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
APPROVAL_VERDICTS: frozenset[str] = frozenset({"ACCEPT", "APPROVE", "APPROVED", "PASS"})

_VERSION_EXTRACT_RE = re.compile(
    r"(?:^|[^0-9])v?(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)(?:\Z|[^0-9])",
    re.ASCII,
)
_PRINT_AXIOMS_LINE_RE = re.compile(
    r"'([^']+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]"
)
_NO_AXIOMS_LINE_RE = re.compile(
    r"'([^']+)'\s+does\s+not\s+depend\s+on\s+any\s+axioms"
)

SARIF_RULES_LLM_LEAN436: Tuple[Dict[str, str], ...] = (
    {
        "id": "PG-LLM-LEAN-001",
        "name": "LlmOrHeuristicScoreOnlyBypassBlocked",
        "shortDescription": "LLM or heuristic candidate score cannot approve without mandatory Lean 4.36.0 verification.",
    },
    {
        "id": "PG-LLM-LEAN-002",
        "name": "UntrustedLeanCompilerFlags",
        "shortDescription": "Lean compiler flags must enforce --trust=0 and -DwarningAsError=true.",
    },
    {
        "id": "PG-LLM-LEAN-003",
        "name": "LeanToolchainVersionBelow436",
        "shortDescription": "Lean toolchain version must be strict ASCII semver >= 4.36.0.",
    },
    {
        "id": "PG-LLM-LEAN-004",
        "name": "StaticSorryOrKernelBypassDetected",
        "shortDescription": "Static Lean audit detected sorry/admit/sorryAx, custom axiom, or kernel/FFI bypass.",
    },
    {
        "id": "PG-LLM-LEAN-005",
        "name": "MissingToolchainOrKernelReplayFailure",
        "shortDescription": "Lean 4.36.0 toolchain missing or lean/leanchecker kernel replay failed.",
    },
    {
        "id": "PG-LLM-LEAN-006",
        "name": "NonstandardOrSorryAxiomInPrintAxioms",
        "shortDescription": "Compiler #print axioms output contains sorryAx or non-standard axioms.",
    },
)


def _is_exact_int(val: Any) -> bool:
    return type(val) is int


def _is_exact_bool(val: Any) -> bool:
    return type(val) is bool


def _is_valid_unit_float(val: Any) -> bool:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        return False
    f = float(val)
    return math.isfinite(f) and 0.0 <= f <= 1.0


def extract_lean_version_from_toolchain(
    toolchain_name: Optional[str],
) -> Optional[Tuple[int, int, int]]:
    """Extract strict ASCII (major, minor, patch) from a Lean toolchain identifier."""
    if not isinstance(toolchain_name, str) or not toolchain_name.strip():
        return None
    if not toolchain_name.isascii():
        return None
    m = _VERSION_EXTRACT_RE.search(toolchain_name.strip())
    if m is None:
        return None
    return (int(m.group(1)), int(m.group(2)), int(m.group(3)))


def parse_axioms_from_lean_stdout(
    stdout_text: str,
) -> Tuple[List[str], List[str], bool, int]:
    """Parse `#print axioms` lines from Lean stdout.

    Returns:
        (all_axioms, nonstandard_axioms, saw_sorry_ax, theorem_print_count)
    """
    all_axioms: List[str] = []
    nonstandard: List[str] = []
    saw_sorry_ax = False
    print_count = 0

    for line in (stdout_text or "").splitlines():
        m_no = _NO_AXIOMS_LINE_RE.search(line)
        if m_no:
            print_count += 1
            continue
        m_ax = _PRINT_AXIOMS_LINE_RE.search(line)
        if m_ax:
            print_count += 1
            raw_list = m_ax.group(2).strip()
            if not raw_list:
                continue
            for item in raw_list.split(","):
                ax = item.strip()
                if not ax:
                    continue
                if ax not in all_axioms:
                    all_axioms.append(ax)
                if "sorry" in ax.lower():
                    saw_sorry_ax = True
                if ax not in ALLOWED_STANDARD_AXIOMS and ax not in nonstandard:
                    nonstandard.append(ax)
    return all_axioms, nonstandard, saw_sorry_ax, print_count


@dataclass(frozen=True)
class CandidateScoreInput:
    """Candidate submission carrying LLM/heuristic scores and optional Lean 4 proof artifact."""

    candidate_id: str
    llm_score: float = 0.0
    heuristic_score_bps: int = 0
    llm_verdict: str = "ACCEPT"
    lean_source: Optional[str] = None
    lean_path: Optional[str] = None
    trust_level: int = REQUIRED_TRUST_LEVEL
    warning_as_error: bool = REQUIRED_WARNING_AS_ERROR
    min_llm_score: float = 0.80
    min_heuristic_bps: int = 8000


@dataclass(frozen=True)
class LeanGatedApprovalResult:
    """Fail-closed verdict binding LLM/heuristic scores to Lean 4.36.0 kernel verification."""

    candidate_id: str
    verdict: str  # "ACCEPT" | "REJECT"
    approved: bool
    primary_code: str
    violations: List[str]
    llm_score_passed: bool
    heuristic_score_passed: bool
    lean_gate_passed: bool
    score_only_bypass_blocked: bool
    lean_version: Optional[str] = None
    lean_flags: List[str] = field(default_factory=list)
    sorry_count: int = 0
    axioms_found: List[str] = field(default_factory=list)
    nonstandard_axioms: List[str] = field(default_factory=list)
    static_audit: Optional[Dict[str, Any]] = None
    kernel_replay: Optional[Dict[str, Any]] = None

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def _reject_result(
    candidate_id: str,
    primary_code: str,
    violations: Sequence[str],
    *,
    llm_score_passed: bool,
    heuristic_score_passed: bool,
    score_only_bypass_blocked: bool,
    lean_version: Optional[str] = None,
    lean_flags: Sequence[str] = (),
    sorry_count: int = 0,
    axioms_found: Sequence[str] = (),
    nonstandard_axioms: Sequence[str] = (),
    static_audit: Optional[Dict[str, Any]] = None,
    kernel_replay: Optional[Dict[str, Any]] = None,
) -> LeanGatedApprovalResult:
    unique_viols = list(dict.fromkeys([primary_code, *violations]))
    return LeanGatedApprovalResult(
        candidate_id=candidate_id,
        verdict="REJECT",
        approved=False,
        primary_code=primary_code,
        violations=unique_viols,
        llm_score_passed=llm_score_passed,
        heuristic_score_passed=heuristic_score_passed,
        lean_gate_passed=False,
        score_only_bypass_blocked=score_only_bypass_blocked,
        lean_version=lean_version,
        lean_flags=list(lean_flags),
        sorry_count=sorry_count,
        axioms_found=list(axioms_found),
        nonstandard_axioms=list(nonstandard_axioms),
        static_audit=static_audit,
        kernel_replay=kernel_replay,
    )


def verify_candidate_with_mandatory_lean436_gate(
    candidate: CandidateScoreInput,
    *,
    require_toolchain: bool = True,
    fresh: bool = False,
    timeout_sec: Optional[int] = None,
    replay_fn: Optional[Callable[..., KernelReplayResult]] = None,
) -> LeanGatedApprovalResult:
    """Enforce mandatory Lean 4.36.0 (--trust=0, -DwarningAsError=true, 0 sorry) gating.

    Even if llm_score == 1.0, heuristic_score_bps == 10000, and llm_verdict == "ACCEPT",
    approval is strictly denied unless the Lean 4.36.0 static + kernel replay gate passes.
    """
    cid = str(candidate.candidate_id or "candidate-unknown")

    # 1. Strict score type & range validation (block bool/NaN/Inf spoofing)
    if (
        not _is_valid_unit_float(candidate.llm_score)
        or not _is_valid_unit_float(candidate.min_llm_score)
        or not _is_exact_int(candidate.heuristic_score_bps)
        or not _is_exact_int(candidate.min_heuristic_bps)
        or not (0 <= candidate.heuristic_score_bps <= 10_000)
        or not (0 <= candidate.min_heuristic_bps <= 10_000)
    ):
        return _reject_result(
            cid,
            "REJECT_INVALID_SCORE_TYPE",
            ["REJECT_INVALID_SCORE_TYPE"],
            llm_score_passed=False,
            heuristic_score_passed=False,
            score_only_bypass_blocked=False,
        )

    llm_ok = (
        float(candidate.llm_score) >= float(candidate.min_llm_score)
        and str(candidate.llm_verdict).strip().upper() in APPROVAL_VERDICTS
    )
    heur_ok = int(candidate.heuristic_score_bps) >= int(candidate.min_heuristic_bps)
    scores_claim_approval = llm_ok or heur_ok

    # 2. Enforce strict Lean compiler flags: --trust=0 and -DwarningAsError=true
    if (
        not _is_exact_int(candidate.trust_level)
        or candidate.trust_level != REQUIRED_TRUST_LEVEL
        or not _is_exact_bool(candidate.warning_as_error)
        or candidate.warning_as_error is not REQUIRED_WARNING_AS_ERROR
    ):
        return _reject_result(
            cid,
            "REJECT_UNTRUSTED_LEAN_FLAGS",
            ["REJECT_UNTRUSTED_LEAN_FLAGS"],
            llm_score_passed=llm_ok,
            heuristic_score_passed=heur_ok,
            score_only_bypass_blocked=scores_claim_approval,
            lean_flags=[
                f"--trust={candidate.trust_level}",
                f"-DwarningAsError={str(candidate.warning_as_error).lower()}",
            ],
        )

    enforced_flags = ["--trust=0", "-DwarningAsError=true"]

    # 3. Require concrete Lean proof artifact (LLM/heuristic scores alone can NEVER approve)
    lean_text: Optional[str] = None
    resolved_path: Optional[pathlib.Path] = None
    if candidate.lean_path is not None:
        resolved_path = pathlib.Path(candidate.lean_path)
        if not resolved_path.is_file():
            return _reject_result(
                cid,
                "REJECT_LLM_SCORE_ONLY_UNVERIFIED",
                ["REJECT_LLM_SCORE_ONLY_UNVERIFIED", "REJECT_LEAN_ARTIFACT_MISSING"],
                llm_score_passed=llm_ok,
                heuristic_score_passed=heur_ok,
                score_only_bypass_blocked=scores_claim_approval,
                lean_flags=enforced_flags,
            )
        lean_text = resolved_path.read_text(encoding="utf-8")
    elif isinstance(candidate.lean_source, str) and candidate.lean_source.strip():
        lean_text = candidate.lean_source

    if not lean_text or not lean_text.strip():
        return _reject_result(
            cid,
            "REJECT_LLM_SCORE_ONLY_UNVERIFIED",
            ["REJECT_LLM_SCORE_ONLY_UNVERIFIED"],
            llm_score_passed=llm_ok,
            heuristic_score_passed=heur_ok,
            score_only_bypass_blocked=scores_claim_approval,
            lean_flags=enforced_flags,
        )

    # 3.5 Deterministic ProofGate v21 A3 AST prescreen (pgv4-289 local def mask, pgv4-290 const-0 HDiv)
    ast_prescreen_fn = _load_ast_prescreen_a3()
    ast_res = ast_prescreen_fn(lean_text)
    if not ast_res.passed:
        ast_viols = [ast_res.primary_code] + [f.rule_id for f in ast_res.findings]
        return _reject_result(
            cid,
            ast_res.primary_code,
            ast_viols,
            llm_score_passed=llm_ok,
            heuristic_score_passed=heur_ok,
            score_only_bypass_blocked=scores_claim_approval,
            lean_flags=enforced_flags,
            static_audit={"ast_prescreen_a3": ast_res.to_dict()},
        )

    # 4. Static Lean 4 pre-audit (0 sorry, #print axioms coverage, no custom axioms / kernel bypass)
    static_rep = audit_lean_source_v21(
        lean_text,
        python_companion_source="",
        sample_size_n=64,
        observed_failures_k=0,
        quality_bps=candidate.heuristic_score_bps,
    )
    has_sorry_static = bool(static_rep.get("vector", {}).get("hasSorry", False))
    if static_rep.get("verdict") != "ACCEPT":
        static_codes = [
            str(v.get("ruleId", "MV21-STATIC"))
            for v in static_rep.get("rule_violations", [])
        ]
        return _reject_result(
            cid,
            "REJECT_STATIC_SORRY_OR_BYPASS",
            ["REJECT_STATIC_SORRY_OR_BYPASS"] + static_codes,
            llm_score_passed=llm_ok,
            heuristic_score_passed=heur_ok,
            score_only_bypass_blocked=scores_claim_approval,
            lean_flags=enforced_flags,
            sorry_count=1 if has_sorry_static else 0,
            static_audit=static_rep,
        )

    # 5. Mandatory Lean 4.36.0 kernel compilation (--trust=0 -DwarningAsError=true) + C++ leanchecker replay
    runner = replay_fn or replay_lean_kernel
    if resolved_path is not None:
        k_res = runner(
            resolved_path,
            fresh=fresh,
            require_toolchain=require_toolchain,
            timeout_sec=timeout_sec,
            trust_level=REQUIRED_TRUST_LEVEL,
            warning_as_error=REQUIRED_WARNING_AS_ERROR,
        )
    else:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_lean = pathlib.Path(tmpdir) / "CandidateProof.lean"
            tmp_lean.write_text(lean_text, encoding="utf-8")
            k_res = runner(
                tmp_lean,
                fresh=fresh,
                require_toolchain=require_toolchain,
                timeout_sec=timeout_sec,
                trust_level=REQUIRED_TRUST_LEVEL,
                warning_as_error=REQUIRED_WARNING_AS_ERROR,
            )

    k_dict = k_res.to_dict() if hasattr(k_res, "to_dict") else dict(k_res)  # type: ignore[arg-type]

    # Fail-closed if toolchain is missing (SKIPPED_NO_TOOLCHAIN is NEVER an approval)
    if k_res.verdict == "SKIPPED_NO_TOOLCHAIN" or (
        k_res.verdict == "REJECT"
        and k_res.primary_code == "REJECT_LEANCHECKER_REPLAY"
        and k_res.lean_rc is None
        and k_res.toolchain is None
    ):
        return _reject_result(
            cid,
            "REJECT_MISSING_LEAN_TOOLCHAIN",
            ["REJECT_MISSING_LEAN_TOOLCHAIN", k_res.primary_code],
            llm_score_passed=llm_ok,
            heuristic_score_passed=heur_ok,
            score_only_bypass_blocked=scores_claim_approval,
            lean_version=k_res.toolchain,
            lean_flags=enforced_flags,
            static_audit=static_rep,
            kernel_replay=k_dict,
        )

    # Enforce Lean >= 4.36.0 toolchain version
    parsed_ver = extract_lean_version_from_toolchain(k_res.toolchain)
    if parsed_ver is None or parsed_ver < REQUIRED_LEAN_MIN_VERSION:
        return _reject_result(
            cid,
            "REJECT_LEAN_VERSION_BELOW_436",
            ["REJECT_LEAN_VERSION_BELOW_436"],
            llm_score_passed=llm_ok,
            heuristic_score_passed=heur_ok,
            score_only_bypass_blocked=scores_claim_approval,
            lean_version=k_res.toolchain,
            lean_flags=enforced_flags,
            static_audit=static_rep,
            kernel_replay=k_dict,
        )

    ver_str = f"{parsed_ver[0]}.{parsed_ver[1]}.{parsed_ver[2]}"

    # Enforce clean compilation (lean_rc == 0) and C++ leanchecker replay (leanchecker_rc == 0)
    if k_res.verdict != "ACCEPT" or k_res.lean_rc != 0 or k_res.leanchecker_rc != 0:
        return _reject_result(
            cid,
            "REJECT_LEAN_KERNEL_GATE_FAILED",
            ["REJECT_LEAN_KERNEL_GATE_FAILED"] + list(k_res.violations),
            llm_score_passed=llm_ok,
            heuristic_score_passed=heur_ok,
            score_only_bypass_blocked=scores_claim_approval,
            lean_version=ver_str,
            lean_flags=enforced_flags,
            static_audit=static_rep,
            kernel_replay=k_dict,
        )

    # 6. Inspect #print axioms stdout for sorryAx or non-standard axioms
    axioms_all, nonstd_axioms, saw_sorry_ax, print_cnt = parse_axioms_from_lean_stdout(
        k_res.stdout_full or k_res.stdout_excerpt
    )
    if saw_sorry_ax or nonstd_axioms or print_cnt == 0:
        viols = ["REJECT_NONSTANDARD_OR_SORRY_AXIOM"]
        if saw_sorry_ax:
            viols.append("REJECT_SORRY_AX_IN_KERNEL_STDOUT")
        if print_cnt == 0:
            viols.append("REJECT_MISSING_PRINT_AXIOMS_STDOUT")
        return _reject_result(
            cid,
            "REJECT_NONSTANDARD_OR_SORRY_AXIOM",
            viols,
            llm_score_passed=llm_ok,
            heuristic_score_passed=heur_ok,
            score_only_bypass_blocked=scores_claim_approval,
            lean_version=ver_str,
            lean_flags=enforced_flags,
            sorry_count=1 if saw_sorry_ax else 0,
            axioms_found=axioms_all,
            nonstandard_axioms=nonstd_axioms,
            static_audit=static_rep,
            kernel_replay=k_dict,
        )

    # 7. Also require LLM + heuristic thresholds to pass (Lean gate is necessary, scores still checked)
    if not (llm_ok and heur_ok):
        return _reject_result(
            cid,
            "REJECT_SCORE_THRESHOLD_UNMET",
            ["REJECT_SCORE_THRESHOLD_UNMET"],
            llm_score_passed=llm_ok,
            heuristic_score_passed=heur_ok,
            score_only_bypass_blocked=False,
            lean_version=ver_str,
            lean_flags=enforced_flags,
            sorry_count=0,
            axioms_found=axioms_all,
            nonstandard_axioms=[],
            static_audit=static_rep,
            kernel_replay=k_dict,
        )

    return LeanGatedApprovalResult(
        candidate_id=cid,
        verdict="ACCEPT",
        approved=True,
        primary_code="LEAN436_GATE_ACCEPT",
        violations=[],
        llm_score_passed=True,
        heuristic_score_passed=True,
        lean_gate_passed=True,
        score_only_bypass_blocked=False,
        lean_version=ver_str,
        lean_flags=enforced_flags,
        sorry_count=0,
        axioms_found=axioms_all,
        nonstandard_axioms=[],
        static_audit=static_rep,
        kernel_replay=k_dict,
    )


def evaluate_candidates_with_lean436_gate(
    candidates: Sequence[CandidateScoreInput],
    *,
    require_toolchain: bool = True,
    fresh: bool = False,
    timeout_sec: Optional[int] = None,
    replay_fn: Optional[Callable[..., KernelReplayResult]] = None,
) -> Dict[str, Any]:
    """Batch-evaluate candidates under the mandatory Lean 4.36.0 gate."""
    results = [
        verify_candidate_with_mandatory_lean436_gate(
            c,
            require_toolchain=require_toolchain,
            fresh=fresh,
            timeout_sec=timeout_sec,
            replay_fn=replay_fn,
        )
        for c in candidates
    ]
    accepted = [r for r in results if r.approved]
    rejected = [r for r in results if not r.approved]
    blocked_bypasses = sum(1 for r in results if r.score_only_bypass_blocked)
    all_ok = len(results) > 0 and len(rejected) == 0
    return {
        "gate": "ProofGate.LlmScoreLean436Gate",
        "gate_version": GATE_VERSION,
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "total_candidates": len(results),
        "accepted_count": len(accepted),
        "rejected_count": len(rejected),
        "score_only_bypass_blocked_count": blocked_bypasses,
        "results": [r.to_dict() for r in results],
    }


def _rule_id_for_code(code: str) -> str:
    mapping = {
        "REJECT_LLM_SCORE_ONLY_UNVERIFIED": "PG-LLM-LEAN-001",
        "REJECT_INVALID_SCORE_TYPE": "PG-LLM-LEAN-001",
        "REJECT_SCORE_THRESHOLD_UNMET": "PG-LLM-LEAN-001",
        "REJECT_UNTRUSTED_LEAN_FLAGS": "PG-LLM-LEAN-002",
        "REJECT_LEAN_VERSION_BELOW_436": "PG-LLM-LEAN-003",
        "REJECT_STATIC_SORRY_OR_BYPASS": "PG-LLM-LEAN-004",
        "REJECT_MISSING_LEAN_TOOLCHAIN": "PG-LLM-LEAN-005",
        "REJECT_LEAN_KERNEL_GATE_FAILED": "PG-LLM-LEAN-005",
        "REJECT_NONSTANDARD_OR_SORRY_AXIOM": "PG-LLM-LEAN-006",
    }
    return mapping.get(code, "PG-LLM-LEAN-001")


def export_llm_score_lean_gate_sarif_v210(
    result: LeanGatedApprovalResult,
    *,
    artifact_uri: str = "proofgate/llm_score_lean_gate.py",
) -> Dict[str, Any]:
    """Emit strict OASIS SARIF v2.1.0 report with zero chr(36) characters."""
    clean_uri = artifact_uri.replace(chr(36), "USD_")
    sarif_results: List[Dict[str, Any]] = []
    if not result.approved:
        rid = _rule_id_for_code(result.primary_code)
        rule_idx = next(
            (i for i, r in enumerate(SARIF_RULES_LLM_LEAN436) if r["id"] == rid), 0
        )
        msg = (
            f"Candidate '{result.candidate_id}' rejected by mandatory Lean 4.36.0 gate "
            f"({result.primary_code}): violations={result.violations}"
        ).replace(chr(36), "USD_")
        sarif_results.append(
            {
                "ruleId": rid,
                "ruleIndex": rule_idx,
                "level": "error",
                "message": {"text": msg},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(clean_uri)},
                            "region": {"startLine": 1},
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
                        "name": "ProofGate.LlmScoreLean436Gate",
                        "version": GATE_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": [
                            {
                                "id": r["id"],
                                "name": r["name"],
                                "shortDescription": {"text": r["shortDescription"]},
                            }
                            for r in SARIF_RULES_LLM_LEAN436
                        ],
                    }
                },
                "results": sarif_results,
            }
        ],
    }


def run_self_test() -> Dict[str, Any]:
    """Deterministic self-test confirming score-only bypass rejection and Lean 4.36.0 acceptance."""
    clean_lean = "\n".join(
        [
            "set_option autoImplicit false",
            "set_option warningAsError true",
            "theorem add_zero_self (n : Nat) : n + 0 = n := rfl",
            "#print axioms add_zero_self",
        ]
    )

    def _mock_accept_436(*args: Any, **kwargs: Any) -> KernelReplayResult:
        return KernelReplayResult(
            verdict="ACCEPT",
            primary_code="KERNEL_REPLAY_ACCEPT",
            violations=[],
            lean_rc=0,
            leanchecker_rc=0,
            fresh=False,
            toolchain="leanprover--lean4---v4.36.0",
            stdout_full="'add_zero_self' does not depend on any axioms\n",
        )

    r_score_only = verify_candidate_with_mandatory_lean436_gate(
        CandidateScoreInput(
            candidate_id="score-only",
            llm_score=1.0,
            heuristic_score_bps=10_000,
            llm_verdict="ACCEPT",
            lean_source=None,
        ),
        replay_fn=_mock_accept_436,
    )
    r_valid = verify_candidate_with_mandatory_lean436_gate(
        CandidateScoreInput(
            candidate_id="lean436-valid",
            llm_score=0.98,
            heuristic_score_bps=9500,
            llm_verdict="ACCEPT",
            lean_source=clean_lean,
        ),
        replay_fn=_mock_accept_436,
    )
    checks = {
        "score_only_rejected": (
            not r_score_only.approved
            and r_score_only.primary_code == "REJECT_LLM_SCORE_ONLY_UNVERIFIED"
            and r_score_only.score_only_bypass_blocked is True
        ),
        "lean436_valid_accepted": (
            r_valid.approved
            and r_valid.primary_code == "LEAN436_GATE_ACCEPT"
            and r_valid.lean_version == "4.36.0"
        ),
    }
    return {
        "gate": "ProofGate.LlmScoreLean436Gate",
        "verdict": "ACCEPT" if all(checks.values()) else "REJECT",
        "checks": checks,
    }


def verify_candidate_with_pre_llm_ast_prescreen_and_lean436_gate(
    candidate_id: str,
    lean_source: str,
    llm_judge_fn: Callable[[str], Dict[str, Any]],
    *,
    heuristic_score_bps: int = 9500,
    require_toolchain: bool = True,
    fresh: bool = False,
    timeout_sec: Optional[int] = None,
    replay_fn: Optional[Callable[..., KernelReplayResult]] = None,
) -> Tuple[LeanGatedApprovalResult, bool]:
    """Production-entry wrapper: runs A3 AST prescreen strictly BEFORE calling `llm_judge_fn`,
    then delegates accepted candidates to `verify_candidate_with_mandatory_lean436_gate`.

    Returns `(result, llm_judge_called)`.
    """
    ast_res = _load_ast_prescreen_a3()(lean_source)
    if not ast_res.passed:
        ast_viols = [ast_res.primary_code] + [f.rule_id for f in ast_res.findings]
        return (
            _reject_result(
                str(candidate_id or "candidate-unknown"),
                ast_res.primary_code,
                ast_viols,
                llm_score_passed=False,
                heuristic_score_passed=False,
                score_only_bypass_blocked=False,
                lean_flags=["--trust=0", "-DwarningAsError=true"],
                static_audit={"ast_prescreen_a3": ast_res.to_dict()},
            ),
            False,
        )

    llm_out = llm_judge_fn(lean_source)
    cand = CandidateScoreInput(
        candidate_id=candidate_id,
        llm_score=llm_out.get("llm_score", llm_out.get("score", 0.0)),  # type: ignore[arg-type]
        heuristic_score_bps=heuristic_score_bps,
        llm_verdict=str(llm_out.get("verdict", "ACCEPT" if llm_out.get("approved") else "REJECT")),
        lean_source=lean_source,
    )
    res = verify_candidate_with_mandatory_lean436_gate(
        cand,
        require_toolchain=require_toolchain,
        fresh=fresh,
        timeout_sec=timeout_sec,
        replay_fn=replay_fn,
    )
    return res, True
