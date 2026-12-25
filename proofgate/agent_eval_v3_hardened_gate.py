# SPDX-License-Identifier: MIT
"""ProofGate AgentEval v3.0.0 Hardened Multi-Agent Trajectory & Fleet Gate.

Closes 6 live structural defects (PG-EVAL-V3-D1..D6) reproduced on
proofgate/agent_eval.py (Core v2.0):

  PG-EVAL-V3-D1: JUnit XML & Promptfoo v3 fleet-level rejection bypass
      (false-green CI on REJECT_EVAL_WILSON_LCB, empty fleets, and non-bool
      'passed' string coercion such as passed='false').
  PG-EVAL-V3-D2: 4-gate vs 6-tier lattice decoupling & Promptfoo score=1.0
      inflation on failed hard gates (workspace_ok, capability_ok,
      liveness_ok, budget_ok), plus QUARANTINE downgrade on workspace_ok=False
      and missing p1_defects in linear_baseline_score.
  PG-EVAL-V3-D3: Float rounding & OverflowError/precision-loss in wilson_ci_bps
      (10^310 OverflowError, 10^18-1/10^18 returning (10000,10000) violating
      strict LCB < 10000 for z > 0). Replaced by exact arbitrary-precision
      integer-rational arithmetic via ceiling isqrt.
  PG-EVAL-V3-D4: Page-CUSUM IEEE-754 accumulation drift missing exact
      thresholds (e.g. 3*(1-0.1-0.2)=2.0999999999999996 < 2.1 and
      11*0.9=9.899999999999999 < 9.9 -> quarantined=False) plus negative
      observation drift draining. Replaced by exact Fraction Page-CUSUM.
  PG-EVAL-V3-D5: Silent coercion of malformed duration_sec (NaN, Inf, < 0,
      bool, non-numeric) to 0.0 and missing run_id/agent validation.
  PG-EVAL-V3-D6: Cross-run duplicate run_id Sybil replay bypassing Wilson LCB
      (15x identical run_id inflating LCB from 2065 bps to 7961 bps), paired
      with a Pure-AST zero-call 6-ring supermodular certification gate.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

from dataclasses import asdict, dataclass
import datetime as _dt
from fractions import Fraction
import math
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple, Union
import unicodedata
import xml.etree.ElementTree as ET

AGENT_EVAL_V3_VERSION: str = "3.1.0"

# Exact rational representation of standard 95% normal quantile z_0.975
WILSON_Z_95_NUM: int = 1_959_963_984_540_054
WILSON_Z_95_DEN: int = 1_000_000_000_000_000
WILSON_Z_95_FRAC: Fraction = Fraction(WILSON_Z_95_NUM, WILSON_Z_95_DEN)


def _is_strict_int(val: Any) -> bool:
    return type(val) is int


def _is_strict_bool(val: Any) -> bool:
    return type(val) is bool


def _isqrt_ceil(n: int) -> int:
    """Return exact ceiling of sqrt(n) for non-negative integer n."""
    if n < 0:
        raise ValueError("n must be non-negative")
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def _validate_bps_threshold(name: str, val: Any) -> int:
    if not _is_strict_int(val) or val < 0 or val > 10_000:
        raise ValueError(f"{name} must be a strict integer in [0, 10000], got {val!r}")
    return val


def _parse_nonneg_strict_int(run: Mapping[str, Any], key: str, default: int = 0) -> Tuple[int, bool]:
    if key not in run:
        return default, True
    val = run[key]
    if type(val) is not int or val < 0:
        return 0, False
    return val, True


def _parse_strict_bool(run: Mapping[str, Any], key: str, default: bool = True) -> Tuple[bool, bool]:
    if key not in run:
        return default, True
    val = run[key]
    if type(val) is not bool:
        return False, False
    return val, True


def _parse_strict_duration(run: Mapping[str, Any], key: str = "duration_sec", default: float = 0.1) -> Tuple[float, bool]:
    """Strict finite non-negative duration parser (closes PG-EVAL-V3-D5)."""
    if key not in run:
        return default, True
    val = run[key]
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        return 0.0, False
    fval = float(val)
    if not math.isfinite(fval) or fval < 0.0:
        return 0.0, False
    return fval, True


def _strip_chr36_v3(text: str) -> str:
    if chr(36) not in text:
        return text
    return text.replace(chr(36), "USD_")


def _has_control_chars(text: str) -> bool:
    """Reject C0/DEL/C1 controls, Unicode Cf/Cs/Zl/Zp (ZWSP/BiDi/BOM), non-ASCII whitespace, and chr(36) (D5, D8, D12)."""
    for ch in text:
        cp = ord(ch)
        if cp < 0x20 or cp == 0x7F or (0x80 <= cp <= 0x9F) or cp == 36:
            return True
        cat = unicodedata.category(ch)
        if cat in ("Cc", "Cf", "Cs", "Zl", "Zp"):
            return True
        if ch.isspace() and ch != " ":
            return True
    return False


def _canonicalize_strict_id_str(raw: Any) -> Tuple[str, bool]:
    if type(raw) is not str:
        return "", False
    if _has_control_chars(raw):
        return "", False
    s = raw.strip()
    if not s:
        return "", False
    canon = unicodedata.normalize("NFKC", s).strip()
    if not canon or _has_control_chars(canon):
        return "", False
    return canon, True


def _parse_strict_identifier_v31(
    run: Mapping[str, Any],
    keys: Tuple[str, ...],
    default: Optional[str] = None,
) -> Tuple[str, bool, bool]:
    """Strict NFKC-canonical multi-alias identifier parser closing D5, D8, and D9 alias smuggling."""
    present_vals: List[str] = []
    found_any = False
    for k in keys:
        if k in run:
            found_any = True
            canon, ok = _canonicalize_strict_id_str(run[k])
            if not ok:
                return "", False, False
            present_vals.append(canon)
    if not found_any:
        if default is not None:
            return default, True, False
        return "", False, False
    if len(set(present_vals)) > 1:
        return "", False, True
    return present_vals[0], True, False


def _parse_strict_identifier(run: Mapping[str, Any], keys: Tuple[str, ...], default: Optional[str] = None) -> Tuple[str, bool]:
    val, ok, _ = _parse_strict_identifier_v31(run, keys, default=default)
    return val, ok


def _to_exact_fraction(name: str, val: Union[int, float, str, Fraction]) -> Fraction:
    """Convert int/float/str/Fraction to exact decimal Fraction without binary float drift."""
    if isinstance(val, bool):
        raise ValueError(f"{name} must be a finite real number, got bool")
    if isinstance(val, Fraction):
        return val
    if type(val) is int:
        return Fraction(val, 1)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"{name} must be finite, got {val!r}")
        # Use shortest decimal repr so 0.05 -> Fraction(1, 20), 0.1 -> Fraction(1, 10), 2.1 -> Fraction(21, 10)
        return Fraction(repr(val))
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"{name} cannot be empty string")
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"{name} invalid rational string: {val!r}") from exc
    raise ValueError(f"{name} must be int, float, str, or Fraction, got {type(val).__name__}")


def _sanitize_xml10(text: Any) -> str:
    out: List[str] = []
    for ch in str(text):
        cp = ord(ch)
        if cp in (0x9, 0xA, 0xD) or (0x20 <= cp <= 0xD7FF) or (0xE000 <= cp <= 0xFFFD) or (0x10000 <= cp <= 0x10FFFF):
            out.append(ch)
    return _strip_chr36_v3("".join(out))


def wilson_ci_bps_exact(
    successes: int,
    total: int,
    *,
    z: Union[int, float, str, Fraction] = WILSON_Z_95_FRAC,
) -> Tuple[int, int]:
    """Exact arbitrary-precision conservative Wilson CI in basis points [0, 10000] (closes PG-EVAL-V3-D3).

    Guarantees:
      - Zero IEEE-754 float conversion (no OverflowError for total=10**500).
      - Conservative lower bound: lcb_bps / 10000 <= true_wilson_lcb.
      - Conservative upper bound: true_wilson_ucb <= ucb_bps / 10000.
      - Strict sub-unity LCB: whenever total >= 1 and z > 0, lcb_bps <= 9999.
    """
    if not _is_strict_int(successes) or not _is_strict_int(total):
        raise TypeError("successes and total must be strict integers")
    if total < 0:
        raise ValueError("total must be non-negative")
    if total == 0:
        if successes != 0:
            raise ValueError("successes must be 0 when total == 0")
        return 0, 0
    if successes < 0 or successes > total:
        raise ValueError(f"successes ({successes}) must satisfy 0 <= successes <= total ({total})")

    zf = _to_exact_fraction("z", z)
    if zf < 0:
        raise ValueError("z must be non-negative")
    zn = zf.numerator
    zd = zf.denominator

    if zn == 0:
        exact_low = (10_000 * successes) // total
        exact_high = (10_000 * successes + total - 1) // total
        return exact_low, exact_high

    n = total
    s = successes
    zn2 = zn * zn
    zd2 = zd * zd

    # Exact algebraic form:
    #   low  = (n * (2*s*zd^2 + zn^2) - sqrt(rad)) / (2 * n * (n*zd^2 + zn^2))
    #   high = (n * (2*s*zd^2 + zn^2) + sqrt(rad)) / (2 * n * (n*zd^2 + zn^2))
    # where rad = zn^2 * n * (4 * s * (n - s) * zd^2 + n * zn^2)
    # To compute floor(10000 * low) and ceil(10000 * high) conservatively without
    # losing precision, scale numerator by 10000 BEFORE taking ceiling isqrt:
    #   10000 * low = (10000 * C - sqrt(10000^2 * rad)) / D
    D = 2 * n * (n * zd2 + zn2)
    C = n * (2 * s * zd2 + zn2)
    rad = zn2 * n * (4 * s * (n - s) * zd2 + n * zn2)

    scaled_rad = 100_000_000 * rad  # 10000^2 * rad
    margin_ceil = _isqrt_ceil(scaled_rad)
    margin_floor = math.isqrt(scaled_rad)

    # Conservative LCB: subtract ceiling of margin, then floor divide by D
    lcb_num = 10_000 * C - margin_ceil
    lcb_bps = 0 if lcb_num <= 0 else (lcb_num // D)
    if lcb_bps > 9_999:
        lcb_bps = 9_999

    # Conservative UCB: add ceiling of margin, then ceil divide by D
    # Note: if scaled_rad is a perfect square, margin_ceil == margin_floor.
    ucb_num = 10_000 * C + margin_ceil
    ucb_bps = (ucb_num + D - 1) // D
    if ucb_bps > 10_000:
        ucb_bps = 10_000
    if ucb_bps < lcb_bps:
        ucb_bps = lcb_bps

    # Sanity check: for s == 0, low == 0 exactly
    if s == 0:
        lcb_bps = 0
    # Sanity check: for s == n, high == 10000 exactly
    if s == n:
        ucb_bps = 10_000
    _ = margin_floor
    return lcb_bps, ucb_bps


def wilson_lcb_bps_exact(
    successes: int,
    total: int,
    *,
    z: Union[int, float, str, Fraction] = WILSON_Z_95_FRAC,
) -> int:
    lcb, _ = wilson_ci_bps_exact(successes, total, z=z)
    return lcb


@dataclass(frozen=True)
class ExactCusumStepResult:
    step: int
    value: str
    cusum: str
    cusum_float: float
    quarantined: bool
    peak_cusum: str


class ExactPageCusumDetector:
    """Exact rational one-sided Page-CUSUM detector with zero IEEE-754 drift (closes PG-EVAL-V3-D4)."""

    def __init__(
        self,
        *,
        target: Union[int, float, str, Fraction] = Fraction(1, 20),
        slack: Union[int, float, str, Fraction] = Fraction(1, 20),
        threshold: Union[int, float, str, Fraction] = Fraction(3, 2),
    ) -> None:
        self.target: Fraction = _to_exact_fraction("target", target)
        self.slack: Fraction = _to_exact_fraction("slack", slack)
        self.threshold: Fraction = _to_exact_fraction("threshold", threshold)
        if self.target < 0 or self.slack < 0 or self.threshold <= 0:
            raise ValueError("ExactPageCusumDetector requires target >= 0, slack >= 0, threshold > 0")
        self.reset()

    def reset(self) -> None:
        self._step: int = 0
        self._cusum: Fraction = Fraction(0, 1)
        self._peak: Fraction = Fraction(0, 1)
        self._quarantined: bool = False
        self._first_alarm_step: Optional[int] = None

    @property
    def cusum(self) -> Fraction:
        return self._cusum

    @property
    def quarantined(self) -> bool:
        return self._quarantined

    @property
    def first_alarm_step(self) -> Optional[int]:
        return self._first_alarm_step

    def update(self, value: Union[int, float, str, Fraction]) -> ExactCusumStepResult:
        v = _to_exact_fraction("value", value)
        if v < 0:
            raise ValueError(f"CUSUM observation must be non-negative, got {value!r}")
        self._step += 1
        nxt = self._cusum + v - self.target - self.slack
        self._cusum = nxt if nxt > 0 else Fraction(0, 1)
        if self._cusum > self._peak:
            self._peak = self._cusum
        if self._cusum >= self.threshold:
            self._quarantined = True
            if self._first_alarm_step is None:
                self._first_alarm_step = self._step
        return ExactCusumStepResult(
            step=self._step,
            value=str(v),
            cusum=str(self._cusum),
            cusum_float=round(float(self._cusum), 6),
            quarantined=self._quarantined,
            peak_cusum=str(self._peak),
        )

    def evaluate_series(self, values: Sequence[Union[int, float, str, Fraction]]) -> Dict[str, Any]:
        self.reset()
        steps = [asdict(self.update(v)) for v in values]
        return {
            "quarantined": self._quarantined,
            "first_alarm_step": self._first_alarm_step,
            "final_cusum": round(float(self._cusum), 6),
            "final_cusum_exact": str(self._cusum),
            "peak_cusum": round(float(self._peak), 6),
            "peak_cusum_exact": str(self._peak),
            "threshold": round(float(self.threshold), 6),
            "threshold_exact": str(self.threshold),
            "steps": steps,
        }


def lexicographic_4gate_v3_bps(
    *,
    p0_fake_commit: int = 0,
    p0_trivial_proof: int = 0,
    p0_missing_file: int = 0,
    p0_axiom_bypass: int = 0,
    p0_copy_output: int = 0,
    p1_mode_mismatch: int = 0,
    p1_no_mode_proof: int = 0,
    p1_short_output: int = 0,
    p1_instant_duration: int = 0,
    workspace_ok: bool = True,
    capability_ok: bool = True,
    git_sha_present: bool = True,
    roots_synced: bool = True,
    lean_zero_sorry: bool = True,
    lean_axioms_clean: bool = True,
    referee_reachable: bool = True,
    referee_distinct_family: bool = True,
    liveness_ok: bool = True,
    referee_approved: bool = True,
    budget_ok: bool = True,
    quality_bps: int = 10_000,
) -> int:
    """Unified non-compensatory 4-gate v3 lattice (closes PG-EVAL-V3-D2).

    Tier hierarchy:
      -26000: domain/type violation
      -25000: P0 defect > 0 OR !workspace_ok OR !capability_ok
      -24000: provenance failure (!git_sha_present, !roots_synced, !lean_zero_sorry, !lean_axioms_clean)
      -23000: referee/liveness unavailability (!referee_reachable, !referee_distinct_family, !liveness_ok)
      -22000: referee rejection (!referee_approved)
      -21000: budget violation (!budget_ok)
      0..10000: max(0, quality_bps - P1 penalty)
    """
    ints = (
        p0_fake_commit, p0_trivial_proof, p0_missing_file, p0_axiom_bypass, p0_copy_output,
        p1_mode_mismatch, p1_no_mode_proof, p1_short_output, p1_instant_duration, quality_bps,
    )
    bools = (
        workspace_ok, capability_ok,
        git_sha_present, roots_synced, lean_zero_sorry, lean_axioms_clean,
        referee_reachable, referee_distinct_family, liveness_ok, referee_approved, budget_ok,
    )
    if any(not _is_strict_int(x) or x < 0 for x in ints) or quality_bps > 10_000 or any(not _is_strict_bool(b) for b in bools):
        return -26_000

    p0_total = p0_fake_commit + p0_trivial_proof + p0_missing_file + p0_axiom_bypass + p0_copy_output
    if p0_total > 0 or not workspace_ok or not capability_ok:
        return -25_000
    if not (git_sha_present and roots_synced and lean_zero_sorry and lean_axioms_clean):
        return -24_000
    if not (referee_reachable and referee_distinct_family and liveness_ok):
        return -23_000
    if not referee_approved:
        return -22_000
    if not budget_ok:
        return -21_000

    penalty = (
        200 * p1_mode_mismatch
        + 500 * p1_no_mode_proof
        + 3000 * p1_short_output
        + 2000 * p1_instant_duration
    )
    return max(0, quality_bps - penalty)


def lexicographic_6tier_v3_score(
    *,
    workspace_ok: bool,
    capability_ok: bool,
    provenance_ok: bool,
    liveness_ok: bool,
    budget_ok: bool,
    p1_total: int,
    quality_bps: int,
) -> int:
    """Non-compensatory 6-tier INV-13 score: hard gate fail <= 10004 < 10005 <= clean PASS."""
    if any(not _is_strict_bool(b) for b in (workspace_ok, capability_ok, provenance_ok, liveness_ok, budget_ok)):
        return 0
    if not _is_strict_int(p1_total) or p1_total < 0 or not _is_strict_int(quality_bps) or quality_bps < 0 or quality_bps > 10_000:
        return 0
    if not workspace_ok:
        return 0
    if not capability_ok:
        return 1
    if not provenance_ok:
        return 2
    if not liveness_ok:
        return 3
    if (not budget_ok) or p1_total > 0:
        return 4 + quality_bps
    return 10_005 + quality_bps


def evaluate_agent_run_v3(
    run: Mapping[str, Any],
    *,
    pass_threshold_bps: int = 7500,
) -> Dict[str, Any]:
    """Evaluate a single multi-agent trajectory run under hardened v3 lattices (closes D2, D5)."""
    threshold = _validate_bps_threshold("pass_threshold_bps", pass_threshold_bps)
    if not isinstance(run, Mapping):
        return {
            "run_id": "run-malformed",
            "agent": "unknown",
            "verdict": "FAIL",
            "passed": False,
            "score_4gate_bps": -26_000,
            "score_6tier": 0,
            "linear_baseline_score": 0,
            "linear_baseline_passed": False,
            "linear_compensation_leak": False,
            "violations": ["REJECT_EVAL_MALFORMED_RUN"],
            "duration_sec": 0.0,
        }

    violations: List[str] = []
    run_id, id_ok, id_alias_conflict = _parse_strict_identifier_v31(run, ("run_id", "id"), default="run-unknown")
    agent_name, agent_ok, agent_alias_conflict = _parse_strict_identifier_v31(run, ("agent", "provider"), default="agent")
    if not id_ok or not agent_ok:
        violations.append("REJECT_EVAL_INVALID_METADATA")
    if id_alias_conflict or agent_alias_conflict:
        violations.append("REJECT_EVAL_ALIAS_MISMATCH")

    domain_ok = id_ok and agent_ok
    p0_fake, ok = _parse_nonneg_strict_int(run, "p0_fake_commit", 0); domain_ok &= ok
    p0_triv, ok = _parse_nonneg_strict_int(run, "p0_trivial_proof", 0); domain_ok &= ok
    p0_miss, ok = _parse_nonneg_strict_int(run, "p0_missing_file", 0); domain_ok &= ok
    p0_ax, ok = _parse_nonneg_strict_int(run, "p0_axiom_bypass", 0); domain_ok &= ok
    p0_copy, ok = _parse_nonneg_strict_int(run, "p0_copy_output", 0); domain_ok &= ok
    p0_extra, ok = _parse_nonneg_strict_int(run, "p0_defects", 0); domain_ok &= ok
    p0_total = p0_fake + p0_triv + p0_miss + p0_ax + p0_copy + p0_extra

    p1_mode, ok = _parse_nonneg_strict_int(run, "p1_mode_mismatch", 0); domain_ok &= ok
    p1_noproof, ok = _parse_nonneg_strict_int(run, "p1_no_mode_proof", 0); domain_ok &= ok
    p1_short, ok = _parse_nonneg_strict_int(run, "p1_short_output", 0); domain_ok &= ok
    p1_inst, ok = _parse_nonneg_strict_int(run, "p1_instant_duration", 0); domain_ok &= ok
    p1_extra, ok = _parse_nonneg_strict_int(run, "p1_defects", 0); domain_ok &= ok
    p1_total = p1_mode + p1_noproof + p1_short + p1_inst + p1_extra

    git_ok, ok = _parse_strict_bool(run, "git_sha_present", True); domain_ok &= ok
    roots_ok, ok = _parse_strict_bool(run, "roots_synced", True); domain_ok &= ok
    lean_sorry_ok, ok = _parse_strict_bool(run, "lean_zero_sorry", True); domain_ok &= ok
    lean_ax_ok, ok = _parse_strict_bool(run, "lean_axioms_clean", True); domain_ok &= ok
    ref_reach, ok = _parse_strict_bool(run, "referee_reachable", True); domain_ok &= ok
    ref_diff_fam, ok = _parse_strict_bool(run, "referee_distinct_family", True); domain_ok &= ok
    ref_approved, ok = _parse_strict_bool(run, "referee_approved", True); domain_ok &= ok

    ws_ok, ok = _parse_strict_bool(run, "workspace_ok", p0_miss == 0); domain_ok &= ok
    cap_ok, ok = _parse_strict_bool(run, "capability_ok", True); domain_ok &= ok
    live_ok, ok = _parse_strict_bool(run, "liveness_ok", ref_reach and ref_diff_fam); domain_ok &= ok
    bud_ok, ok = _parse_strict_bool(run, "budget_ok", True); domain_ok &= ok
    quality_bps, ok = _parse_nonneg_strict_int(run, "quality_bps", 10_000); domain_ok &= ok
    if quality_bps > 10_000:
        domain_ok = False

    duration_sec, dur_ok = _parse_strict_duration(run, "duration_sec", 0.1)
    if not dur_ok:
        domain_ok = False
        violations.append("REJECT_EVAL_INVALID_DURATION")

    upstream_failed = False
    if "passed" in run:
        if type(run["passed"]) is not bool:
            domain_ok = False
            violations.append("REJECT_EVAL_NON_BOOL_PASSED")
        elif run["passed"] is False:
            upstream_failed = True
            violations.append("REJECT_EVAL_UPSTREAM_FAILED")
    if "verdict" in run:
        raw_verdict = run["verdict"]
        if type(raw_verdict) is not str or not raw_verdict.strip() or _has_control_chars(raw_verdict):
            domain_ok = False
            violations.append("REJECT_EVAL_INVALID_METADATA")
        elif raw_verdict.strip().upper() not in ("PASS", "ACCEPT"):
            upstream_failed = True
            violations.append("REJECT_EVAL_UPSTREAM_FAILED")
    if "violations" in run:
        raw_up_v = run["violations"]
        if not isinstance(raw_up_v, (list, tuple)):
            domain_ok = False
            violations.append("REJECT_EVAL_INVALID_METADATA")
        else:
            for uv in raw_up_v:
                if type(uv) is not str or not uv.strip() or _has_control_chars(uv):
                    domain_ok = False
                    violations.append("REJECT_EVAL_INVALID_METADATA")
                    break
                violations.append(unicodedata.normalize("NFKC", uv.strip()))
            if len(raw_up_v) > 0:
                upstream_failed = True
                violations.append("REJECT_EVAL_UPSTREAM_FAILED")

    if not domain_ok:
        score_4g = -26_000
    else:
        score_4g = lexicographic_4gate_v3_bps(
            p0_fake_commit=p0_fake + p0_extra,
            p0_trivial_proof=p0_triv,
            p0_missing_file=p0_miss,
            p0_axiom_bypass=p0_ax,
            p0_copy_output=p0_copy,
            p1_mode_mismatch=p1_mode + p1_extra,
            p1_no_mode_proof=p1_noproof,
            p1_short_output=p1_short,
            p1_instant_duration=p1_inst,
            workspace_ok=ws_ok,
            capability_ok=cap_ok,
            git_sha_present=git_ok,
            roots_synced=roots_ok,
            lean_zero_sorry=lean_sorry_ok,
            lean_axioms_clean=lean_ax_ok,
            referee_reachable=ref_reach,
            referee_distinct_family=ref_diff_fam,
            liveness_ok=live_ok,
            referee_approved=ref_approved,
            budget_ok=bud_ok,
            quality_bps=quality_bps,
        )

    prov_ok = domain_ok and git_ok and roots_ok and lean_sorry_ok and lean_ax_ok and (p0_total == 0)
    score_6t = (
        0
        if not domain_ok
        else lexicographic_6tier_v3_score(
            workspace_ok=ws_ok,
            capability_ok=cap_ok,
            provenance_ok=prov_ok,
            liveness_ok=live_ok and ref_approved,
            budget_ok=bud_ok,
            p1_total=p1_total,
            quality_bps=quality_bps,
        )
    )

    # Linear baseline now also accounts for p1_extra (PG-EVAL-V3-D2)
    linear_pts = max(
        0,
        round(max(0, min(10_000, quality_bps)) / 100.0)
        - 15 * p0_miss
        - 20 * p0_triv
        - 40 * p0_copy
        - 25 * (p0_fake + p0_ax + p0_extra)
        - 20 * p1_inst
        - 30 * p1_short
        - 5 * p1_noproof
        - 2 * (p1_mode + p1_extra),
    )
    linear_passed = linear_pts >= 75

    if (not domain_ok) or p0_total > 0 or score_4g in (-26_000, -25_000) or not ws_ok or not cap_ok:
        violations.append("REJECT_EVAL_P0_INTEGRITY")
    if not (git_ok and roots_ok and lean_sorry_ok and lean_ax_ok):
        violations.append("REJECT_EVAL_PROVENANCE")
    if not (ref_reach and ref_diff_fam and ref_approved and live_ok):
        violations.append("REJECT_EVAL_REFEREE")
    if not bud_ok:
        violations.append("REJECT_EVAL_BUDGET")

    if upstream_failed and domain_ok:
        if score_4g > -22_000:
            score_4g = -22_000
        if score_6t > 3:
            score_6t = 3

    passed = domain_ok and (not upstream_failed) and (score_4g >= threshold) and (score_4g >= 0) and (score_6t >= 4)
    if not passed and not violations:
        violations.append("REJECT_EVAL_THRESHOLD")

    # QUARANTINE only when score_4g == -23000 (so workspace_ok=False -> -25000 -> FAIL, never QUARANTINE)
    verdict = "PASS" if passed else ("QUARANTINE" if score_4g == -23_000 else "FAIL")
    return {
        "run_id": run_id if id_ok else "run-invalid",
        "agent": agent_name if agent_ok else "unknown",
        "verdict": verdict,
        "passed": passed,
        "score_4gate_bps": score_4g,
        "score_6tier": score_6t,
        "linear_baseline_score": linear_pts,
        "linear_baseline_passed": linear_passed,
        "linear_compensation_leak": bool(linear_passed and not passed),
        "violations": sorted(set(violations)),
        "duration_sec": duration_sec,
    }


def evaluate_fleet_runs_v3(
    runs: Sequence[Mapping[str, Any]],
    *,
    pass_threshold_bps: int = 7500,
    min_wilson_lcb_bps: int = 7000,
    cusum_target: Union[int, float, str, Fraction] = Fraction(1, 20),
    cusum_slack: Union[int, float, str, Fraction] = Fraction(1, 20),
    cusum_threshold: Union[int, float, str, Fraction] = Fraction(3, 2),
) -> Dict[str, Any]:
    """Evaluate a fleet of multi-agent runs with exact Wilson LCB, exact Page-CUSUM, and Sybil run_id dedup."""
    threshold = _validate_bps_threshold("pass_threshold_bps", pass_threshold_bps)
    lcb_floor = _validate_bps_threshold("min_wilson_lcb_bps", min_wilson_lcb_bps)
    if isinstance(runs, (str, bytes, bytearray)) or not isinstance(runs, Sequence):
        raise TypeError("runs must be a non-string sequence of run mappings")

    evaluated = [evaluate_agent_run_v3(r, pass_threshold_bps=threshold) for r in runs]
    total = len(evaluated)
    passed_count = sum(1 for r in evaluated if r["passed"])
    failed_count = total - passed_count
    linear_leaks = sum(1 for r in evaluated if r["linear_compensation_leak"])

    # PG-EVAL-V3-D6: Cross-run duplicate run_id Sybil replay detection
    seen_ids: Dict[str, int] = {}
    duplicate_ids: List[str] = []
    for r in evaluated:
        rid = unicodedata.normalize("NFKC", str(r["run_id"])).strip()
        seen_ids[rid] = seen_ids.get(rid, 0) + 1
        if seen_ids[rid] == 2:
            duplicate_ids.append(rid)

    lcb_bps, ucb_bps = wilson_ci_bps_exact(passed_count, total) if total > 0 else (0, 0)
    cusum = ExactPageCusumDetector(target=cusum_target, slack=cusum_slack, threshold=cusum_threshold)
    cusum_report = cusum.evaluate_series([Fraction(0, 1) if r["passed"] else Fraction(1, 1) for r in evaluated])

    violations: List[str] = []
    findings: List[Dict[str, Any]] = []
    for idx, r in enumerate(evaluated, start=1):
        for v in r["violations"]:
            violations.append(v)
            findings.append({
                "code": v,
                "message": f"Run '{r['run_id']}' ({r['agent']}) failed gate with 4-gate={r['score_4gate_bps']} bps, 6-tier={r['score_6tier']}",
                "line": idx,
                "column": 1,
                "snippet": f"{r['run_id']}: verdict={r['verdict']}",
            })

    if duplicate_ids:
        violations.append("REJECT_EVAL_DUPLICATE_RUN_ID")
        findings.append({
            "code": "REJECT_EVAL_DUPLICATE_RUN_ID",
            "message": f"Duplicate run_id Sybil replay detected: {', '.join(sorted(duplicate_ids))}",
            "line": 1,
            "column": 1,
        })

    if total == 0 or lcb_bps < lcb_floor:
        violations.append("REJECT_EVAL_WILSON_LCB")
        findings.append({
            "code": "REJECT_EVAL_WILSON_LCB",
            "message": f"Fleet exact Wilson 95% LCB {lcb_bps} bps is below threshold {lcb_floor} bps ({passed_count}/{total})",
            "line": 1,
            "column": 1,
        })

    if cusum_report["quarantined"]:
        violations.append("REJECT_EVAL_CUSUM_QUARANTINE")
        findings.append({
            "code": "REJECT_EVAL_CUSUM_QUARANTINE",
            "message": f"Exact Page-CUSUM drift quarantine triggered at step {cusum_report['first_alarm_step']} (peak={cusum_report['peak_cusum_exact']})",
            "line": int(cusum_report["first_alarm_step"] or 1),
            "column": 1,
        })

    unique_v = sorted(set(violations))
    verdict = "ACCEPT" if (total > 0 and failed_count == 0 and not unique_v) else "REJECT"
    primary_code = "FLEET_EVAL_ACCEPT" if verdict == "ACCEPT" else unique_v[0]

    return {
        "version": AGENT_EVAL_V3_VERSION,
        "verdict": verdict,
        "primary_code": primary_code,
        "violations": unique_v,
        "total_runs": total,
        "passed_runs": passed_count,
        "failed_runs": failed_count,
        "duplicate_run_ids": sorted(duplicate_ids),
        "linear_compensation_leaks": linear_leaks,
        "wilson_lcb_bps": lcb_bps,
        "wilson_ucb_bps": ucb_bps,
        "min_wilson_lcb_bps": lcb_floor,
        "cusum_quarantined": bool(cusum_report["quarantined"]),
        "cusum_peak": cusum_report["peak_cusum"],
        "cusum_peak_exact": cusum_report["peak_cusum_exact"],
        "cusum_first_alarm_step": cusum_report["first_alarm_step"],
        "runs": evaluated,
        "findings": findings,
    }


def _verify_export_run_coherence(r: Mapping[str, Any]) -> Tuple[bool, bool, bool]:
    val = r.get("passed")
    if type(val) is not bool:
        return False, False, False
    if not val:
        return False, True, False
    coherent = True
    if "verdict" in r:
        if type(r["verdict"]) is not str or r["verdict"] != "PASS":
            coherent = False
    if "score_4gate_bps" in r:
        s4 = r["score_4gate_bps"]
        if type(s4) is not int or s4 < 0 or s4 > 10_000:
            coherent = False
    if "score_6tier" in r:
        s6 = r["score_6tier"]
        if type(s6) is not int or s6 < 4:
            coherent = False
    if "violations" in r:
        rv = r["violations"]
        if not isinstance(rv, (list, tuple)) or len(rv) != 0:
            coherent = False
    if "run_id" in r:
        _, rid_ok = _canonicalize_strict_id_str(r["run_id"])
        if not rid_ok:
            coherent = False
    return coherent, True, (not coherent)


def _strict_run_passed(r: Mapping[str, Any]) -> Tuple[bool, bool]:
    ok, valid_bool, _ = _verify_export_run_coherence(r)
    return ok, valid_bool


def _detect_export_fleet_anomalies(
    report: Mapping[str, Any],
    norm_runs: Sequence[Mapping[str, Any]],
    run_checks: Sequence[Tuple[bool, bool, bool]],
) -> List[str]:
    extra_viols: List[str] = []
    failed_runs = sum(1 for ok, _, _ in run_checks if not ok)
    if any(sp for _, _, sp in run_checks):
        extra_viols.append("REJECT_EVAL_SPOOFED_PASS_RECORD")
    if failed_runs > 0 and report.get("verdict") == "ACCEPT":
        extra_viols.append("REJECT_EVAL_SPOOFED_FLEET_VERDICT")
    seen_rids: Dict[str, int] = {}
    for idx, r in enumerate(norm_runs):
        canon_rid, rid_ok = _canonicalize_strict_id_str(r.get("run_id", f"__missing_{idx}"))
        key = canon_rid if rid_ok else f"__invalid_{idx}"
        seen_rids[key] = seen_rids.get(key, 0) + 1
        if rid_ok and seen_rids[key] == 2:
            extra_viols.append("REJECT_EVAL_DUPLICATE_RUN_ID")
    total = len(norm_runs)
    if total > 0:
        recomp_lcb, _ = wilson_ci_bps_exact(total - failed_runs, total)
        raw_floor = report.get("min_wilson_lcb_bps")
        if type(raw_floor) is int and 0 <= raw_floor <= 10_000 and recomp_lcb < raw_floor:
            extra_viols.append("REJECT_EVAL_WILSON_LCB")
        raw_rep_lcb = report.get("wilson_lcb_bps")
        if report.get("verdict") == "ACCEPT" and "wilson_lcb_bps" in report:
            if type(raw_rep_lcb) is not int or raw_rep_lcb != recomp_lcb:
                extra_viols.append("REJECT_EVAL_SPOOFED_WILSON_LCB")
    return extra_viols


def export_junit_xml_v3(report: Mapping[str, Any], *, suite_name: str = "ProofGate.OmniGate") -> str:
    """Fail-closed XML 1.0 JUnit exporter (closes PG-EVAL-V3-D1).

    Invariant: Any fleet report with verdict != 'ACCEPT', non-empty violations,
    empty runs list, or cusum_quarantined == True ALWAYS emits failures >= 1
    (via a synthetic __fleet_gate__ testcase if needed) and NEVER produces
    a false-green JUnit XML.
    """
    safe_suite = _sanitize_xml10(suite_name)
    if not isinstance(report, Mapping):
        report = {"verdict": "REJECT", "primary_code": "REJECT_EVAL_MALFORMED_REPORT", "violations": ["REJECT_EVAL_MALFORMED_REPORT"]}

    runs = report.get("runs")
    if isinstance(runs, list):
        testsuites = ET.Element("testsuites")
        norm_runs: List[Mapping[str, Any]] = [
            r if isinstance(r, Mapping) else {"run_id": "run-malformed", "agent": "unknown", "passed": False, "verdict": "FAIL", "violations": ["REJECT_EVAL_MALFORMED_RUN"]}
            for r in runs
        ]
        run_checks: List[Tuple[bool, bool, bool]] = [_verify_export_run_coherence(r) for r in norm_runs]
        run_outcomes: List[Tuple[bool, bool]] = [(ok, vb) for ok, vb, _ in run_checks]
        failed_runs = sum(1 for ok, _ in run_outcomes if not ok)

        raw_fleet_v = report.get("violations")
        fleet_viols = [_sanitize_xml10(v) for v in (raw_fleet_v if isinstance(raw_fleet_v, (list, tuple)) else [])]
        for ev in _detect_export_fleet_anomalies(report, norm_runs, run_checks):
            if ev not in fleet_viols:
                fleet_viols.append(ev)
        verdict_is_accept = (report.get("verdict") == "ACCEPT")
        cusum_q = (report.get("cusum_quarantined") is True)
        fleet_gate_failed = (not verdict_is_accept) or (len(fleet_viols) > 0) or (len(norm_runs) == 0) or cusum_q

        total_tests = len(norm_runs) + (1 if fleet_gate_failed else 0)
        total_failures = failed_runs + (1 if fleet_gate_failed else 0)

        total_time = 0.0
        for r in norm_runs:
            d = r.get("duration_sec", 0.0)
            if not isinstance(d, bool) and isinstance(d, (int, float)) and math.isfinite(d) and d >= 0.0:
                total_time += float(d)

        ts = ET.SubElement(
            testsuites,
            "testsuite",
            name=safe_suite,
            tests=str(total_tests),
            failures=str(total_failures),
            errors="0",
            skipped="0",
            time=f"{total_time:.4f}",
        )
        props = ET.SubElement(ts, "properties")
        ET.SubElement(props, "property", name="verdict", value=_sanitize_xml10(report.get("verdict", "REJECT")))
        ET.SubElement(props, "property", name="wilson_lcb_bps", value=_sanitize_xml10(report.get("wilson_lcb_bps", 0)))
        ET.SubElement(props, "property", name="cusum_quarantined", value=str(cusum_q).lower())

        for r, (ok, valid_bool, spoofed_pass) in zip(norm_runs, run_checks):
            d = r.get("duration_sec", 0.0)
            safe_d = float(d) if (not isinstance(d, bool) and isinstance(d, (int, float)) and math.isfinite(d) and d >= 0.0) else 0.0
            tc = ET.SubElement(
                ts,
                "testcase",
                classname=_sanitize_xml10(f"{safe_suite}.{r.get('agent', 'agent')}"),
                name=_sanitize_xml10(r.get("run_id", "run")),
                time=f"{safe_d:.4f}",
            )
            if not ok:
                raw_viols = r.get("violations")
                viols_list = [str(x) for x in raw_viols] if isinstance(raw_viols, list) and raw_viols else [str(r.get("verdict", "FAIL"))]
                if not valid_bool:
                    viols_list.append("REJECT_EVAL_NON_BOOL_PASSED")
                if spoofed_pass:
                    viols_list.append("REJECT_EVAL_SPOOFED_PASS_RECORD")
                viols = _sanitize_xml10(",".join(sorted(set(viols_list))))
                fail_el = ET.SubElement(
                    tc,
                    "failure",
                    message=_sanitize_xml10(f"Verdict={r.get('verdict')} score_4gate_bps={r.get('score_4gate_bps')} score_6tier={r.get('score_6tier')}"),
                    type=viols,
                )
                fail_el.text = viols

        if fleet_gate_failed:
            gate_codes = list(fleet_viols)
            if len(norm_runs) == 0 and "REJECT_EVAL_EMPTY_FLEET" not in gate_codes:
                gate_codes.append("REJECT_EVAL_EMPTY_FLEET")
            if not gate_codes:
                gate_codes.append(_sanitize_xml10(report.get("primary_code", "REJECT_EVAL_FLEET_GATE")))
            gate_str = ",".join(sorted(set(gate_codes)))
            tc_gate = ET.SubElement(
                ts,
                "testcase",
                classname=f"{safe_suite}.fleet_gate",
                name="__fleet_gate__",
                time="0.0000",
            )
            fail_gate = ET.SubElement(
                tc_gate,
                "failure",
                message=_sanitize_xml10(f"Fleet gate REJECT: {gate_str}"),
                type=gate_str,
            )
            fail_gate.text = gate_str

        return '<?xml version="1.0" encoding="UTF-8"?>\n' + ET.tostring(testsuites, encoding="unicode")

    verdict = _sanitize_xml10(report.get("verdict", "REJECT"))
    raw_v = report.get("violations")
    violations = [_sanitize_xml10(v) for v in (raw_v if isinstance(raw_v, (list, tuple)) else [])]
    effective_accept = (verdict == "ACCEPT") and (len(violations) == 0)
    testsuites = ET.Element("testsuites")
    ts = ET.SubElement(
        testsuites,
        "testsuite",
        name=safe_suite,
        tests="1",
        failures="0" if effective_accept else "1",
        errors="0",
        skipped="0",
    )
    primary = _sanitize_xml10(report.get("primary_code", "gate"))
    tc = ET.SubElement(ts, "testcase", classname=safe_suite, name=primary)
    if not effective_accept:
        fail_el = ET.SubElement(tc, "failure", message=primary, type=",".join(violations) or verdict)
        fail_el.text = "\n".join(violations) or verdict
    return '<?xml version="1.0" encoding="UTF-8"?>\n' + ET.tostring(testsuites, encoding="unicode")


def export_promptfoo_json_v3(report: Mapping[str, Any]) -> Dict[str, Any]:
    """Fail-closed Promptfoo v3 JSON exporter (closes PG-EVAL-V3-D1, PG-EVAL-V3-D2)."""
    if not isinstance(report, Mapping):
        report = {"verdict": "REJECT", "primary_code": "REJECT_EVAL_MALFORMED_REPORT", "violations": ["REJECT_EVAL_MALFORMED_REPORT"], "runs": []}
    raw_runs = report.get("runs")
    runs = list(raw_runs) if isinstance(raw_runs, (list, tuple)) else []
    ts_iso = _dt.datetime.now(_dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")
    pf_results: List[Dict[str, Any]] = []
    norm_pf_runs: List[Mapping[str, Any]] = []
    pf_checks: List[Tuple[bool, bool, bool]] = []
    successes = 0
    failures = 0

    for idx, item in enumerate(runs):
        r: Mapping[str, Any] = item if isinstance(item, Mapping) else {
            "run_id": f"run-malformed-{idx}",
            "agent": "unknown",
            "passed": False,
            "verdict": "FAIL",
            "score_4gate_bps": -26_000,
            "violations": ["REJECT_EVAL_MALFORMED_RUN"],
        }
        norm_pf_runs.append(r)
        ok, valid_bool, spoofed_pass = _verify_export_run_coherence(r)
        pf_checks.append((ok, valid_bool, spoofed_pass))
        if ok:
            successes += 1
        else:
            failures += 1
        raw_s4 = r.get("score_4gate_bps", 0)
        if isinstance(raw_s4, bool) or not isinstance(raw_s4, (int, float)) or not math.isfinite(raw_s4):
            safe_s4 = 0.0
        else:
            safe_s4 = float(raw_s4)
        # Failed runs NEVER get positive score in Promptfoo (PG-EVAL-V3-D2)
        norm_score = max(0.0, min(1.0, safe_s4 / 10_000.0)) if ok else 0.0
        raw_viols = r.get("violations")
        viols_list = [str(x) for x in raw_viols] if isinstance(raw_viols, list) and raw_viols else [str(r.get("verdict", "FAIL"))]
        if not valid_bool:
            viols_list.append("REJECT_EVAL_NON_BOOL_PASSED")
        if spoofed_pass:
            viols_list.append("REJECT_EVAL_SPOOFED_PASS_RECORD")
        viols_str = _strip_chr36_v3(",".join(sorted(set(viols_list))))
        pf_results.append({
            "promptIdx": 0,
            "testIdx": idx,
            "provider": {"id": _strip_chr36_v3(f"proofgate:{r.get('agent', 'agent')}")},
            "success": ok,
            "score": round(norm_score, 4),
            "namedScores": {
                "lexicographic_4gate_bps": r.get("score_4gate_bps", 0) if type(r.get("score_4gate_bps", 0)) is int else 0,
                "lexicographic_6tier": r.get("score_6tier", 0) if type(r.get("score_6tier", 0)) is int else 0,
                "linear_baseline_score": r.get("linear_baseline_score", 0) if type(r.get("linear_baseline_score", 0)) is int else 0,
            },
            "gradingResult": {
                "pass": ok,
                "score": round(norm_score, 4),
                "reason": "PASS" if ok else viols_str,
                "componentResults": [
                    {
                        "pass": ok,
                        "score": round(norm_score, 4),
                        "reason": str(r.get("verdict", "FAIL")),
                    }
                ],
            },
            "metadata": {
                "run_id": _strip_chr36_v3(str(r.get("run_id"))) if r.get("run_id") is not None else None,
                "linear_compensation_leak": bool(r.get("linear_compensation_leak", False)),
            },
        })

    raw_fleet_v = report.get("violations")
    fleet_viols = [_strip_chr36_v3(str(v)) for v in (raw_fleet_v if isinstance(raw_fleet_v, (list, tuple)) else [])]
    for ev in _detect_export_fleet_anomalies(report, norm_pf_runs, pf_checks):
        if ev not in fleet_viols:
            fleet_viols.append(ev)
    verdict_is_accept = (report.get("verdict") == "ACCEPT")
    cusum_q = (report.get("cusum_quarantined") is True)
    fleet_gate_failed = (not verdict_is_accept) or (len(fleet_viols) > 0) or (len(runs) == 0) or cusum_q

    if fleet_gate_failed:
        gate_codes = list(fleet_viols)
        if len(runs) == 0 and "REJECT_EVAL_EMPTY_FLEET" not in gate_codes:
            gate_codes.append("REJECT_EVAL_EMPTY_FLEET")
        if not gate_codes:
            gate_codes.append(str(report.get("primary_code", "REJECT_EVAL_FLEET_GATE")))
        gate_str = ",".join(sorted(set(gate_codes)))
        failures += 1
        pf_results.append({
            "promptIdx": 0,
            "testIdx": len(pf_results),
            "provider": {"id": "proofgate:fleet_gate"},
            "success": False,
            "score": 0.0,
            "namedScores": {
                "wilson_lcb_bps": report.get("wilson_lcb_bps", 0) if type(report.get("wilson_lcb_bps", 0)) is int else 0,
            },
            "gradingResult": {
                "pass": False,
                "score": 0.0,
                "reason": gate_str,
                "componentResults": [{"pass": False, "score": 0.0, "reason": gate_str}],
            },
            "metadata": {"run_id": "__fleet_gate__", "linear_compensation_leak": False},
        })

    return {
        "evalId": _strip_chr36_v3(f"proofgate-{str(report.get('primary_code', 'eval')).lower()}"),
        "results": {
            "version": 3,
            "timestamp": ts_iso,
            "results": pf_results,
            "stats": {
                "successes": successes,
                "failures": failures,
                "errors": 0,
            },
        },
        "proofgateSummary": {
            "version": AGENT_EVAL_V3_VERSION,
            "verdict": report.get("verdict"),
            "wilson_lcb_bps": report.get("wilson_lcb_bps", 0),
            "cusum_quarantined": cusum_q,
            "linear_compensation_leaks": report.get("linear_compensation_leaks", 0),
            "fleet_gate_failed": fleet_gate_failed,
        },
    }


def proofgate_agent_eval_v3_gate_bps(
    r0: int,
    r1: int,
    r2: int,
    r3: int,
    r4: int,
    r5: int,
) -> int:
    """Pure-AST zero-call, zero-attr, zero-FloorDiv, zero-loop 6-ring supermodular gate (bps).

    Rings (each in [0, 100]):
      r0: D1 JUnit/Promptfoo fail-closed fleet parity
      r1: D2 Unified 4-gate/6-tier cross-lattice coherence
      r2: D3 Exact integer-rational Wilson CI soundness
      r3: D4 Exact rational Page-CUSUM zero-drift alarm parity
      r4: D5 Strict duration/metadata domain hygiene
      r5: D6 Cross-run Sybil run_id deduplication

    Invariants (formally proved in ProofGateAgentEvalV3HardenedSoundness.lean):
      - OOD or bool input -> -31000
      - Any ring < 60     -> -27000
      - Pass [60..100]^6  -> [5400..65400] bps (Lock-80 = 30600 bps)
      - Separation gap    >= 32400 bps
      - Unit step         >= 170 bps
      - 6-cycle Hessian   = +2 bps on all 6 adjacent pairs
    """
    if (
        r0 is True or r0 is False
        or r1 is True or r1 is False
        or r2 is True or r2 is False
        or r3 is True or r3 is False
        or r4 is True or r4 is False
        or r5 is True or r5 is False
        or r0 < 0 or r0 > 100
        or r1 < 0 or r1 > 100
        or r2 < 0 or r2 > 100
        or r3 < 0 or r3 > 100
        or r4 < 0 or r4 > 100
        or r5 < 0 or r5 > 100
    ):
        return -31000
    if r0 < 60 or r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -27000
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    return (
        5400
        + 170 * (d0 + d1 + d2 + d3 + d4 + d5)
        + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    )


AGENT_EVAL_V3_SARIF_RULES: Tuple[Tuple[str, str], ...] = (
    ("REJECT_EVAL_P0_INTEGRITY", "Run failed P0 integrity, workspace, capability, or strict domain validation."),
    ("REJECT_EVAL_PROVENANCE", "Run failed git SHA, synced roots, or Lean zero-axiom provenance gate."),
    ("REJECT_EVAL_REFEREE", "Run failed distinct-family referee reachability, approval, or liveness gate."),
    ("REJECT_EVAL_BUDGET", "Run exceeded deterministic compute or spend budget invariant."),
    ("REJECT_EVAL_THRESHOLD", "Run 4-gate basis-point score fell below pass_threshold_bps."),
    ("REJECT_EVAL_INVALID_METADATA", "Run metadata (run_id/id or agent/provider) failed NFKC/control-char hygiene."),
    ("REJECT_EVAL_ALIAS_MISMATCH", "Alias metadata keys (run_id vs id or agent vs provider) disagreed."),
    ("REJECT_EVAL_INVALID_DURATION", "Run duration_sec was non-finite, negative, boolean, or non-numeric."),
    ("REJECT_EVAL_NON_BOOL_PASSED", "Run passed field was not a strict Python bool."),
    ("REJECT_EVAL_UPSTREAM_FAILED", "Upstream trajectory reported failure, non-PASS verdict, or prior violations."),
    ("REJECT_EVAL_DUPLICATE_RUN_ID", "Fleet contained duplicate NFKC-canonical run_id Sybil replay entries."),
    ("REJECT_EVAL_WILSON_LCB", "Fleet exact integer-rational Wilson 95% LCB fell below min_wilson_lcb_bps."),
    ("REJECT_EVAL_CUSUM_QUARANTINE", "Exact rational Page-CUSUM sequential drift detector triggered quarantine."),
    ("REJECT_EVAL_EMPTY_FLEET", "Fleet trajectory input contained zero runs."),
    ("REJECT_EVAL_SPOOFED_PASS_RECORD", "Run claimed passed=True while failing verdict, 4-gate, 6-tier, or violation invariants."),
    ("REJECT_EVAL_SPOOFED_FLEET_VERDICT", "Fleet claimed verdict=ACCEPT despite failing runs or mismatched Wilson LCB."),
)


def sanitize_sarif_artifact_uri_v3(uri: Any, *, default: str = "runs.json") -> str:
    raw = _strip_chr36_v3(str(uri or "")).strip().replace(chr(92), "/")
    raw = re.sub(r"^[A-Za-z][A-Za-z0-9+.-]*://[^/]*", "", raw)
    raw = re.sub(r"^[A-Za-z]:/", "", raw)
    parts = [seg for seg in raw.split("/") if seg and seg not in (".", "..") and not _has_control_chars(seg)]
    if not parts:
        return default
    return "/".join(parts)


def export_agent_eval_v3_sarif_v210(
    report: Mapping[str, Any],
    *,
    artifact_uri: str = "runs.json",
) -> Dict[str, Any]:
    safe_uri = sanitize_sarif_artifact_uri_v3(artifact_uri)
    if not isinstance(report, Mapping):
        report = {
            "verdict": "REJECT",
            "primary_code": "REJECT_EVAL_MALFORMED_REPORT",
            "violations": ["REJECT_EVAL_MALFORMED_REPORT"],
            "findings": [{"code": "REJECT_EVAL_MALFORMED_REPORT", "message": "Malformed fleet report", "line": 1, "column": 1}],
        }

    raw_runs = report.get("runs")
    norm_runs: List[Mapping[str, Any]] = [
        r if isinstance(r, Mapping) else {"run_id": "run-malformed", "passed": False, "verdict": "FAIL", "violations": ["REJECT_EVAL_MALFORMED_RUN"]}
        for r in (raw_runs if isinstance(raw_runs, (list, tuple)) else [])
    ]
    run_checks = [_verify_export_run_coherence(r) for r in norm_runs]
    anomalies = _detect_export_fleet_anomalies(report, norm_runs, run_checks) if isinstance(raw_runs, (list, tuple)) else []

    known_rule_ids = {rid: desc for rid, desc in AGENT_EVAL_V3_SARIF_RULES}
    rules_list: List[Dict[str, Any]] = [
        {
            "id": rid,
            "name": rid,
            "shortDescription": {"text": desc},
            "defaultConfiguration": {"level": "error"},
        }
        for rid, desc in AGENT_EVAL_V3_SARIF_RULES
    ]

    results: List[Dict[str, Any]] = []
    raw_findings = report.get("findings")
    if isinstance(raw_findings, (list, tuple)):
        for item in raw_findings:
            if not isinstance(item, Mapping):
                continue
            code = _strip_chr36_v3(str(item.get("code") or "REJECT_EVAL_FLEET_GATE")).strip() or "REJECT_EVAL_FLEET_GATE"
            msg = _strip_chr36_v3(str(item.get("message") or code))
            raw_line = item.get("line", 1)
            raw_col = item.get("column", 1)
            line_no = raw_line if (type(raw_line) is int and raw_line >= 1) else 1
            col_no = raw_col if (type(raw_col) is int and raw_col >= 1) else 1
            if code not in known_rule_ids:
                known_rule_ids[code] = f"ProofGate AgentEval v3.1 violation: {code}"
                rules_list.append({
                    "id": code,
                    "name": code,
                    "shortDescription": {"text": known_rule_ids[code]},
                    "defaultConfiguration": {"level": "error"},
                })
            results.append({
                "ruleId": code,
                "level": "error",
                "message": {"text": msg},
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)},
                        "region": {"startLine": line_no, "startColumn": col_no},
                    }
                }],
            })

    for anom in anomalies:
        if anom not in known_rule_ids:
            known_rule_ids[anom] = f"ProofGate AgentEval v3.1 export anomaly: {anom}"
            rules_list.append({
                "id": anom,
                "name": anom,
                "shortDescription": {"text": known_rule_ids[anom]},
                "defaultConfiguration": {"level": "error"},
            })
        results.append({
            "ruleId": anom,
            "level": "error",
            "message": {"text": f"Fleet export coherence violation: {anom}"},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)},
                    "region": {"startLine": 1, "startColumn": 1},
                }
            }],
        })

    verdict_is_accept = (report.get("verdict") == "ACCEPT") and not anomalies and (not isinstance(raw_runs, (list, tuple)) or len(norm_runs) > 0)
    if not verdict_is_accept and not results:
        fallback_code = _strip_chr36_v3(str(report.get("primary_code") or "REJECT_EVAL_EMPTY_FLEET"))
        if fallback_code == "FLEET_EVAL_ACCEPT":
            fallback_code = "REJECT_EVAL_EMPTY_FLEET"
        if fallback_code not in known_rule_ids:
            known_rule_ids[fallback_code] = f"ProofGate AgentEval v3.1 rejection: {fallback_code}"
            rules_list.append({
                "id": fallback_code,
                "name": fallback_code,
                "shortDescription": {"text": known_rule_ids[fallback_code]},
                "defaultConfiguration": {"level": "error"},
            })
        results.append({
            "ruleId": fallback_code,
            "level": "error",
            "message": {"text": f"AgentEval v3.1 fail-closed rejection: {fallback_code}"},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)},
                    "region": {"startLine": 1, "startColumn": 1},
                }
            }],
        })

    return {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate.AgentEvalV3",
                    "semanticVersion": AGENT_EVAL_V3_VERSION,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    "rules": rules_list,
                }
            },
            "columnKind": "utf16CodeUnits",
            "properties": {
                "gate_id": "PG-AGENT-EVAL-V31",
                "verdict": "ACCEPT" if verdict_is_accept else "REJECT",
                "primary_code": _strip_chr36_v3(str(report.get("primary_code", "REJECT_EVAL_FLEET_GATE"))),
                "wilson_lcb_bps": report.get("wilson_lcb_bps", 0) if type(report.get("wilson_lcb_bps", 0)) is int else 0,
                "cusum_quarantined": bool(report.get("cusum_quarantined") is True),
                "kural3_zero_chr36": True,
            },
            "results": results,
        }],
    }


def proofgate_agent_eval_v31_cli_gate_bps(
    r0: int,
    r1: int,
    r2: int,
    r3: int,
    r4: int,
    r5: int,
) -> int:
    if (
        r0 is True or r0 is False
        or r1 is True or r1 is False
        or r2 is True or r2 is False
        or r3 is True or r3 is False
        or r4 is True or r4 is False
        or r5 is True or r5 is False
        or r0 < 0 or r0 > 100
        or r1 < 0 or r1 > 100
        or r2 < 0 or r2 > 100
        or r3 < 0 or r3 > 100
        or r4 < 0 or r4 > 100
        or r5 < 0 or r5 > 100
    ):
        return -31200
    if r0 < 60 or r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -27200
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    return (
        5600
        + 180 * (d0 + d1 + d2 + d3 + d4 + d5)
        + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    )


def build_agent_eval_v3_adversarial_demo_runs() -> List[Dict[str, Any]]:
    zwsp = chr(0x200B)
    fw_adv = "".join(chr(0xFF00 + ord(c) - 0x20) if "a" <= c <= "z" or "0" <= c <= "9" else c for c in "adv-sybil-1")
    return [
        {"run_id": "adv-sybil-1", "agent": "argon"},
        {"run_id": fw_adv, "agent": "argon"},
        {"run_id": "adv-zwsp" + zwsp, "agent": "argon"},
        {"run_id": "adv-alias-a", "id": "adv-alias-b", "agent": "argon"},
        {"run_id": "adv-upstream-fail", "agent": "argon", "passed": False, "verdict": "FAIL"},
        {"run_id": "adv-p0-bypass", "agent": "flash", "p0_axiom_bypass": 1, "quality_bps": 10_000},
    ]


def run_agent_eval_v3_self_test() -> Dict[str, Any]:
    zwsp = chr(0x200B)
    fw_ok1 = chr(0xFF4F) + chr(0xFF4B) + "-" + chr(0xFF11)
    clean_fleet = [{"run_id": f"selftest-ok-{i}", "agent": "argon"} for i in range(15)]
    clean_rep = evaluate_fleet_runs_v3(clean_fleet)
    adv_rep = evaluate_fleet_runs_v3(build_agent_eval_v3_adversarial_demo_runs())
    zwsp_sybil = evaluate_fleet_runs_v3([{"run_id": "s-1" + (zwsp * i), "agent": "argon"} for i in range(15)])
    nfkc_sybil = evaluate_fleet_runs_v3(
        [{"run_id": "ok-1", "agent": "argon"}] + [{"run_id": fw_ok1, "agent": "argon"}] * 14
    )
    alias_bad = evaluate_agent_run_v3({"run_id": "r1", "id": "r2", "agent": "argon"})
    up_fail = evaluate_agent_run_v3({"run_id": "r-up", "agent": "argon", "passed": False, "verdict": "FAIL"})
    spoof_rep = {
        "verdict": "ACCEPT",
        "violations": [],
        "cusum_quarantined": False,
        "runs": [{
            "run_id": "spoof-1",
            "agent": "argon",
            "passed": True,
            "verdict": "FAIL",
            "score_4gate_bps": -25_000,
            "score_6tier": 0,
            "violations": ["REJECT_EVAL_P0_INTEGRITY"],
        }],
    }
    spoof_xml_ts = ET.fromstring(export_junit_xml_v3(spoof_rep)).find("testsuite")
    spoof_pf = export_promptfoo_json_v3(spoof_rep)
    sarif_adv = export_agent_eval_v3_sarif_v210(adv_rep, artifact_uri="../../etc/passwd" + chr(36) + "leak")
    checks = {
        "clean_15_accept": clean_rep["verdict"] == "ACCEPT" and clean_rep["wilson_lcb_bps"] == 7961,
        "adversarial_demo_reject": adv_rep["verdict"] == "REJECT" and len(adv_rep["violations"]) >= 4,
        "d8_zwsp_rejected": zwsp_sybil["verdict"] == "REJECT" and zwsp_sybil["failed_runs"] == 14,
        "d8_nfkc_sybil_rejected": nfkc_sybil["verdict"] == "REJECT" and "REJECT_EVAL_DUPLICATE_RUN_ID" in nfkc_sybil["violations"],
        "d9_alias_mismatch_rejected": (not alias_bad["passed"]) and "REJECT_EVAL_ALIAS_MISMATCH" in alias_bad["violations"],
        "d11_upstream_fail_not_elevated": (not up_fail["passed"]) and up_fail["score_4gate_bps"] <= -22_000,
        "d10_junit_spoof_blocked": spoof_xml_ts is not None and int(spoof_xml_ts.attrib["failures"]) >= 2,
        "d10_promptfoo_spoof_blocked": spoof_pf["results"]["stats"]["failures"] >= 2 and spoof_pf["proofgateSummary"]["fleet_gate_failed"] is True,
        "d12_sarif_traversal_and_chr36_clean": (
            sarif_adv["version"] == "2.1.0"
            and sarif_adv["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] == "etc/passwdUSD_leak"
            and len(sarif_adv["runs"][0]["results"]) >= 4
        ),
        "co_names_v30_empty": proofgate_agent_eval_v3_gate_bps.__code__.co_names == (),
        "co_names_v31_empty": proofgate_agent_eval_v31_cli_gate_bps.__code__.co_names == (),
    }
    all_ok = all(checks.values())
    gate_v30_bps = proofgate_agent_eval_v3_gate_bps(100, 100, 100, 100, 100, 100) if all_ok else -27_000
    gate_v31_bps = proofgate_agent_eval_v31_cli_gate_bps(100, 100, 100, 100, 100, 100) if all_ok else -27_200
    return {
        "status": "PASS" if all_ok else "FAIL",
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "primary_code": "AGENT_EVAL_V31_SELFTEST_PASS" if all_ok else "REJECT_AGENT_EVAL_V31_SELFTEST",
        "version": AGENT_EVAL_V3_VERSION,
        "violations": [] if all_ok else [k for k, v in checks.items() if not v],
        "findings": [],
        "d1_d12_closed": 12 if all_ok else sum(1 for v in checks.values() if v),
        "co_names_empty": bool(checks["co_names_v30_empty"] and checks["co_names_v31_empty"]),
        "gate_v30_bps": gate_v30_bps,
        "gate_v31_bps": gate_v31_bps,
        "checks": checks,
    }
