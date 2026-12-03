# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate Acoustic Bragg Defect-Cavity Gate with Mandatory Bloch Pre-Filter.

Integrates the verified transfer-matrix resonance operators from:
  - tools/acoustic_bragg_defect_cavity_proofgate.py & formal/AcousticBraggTmmUnimodularProof.lean
  - tools/acoustic_bragg_defect_cavity_v2_coupled_lossy_proofgate.py & formal/AcousticBraggDefectCavityCoupledSoundness.lean

Hardening closures (D1-D6):
  D1: Fail-closed validation against bool, NaN, Inf, non-positive impedance, zero contrast (eta==1).
  D2: Open Bloch stopband (d_minus < delta < d_plus), fundamental Brillouin zone (0, pi), and
      direct dispersion check |Tr(B)/2| > 1.0 to eliminate band-edge and k*pi aliasing.
  D3: Mandatory Bloch stopband pre-filter (blocks sidelobe leakage unless explicit diagnostic
      allow_unsafe_prefilter_bypass=True is set, which emits PG-BRAGG-UNSAFE-PREFILTER-BYPASS).
  D4: IEEE-754 float64 overflow guard (1 <= m <= 40, eta**(2*m) <= 1e140) plus live unimodularity
      |det(M) - 1| < 1e-8 and passivity (R >= 0, T >= 0, R + T <= 1 + 1e-8) verification.
  D5: Unified single-cavity (symmetric/asymmetric, lossy) and 2nd-order coupled dual-cavity API.
  D6: Non-compensatory score_bps (reject 0..3 vs accept 15000..20000 for threshold=0.5) and
      zero-chr(36) SARIF v2.1.0 export.

Zero external dependencies (Python >= 3.10 stdlib only). KURAL-3 compliant (0 ASCII-36 bytes).
"""
from __future__ import annotations

import cmath
import math
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

MODULE_VERSION_BRAGG_CAVITY = "1.0.0"

Mat2 = Tuple[complex, complex, complex, complex]

MAX_BILAYERS_HARD_CAP = 40
MAX_CONTRAST_POWER = 1e140
NUMERIC_TOL = 1e-8
BLOCH_DISPERSION_EPS = 1e-12

BRAGG_RULE_CATALOG: Tuple[Dict[str, str], ...] = (
    {
        "id": "PG-BRAGG-INVALID-INPUT",
        "name": "BraggInvalidInput",
        "shortDescription": "Non-finite, boolean, non-positive, zero-contrast, or out-of-range Bragg gate input.",
        "defaultLevel": "error",
    },
    {
        "id": "PG-BRAGG-NUMERIC-OVERFLOW",
        "name": "BraggNumericOverflow",
        "shortDescription": "Transfer-matrix contrast power exceeds float64 safe bound or violates det(M)=1 / passivity.",
        "defaultLevel": "error",
    },
    {
        "id": "PG-BRAGG-OUTSIDE-STOPBAND",
        "name": "BraggOutsideBlochStopband",
        "shortDescription": "Phase delta lies outside open fundamental Bloch stopband or fails |Tr(B)/2| > 1.",
        "defaultLevel": "error",
    },
    {
        "id": "PG-BRAGG-UNSAFE-PREFILTER-BYPASS",
        "name": "BraggUnsafePrefilterBypass",
        "shortDescription": "Diagnostic bypass of mandatory Bloch stopband pre-filter exposes sidelobe leakage.",
        "defaultLevel": "warning",
    },
    {
        "id": "PG-BRAGG-STOPBAND-ATTENUATED",
        "name": "BraggStopbandAttenuated",
        "shortDescription": "Transmission T(delta) inside Bloch stopband falls below pass threshold.",
        "defaultLevel": "error",
    },
)


@dataclass(frozen=True)
class BraggCavityGateResult:
    """Immutable structured result from ProofGate Bragg cavity evaluation."""

    passed: bool
    decision: str
    rule_id: Optional[str]
    score_bps: int
    mode: str
    phase_over_pi: Optional[float]
    in_stopband: bool
    bloch_half_trace_abs: Optional[float]
    T: Optional[float]
    R: Optional[float]
    A: Optional[float]
    attenuation_dB: Optional[float]
    det_err: Optional[float]
    findings: Tuple[Dict[str, Any], ...]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "passed": self.passed,
            "decision": self.decision,
            "rule_id": self.rule_id,
            "score_bps": self.score_bps,
            "mode": self.mode,
            "phase_over_pi": self.phase_over_pi,
            "in_stopband": self.in_stopband,
            "bloch_half_trace_abs": self.bloch_half_trace_abs,
            "T": self.T,
            "R": self.R,
            "A": self.A,
            "attenuation_dB": self.attenuation_dB,
            "det_err": self.det_err,
            "findings": [dict(f) for f in self.findings],
        }


def _is_valid_real(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val))


def _is_valid_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _validate_impedances(
    z1: Any, z2: Any, z_defect: Any, z0: Any, zs: Any
) -> Optional[str]:
    for name, val in (("z1", z1), ("z2", z2), ("z_defect", z_defect), ("z0", z0), ("zs", zs)):
        if not _is_valid_real(val) or float(val) <= 0.0:
            return f"Invalid positive finite impedance for {name}"
    if float(z1) == float(z2):
        return "Zero impedance contrast (z1 == z2): Bloch stopband width is zero"
    return None


def _reject_result(
    *, mode: str, rule_id: str, decision: str, score_bps: int, message: str,
    phase_over_pi: Optional[float] = None,
    in_stopband: bool = False,
    bloch_half_trace_abs: Optional[float] = None,
    T: Optional[float] = None,
    R: Optional[float] = None,
    A: Optional[float] = None,
    attenuation_dB: Optional[float] = None,
    det_err: Optional[float] = None,
) -> Dict[str, Any]:
    finding = {"rule_id": rule_id, "level": "error", "message": message}
    res = BraggCavityGateResult(
        passed=False,
        decision=decision,
        rule_id=rule_id,
        score_bps=score_bps,
        mode=mode,
        phase_over_pi=phase_over_pi,
        in_stopband=in_stopband,
        bloch_half_trace_abs=bloch_half_trace_abs,
        T=T,
        R=R,
        A=A,
        attenuation_dB=attenuation_dB,
        det_err=det_err,
        findings=(finding,),
    )
    return res.to_dict()


def layer_matrix_complex(z: float, delta_c: complex) -> Mat2:
    """2x2 acoustic transfer matrix for complex phase delta_c = delta - i*gamma (det = 1)."""
    c = cmath.cos(delta_c)
    s = cmath.sin(delta_c)
    return (c, 1j * z * s, 1j * s / z, c)


def mat_mul(a: Mat2, b: Mat2) -> Mat2:
    return (
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    )


def mat_det(m: Mat2) -> complex:
    return m[0] * m[3] - m[1] * m[2]


def stack_rt_complex(
    layers: Sequence[Tuple[float, complex]],
    z0: float,
    zs: float,
) -> Tuple[float, float, float, complex, Mat2]:
    """Compute (R, T, A=1-R-T, det(M), M) for an arbitrary complex-phase layer stack."""
    m: Mat2 = (1.0 + 0.0j, 0.0 + 0.0j, 0.0 + 0.0j, 1.0 + 0.0j)
    for z, ph in layers:
        m = mat_mul(m, layer_matrix_complex(z, ph))
    m11, m12, m21, m22 = m
    a_term = m11 + m12 / zs
    b_term = z0 * (m21 + m22 / zs)
    denom = a_term + b_term
    if denom == 0.0 or not (math.isfinite(denom.real) and math.isfinite(denom.imag)):
        return float("nan"), float("nan"), float("nan"), mat_det(m), m
    r = (a_term - b_term) / denom
    t = 2.0 / denom
    R = abs(r) ** 2
    T = (z0 / zs) * (abs(t) ** 2)
    A = 1.0 - R - T
    return R, T, A, mat_det(m), m


def bloch_stopband(z1: float, z2: float) -> Tuple[float, float, float]:
    """Fundamental Brillouin zone Bloch stopband (d_minus, d_plus, width) in (0, pi)."""
    if not (_is_valid_real(z1) and _is_valid_real(z2)) or float(z1) <= 0.0 or float(z2) <= 0.0:
        raise ValueError("Impedances z1 and z2 must be finite positive numbers")
    zf1, zf2 = float(z1), float(z2)
    if zf1 == zf2:
        raise ValueError("Impedances z1 and z2 must differ for a non-empty Bloch stopband")
    eta = max(zf1, zf2) / min(zf1, zf2)
    d_minus = math.asin(2.0 * math.sqrt(eta) / (eta + 1.0))
    d_plus = math.pi - d_minus
    return d_minus, d_plus, d_plus - d_minus


def bloch_half_trace(phase_delta: float, z1: float, z2: float) -> float:
    """Exact bilayer half-trace a(delta) = cos^2(delta) - 0.5*(z1/z2 + z2/z1)*sin^2(delta)."""
    alpha = 0.5 * (z1 / z2 + z2 / z1)
    c = math.cos(phase_delta)
    s = math.sin(phase_delta)
    return c * c - alpha * s * s


def is_strictly_in_fundamental_bloch_stopband(
    phase_delta: float, z1: float, z2: float
) -> Tuple[bool, float]:
    """Return (in_strict_stopband, |Tr(B)/2|) enforcing open (d_minus, d_plus) and |a(delta)| > 1."""
    d_minus, d_plus, _ = bloch_stopband(z1, z2)
    half_tr_abs = abs(bloch_half_trace(phase_delta, z1, z2))
    in_fundamental = (0.0 < phase_delta < math.pi) and (d_minus < phase_delta < d_plus)
    evanescent = half_tr_abs > 1.0 + BLOCH_DISPERSION_EPS
    return (in_fundamental and evanescent), half_tr_abs


def asymmetric_single_cavity_layers(
    m_left: int,
    m_right: int,
    z1: float,
    z2: float,
    z_defect: float,
    delta_c: complex,
    defect_detune: float = 0.0,
) -> List[Tuple[float, complex]]:
    """[Z1, Z2]^m_left + [Z_d @ (2*delta_c + defect_detune)] + [Z2, Z1]^m_right."""
    left = [(z1, delta_c), (z2, delta_c)] * m_left
    defect = [(z_defect, 2.0 * delta_c + defect_detune)]
    right = [(z2, delta_c), (z1, delta_c)] * m_right
    return left + defect + right


def coupled_dual_cavity_layers(
    m_outer: int,
    m_center: int,
    z1: float,
    z2: float,
    z_defect: float,
    delta_c: complex,
) -> List[Tuple[float, complex]]:
    """[Z1, Z2]^m_outer + D + [Z2, Z1]^m_center + D + [Z1, Z2]^m_outer."""
    left = [(z1, delta_c), (z2, delta_c)] * m_outer
    d_layer = [(z_defect, 2.0 * delta_c)]
    mid = [(z2, delta_c), (z1, delta_c)] * m_center
    right = [(z1, delta_c), (z2, delta_c)] * m_outer
    return left + d_layer + mid + d_layer + right


def asymmetric_center_transmission_analytic(m_left: int, m_right: int, z1: float, z2: float) -> float:
    """Closed-form matched-substrate center transmission sech^2((m_left - m_right) * ln(z1/z2))."""
    eta = float(z1) / float(z2)
    dm = m_left - m_right
    return 4.0 / ((eta ** dm + eta ** (-dm)) ** 2)


def asymmetric_optimal_substrate_impedance(m_left: int, m_right: int, z1: float, z2: float, z0: float) -> float:
    """Substrate impedance Z_s_opt = Z0 * (Z2/Z1)^(2*(m_left - m_right)) restoring exact T(pi/2)=1."""
    dm = m_left - m_right
    return float(z0) * ((float(z2) / float(z1)) ** (2 * dm))


def max_safe_bilayers_for_loss(
    gamma_noise: float,
    z1: float = 1.5,
    z2: float = 4.2,
    z_defect: float = 1.5,
    z0: float = 1.5,
    pass_threshold: float = 0.5,
    m_cap: int = 12,
) -> int:
    """Return largest symmetric m in 1..m_cap keeping peak T(pi/2 - i*gamma) >= pass_threshold."""
    if not _is_valid_real(gamma_noise) or float(gamma_noise) < 0.0:
        raise ValueError("gamma_noise must be finite and >= 0")
    if not _is_valid_int(m_cap) or m_cap < 1 or m_cap > MAX_BILAYERS_HARD_CAP:
        raise ValueError(f"m_cap must be integer in 1..{MAX_BILAYERS_HARD_CAP}")
    best_m = 0
    eta = max(float(z1), float(z2)) / min(float(z1), float(z2))
    for m in range(1, m_cap + 1):
        if (2 * m) * math.log10(eta) > math.log10(MAX_CONTRAST_POWER):
            break
        _, T_c, _, det_m, _ = stack_rt_complex(
            asymmetric_single_cavity_layers(m, m, z1, z2, z_defect, complex(0.5 * math.pi, -float(gamma_noise))),
            z0,
            z0,
        )
        if not math.isfinite(T_c) or abs(det_m - 1.0) >= NUMERIC_TOL:
            break
        if T_c >= pass_threshold:
            best_m = m
    return best_m


def _check_overflow_bound(total_bilayers_scale: int, z1: float, z2: float) -> bool:
    eta = max(z1, z2) / min(z1, z2)
    return (total_bilayers_scale * math.log10(eta)) <= math.log10(MAX_CONTRAST_POWER)


def _evaluate_cavity_core(
    *,
    mode: str,
    layers: Sequence[Tuple[float, complex]],
    phase_delta: float,
    z1: float,
    z2: float,
    z0: float,
    zs: float,
    pass_threshold: float,
    enforce_stopband_prefilter: bool,
    allow_unsafe_prefilter_bypass: bool,
) -> Dict[str, Any]:
    in_stopband, half_tr_abs = is_strictly_in_fundamental_bloch_stopband(phase_delta, z1, z2)
    phase_over_pi = round(phase_delta / math.pi, 6)

    R, T, A, det_m, _ = stack_rt_complex(layers, z0, zs)
    det_err = abs(det_m - 1.0)
    if (
        not (math.isfinite(R) and math.isfinite(T) and math.isfinite(A) and math.isfinite(det_err))
        or det_err >= NUMERIC_TOL
        or R < -NUMERIC_TOL
        or T < -NUMERIC_TOL
        or (R + T) > 1.0 + NUMERIC_TOL
    ):
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-NUMERIC-OVERFLOW",
            decision="REJECT_NUMERIC_INVARIANT_VIOLATION",
            score_bps=0,
            message=f"Unimodularity or passivity violated (det_err={det_err}, R={R}, T={T})",
            phase_over_pi=phase_over_pi,
            in_stopband=in_stopband,
            bloch_half_trace_abs=half_tr_abs,
            T=T if math.isfinite(T) else None,
            R=R if math.isfinite(R) else None,
            A=A if math.isfinite(A) else None,
            det_err=det_err if math.isfinite(det_err) else None,
        )

    att_dB = round(-10.0 * math.log10(max(T, 1e-300)), 4)

    if not enforce_stopband_prefilter:
        if not allow_unsafe_prefilter_bypass:
            return _reject_result(
                mode=mode,
                rule_id="PG-BRAGG-UNSAFE-PREFILTER-BYPASS",
                decision="REJECT_UNSAFE_PREFILTER_BYPASS_DENIED",
                score_bps=2,
                message="Disabling Bloch stopband pre-filter requires explicit allow_unsafe_prefilter_bypass=True",
                phase_over_pi=phase_over_pi,
                in_stopband=in_stopband,
                bloch_half_trace_abs=half_tr_abs,
                T=T,
                R=R,
                A=A,
                attenuation_dB=att_dB,
                det_err=det_err,
            )
        bypass_finding = {
            "rule_id": "PG-BRAGG-UNSAFE-PREFILTER-BYPASS",
            "level": "warning",
            "message": "Diagnostic mode: Bloch stopband pre-filter bypassed; sidelobe leakage is unguarded.",
        }
        passed = T >= pass_threshold
        decision = "DIAGNOSTIC_PASS_UNGUARDED" if passed else "DIAGNOSTIC_REJECT_UNGUARDED"
        res = BraggCavityGateResult(
            passed=passed,
            decision=decision,
            rule_id="PG-BRAGG-UNSAFE-PREFILTER-BYPASS",
            score_bps=2,
            mode=mode,
            phase_over_pi=phase_over_pi,
            in_stopband=in_stopband,
            bloch_half_trace_abs=half_tr_abs,
            T=T,
            R=R,
            A=A,
            attenuation_dB=att_dB,
            det_err=det_err,
            findings=(bypass_finding,),
        )
        return res.to_dict()

    if not in_stopband:
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-OUTSIDE-STOPBAND",
            decision="REJECT_OUTSIDE_BLOCH_STOPBAND",
            score_bps=1,
            message=(
                f"Phase {phase_over_pi}*pi outside strict fundamental Bloch stopband "
                f"(|Tr(B)/2|={half_tr_abs:.6f})"
            ),
            phase_over_pi=phase_over_pi,
            in_stopband=False,
            bloch_half_trace_abs=half_tr_abs,
            T=T,
            R=R,
            A=A,
            attenuation_dB=att_dB,
            det_err=det_err,
        )

    if T >= pass_threshold:
        score_bps = 10000 + min(10000, max(0, int(round(10000.0 * T))))
        decision = "PASS_RESONANT_CAVITY" if mode == "single" else "PASS_FLAT_TOP_DUAL_CAVITY"
        res = BraggCavityGateResult(
            passed=True,
            decision=decision,
            rule_id=None,
            score_bps=score_bps,
            mode=mode,
            phase_over_pi=phase_over_pi,
            in_stopband=True,
            bloch_half_trace_abs=half_tr_abs,
            T=T,
            R=R,
            A=A,
            attenuation_dB=att_dB,
            det_err=det_err,
            findings=(),
        )
        return res.to_dict()

    return _reject_result(
        mode=mode,
        rule_id="PG-BRAGG-STOPBAND-ATTENUATED",
        decision="REJECT_STOPBAND_ATTENUATED",
        score_bps=3,
        message=f"Transmission T={T:.6e} below pass_threshold={pass_threshold} (attenuation={att_dB} dB)",
        phase_over_pi=phase_over_pi,
        in_stopband=True,
        bloch_half_trace_abs=half_tr_abs,
        T=T,
        R=R,
        A=A,
        attenuation_dB=att_dB,
        det_err=det_err,
    )


def proofgate_bragg_cavity_gate(
    phase_delta: float,
    m_bilayers: int = 4,
    z1: float = 1.5,
    z2: float = 4.2,
    z_defect: float = 1.5,
    z0: float = 1.5,
    zs: Optional[float] = None,
    m_right: Optional[int] = None,
    gamma_noise: float = 0.0,
    pass_threshold: float = 0.5,
    enforce_stopband_prefilter: bool = True,
    allow_unsafe_prefilter_bypass: bool = False,
) -> Dict[str, Any]:
    """ProofGate single-cavity Bragg narrow-band gate with mandatory Bloch stopband pre-filter."""
    mode = "single"
    if not _is_valid_real(phase_delta):
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message="phase_delta must be a finite non-boolean real number",
        )
    if not _is_valid_int(m_bilayers) or m_bilayers < 1 or m_bilayers > MAX_BILAYERS_HARD_CAP:
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message=f"m_bilayers must be an integer in 1..{MAX_BILAYERS_HARD_CAP}",
        )
    mr = m_bilayers if m_right is None else m_right
    if not _is_valid_int(mr) or mr < 1 or mr > MAX_BILAYERS_HARD_CAP:
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message=f"m_right must be an integer in 1..{MAX_BILAYERS_HARD_CAP}",
        )
    z_sub = z0 if zs is None else zs
    imp_err = _validate_impedances(z1, z2, z_defect, z0, z_sub)
    if imp_err is not None:
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message=imp_err,
        )
    if not _is_valid_real(gamma_noise) or float(gamma_noise) < 0.0:
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message="gamma_noise must be a finite real number >= 0",
        )
    if not _is_valid_real(pass_threshold) or not (0.0 < float(pass_threshold) <= 1.0):
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message="pass_threshold must be a finite real number in (0, 1]",
        )
    if not isinstance(enforce_stopband_prefilter, bool) or not isinstance(allow_unsafe_prefilter_bypass, bool):
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message="Prefilter flags must be booleans",
        )

    zf1, zf2, zfd, zf0, zfs = float(z1), float(z2), float(z_defect), float(z0), float(z_sub)
    if not _check_overflow_bound(m_bilayers + mr, zf1, zf2):
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-NUMERIC-OVERFLOW",
            decision="REJECT_NUMERIC_OVERFLOW_BOUND",
            score_bps=0,
            message=f"Contrast power eta^(m_left+m_right) exceeds safe float64 bound {MAX_CONTRAST_POWER:.0e}",
            phase_over_pi=round(float(phase_delta) / math.pi, 6),
        )

    layers = asymmetric_single_cavity_layers(
        m_bilayers, mr, zf1, zf2, zfd, complex(float(phase_delta), -float(gamma_noise))
    )
    return _evaluate_cavity_core(
        mode=mode,
        layers=layers,
        phase_delta=float(phase_delta),
        z1=zf1,
        z2=zf2,
        z0=zf0,
        zs=zfs,
        pass_threshold=float(pass_threshold),
        enforce_stopband_prefilter=enforce_stopband_prefilter,
        allow_unsafe_prefilter_bypass=allow_unsafe_prefilter_bypass,
    )


def proofgate_dual_cavity_gate(
    phase_delta: float,
    m_outer: int = 2,
    m_center: Optional[int] = None,
    z1: float = 1.5,
    z2: float = 4.2,
    z_defect: float = 1.5,
    z0: float = 1.5,
    zs: Optional[float] = None,
    gamma_noise: float = 0.0,
    pass_threshold: float = 0.5,
    enforce_stopband_prefilter: bool = True,
    allow_unsafe_prefilter_bypass: bool = False,
) -> Dict[str, Any]:
    """ProofGate 2nd-order coupled dual-cavity Bragg filter (default m_center = 2*m_outer flat-top)."""
    mode = "dual"
    if not _is_valid_real(phase_delta):
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message="phase_delta must be a finite non-boolean real number",
        )
    if not _is_valid_int(m_outer) or m_outer < 1 or m_outer > MAX_BILAYERS_HARD_CAP:
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message=f"m_outer must be an integer in 1..{MAX_BILAYERS_HARD_CAP}",
        )
    mc = (2 * m_outer) if m_center is None else m_center
    if not _is_valid_int(mc) or mc < 1 or mc > (2 * MAX_BILAYERS_HARD_CAP):
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message=f"m_center must be an integer in 1..{2 * MAX_BILAYERS_HARD_CAP}",
        )
    z_sub = z0 if zs is None else zs
    imp_err = _validate_impedances(z1, z2, z_defect, z0, z_sub)
    if imp_err is not None:
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message=imp_err,
        )
    if not _is_valid_real(gamma_noise) or float(gamma_noise) < 0.0:
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message="gamma_noise must be a finite real number >= 0",
        )
    if not _is_valid_real(pass_threshold) or not (0.0 < float(pass_threshold) <= 1.0):
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message="pass_threshold must be a finite real number in (0, 1]",
        )
    if not isinstance(enforce_stopband_prefilter, bool) or not isinstance(allow_unsafe_prefilter_bypass, bool):
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-INVALID-INPUT",
            decision="REJECT_INVALID_INPUT",
            score_bps=0,
            message="Prefilter flags must be booleans",
        )

    zf1, zf2, zfd, zf0, zfs = float(z1), float(z2), float(z_defect), float(z0), float(z_sub)
    if not _check_overflow_bound(2 * m_outer + mc, zf1, zf2):
        return _reject_result(
            mode=mode,
            rule_id="PG-BRAGG-NUMERIC-OVERFLOW",
            decision="REJECT_NUMERIC_OVERFLOW_BOUND",
            score_bps=0,
            message=f"Dual-cavity contrast power exceeds safe float64 bound {MAX_CONTRAST_POWER:.0e}",
            phase_over_pi=round(float(phase_delta) / math.pi, 6),
        )

    layers = coupled_dual_cavity_layers(
        m_outer, mc, zf1, zf2, zfd, complex(float(phase_delta), -float(gamma_noise))
    )
    return _evaluate_cavity_core(
        mode=mode,
        layers=layers,
        phase_delta=float(phase_delta),
        z1=zf1,
        z2=zf2,
        z0=zf0,
        zs=zfs,
        pass_threshold=float(pass_threshold),
        enforce_stopband_prefilter=enforce_stopband_prefilter,
        allow_unsafe_prefilter_bypass=allow_unsafe_prefilter_bypass,
    )


def export_bragg_cavity_sarif_v210(
    gate_results: Sequence[Dict[str, Any]],
    artifact_uri: str = "proofgate/bragg_cavity_gate.py",
) -> Dict[str, Any]:
    """Export Bragg cavity gate findings as KURAL-3 compliant (zero chr(36)) SARIF v2.1.0."""
    rules = [
        {
            "id": r["id"],
            "name": r["name"],
            "shortDescription": {"text": r["shortDescription"]},
            "defaultConfiguration": {"level": r["defaultLevel"]},
        }
        for r in BRAGG_RULE_CATALOG
    ]
    sarif_results: List[Dict[str, Any]] = []
    for idx, res in enumerate(gate_results):
        for finding in res.get("findings", ()):
            sarif_results.append(
                {
                    "ruleId": str(finding["rule_id"]),
                    "level": str(finding.get("level", "error")),
                    "message": {"text": str(finding["message"])},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": artifact_uri},
                                "region": {"startLine": idx + 1},
                            }
                        }
                    ],
                    "properties": {
                        "decision": res.get("decision"),
                        "score_bps": res.get("score_bps"),
                        "mode": res.get("mode"),
                    },
                }
            )
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-BraggCavityGate",
                        "version": MODULE_VERSION_BRAGG_CAVITY,
                        "rules": rules,
                    }
                },
                "results": sarif_results,
            }
        ],
    }


__all__ = [
    "BLOCH_DISPERSION_EPS",
    "BRAGG_RULE_CATALOG",
    "BraggCavityGateResult",
    "MAX_BILAYERS_HARD_CAP",
    "MAX_CONTRAST_POWER",
    "MODULE_VERSION_BRAGG_CAVITY",
    "NUMERIC_TOL",
    "asymmetric_center_transmission_analytic",
    "asymmetric_optimal_substrate_impedance",
    "asymmetric_single_cavity_layers",
    "bloch_half_trace",
    "bloch_stopband",
    "coupled_dual_cavity_layers",
    "export_bragg_cavity_sarif_v210",
    "is_strictly_in_fundamental_bloch_stopband",
    "layer_matrix_complex",
    "mat_det",
    "mat_mul",
    "max_safe_bilayers_for_loss",
    "proofgate_bragg_cavity_gate",
    "proofgate_dual_cavity_gate",
    "stack_rt_complex",
]
