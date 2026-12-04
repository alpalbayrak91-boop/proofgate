# SPDX-License-Identifier: MIT
"""ProofGate MCP Preflight Adapter for SpecGuard v1.3.0 + DivAlgo VS_2 (KOMUTAN-HAKEM-BLG-F39F8E6B).

Provides zero-dollar (KURAL-3, USD-only) STRICT/SHADOW MCP preflight evaluation with
fail-closed `min_vs2` validation (rejecting `bool`, `<= 0`, `NaN`/`Inf`, and invalid strings).
"""
from __future__ import annotations

import math
import pathlib
import sys
from typing import Any

_REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
for _cand in (str(_REPO_ROOT / "github" / "proofgate"), str(_REPO_ROOT)):
    if _cand not in sys.path:
        sys.path.insert(0, _cand)

try:
    import proofgate.specguard_preexec_conflict_gate as _SPECGUARD
except Exception:
    try:
        import specguard_preexec_conflict_gate as _SPECGUARD  # type: ignore[import-not-found]
    except Exception:
        _SPECGUARD = None


def _strict_bool(params: dict[str, Any], key: str, default: bool = False) -> bool:
    val = params.get(key, default)
    if type(val) is bool:
        return val
    raise ValueError(f"Parameter {key!r} must be a strict boolean")


def _validate_preflight_min_vs2(raw: Any) -> tuple[bool, float | None, str]:
    if type(raw) is bool:
        return False, None, f"min_vs2 cannot be boolean ({raw!r})"
    if type(raw) in (int, float):
        fv = float(raw)
        if not math.isfinite(fv) or fv <= 0.0:
            return False, None, f"min_vs2 must be finite and > 0, got {raw!r}"
        return True, fv, ""
    if type(raw) is str:
        s = raw.strip()
        if not s or s.lower() in {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"}:
            return False, None, f"min_vs2 string must be finite and > 0, got {raw!r}"
        try:
            fv = float(s)
        except ValueError:
            return False, None, f"min_vs2 cannot parse {raw!r}"
        if not math.isfinite(fv) or fv <= 0.0:
            return False, None, f"min_vs2 must be > 0, got {fv}"
        return True, fv, ""
    return False, None, f"min_vs2 has invalid type {type(raw).__qualname__}"


def evaluate_preexec_specguard_preflight(params: dict[str, Any]) -> dict[str, Any]:
    """Evaluate SpecGuard v1.3.0 Pre-Execution Conflict + DivAlgo VS_2 bundle for MCP preflight."""
    if _SPECGUARD is None:
        return {
            "allowed": False,
            "action": "BLOCK",
            "verdict": "REJECT",
            "reason_code": "DENY_SPECGUARD_MODULE_UNAVAILABLE",
            "primary_code": "DENY_SPECGUARD_MODULE_UNAVAILABLE",
            "advisory": "INSTALL_PROOFGATE_SPECGUARD_PREEXEC_CONFLICT_GATE",
            "cost_usd": "0.0000 USD",
        }
    if not isinstance(params, dict):
        return {
            "allowed": False,
            "action": "BLOCK",
            "verdict": "REJECT",
            "reason_code": "DENY_INVALID_PARAMS_OBJECT",
            "primary_code": "DENY_INVALID_PARAMS_OBJECT",
            "advisory": "PASS_DICT_PARAMS",
            "cost_usd": "0.0000 USD",
        }
    mode = str(params.get("mode") or params.get("preexec_specguard_mode") or "STRICT").strip().upper()
    if mode not in ("STRICT", "SHADOW"):
        return {
            "allowed": False,
            "action": "BLOCK",
            "verdict": "REJECT",
            "reason_code": "DENY_INVALID_SPECGUARD_MODE",
            "primary_code": "DENY_INVALID_SPECGUARD_MODE",
            "advisory": "USE_STRICT_OR_SHADOW_MODE",
            "cost_usd": "0.0000 USD",
        }
    use_selftest = _strict_bool(params, "selftest", False)
    use_adv_demo = _strict_bool(params, "adversarial_demo", False)
    include_sarif = _strict_bool(params, "include_sarif", False)
    if use_adv_demo:
        bundle_obj: dict[str, Any] = _SPECGUARD.build_preexec_specguard_adversarial_demo_bundle()
    elif use_selftest:
        bundle_obj = _SPECGUARD.build_preexec_specguard_selftest_bundle()
    elif isinstance(params.get("bundle"), dict):
        bundle_obj = dict(params["bundle"])
    elif isinstance(params.get("specguard_bundle"), dict):
        bundle_obj = dict(params["specguard_bundle"])
    else:
        bundle_obj = {}
        for k in (
            "specs",
            "spec_source",
            "test_source",
            "candidates",
            "min_vs2",
            "artifact_uri",
            "target_uri",
            "lean_certificate_pass_pct",
            "sarif_hygiene_pct",
        ):
            if k in params:
                bundle_obj[k] = params[k]
        if not bundle_obj:
            return {
                "allowed": False,
                "action": "BLOCK",
                "verdict": "REJECT",
                "reason_code": "DENY_SPECGUARD_EMPTY_BUNDLE",
                "primary_code": "DENY_SPECGUARD_EMPTY_BUNDLE",
                "advisory": "PROVIDE_BUNDLE_OR_SELFTEST_FLAG",
                "cost_usd": "0.0000 USD",
            }

    default_uri = str(
        params.get("artifact_uri")
        or params.get("target_uri")
        or bundle_obj.get("artifact_uri")
        or bundle_obj.get("target_uri")
        or "specguard_preflight.py"
    )
    min_vs2_raw = params["min_vs2"] if "min_vs2" in params else bundle_obj.get("min_vs2", 2.0)
    ok_thr, min_vs2_val, thr_err = _validate_preflight_min_vs2(min_vs2_raw)
    if not ok_thr or min_vs2_val is None:
        return {
            "allowed": False,
            "action": "BLOCK",
            "mode": mode,
            "verdict": "REJECT",
            "reason_code": "DENY_INVALID_MIN_VS2_THRESHOLD",
            "primary_code": "SG-DIV-003",
            "gate_bps": -30000,
            "violations": ["SG-DIV-003"],
            "error": thr_err.replace(chr(36), ""),
            "cost_usd": "0.0000 USD",
        }
    bundle_obj["min_vs2"] = min_vs2_val
    rep = _SPECGUARD.audit_preexec_specguard_bundle(bundle_obj, default_uri=default_uri, min_vs2=min_vs2_val)
    accepted = rep.get("verdict") == "ACCEPT"
    if accepted:
        allowed = True
        action = "ALLOW"
        reason_code = "ALLOW_PREEXEC_SPECGUARD_CLEAN"
    elif mode == "SHADOW":
        allowed = True
        action = "SHADOW_WARN"
        reason_code = "SHADOW_WARN_PREEXEC_SPECGUARD_CONFLICT"
    else:
        allowed = False
        action = "BLOCK"
        reason_code = "DENY_PREEXEC_SPECGUARD_CONFLICT"
    out: dict[str, Any] = {
        "allowed": allowed,
        "action": action,
        "mode": mode,
        "verdict": rep.get("verdict", "REJECT"),
        "reason_code": reason_code,
        "primary_code": rep.get("primary_code", ""),
        "gate_bps": rep.get("gate_bps", -30000),
        "violations": rep.get("violations", []),
        "specguard_report": rep,
        "cost_usd": "0.0000 USD",
    }
    if include_sarif:
        out["sarif"] = _SPECGUARD.export_preexec_specguard_sarif_v210(
            rep,
            artifact_uri=default_uri,
            include_schema_uri=False,
        )
    return out
