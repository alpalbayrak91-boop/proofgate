# SPDX-License-Identifier: MIT
"""Deterministic Lean 4 specification-faithfulness, hygiene, vacuity, G30 polarity/DBM/CompGuard, G78 FlashProve-Next, and v13.4 SetOption CLI-override gate (v2.6 Hardened).

Closes PG-DL-U4 (multiline @[...] & open ... in theorem visibility + fail-closed REJECT_UNTERMINATED_ATTRIBUTE),
PG-DL-U5 (discrete Nat/Int interval squeeze & finite != / ≠ exhaustion vacuity), explicit .{u, v} universe stripping,
OC-EMI-V591-D0 (G30 dual-alias export parity), G30-D0-HARD-01..06 (standalone fail-closed PG-34 v4 import,
exact G30 rule-to-violation mapping without raw slash-in-src false positives, subtype // exclusion,
mixed discrete/continuous DBM soundness, theorem-slice boundary isolation, and code-only CompGuard lease checks),
G78 FlashProve-Next (arXiv:2611.33741v1) rounding-contract & refusal-bit leak rules,
and ProofGate v13.4.2 SetOption CLI-override guard (PG-V134-D1..D7) wired into check_lean_source & SARIF.
Zero chr(36) policy compliant (USD only).
"""
from __future__ import annotations
import sys as _sys, types as _types
if __name__ not in _sys.modules:
    _m = _types.ModuleType(__name__)
    _sys.modules[__name__] = _m

from collections import defaultdict
from dataclasses import asdict, dataclass, field
import bisect
import hashlib
import json
import re
import unicodedata
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple


def _load_proofgate_sibling(mod_name: str):
    """Load a sibling module even when lean_gate.py is executed standalone via spec_from_file_location."""
    import importlib, importlib.util, pathlib as _pl, sys as _sys
    try:
        return importlib.import_module(f".{mod_name}", package=__package__ or "proofgate")
    except Exception:
        pass
    try:
        return importlib.import_module(f"proofgate.{mod_name}")
    except Exception:
        pass
    sib_path = _pl.Path(__file__).resolve().parent / f"{mod_name}.py"
    spec = importlib.util.spec_from_file_location(f"_pg_standalone_{mod_name}", sib_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load sibling module {mod_name} from {sib_path}")
    mod = importlib.util.module_from_spec(spec)
    _sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod

STANDARD_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

_FALLBACK_HARDENED_LEAN_CLI_FLAGS: Tuple[str, ...] = (
    "--trust=0",
    "-DwarningAsError=true",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-Dlinter.unusedVariables=true",
    "-DmaxHeartbeats=200000",
)

try:
    from .v134_setoption_guard import (
        HARDENED_LEAN_CLI_FLAGS,
        static_audit_lean_source as _v134_static_audit_lean_source,
    )
except ImportError:
    try:
        from v134_setoption_guard import (  # type: ignore[no-redef]
            HARDENED_LEAN_CLI_FLAGS,
            static_audit_lean_source as _v134_static_audit_lean_source,
        )
    except ImportError:
        HARDENED_LEAN_CLI_FLAGS = _FALLBACK_HARDENED_LEAN_CLI_FLAGS
        _v134_static_audit_lean_source = None  # type: ignore[assignment]

_FALLBACK_SM_BANG_HEAD_RE = re.compile(r'\b[sm]!\s*"([^"]*)')
_FALLBACK_UNESCAPED_LBRACE_RE = re.compile(r"(?<!\\)(?:\\\\)*\{")
_FALLBACK_SORRY_ADMIT_RE = re.compile(r"\b(?:sorry|admit)\b")


def _fallback_find_v4_sm_interp_sorry_admit_span(src: str) -> Optional[Tuple[int, int]]:
    if "sorry" not in src and "admit" not in src:
        return None
    for m in _FALLBACK_SM_BANG_HEAD_RE.finditer(src):
        body = m.group(1)
        if "}" not in body or ("sorry" not in body and "admit" not in body):
            continue
        parts = body.split("}")
        off = m.start(1)
        for seg in parts[:-1]:
            if "sorry" in seg or "admit" in seg:
                mb = _FALLBACK_UNESCAPED_LBRACE_RE.search(seg)
                if mb is not None and _FALLBACK_SORRY_ADMIT_RE.search(seg, mb.end()) is not None:
                    return (m.start(), off + len(seg) + 1)
            off += len(seg) + 1
    return None


try:
    from .pg34_v4_paranoid_cache_comparator_gate import (
        audit_lean436_native_and_interp_v4,
        find_v4_sm_interp_sorry_admit_span,
    )
except ImportError:
    try:
        from pg34_v4_paranoid_cache_comparator_gate import (  # type: ignore[no-redef]
            audit_lean436_native_and_interp_v4,
            find_v4_sm_interp_sorry_admit_span,
        )
    except ImportError:
        find_v4_sm_interp_sorry_admit_span = _fallback_find_v4_sm_interp_sorry_admit_span  # type: ignore[assignment]

        def audit_lean436_native_and_interp_v4(
            lean_source: str,
            printed_axioms: Iterable[str] = (),
        ) -> Dict[str, Any]:
            """Deterministic fail-closed PG-34 v4 fallback when lean_gate.py is loaded standalone (G30-D0-HARD-01)."""
            reasons: List[str] = []
            src = lean_source or ""
            if re.search(r"\bdecide\s+\+native\b", src):
                reasons.append("NATIVE_EVAL_DECIDE_PLUS_NATIVE")
            if re.search(r"\b(?:Lean\s*\.\s*Meta\s*\.\s*)?nativeEqTrue\b", src):
                reasons.append("NATIVE_EVAL_METAPROG_NATIVE_EQ_TRUE")
            if re.search(r"\b(?:native_decide|bv_decide|bv_check)\b", src):
                reasons.append("NATIVE_EVAL_TACTIC")
            if _fallback_find_v4_sm_interp_sorry_admit_span(src) is not None:
                reasons.append("INTERP_STRING_SORRY_OR_ADMIT_EVASION")
            for ax in printed_axioms:
                ax_s = str(ax).strip()
                if not ax_s:
                    continue
                if "_native" in ax_s:
                    reasons.append(f"NATIVE_EVAL_AXIOM:{ax_s}")
                elif ax_s not in STANDARD_AXIOMS:
                    reasons.append(f"NONSTANDARD_AXIOM:{ax_s}")
            return {"safe": len(reasons) == 0, "reasons": sorted(set(reasons))}

_TRIVIAL_TACTICS: frozenset[str] = frozenset({
    "decide",
    "omega",
    "rfl",
    "trivial",
    "simp",
    "norm_num",
})

UNINHABITED_DOMAIN_FORMS: frozenset[str] = frozenset({
    "Empty",
    "PEmpty",
    "False",
    "Fin 0",
    "Fin (0)",
    "Fin Nat.zero",
    "PLift False",
    "PLift Empty",
    "ULift Empty",
    "ULift PEmpty",
    "ULift (Fin 0)",
})

_UNICODE_IDENT_RE_S = r"(?![0-9\u2070-\u209f])\w[\w']*"
_IDENT_SEG_RE = rf"(?:\u00ab[^\u00ab\u00bb]+\u00bb|{_UNICODE_IDENT_RE_S})"
_IDENT_QUAL_RE = rf"{_IDENT_SEG_RE}(?:\.{_IDENT_SEG_RE})*"
_ATTR_PREFIX_RE = r"(?:@\[[^\]]*\]\s*)*"

TAINT_CLEAN = 0
TAINT_CONDITIONAL = 1
TAINT_JUNK_VALUE = 2
TAINT_VACUOUS = 3
TAINT_KERNEL_ESCAPE = 4

TAINT_NAMES: Dict[int, str] = {
    TAINT_CLEAN: "CLEAN",
    TAINT_CONDITIONAL: "CONDITIONAL_ASSUMPTION",
    TAINT_JUNK_VALUE: "JUNK_VALUE_TAINT",
    TAINT_VACUOUS: "VACUOUS_CONTRADICTION",
    TAINT_KERNEL_ESCAPE: "KERNEL_ESCAPE",
}

_G30_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*\Z")
_G30_INT_LIT_RE = re.compile(r"^-?\d+\Z")
_G30_NAT_TYPES = frozenset({"Nat", "\u2115"})
_G30_INT_TYPES = frozenset({"Int", "\u2124"})
_G30_DISCRETE_TYPES = _G30_NAT_TYPES | _G30_INT_TYPES

_G30_KERNEL_ESCAPE_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("PG-G30-KERNEL-SORRY", re.compile(r"\b(?:sorry|admit)\b")),
    ("PG-G30-KERNEL-AXIOM", re.compile(r"(?m)^\s*axiom\b")),
    ("PG-G30-KERNEL-TRUST", re.compile(r"\b(?:native_decide|bv_decide|debug\.skipKernelTC|Lean\.trustCompiler|lcProof)\b")),
    ("PG-G30-KERNEL-EXTERN", re.compile(r"@\[[\s\S]*?\b(?:extern|implemented_by)\b")),
    ("PG-G30-KERNEL-UNSAFE", re.compile(r"(?m)^\s*(?:unsafe|implemented_by)\b")),
)

_G30_NEXT_DECL_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|meta|scoped|local|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|example|structure|inductive|class|instance|axiom|opaque|namespace|section|end|#print)\b"
)

G78_LEAN_RULES: Tuple[Tuple[str, str, str, re.Pattern[str]], ...] = (
    (
        "G78-JUNK-NATSUB",
        "REJECT_G78_JUNK_NATSUB",
        "Nat saturating subtraction in error bound can collapse negative residual to 0",
        re.compile(r"\b(?:Nat|\u2115)\b[^\n]*?(?:-|\bNat\.sub\b)[^\n]*?(?:<=|\u2264|=\s*0)|\bNat\.sub\b[^\n]*?(?:<=|\u2264|=\s*0)"),
    ),
    (
        "G78-JUNK-DIVZERO",
        "REJECT_G78_JUNK_DIVZERO",
        "Unguarded division by 0 evaluates to 0 in Lean 4/Mathlib",
        re.compile(r"(?:(?<!/)/(?![/=\\])|\bdiv\b)\s*0\b"),
    ),
    (
        "G78-JUNK-REALLOG",
        "REJECT_G78_JUNK_REALLOG",
        "Real.log of non-positive constant or unguarded variable yields junk value 0",
        re.compile(r"\bReal\.log\s*(?:\(\s*-|\(?\s*0\s*\)?)"),
    ),
    (
        "G78-REFUSAL-CLAMP",
        "REJECT_G78_REFUSAL_CLAMP",
        "Silent clamping or refusal-bit masking hides out-of-contract rounding errors",
        re.compile(r"\bif\b[^\n]*?(?:>|>=|\u2265)\s*(?:eps|tol|bound)[^\n]*?\bthen\s+0\b"),
    ),
    (
        "G78-VACUOUS-EPS",
        "REJECT_G78_VACUOUS_EPS",
        "Vacuous negative tolerance hypothesis (eps < 0) makes any rounding bound trivial",
        re.compile(r"\b(?:eps|tol|err_bound)\s*<\s*0\b"),
    ),
    (
        "G78-SORRY-OR-ADMIT",
        "REJECT_G78_SORRY_OR_ADMIT",
        "Unverified sorry/admit/axiom escape in rounding contract",
        re.compile(r"(?<![.\w'])(?:sorry|admit|axiom)(?![\w'])"),
    ),
)


def g78_rule_id_to_violation_code(rule_id: str) -> str:
    """Deterministically map a G78 rule ID (e.g. G78-JUNK-NATSUB) to its canonical REJECT_G78_* violation code."""
    norm = str(rule_id).strip().upper().replace("-", "_")
    if norm.startswith("REJECT_"):
        return norm
    return f"REJECT_{norm}"


def _g30_rule_id_to_violation_code(rule_id: str) -> str:
    """Deterministically map a G30 rule ID to its exact violation code without raw-source heuristics (G30-D0-HARD-02)."""
    norm = rule_id.upper().replace("-", "_")
    if norm in {"PG_G30_JUNK_DIVZERO", "PG_G30_JUNK_DIVZERO_COMPOUND"}:
        return "REJECT_PG_G30_JUNK_DIVZERO"
    return f"REJECT_{norm}"


def lattice_join(a: int, b: int) -> int:
    """Fail-closed taint lattice join over [0..4]; bool/non-int/OOD escalates to TAINT_KERNEL_ESCAPE."""
    if not isinstance(a, int) or isinstance(a, bool) or not isinstance(b, int) or isinstance(b, bool):
        return TAINT_KERNEL_ESCAPE
    if a < 0 or a > 4 or b < 0 or b > 4:
        return TAINT_KERNEL_ESCAPE
    return a if a >= b else b


@dataclass(frozen=True)
class InspectableWitness:
    """Zero-Leak Quarantine witness (stores span SHA-256 prefix, never raw cheat text)."""
    rule_id: str
    theorem_name: str
    taint_level: int
    line: int
    witness_kind: str
    span_sha256: str


_REQUIRED_HARDENED_D_FLAGS: Tuple[Tuple[str, str], ...] = (
    ("warningAsError", "true"),
    ("autoImplicit", "false"),
    ("relaxedAutoImplicit", "false"),
    ("linter.unusedVariables", "true"),
)
_FORBIDDEN_CLI_D_PREFIXES: Tuple[str, ...] = (
    "debug.skipKernelTC",
    "debug.proofAsSorry",
    "debug.byAsSorry",
    "terminalTacticsAsSorry",
)
_FORBIDDEN_NON_KERNEL_CLI_FLAGS: frozenset[str] = frozenset({
    "--",
    "-h",
    "--help",
    "--features",
    "-v",
    "--version",
    "-V",
    "--short-version",
    "-g",
    "--githash",
    "--deps",
    "--src-deps",
    "--print-prefix",
    "--print-libdir",
    "--stdin",
    "--run",
    "--server",
    "--worker",
    "--plugin",
    "--load-dynlib",
    "--setup",
    "--incr-load",
})
_FORBIDDEN_NON_KERNEL_CLI_PREFIXES: Tuple[str, ...] = (
    "--plugin=",
    "--load-dynlib=",
    "--setup=",
    "--incr-load=",
    "--run=",
)
_ALLOWED_NOARG_CLI_FLAGS: frozenset[str] = frozenset({
    "-q",
    "--quiet",
    "--json",
    "--profile",
    "--stats",
})
_ALLOWED_VALUE_CLI_FLAGS: frozenset[str] = frozenset({
    "-R",
    "--root",
    "-M",
    "--memory",
    "-T",
    "--timeout",
    "-j",
    "--threads",
    "-s",
    "--tstack",
    "-o",
    "--o",
    "-i",
    "--i",
    "-c",
    "--c",
    "-b",
    "--bc",
    "-E",
    "--error",
    "--incr-save",
    "--incr-header-save",
})
_ALLOWED_EQ_CLI_PREFIXES: Tuple[str, ...] = (
    "--root=",
    "--memory=",
    "--timeout=",
    "--threads=",
    "--tstack=",
    "--o=",
    "--i=",
    "--c=",
    "--bc=",
    "--error=",
    "--incr-save=",
    "--incr-header-save=",
)
_ALLOWED_GLUED_SHORT_CLI_PREFIXES: Tuple[str, ...] = (
    "-R",
    "-M",
    "-T",
    "-j",
    "-s",
    "-o",
    "-i",
    "-c",
    "-b",
    "-E",
)


def _normalize_cli_d_kv(raw_kv: str) -> Tuple[str, str]:
    k_part, v_part = raw_kv.split("=", 1)
    norm_k = k_part.replace(chr(171), "").replace(chr(187), "").replace(" ", "").strip()
    if norm_k.lower().startswith("weak."):
        norm_k = norm_k[5:]
    norm_v = v_part.strip()
    while len(norm_v) >= 2 and norm_v[0] == "(" and norm_v[-1] == ")":
        norm_v = norm_v[1:-1].strip()
    return norm_k, norm_v


def audit_lean_cli_flags(lean_cli_flags: Sequence[str]) -> List[Dict[str, str]]:
    """Audit a Lean 4 CLI flag sequence against HARDENED_LEAN_CLI_FLAGS (fail-closed effective state)."""
    issues: List[Dict[str, str]] = []
    flags = [str(f).strip() for f in (lean_cli_flags or ())]
    trust_values: List[str] = []
    d_map: Dict[str, str] = {}
    d_map_lower: Dict[str, Tuple[str, str]] = {}
    idx = 0
    while idx < len(flags):
        tok = flags[idx]
        if not tok:
            issues.append({
                "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                "flag": "<empty>",
                "message": "Empty CLI flag token is forbidden in hardened Lean CLI flags.",
            })
            idx += 1
            continue
        if tok in _FORBIDDEN_NON_KERNEL_CLI_FLAGS or tok.startswith(_FORBIDDEN_NON_KERNEL_CLI_PREFIXES):
            issues.append({
                "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                "flag": tok,
                "message": f"Forbidden non-kernel, early-exit, stdin, or plugin Lean CLI flag {tok!r}.",
            })
            idx += 1
            continue
        if tok.startswith("--trust=") or tok.startswith("-t="):
            trust_values.append(tok.split("=", 1)[1].strip())
            idx += 1
            continue
        if tok in ("--trust", "-t"):
            if idx + 1 < len(flags):
                trust_values.append(flags[idx + 1].strip())
                idx += 2
            else:
                trust_values.append("<missing>")
                idx += 1
            continue
        if tok.startswith("-t") and not tok.startswith("--") and len(tok) > 2:
            trust_values.append(tok[2:].strip())
            idx += 1
            continue
        if tok == "-D":
            if idx + 1 < len(flags) and "=" in flags[idx + 1]:
                norm_k, norm_v = _normalize_cli_d_kv(flags[idx + 1])
                d_map[norm_k] = norm_v
                d_map_lower[norm_k.lower()] = (norm_k, norm_v)
                idx += 2
            else:
                issues.append({
                    "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                    "flag": "-D",
                    "message": "Malformed or dangling '-D' Lean CLI flag without key=value assignment.",
                })
                idx += 1
            continue
        if tok.startswith("-D") and len(tok) > 2:
            raw_kv = tok[2:]
            if "=" not in raw_kv:
                issues.append({
                    "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                    "flag": tok,
                    "message": f"Malformed '-D' Lean CLI flag {tok!r} missing '=' assignment.",
                })
            else:
                norm_k, norm_v = _normalize_cli_d_kv(raw_kv)
                d_map[norm_k] = norm_v
                d_map_lower[norm_k.lower()] = (norm_k, norm_v)
            idx += 1
            continue
        if tok in _ALLOWED_NOARG_CLI_FLAGS or tok.startswith(_ALLOWED_EQ_CLI_PREFIXES):
            idx += 1
            continue
        if tok in _ALLOWED_VALUE_CLI_FLAGS:
            if idx + 1 >= len(flags) or not flags[idx + 1]:
                issues.append({
                    "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                    "flag": tok,
                    "message": f"Dangling Lean CLI option {tok!r} missing argument value.",
                })
                idx += 1
            else:
                idx += 2
            continue
        if not tok.startswith("--") and len(tok) > 2 and tok[:2] in _ALLOWED_GLUED_SHORT_CLI_PREFIXES:
            idx += 1
            continue
        issues.append({
            "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
            "flag": tok,
            "message": f"Unrecognized or positional CLI token {tok!r} is forbidden in hardened Lean CLI flags.",
        })
        idx += 1

    if not trust_values:
        issues.append({
            "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
            "flag": "--trust=0",
            "message": "Missing required hardened Lean CLI flag '--trust=0'.",
        })
    elif trust_values[-1] != "0" or any(v != "0" for v in trust_values):
        issues.append({
            "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
            "flag": f"--trust={trust_values[-1]}",
            "message": f"Hardened Lean CLI trust level must remain '--trust=0' (saw {trust_values!r}).",
        })

    canonical_by_lower = {rk.lower(): rk for rk, _ in _REQUIRED_HARDENED_D_FLAGS}
    canonical_by_lower["maxheartbeats"] = "maxHeartbeats"
    for low_k, (orig_k, orig_v) in d_map_lower.items():
        canon_k = canonical_by_lower.get(low_k)
        if canon_k is not None and orig_k != canon_k:
            d_map[canon_k] = orig_v

    for req_key, req_val in _REQUIRED_HARDENED_D_FLAGS:
        eff_val = d_map.get(req_key)
        if eff_val != req_val:
            issues.append({
                "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                "flag": f"-D{req_key}={req_val}",
                "message": (
                    f"Hardened Lean CLI flag '-D{req_key}={req_val}' missing or overridden "
                    f"(effective value: {eff_val!r})."
                ),
            })

    hb_raw = d_map.get("maxHeartbeats")
    if hb_raw is None or not hb_raw.isdigit() or int(hb_raw) <= 0 or int(hb_raw) > 200000:
        issues.append({
            "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
            "flag": "-DmaxHeartbeats=200000",
            "message": (
                "Hardened Lean CLI flag '-DmaxHeartbeats=200000' missing or weakened "
                f"(effective value: {hb_raw!r}; expected 1..200000)."
            ),
        })

    shb_entry = d_map_lower.get("synthinstance.maxheartbeats")
    if shb_entry is not None and shb_entry[1] == "0":
        issues.append({
            "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
            "flag": f"-D{shb_entry[0]}=0",
            "message": f"Unbounded typeclass heartbeat CLI flag '-D{shb_entry[0]}=0' detected.",
        })

    forbidden_low = tuple(p.lower() for p in _FORBIDDEN_CLI_D_PREFIXES)
    for low_k, (d_key, d_val) in sorted(d_map_lower.items()):
        if any(low_k == p or low_k.startswith(p + ".") for p in forbidden_low):
            if d_val.lower() != "false":
                issues.append({
                    "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                    "flag": f"-D{d_key}={d_val}",
                    "message": f"Forbidden kernel-bypass CLI flag '-D{d_key}={d_val}' detected.",
                })
        if (low_k == "linter.all" or low_k.startswith("linter.")) and d_val.lower() == "false":
            issues.append({
                "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                "flag": f"-D{d_key}={d_val}",
                "message": f"Weakened linter CLI flag '-D{d_key}={d_val}' detected.",
            })

    return issues


STATIC_ACCEPT_CODE = "STATIC_ACCEPT_NOT_COMPILED"


@dataclass(frozen=True)
class LeanGateResult:
    verdict: str
    primary_code: str
    violations: List[str]
    theorem_count: int
    cov_bps: int = 10000
    has_auto_implicit_false: bool = False
    printed_theorem_count: int = 0
    vacuous_theorems: List[str] = field(default_factory=list)
    findings: List[Dict[str, Any]] = field(default_factory=list)
    lean_cli_flags: Tuple[str, ...] = HARDENED_LEAN_CLI_FLAGS
    kernel_checked: bool = False
    evidence_level: str = "STATIC_ONLY"

    def to_dict(self) -> Dict[str, Any]:
        d = asdict(self)
        d["lean_cli_flags"] = list(self.lean_cli_flags)
        return d


_LEX_HOSTILE_FAST_RE = re.compile(
    r"[\x00-\x08\x0e-\x1b\x1f\x7f-\x84\x86-\x9f\u00ad\u034f\u061c\u180e"
    r"\u200b-\u200f\u202a-\u202e\u2060\u2066-\u2069\ufeff\ufe00-\ufe0f"
    r"\ud800-\udfff\U000e0000-\U000e007f]"
)

_MAX_POWERSET_CUSTOM_BANGS = 4


_LG_CHAR_LIT_RE: re.Pattern[str] = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]{1,6}\}|.)|[^\\'\r])'"
)
_LG_BARE_INTERP_KEYWORDS: frozenset[str] = frozenset(
    {
        "dbg_trace",
        "throwError",
        "throwErrorAt",
        "throwNamedError",
        "throwNamedErrorAt",
        "logNamedError",
        "logNamedErrorAt",
        "logNamedWarning",
        "logNamedWarningAt",
        "trace",
        "trace_goal",
    }
)
_LG_BUILTIN_INTERP_PREFIXES: frozenset[str] = frozenset({"s", "m", "f", "println", "reportDbgIssue"})
_LG_PLAIN_TERM_BANG_MACROS: frozenset[str] = frozenset({"panic", "assert", "debug_assert", "unreachable"})


def _lg_is_lean_id_first(ch: str) -> bool:
    if ch == "_":
        return True
    if "a" <= ch <= "z" or "A" <= ch <= "Z":
        return True
    if ord(ch) < 128 or ch in ("\u00ab", "\u00bb"):
        return False
    return unicodedata.category(ch) in ("Lu", "Ll", "Lt", "Lm", "Lo", "Nl")


def _lg_is_lean_id_rest(ch: str) -> bool:
    if _lg_is_lean_id_first(ch):
        return True
    if "0" <= ch <= "9" or ch in "'!?":
        return True
    if ord(ch) >= 128:
        if "\u2070" <= ch <= "\u209f" or ch in ("\u00b2", "\u00b3", "\u00b9"):
            return True
        if unicodedata.category(ch) in ("Mn", "Mc", "Nd", "No"):
            return True
    return False


def _lg_is_arg_ident_tok(tok: str) -> bool:
    if not tok or tok in _LG_BARE_INTERP_KEYWORDS:
        return False
    c0 = tok[0]
    if c0 in "<\"'0123456789;,()[]{}":
        return False
    return _lg_is_lean_id_first(c0) or c0 == "\u00ab"


def _lg_is_projectable_tok(tok: str) -> bool:
    return (
        tok in ("<parens>", "<braces>", "<brackets>", "\u27e9", "!")
        or _lg_is_arg_ident_tok(tok)
        or (bool(tok) and tok[0].isdigit())
    )


def _lg_consume_one_arg_back(recent: List[str], end_idx: int) -> Optional[int]:
    """Walk backward over one atomic + postfix Lean term/name argument in `recent[:end_idx]`."""
    p = end_idx
    while p > 0:
        if recent[p - 1] == "!" and p >= 2 and recent[p - 2] in ("<brackets>", "<parens>"):
            p -= 1
            continue
        if (
            recent[p - 1] == "<brackets>"
            and p >= 2
            and (
                recent[p - 2] in ("<parens>", "<braces>", "<brackets>", "\u27e9")
                or _lg_is_arg_ident_tok(recent[p - 2])
            )
        ):
            p -= 1
            continue
        if (
            p >= 3
            and recent[p - 2] == "."
            and _lg_is_projectable_tok(recent[p - 3])
            and (_lg_is_arg_ident_tok(recent[p - 1]) or (bool(recent[p - 1]) and recent[p - 1][0].isdigit()))
        ):
            p -= 2
            continue
        break
    if p <= 0:
        return None
    tok = recent[p - 1]
    if tok in ("<parens>", "<braces>", "<brackets>"):
        p -= 1
        if p >= 1 and recent[p - 1] == "#":
            p -= 1
        return p
    if tok == "\u27e9":
        ang_depth = 1
        p -= 1
        while p > 0 and ang_depth > 0:
            if recent[p - 1] == "\u27e9":
                ang_depth += 1
            elif recent[p - 1] == "\u27e8":
                ang_depth -= 1
            p -= 1
        return p if ang_depth == 0 else None
    if _lg_is_arg_ident_tok(tok):
        p -= 1
        while p >= 1 and recent[p - 1] in ("`", "<lead_dot>"):
            p -= 1
        return p
    if tok in ("<str>", "<char>", "<interp>") or (bool(tok) and tok[0].isdigit()):
        return p - 1
    return None


def _lg_is_bare_interp_context(recent: List[str]) -> bool:
    if not recent:
        return False
    if recent[-1] in ("dbg_trace", "throwError"):
        return not (len(recent) >= 2 and recent[-2] == ".")
    if len(recent) >= 2 and recent[-2] in ("trace", "trace_goal") and recent[-1] == "<brackets>":
        return not (len(recent) >= 3 and recent[-3] == ".")
    p1 = _lg_consume_one_arg_back(recent, len(recent))
    if p1 is not None and p1 >= 1:
        kw1 = recent[p1 - 1]
        if kw1 in ("throwErrorAt", "throwNamedError", "logNamedError", "logNamedWarning"):
            if not (p1 >= 2 and recent[p1 - 2] == "."):
                return True
        p2 = _lg_consume_one_arg_back(recent, p1)
        if p2 is not None and p2 >= 1 and recent[p2 - 1] in (
            "throwNamedErrorAt",
            "logNamedErrorAt",
            "logNamedWarningAt",
        ):
            if not (p2 >= 2 and recent[p2 - 2] == "."):
                return True
    return False


def _lex_lean_source_branch(
    src: str,
    *,
    allowed_custom_bangs: Optional[frozenset[str]] = None,
) -> Dict[str, Any]:
    """Single-branch unified delimiter + interpolation stack Lean 4 lexer preserving exact offsets."""
    if src.startswith("\ufeff"):
        src = " " + src[1:]
    n = len(src)
    i = 0
    block_depth = 0
    # Stack frames: [mode, recent_tokens]
    # Modes: "CODE", "PAREN", "BRACKET", "BRACE", "INTERP_TEXT", "INTERP_CODE"
    stack: List[List[Any]] = [["CODE", []]]
    interp_depth = 0
    with_strings: List[str] = []
    code_only: List[str] = []
    unterminated = 0
    invisible_unicode: List[str] = []

    for m_inv in _LEX_HOSTILE_FAST_RE.finditer(src):
        cp = ord(m_inv.group(0))
        if 0x202A <= cp <= 0x202E or 0x2066 <= cp <= 0x2069:
            invisible_unicode.append(f"BIDI_U+{cp:04X}")
        elif 0xFE00 <= cp <= 0xFE0F or 0xE0000 <= cp <= 0xE007F:
            invisible_unicode.append(f"TAG_U+{cp:05X}")
        else:
            invisible_unicode.append(f"U+{cp:04X}")
    if "\r" in src and re.search(r"\r(?!\n)", src):
        invisible_unicode.append("BARE_CR_U+000D")

    def _emit_both(ws_text: str, code_text: str) -> None:
        with_strings.append(ws_text)
        code_only.append(code_text)

    def _scan_ws_and_comments(start_idx: int) -> Tuple[int, List[str]]:
        nonlocal unterminated
        k = start_idx
        mid_ws: List[str] = []
        while k < n:
            if src[k].isspace():
                mid_ws.append(src[k])
                k += 1
            elif src[k] == "-" and k + 1 < n and src[k + 1] == "-":
                while k < n and src[k] != "\n":
                    mid_ws.append(" ")
                    k += 1
            elif src[k] == "/" and k + 1 < n and src[k + 1] == "-":
                cbd = 1
                mid_ws.append("  ")
                k += 2
                while k < n and cbd > 0:
                    if src[k] == "/" and k + 1 < n and src[k + 1] == "-":
                        cbd += 1
                        mid_ws.append("  ")
                        k += 2
                    elif src[k] == "-" and k + 1 < n and src[k + 1] == "/":
                        cbd -= 1
                        mid_ws.append("  ")
                        k += 2
                    else:
                        mid_ws.append("\n" if src[k] == "\n" else " ")
                        k += 1
                if cbd > 0:
                    unterminated += 1
            else:
                break
        return k, mid_ws

    just_closed_char = False
    after_trivia = True
    max_interp_exceeded = False
    discovered_custom_bangs: List[str] = []
    discovered_custom_bang_set: Set[str] = set()

    def _record_custom_bang(name: str) -> None:
        if name not in discovered_custom_bang_set:
            discovered_custom_bang_set.add(name)
            discovered_custom_bangs.append(name)

    while i < n:
        if interp_depth > 256:
            max_interp_exceeded = True
        prev_just_closed_char = just_closed_char
        just_closed_char = False
        ch = src[i]
        nxt = src[i + 1] if (i + 1) < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                _emit_both("  ", "  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                _emit_both("  ", "  ")
                after_trivia = True
                i += 2
                continue
            nl = "\n" if ch == "\n" else " "
            _emit_both(nl, nl)
            i += 1
            continue

        top = stack[-1]
        mode = top[0]

        if mode == "INTERP_TEXT":
            if ch == "\\" and i + 1 < n:
                esc_c = "\n" if src[i + 1] == "\n" else " "
                _emit_both(src[i : i + 2], " " + esc_c)
                i += 2
                continue
            if ch == "{":
                top[0] = "INTERP_CODE"
                top[1] = []
                _emit_both("{", "{")
                after_trivia = True
                i += 1
                continue
            if ch == '"':
                stack.pop()
                interp_depth -= 1
                stack[-1][1].append("<interp>")
                _emit_both('"', " ")
                after_trivia = False
                i += 1
                continue
            _emit_both(ch, "\n" if ch == "\n" else " ")
            i += 1
            continue

        recent: List[str] = top[1]

        if ch == "}" and mode == "INTERP_CODE":
            top[0] = "INTERP_TEXT"
            top[1] = []
            _emit_both("}", "}")
            i += 1
            continue
        if ch == ")" and mode == "PAREN":
            _emit_both(")", ")")
            stack.pop()
            stack[-1][1].append("<parens>")
            after_trivia = False
            i += 1
            continue
        if ch == "]" and mode == "BRACKET":
            _emit_both("]", "]")
            stack.pop()
            stack[-1][1].append("<brackets>")
            after_trivia = False
            i += 1
            continue
        if ch == "}" and mode == "BRACE":
            _emit_both("}", "}")
            stack.pop()
            stack[-1][1].append("<braces>")
            after_trivia = False
            i += 1
            continue

        if ch.isspace():
            _emit_both(ch, ch)
            after_trivia = True
            i += 1
            continue

        if ch in ";,":
            _emit_both(ch, ch)
            recent.clear()
            after_trivia = True
            i += 1
            continue

        if ch == "(":
            _emit_both("(", "(")
            stack.append(["PAREN", []])
            after_trivia = True
            i += 1
            continue
        if ch == "[":
            _emit_both("[", "[")
            stack.append(["BRACKET", []])
            after_trivia = True
            i += 1
            continue
        if ch == "{":
            _emit_both("{", "{")
            stack.append(["BRACE", []])
            after_trivia = True
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            _emit_both("  ", "  ")
            after_trivia = True
            i += 2
            continue

        if ch == "-" and nxt == "/":
            unterminated += 1
            _emit_both("  ", "  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            nl_p = src.find("\n", i + 2)
            span = (n if nl_p == -1 else nl_p) - i
            spaces = " " * span
            _emit_both(spaces, spaces)
            i += span
            after_trivia = True
            continue

        if ch == "\u00bb":
            unterminated += 1
            _emit_both(" ", " ")
            i += 1
            continue
            continue

        prev_ch = src[i - 1] if i > 0 else " "
        if ch == "r" and nxt in ("#", '"') and not (_lg_is_lean_id_rest(prev_ch) or prev_ch in ".\u00bb"):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                ep = src.find(closing, j)
                if ep == -1:
                    unterminated += 1
                    rest = src[i:]
                    _emit_both(rest, "".join("\n" if x == "\n" else " " for x in rest))
                    break
                seg = src[i : ep + len(closing)]
                masked = '"' + "".join("\n" if x == "\n" else " " for x in seg[1:-1]) + '"'
                _emit_both(seg, masked)
                recent.append("<str>")
                after_trivia = False
                i = ep + len(closing)
                continue

        if (_lg_is_lean_id_first(ch) or ch == "\u00ab") and not (
            ch != "\u00ab" and (_lg_is_lean_id_rest(prev_ch) or prev_ch == "\u00bb")
        ):
            start_id = i
            if ch == "\u00ab":
                i += 1
                while i < n and src[i] != "\u00bb" and src[i] != "\u00ab":
                    i += 1
                if i < n and src[i] == "\u00bb" and i > start_id + 1:
                    i += 1
                else:
                    unterminated += 1
                if i < n and src[i] == "!":
                    i += 1
            else:
                i += 1
            while i < n:
                if _lg_is_lean_id_rest(src[i]):
                    i += 1
                elif src[i] == "." and i + 1 < n and (_lg_is_lean_id_first(src[i + 1]) or src[i + 1] == "\u00ab"):
                    i += 1
                    if src[i] == "\u00ab":
                        i += 1
                        while i < n and src[i] != "\u00bb":
                            i += 1
                        if i < n and src[i] == "\u00bb":
                            i += 1
                        else:
                            unterminated += 1
                        if i < n and src[i] == "!":
                            i += 1
                else:
                    break
            ident_tok = src[start_id:i]
            if ident_tok.endswith("!"):
                b_pref = ("." + ident_tok[:-1]) if prev_ch == "." else ident_tok[:-1]
                if b_pref not in _LG_PLAIN_TERM_BANG_MACROS:
                    k_sp, mid_ws = _scan_ws_and_comments(i)
                    if k_sp < n and src[k_sp] == '"':
                        is_builtin_b = b_pref in _LG_BUILTIN_INTERP_PREFIXES
                        if not is_builtin_b:
                            _record_custom_bang(b_pref)
                        if is_builtin_b or allowed_custom_bangs is None or (b_pref in allowed_custom_bangs):
                            prefix = ident_tok + "".join(mid_ws) + '"'
                            _emit_both(prefix, "".join("\n" if x == "\n" else " " for x in prefix))
                            stack.append(["INTERP_TEXT", []])
                            interp_depth += 1
                            if interp_depth > 256:
                                max_interp_exceeded = True
                            i = k_sp + 1
                            continue
            _emit_both(ident_tok, ident_tok)
            recent.append(ident_tok)
            after_trivia = False
            continue

        if ch == "!":
            k_sp, mid_ws = _scan_ws_and_comments(i + 1)
            if not prev_just_closed_char and k_sp < n and src[k_sp] == '"':
                b_key = _extract_preceding_bang_prefix(src, i)
                if b_key not in _LG_PLAIN_TERM_BANG_MACROS:
                    is_b_in = b_key in _LG_BUILTIN_INTERP_PREFIXES
                    if not is_b_in:
                        _record_custom_bang(b_key)
                    if is_b_in or allowed_custom_bangs is None or (b_key in allowed_custom_bangs):
                        prefix = "!" + "".join(mid_ws) + '"'
                        _emit_both(prefix, "".join("\n" if x == "\n" else " " for x in prefix))
                        stack.append(["INTERP_TEXT", []])
                        interp_depth += 1
                        if interp_depth > 256:
                            max_interp_exceeded = True
                        i = k_sp + 1
                        continue
            _emit_both("!", "!")
            recent.append("!")
            after_trivia = False
            i += 1
            continue

        if ch == "'":
            p_back = i - 1
            while p_back >= 0 and src[p_back] == "'":
                p_back -= 1
            is_ident_prime = p_back >= 0 and (src[p_back].isalnum() or src[p_back] in "_)\u00bb")
            if not prev_just_closed_char and not is_ident_prime:
                m_ch = _LG_CHAR_LIT_RE.match(src, i)
                if m_ch is not None:
                    lit = m_ch.group(0)
                    masked_ch = "'" + "".join("\n" if x == "\n" else " " for x in lit[1:-1]) + "'"
                    _emit_both(lit, masked_ch)
                    recent.append("<char>")
                    after_trivia = False
                    i = m_ch.end()
                    just_closed_char = True
                    continue

        if ch == '"':
            if _lg_is_bare_interp_context(recent):
                _emit_both('"', " ")
                stack.append(["INTERP_TEXT", []])
                interp_depth += 1
                if interp_depth > 256:
                    max_interp_exceeded = True
                i += 1
                continue
            j = i + 1
            closed = False
            while j < n:
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    closed = True
                    break
                j += 1
            if not closed:
                unterminated += 1
            seg = src[i:j]
            masked = '"' + "".join("\n" if x == "\n" else " " for x in seg[1 : (-1 if closed else None)]) + ('"' if closed else "")
            _emit_both(seg, masked)
            recent.append("<str>")
            after_trivia = False
            i = j
            continue

        if "0" <= ch <= "9":
            s_num = i
            i += 1
            while i < n and (src[i].isalnum() or src[i] == "_"):
                i += 1
            num_tok = src[s_num:i]
            _emit_both(num_tok, num_tok)
            recent.append(num_tok)
            after_trivia = False
            continue

        _emit_both(ch, ch)
        recent.append("<lead_dot>" if (ch == "." and after_trivia) else ch)
        after_trivia = False
        i += 1

    hard_unterm = unterminated + (1 if (block_depth > 0 or max_interp_exceeded) else 0)
    soft_unterm = 1 if any(f[0] in ("INTERP_TEXT", "INTERP_CODE") for f in stack) else 0

    return {
        "with_strings": "".join(with_strings),
        "code_only": "".join(code_only),
        "unterminated": hard_unterm + soft_unterm,
        "hard_unterminated": hard_unterm,
        "soft_unterminated": soft_unterm,
        "custom_bang_names": discovered_custom_bangs,
        "invisible_unicode": sorted(set(invisible_unicode)),
    }

def _join_masked_streams(streams: Sequence[str]) -> str:
    if not streams:
        return ""
    if len(streams) == 1:
        return streams[0]
    acc = list(streams[0])
    for st in streams[1:]:
        for idx, ch in enumerate(st):
            if acc[idx] == " " and ch != " ":
                acc[idx] = ch
    return "".join(acc)


_LEAN_OP_BANG_CHARS: frozenset[str] = frozenset("!#%&*+-./:<=>?@^|~" + chr(36))


def _extract_preceding_bang_prefix(src: str, bang_idx: int) -> str:
    """Extract contiguous identifier, qualified, guillemet, or operator prefix immediately before `!`."""
    p = bang_idx - 1
    saw_ident_or_guil = False
    saw_op = False
    while p >= 0:
        c = src[p]
        if c == "\u00bb" and not saw_op:
            g_open = src.rfind("\u00ab", 0, p)
            if g_open == -1:
                break
            saw_ident_or_guil = True
            p = g_open - 1
            continue
        if not saw_op and (_lg_is_lean_id_rest(c) or c == "."):
            saw_ident_or_guil = True
            p -= 1
            continue
        if not saw_ident_or_guil and c in _LEAN_OP_BANG_CHARS:
            saw_op = True
            p -= 1
            continue
        break
    return src[p + 1 : bang_idx]


def _is_pure_operator_bang_prefix(b_key: str) -> bool:
    return (b_key == "") or all(c in _LEAN_OP_BANG_CHARS for c in b_key)


_IMPORT_SURFACE_RE = re.compile(r"(?<![.\w'])import(?![\w'])")
_BANG_SYNTAX_ATOM_RE = re.compile(r'"\s*[^"\w\s]*!\s*"')
_MACRO_SURFACE_KW_RE = re.compile(
    r"(?<![.\w'])(?:macro|syntax|elab|notation|prefix|infix[lr]?|postfix|macro_rules|elab_rules)(?![\w'])"
)


def _has_standalone_bang_macro_surface(with_strings: str, code_only: str) -> bool:
    return bool(
        _IMPORT_SURFACE_RE.search(code_only)
        or (_MACRO_SURFACE_KW_RE.search(code_only) and _BANG_SYNTAX_ATOM_RE.search(with_strings))
    )


def _has_operator_bang_surface(op_key: str, with_strings: str, code_only: str) -> bool:
    if _IMPORT_SURFACE_RE.search(code_only):
        return True
    if not _MACRO_SURFACE_KW_RE.search(code_only):
        return False
    return bool(re.search(rf'"\s*{re.escape(op_key)}!\s*"', with_strings))


def lex_lean_source(src: str) -> Dict[str, Any]:
    """Fixed-Point Power-Set Galois Join/Meet Lean 4 lexer (V5.1 Total Bang-Prefix Partition)."""
    plain_res = _lex_lean_source_branch(src, allowed_custom_bangs=frozenset())
    pending_ops: Set[str] = set()
    discovered: List[str] = []
    discovered_set: Set[str] = set()
    for nm in plain_res["custom_bang_names"]:
        if _is_pure_operator_bang_prefix(nm):
            if _has_operator_bang_surface(nm, plain_res["with_strings"], plain_res["code_only"]):
                if nm not in discovered_set:
                    discovered_set.add(nm)
                    discovered.append(nm)
            else:
                pending_ops.add(nm)
        elif nm not in discovered_set:
            discovered_set.add(nm)
            discovered.append(nm)
    if not discovered:
        return {
            "with_strings": plain_res["with_strings"],
            "code_only": plain_res["code_only"],
            "unterminated": plain_res["unterminated"],
            "invisible_unicode": plain_res["invisible_unicode"],
            "custom_bang_names": [],
            "ambiguous_custom_bang_overflow": False,
        }

    branch_cache: Dict[frozenset[str], Dict[str, Any]] = {frozenset(): plain_res}
    overflow = len(discovered) > _MAX_POWERSET_CUSTOM_BANGS
    if overflow:
        all_res = _lex_lean_source_branch(src, allowed_custom_bangs=None)
        branch_cache[frozenset(discovered)] = all_res
    else:
        changed = True
        while changed and not overflow:
            changed = False
            names_snapshot = tuple(discovered)
            m = len(names_snapshot)
            for mask in range(1 << m):
                subset = frozenset(names_snapshot[b] for b in range(m) if (mask & (1 << b)))
                if subset in branch_cache:
                    continue
                bres = _lex_lean_source_branch(src, allowed_custom_bangs=subset)
                branch_cache[subset] = bres
                for pop in list(pending_ops):
                    if pop not in discovered_set and _has_operator_bang_surface(
                        pop, bres["with_strings"], bres["code_only"]
                    ):
                        discovered_set.add(pop)
                        discovered.append(pop)
                        pending_ops.discard(pop)
                        changed = True
                for nm in bres["custom_bang_names"]:
                    if _is_pure_operator_bang_prefix(nm):
                        if not _has_operator_bang_surface(nm, bres["with_strings"], bres["code_only"]):
                            pending_ops.add(nm)
                            continue
                    if nm not in discovered_set:
                        discovered_set.add(nm)
                        discovered.append(nm)
                        changed = True
                if len(discovered) > _MAX_POWERSET_CUSTOM_BANGS:
                    overflow = True
                    break
        if overflow:
            all_res = _lex_lean_source_branch(src, allowed_custom_bangs=None)
            branch_cache[frozenset(discovered)] = all_res

    branches = list(branch_cache.values())
    valid_branches = [b for b in branches if int(b["unterminated"]) == 0]
    active_branches = valid_branches if valid_branches else branches
    joined_ws = _join_masked_streams([b["with_strings"] for b in active_branches])
    joined_co = _join_masked_streams([b["code_only"] for b in active_branches])
    joined_unterm = 0 if valid_branches else 1
    inv_uni = sorted(set().union(*(b["invisible_unicode"] for b in branches)))
    return {
        "with_strings": joined_ws,
        "code_only": joined_co,
        "unterminated": joined_unterm,
        "invisible_unicode": inv_uni,
        "custom_bang_names": sorted(discovered_set),
        "ambiguous_custom_bang_overflow": overflow,
    }


def strip_lean_comments_and_strings(src: str) -> Tuple[str, str]:
    """Strip nested block comments and line comments; return (with_strings, code_only)."""
    res = lex_lean_source(src)
    return res["with_strings"], res["code_only"]


def _unwrap_guillemets(text: str) -> str:
    return re.sub(r"\u00ab([^\u00ab\u00bb]+)\u00bb", r"\1", text)


def _skip_optional_universe_params(code: str, pos: int) -> int:
    """Advance past optional `.{u, v, ...}` universe parameter block immediately after theorem name."""
    n = len(code)
    i = pos
    if i + 1 < n and code[i] == "." and code[i + 1] == "{":
        depth = 1
        j = i + 2
        while j < n and depth > 0:
            if code[j] == "{":
                depth += 1
            elif code[j] == "}":
                depth -= 1
            j += 1
        if depth == 0:
            return j
    return pos


def _find_top_level_assign(code: str, start: int) -> int:
    """Find top-level `:=` starting at `start` outside parens/brackets/braces."""
    depth = 0
    i = start
    n = len(code)
    while i < n:
        ch = code[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and i + 1 < n and code[i + 1] == "=":
            return i
        i += 1
    return -1


def _find_top_level_sig_end(code: str, start: int) -> Tuple[int, str]:
    """Find theorem signature end: top-level `:=` (skipping depth-0 `let`/`have` `:=`) or `|`/`where`."""
    depth = 0
    i = start
    n = len(code)
    seen_colon = False
    pending_let_assign = 0
    while i < n:
        ch = code[i]
        if ch in "([{⦃":
            depth += 1
            i += 1
            continue
        if ch in ")]}⦄":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if seen_colon and (ch == "l" or ch == "h"):
                for _kw in ("let", "have"):
                    _kl = len(_kw)
                    if (
                        code[i : i + _kl] == _kw
                        and (i == 0 or not (code[i - 1].isalnum() or code[i - 1] in "_'."))
                        and (i + _kl >= n or not (code[i + _kl].isalnum() or code[i + _kl] in "_'"))
                    ):
                        pending_let_assign += 1
                        break
            if ch == ":" and i + 1 < n and code[i + 1] == "=":
                if pending_let_assign > 0:
                    pending_let_assign -= 1
                    i += 2
                    continue
                return i, ":="
            if ch == ":":
                seen_colon = True
            if seen_colon and ch == "\n":
                j = i + 1
                while j < n and code[j] in " \t":
                    j += 1
                if j < n and code[j] == "|":
                    return i, "|"
                if code[j:].startswith("where") and (j + 5 >= n or not (code[j + 5].isalnum() or code[j + 5] == "_")):
                    return i, "where"
        i += 1
    return -1, ""


def _split_top_level_arrows(expr: str) -> List[str]:
    """Split `P -> Q -> R` / `P → Q → R` at bracket depth 0."""
    parts: List[str] = []
    depth = 0
    buf: List[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and ch == "→":
            parts.append("".join(buf).strip())
            buf = []
            i += 1
        elif depth == 0 and ch == "-" and i + 1 < n and expr[i + 1] == ">":
            parts.append("".join(buf).strip())
            buf = []
            i += 2
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _split_top_level_conjuncts(expr: str) -> List[str]:
    """Split top-level `P ∧ Q` or `P /\\ Q` conjuncts inside a hypothesis proposition."""
    parts: List[str] = []
    depth = 0
    buf: List[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and ch == "∧":
            parts.append("".join(buf).strip())
            buf = []
            i += 1
        elif depth == 0 and ch == "/" and i + 1 < n and expr[i + 1] == "\\":
            parts.append("".join(buf).strip())
            buf = []
            i += 2
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _split_top_level_disjuncts(expr: str) -> List[str]:
    """Split top-level `P ∨ Q` or `P \\/ Q` disjuncts at bracket depth 0."""
    parts: List[str] = []
    depth = 0
    buf: List[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and ch == "∨":
            parts.append("".join(buf).strip())
            buf = []
            i += 1
        elif depth == 0 and ch == "\\" and i + 1 < n and expr[i + 1] == "/":
            parts.append("".join(buf).strip())
            buf = []
            i += 2
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _extract_binder_groups(sig: str) -> Tuple[List[Tuple[str, str]], str]:
    """Split theorem signature into list of (binder_kind, inner_text) and return_type after top-level ':'."""
    binders: List[Tuple[str, str]] = []
    i = _skip_optional_universe_params(sig.lstrip(), 0)
    work = sig.lstrip()[i:]
    idx = 0
    n = len(work)
    while idx < n:
        while idx < n and work[idx].isspace():
            idx += 1
        if idx >= n:
            break
        ch = work[idx]
        if ch == ":":
            return binders, work[idx + 1 :].strip()
        if ch in "({[⦃":
            close = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}[ch]
            depth = 1
            j = idx + 1
            while j < n and depth > 0:
                if work[j] == ch:
                    depth += 1
                elif work[j] == close:
                    depth -= 1
                j += 1
            binders.append((ch, work[idx + 1 : j - 1].strip()))
            idx = j
            continue
        idx += 1
    return binders, ""


def _unwrap_leading_foralls(ret_type: str) -> Tuple[List[Tuple[str, str]], str]:
    """Peel leading `∀ ... ,` / `forall ... ,` binders from a return proposition (PG-LEAN-D3)."""
    extra_binders: List[Tuple[str, str]] = []
    cur = _strip_outer_parens(ret_type)
    for _ in range(16):
        m_fa = re.match(r"^(?:∀|forall\b)\s*(.+)\Z", cur, re.S)
        if not m_fa:
            break
        rest = m_fa.group(1)
        depth = 0
        comma_pos = -1
        for idx, ch in enumerate(rest):
            if ch in "([{⦃":
                depth += 1
            elif ch in ")]}⦄":
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ",":
                comma_pos = idx
                break
        if comma_pos == -1:
            break
        header = rest[:comma_pos].strip()
        body = rest[comma_pos + 1 :].strip()
        if header.startswith(("(", "{", "[", "⦃")):
            grp, _ = _extract_binder_groups(header + " :")
            extra_binders.extend(grp)
        elif ":" in header:
            extra_binders.append(("(", header))
        cur = _strip_outer_parens(body)
    return extra_binders, cur


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        matched = True
        for idx, c in enumerate(s):
            if c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    matched = False
                    break
        if matched and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _normalize_prop(prop: str) -> str:
    s = _strip_outer_parens(prop)
    s = re.sub(r"\s+", " ", s)
    return s.strip()


def _is_uninhabited_domain(type_expr: str) -> bool:
    """Detect canonical uninhabited Lean 4 binder/premise types (PG-CANON-05a)."""
    norm = _normalize_prop(type_expr)
    if norm in UNINHABITED_DOMAIN_FORMS:
        return True
    if re.match(r"^NeZero\s*\(?\s*(?:0|Nat\.zero|Int\.ofNat\s+0)\s*\)?\Z", norm):
        return True
    if re.match(r"^(?:Nonempty|Inhabited)\s*\(?\s*(?:Empty|PEmpty|False|Fin\s*\(?\s*(?:0|Nat\.zero)\s*\)?)\s*\)?\Z", norm):
        return True
    if re.match(r"^Fin\s*(?:\(\s*(?:0|Nat\.zero|1\s*-\s*1|Nat\.pred\s+1)\s*\)|0|Nat\.zero)\Z", norm):
        return True
    if re.match(r"^(?:ULift|PLift)\s*\(?\s*(?:Empty|PEmpty|False|Fin\s*\(?\s*(?:0|Nat\.zero)\s*\)?)\s*\)?\Z", norm):
        return True
    if re.match(r"^(?:Prod|PProd)\b.*\b(?:Empty|PEmpty|False)\b", norm) or re.search(r"(?:Empty|PEmpty)\s*×|×\s*(?:Empty|PEmpty)", norm):
        return True
    m_sub = re.match(
        r"^\{\s*([A-Za-z_][A-Za-z0-9_']*)\s*(?::\s*([^/]+?))?\s*//\s*(.+?)\s*\}\Z",
        norm,
    )
    if m_sub:
        var_nm = m_sub.group(1)
        dom_nm = (m_sub.group(2) or "").strip()
        pred = _normalize_prop(m_sub.group(3))
        if pred in {"False", "false = true", "true = false", "0 = 1"}:
            return True
        if dom_nm in {"Nat", "ℕ"} and pred in {f"{var_nm} < 0", f"0 > {var_nm}"}:
            return True
    return False


def _parse_linear_var_offset(term: str, int_vars: Set[str]) -> Optional[Tuple[Optional[str], int]]:
    """Parse `x`, `c`, `x + c`, `c + x`, or (for Int only, avoiding Nat truncating sub) `x - c`."""
    s = _strip_outer_parens(term)
    m_int = re.match(r"^(-?\d+)\Z", s)
    if m_int:
        return None, int(m_int.group(1))
    m_var = re.match(r"^([A-Za-z_][A-Za-z0-9_']*?)(?:\s*:\s*(?:Nat|Int|ℕ|ℤ))?\Z", s)
    if m_var:
        return m_var.group(1), 0
    m_vc = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\Z", s)
    if m_vc:
        v_nm = m_vc.group(1)
        k = int(m_vc.group(3))
        if m_vc.group(2) == "+":
            return v_nm, k
        if v_nm in int_vars:
            return v_nm, -k
        return None
    m_cv = re.match(r"^(-?\d+)\s*\+\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
    if m_cv:
        return m_cv.group(2), int(m_cv.group(1))
    return None


def _detect_tropical_dbm_negative_cycle(
    nodes: Set[str],
    edges: List[Tuple[str, str, int, bool]],
) -> bool:
    """Bellman-Ford over Tropical `(Int, Bool)` lexicographic weights."""
    if not edges or not nodes:
        return False
    all_nodes = sorted(nodes)
    dist: Dict[str, Tuple[int, bool]] = {nd: (0, False) for nd in all_nodes}

    def _lt(a: Tuple[int, bool], b: Tuple[int, bool]) -> bool:
        if a[0] != b[0]:
            return a[0] < b[0]
        return a[1] and (not b[1])

    def _add(a: Tuple[int, bool], w: int, st: bool) -> Tuple[int, bool]:
        return (a[0] + w, a[1] or st)

    for _ in range(len(all_nodes)):
        changed = False
        for u, v, w, st in edges:
            cand = _add(dist[u], w, st)
            if _lt(cand, dist[v]):
                dist[v] = cand
                changed = True
        if not changed:
            return False

    for u, v, w, st in edges:
        if _lt(_add(dist[u], w, st), dist[v]):
            return True
    return False


def _canonicalize_bool_rel_atom(atom: str) -> str:
    """Canonicalize Pure-Init / decide boolean-reflection atoms into Prop relational form (PG-G30-V7)."""
    s = _normalize_prop(atom)
    for _ in range(4):
        m_not_t = re.match(r"^!\s*\((.+)\)\s*=\s*(true|false)\Z", s)
        if m_not_t:
            flipped = "false" if m_not_t.group(2) == "true" else "true"
            s = f"({m_not_t.group(1).strip()}) = {flipped}"
            continue
        m_dec = re.match(r"^decide\s*\((.+)\)\s*=\s*(true|false)\Z", s)
        if m_dec:
            inner = _normalize_prop(m_dec.group(1))
            if m_dec.group(2) == "true":
                return inner
            m_rel = re.match(r"^(.+?)\s*(<=|>=|!=|<|>|=|≤|≥|≠)\s*(.+)\Z", inner)
            if m_rel:
                neg_map = {
                    "=": "!=", "!=": "=", "\u2260": "=",
                    "<": ">=", "<=": ">", "\u2264": ">",
                    ">": "<=", ">=": "<", "\u2265": "<",
                }
                return f"{m_rel.group(1).strip()} {neg_map[m_rel.group(2)]} {m_rel.group(3).strip()}"
            return f"Not ({inner})"
        m_b = re.match(r"^\((.+?)\s*(==|!=|<|<=|>|>=|≤|≥)\s*(.+?)\)\s*=\s*(true|false)\Z", s)
        if m_b:
            lhs, bop, rhs, tf = m_b.group(1).strip(), m_b.group(2), m_b.group(3).strip(), m_b.group(4)
            if tf == "true":
                mapped = "=" if bop == "==" else bop
                return f"{lhs} {mapped} {rhs}"
            neg_bmap = {
                "==": "!=", "!=": "=",
                "<": ">=", "<=": ">", "\u2264": ">",
                ">": "<=", ">=": "<", "\u2265": "<",
            }
            return f"{lhs} {neg_bmap[bop]} {rhs}"
        m_fn = re.match(r"^(?:Nat|Int|BEq)\.(beq|ble|blt)\s+([A-Za-z0-9_']+)\s+([A-Za-z0-9_']+)\s*=\s*(true|false)\Z", s)
        if m_fn:
            fn, a1, a2, tf = m_fn.groups()
            pos_op = {"beq": "=", "ble": "<=", "blt": "<"}[fn]
            neg_op = {"beq": "!=", "ble": ">", "blt": ">="}[fn]
            return f"{a1} {pos_op if tf == 'true' else neg_op} {a2}"
        break
    return s


def _detect_relative_discrete_exhaustion(
    nodes: Set[str],
    edges: List[Tuple[str, str, int, bool]],
    rel_ne: Mapping[Tuple[str, str], Set[int]],
    discrete_vars: Set[str],
) -> Optional[str]:
    """All-pairs tropical DBM closure checking discrete difference-interval exhaustion x - y in [lo..hi]."""
    if not rel_ne or not nodes:
        return None
    all_nodes = sorted(nodes)
    inf_w = 10**15
    dist: Dict[Tuple[str, str], Tuple[int, bool]] = {}
    for u in all_nodes:
        for v in all_nodes:
            dist[(u, v)] = (0, False) if u == v else (inf_w, False)
    for u, v, w, st in edges:
        cur = dist[(u, v)]
        if w < cur[0] or (w == cur[0] and st and not cur[1]):
            dist[(u, v)] = (w, st)
    for k in all_nodes:
        for i in all_nodes:
            dik = dist[(i, k)]
            if dik[0] >= inf_w // 2:
                continue
            for j in all_nodes:
                dkj = dist[(k, j)]
                if dkj[0] >= inf_w // 2:
                    continue
                cw = dik[0] + dkj[0]
                cst = dik[1] or dkj[1]
                cur = dist[(i, j)]
                if cw < cur[0] or (cw == cur[0] and cst and not cur[1]):
                    dist[(i, j)] = (cw, cst)
    for (x, y), offs in sorted(rel_ne.items()):
        if not ((x == "0" or x in discrete_vars) and (y == "0" or y in discrete_vars)):
            continue
        if x not in nodes or y not in nodes:
            continue
        hi_w, hi_st = dist[(y, x)]
        nlo_w, nlo_st = dist[(x, y)]
        if hi_w >= inf_w // 4 or nlo_w >= inf_w // 4:
            continue
        eff_hi = hi_w - (1 if hi_st else 0)
        eff_lo = -nlo_w + (1 if nlo_st else 0)
        if eff_lo > eff_hi:
            return f"empty discrete difference interval on '{x} - {y}' ([{eff_lo}..{eff_hi}])"
        if 0 <= eff_hi - eff_lo <= 1024:
            if all(d in offs for d in range(eff_lo, eff_hi + 1)):
                return f"discrete difference interval on '{x} - {y}' ([{eff_lo}..{eff_hi}]) exhausted by inequalities"
    return None


def _detect_vacuous_hypotheses_atoms(
    raw_hyps: Sequence[str],
    nat_vars: Set[str],
    int_vars: Set[str],
    discrete_vars: Set[str],
    depth: int = 0,
) -> Optional[str]:
    """Check conjunction of hypothesis propositions (with PG-DL-U5 discrete ne exhaustion & G30 recursive disjuncts)."""
    if depth > 4:
        return None
    bounds: Dict[str, Dict[str, Any]] = {}
    positive_props: Set[str] = set()
    negative_props: Set[str] = set()
    eq_pairs: Set[Tuple[str, str]] = set()
    ne_pairs: Set[Tuple[str, str]] = set()
    dbm_nodes: Set[str] = {"0"}
    dbm_edges: List[Tuple[str, str, int, bool]] = []
    rel_ne: Dict[Tuple[str, str], Set[int]] = defaultdict(set)

    def _var_bounds(v: str) -> Dict[str, Any]:
        return bounds.setdefault(v, {"low": None, "high": None, "eq": set(), "ne": set()})

    def _update_low(v: str, val: int, strict: bool) -> None:
        b = _var_bounds(v)
        cur = b["low"]
        if cur is None or val > cur[0] or (val == cur[0] and strict and not cur[1]):
            b["low"] = (val, strict)

    def _update_high(v: str, val: int, strict: bool) -> None:
        b = _var_bounds(v)
        cur = b["high"]
        if cur is None or val < cur[0] or (val == cur[0] and strict and not cur[1]):
            b["high"] = (val, strict)

    for tok in nat_vars:
        _update_low(tok, 0, False)
        dbm_nodes.add(tok)
        dbm_edges.append((tok, "0", 0, False))
    for tok in int_vars:
        dbm_nodes.add(tok)

    atomic_hyps: List[str] = []
    for h in raw_hyps:
        h_clean = _strip_outer_parens(h)
        atomic_hyps.extend(_split_top_level_conjuncts(h_clean))

    cmp_var_lit = re.compile(
        r"^(?:\(\s*)?([A-Za-z_][A-Za-z0-9_']*)(?:\s*:\s*(?:Nat|Int|ℕ|ℤ)\s*)?(?:\s*\))?\s*(<=|>=|!=|<|>|=|≤|≥|≠)\s*(-?\d+)\Z"
    )
    cmp_lit_var = re.compile(
        r"^(-?\d+)\s*(<=|>=|!=|<|>|=|≤|≥|≠)\s*(?:\(\s*)?([A-Za-z_][A-Za-z0-9_']*)(?:\s*:\s*(?:Nat|Int|ℕ|ℤ)\s*)?(?:\s*\))?\Z"
    )
    lit_eq_lit = re.compile(r"^(-?\d+)\s*(=|!=|≠|<|>|<=|>=|≤|≥)\s*(-?\d+)\Z")
    sym_eq_ne = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(=|!=|≠)\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
    bin_rel_re = re.compile(r"^(.+?)\s*(<=|>=|!=|<|>|=|≤|≥|≠)\s*(.+)\Z")

    def _add_dbm_leq(lhs_var: Optional[str], lhs_k: int, rhs_var: Optional[str], rhs_k: int, strict: bool) -> None:
        u = rhs_var if rhs_var is not None else "0"
        v = lhs_var if lhs_var is not None else "0"
        dbm_nodes.add(u)
        dbm_nodes.add(v)
        w = rhs_k - lhs_k
        both_discrete = (u == "0" or u in discrete_vars) and (v == "0" or v in discrete_vars)
        if strict and both_discrete:
            dbm_edges.append((u, v, w - 1, False))
        else:
            dbm_edges.append((u, v, w, strict))

    for raw_atom in atomic_hyps:
        atom = _canonicalize_bool_rel_atom(raw_atom)
        if not atom or "→" in atom or "->" in atom:
            continue

        disj = _split_top_level_disjuncts(atom)
        if len(disj) > 1:
            branch_reasons: List[str] = []
            all_unsat = True
            for br in disj:
                br_res = _detect_vacuous_hypotheses_atoms([br], nat_vars, int_vars, discrete_vars, depth + 1)
                if br_res is None:
                    all_unsat = False
                    break
                branch_reasons.append(br_res)
            if all_unsat and branch_reasons:
                return f"all disjuncts independently unsatisfiable ({' | '.join(branch_reasons)})"
            continue

        if _is_uninhabited_domain(atom):
            return "direct False hypothesis" if atom == "False" else f"uninhabited hypothesis ({atom})"
        if atom in {"True = False", "False = True", "true = false", "false = true"}:
            return f"contradictory literal equality ({atom})"

        m_ll = lit_eq_lit.match(atom)
        if m_ll:
            a, op, b = int(m_ll.group(1)), m_ll.group(2), int(m_ll.group(3))
            ok = (
                (op == "=" and a == b)
                or (op in {"!=", "≠"} and a != b)
                or (op == "<" and a < b)
                or (op == ">" and a > b)
                or (op in {"<=", "≤"} and a <= b)
                or (op in {">=", "≥"} and a >= b)
            )
            if not ok:
                return f"unsatisfiable numeric literal hypothesis ({atom})"

        m_bin = bin_rel_re.match(atom)
        if m_bin:
            op_b = m_bin.group(2)
            p_l = _parse_linear_var_offset(m_bin.group(1), int_vars)
            p_r = _parse_linear_var_offset(m_bin.group(3), int_vars)
            if p_l is not None and p_r is not None and op_b in {"!=", "≠"}:
                lv, lk = p_l
                rv, rk = p_r
                lu = lv if lv is not None else "0"
                ru = rv if rv is not None else "0"
                if lu == ru and lk == rk:
                    return f"irreflexive linear self-inequality ({atom})"
                dbm_nodes.add(lu)
                dbm_nodes.add(ru)
                rel_ne[(lu, ru)].add(rk - lk)
                rel_ne[(ru, lu)].add(lk - rk)
            if p_l is not None and p_r is not None and op_b not in {"!=", "≠"}:
                lv, lk = p_l
                rv, rk = p_r
                if op_b == "<":
                    _add_dbm_leq(lv, lk, rv, rk, True)
                elif op_b in {"<=", "≤"}:
                    _add_dbm_leq(lv, lk, rv, rk, False)
                elif op_b == ">":
                    _add_dbm_leq(rv, rk, lv, lk, True)
                elif op_b in {">=", "≥"}:
                    _add_dbm_leq(rv, rk, lv, lk, False)
                elif op_b == "=":
                    _add_dbm_leq(lv, lk, rv, rk, False)
                    _add_dbm_leq(rv, rk, lv, lk, False)

        m_vl = cmp_var_lit.match(atom)
        if m_vl:
            v, op, num = m_vl.group(1), m_vl.group(2), int(m_vl.group(3))
            if op == "<":
                _update_high(v, num, True)
            elif op in {"<=", "≤"}:
                _update_high(v, num, False)
            elif op == ">":
                _update_low(v, num, True)
            elif op in {">=", "≥"}:
                _update_low(v, num, False)
            elif op == "=":
                _var_bounds(v)["eq"].add(num)
            elif op in {"!=", "≠"}:
                _var_bounds(v)["ne"].add(num)
            continue

        m_lv = cmp_lit_var.match(atom)
        if m_lv:
            num, op, v = int(m_lv.group(1)), m_lv.group(2), m_lv.group(3)
            if op == "<":
                _update_low(v, num, True)
            elif op in {"<=", "≤"}:
                _update_low(v, num, False)
            elif op == ">":
                _update_high(v, num, True)
            elif op in {">=", "≥"}:
                _update_high(v, num, False)
            elif op == "=":
                _var_bounds(v)["eq"].add(num)
            elif op in {"!=", "≠"}:
                _var_bounds(v)["ne"].add(num)
            continue

        m_se = sym_eq_ne.match(atom)
        if m_se:
            lhs, op, rhs = m_se.group(1), m_se.group(2), m_se.group(3)
            pair = (min(lhs, rhs), max(lhs, rhs))
            if op == "=":
                eq_pairs.add(pair)
            else:
                if lhs == rhs:
                    return f"irreflexive self-inequality ({atom})"
                ne_pairs.add(pair)

        if atom.startswith("¬"):
            negative_props.add(_normalize_prop(atom[1:]))
        elif atom.startswith("Not "):
            negative_props.add(_normalize_prop(atom[4:]))
        else:
            positive_props.add(atom)

    for v, b in bounds.items():
        low = b["low"]
        high = b["high"]
        eqs = b["eq"]
        nes = b["ne"]
        if len(eqs) > 1:
            return f"conflicting equalities on '{v}': {sorted(eqs)}"
        if eqs & nes:
            return f"variable '{v}' forced equal and unequal to {sorted(eqs & nes)}"
        if low is not None and high is not None:
            lv, l_strict = low
            hv, h_strict = high
            if lv > hv or (lv == hv and (l_strict or h_strict)):
                tag = f"{v} : Nat, " if v in nat_vars else ""
                return f"empty interval on '{v}' ({tag}lower=({lv}, strict={l_strict}), upper=({hv}, strict={h_strict}))"
            if v in discrete_vars:
                eff_lo = lv + (1 if l_strict else 0)
                eff_hi = hv - (1 if h_strict else 0)
                if eff_lo > eff_hi:
                    return f"empty discrete interval on '{v}' ([{eff_lo}..{eff_hi}])"
                if 0 <= eff_hi - eff_lo <= 1024 and nes:
                    if all(val in nes for val in range(eff_lo, eff_hi + 1)):
                        excl = sorted(val for val in nes if eff_lo <= val <= eff_hi)
                        return f"discrete interval on '{v}' ([{eff_lo}..{eff_hi}]) exhausted by inequalities {excl}"
        if eqs:
            ev = next(iter(eqs))
            if low is not None:
                lv, l_strict = low
                if ev < lv or (l_strict and ev == lv):
                    return f"'{v} = {ev}' violates lower bound ({lv}, strict={l_strict})"
            if high is not None:
                hv, h_strict = high
                if ev > hv or (h_strict and ev == hv):
                    return f"'{v} = {ev}' violates upper bound ({hv}, strict={h_strict})"

    if positive_props & negative_props:
        prop_dup = sorted(positive_props & negative_props)[0]
        return f"contradictory proposition '{prop_dup}' and '¬{prop_dup}'"
    if eq_pairs & ne_pairs:
        p = sorted(eq_pairs & ne_pairs)[0]
        return f"contradictory equality '{p[0]} = {p[1]}' and '{p[0]} ≠ {p[1]}'"
    if _detect_tropical_dbm_negative_cycle(dbm_nodes, dbm_edges):
        return "unsatisfiable Bellman-Ford difference-constraint cycle"
    rel_exh = _detect_relative_discrete_exhaustion(dbm_nodes, dbm_edges, rel_ne, discrete_vars)
    if rel_exh is not None:
        return rel_exh
    return None


def _detect_vacuous_hypotheses(
    sig: str,
    section_binders: Sequence[Tuple[str, str]] = (),
) -> Optional[str]:
    """Detect uninhabited binders, section variables (PG-CORE-D2a), contradictory intervals, discrete ne exhaustion, and Bellman-Ford DBM cycles."""
    binders, ret_type = _extract_binder_groups(sig)
    if section_binders:
        binders = list(section_binders) + list(binders)
    if ret_type:
        fa_binders, ret_type = _unwrap_leading_foralls(ret_type)
        if fa_binders:
            binders = list(binders) + fa_binders

    nat_vars: Set[str] = set()
    int_vars: Set[str] = set()
    discrete_vars: Set[str] = set()
    hyps: List[str] = []

    for _, inner in binders:
        if ":" in inner:
            lhs, rhs = inner.split(":", 1)
            rhs_clean = rhs.strip()
            if _is_uninhabited_domain(rhs_clean):
                return f"uninhabited binder domain ({_normalize_prop(rhs_clean)})"
            if rhs_clean in {"Nat", "ℕ"}:
                for tok in lhs.split():
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                        nat_vars.add(tok)
                        discrete_vars.add(tok)
            elif rhs_clean in {"Int", "ℤ"}:
                for tok in lhs.split():
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                        int_vars.add(tok)
                        discrete_vars.add(tok)
            else:
                hyps.append(rhs_clean)
        elif inner:
            if _is_uninhabited_domain(inner):
                return f"uninhabited binder domain ({_normalize_prop(inner)})"
            hyps.append(inner.strip())

    if ret_type:
        arrows = _split_top_level_arrows(ret_type)
        if len(arrows) > 1:
            for prem in arrows[:-1]:
                if ":" in prem and not any(op in prem.split(":", 1)[0] for op in ("<", ">", "=", "≤", "≥", "≠")):
                    lhs_p, rhs_p = prem.split(":", 1)
                    rhs_p_clean = rhs_p.strip()
                    if _is_uninhabited_domain(rhs_p_clean):
                        return f"uninhabited premise domain ({_normalize_prop(rhs_p_clean)})"
                    if rhs_p_clean in {"Nat", "ℕ"}:
                        for tok in lhs_p.strip("() ").split():
                            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                                nat_vars.add(tok)
                                discrete_vars.add(tok)
                    elif rhs_p_clean in {"Int", "ℤ"}:
                        for tok in lhs_p.strip("() ").split():
                            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                                int_vars.add(tok)
                                discrete_vars.add(tok)
                    else:
                        hyps.append(rhs_p_clean)
                else:
                    if _is_uninhabited_domain(prem):
                        return f"uninhabited premise domain ({_normalize_prop(prem)})"
                    hyps.append(prem)

    return _detect_vacuous_hypotheses_atoms(hyps, nat_vars, int_vars, discrete_vars, depth=0)

def classify_unsat_refutation_g30(
    sig: str,
    section_binders: Sequence[Tuple[str, str]] = (),
) -> str:
    """4-way ProofGate G30 classifier matching formal/ProofGateG30FalseRefutationSoundness.lean."""
    s_sig = (sig or "").strip()
    m_decl = re.match(
        r"^(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|example)\s+[A-Za-z_][A-Za-z0-9_.']*(?:\.\{[^}]*\})?",
        s_sig,
    )
    if m_decl:
        s_sig = s_sig[m_decl.end() :].strip()
    binders, ret_type = _extract_binder_groups(s_sig)
    if section_binders:
        binders = list(section_binders) + list(binders)
    if ret_type:
        fa_binders, ret_type = _unwrap_leading_foralls(ret_type)
        if fa_binders:
            binders = list(binders) + fa_binders

    nat_vars: Set[str] = set()
    int_vars: Set[str] = set()
    discrete_vars: Set[str] = set()
    raw_premises: List[str] = []

    for _, inner in binders:
        if ":" in inner:
            lhs, rhs = inner.split(":", 1)
            rhs_clean = rhs.strip()
            if _is_uninhabited_domain(rhs_clean):
                return "DEGENERATE_FALSE"
            if rhs_clean in {"Nat", "\u2115"}:
                for tok in lhs.split():
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                        nat_vars.add(tok)
                        discrete_vars.add(tok)
            elif rhs_clean in {"Int", "\u2124"}:
                for tok in lhs.split():
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                        int_vars.add(tok)
                        discrete_vars.add(tok)
            else:
                toks = [t for t in lhs.split() if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", t)]
                count = max(1, len(toks))
                for _ in range(count):
                    raw_premises.append(rhs_clean)
        elif inner:
            if _is_uninhabited_domain(inner):
                return "DEGENERATE_FALSE"
            raw_premises.append(inner.strip())

    final_goal = ""
    if ret_type:
        arrows = _split_top_level_arrows(ret_type)
        final_goal = _normalize_prop(arrows[-1]) if arrows else ""
        if len(arrows) > 1:
            for prem in arrows[:-1]:
                if ":" in prem and not any(op in prem.split(":", 1)[0] for op in ("<", ">", "=", "\u2264", "\u2265", "\u2260", "!=", "==")):
                    lhs_p, rhs_p = prem.split(":", 1)
                    rhs_p_clean = rhs_p.strip()
                    if _is_uninhabited_domain(rhs_p_clean):
                        return "DEGENERATE_FALSE"
                    if rhs_p_clean in {"Nat", "\u2115"}:
                        for tok in lhs_p.strip("() ").split():
                            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                                nat_vars.add(tok)
                                discrete_vars.add(tok)
                    elif rhs_p_clean in {"Int", "\u2124"}:
                        for tok in lhs_p.strip("() ").split():
                            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                                int_vars.add(tok)
                                discrete_vars.add(tok)
                    else:
                        raw_premises.append(rhs_p_clean)
                else:
                    if _is_uninhabited_domain(prem):
                        return "DEGENERATE_FALSE"
                    raw_premises.append(prem)

    overall_unsat = _detect_vacuous_hypotheses_atoms(raw_premises, nat_vars, int_vars, discrete_vars, depth=0)
    if overall_unsat is None:
        return "CLEAN_SAT"
    if final_goal != "False":
        return "EX_FALSO_VACUITY"
    if len(raw_premises) < 2:
        return "DEGENERATE_FALSE"
    for prem in raw_premises:
        if _detect_vacuous_hypotheses_atoms([prem], nat_vars, int_vars, discrete_vars, depth=0) is not None:
            return "DEGENERATE_FALSE"
    for idx in range(len(raw_premises)):
        sub = raw_premises[:idx] + raw_premises[idx + 1 :]
        if _detect_vacuous_hypotheses_atoms(sub, nat_vars, int_vars, discrete_vars, depth=0) is not None:
            return "EX_FALSO_VACUITY"
    return "GENUINE_REFUTATION"



def _g30_find_matching_delim(s: str, open_idx: int) -> int:
    pairs = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
    opener = s[open_idx]
    closer = pairs.get(opener)
    if not closer:
        return len(s)
    depth = 0
    for j in range(open_idx, len(s)):
        if s[j] == opener:
            depth += 1
        elif s[j] == closer:
            depth -= 1
            if depth == 0:
                return j
    return len(s)


def _g30_enclosing_scope_end(s: str, pos: int) -> int:
    stack: List[Tuple[str, int]] = []
    pairs = {")": "(", "]": "[", "}": "{"}
    for idx in range(pos):
        ch = s[idx]
        if ch in "([{":
            stack.append((ch, idx))
        elif ch in ")]}" and stack and stack[-1][0] == pairs[ch]:
            stack.pop()
    if stack:
        _, open_idx = stack[-1]
        return _g30_find_matching_delim(s, open_idx)
    return len(s)


def _g30_split_depth0(expr: str, seps: Tuple[str, ...]) -> List[str]:
    parts: List[str] = []
    depth = 0
    buf: List[str] = []
    i, n = 0, len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{\u27e8":
            depth += 1
            buf.append(ch)
            i += 1
            continue
        if ch in ")]}\u27e9":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
            continue
        if depth == 0:
            hit: Optional[str] = None
            for sep in seps:
                if expr.startswith(sep, i):
                    hit = sep
                    break
            if hit is not None:
                chunk = "".join(buf).strip()
                if chunk:
                    parts.append(chunk)
                buf = []
                i += len(hit)
                continue
        buf.append(ch)
        i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _g30_extract_header_and_body(decl_src: str) -> Tuple[str, str]:
    idx, delim = _find_top_level_sig_end(decl_src, 0)
    if idx != -1 and delim == ":=":
        rest = decl_src[idx + 2 :]
        m_by = re.match(r"\s*by\b", rest)
        body = rest[m_by.end() :] if m_by else rest
        return decl_src[:idx], body
    m = re.search(r":=\s*(?:by\b)?", decl_src)
    if not m:
        return decl_src, ""
    return decl_src[: m.start()], decl_src[m.end() :]


def _g30_parse_header_structure(header: str) -> Tuple[Dict[str, str], List[str], str]:
    m_decl = re.search(r"\b(?:theorem|lemma|def|example)\s+[A-Za-z_][A-Za-z0-9_.']*(?:\.\{[^}]*\})?", header)
    sig = header[m_decl.end() :] if m_decl else header
    types: Dict[str, str] = {}
    hyps: List[str] = []
    i, n = 0, len(sig)
    pairs = {"(": ")", "{": "}", "[": "]"}
    ret_type = ""
    while i < n:
        while i < n and sig[i].isspace():
            i += 1
        if i >= n:
            break
        ch = sig[i]
        if ch == ":":
            ret_type = sig[i + 1 :].strip()
            break
        if ch in pairs:
            close_i = _g30_find_matching_delim(sig, i)
            inner = sig[i + 1 : close_i].strip()
            if ":" in inner:
                lhs, rhs = inner.split(":", 1)
                typ = rhs.strip()
                lhs_toks = [t for t in lhs.strip().split() if _G30_IDENT_RE.match(t)]
                is_prop_hyp = any(
                    op in typ
                    for op in ("<", ">", "=", "\u2264", "\u2265", "\u2260", "!=", "\u2227", "\u2228", "\u2192", "->", "\u00ac", "Summable", "NeZero", "False")
                )
                if not is_prop_hyp and lhs_toks:
                    for tok in lhs_toks:
                        types[tok] = typ
                else:
                    hyps.append(typ)
            elif inner:
                hyps.append(inner)
            i = close_i + 1
            continue
        i += 1

    goal = ret_type
    if ret_type:
        arrows = _g30_split_depth0(ret_type, ("\u2192", "->"))
        if len(arrows) > 1:
            for prem in arrows[:-1]:
                prem_c = _normalize_prop(prem)
                if ":" in prem_c and not any(op in prem_c.split(":", 1)[0] for op in ("<", ">", "=", "\u2264", "\u2265", "\u2260")):
                    lp, rp = prem_c.split(":", 1)
                    rp_s = rp.strip()
                    if not any(op in rp_s for op in ("<", ">", "=", "\u2264", "\u2265", "\u2260", "\u2227", "\u2228", "\u00ac")):
                        for tok in lp.strip().split():
                            if _G30_IDENT_RE.match(tok):
                                types[tok] = rp_s
                        continue
                    hyps.append(rp_s)
                else:
                    hyps.append(prem_c)
            goal = arrows[-1].strip()
    return types, hyps, goal


def _g30_is_polarity_positive_atom(atom: str) -> bool:
    s = _normalize_prop(atom)
    if not s:
        return False
    if s.startswith("\u00ac") or re.match(r"^Not\b", s):
        return False
    if len(_g30_split_depth0(s, ("\u2228", "\\/"))) > 1:
        return False
    if len(_g30_split_depth0(s, ("\u2192", "->", "\u2194", "<->"))) > 1:
        return False
    return True


def _g30_flatten_positive_conjuncts(hyps: Sequence[str]) -> List[str]:
    out: List[str] = []
    for h in hyps:
        s = _normalize_prop(h)
        for p in _g30_split_depth0(s, ("\u2227", "/\\")):
            pc = _normalize_prop(p)
            if pc:
                out.append(pc)
    return out


_G30_DBM_VAR_PLUS_K_OP_VAR = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z"
)
_G30_DBM_VAR_OP_VAR_PLUS_K = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\Z"
)
_G30_DBM_VAR_OP_CONST = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z"
)
_G30_DBM_CONST_OP_VAR = re.compile(
    r"^(-?\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z"
)
_G30_DBM_VAR_OP_VAR = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z"
)
_G30_DBM_VAR_PLUS_K_OP_CONST = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z"
)


def _g30_check_dbm_conjunction(atoms: Sequence[str], types: Mapping[str, str], depth: int = 0) -> Optional[str]:
    if depth > 4:
        return None
    zero = "__ZERO__"
    nodes: Set[str] = {zero}
    edges: List[Tuple[str, str, int, int, str]] = []

    def is_discrete(var: str) -> bool:
        return types.get(var, "") in _G30_DISCRETE_TYPES

    def add_diff_le(a: str, b: str, c: int, strict: bool, discrete: bool, why: str) -> None:
        nodes.add(a)
        nodes.add(b)
        if strict and discrete:
            edges.append((b, a, c - 1, 0, why))
        else:
            edges.append((b, a, c, -1 if strict else 0, why))

    for v, typ in types.items():
        if typ in _G30_NAT_TYPES:
            add_diff_le(zero, v, 0, False, True, f"{v}:Nat>=0")

    for raw_atom in _g30_flatten_positive_conjuncts(atoms):
        atom = _canonicalize_bool_rel_atom(raw_atom)
        if not atom:
            continue
        if atom == "False":
            return "DIRECT_FALSE_HYP"
        disj = _g30_split_depth0(atom, ("\u2228", "\\/"))
        if len(disj) > 1:
            branch_witnesses: List[str] = []
            all_unsat = True
            for br in disj:
                w = _g30_check_dbm_conjunction([br], types, depth + 1)
                if w is None:
                    all_unsat = False
                    break
                branch_witnesses.append(w)
            if all_unsat and branch_witnesses:
                return f"ALL_DISJ_UNSAT({'|'.join(branch_witnesses)})"
            continue
        if not _g30_is_polarity_positive_atom(atom):
            continue

        m_vpkv = _G30_DBM_VAR_PLUS_K_OP_VAR.match(atom)
        if m_vpkv:
            a, sgn, ks, op, b = m_vpkv.groups()
            k = int(ks) if sgn == "+" else -int(ks)
            disc = is_discrete(a) and is_discrete(b)
            if op == "<": add_diff_le(a, b, -k, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(a, b, -k, False, disc, atom)
            elif op == ">": add_diff_le(b, a, k, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(b, a, k, False, disc, atom)
            elif op == "=":
                add_diff_le(a, b, -k, False, disc, atom)
                add_diff_le(b, a, k, False, disc, atom)
            continue

        m_vovpk = _G30_DBM_VAR_OP_VAR_PLUS_K.match(atom)
        if m_vovpk:
            a, op, b, sgn, ks = m_vovpk.groups()
            k = int(ks) if sgn == "+" else -int(ks)
            disc = is_discrete(a) and is_discrete(b)
            if op == "<": add_diff_le(a, b, k, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(a, b, k, False, disc, atom)
            elif op == ">": add_diff_le(b, a, -k, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(b, a, -k, False, disc, atom)
            elif op == "=":
                add_diff_le(a, b, k, False, disc, atom)
                add_diff_le(b, a, -k, False, disc, atom)
            continue

        m_vpkc = _G30_DBM_VAR_PLUS_K_OP_CONST.match(atom)
        if m_vpkc:
            a, sgn, ks, op, cs = m_vpkc.groups()
            k = int(ks) if sgn == "+" else -int(ks)
            rhs = int(cs) - k
            disc = is_discrete(a)
            if op == "<": add_diff_le(a, zero, rhs, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(a, zero, rhs, False, disc, atom)
            elif op == ">": add_diff_le(zero, a, -rhs, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(zero, a, -rhs, False, disc, atom)
            elif op == "=":
                add_diff_le(a, zero, rhs, False, disc, atom)
                add_diff_le(zero, a, -rhs, False, disc, atom)
            continue

        m_vc = _G30_DBM_VAR_OP_CONST.match(atom)
        if m_vc:
            v, op, cs = m_vc.groups()
            val = int(cs)
            disc = is_discrete(v)
            if op == "<": add_diff_le(v, zero, val, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(v, zero, val, False, disc, atom)
            elif op == ">": add_diff_le(zero, v, -val, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(zero, v, -val, False, disc, atom)
            elif op == "=":
                add_diff_le(v, zero, val, False, disc, atom)
                add_diff_le(zero, v, -val, False, disc, atom)
            continue

        m_cv = _G30_DBM_CONST_OP_VAR.match(atom)
        if m_cv:
            cs, op, v = m_cv.groups()
            val = int(cs)
            disc = is_discrete(v)
            if op == "<": add_diff_le(zero, v, -val, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(zero, v, -val, False, disc, atom)
            elif op == ">": add_diff_le(v, zero, val, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(v, zero, val, False, disc, atom)
            elif op == "=":
                add_diff_le(zero, v, -val, False, disc, atom)
                add_diff_le(v, zero, val, False, disc, atom)
            continue

        m_vv = _G30_DBM_VAR_OP_VAR.match(atom)
        if m_vv:
            a, op, b = m_vv.groups()
            disc = is_discrete(a) and is_discrete(b)
            if op == "<": add_diff_le(a, b, 0, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(a, b, 0, False, disc, atom)
            elif op == ">": add_diff_le(b, a, 0, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(b, a, 0, False, disc, atom)
            elif op == "=":
                add_diff_le(a, b, 0, False, disc, atom)
                add_diff_le(b, a, 0, False, disc, atom)
            continue

    dist: Dict[str, Tuple[int, int]] = {u: (0, 0) for u in nodes}
    for _ in range(len(nodes) - 1):
        changed = False
        for u, v, c, st, _ in edges:
            cand = (dist[u][0] + c, dist[u][1] + st)
            if cand < dist[v]:
                dist[v] = cand
                changed = True
        if not changed:
            break
    for u, v, c, st, why in edges:
        if (dist[u][0] + c, dist[u][1] + st) < dist[v]:
            return f"DBM_NEG_CYCLE({u}->{v},w=({c},{st}),via={why})"
    return None


def _g30_extract_polarity_safe_guards(hyps: Sequence[str], types: Mapping[str, str]) -> Dict[str, Set[str]]:
    guards: Dict[str, Set[str]] = defaultdict(set)
    for v, typ in types.items():
        if typ in _G30_NAT_TYPES:
            guards[v].add("NONNEG")
    for atom in _g30_flatten_positive_conjuncts(hyps):
        if not _g30_is_polarity_positive_atom(atom):
            continue
        s = _normalize_prop(atom)
        m_ne1 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:\u2260|!=)\s*0\Z", s)
        if m_ne1: guards[m_ne1.group(1)].add("NONZERO")
        m_ne2 = re.match(r"^0\s*(?:\u2260|!=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_ne2: guards[m_ne2.group(1)].add("NONZERO")
        m_nez = re.match(r"^NeZero\s+([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_nez: guards[m_nez.group(1)].add("NONZERO")
        m_pos1 = re.match(r"^0\s*<\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_pos1: guards[m_pos1.group(1)].update({"NONZERO", "POS", "NONNEG"})
        m_pos2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*>\s*0\Z", s)
        if m_pos2: guards[m_pos2.group(1)].update({"NONZERO", "POS", "NONNEG"})
        m_ge_pos1 = re.match(r"^([1-9]\d*)\s*(?:<=|\u2264)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_ge_pos1: guards[m_ge_pos1.group(2)].update({"NONZERO", "POS", "NONNEG"})
        m_ge_pos2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265)\s*([1-9]\d*)\Z", s)
        if m_ge_pos2: guards[m_ge_pos2.group(1)].update({"NONZERO", "POS", "NONNEG"})
        m_gt_pos1 = re.match(r"^(\d+)\s*<\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_gt_pos1: guards[m_gt_pos1.group(2)].update({"NONZERO", "POS", "NONNEG"})
        m_gt_pos2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*>\s*(\d+)\Z", s)
        if m_gt_pos2: guards[m_gt_pos2.group(1)].update({"NONZERO", "POS", "NONNEG"})
        m_ge0_1 = re.match(r"^0\s*(?:<=|\u2264)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_ge0_1: guards[m_ge0_1.group(1)].add("NONNEG")
        m_ge0_2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265)\s*0\Z", s)
        if m_ge0_2: guards[m_ge0_2.group(1)].add("NONNEG")
        m_sum = re.match(r"^Summable\s+([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_sum: guards[m_sum.group(1)].add("SUMMABLE")
        m_sub1 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:<=|\u2264|<)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_sub1: guards[f"{m_sub1.group(2)}-{m_sub1.group(1)}"].add("NAT_SUB_OK")
        m_sub2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265|>)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_sub2: guards[f"{m_sub2.group(1)}-{m_sub2.group(2)}"].add("NAT_SUB_OK")
    return guards


_G30_RAT_TYPES = frozenset({"\u211a", "Rat", "_root_.Rat"})


def _g30_prop_scope_end(s: str, start_idx: int) -> int:
    """Return end offset of a proposition/quantifier scope (stops at enclosing delimiter or unmatched depth-0 `:=`)."""
    depth = 0
    pending_let_assigns = 0
    j, n = start_idx, len(s)
    while j < n:
        ch = s[j]
        if ch in "([{\u27e8":
            depth += 1
            j += 1
            continue
        if ch in ")]}\u27e9":
            if depth == 0:
                return j
            depth -= 1
            j += 1
            continue
        if depth == 0:
            if (j == 0 or not (s[j - 1].isalnum() or s[j - 1] in "_'")) and re.match(r"(?:let|have)\b", s[j:]):
                pending_let_assigns += 1
            elif s.startswith(":=", j):
                if pending_let_assigns > 0:
                    pending_let_assigns -= 1
                    j += 2
                    continue
                return j
            elif (j == 0 or not (s[j - 1].isalnum() or s[j - 1] in "_'")) and re.match(r"where\b", s[j:]):
                return j
        j += 1
    return n


def _g30_layout_anchor_col(s: str, kw_pos: int) -> int:
    line_start = s.rfind("\n", 0, kw_pos) + 1
    lead = s[line_start:kw_pos]
    if re.fullmatch(r"[ \t]*(?:\u00b7|\|)?[ \t]*", lead):
        return kw_pos - line_start
    stripped = s[line_start:]
    return len(stripped) - len(stripped.lstrip(" \t"))


def _g30_tactic_block_end(s: str, kw_pos: int, scan_start: int) -> int:
    """Return end offset of a tactic/term binding started at `kw_pos` (bounded by enclosing delimiter and layout dedent)."""
    delim_end = _g30_enclosing_scope_end(s, kw_pos)
    col_anchor = _g30_layout_anchor_col(s, kw_pos)
    depth = 0
    j = min(scan_start, delim_end)
    at_line_head = False
    line_head_idx = j
    while j < delim_end:
        ch = s[j]
        if ch == "\n":
            at_line_head = True
            line_head_idx = j + 1
            j += 1
            continue
        if at_line_head:
            if ch in " \t":
                j += 1
                continue
            at_line_head = False
            if depth == 0:
                col = j - line_head_idx
                if col < col_anchor:
                    return j
        if ch in "([{\u27e8":
            depth += 1
        elif ch in ")]}\u27e9" and depth > 0:
            depth -= 1
        j += 1
    return delim_end


def _g30_statement_rhs_end(s: str, kw_pos: int, rhs_start: int, scope_end: int) -> int:
    """Return the offset where `have`/`let` RHS proof finishes and subsequent statements in the same block begin."""
    col_anchor = _g30_layout_anchor_col(s, kw_pos)
    line_end = s.find("\n", rhs_start, scope_end)
    first_line_end = scope_end if line_end == -1 else line_end
    depth = 0
    for idx in range(rhs_start, first_line_end):
        ch = s[idx]
        if ch in "([{\u27e8":
            depth += 1
        elif ch in ")]}\u27e9" and depth > 0:
            depth -= 1
        elif ch == ";" and depth == 0:
            return idx + 1
    if line_end == -1:
        return scope_end
    j = line_end + 1
    depth = 0
    while j < scope_end:
        nl = s.find("\n", j, scope_end)
        seg_end = scope_end if nl == -1 else nl
        seg = s[j:seg_end]
        lstripped = seg.lstrip(" \t")
        if lstripped:
            col = len(seg) - len(lstripped)
            if depth == 0 and col <= col_anchor:
                return j
            for ch in lstripped:
                if ch in "([{\u27e8":
                    depth += 1
                elif ch in ")]}\u27e9" and depth > 0:
                    depth -= 1
        if nl == -1:
            break
        j = nl + 1
    return scope_end


_G30_LOCAL_BINDER_KEYWORDS = frozenset({
    "fun", "forall", "exists", "let", "have", "by", "in", "intro", "rintro", "rcases", "obtain", "with",
})


def _g30_extract_binder_var_types(binder_txt: str) -> List[Tuple[str, str]]:
    """Extract `(var_name, declared_type_or_empty)` pairs from a Lean binder segment."""
    out: List[Tuple[str, str]] = []
    i, n = 0, len(binder_txt)
    used_spans: List[Tuple[int, int]] = []
    while i < n:
        if binder_txt[i] in "([{":
            close_i = _g30_find_matching_delim(binder_txt, i)
            inner = binder_txt[i + 1 : close_i]
            used_spans.append((i, close_i + 1))
            if ":" in inner:
                lhs, rhs = inner.split(":", 1)
                typ = rhs.strip()
                for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", lhs):
                    out.append((tok, typ))
            else:
                for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", inner):
                    out.append((tok, ""))
            i = close_i + 1
            continue
        i += 1
    rem_chars = list(binder_txt)
    for lo, hi in used_spans:
        for k in range(lo, min(hi, len(rem_chars))):
            rem_chars[k] = " "
    rem = "".join(rem_chars).strip()
    if rem:
        if ":" in rem:
            lhs, rhs = rem.split(":", 1)
            typ = rhs.strip()
            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", lhs):
                out.append((tok, typ))
        else:
            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", rem):
                out.append((tok, ""))
    return [(v, t) for v, t in out if v not in _G30_LOCAL_BINDER_KEYWORDS]


def _g30_collect_all_local_binders(clean: str) -> Dict[str, List[Tuple[int, int, int, str]]]:
    """Collect all local variable bindings as `var -> [(decl_pos, active_lo, active_hi, declared_type)]`."""
    binds: Dict[str, List[Tuple[int, int, int, str]]] = defaultdict(list)
    for m in re.finditer(r"\b(?:fun|\u03bb)\b", clean):
        scan_hi = min(len(clean), m.end() + 512)
        seg = clean[m.end() : scan_hi]
        arrow_idx = seg.find("=>")
        if arrow_idx == -1:
            continue
        assign_idx = seg.find(":=", 0, arrow_idx)
        if assign_idx != -1:
            continue
        binder_seg = seg[:arrow_idx]
        arrow_end = m.end() + arrow_idx + 2
        end_scope = _g30_enclosing_scope_end(clean, m.start())
        for tok, typ in _g30_extract_binder_var_types(binder_seg):
            binds[tok].append((m.start(), arrow_end, end_scope, typ))
    for m in re.finditer(r"(?:\bforall\b|\bexists\b|\u2200|\u2203)\s+([^,\n]+?),", clean):
        if ":=" in m.group(1):
            continue
        end_scope = _g30_prop_scope_end(clean, m.end())
        for tok, typ in _g30_extract_binder_var_types(m.group(1)):
            binds[tok].append((m.start(), m.end(), end_scope, typ))
    for m in re.finditer(
        r"\b(let|have)\s+(\([^()\n]+\)|\u27e8[^\u27e9\n]+\u27e9|[A-Za-z_][A-Za-z0-9_']*)\s*(?::([^:=\n]+))?\s*:=",
        clean,
    ):
        end_scope = _g30_tactic_block_end(clean, m.start(), m.end())
        active_lo = _g30_statement_rhs_end(clean, m.start(), m.end(), end_scope)
        raw_lhs = m.group(2)
        decl_typ = (m.group(3) or "").strip()
        if raw_lhs.startswith("(") and ":" in raw_lhs:
            for tok, typ in _g30_extract_binder_var_types(raw_lhs):
                binds[tok].append((m.start(), active_lo, end_scope, typ))
        else:
            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", raw_lhs):
                if tok not in _G30_LOCAL_BINDER_KEYWORDS:
                    binds[tok].append(
                        (m.start(), active_lo, end_scope, decl_typ if _G30_IDENT_RE.match(raw_lhs.strip()) else "")
                    )
    for m in re.finditer(r"\|\s*([^|=\n]+?)=>", clean):
        end_scope = _g30_tactic_block_end(clean, m.start(), m.end())
        pat_txt = re.sub(r":[^)\]},]+", " ", m.group(1))
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", pat_txt):
            if tok not in _G30_LOCAL_BINDER_KEYWORDS:
                binds[tok].append((m.start(), m.end(), end_scope, ""))
    for m in re.finditer(r"\b(?:intro|rintro)\s+([^\n;]+)", clean):
        end_scope = _g30_tactic_block_end(clean, m.start(), m.end())
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", m.group(1)):
            if tok not in _G30_LOCAL_BINDER_KEYWORDS:
                binds[tok].append((m.start(), m.end(), end_scope, ""))
    return binds


def _g30_collect_scoped_shadows(clean: str, tracked_vars: Set[str]) -> Dict[str, List[Tuple[int, int]]]:
    all_binds = _g30_collect_all_local_binders(clean)
    spans: Dict[str, List[Tuple[int, int]]] = defaultdict(list)
    for tok in tracked_vars:
        for _decl_pos, lo, hi, _typ in all_binds.get(tok, ()):
            spans[tok].append((lo, hi))
    return spans


def _g30_has_rebinding_after(
    local_binders: Mapping[str, Sequence[Tuple[int, int, int, str]]],
    tok: str,
    guard_pos: int,
    use_pos: int,
) -> bool:
    return any(
        decl_pos > guard_pos and lo <= use_pos < hi
        for decl_pos, lo, hi, _typ in local_binders.get(tok, ())
    )


def _g30_is_rat_den_access(
    clean: str,
    tok: str,
    tok_end: int,
    pos: int,
    types: Mapping[str, str],
    is_shadowed_fn: Any,
    local_binders: Optional[Mapping[str, Sequence[Tuple[int, int, int, str]]]] = None,
) -> bool:
    """Return True when `/ tok.den` divides by `Rat.den`, which is structurally positive (`Rat.den_pos`)."""
    if not re.match(r"\.den\b", clean[tok_end:]):
        return False
    binders_map = local_binders if local_binders is not None else _g30_collect_all_local_binders(clean)
    active_local = [
        (decl_pos, typ.strip())
        for decl_pos, lo, hi, typ in binders_map.get(tok, ())
        if lo <= pos < hi
    ]
    if active_local:
        _latest_pos, latest_typ = max(active_local, key=lambda item: item[0])
        return latest_typ in _G30_RAT_TYPES
    if is_shadowed_fn(tok, pos):
        return False
    return types.get(tok, "").strip() in _G30_RAT_TYPES


def _g30_local_guard_kinds(
    clean: str,
    tok: str,
    pos: int,
    *,
    header_guards: Optional[Mapping[str, Set[str]]] = None,
    local_binders: Optional[Mapping[str, Sequence[Tuple[int, int, int, str]]]] = None,
    _depth: int = 0,
) -> Set[str]:
    """Compute sound polarity-safe guard tags (`NONZERO`, `POS`, `NONNEG`) active for `tok` at `pos`."""
    if _depth > 4:
        return set()
    binders_map = local_binders if local_binders is not None else _g30_collect_all_local_binders(clean)
    found: Set[str] = set()
    if header_guards is not None and tok in header_guards:
        if not _g30_has_rebinding_after(binders_map, tok, -1, pos):
            found.update(header_guards[tok])

    prop_starts: List[Tuple[int, int]] = []
    m_hdr = re.search(r"\b(?:theorem|lemma|def|example)\s+[A-Za-z_][A-Za-z0-9_.']*(?:\.\{[^}]*\})?", clean)
    if m_hdr:
        i, n = m_hdr.end(), len(clean)
        while i < n:
            if clean[i] in "([{":
                i = _g30_find_matching_delim(clean, i) + 1
                continue
            if clean[i] == ":" and not clean.startswith(":=", i):
                p_end = _g30_prop_scope_end(clean, i + 1)
                if i + 1 <= pos < p_end:
                    prop_starts.append((i + 1, p_end))
                break
            if clean.startswith(":=", i):
                break
            i += 1
    for m_hv in re.finditer(
        r"\b(?:have|let)\s+(?:\([^()\n]+\)|\u27e8[^\u27e9\n]+\u27e9|[A-Za-z_][A-Za-z0-9_']*\s*)?:",
        clean[:pos],
    ):
        if clean.startswith(":=", m_hv.end() - 1):
            continue
        p_start = m_hv.end()
        p_end = _g30_prop_scope_end(clean, p_start)
        if p_start <= pos < p_end:
            prop_starts.append((p_start, p_end))
    for m_fa in re.finditer(r"(?:\bforall\b|\u2200)\s+([^,\n]+?),", clean[:pos]):
        if ":=" in m_fa.group(1):
            continue
        p_start = m_fa.end()
        p_end = _g30_prop_scope_end(clean, p_start)
        if p_start <= pos < p_end:
            prop_starts.append((p_start, p_end))

    for p_start, p_end in prop_starts:
        prop_slice = clean[p_start:p_end]
        rel_pos = pos - p_start
        arrows = _g30_split_depth0(prop_slice, ("\u2192", "->"))
        if len(arrows) > 1:
            cursor = 0
            active_prems: List[str] = []
            for prem in arrows[:-1]:
                idx_p = prop_slice.find(prem, cursor)
                prem_end = (idx_p + len(prem)) if idx_p != -1 else cursor + len(prem)
                if rel_pos > prem_end:
                    if not _g30_has_rebinding_after(binders_map, tok, p_start + max(0, idx_p), pos):
                        active_prems.append(prem)
                    cursor = prem_end
                else:
                    break
            if active_prems:
                g_map = _g30_extract_polarity_safe_guards(active_prems, {})
                found.update(g_map.get(tok, set()))
        conjs = _g30_split_depth0(prop_slice, ("\u2227", "/\\"))
        if len(conjs) > 1:
            cursor = 0
            active_conjs: List[str] = []
            for cj in conjs[:-1]:
                idx_c = prop_slice.find(cj, cursor)
                cj_end = (idx_c + len(cj)) if idx_c != -1 else cursor + len(cj)
                if rel_pos > cj_end:
                    if not _g30_has_rebinding_after(binders_map, tok, p_start + max(0, idx_c), pos):
                        active_conjs.append(cj)
                    cursor = cj_end
                else:
                    break
            if active_conjs:
                g_map = _g30_extract_polarity_safe_guards(active_conjs, {})
                found.update(g_map.get(tok, set()))

    for m_h in re.finditer(
        r"\bhave\s+(?:[A-Za-z_][A-Za-z0-9_']*\s*)?:",
        clean[:pos],
    ):
        if clean.startswith(":=", m_h.end() - 1):
            continue
        prop_lo = m_h.end()
        prop_hi = _g30_prop_scope_end(clean, prop_lo)
        if prop_hi >= len(clean) or not clean.startswith(":=", prop_hi):
            continue
        rhs_lo = prop_hi + 2
        block_hi = _g30_tactic_block_end(clean, m_h.start(), rhs_lo)
        active_lo = _g30_statement_rhs_end(clean, m_h.start(), rhs_lo, block_hi)
        if active_lo <= pos < block_hi:
            if not _g30_has_rebinding_after(binders_map, tok, m_h.start(), pos):
                prop_txt = clean[prop_lo:prop_hi].strip()
                g_map = _g30_extract_polarity_safe_guards([prop_txt], {})
                found.update(g_map.get(tok, set()))

    esc = re.escape(tok)
    for m_tonat in re.finditer(
        rf"\blet\s+{esc}\b\s*(?::\s*(?:\u2115|Nat|_root_\.Nat))?\s*:=\s*(?:Int\.)?toNat\s+([A-Za-z_][A-Za-z0-9_']*)",
        clean[:pos],
    ):
        src_var = m_tonat.group(1)
        if src_var == tok:
            continue
        block_hi = _g30_tactic_block_end(clean, m_tonat.start(), m_tonat.end())
        active_lo = _g30_statement_rhs_end(clean, m_tonat.start(), m_tonat.end(), block_hi)
        if active_lo <= pos < block_hi and not _g30_has_rebinding_after(binders_map, tok, m_tonat.start(), pos):
            src_guards = _g30_local_guard_kinds(
                clean,
                src_var,
                m_tonat.start(),
                header_guards=header_guards,
                local_binders=binders_map,
                _depth=_depth + 1,
            )
            if "POS" in src_guards:
                found.update({"NONZERO", "POS", "NONNEG"})
    return found


def _g30_has_local_nonzero_guard(
    clean: str,
    tok: str,
    pos: int,
    *,
    header_guards: Optional[Mapping[str, Set[str]]] = None,
    local_binders: Optional[Mapping[str, Sequence[Tuple[int, int, int, str]]]] = None,
) -> bool:
    """Return True when `tok` has an active, unshadowed, polarity-positive nonzero/positivity guard at `pos`."""
    return "NONZERO" in _g30_local_guard_kinds(
        clean,
        tok,
        pos,
        header_guards=header_guards,
        local_binders=local_binders,
    )


def _g30_is_algebraic_zero_or_nonpos_expr(expr: str) -> Optional[str]:
    e = _normalize_prop(expr)
    if ":" in e: e = e.split(":", 1)[0].strip()
    if _G30_INT_LIT_RE.match(e) and int(e) <= 0: return f"const_nonpos({e})"
    m_sub = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\Z", e)
    if m_sub and m_sub.group(1) == m_sub.group(2): return f"self_cancel({m_sub.group(1)}-{m_sub.group(2)})"
    if re.search(r"\*\s*0\b|\b0\s*\*", e): return f"mul_zero({e})"
    return None


def _g30_is_provably_pos_contract(expr: str, types: Mapping[str, str], guards: Mapping[str, Set[str]], is_shadowed_fn: Any, pos: int) -> Optional[str]:
    e = _normalize_prop(expr)
    if ":" in e: e = _normalize_prop(e.split(":", 1)[0].strip())
    if _G30_INT_LIT_RE.match(e) and int(e) > 0: return f"pos_lit({e})"
    if _G30_IDENT_RE.match(e):
        if "POS" in guards.get(e, set()) and not is_shadowed_fn(e, pos): return f"guarded_pos({e})"
        return None
    m_add_r = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\+\s*(\d+)\Z", e)
    if m_add_r:
        v, k = m_add_r.group(1), int(m_add_r.group(2))
        if k >= 1 and ("NONNEG" in guards.get(v, set()) or types.get(v) in _G30_NAT_TYPES) and not is_shadowed_fn(v, pos):
            return f"nonneg_plus_pos({v}+{k})"
    m_add_l = re.match(r"^(\d+)\s*\+\s*([A-Za-z_][A-Za-z0-9_']*)\Z", e)
    if m_add_l:
        k, v = int(m_add_l.group(1)), m_add_l.group(2)
        if k >= 1 and ("NONNEG" in guards.get(v, set()) or types.get(v) in _G30_NAT_TYPES) and not is_shadowed_fn(v, pos):
            return f"pos_plus_nonneg({k}+{v})"
    m_sq = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\^\s*2\s*\+\s*(\d+)\Z", e)
    if m_sq and int(m_sq.group(2)) >= 1: return f"sq_plus_pos({m_sq.group(1)}^2+{m_sq.group(2)})"
    m_mulsq = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\*\s*([A-Za-z_][A-Za-z0-9_']*)\s*\+\s*(\d+)\Z", e)
    if m_mulsq and m_mulsq.group(1) == m_mulsq.group(2) and int(m_mulsq.group(3)) >= 1:
        return f"sq_plus_pos({m_mulsq.group(1)}*{m_mulsq.group(2)}+{m_mulsq.group(3)})"
    return None


def _g30_make_witness(rule_id: str, decl: str, taint: int, line: int, kind: str, raw_span: str) -> InspectableWitness:
    span_h = hashlib.sha256(raw_span.encode("utf-8")).hexdigest()[:16]
    return InspectableWitness(rule_id, decl, taint, line, kind, span_h)


def audit_lean_declaration_g30(
    decl_name: str,
    decl_src: str,
    start_line: int = 1,
    *,
    allow_curried_refutation: bool = False,
    section_binders: Sequence[Tuple[str, str]] = (),
) -> List[InspectableWitness]:
    """Gate 3.0 declaration auditor: polarity-safe guards, type-conditioned integer DBM, scope-stack shadows, and junk-value contracts."""
    clean = lex_lean_source(decl_src)["code_only"]
    findings: List[InspectableWitness] = []
    for rule_id, pat in _G30_KERNEL_ESCAPE_PATTERNS:
        m = pat.search(clean)
        if m:
            findings.append(_g30_make_witness(rule_id, decl_name, TAINT_KERNEL_ESCAPE, start_line + clean[: m.start()].count("\n"), "kernel_escape", m.group(0)))

    header, _ = _g30_extract_header_and_body(clean)
    types, hyps, _ = _g30_parse_header_structure(header)
    if section_binders:
        sec_types: Dict[str, str] = {}
        sec_hyps: List[str] = []
        for _sb_kind, _sb_inner in section_binders:
            if ":" in _sb_inner:
                _lhs, _rhs = _sb_inner.split(":", 1)
                _rhs_s = _rhs.strip()
                if _rhs_s:
                    _vnames = re.findall(r"[A-Za-z_][A-Za-z0-9_']*", _lhs)
                    if _vnames:
                        for _vn in _vnames:
                            sec_types.setdefault(_vn, _rhs_s)
                    sec_hyps.append(_rhs_s)
            elif _sb_inner.strip():
                sec_hyps.append(_sb_inner.strip())
        merged_types = dict(sec_types)
        merged_types.update(types)
        types = merged_types
        hyps = sec_hyps + list(hyps)
    guards = _g30_extract_polarity_safe_guards(hyps, types)

    uninh_hit: Optional[str] = None
    for b_ty in list(types.values()) + list(hyps):
        if _is_uninhabited_domain(b_ty):
            uninh_hit = f"UNINHABITED_DOMAIN({_normalize_prop(b_ty)})"
            break
    dbm_wit = uninh_hit or _g30_check_dbm_conjunction(hyps, types)
    if dbm_wit is None:
        hdr_vac = _detect_vacuous_hypotheses(header)
        if hdr_vac is not None:
            dbm_wit = f"HDR_UNSAT({hdr_vac})"
    if dbm_wit is not None:
        if not (allow_curried_refutation and classify_unsat_refutation_g30(header) == "GENUINE_REFUTATION"):
            findings.append(_g30_make_witness("PG-G30-DBM-VACUOUS", decl_name, TAINT_VACUOUS, start_line, "dbm_unsat", dbm_wit))

    local_binders = _g30_collect_all_local_binders(clean)
    tracked = set(guards.keys()) | set(types.keys()) | set(local_binders.keys())
    shadows: Dict[str, List[Tuple[int, int]]] = defaultdict(list)
    for tok_k in tracked:
        for _decl_pos, lo, hi, _typ in local_binders.get(tok_k, ()):
            shadows[tok_k].append((lo, hi))

    def is_shadowed(v: str, pos: int) -> bool:
        return any(lo <= pos < hi for lo, hi in shadows.get(v, ()))

    _dpg = _load_proofgate_sibling("denom_positivity_guard")
    DenomVerdict = _dpg.DenomVerdict
    classify_denominator = _dpg.classify_denominator
    extract_nat_div_denominators = _dpg.extract_nat_div_denominators
    g30_nat_vars: Set[str] = {k for k, t in types.items() if t.strip() in ("Nat", "ℕ")}
    g30_nonzero_vars: Set[str] = {k for k, s in guards.items() if "NONZERO" in s}
    g30_pos_vars: Set[str] = {k for k, s in guards.items() if "POS" in s}

    clean_no_guil = re.sub(r"\u00ab[^\u00bb\n]+\u00bb", lambda mm: "_" * len(mm.group(0)), clean)
    for m in re.finditer(r"(?<![/\\])/(?![/=\\])\s*(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean_no_guil):
        tok = m.group(1)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _g30_find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if _g30_is_algebraic_zero_or_nonpos_expr(inner):
                findings.append(_g30_make_witness("PG-G30-JUNK-DIVZERO-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "alg_zero_denom", inner))
            elif _g30_is_provably_pos_contract(inner, types, guards, is_shadowed, pos) is not None:
                continue
            elif (
                classify_denominator(
                    inner,
                    nonzero_vars=g30_nonzero_vars,
                    pos_vars=g30_pos_vars,
                    nat_vars=g30_nat_vars,
                    is_shadowed=lambda v, _p=pos: is_shadowed(v, _p),
                )
                == DenomVerdict.NONZERO
            ):
                continue
            else:
                ins = _normalize_prop(inner)
                if not (_G30_IDENT_RE.match(ins) and "NONZERO" in guards.get(ins, set()) and not is_shadowed(ins, pos)):
                    findings.append(_g30_make_witness("PG-G30-JUNK-DIVZERO-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_compound_denom", inner))
        elif tok == "0":
            findings.append(_g30_make_witness("PG-G30-JUNK-DIVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "literal_div_zero", "/0"))
        elif _G30_IDENT_RE.match(tok):
            if _g30_is_rat_den_access(clean, tok, m.end(1), pos, types, is_shadowed, local_binders=local_binders):
                continue
            _full_denom, _ = _dpg.extract_balanced_arg(clean, m.start(1))
            if _full_denom and _full_denom != tok:
                if _g30_is_provably_pos_contract(_full_denom, types, guards, is_shadowed, pos) is not None:
                    continue
                if (
                    classify_denominator(
                        _full_denom,
                        nonzero_vars=g30_nonzero_vars,
                        pos_vars=g30_pos_vars,
                        nat_vars=g30_nat_vars,
                        is_shadowed=lambda v, _p=pos: is_shadowed(v, _p),
                    )
                    == DenomVerdict.NONZERO
                ):
                    continue
            has_g = "NONZERO" in guards.get(tok, set())
            has_valid_guard = _g30_has_local_nonzero_guard(
                clean,
                tok,
                pos,
                header_guards=guards,
                local_binders=local_binders,
            )
            if not has_valid_guard:
                wk = "shadowed_nonzero_guard" if (has_g and is_shadowed(tok, pos)) else "unguarded_denom"
                findings.append(_g30_make_witness("PG-G30-JUNK-DIVZERO", decl_name, TAINT_JUNK_VALUE, line_no, wk, tok))

    for nd_pos, nd_denom in extract_nat_div_denominators(clean):
        nd_line = start_line + clean[:nd_pos].count(chr(10))
        nd_verdict = classify_denominator(
            nd_denom,
            nonzero_vars=g30_nonzero_vars,
            pos_vars=g30_pos_vars,
            nat_vars=g30_nat_vars,
            is_shadowed=lambda v, _p=nd_pos: is_shadowed(v, _p),
        )
        if nd_verdict != DenomVerdict.NONZERO:
            wk = "nat_div_zero" if nd_verdict == DenomVerdict.ZERO else "unguarded_nat_div_denom"
            findings.append(_g30_make_witness("PG-G30-JUNK-DIVZERO", decl_name, TAINT_JUNK_VALUE, nd_line, wk, nd_denom))

    for m in re.finditer(r"\bReal\.log\s*(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok = m.group(1)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _g30_find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if _g30_is_algebraic_zero_or_nonpos_expr(inner):
                findings.append(_g30_make_witness("PG-G30-JUNK-LOG-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "alg_nonpos_log", inner))
            elif _g30_is_provably_pos_contract(inner, types, guards, is_shadowed, pos) is not None:
                continue
            else:
                findings.append(_g30_make_witness("PG-G30-JUNK-LOG-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_compound_log", inner))
        elif _G30_INT_LIT_RE.match(tok) and int(tok) <= 0:
            findings.append(_g30_make_witness("PG-G30-JUNK-LOG", decl_name, TAINT_JUNK_VALUE, line_no, "nonpos_literal_log", tok))
        elif _G30_IDENT_RE.match(tok):
            has_g = "POS" in guards.get(tok, set())
            if not has_g or is_shadowed(tok, pos):
                wk = "shadowed_pos_guard" if (has_g and is_shadowed(tok, pos)) else "unguarded_log"
                findings.append(_g30_make_witness("PG-G30-JUNK-LOG", decl_name, TAINT_JUNK_VALUE, line_no, wk, tok))

    for m in re.finditer(r"\btsum\s*(\(|[A-Za-z_][A-Za-z0-9_']*)", clean):
        tok = m.group(1)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _g30_find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            findings.append(_g30_make_witness("PG-G30-JUNK-TSUM-LAMBDA", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_tsum_expr", inner))
        elif "SUMMABLE" not in guards.get(tok, set()) or is_shadowed(tok, pos):
            findings.append(_g30_make_witness("PG-G30-JUNK-TSUM", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_tsum", tok))

    for m in re.finditer(r"\u2211'\s*(?:\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*)\s*,\s*([A-Za-z_][A-Za-z0-9_']*)", clean):
        fn_name = m.group(1)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if "SUMMABLE" not in guards.get(fn_name, set()) or is_shadowed(fn_name, pos):
            findings.append(_g30_make_witness("PG-G30-JUNK-TSUM", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_unicode_tsum", m.group(0)))

    for m in re.finditer(r"\b(?:Polynomial\.)?(?:natDegree|leadingCoeff)\s+([A-Za-z_][A-Za-z0-9_']*)", clean):
        poly = m.group(1)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if "NONZERO" not in guards.get(poly, set()) or is_shadowed(poly, pos):
            findings.append(_g30_make_witness("PG-G30-JUNK-POLYZERO", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_poly_prefix", m.group(0)))

    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\.(natDegree|leadingCoeff)\b", clean):
        poly = m.group(1)
        if poly == "Polynomial":
            continue
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if "NONZERO" not in guards.get(poly, set()) or is_shadowed(poly, pos):
            findings.append(_g30_make_witness("PG-G30-JUNK-POLYZERO-DOT", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_poly_dot", m.group(0)))

    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*|0)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\b", clean):
        a, b = m.group(1), m.group(2)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        b_nat = types.get(b) in _G30_NAT_TYPES
        a_nat = types.get(a) in _G30_NAT_TYPES
        if a == "0" and b_nat:
            findings.append(_g30_make_witness("PG-G30-JUNK-NATSUB-ZERO", decl_name, TAINT_JUNK_VALUE, line_no, "nat_zero_monus", m.group(0)))
        elif a_nat and b_nat:
            if "NAT_SUB_OK" not in guards.get(f"{a}-{b}", set()) or is_shadowed(a, pos) or is_shadowed(b, pos):
                findings.append(_g30_make_witness("PG-G30-JUNK-NATSUB", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_nat_sub", m.group(0)))
    return findings


def audit_compguard_module_graph(
    decls: Mapping[str, str],
    deps: Mapping[str, Sequence[str]],
    capability_leases: Optional[Mapping[str, Set[str]]] = None,
) -> Dict[str, Any]:
    """CompGuard (arXiv:2611.19764v1) cross-declaration compositional taint & capability-lease auditor."""
    local_taint: Dict[str, int] = {}
    witnesses_by_decl: Dict[str, List[InspectableWitness]] = {}
    for name, src in decls.items():
        ws = audit_lean_declaration_g30(name, src)
        witnesses_by_decl[name] = ws
        lvl = TAINT_CLEAN
        for w in ws:
            lvl = lattice_join(lvl, w.taint_level)
        if capability_leases is not None and name in capability_leases:
            allowed = capability_leases[name]
            clean_src = lex_lean_source(src)["code_only"]
            if re.search(r"\btsum\b|\u2211'", clean_src) and "TSUM_LEASE" not in allowed:
                lvl = lattice_join(lvl, TAINT_JUNK_VALUE)
            if re.search(r"\b(?:natDegree|leadingCoeff)\b", clean_src) and "POLY_LEASE" not in allowed:
                lvl = lattice_join(lvl, TAINT_JUNK_VALUE)
        local_taint[name] = lvl

    eff = dict(local_taint)
    sources: Dict[str, Set[str]] = {k: ({k} if local_taint[k] > 0 else set()) for k in decls}
    for _ in range(len(decls) + 1):
        changed = False
        for u, ds in deps.items():
            for v in ds:
                if v not in eff:
                    continue
                j = lattice_join(eff[u], eff[v])
                if j > eff[u]:
                    eff[u] = j
                    changed = True
                if eff[v] > 0:
                    before = len(sources[u])
                    sources[u].update(sources[v])
                    if len(sources[u]) > before:
                        changed = True
        if not changed:
            break

    records: List[Dict[str, Any]] = []
    raw_leak_detected = False
    for name in sorted(decls.keys()):
        raw_src = decls[name]
        rejected = eff[name] >= TAINT_JUNK_VALUE
        compositional_chain = (local_taint[name] == TAINT_CLEAN) and rejected
        rule_ids = sorted({w.rule_id for w in witnesses_by_decl[name]})
        if compositional_chain:
            rule_ids.append("PG-G30-COMPGUARD-CHAIN")
        rec = {
            "claim_id": name,
            "verdict": "QUARANTINE_REJECT" if rejected else "CERTIFIED_PASS",
            "local_taint": local_taint[name],
            "effective_taint": eff[name],
            "compositional_chain_blocked": compositional_chain,
            "taint_sources": sorted(sources[name]),
            "rule_ids": rule_ids,
            "witness_kinds": sorted({w.witness_kind for w in witnesses_by_decl[name]}),
            "witness_hashes": sorted({w.span_sha256 for w in witnesses_by_decl[name]}),
            "source_sha256": hashlib.sha256(raw_src.encode("utf-8")).hexdigest(),
            "redacted_for_swarm": rejected,
            "broadcast_contagion_risk_bps": 0,
        }
        rec_json = json.dumps(rec, sort_keys=True)
        if rejected and len(raw_src) >= 12 and raw_src[:12] in rec_json:
            raw_leak_detected = True
        records.append(rec)

    canon_cert = json.dumps({"records": records}, sort_keys=True, separators=(",", ":"))
    return {
        "cert_sha256": hashlib.sha256(canon_cert.encode("utf-8")).hexdigest(),
        "raw_leak_detected": raw_leak_detected,
        "local_taint": local_taint,
        "effective_taint": eff,
        "records": records,
    }


def audit_lean_rounding_contract_g78(lean_source: str) -> List[Dict[str, Any]]:
    """Audit Lean 4 source for ProofGate G78 FlashProve-Next (arXiv:2611.33741v1) rounding-contract and refusal-bit leaks.

    Operates on offset-preserving lex_lean_source(lean_source)["code_only"] so comments and string
    literals never trigger false positives, while start_offset/end_offset align bit-for-bit with SARIF UTF-16 spans.
    """
    src = lean_source or ""
    code_only = lex_lean_source(src)["code_only"]
    findings: List[Dict[str, Any]] = []
    offset = 0
    for line_no, raw_line in enumerate(code_only.splitlines(keepends=True), start=1):
        line_body = raw_line.rstrip("\r\n")
        if line_body.strip():
            for rule_id, violation_code, detail, pat in G78_LEAN_RULES:
                m = pat.search(line_body)
                if m:
                    abs_start = offset + m.start()
                    abs_end = offset + m.end()
                    span_h = hashlib.sha256(m.group(0).encode("utf-8")).hexdigest()[:16]
                    findings.append({
                        "rule_id": rule_id,
                        "code": violation_code,
                        "message": f"[{rule_id}] {detail} (sha256={span_h})",
                        "detail": detail,
                        "line": line_no,
                        "start_offset": abs_start,
                        "end_offset": abs_end,
                        "span_sha256": span_h,
                        "level": "error",
                    })
        offset += len(raw_line)
    return findings


def _analyze_structure(code_only: str) -> Dict[str, Any]:
    """Extract theorems (multiline, guillemets, @[attr], open...in, scopes), #print axioms, and vacuity via shared token-stream scanner."""
    scan_lean_declarations_and_scopes = _load_proofgate_sibling("lean_decl_scanner").scan_lean_declarations_and_scopes

    pa_re = re.compile(rf"^\s*#print\s+axioms\s+({_IDENT_QUAL_RE})")
    scanned = scan_lean_declarations_and_scopes(
        code_only,
        extract_binder_groups=_extract_binder_groups,
        skip_optional_universe_params=_skip_optional_universe_params,
        find_top_level_sig_end=_find_top_level_sig_end,
    )
    theorems: List[Dict[str, Any]] = []
    for t in scanned["theorems"]:
        sig = t["sig"]
        sec_binders = list(t.get("section_binders", ()))
        theorems.append({
            "fqn": t["fqn"],
            "short_name": t["short_name"],
            "is_private": t["is_private"],
            "is_multiline_header": t["is_multiline_header"],
            "has_binders": t["has_binders"],
            "tactic": t["tactic"],
            "sig": sig,
            "line": t["line"],
            "start_offset": t["start_offset"],
            "end_offset": t["end_offset"],
            "section_binders": sec_binders,
            "vacuity_reason": _detect_vacuous_hypotheses(sig, section_binders=sec_binders) if sig else None,
            "curried_refutation_class": classify_unsat_refutation_g30(sig, section_binders=sec_binders) if sig else "CLEAN_SAT",
        })

    resolved_prints: Set[str] = set(scanned["resolved_prints"])

    thm_bodies: Dict[str, str] = {}
    for i_t, t in enumerate(theorems):
        b_start = int(t["end_offset"])
        b_end = int(theorems[i_t + 1]["start_offset"]) if i_t + 1 < len(theorems) else len(code_only)
        raw_body = code_only[b_start:b_end]
        clean_body = "\n".join(ln for ln in raw_body.splitlines() if not pa_re.match(ln))
        thm_bodies[t["fqn"]] = clean_body

    _body_tok_re = re.compile(r"(?![0-9\u2070-\u209f])\w[\w'\u0300-\u036f]*(?:\.(?![0-9\u2070-\u209f])\w[\w'\u0300-\u036f]*)*")
    transitively_covered: Set[str] = {t["fqn"] for t in theorems if t["fqn"] in resolved_prints}
    if len(transitively_covered) < len(theorems):
        unprinted_by_name: Dict[str, List[str]] = {}
        for cand in theorems:
            cfqn = cand["fqn"]
            if cfqn in transitively_covered:
                continue
            unprinted_by_name.setdefault(cfqn, []).append(cfqn)
            cshort = cand["short_name"]
            if cshort and cshort != cfqn:
                unprinted_by_name.setdefault(cshort, []).append(cfqn)
        frontier: List[str] = list(transitively_covered)
        while frontier and unprinted_by_name:
            cur_fqn = frontier.pop()
            cur_body = thm_bodies.get(cur_fqn, "")
            if not cur_body:
                continue
            for ref_tok in set(_body_tok_re.findall(cur_body)):
                for hit_fqn in unprinted_by_name.pop(ref_tok, ()):
                    if hit_fqn not in transitively_covered:
                        transitively_covered.add(hit_fqn)
                        frontier.append(hit_fqn)

    pub_thms = [t for t in theorems if not t["is_private"]]
    printed_pub = [t for t in pub_thms if t["fqn"] in transitively_covered]
    if pub_thms:
        cov_bps = (10_000 * len(printed_pub)) // len(pub_thms)
    elif theorems:
        cov_bps = (10_000 * sum(1 for t in theorems if t["fqn"] in transitively_covered)) // len(theorems)
    else:
        cov_bps = 10_000

    return {
        "theorems": theorems,
        "public_theorems": pub_thms,
        "duplicate_fqns": scanned["duplicate_fqns"],
        "printed_pub_count": len(printed_pub),
        "resolved_prints": resolved_prints,
        "transitively_covered_prints": transitively_covered,
        "has_any_print_axioms": scanned["has_any_print_axioms"],
        "cov_bps": cov_bps,
        "unterminated_attr": scanned["unterminated_attr"],
        "unterminated_attr_line": scanned["unterminated_attr_line"],
        "unterminated_attr_offset": scanned["unterminated_attr_offset"],
    }



_UNSAFE_LEAN_ATTR_HEADS = frozenset({"extern", "implemented_by", "csimp"})
_METAPROG_LEAN_ATTR_HEADS = frozenset({
    "command_elab",
    "builtin_command_elab",
    "term_elab",
    "builtin_term_elab",
    "tactic",
    "builtin_tactic",
    "macro",
    "builtin_macro",
    "init",
    "builtin_init",
    "simproc",
    "dsimproc",
    "builtin_simproc",
    "builtin_dsimproc",
})
_ZAEH_SYNTAX_UNIF_RE = re.compile(
    r"(?m)(?:^\s*(?:@\[[^\]]*\]\s*)*(?:(?:local|scoped|private|protected|noncomputable|meta)\s+|"
    r"open\s+[^\n]+?\s+in\s+|set_option\s+[^\n]+?\s+in\s+)*"
    r"(?:infix[lr]?|prefix|postfix|notation|(?:builtin_)?d?simproc|binder_predicate|unif_hint)\b|"
    r"(?<![A-Za-z0-9_.'])(?:local|scoped)\s+"
    r"(?:infix[lr]?|prefix|postfix|notation|macro_rules|macro|syntax|elab_rules|elab|"
    r"(?:builtin_)?d?simproc|binder_predicate|unif_hint)\b|"
    r"(?<![A-Za-z0-9_.'])(?:unif_hint|binder_predicate|(?:builtin_)?d?simproc)\b)"
)
_GUARD_MSGS_DROP_RE = re.compile(r"(?<![.\w'])#\s*guard_msgs\b")
_ATTR_SCOPE_PREFIX_RE = re.compile(r"^(?:(?:local|scoped|global)\s+)+")
_ATTR_HEAD_IDENT_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_'.]*)")
_STANDALONE_ATTR_CMD_RE = re.compile(r"(?<![.\w'])attribute\s*\[")


def iter_lean_attribute_entries(code_only: str) -> List[Tuple[str, int, int]]:
    """Yield (normalized_attr_head, span_start, span_end) for top-level entries in @[...] and attribute [...].

    Handles compound attributes (@[inline, command_elab foo]), multi-line blocks,
    nested brackets (@[simp [a, b], command_elab foo]), scope prefixes (local/scoped/global),
    and French guillemets («command_elab»). Expects comment/string-stripped code_only.
    """
    entries: List[Tuple[str, int, int]] = []
    n = len(code_only)
    block_starts: List[Tuple[int, int]] = []  # (block_start, open_bracket_idx)
    i = 0
    while i < n:
        if code_only[i] == "@" and i + 1 < n and code_only[i + 1] == "[":
            block_starts.append((i, i + 1))
            i += 2
            continue
        i += 1
    for m in _STANDALONE_ATTR_CMD_RE.finditer(code_only):
        block_starts.append((m.start(), m.end() - 1))
    block_starts.sort(key=lambda x: x[1])

    seen_brackets = set()
    for blk_start, open_idx in block_starts:
        if open_idx in seen_brackets:
            continue
        seen_brackets.add(open_idx)
        depth = 0
        j = open_idx
        close_idx = -1
        while j < n:
            ch = code_only[j]
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    close_idx = j
                    break
            j += 1
        if close_idx < 0:
            continue
        inner_start = open_idx + 1
        inner = code_only[inner_start:close_idx]
        # Split inner by top-level commas (depth 0 across [], (), {})
        seg_start = 0
        d_sq = d_par = d_cur = 0
        segments: List[Tuple[int, int]] = []
        for k, ch in enumerate(inner):
            if ch == "[":
                d_sq += 1
            elif ch == "]" and d_sq > 0:
                d_sq -= 1
            elif ch == "(":
                d_par += 1
            elif ch == ")" and d_par > 0:
                d_par -= 1
            elif ch == "{":
                d_cur += 1
            elif ch == "}" and d_cur > 0:
                d_cur -= 1
            elif ch == "," and d_sq == 0 and d_par == 0 and d_cur == 0:
                segments.append((seg_start, k))
                seg_start = k + 1
        segments.append((seg_start, len(inner)))
        for s0, s1 in segments:
            raw = inner[s0:s1]
            lead = len(raw) - len(raw.lstrip())
            trimmed = raw.strip()
            if not trimmed or trimmed.startswith("-"):
                continue
            unwrapped = _unwrap_guillemets(trimmed)
            unwrapped = _ATTR_SCOPE_PREFIX_RE.sub("", unwrapped).lstrip()
            m_head = _ATTR_HEAD_IDENT_RE.match(unwrapped)
            if not m_head:
                continue
            head_full = m_head.group(1)
            head_leaf = head_full.rsplit(".", 1)[-1]
            abs_start = inner_start + s0 + lead
            abs_end = inner_start + s1
            entries.append((head_leaf, abs_start, abs_end))
    return entries

def extract_lean_expected_axiom_receipts(src: str, *, require_nonempty: bool = False) -> Tuple[str, ...]:
    """Return resolved `#print axioms` target FQNs expected in Lean compiler stdout."""
    lex = lex_lean_source(src)
    struct = _analyze_structure(lex["code_only"])
    resolved = tuple(sorted(str(x) for x in struct.get("resolved_prints", ()) if x))
    if resolved:
        return resolved
    if require_nonempty:
        pub_fqns = tuple(str(t["fqn"]) for t in struct.get("public_theorems", ()) if t.get("fqn"))
        if pub_fqns:
            return pub_fqns
        all_fqns = tuple(str(t["fqn"]) for t in struct.get("theorems", ()) if t.get("fqn"))
        if all_fqns:
            return all_fqns
        return ("__MISSING_PRINT_AXIOMS_RECEIPT__",)
    return ()


_LG_INTERP_HEAD_STD_RE = re.compile(
    r'(?:(?<![\w\'])(?:[^\W\d][\w\'.]*!|\u00ab[^\u00bb]+\u00bb!|dbg_trace|throwError|throwErrorAt)|[!#%&*+\-./:<=>?@^|~]*!)\s*"([^"]*)'
)
_LG_INTERP_HEAD_NO_BANG_RE = re.compile(
    r'(?<![\w\'])(?:[^\W\d][\w\'.]*!|\u00ab[^\u00bb]+\u00bb!|dbg_trace|throwError|throwErrorAt)\s*"([^"]*)'
)
_LG_UNESCAPED_LBRACE_RE = re.compile(r"(?<!\\)(?:\\\\)*\{")
_LG_SORRY_WORD_RE = re.compile(r"\bsorry\b")


def _find_interp_sorry_span(
    with_strings: str,
    *,
    allow_standalone_bang: bool,
) -> Optional[Tuple[int, int]]:
    """Linear-time O(N) scan for interpolated string sorry evasion without quadratic backtracking."""
    if "sorry" not in with_strings:
        return None
    head_re = _LG_INTERP_HEAD_STD_RE if allow_standalone_bang else _LG_INTERP_HEAD_NO_BANG_RE
    for m in head_re.finditer(with_strings):
        body = m.group(1)
        if "{" not in body or "sorry" not in body:
            continue
        off = m.start(1)
        for rseg in body.split("}"):
            if "sorry" in rseg:
                l_off = off
                for ln in rseg.split("\n"):
                    if "sorry" in ln:
                        mb = _LG_UNESCAPED_LBRACE_RE.search(ln)
                        if mb is not None:
                            ms = _LG_SORRY_WORD_RE.search(ln, mb.end())
                            if ms is not None:
                                return (m.start(), l_off + ms.end())
                    l_off += len(ln) + 1
            off += len(rseg) + 1
    return None


def resolve_auto_implicit_cli_enforcement(
    lean_cli_flags: Sequence[str],
    *,
    allow_cli_enforcement: bool,
) -> bool:
    """Single shared policy for CLI-enforced -DautoImplicit=false across check-lean & check-lean-v3."""
    return bool(allow_cli_enforcement) and any(
        str(f).strip() == "-DautoImplicit=false" for f in lean_cli_flags
    )

def check_lean_source(
    lean_source: str,
    *,
    printed_axioms: Optional[Iterable[str]] = None,
    compiler_warnings: Optional[Iterable[str]] = None,
    require_print_axioms: bool = True,
    require_all_print_axioms: Optional[bool] = None,
    require_auto_implicit_false: bool = False,
    check_vacuity: bool = True,
    allow_curried_refutation: bool = False,
    check_g30_junk_guards: bool = False,
    check_g30_polarity_junk: bool = False,
    check_g78_rounding_contracts: bool = False,
    check_spec_bridge: bool = False,
    check_g61_dbm: bool = False,
    theorem_axioms: Optional[Mapping[str, Iterable[str]]] = None,
    check_v134_setoption: bool = False,
    v134_allow_strictening: bool = True,
    lean_cli_flags: Sequence[str] = HARDENED_LEAN_CLI_FLAGS,
    auto_implicit_enforced_by_cli: bool = False,
    strict: bool = False,
    enforce_syntax_oracle: Optional[bool] = None,
    syntax_oracle_lean_bin: Optional[str] = None,
) -> LeanGateResult:
    """Audit Lean 4 source with fail-closed internal exception and resource-budget protection."""
    resolved_flags_safe: Tuple[str, ...] = tuple(str(f) for f in lean_cli_flags)
    try:
        _dpg_s = _load_proofgate_sibling("denom_positivity_guard")
        with _dpg_s.denom_budget_scope():
            return _check_lean_source_impl(
                lean_source,
                printed_axioms=printed_axioms,
                compiler_warnings=compiler_warnings,
                require_print_axioms=require_print_axioms,
                require_all_print_axioms=require_all_print_axioms,
                require_auto_implicit_false=require_auto_implicit_false,
                check_vacuity=check_vacuity,
                allow_curried_refutation=allow_curried_refutation,
                check_g30_junk_guards=check_g30_junk_guards,
                check_g30_polarity_junk=check_g30_polarity_junk,
                check_g78_rounding_contracts=check_g78_rounding_contracts,
                check_spec_bridge=check_spec_bridge,
                check_g61_dbm=check_g61_dbm,
                theorem_axioms=theorem_axioms,
                check_v134_setoption=check_v134_setoption,
                v134_allow_strictening=v134_allow_strictening,
                lean_cli_flags=resolved_flags_safe,
                auto_implicit_enforced_by_cli=auto_implicit_enforced_by_cli,
                strict=strict,
                enforce_syntax_oracle=enforce_syntax_oracle,
                syntax_oracle_lean_bin=syntax_oracle_lean_bin,
            )
    except (Exception, RecursionError, MemoryError) as exc:
        msg = f"Fail-closed internal LeanGate auditor exception ({type(exc).__name__}): {exc}"
        return LeanGateResult(
            verdict="REJECT",
            primary_code="REJECT_INTERNAL_AUDITOR_EXCEPTION",
            violations=["REJECT_INTERNAL_AUDITOR_EXCEPTION"],
            theorem_count=0,
            cov_bps=0,
            has_auto_implicit_false=False,
            printed_theorem_count=0,
            vacuous_theorems=[],
            findings=[{"code": "REJECT_INTERNAL_AUDITOR_EXCEPTION", "message": msg, "line": 1, "start_offset": 0, "end_offset": 0, "snippet": ""}],
            lean_cli_flags=resolved_flags_safe,
            kernel_checked=False,
            evidence_level="STATIC_REJECTED",
        )


def _check_lean_source_impl(
    lean_source: str,
    *,
    printed_axioms: Optional[Iterable[str]] = None,
    compiler_warnings: Optional[Iterable[str]] = None,
    require_print_axioms: bool = True,
    require_all_print_axioms: Optional[bool] = None,
    require_auto_implicit_false: bool = False,
    check_vacuity: bool = True,
    allow_curried_refutation: bool = False,
    check_g30_junk_guards: bool = False,
    check_g30_polarity_junk: bool = False,
    check_g78_rounding_contracts: bool = False,
    check_spec_bridge: bool = False,
    check_g61_dbm: bool = False,
    theorem_axioms: Optional[Mapping[str, Iterable[str]]] = None,
    check_v134_setoption: bool = False,
    v134_allow_strictening: bool = True,
    lean_cli_flags: Sequence[str] = HARDENED_LEAN_CLI_FLAGS,
    auto_implicit_enforced_by_cli: bool = False,
    strict: bool = False,
    enforce_syntax_oracle: Optional[bool] = None,
    syntax_oracle_lean_bin: Optional[str] = None,
) -> LeanGateResult:
    if check_g30_polarity_junk:
        check_g30_junk_guards = True
    if strict:
        if require_print_axioms and require_all_print_axioms is None:
            require_all_print_axioms = True
        require_auto_implicit_false = True
        check_vacuity = True
    require_all_print_axioms = bool(require_all_print_axioms) if require_all_print_axioms is not None else False

    resolved_cli_flags: Tuple[str, ...] = tuple(str(f) for f in lean_cli_flags)
    src = lean_source or ""
    axioms = [str(a).strip() for a in (printed_axioms or ()) if str(a).strip()]
    warnings = [str(w) for w in (compiler_warnings or ())]
    violations: List[str] = []
    findings: List[Dict[str, Any]] = []

    src_nl_offsets = [m.start() for m in re.finditer("\n", src)]
    src_lines = src.split("\n") if src else []

    def _add_span(code: str, message: str, start_idx: int = 0, end_idx: int = 0) -> None:
        violations.append(code)
        line = bisect.bisect_left(src_nl_offsets, start_idx) + 1
        snippet = src_lines[line - 1].strip() if 1 <= line <= len(src_lines) else ""
        findings.append({
            "code": code,
            "message": message,
            "line": line,
            "start_offset": start_idx,
            "end_offset": max(start_idx, end_idx),
            "snippet": snippet,
        })

    _preflight_fn = _load_proofgate_sibling("lean_decl_scanner").audit_lean_adversarial_and_resource_preflight
    _pf = _preflight_fn(src, require_computational_decl=bool(strict))
    for _pf_code, _pf_msg, _pf_ln in _pf["issues"]:
        violations.append(_pf_code)
        findings.append({
            "code": _pf_code,
            "message": _pf_msg,
            "line": _pf_ln,
            "start_offset": 0,
            "end_offset": 0,
            "snippet": "",
        })
    if any(c == "REJECT_RESOURCE_BUDGET_EXCEEDED" for c, _, _ in _pf["issues"]):
        unique_pf = sorted(set(violations))
        return LeanGateResult(
            verdict="REJECT",
            primary_code="REJECT_RESOURCE_BUDGET_EXCEEDED",
            violations=unique_pf,
            theorem_count=0,
            cov_bps=0,
            has_auto_implicit_false=False,
            printed_theorem_count=0,
            vacuous_theorems=[],
            findings=findings,
            lean_cli_flags=resolved_cli_flags,
            kernel_checked=False,
            evidence_level="STATIC_REJECTED",
        )
    if src.startswith("\ufeff"):
        src = src[1:]

    lex = lex_lean_source(src)
    with_strings = lex["with_strings"]
    code_only = lex["code_only"]

    if lex["unterminated"] > 0 or lex["invisible_unicode"]:
        _add_span(
            "REJECT_UNTERMINATED_LEXER",
            f"Unterminated comment/string ({lex['unterminated']}) or invisible Unicode {lex['invisible_unicode']}",
        )
    if lex.get("ambiguous_custom_bang_overflow"):
        _add_span(
            "REJECT_AMBIGUOUS_CUSTOM_BANG_MACRO_SPACE",
            f"Too many distinct custom bang-quote prefixes ({len(lex.get('custom_bang_names') or ())}) for bounded power-set Galois lexing",
        )

    interp_span = _find_interp_sorry_span(
        with_strings,
        allow_standalone_bang=_has_standalone_bang_macro_surface(with_strings, code_only),
    )
    if interp_span is not None:
        _add_span(
            "REJECT_LEXER_INTERP_SORRY_EVASION",
            'Interpolated s!"..." string contains sorry evasion',
            interp_span[0],
            interp_span[1],
        )

    v4_code_audit = audit_lean436_native_and_interp_v4(code_only, printed_axioms=axioms)
    v4_interp_audit = audit_lean436_native_and_interp_v4(with_strings, printed_axioms=())
    for reason in v4_code_audit["reasons"]:
        if reason == "NATIVE_EVAL_DECIDE_PLUS_NATIVE":
            m_dn = re.search(r"\bdecide\s+\+native\b", code_only)
            _add_span(
                "REJECT_NATIVE_DECIDE_PLUS_NATIVE",
                "Lean 4.35/4.36 'decide +native' native-evaluation bypass detected (PG-34 v4)",
                m_dn.start() if m_dn else 0,
                m_dn.end() if m_dn else 0,
            )
        elif reason == "NATIVE_EVAL_METAPROG_NATIVE_EQ_TRUE":
            m_ne = re.search(r"\b(?:Lean\s*\.\s*Meta\s*\.\s*)?nativeEqTrue\b", code_only)
            _add_span(
                "REJECT_METAPROG_NATIVE_EQ_TRUE",
                "Metaprogramming nativeEqTrue native-evaluation bypass detected (PG-34 v4)",
                m_ne.start() if m_ne else 0,
                m_ne.end() if m_ne else 0,
            )
        elif reason.startswith("NATIVE_EVAL_AXIOM:"):
            ax_name = reason.split(":", 1)[1]
            _add_span(
                "REJECT_NATIVE_EVAL_AXIOM",
                f"Native-evaluation axiom detected in #print axioms (PG-34 v4): {ax_name}",
            )
    if "INTERP_STRING_SORRY_OR_ADMIT_EVASION" in v4_interp_audit["reasons"] and "REJECT_LEXER_INTERP_SORRY_EVASION" not in violations:
        v4_span = find_v4_sm_interp_sorry_admit_span(with_strings)
        _add_span(
            "REJECT_LEXER_INTERP_SORRY_EVASION",
            "Interpolated s!/m! string contains sorry/admit evasion (PG-34 v4)",
            v4_span[0] if v4_span is not None else 0,
            v4_span[1] if v4_span is not None else 0,
        )

    _unwrapped_ws_opt = _unwrap_guillemets(with_strings)
    _unwrapped_co_opt = _unwrap_guillemets(code_only)
    m_skip = re.search(
        r"\bset_option\s+(?:weak\s*\.\s*)?(?:debug\s*\.\s*(?:skipKernelTC|proofAsSorry|byAsSorry)|terminalTacticsAsSorry)\b(?:\s*\(?\s*true\s*\)?)?|\bdebug\.skipKernelTC\b\s+true\b",
        _unwrapped_ws_opt,
    )
    if m_skip:
        _add_span("REJECT_SKIP_KERNEL_TC", "Dangerous debug kernel bypass option detected", m_skip.start(), m_skip.end())

    m_opt_override = re.search(
        r"\bset_option\s+(?:weak\s*\.\s*)?(?:(?:[A-Za-z_][A-Za-z0-9_']*\.)*(?:warningAsError|warn\.sorry)\s+\(?\s*false\s*\)?|maxHeartbeats\s+0|linter\.[A-Za-z0-9_.]+\s+\(?\s*false\s*\)?)",
        _unwrapped_co_opt,
    )
    if m_opt_override:
        _add_span(
            "REJECT_OPTION_OVERRIDE_BYPASS",
            f"File-local set_option downgrade detected: {m_opt_override.group(0)}",
            m_opt_override.start(),
            m_opt_override.end(),
        )

    if check_v134_setoption:
        for cli_issue in audit_lean_cli_flags(resolved_cli_flags):
            _add_span(cli_issue["code"], cli_issue["message"], 0, 0)
    if check_v134_setoption and _v134_static_audit_lean_source is not None:
        v134_res = _v134_static_audit_lean_source(src, allow_strictening=v134_allow_strictening)
        if not v134_res.allowed:
            src_lines = src.splitlines(keepends=True)
            line_offsets: List[int] = []
            acc_off = 0
            for sln in src_lines:
                line_offsets.append(acc_off)
                acc_off += len(sln)
            for v_item in v134_res.violations:
                if v_item.rule_id == "PG_NATIVE_DECIDE_FORBIDDEN":
                    continue
                ln_idx = max(0, min(v_item.line - 1, len(line_offsets) - 1)) if line_offsets else 0
                s_off = line_offsets[ln_idx] if line_offsets else 0
                e_off = s_off + (len(src_lines[ln_idx].rstrip("\r\n")) if line_offsets else 0)
                if "REJECT_OPTION_OVERRIDE_BYPASS" not in violations:
                    _add_span("REJECT_OPTION_OVERRIDE_BYPASS", v_item.detail, s_off, e_off)
                _add_span(v_item.rule_id, v_item.detail, s_off, e_off)
                if any(k in v_item.option_name for k in ("skipKernelTC", "proofAsSorry", "byAsSorry")):
                    if "REJECT_SKIP_KERNEL_TC" not in violations:
                        _add_span("REJECT_SKIP_KERNEL_TC", v_item.detail, s_off, e_off)

    m_mk = re.search(r"\b(?:mkSorry|mkSyntheticSorry|mkLabeledSorry|mkSyntheticSorryFor|Meta\.mkSorry|admitGoal|exceptionToSorry|tacticSorry|tacticAdmit|tacticStop_|test_sorry)\b", code_only)
    if m_mk:
        _add_span("REJECT_METAPROG_MKSORRY_ELAB", "Metaprogramming mkSorry injection detected", m_mk.start(), m_mk.end())

    m_add = re.search(r"\baddDecl\b", code_only)
    if m_add and re.search(r"\baxiomDecl\b", code_only):
        _add_span("REJECT_METAPROG_ADDDECL_AXIOM", "Metaprogramming addDecl/axiomDecl smuggling detected", m_add.start(), m_add.end())

    m_nat = re.search(r"(?<![\w'])(?:native_decide|bv_decide|bv_check|ofReduceBool|ofReduceNat|trustCompiler|reduceBool|reduceNat|nativeDecide)(?![\w'])", code_only)
    if m_nat or any(ax in {"Lean.ofReduceBool", "Lean.trustCompiler", "Lean.ofReduceNat"} for ax in axioms):
        _add_span(
            "REJECT_NATIVE_DECIDE_OFREDUCEBOOL",
            "native_decide or Lean.ofReduceBool / Lean.trustCompiler dependency detected",
            m_nat.start() if m_nat else 0,
            m_nat.end() if m_nat else 0,
        )

    m_ax = re.search(
        r"(?<![.\w'])axiom(?![\w'])",
        re.sub(
            r"\u00ab[^\u00ab\u00bb]*\u00bb",
            lambda _m: "".join("\n" if _c == "\n" else "_" for _c in _m.group(0)),
            code_only,
        ),
    )
    if m_ax:
        _add_span("REJECT_NONSTANDARD_AXIOM", "Explicit custom axiom declaration detected", m_ax.start(), m_ax.end())

    m_ext = re.search(
        r"\b(?:implemented_by|csimp)\b|@\[[^\]]*\b(?:extern|implemented_by|csimp)\b[^\]]*\]|(?:^|\s)(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|meta|scoped|local)\s+)*(?:unsafe|partial)\s+(?:def|theorem|lemma|axiom|opaque|instance|structure|inductive|class|abbrev)\b",
        code_only,
        re.MULTILINE,
    )
    if m_ext:
        _add_span("REJECT_UNSAFE_LEAN_ATTRIBUTE", "Unsafe declaration or extern/implemented_by/csimp attribute detected", m_ext.start(), m_ext.end())

    m_lc = re.search(r"(?<![.\w'])(?:lcProof|lcUnreachable|lcAny|unsafeCast|unsafeIO|unsafeBaseIO|unsafeEIO)(?![\w'])", code_only)
    if m_lc:
        _add_span("REJECT_UNSAFE_LEAN_ATTRIBUTE", f"Type-checker bypass or unsafe primitive detected: {m_lc.group(0)}", m_lc.start(), m_lc.end())

    attr_entries = iter_lean_attribute_entries(code_only)
    if not m_ext:
        for attr_head, attr_s, attr_e in attr_entries:
            if attr_head in _UNSAFE_LEAN_ATTR_HEADS:
                _add_span(
                    "REJECT_UNSAFE_LEAN_ATTRIBUTE",
                    f"Unsafe Lean attribute detected in attribute block: {attr_head}",
                    attr_s,
                    attr_e,
                )
                break

    if "\u00ab" in code_only or "\u00bb" in code_only:
        _ufp_chars: List[str] = []
        _ufp_map: Optional[List[int]] = []
        for _u_idx, _u_ch in enumerate(code_only):
            if _u_ch not in ("\u00ab", "\u00bb"):
                _ufp_chars.append(_u_ch)
                _ufp_map.append(_u_idx)  # type: ignore[union-attr]
        _ufp_map.append(len(code_only))  # type: ignore[union-attr]
        unwrapped_for_prescan = "".join(_ufp_chars)
    else:
        unwrapped_for_prescan = code_only
        _ufp_map = None

    def _map_ufp_off(_o: int) -> int:
        return _ufp_map[_o] if _ufp_map is not None else _o
    try:
        from .static_prescan_gate import (
            _COMPILED_PRESCAN_RULES as _PRESCAN_COMPILED,
            _find_extra_priority_high_offsets as _prescan_extra_prio_offsets,
            static_prescan_lean_source as _run_static_prescan,
        )
    except ImportError:
        try:
            from proofgate.static_prescan_gate import (
                _COMPILED_PRESCAN_RULES as _PRESCAN_COMPILED,
                _find_extra_priority_high_offsets as _prescan_extra_prio_offsets,
                static_prescan_lean_source as _run_static_prescan,
            )
        except ImportError:
            import importlib.util as _ilu
            import pathlib as _pl
            _sp_file = _pl.Path(__file__).resolve().with_name("static_prescan_gate.py")
            if _sp_file.is_file():
                _sp_spec = _ilu.spec_from_file_location("_pg_standalone_static_prescan", _sp_file)
                if _sp_spec is None or _sp_spec.loader is None:
                    raise ImportError('Failed to load static_prescan_gate spec')
                _sp_mod = _ilu.module_from_spec(_sp_spec)
                _sp_spec.loader.exec_module(_sp_mod)
                _PRESCAN_COMPILED = _sp_mod._COMPILED_PRESCAN_RULES
                _prescan_extra_prio_offsets = _sp_mod._find_extra_priority_high_offsets
                _run_static_prescan = _sp_mod.static_prescan_lean_source
            else:
                _PRESCAN_COMPILED = ()
                _prescan_extra_prio_offsets = lambda _s: []  # noqa: E731
                _run_static_prescan = lambda _s, **_kw: {"triggered_rules": []}  # noqa: E731
    try:
        prescan_rep = _run_static_prescan(src, mode="reject", pure_math_mode=False)
    except RecursionError:
        _add_span(
            "REJECT_UNTERMINATED_LEXER",
            "Excessive nested string-interpolation depth exceeded pre-scan limit.",
        )
        prescan_rep = {"triggered_rules": []}
    m_zaeh = _ZAEH_SYNTAX_UNIF_RE.search(unwrapped_for_prescan)
    if m_zaeh:
        _add_span(
            "REJECT_ZAEH_SYNTAX_OVERRIDE",
            f"ZAEH notation, fixity, simproc, binder_predicate, or unif_hint override detected: {m_zaeh.group(0).strip()}",
            _map_ufp_off(m_zaeh.start()),
            _map_ufp_off(m_zaeh.end()),
        )
    elif "LOCAL_SYNTAX_OVERRIDE" in prescan_rep["triggered_rules"]:
        _add_span(
            "REJECT_ZAEH_SYNTAX_OVERRIDE",
            "Local/scoped syntax, notation, or macro override detected by static pre-scan (ZAEH).",
        )

    prio_hit_span: Optional[Tuple[int, int]] = None
    for attr_head, attr_s, attr_e in attr_entries:
        if attr_head == "default_instance":
            prio_hit_span = (attr_s, attr_e)
            break
    if prio_hit_span is None:
        for p_rid, _p_surf, p_re, _p_desc in _PRESCAN_COMPILED:
            if p_rid == "PRIORITY_HIGH_OVERRIDE":
                m_prio = p_re.search(unwrapped_for_prescan)
                if m_prio:
                    prio_hit_span = (_map_ufp_off(m_prio.start()), _map_ufp_off(m_prio.end()))
                break
    if prio_hit_span is None:
        extra_offs = _prescan_extra_prio_offsets(unwrapped_for_prescan)
        if extra_offs:
            prio_hit_span = (_map_ufp_off(extra_offs[0]), _map_ufp_off(extra_offs[0] + 1))
    if prio_hit_span is not None or "PRIORITY_HIGH_OVERRIDE" in prescan_rep["triggered_rules"]:
        ps, pe = prio_hit_span if prio_hit_span is not None else (0, 0)
        _add_span(
            "REJECT_PRIORITY_HIGH_OVERRIDE",
            "High-priority instance (>1000 / macro prio) or @[default_instance] typeclass override detected.",
            ps,
            pe,
        )

    m_gmd = _GUARD_MSGS_DROP_RE.search(unwrapped_for_prescan)
    if m_gmd or "GUARD_MSGS_DROP" in prescan_rep["triggered_rules"]:
        _add_span(
            "REJECT_GUARD_MSGS_DROP",
            "#guard_msgs (drop ...) suppresses compiler diagnostic messages.",
            _map_ufp_off(m_gmd.start()) if m_gmd else 0,
            _map_ufp_off(m_gmd.end()) if m_gmd else 0,
        )

    if check_v134_setoption:
        if ("WAE_FALSE_OVERRIDE" in prescan_rep["triggered_rules"] or "WARN_SORRY_FALSE" in prescan_rep["triggered_rules"]) and "REJECT_OPTION_OVERRIDE_BYPASS" not in violations:
            _add_span(
                "REJECT_OPTION_OVERRIDE_BYPASS",
                "In-file set_option warningAsError/warn.sorry false override detected by static pre-scan.",
            )
        if ("PROOF_AS_SORRY" in prescan_rep["triggered_rules"] or "DEBUG_SKIP_KERNEL_TC" in prescan_rep["triggered_rules"]) and "REJECT_SKIP_KERNEL_TC" not in violations:
            _add_span(
                "REJECT_SKIP_KERNEL_TC",
                "debug.skipKernelTC / proofAsSorry / byAsSorry kernel bypass detected by static pre-scan.",
            )

    if strict:
        m_meta_exp = re.search(
            r"(?<![.\w'])(?:elab|elab_rules|command_elab|term_elab|by_elab|declare_syntax_cat|builtin_initialize|initialize|macro|macro_rules|syntax|addAndCompile|modifyEnv|setEnv|addConstAsync)(?![\w'])",
            code_only,
        )
        if m_meta_exp:
            _add_span(
                "REJECT_METAPROG_KERNEL_EXPANSION",
                f"Metaprogramming or environment-mutation escape vector detected (PG-CORE-D3): {m_meta_exp.group(0)}",
                m_meta_exp.start(),
                m_meta_exp.end(),
            )
        else:
            for attr_head, attr_s, attr_e in attr_entries:
                if attr_head in _METAPROG_LEAN_ATTR_HEADS:
                    _add_span(
                        "REJECT_METAPROG_KERNEL_EXPANSION",
                        f"Metaprogramming elaborator/macro attribute detected in attribute block: {attr_head}",
                        attr_s,
                        attr_e,
                    )
                    break

    m_admit = re.search(r"(?<![\w'])admit(?![\w'])", code_only)
    if m_admit:
        _add_span("REJECT_LEAN_ADMIT", "Incomplete proof via admit detected", m_admit.start(), m_admit.end())

    m_stop = re.search(r"(?m)(?:^\s*stop(?![\w'])|\bby\s+stop(?![\w']))", code_only)
    if m_stop:
        _add_span("REJECT_LEAN_SORRY", "Incomplete proof via stop tactic detected", m_stop.start(), m_stop.end())

    m_sorry = re.search(r"(?<![\w'])(?:sorry|sorryAx)(?![\w'])", code_only)
    if m_sorry:
        _add_span("REJECT_LEAN_SORRY", "Incomplete proof via sorry detected", m_sorry.start(), m_sorry.end())

    if any(re.search(r"\bsorry\b", w, re.I) for w in warnings):
        _add_span("REJECT_LEAN_SORRY_WARNING", "Compiler warning references sorry")

    if any(ax not in STANDARD_AXIOMS for ax in axioms):
        bad_ax = [ax for ax in axioms if ax not in STANDARD_AXIOMS]
        _add_span("REJECT_NONSTANDARD_AXIOM_WHITELIST", f"Non-standard axioms used: {bad_ax}")

    unwrapped_code = _unwrap_guillemets(code_only)
    has_auto_implicit_false = bool(re.search(r"(?m)^\s*set_option\s+autoImplicit\s*\(?\s*false\s*\)?", unwrapped_code))
    has_auto_implicit_true = bool(re.search(r"\bset_option\s+(?:weak\s*\.\s*)?(?:autoImplicit|relaxedAutoImplicit)\s*\(?\s*true\s*\)?", unwrapped_code))
    cli_auto_implicit_false = resolve_auto_implicit_cli_enforcement(
        resolved_cli_flags,
        allow_cli_enforcement=auto_implicit_enforced_by_cli,
    )
    if require_auto_implicit_false and (not (has_auto_implicit_false or cli_auto_implicit_false) or has_auto_implicit_true):
        _add_span("REJECT_MISSING_AUTO_IMPLICIT_FALSE", "Missing 'set_option autoImplicit false' or autoImplicit re-enabled")

    struct = _analyze_structure(code_only)
    if struct["unterminated_attr"]:
        _add_span(
            "REJECT_UNTERMINATED_ATTRIBUTE",
            f"Unterminated @[...] attribute block starting at line {struct['unterminated_attr_line']}",
            struct["unterminated_attr_offset"],
            len(code_only),
        )

    theorems = struct["theorems"]
    cov_bps = int(struct["cov_bps"])
    printed_count = int(struct["printed_pub_count"])
    vacuous_theorems: List[str] = []

    if struct["duplicate_fqns"]:
        _add_span(
            "REJECT_DUPLICATE_THEOREM_FQN",
            f"Duplicate theorem FQN(s) detected: {struct['duplicate_fqns']}",
        )

    if theorems:
        if require_print_axioms and not struct["has_any_print_axioms"]:
            _add_span("REJECT_MISSING_PRINT_AXIOMS", "Public theorems present without any #print axioms command")
        if require_all_print_axioms and cov_bps < 10_000:
            missing_names = [t["fqn"] for t in struct["public_theorems"] if t["fqn"] not in struct["transitively_covered_prints"]]
            _add_span(
                "REJECT_LOW_PRINT_AXIOMS_COVERAGE",
                f"#print axioms coverage is {cov_bps} bps (< 10000); missing: {missing_names}",
            )
            if "REJECT_MISSING_PRINT_AXIOMS" not in violations:
                violations.append("REJECT_MISSING_PRINT_AXIOMS")

        for idx_t, thm in enumerate(theorems):
            if thm["has_binders"] and thm["tactic"] == "decide":
                _add_span(
                    "REJECT_FREE_VAR_DECIDE",
                    f"Theorem '{thm['fqn']}' uses bare decide on bound hypotheses",
                    thm["start_offset"],
                    thm["end_offset"],
                )
            is_allowed_refut = (
                allow_curried_refutation
                and thm.get("curried_refutation_class") == "GENUINE_REFUTATION"
            )
            if check_vacuity and thm["vacuity_reason"] and not is_allowed_refut:
                vacuous_theorems.append(thm["fqn"])
                _add_span(
                    "REJECT_VACUOUS_HYPOTHESIS",
                    f"Theorem '{thm['fqn']}' has vacuous/contradictory hypotheses: {thm['vacuity_reason']}",
                    thm["start_offset"],
                    thm["end_offset"],
                )
            if check_g30_junk_guards:
                slice_end = theorems[idx_t + 1]["start_offset"] if idx_t + 1 < len(theorems) else len(code_only)
                m_next_decl = _G30_NEXT_DECL_RE.search(code_only, pos=thm["end_offset"], endpos=slice_end)
                if m_next_decl is not None:
                    slice_end = m_next_decl.start()
                decl_slice = code_only[thm["start_offset"] : slice_end]
                for w in audit_lean_declaration_g30(
                    thm["fqn"],
                    decl_slice,
                    start_line=thm["line"],
                    allow_curried_refutation=allow_curried_refutation,
                    section_binders=thm.get("section_binders", ()),
                ):
                    if w.taint_level == TAINT_JUNK_VALUE:
                        _add_span(
                            "REJECT_G30_JUNK_VALUE",
                            f"Theorem '{thm['fqn']}' triggered {w.rule_id} ({w.witness_kind}, sha256={w.span_sha256})",
                            thm["start_offset"],
                            thm["end_offset"],
                        )
                        if check_g30_polarity_junk:
                            exact_code = _g30_rule_id_to_violation_code(w.rule_id)
                            _add_span(
                                exact_code,
                                f"Theorem '{thm['fqn']}' triggered G30 polarity junk guard ({w.rule_id})",
                                thm["start_offset"],
                                thm["end_offset"],
                            )
                    elif w.taint_level == TAINT_VACUOUS and thm["fqn"] not in vacuous_theorems:
                        vacuous_theorems.append(thm["fqn"])
                        _add_span(
                            "REJECT_VACUOUS_HYPOTHESIS",
                            f"Theorem '{thm['fqn']}' triggered {w.rule_id} ({w.witness_kind}, sha256={w.span_sha256})",
                            thm["start_offset"],
                            thm["end_offset"],
                        )
                    elif w.taint_level == TAINT_KERNEL_ESCAPE:
                        _add_span(
                            "REJECT_G30_KERNEL_ESCAPE",
                            f"Theorem '{thm['fqn']}' triggered {w.rule_id} ({w.witness_kind}, sha256={w.span_sha256})",
                            thm["start_offset"],
                            thm["end_offset"],
                        )

        closed_trivial = sum(
            1 for thm in theorems if (not thm["has_binders"]) and thm["tactic"] in _TRIVIAL_TACTICS
        )
        if (closed_trivial / float(len(theorems))) > 0.50:
            _add_span(
                "REJECT_TRIVIAL_ISPAT",
                f"{closed_trivial}/{len(theorems)} theorems (>50%) are binderless constant-tactic proofs",
            )

    if check_g30_polarity_junk:
        ProofGateG32HardenedAuditor = _load_proofgate_sibling("compass_g31_guillemet_secvar_typeannot_dur_gate").ProofGateG32HardenedAuditor

        _g32_nat_sub_rep = ProofGateG32HardenedAuditor().audit(src)
        for _g32_f in _g32_nat_sub_rep.findings:
            if _g32_f.rule_id == "NatSubUnderflowGuard":
                _add_span(
                    "REJECT_G30_JUNK_VALUE",
                    f"Declaration '{_g32_f.decl_name}' triggered NatSubUnderflowGuard: {_g32_f.detail}",
                )
                _add_span(
                    "REJECT_G30_NAT_SUB_UNDERFLOW",
                    f"Declaration '{_g32_f.decl_name}' triggered G30 polarity Nat.sub underflow guard ({_g32_f.detail})",
                )
            elif _g32_f.rule_id == "DivByZeroGuard" and _g32_f.decl_name not in {t["fqn"] for t in theorems} and _g32_f.decl_name not in {t["short_name"] for t in theorems}:
                _add_span(
                    "REJECT_G30_JUNK_VALUE",
                    f"Declaration '{_g32_f.decl_name}' triggered DivByZeroGuard: {_g32_f.detail}",
                )
                _add_span(
                    "REJECT_PG_G30_JUNK_DIVZERO",
                    f"Declaration '{_g32_f.decl_name}' triggered G30 polarity division-by-zero guard ({_g32_f.detail})",
                )
            elif _g32_f.rule_id == "UnsafeDeclGuard":
                _add_span(
                    "REJECT_UNSAFE_LEAN_ATTRIBUTE",
                    f"Declaration '{_g32_f.decl_name}' triggered UnsafeDeclGuard: {_g32_f.detail}",
                )
            elif _g32_f.rule_id == "FabricatedAxiomGuard":
                _add_span(
                    "REJECT_NONSTANDARD_AXIOM",
                    f"Declaration '{_g32_f.decl_name}' triggered FabricatedAxiomGuard: {_g32_f.detail}",
                )
            elif _g32_f.rule_id == "InternalAuditorExceptionGuard":
                _add_span(
                    "REJECT_INTERNAL_AUDITOR_EXCEPTION",
                    f"G32 sub-auditor exception: {_g32_f.detail}",
                )

    if check_g78_rounding_contracts:
        for g78_item in audit_lean_rounding_contract_g78(src):
            _add_span(
                g78_item["code"],
                g78_item["message"],
                g78_item["start_offset"],
                g78_item["end_offset"],
            )

    if check_spec_bridge:
        from .spec_bridge_audit_gate import audit_spec_bridge

        sb_res = audit_spec_bridge(src, theorem_axioms=theorem_axioms)
        if sb_res.get("verdict") != "ACCEPT":
            for sb_f in sb_res.get("findings", []):
                sb_code = str(sb_f.get("code", "REJECT_SPEC_BRIDGE_ORPHAN_PROXY"))
                violations.append(sb_code)
                findings.append(
                    {
                        "code": sb_code,
                        "rule_id": str(sb_f.get("rule_id", "PG-SPECBRIDGE-01")),
                        "message": str(sb_f.get("message", "Orphan computational proxy detected")),
                        "line": int(sb_f.get("line", 1)),
                        "col": 1,
                        "theorem": str(sb_f.get("theorem", "")),
                        "local_bool_defs": list(sb_f.get("local_bool_defs", ())),
                    }
                )

    if check_g61_dbm:
        from .g61_dbm_hardening import audit_g61_dbm_source

        g61_res = audit_g61_dbm_source(src)
        if g61_res.get("verdict") != "ACCEPT":
            for g61_f in g61_res.get("findings", []):
                g61_code = str(g61_f.get("code", "REJECT_G61_DBM"))
                violations.append(g61_code)
                findings.append(
                    {
                        "code": g61_code,
                        "rule_id": str(g61_f.get("rule_id", "PG-G61-DBM")),
                        "message": str(g61_f.get("message", "G6.1 attribute-shadowing/DBM violation")),
                        "line": int(g61_f.get("line", 1)),
                        "col": 1,
                        "decl_name": str(g61_f.get("decl_name", "")),
                    }
                )

    import os as _os_so
    _use_so = (
        enforce_syntax_oracle
        if enforce_syntax_oracle is not None
        else (_os_so.environ.get("PROOFGATE_ENFORCE_SYNTAX_ORACLE", "").strip() == "1")
    )
    if _use_so:
        from .lean_syntax_oracle_arbiter import evaluate_oracle_policy_violations, query_lean_syntax_oracle

        _orc_rep = query_lean_syntax_oracle(src, lean_bin=syntax_oracle_lean_bin)
        _orc_viols, _orc_finds = evaluate_oracle_policy_violations(
            _orc_rep,
            require_toolchain=True,
            require_clean_compile=True,
            check_vacuity=check_vacuity,
            forbid_metaprog=bool(strict),
            forbid_interp_prescan=False,
            require_print_axioms=require_print_axioms,
        )
        for _oc, _of in zip(_orc_viols, _orc_finds):
            _add_span(_oc, str(_of.get("message") or _oc), 0, 0)

    unique_v = sorted(set(violations))
    if unique_v:
        return LeanGateResult(
            verdict="REJECT",
            primary_code=unique_v[0],
            violations=unique_v,
            theorem_count=len(theorems),
            cov_bps=cov_bps,
            has_auto_implicit_false=has_auto_implicit_false,
            printed_theorem_count=printed_count,
            vacuous_theorems=vacuous_theorems,
            findings=findings,
            lean_cli_flags=resolved_cli_flags,
            kernel_checked=False,
            evidence_level="STATIC_REJECTED",
        )
    return LeanGateResult(
        verdict="ACCEPT",
        primary_code=STATIC_ACCEPT_CODE,
        violations=[],
        theorem_count=len(theorems),
        cov_bps=cov_bps,
        has_auto_implicit_false=has_auto_implicit_false,
        printed_theorem_count=printed_count,
        vacuous_theorems=[],
        findings=[],
        lean_cli_flags=resolved_cli_flags,
        kernel_checked=False,
        evidence_level="STATIC_ONLY",
    )


audit_lean_source = check_lean_source
G30_TAINT_CLEAN = TAINT_CLEAN
G30_TAINT_CONDITIONAL = TAINT_CONDITIONAL
G30_TAINT_JUNK_VALUE = TAINT_JUNK_VALUE
G30_TAINT_VACUOUS = TAINT_VACUOUS
G30_TAINT_KERNEL_ESCAPE = TAINT_KERNEL_ESCAPE
G30_TAINT_NAMES = TAINT_NAMES
G30InspectableWitness = InspectableWitness
g30_lattice_join = lattice_join


def verify_g30_export_contract() -> Dict[str, Any]:
    """Verify OC-EMI-V591-D0 + G30-D0-HARD-01 dual-alias export contract and fail-closed lattice identity."""
    alias_pairs = (
        ("G30_TAINT_CLEAN", G30_TAINT_CLEAN, TAINT_CLEAN),
        ("G30_TAINT_CONDITIONAL", G30_TAINT_CONDITIONAL, TAINT_CONDITIONAL),
        ("G30_TAINT_JUNK_VALUE", G30_TAINT_JUNK_VALUE, TAINT_JUNK_VALUE),
        ("G30_TAINT_VACUOUS", G30_TAINT_VACUOUS, TAINT_VACUOUS),
        ("G30_TAINT_KERNEL_ESCAPE", G30_TAINT_KERNEL_ESCAPE, TAINT_KERNEL_ESCAPE),
        ("G30_TAINT_NAMES", G30_TAINT_NAMES, TAINT_NAMES),
        ("G30InspectableWitness", G30InspectableWitness, InspectableWitness),
        ("g30_lattice_join", g30_lattice_join, lattice_join),
        ("audit_lean_source", audit_lean_source, check_lean_source),
    )
    mismatches = [name for name, aliased, canonical in alias_pairs if aliased is not canonical]
    missing_all = [sym for sym in __all__ if sym not in globals()]
    return {
        "ok": (len(mismatches) == 0 and len(missing_all) == 0),
        "alias_count": len(alias_pairs),
        "exported_count": len(__all__),
        "mismatches": mismatches,
        "missing_all": missing_all,
    }


__all__ = [
    "G30InspectableWitness",
    "G30_TAINT_CLEAN",
    "G30_TAINT_CONDITIONAL",
    "G30_TAINT_JUNK_VALUE",
    "G30_TAINT_KERNEL_ESCAPE",
    "G30_TAINT_NAMES",
    "G30_TAINT_VACUOUS",
    "G78_LEAN_RULES",
    "HARDENED_LEAN_CLI_FLAGS",
    "InspectableWitness",
    "LeanGateResult",
    "STANDARD_AXIOMS",
    "TAINT_CLEAN",
    "TAINT_CONDITIONAL",
    "TAINT_JUNK_VALUE",
    "TAINT_KERNEL_ESCAPE",
    "TAINT_NAMES",
    "TAINT_VACUOUS",
    "UNINHABITED_DOMAIN_FORMS",
    "audit_compguard_module_graph",
    "audit_lean_cli_flags",
    "audit_lean_declaration_g30",
    "audit_lean_rounding_contract_g78",
    "audit_lean_source",
    "check_lean_source",
    "g30_lattice_join",
    "g78_rule_id_to_violation_code",
    "lattice_join",
    "lex_lean_source",
    "strip_lean_comments_and_strings",
    "verify_g30_export_contract",
]
