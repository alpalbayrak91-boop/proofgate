# SPDX-License-Identifier: MIT
"""Hardened v2.1 policy-parameterized strict Lean 4.36.0 .olean auditor for ProofGate.

Closes K1-K4 from TRT-7125C0D9 (BLG-8E5B3CEE / worker-r ad19cbba6318c283) AND
two additional live-reproduced v2 bypasses (K5-K6):
- K1: Spec-implementation parity for ``partial def`` (``reject_partial``, Lean
  ``info.isPartial`` / ``v.safety == .partial`` -> ``PARTIAL_DECL``).
- K2: Transitive non-trusted imported module scanning for ``unsafe``, ``partial``,
  ``@[implemented_by]``, ``@[extern]``, ``initialize``, and ``builtin_initialize``
  (``check_transitive_imports`` + configurable ``trusted_module_prefixes``).
- K3: Explicit ``builtin_initialize`` detection via ``isIOUnitBuiltinInitFn`` and
  ``getBuiltinInitFnNameFor?`` (``reject_builtin_initialize`` ->
  ``BUILTIN_INITIALIZE_DECL`` / ``REJECT_BUILTIN_INITIALIZE_DECLARATION``).
- K4: Percent-escaping protocol hardening (``pgEscapeField`` escaping ``%``, ``|``,
  ``\n``, ``\r``) for French guillemet identifiers ``\u00ab...\u00bb`` paired with strict
  4-field fail-closed decoding and contradictory-sentinel rejection.
- K5: Transitive imported ``AXIOM_DECL`` closure (``reject_transitive_axioms``):
  untrusted imported modules declaring ``axiom`` constants are rejected even if
  the target module does not reference the axiom directly.
- K6: Trusted-prefix ``.olean`` origin verification (``verify_trusted_prefix_origin``):
  modules whose root name matches ``trusted_module_prefixes`` (e.g. ``Mathlib.Evil``)
  are exempted ONLY if ``findOLean`` resolves under ``findSysroot`` or an explicitly
  allowlisted ``trusted_olean_roots`` directory; otherwise flagged as
  ``SPOOFED_TRUSTED_PREFIX`` and fully audited.

Zero external dependencies (Python stdlib only), zero ast.Assert, zero ASCII-36.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
import re
import os
import pathlib
import hashlib
import secrets
import shutil
import subprocess
import time
import ctypes
import signal
import sys
import threading
import math
import tempfile
from typing import Any, Dict, List, Optional, Tuple

POLICY_VERSION: str = "2.5.0-v165-bm289-hardened"

ALLOWED_STANDARD_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

CHOICE_FREE_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Quot.sound",
})

ZERO_AXIOMS: frozenset[str] = frozenset()

DEFAULT_TRUSTED_MODULE_PREFIXES: frozenset[str] = frozenset({
    "Init",
    "Std",
    "Lean",
    "Batteries",
    "Mathlib",
})

KERNEL_TRUST_AXIOMS: frozenset[str] = frozenset({
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "Lean.ofReduceNat",
})

_NATIVE_DECIDE_MARKERS: Tuple[str, ...] = (
    "._native.native_decide.",
    "._native.decide.",
)

_LEAN_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
_NONCE_RE = re.compile(r"[A-Za-z0-9_-]{16,128}")

_ALLOWED_PERCENT_ESCAPES: Dict[str, str] = {
    "25": "%",
    "7C": "|",
    "0A": "\n",
    "0D": "\r",
}

STRICT_OLEAN_AUDIT_LIB_V2_SRC: str = """
import Lean.Environment
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.InitAttr

open Lean

def pgEscapeField (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '%' then acc ++ "%25"
    else if c == '|' then acc ++ "%7C"
    else if c == '\n' then acc ++ "%0A"
    else if c == '\r' then acc ++ "%0D"
    else acc.push c) ""

def pgRootName : Name -> Name
  | .str .anonymous s => .str .anonymous s
  | .str p _ => pgRootName p
  | .num p _ => pgRootName p
  | .anonymous => .anonymous

def pgHasTraversalSegment (s : String) : Bool :=
  (s.splitOn "/").any (fun seg => seg == "..") || s.any (fun c => c == Char.ofNat 92)

def pgHasPathPrefix (pathStr : String) (rootStr : String) : Bool :=
  if rootStr.isEmpty || (rootStr.splitOn "/").all (fun s => s.isEmpty) || pgHasTraversalSegment pathStr || pgHasTraversalSegment rootStr then false
  else
    let normRoot := if rootStr.endsWith "/" then rootStr else rootStr ++ "/"
    pathStr.startsWith normRoot

def pgIsTrustedOrigin (oleanPathStr : String) (sysrootStr : String) (extraRoots : List String) : Bool :=
  pgHasPathPrefix oleanPathStr sysrootStr || extraRoots.any (fun r => pgHasPathPrefix oleanPathStr r)

def pgResolveRealPathStr (p : String) : IO (Option String) := do
  try
    let rp <- IO.FS.realPath (System.FilePath.mk p)
    return some (toString rp)
  catch _ =>
    return none

def pgEmitViolation (kind : String) (decl : Name) (detail : String) : IO Unit :=
  IO.println s!"PG_POLICY_VIOLATION|{pgEscapeField kind}|{pgEscapeField (toString decl)}|{pgEscapeField detail}"

partial def pgCollectAxioms (env : Environment) (roots : Array Name) : Array Name :=
  Id.run do
    let mut visited : NameSet := {}
    let mut axioms : Array Name := #[]
    let mut stack : Array Name := roots
    while !stack.isEmpty do
      let c := stack.back!
      stack := stack.pop
      if visited.contains c then continue
      visited := visited.insert c
      if let some info := env.find? c then
        match info with
        | .axiomInfo _ => axioms := axioms.push c
        | .defnInfo v =>
          for dep in v.type.getUsedConstants do if !visited.contains dep then stack := stack.push dep
          for dep in v.value.getUsedConstants do if !visited.contains dep then stack := stack.push dep
        | .thmInfo v =>
          for dep in v.type.getUsedConstants do if !visited.contains dep then stack := stack.push dep
          for dep in v.value.getUsedConstants do if !visited.contains dep then stack := stack.push dep
        | .opaqueInfo v =>
          for dep in v.type.getUsedConstants do if !visited.contains dep then stack := stack.push dep
          for dep in v.value.getUsedConstants do if !visited.contains dep then stack := stack.push dep
        | .inductInfo v =>
          for dep in v.type.getUsedConstants do if !visited.contains dep then stack := stack.push dep
          for ctor in v.ctors do if !visited.contains ctor then stack := stack.push ctor
          for ind in v.all do if !visited.contains ind then stack := stack.push ind
        | .ctorInfo v =>
          for dep in v.type.getUsedConstants do if !visited.contains dep then stack := stack.push dep
          if !visited.contains v.induct then stack := stack.push v.induct
        | .recInfo v =>
          for dep in v.type.getUsedConstants do if !visited.contains dep then stack := stack.push dep
          for r in v.rules do
            for dep in r.rhs.getUsedConstants do if !visited.contains dep then stack := stack.push dep
        | _ =>
          for dep in info.type.getUsedConstants do if !visited.contains dep then stack := stack.push dep
    return axioms

def pgAuditSafetyAttrs
    (env : Environment)
    (cName : Name)
    (detailPrefix : String)
    (rejectUnsafe : Bool)
    (rejectPartial : Bool)
    (rejectImplementedBy : Bool)
    (rejectExtern : Bool)
    (rejectInitialize : Bool)
    (rejectBuiltinInitialize : Bool) : IO Bool := do
  let mut bad := false
  if let some info := env.find? cName then
    match info with
    | ConstantInfo.axiomInfo v =>
      if rejectUnsafe && v.isUnsafe then
        pgEmitViolation "UNSAFE_DECL" cName (detailPrefix ++ "unsafe_axiom")
        bad := true
    | ConstantInfo.defnInfo v =>
      if rejectUnsafe && v.safety == .unsafe then
        pgEmitViolation "UNSAFE_DECL" cName (detailPrefix ++ "unsafe_defn")
        bad := true
      if rejectPartial && (v.safety == .partial || info.isPartial) then
        pgEmitViolation "PARTIAL_DECL" cName (detailPrefix ++ "partial_defn")
        bad := true
    | other =>
      if rejectUnsafe && other.isUnsafe then
        pgEmitViolation "UNSAFE_DECL" cName (detailPrefix ++ "unsafe_const")
        bad := true
      if rejectPartial && other.isPartial then
        pgEmitViolation "PARTIAL_DECL" cName (detailPrefix ++ "partial_const")
        bad := true
  if rejectImplementedBy then
    if let some implName := Compiler.getImplementedBy? env cName then
      pgEmitViolation "IMPLEMENTED_BY" cName (detailPrefix ++ toString implName)
      bad := true
  if rejectExtern then
    if isExtern env cName then
      pgEmitViolation "EXTERN_DECL" cName (detailPrefix ++ "extern")
      bad := true
  let isBuiltinInit := isIOUnitBuiltinInitFn env cName || (getBuiltinInitFnNameFor? env cName).isSome
  if isBuiltinInit then
    if rejectBuiltinInitialize then
      let bDetail :=
        match getBuiltinInitFnNameFor? env cName with
        | some initFn => toString initFn
        | none => "io_unit_builtin_init"
      pgEmitViolation "BUILTIN_INITIALIZE_DECL" cName (detailPrefix ++ bDetail)
      bad := true
  else if rejectInitialize then
    if hasInitAttr env cName || isIOUnitInitFn env cName || (getInitFnNameFor? env cName).isSome then
      let initDetail :=
        match getInitFnNameFor? env cName with
        | some initFn => toString initFn
        | none => "io_unit_init"
      pgEmitViolation "INITIALIZE_DECL" cName (detailPrefix ++ initDetail)
      bad := true
  return bad

def pgAuditModuleWithPolicyV2
    (modName : Name)
    (allowed : List Name)
    (rejectUnsafe : Bool)
    (rejectPartial : Bool := true)
    (rejectImplementedBy : Bool := true)
    (rejectExtern : Bool := true)
    (checkExtraConsts : Bool := true)
    (rejectInitialize : Bool := true)
    (rejectBuiltinInitialize : Bool := true)
    (checkTransitiveImports : Bool := true)
    (trustedPrefixes : List Name := [`Init, `Std, `Lean, `Batteries, `Mathlib])
    (rejectTransitiveAxioms : Bool := true)
    (verifyTrustedOrigin : Bool := true)
    (trustedOleanRoots : List String := [])
    (auditNonce : String := "") : IO Unit := do
  let sysroot <- findSysroot
  let sysrootRealOpt <- pgResolveRealPathStr (toString sysroot)
  let sysrootStr := sysrootRealOpt.getD (toString sysroot)
  let mut resolvedExtraRoots : List String := []
  for r in trustedOleanRoots do
    if let some rr <- pgResolveRealPathStr r then
      resolvedExtraRoots := resolvedExtraRoots ++ [rr]
  initSearchPath sysroot
  if auditNonce != "" then
    IO.println s!"PG_POLICY_NONCE_START|{pgEscapeField auditNonce}"
  let envRaw <- importModules #[{ module := modName }] {} 0 (loadExts := false)
  let env := envRaw.setExporting false
  let some modIdx := env.getModuleIdx? modName
    | throw <| IO.userError s!"PG_POLICY_ERR|MODULE_NOT_FOUND|{pgEscapeField (toString modName)}"
  let modData := env.header.moduleData[modIdx.toNat]!
  let rawConsts : Array Name :=
    if checkExtraConsts then
      modData.constNames ++ modData.extraConstNames
    else
      modData.constNames
  let mut seen : NameSet := {}
  let mut bad := false
  let mut scanned : Nat := 0
  let mut targetScanned : Nat := 0
  IO.println s!"PG_POLICY_AUDITED_MOD|{pgEscapeField (toString modName)}"
  for cName in rawConsts do
    if seen.contains cName then
      continue
    seen := seen.insert cName
    scanned := scanned + 1
    targetScanned := targetScanned + 1
    if let some info := env.find? cName then
      match info with
      | ConstantInfo.axiomInfo _ =>
        pgEmitViolation "AXIOM_DECL" cName (toString cName)
        bad := true
      | _ => pure ()
    let attrBad <- pgAuditSafetyAttrs env cName "" rejectUnsafe rejectPartial rejectImplementedBy rejectExtern rejectInitialize rejectBuiltinInitialize
    if attrBad then
      bad := true
    for ax in pgCollectAxioms env #[cName] do
      if !(allowed.contains ax) then
        pgEmitViolation "TRANSITIVE_AXIOM" cName (toString ax)
        bad := true
  if targetScanned == 0 then
    pgEmitViolation "EMPTY_TARGET_MODULE" modName "zero_target_declarations"
    bad := true
  if checkTransitiveImports then
    let numMods := env.header.moduleNames.size
    for i in [:numMods] do
      let impMod := env.header.moduleNames[i]!
      if impMod == modName then
        continue
      if trustedPrefixes.contains (pgRootName impMod) then
        if !verifyTrustedOrigin then
          continue
        let oleanPath <- findOLean impMod
        let oleanRealOpt <- pgResolveRealPathStr (toString oleanPath)
        let oleanPathStr := oleanRealOpt.getD (toString oleanPath)
        if oleanRealOpt.isSome && pgIsTrustedOrigin oleanPathStr sysrootStr resolvedExtraRoots then
          continue
        pgEmitViolation "SPOOFED_TRUSTED_PREFIX" impMod ("untrusted_olean_origin:" ++ oleanPathStr)
        bad := true
      IO.println s!"PG_POLICY_AUDITED_MOD|{pgEscapeField (toString impMod)}"
      let impData := env.header.moduleData[i]!
      let impConsts : Array Name :=
        if checkExtraConsts then
          impData.constNames ++ impData.extraConstNames
        else
          impData.constNames
      let pfx := s!"transitive_import:{impMod}:"
      for cName in impConsts do
        if seen.contains cName then
          continue
        seen := seen.insert cName
        scanned := scanned + 1
        if rejectTransitiveAxioms then
          if let some info := env.find? cName then
            match info with
            | ConstantInfo.axiomInfo _ =>
              pgEmitViolation "AXIOM_DECL" cName (pfx ++ toString cName)
              bad := true
            | _ => pure ()
          for ax in pgCollectAxioms env #[cName] do
            if !(allowed.contains ax) then
              pgEmitViolation "TRANSITIVE_AXIOM" cName (pfx ++ toString ax)
              bad := true
        let attrBad <- pgAuditSafetyAttrs env cName pfx rejectUnsafe rejectPartial rejectImplementedBy rejectExtern rejectInitialize rejectBuiltinInitialize
        if attrBad then
          bad := true
  if !bad then
    if auditNonce != "" then
      IO.println s!"PG_POLICY_OK|{scanned}|{pgEscapeField auditNonce}"
    else
      IO.println s!"PG_POLICY_OK|{scanned}"
  if auditNonce != "" then
    IO.println s!"PG_POLICY_NONCE_END|{pgEscapeField auditNonce}"
"""


_CANONICAL_OK_COUNT_RE: re.Pattern[str] = re.compile(r"(?:0|[1-9][0-9]{0,11})\Z")
_FORBIDDEN_PROTO_CHARS_RE: re.Pattern[str] = re.compile(r"[\x00\x0b\x0c\r\x1c-\x1e\x85\u2028\u2029]")


def _has_control_or_line_sep(text: str) -> bool:
    for ch in text:
        code = ord(ch)
        if code < 32 or code == 127 or ch in ("\x85", "\u2028", "\u2029"):
            return True
    return False


def _validate_lean_name(name: str, *, label: str) -> str:
    if not isinstance(name, str):
        raise ValueError(f"Invalid Lean {label} identifier (expected str): {name!r}")
    if _has_control_or_line_sep(name):
        raise ValueError(f"Invalid Lean {label} identifier: {name!r}")
    cleaned = name.strip(" ")
    if not cleaned or _LEAN_NAME_RE.fullmatch(cleaned) is None:
        raise ValueError(f"Invalid Lean {label} identifier: {name!r}")
    return cleaned


def _validate_nonce(nonce: str) -> str:
    if not isinstance(nonce, str):
        raise ValueError(f"Invalid cryptographic audit nonce (expected str): {nonce!r}")
    if _has_control_or_line_sep(nonce):
        raise ValueError(f"Invalid cryptographic audit nonce: {nonce!r}")
    cleaned = nonce.strip(" ")
    if not cleaned or _NONCE_RE.fullmatch(cleaned) is None:
        raise ValueError(f"Invalid cryptographic audit nonce: {nonce!r}")
    return cleaned


def _validate_root_path(root: str) -> str:
    if not isinstance(root, str):
        raise ValueError(f"Invalid trusted olean root path (expected str): {root!r}")
    if _has_control_or_line_sep(root):
        raise ValueError(f"Invalid trusted olean root path: {root!r}")
    cleaned = root.strip(" ")
    segs = cleaned.split("/")
    if (
        not cleaned
        or not cleaned.startswith("/")
        or not cleaned.rstrip("/")
        or '"' in cleaned
        or "\\" in cleaned
        or ".." in segs
        or "." in segs
    ):
        raise ValueError(f"Invalid trusted olean root path: {root!r}")
    return cleaned


def _lean_bool(value: bool) -> str:
    return "true" if value else "false"


def escape_protocol_field(text: str) -> str:
    out: List[str] = []
    for ch in text:
        if ch == "%":
            out.append("%25")
        elif ch == "|":
            out.append("%7C")
        elif ch == "\n":
            out.append("%0A")
        elif ch == "\r":
            out.append("%0D")
        else:
            out.append(ch)
    return "".join(out)


def unescape_protocol_field(encoded: str) -> Optional[str]:
    """Single-pass strict percent-decoder; returns None on malformed escape."""
    out: List[str] = []
    i = 0
    n = len(encoded)
    while i < n:
        ch = encoded[i]
        if ch in ("|", "\n", "\r"):
            return None
        if ch == "%":
            if i + 2 >= n:
                return None
            code = encoded[i + 1 : i + 3]
            mapped = _ALLOWED_PERCENT_ESCAPES.get(code)
            if mapped is None:
                return None
            out.append(mapped)
            i += 3
        else:
            out.append(ch)
            i += 1
    return "".join(out)


@dataclass(frozen=True)
class StrictOleanAuditPolicyV2:
    allowed_axioms: frozenset[str] = ALLOWED_STANDARD_AXIOMS
    reject_unsafe: bool = True
    reject_partial: bool = True
    reject_implemented_by: bool = True
    reject_extern: bool = True
    check_extra_consts: bool = True
    reject_initialize: bool = True
    reject_builtin_initialize: bool = True
    check_transitive_imports: bool = True
    trusted_module_prefixes: frozenset[str] = DEFAULT_TRUSTED_MODULE_PREFIXES
    reject_transitive_axioms: bool = True
    verify_trusted_prefix_origin: bool = True
    trusted_olean_roots: Tuple[str, ...] = ()
    load_exts: bool = False
    set_exporting_false: bool = True

    def __post_init__(self) -> None:
        for coll_name in ("allowed_axioms", "trusted_module_prefixes", "trusted_olean_roots"):
            coll_val = getattr(self, coll_name)
            if isinstance(coll_val, (str, bytes)):
                raise ValueError(f"StrictOleanAuditPolicyV2.{coll_name} must be an iterable of str, not bare {type(coll_val).__name__}.")
        for bool_name in (
            "reject_unsafe",
            "reject_partial",
            "reject_implemented_by",
            "reject_extern",
            "check_extra_consts",
            "reject_initialize",
            "reject_builtin_initialize",
            "check_transitive_imports",
            "reject_transitive_axioms",
            "verify_trusted_prefix_origin",
        ):
            bval = getattr(self, bool_name)
            if not isinstance(bval, bool):
                raise ValueError(f"StrictOleanAuditPolicyV2.{bool_name} must be a bool, got {bval!r}.")
        if not isinstance(self.allowed_axioms, frozenset):
            object.__setattr__(self, "allowed_axioms", frozenset(self.allowed_axioms))
        if not isinstance(self.trusted_module_prefixes, frozenset):
            object.__setattr__(self, "trusted_module_prefixes", frozenset(self.trusted_module_prefixes))
        if not isinstance(self.trusted_olean_roots, tuple):
            object.__setattr__(self, "trusted_olean_roots", tuple(self.trusted_olean_roots))
        for ax in sorted(self.allowed_axioms, key=str):
            _validate_lean_name(ax, label="axiom")
        for pfx in sorted(self.trusted_module_prefixes, key=str):
            _validate_lean_name(pfx, label="trusted_module_prefix")
        validated_roots = tuple(_validate_root_path(r) for r in self.trusted_olean_roots)
        object.__setattr__(self, "trusted_olean_roots", validated_roots)
        if not isinstance(self.load_exts, bool) or self.load_exts is not False:
            raise ValueError("StrictOleanAuditPolicyV2 requires load_exts=False (fail-closed V165-BM-289 invariant).")
        if not isinstance(self.set_exporting_false, bool) or self.set_exporting_false is not True:
            raise ValueError("StrictOleanAuditPolicyV2 requires set_exporting_false=True (fail-closed V165-BM-289 invariant).")

    @classmethod
    def standard(cls) -> "StrictOleanAuditPolicyV2":
        return cls(allowed_axioms=ALLOWED_STANDARD_AXIOMS)

    @classmethod
    def choice_free(cls) -> "StrictOleanAuditPolicyV2":
        return cls(allowed_axioms=CHOICE_FREE_AXIOMS)

    @classmethod
    def zero_axiom(cls) -> "StrictOleanAuditPolicyV2":
        return cls(allowed_axioms=ZERO_AXIOMS)

    def to_lean_allowed_list(self) -> str:
        items = [f"`{ax}" for ax in sorted(self.allowed_axioms)]
        return "[" + ", ".join(items) + "]"

    def to_lean_trusted_prefixes_list(self) -> str:
        items = [f"`{pfx}" for pfx in sorted(self.trusted_module_prefixes)]
        return "[" + ", ".join(items) + "]"

    def to_lean_trusted_roots_list(self) -> str:
        items = [f'"{root}"' for root in self.trusted_olean_roots]
        return "[" + ", ".join(items) + "]"

    def to_dict(self) -> Dict[str, Any]:
        return {
            "policy_version": POLICY_VERSION,
            "allowed_axioms": sorted(self.allowed_axioms),
            "reject_unsafe": self.reject_unsafe,
            "reject_partial": self.reject_partial,
            "reject_implemented_by": self.reject_implemented_by,
            "reject_extern": self.reject_extern,
            "check_extra_consts": self.check_extra_consts,
            "reject_initialize": self.reject_initialize,
            "reject_builtin_initialize": self.reject_builtin_initialize,
            "check_transitive_imports": self.check_transitive_imports,
            "trusted_module_prefixes": sorted(self.trusted_module_prefixes),
            "reject_transitive_axioms": self.reject_transitive_axioms,
            "verify_trusted_prefix_origin": self.verify_trusted_prefix_origin,
            "trusted_olean_roots": list(self.trusted_olean_roots),
            "load_exts": self.load_exts,
            "set_exporting_false": self.set_exporting_false,
        }


DEFAULT_STRICT_POLICY_V2 = StrictOleanAuditPolicyV2()


@dataclass(frozen=True)
class ParsedPolicyViolationV2:
    kind: str
    decl_name: str
    detail: str
    raw_line: str


@dataclass(frozen=True)
class StrictOleanAuditParseResultV2:
    saw_ok_sentinel: bool
    ok_sentinel_count: int
    checked_const_count: Optional[int]
    violations: Tuple[ParsedPolicyViolationV2, ...]
    errors: Tuple[str, ...]
    malformed_lines: Tuple[str, ...]
    audited_modules: Tuple[str, ...] = ()
    nonce_verified: Optional[bool] = None
    nonce_error: Optional[str] = None


@dataclass(frozen=True)
class StrictOleanPolicyDecisionV2:
    verdict: str
    primary_code: str
    violations: Tuple[str, ...]
    findings: Tuple[Dict[str, Any], ...]
    rejected_axioms: Tuple[str, ...]
    checked_const_count: Optional[int]
    saw_ok_sentinel: bool
    returncode: int
    policy: StrictOleanAuditPolicyV2 = field(default=DEFAULT_STRICT_POLICY_V2)
    audited_modules: Tuple[str, ...] = ()

    def to_dict(self) -> Dict[str, Any]:
        data = asdict(self)
        data["violations"] = list(self.violations)
        data["findings"] = list(self.findings)
        data["rejected_axioms"] = list(self.rejected_axioms)
        data["audited_modules"] = list(self.audited_modules)
        data["policy"] = self.policy.to_dict()
        return data


def build_strict_olean_audit_runner_v2(
    mod_name: str,
    policy: StrictOleanAuditPolicyV2 = DEFAULT_STRICT_POLICY_V2,
    *,
    lib_module_name: str = "PgStrictAuditLibV2",
    nonce: Optional[str] = None,
) -> str:
    safe_mod = _validate_lean_name(mod_name, label="module")
    safe_lib = _validate_lean_name(lib_module_name, label="library module")
    allowed_expr = policy.to_lean_allowed_list()
    trusted_expr = policy.to_lean_trusted_prefixes_list()
    roots_expr = policy.to_lean_trusted_roots_list()
    nonce_arg = f' "{_validate_nonce(nonce)}"' if nonce is not None else ""
    return (
        f"import {safe_lib}\n"
        f"#eval pgAuditModuleWithPolicyV2 `{safe_mod} {allowed_expr} "
        f"{_lean_bool(policy.reject_unsafe)} "
        f"{_lean_bool(policy.reject_partial)} "
        f"{_lean_bool(policy.reject_implemented_by)} "
        f"{_lean_bool(policy.reject_extern)} "
        f"{_lean_bool(policy.check_extra_consts)} "
        f"{_lean_bool(policy.reject_initialize)} "
        f"{_lean_bool(policy.reject_builtin_initialize)} "
        f"{_lean_bool(policy.check_transitive_imports)} "
        f"{trusted_expr} "
        f"{_lean_bool(policy.reject_transitive_axioms)} "
        f"{_lean_bool(policy.verify_trusted_prefix_origin)} "
        f"{roots_expr}{nonce_arg}\n"
    )


def parse_strict_olean_audit_output_v2(
    stdout_text: str,
    *,
    expected_nonce: Optional[str] = None,
) -> StrictOleanAuditParseResultV2:
    saw_ok = False
    ok_count = 0
    checked_count: Optional[int] = None
    parsed_violations: List[ParsedPolicyViolationV2] = []
    errors: List[str] = []
    malformed: List[str] = []
    audited_mods: List[str] = []
    nonce_verified: Optional[bool] = None
    nonce_error: Optional[str] = None

    norm_stdout = (stdout_text or "").replace("\r\n", "\n")
    split_lines = [ln for ln in norm_stdout.split("\n") if ln]
    lines_to_parse: List[str] = []
    if expected_nonce is not None:
        safe_nonce = _validate_nonce(expected_nonce)
        start_marker = f"PG_POLICY_NONCE_START|{safe_nonce}"
        end_marker = f"PG_POLICY_NONCE_END|{safe_nonce}"
        raw_lines = split_lines
        start_indices = [idx for idx, ln in enumerate(raw_lines) if ln == start_marker]
        end_indices = [idx for idx, ln in enumerate(raw_lines) if ln == end_marker]
        if len(start_indices) != 1 or len(end_indices) != 1 or start_indices[0] >= end_indices[0]:
            nonce_verified = False
            nonce_error = (
                f"Missing, duplicated, or out-of-order cryptographic nonce frame "
                f"(starts={len(start_indices)}, ends={len(end_indices)})."
            )
            lines_to_parse = raw_lines
        else:
            s_idx, e_idx = start_indices[0], end_indices[0]
            outside = raw_lines[:s_idx] + raw_lines[e_idx + 1:]
            spoofed_outside = [
                ln for ln in outside
                if ln.lstrip().startswith("PG_POLICY_")
                or ("PG_POLICY_" in ln and (_FORBIDDEN_PROTO_CHARS_RE.search(ln) is not None or _has_control_or_line_sep(ln)))
            ]
            if spoofed_outside:
                nonce_verified = False
                nonce_error = (
                    f"Spoofed PG_POLICY_* protocol output detected outside cryptographic nonce frame: "
                    f"{spoofed_outside[0][:120]}"
                )
            else:
                nonce_verified = True
            lines_to_parse = raw_lines[s_idx + 1:e_idx]
    else:
        lines_to_parse = split_lines

    for line in lines_to_parse:
        if not line:
            continue
        if (_FORBIDDEN_PROTO_CHARS_RE.search(line) is not None or _has_control_or_line_sep(line)) and ("PG_POLICY_" in line or expected_nonce is not None):
            malformed.append(line)
            if expected_nonce is not None:
                nonce_verified = False
                nonce_error = f"Forbidden control or non-LF line separator in protocol frame: {line[:120]!r}"
            continue
        if "PG_POLICY_" in line and (line != line.strip() or line.lstrip().startswith("PG_POLICY_") and not line.startswith("PG_POLICY_")):
            malformed.append(line)
            if expected_nonce is not None:
                nonce_verified = False
                nonce_error = f"Non-canonical whitespace around PG_POLICY_* protocol line: {line[:120]!r}"
            continue
        if line.startswith("PG_POLICY_NONCE_START|") or line.startswith("PG_POLICY_NONCE_END|"):
            if expected_nonce is not None:
                nonce_verified = False
                nonce_error = f"Unexpected nested or foreign nonce marker inside frame: {line[:120]}"
            else:
                n_parts = line.split("|")
                if len(n_parts) != 2 or _NONCE_RE.fullmatch(n_parts[1]) is None:
                    malformed.append(line)
            continue
        if line.startswith("PG_POLICY_OK|"):
            parts = line.split("|")
            if expected_nonce is not None:
                if (
                    len(parts) == 3
                    and _CANONICAL_OK_COUNT_RE.fullmatch(parts[1]) is not None
                    and unescape_protocol_field(parts[2]) == safe_nonce
                ):
                    saw_ok = True
                    ok_count += 1
                    checked_count = int(parts[1])
                else:
                    nonce_verified = False
                    nonce_error = f"PG_POLICY_OK sentinel missing or mismatched cryptographic nonce: {line[:120]}"
                    malformed.append(line)
            else:
                if len(parts) == 2 and _CANONICAL_OK_COUNT_RE.fullmatch(parts[1]) is not None:
                    saw_ok = True
                    ok_count += 1
                    checked_count = int(parts[1])
                elif (
                    len(parts) == 3
                    and _CANONICAL_OK_COUNT_RE.fullmatch(parts[1]) is not None
                    and (unescape_protocol_field(parts[2]) or "") != ""
                    and _NONCE_RE.fullmatch(unescape_protocol_field(parts[2]) or "") is not None
                ):
                    saw_ok = True
                    ok_count += 1
                    checked_count = int(parts[1])
                else:
                    malformed.append(line)
            continue
        if line.startswith("PG_POLICY_VIOLATION|"):
            parts = line.split("|")
            if len(parts) != 4:
                malformed.append(line)
                continue
            kind = unescape_protocol_field(parts[1].strip(" "))
            decl_name = unescape_protocol_field(parts[2].strip(" "))
            detail = unescape_protocol_field(parts[3].strip(" "))
            if kind and decl_name and detail and "\x00" not in kind and "\x00" not in decl_name and "\x00" not in detail:
                parsed_violations.append(
                    ParsedPolicyViolationV2(
                        kind=kind,
                        decl_name=decl_name,
                        detail=detail,
                        raw_line=line,
                    )
                )
            else:
                malformed.append(line)
            continue
        if line.startswith("PG_POLICY_AUDITED_MOD|"):
            parts = line.split("|")
            if len(parts) != 2:
                malformed.append(line)
                continue
            mod_name = unescape_protocol_field(parts[1].strip(" "))
            if mod_name and not _has_control_or_line_sep(mod_name):
                if mod_name not in audited_mods:
                    audited_mods.append(mod_name)
            else:
                malformed.append(line)
            continue
        if line.startswith("PG_POLICY_ERR|"):
            parts = line.split("|")
            if len(parts) != 3:
                malformed.append(line)
                continue
            err_code = unescape_protocol_field(parts[1].strip(" "))
            err_detail = unescape_protocol_field(parts[2].strip(" "))
            if err_code and err_detail and "\x00" not in err_code and "\x00" not in err_detail:
                errors.append(f"PG_POLICY_ERR|{err_code}|{err_detail}")
            else:
                malformed.append(line)
            continue
        if line.startswith("PG_POLICY_"):
            malformed.append(line)
            continue

    return StrictOleanAuditParseResultV2(
        saw_ok_sentinel=saw_ok,
        ok_sentinel_count=ok_count,
        checked_const_count=checked_count,
        violations=tuple(parsed_violations),
        errors=tuple(errors),
        malformed_lines=tuple(malformed),
        audited_modules=tuple(audited_mods),
        nonce_verified=nonce_verified,
        nonce_error=nonce_error,
    )


def _extract_axiom_name(detail: str) -> str:
    if detail.startswith("transitive_import:"):
        parts = detail.split(":", 2)
        if len(parts) == 3 and parts[2]:
            return parts[2]
    return detail


def _is_kernel_trust_axiom(axiom_name: str) -> bool:
    if axiom_name in KERNEL_TRUST_AXIOMS:
        return True
    return any(marker in axiom_name for marker in _NATIVE_DECIDE_MARKERS)


def _classify_axiom_violation(
    decl_name: str,
    axiom_name: str,
    *,
    is_direct_decl: bool,
    policy: StrictOleanAuditPolicyV2,
) -> Optional[Tuple[str, str]]:
    if not is_direct_decl and axiom_name in policy.allowed_axioms:
        return None
    if axiom_name == "sorryAx" or axiom_name.endswith(".sorryAx"):
        return (
            "REJECT_SORRYAX",
            f"Compiled .olean declaration '{decl_name}' depends on forbidden sorry axiom '{axiom_name}'.",
        )
    if _is_kernel_trust_axiom(axiom_name):
        return (
            "REJECT_KERNEL_TRUST_AXIOM",
            f"Compiled .olean declaration '{decl_name}' depends on compiler-trust axiom '{axiom_name}'.",
        )
    if is_direct_decl:
        return (
            "REJECT_CUSTOM_AXIOM_DECL",
            f"Compiled .olean module declares custom axiom '{decl_name}' ({axiom_name}).",
        )
    if axiom_name in ALLOWED_STANDARD_AXIOMS and axiom_name not in policy.allowed_axioms:
        return (
            "REJECT_DISALLOWED_STANDARD_AXIOM",
            f"Compiled .olean declaration '{decl_name}' depends on policy-disallowed standard axiom '{axiom_name}'.",
        )
    return (
        "REJECT_CUSTOM_AXIOM",
        f"Compiled .olean declaration '{decl_name}' depends on non-standard axiom '{axiom_name}'.",
    )


def evaluate_strict_olean_policy_v2(
    stdout_text: str,
    stderr_text: str = "",
    returncode: int = 0,
    *,
    policy: StrictOleanAuditPolicyV2 = DEFAULT_STRICT_POLICY_V2,
    expected_nonce: Optional[str] = None,
    require_audited_modules: bool = False,
) -> StrictOleanPolicyDecisionV2:
    parsed = parse_strict_olean_audit_output_v2(stdout_text, expected_nonce=expected_nonce)
    violation_codes: List[str] = []
    findings: List[Dict[str, Any]] = []
    rejected_axioms: List[str] = []

    def _add(code: str, msg: str, *, axiom_name: Optional[str] = None, decl_name: Optional[str] = None) -> None:
        if code not in violation_codes:
            violation_codes.append(code)
        if axiom_name and axiom_name not in rejected_axioms:
            rejected_axioms.append(axiom_name)
        entry: Dict[str, Any] = {"code": code, "line": 1, "col": 1, "message": msg}
        if decl_name:
            entry["declaration"] = decl_name
        findings.append(entry)

    for item in parsed.violations:
        if item.kind == "AXIOM_DECL":
            ax_name = _extract_axiom_name(item.detail)
            classified = _classify_axiom_violation(item.decl_name, ax_name, is_direct_decl=True, policy=policy)
            if classified is not None:
                _add(classified[0], classified[1], axiom_name=item.detail, decl_name=item.decl_name)
        elif item.kind in ("TRANSITIVE_AXIOM", "TRANSITIVE"):
            ax_name = _extract_axiom_name(item.detail)
            classified = _classify_axiom_violation(item.decl_name, ax_name, is_direct_decl=False, policy=policy)
            if classified is not None:
                _add(classified[0], classified[1], axiom_name=item.detail, decl_name=item.decl_name)
        elif item.kind == "SPOOFED_TRUSTED_PREFIX":
            if policy.verify_trusted_prefix_origin:
                _add(
                    "REJECT_SPOOFED_TRUSTED_PREFIX",
                    f"Imported module '{item.decl_name}' spoofed a trusted prefix from untrusted origin ({item.detail}).",
                    decl_name=item.decl_name,
                )
        elif item.kind == "UNSAFE_DECL":
            if policy.reject_unsafe:
                _add("REJECT_UNSAFE_DECLARATION", f"Compiled .olean declaration '{item.decl_name}' is unsafe ({item.detail}).", decl_name=item.decl_name)
        elif item.kind == "PARTIAL_DECL":
            if policy.reject_partial:
                _add("REJECT_PARTIAL_DECLARATION", f"Compiled .olean declaration '{item.decl_name}' is partial ({item.detail}).", decl_name=item.decl_name)
        elif item.kind == "IMPLEMENTED_BY":
            if policy.reject_implemented_by:
                _add("REJECT_IMPLEMENTED_BY", f"Compiled .olean declaration '{item.decl_name}' uses @[implemented_by {item.detail}].", decl_name=item.decl_name)
        elif item.kind == "EXTERN_DECL":
            if policy.reject_extern:
                _add("REJECT_EXTERN_DECLARATION", f"Compiled .olean declaration '{item.decl_name}' uses @[extern] ({item.detail}).", decl_name=item.decl_name)
        elif item.kind == "INITIALIZE_DECL":
            if policy.reject_initialize:
                _add("REJECT_INITIALIZE_DECLARATION", f"Compiled .olean declaration '{item.decl_name}' registers an initialize/init hook ({item.detail}).", decl_name=item.decl_name)
        elif item.kind == "BUILTIN_INITIALIZE_DECL":
            if policy.reject_builtin_initialize:
                _add("REJECT_BUILTIN_INITIALIZE_DECLARATION", f"Compiled .olean declaration '{item.decl_name}' registers a builtin_initialize hook ({item.detail}).", decl_name=item.decl_name)
        elif item.kind == "EMPTY_TARGET_MODULE":
            _add("REJECT_EMPTY_OLEAN_AUDIT", f"Target module '{item.decl_name}' contains zero declarations ({item.detail}) (fail-closed).", decl_name=item.decl_name)
        else:
            _add("REJECT_POLICY_AUDIT_ERROR", f"Unrecognized .olean policy violation kind '{item.kind}' for '{item.decl_name}' (fail-closed).", decl_name=item.decl_name)

    if expected_nonce is not None and parsed.nonce_verified is not True:
        _add(
            "REJECT_POLICY_NONCE_MISMATCH",
            parsed.nonce_error or "Cryptographic audit nonce verification failed (fail-closed).",
        )
    for err_line in parsed.errors:
        _add("REJECT_POLICY_AUDIT_ERROR", f"Lean .olean policy auditor reported error: {err_line[:300]}")
    for bad_line in parsed.malformed_lines:
        _add("REJECT_POLICY_AUDIT_ERROR", f"Malformed .olean policy auditor protocol line (fail-closed): {bad_line[:300]}")

    if parsed.ok_sentinel_count > 1:
        _add("REJECT_POLICY_AUDIT_ERROR", f"Duplicate PG_POLICY_OK sentinel lines ({parsed.ok_sentinel_count}) detected (fail-closed).")
    if parsed.saw_ok_sentinel and violation_codes:
        _add("REJECT_POLICY_AUDIT_ERROR", "Contradictory PG_POLICY_OK sentinel emitted alongside policy violations (fail-closed).")
    if parsed.saw_ok_sentinel and parsed.checked_const_count == 0:
        _add("REJECT_EMPTY_OLEAN_AUDIT", "Lean .olean policy auditor reported PG_POLICY_OK|0 with zero audited declarations (fail-closed).")
    if require_audited_modules and parsed.saw_ok_sentinel and not parsed.audited_modules:
        _add("REJECT_EMPTY_OLEAN_AUDIT", "Lean .olean policy auditor reported PG_POLICY_OK without any PG_POLICY_AUDITED_MOD line (fail-closed).")

    if returncode != 0:
        err_excerpt = (stderr_text or stdout_text or "non-zero exit status").strip()[:300]
        _add("REJECT_POLICY_AUDIT_ERROR", f"Lean .olean policy auditor exited with non-zero rc={returncode}: {err_excerpt}")
    elif not parsed.saw_ok_sentinel and not violation_codes:
        _add("REJECT_POLICY_AUDIT_ERROR", "Lean .olean policy auditor produced neither PG_POLICY_OK sentinel nor violations (fail-closed).")

    if violation_codes:
        return StrictOleanPolicyDecisionV2(
            verdict="REJECT", primary_code=violation_codes[0], violations=tuple(violation_codes),
            findings=tuple(findings), rejected_axioms=tuple(rejected_axioms),
            checked_const_count=parsed.checked_const_count, saw_ok_sentinel=parsed.saw_ok_sentinel,
            returncode=returncode, policy=policy, audited_modules=parsed.audited_modules,
        )
    return StrictOleanPolicyDecisionV2(
        verdict="ACCEPT", primary_code="STRICT_OLEAN_POLICY_ACCEPT", violations=(),
        findings=(), rejected_axioms=(), checked_const_count=parsed.checked_const_count,
        saw_ok_sentinel=parsed.saw_ok_sentinel, returncode=returncode, policy=policy,
        audited_modules=parsed.audited_modules,
    )


def _discover_lean_binary(lean_bin: Optional[str] = None) -> Optional[str]:
    """Discover Lean 4 binary via explicit path, PATH, or ~/.elan/bin."""
    if lean_bin:
        p = pathlib.Path(lean_bin)
        return str(p) if p.is_file() else None
    found = shutil.which("lean")
    if found:
        return found
    elan_lean = pathlib.Path.home() / ".elan" / "bin" / "lean"
    if elan_lean.is_file():
        return str(elan_lean)
    return None


def _discover_leanchecker_binary(
    resolved_lean: Optional[str] = None,
    leanchecker_bin: Optional[str] = None,
) -> Optional[str]:
    """Discover matching Lean 4 C++ leanchecker binary (sibling of lean, PATH, or ~/.elan/bin)."""
    if leanchecker_bin:
        p = pathlib.Path(leanchecker_bin)
        return str(p) if p.is_file() else None
    if resolved_lean:
        sibling = pathlib.Path(resolved_lean).parent / "leanchecker"
        if sibling.is_file():
            return str(sibling)
    found = shutil.which("leanchecker")
    if found:
        return found
    elan_lc = pathlib.Path.home() / ".elan" / "bin" / "leanchecker"
    if elan_lc.is_file():
        return str(elan_lc)
    return None


def _module_name_from_relpath(rel_path: pathlib.Path) -> str:
    """Convert relative Foo/Bar.lean path into Lean module name Foo.Bar."""
    return ".".join(rel_path.with_suffix("").parts)



_PR_SET_CHILD_SUBREAPER: int = 36
_PR_GET_CHILD_SUBREAPER: int = 37
_SUBREAPER_LOCK = threading.Lock()
_SUBREAPER_REFCOUNT: int = 0
_SUBREAPER_PREV_STATE: int = 0
_LINUX_LIBC: Any = None


def _get_linux_libc() -> Any:
    global _LINUX_LIBC
    if _LINUX_LIBC is not None:
        return _LINUX_LIBC
    if not sys.platform.startswith("linux"):
        return None
    for soname in ("libc.so.6", None):
        try:
            _LINUX_LIBC = ctypes.CDLL(soname, use_errno=True)
            return _LINUX_LIBC
        except OSError:
            continue
    return None


def _acquire_subreaper() -> bool:
    """Enable Linux PR_SET_CHILD_SUBREAPER so reparented grandchildren can be reaped in init-less containers."""
    global _SUBREAPER_REFCOUNT, _SUBREAPER_PREV_STATE
    libc = _get_linux_libc()
    if libc is None:
        return False
    with _SUBREAPER_LOCK:
        if _SUBREAPER_REFCOUNT == 0:
            prev = ctypes.c_int(0)
            try:
                rc_get = int(libc.prctl(_PR_GET_CHILD_SUBREAPER, ctypes.byref(prev), 0, 0, 0))
            except Exception:
                return False
            if rc_get != 0:
                return False
            _SUBREAPER_PREV_STATE = int(prev.value)
            if _SUBREAPER_PREV_STATE == 0:
                try:
                    rc_set = int(libc.prctl(_PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0))
                except Exception:
                    return False
                if rc_set != 0:
                    return False
        _SUBREAPER_REFCOUNT += 1
        return True


def _release_subreaper() -> None:
    global _SUBREAPER_REFCOUNT
    libc = _get_linux_libc()
    if libc is None:
        return
    with _SUBREAPER_LOCK:
        if _SUBREAPER_REFCOUNT <= 0:
            _SUBREAPER_REFCOUNT = 0
            return
        _SUBREAPER_REFCOUNT -= 1
        if _SUBREAPER_REFCOUNT == 0 and _SUBREAPER_PREV_STATE == 0:
            try:
                libc.prctl(_PR_SET_CHILD_SUBREAPER, 0, 0, 0, 0)
            except Exception:
                pass


def _reap_process_group_descendants(pgid: Any, budget_sec: float = 1.0) -> None:
    """Wait and reap reparented orphan descendants belonging strictly to process group `pgid`."""
    if os.name == "nt" or not isinstance(pgid, int) or pgid <= 1:
        return
    reap_deadline = time.monotonic() + budget_sec
    while time.monotonic() < reap_deadline:
        try:
            wpid, _ = os.waitpid(-pgid, os.WNOHANG)
        except (ChildProcessError, OSError):
            break
        if wpid == 0:
            time.sleep(0.005)


def _terminate_process_group(proc: subprocess.Popen[str]) -> None:
    """Kill the entire child process group (POSIX), reap child and reparented group descendants, and close pipes."""
    pgid = getattr(proc, "pid", None)
    was_running = proc.returncode is None
    if was_running:
        if os.name != "nt":
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError, OSError):
                if proc.returncode is None:
                    try:
                        proc.kill()
                    except (ProcessLookupError, OSError):
                        pass
        else:
            try:
                proc.kill()
            except (ProcessLookupError, OSError):
                pass
    try:
        proc.communicate(timeout=1.0)
    except (subprocess.TimeoutExpired, OSError, ValueError):
        try:
            proc.wait(timeout=1.0)
        except (subprocess.TimeoutExpired, OSError, ValueError):
            pass
    finally:
        for pipe in (proc.stdin, proc.stdout, proc.stderr):
            if pipe is not None:
                try:
                    pipe.close()
                except (OSError, ValueError):
                    pass
    if was_running:
        _reap_process_group_descendants(pgid, budget_sec=1.0)


def _run_subprocess_with_deadline(
    cmd: Sequence[str],
    *,
    env: Dict[str, str],
    deadline: float,
    per_call_timeout_sec: float,
    stdin_devnull: bool = False,
) -> Tuple[Optional[subprocess.CompletedProcess[str]], bool]:
    """Run a command bounded by min(per_call_timeout_sec, remaining monotonic deadline).

    Returns (CompletedProcess, False) on normal exit, or (None, True) on timeout
    after killing the child process group and reaping all group descendants.
    """
    remaining = deadline - time.monotonic()
    if remaining <= 0.0:
        return None, True
    eff_timeout = min(float(per_call_timeout_sec), remaining)
    popen_kwargs: Dict[str, Any] = {
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "text": True,
        "env": env,
    }
    if stdin_devnull:
        popen_kwargs["stdin"] = subprocess.DEVNULL
    if os.name != "nt":
        popen_kwargs["start_new_session"] = True
    subreaper_active = _acquire_subreaper()
    try:
        proc = subprocess.Popen(list(cmd), **popen_kwargs)
        try:
            stdout, stderr = proc.communicate(timeout=eff_timeout)
        except subprocess.TimeoutExpired:
            _terminate_process_group(proc)
            return None, True
        except BaseException:
            _terminate_process_group(proc)
            raise
        _reap_process_group_descendants(proc.pid, budget_sec=0.05)
        return subprocess.CompletedProcess(list(cmd), proc.returncode, stdout, stderr), False
    finally:
        if subreaper_active:
            _release_subreaper()


def _build_timeout_rejection(
    *,
    target_module: str,
    interrupted_module: str,
    interrupted_stage: str,
    total_timeout_sec: float,
    start_monotonic: float,
    completed_replay_modules: Optional[Sequence[str]] = None,
    base_payload: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    elapsed = round(max(0.0, time.monotonic() - start_monotonic), 4)
    code = "REJECT_TOTAL_TIMEOUT_EXCEEDED"
    msg = (
        f"[{interrupted_stage}] {interrupted_module}: exceeded total wall-clock "
        f"budget of {total_timeout_sec:g}s (elapsed {elapsed:.3f}s)."
    )
    payload = dict(base_payload) if base_payload is not None else {
        "target_module": target_module,
        "policy_version": POLICY_VERSION,
    }
    payload["verdict"] = "REJECT"
    payload["passed"] = False
    payload["primary_code"] = code
    payload["violations"] = [code]
    payload["target_module"] = target_module
    payload["policy_version"] = POLICY_VERSION
    payload["sealed"] = False
    payload["merkle_root_sha256"] = None
    payload["olean_artifacts"] = []
    payload["kernel_replay_verified"] = False
    payload["kernel_replay_modules"] = list(completed_replay_modules or ())
    payload["leanchecker_rc"] = None
    payload["timeout_scope"] = "total_wall_clock"
    payload["total_timeout_sec"] = total_timeout_sec
    payload["elapsed_sec"] = elapsed
    payload["remaining_sec"] = 0.0
    payload["interrupted_module"] = interrupted_module
    payload["interrupted_stage"] = interrupted_stage
    payload["findings"] = [
        {
            "code": code,
            "kind": "TOTAL_TIMEOUT_EXCEEDED",
            "decl": interrupted_module,
            "stage": interrupted_stage,
            "total_timeout_sec": total_timeout_sec,
            "elapsed_sec": elapsed,
            "detail": msg,
            "message": msg,
            "line": 1,
            "col": 1,
        }
    ]
    return payload


def _validate_timeout_value(value: Any, *, label: str) -> Optional[float]:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    try:
        fval = float(value)
    except (OverflowError, ValueError):
        return None
    if not math.isfinite(fval) or fval <= 0.0:
        return None
    return fval


def _sanitize_timeout_for_json(value: Any) -> Any:
    if isinstance(value, bool) or value is None:
        return value
    if isinstance(value, float) and not math.isfinite(value):
        return repr(value)
    if isinstance(value, int):
        try:
            fval = float(value)
        except OverflowError:
            return repr(value)
        if not math.isfinite(fval):
            return repr(value)
    return value


def audit_and_seal_olean_project(
    project_dir: pathlib.Path,
    target_module: str,
    *,
    policy: Optional[StrictOleanAuditPolicyV2] = None,
    compile_sources: bool = True,
    seal_olean: bool = True,
    lean_bin: Optional[str] = None,
    leanchecker_bin: Optional[str] = None,
    verify_kernel_replay: Optional[bool] = None,
    timeout_sec: float = 120,
    total_timeout_sec: Optional[float] = None,
) -> Dict[str, Any]:
    """Compile (optional) and audit a Lean 4.36.0 project with PG-STRICT-OLEAN-V2,
    then seal verified .olean artifacts with RFC-6962 Merkle root.
    """
    proj = pathlib.Path(project_dir).resolve()
    eff_policy = policy if policy is not None else StrictOleanAuditPolicyV2.zero_axiom()
    _validate_lean_name(target_module, label="target_module")
    start_monotonic = time.monotonic()
    per_call_timeout = _validate_timeout_value(timeout_sec, label="timeout_sec")
    eff_total_budget = (
        per_call_timeout
        if total_timeout_sec is None
        else _validate_timeout_value(total_timeout_sec, label="total_timeout_sec")
    )
    if per_call_timeout is None or eff_total_budget is None:
        return {
            "verdict": "REJECT",
            "passed": False,
            "primary_code": "REJECT_INVALID_TIMEOUT_BUDGET",
            "violations": ["REJECT_INVALID_TIMEOUT_BUDGET"],
            "target_module": target_module,
            "policy_version": POLICY_VERSION,
            "sealed": False,
            "merkle_root_sha256": None,
            "olean_artifacts": [],
            "kernel_replay_verified": False,
            "kernel_replay_modules": [],
            "total_timeout_sec": _sanitize_timeout_for_json(total_timeout_sec if total_timeout_sec is not None else timeout_sec),
            "elapsed_sec": 0.0,
            "interrupted_module": target_module,
            "findings": [
                {
                    "code": "REJECT_INVALID_TIMEOUT_BUDGET",
                    "kind": "INVALID_TIMEOUT_BUDGET",
                    "decl": target_module,
                    "detail": f"timeout_sec ({timeout_sec!r}) and total_timeout_sec ({total_timeout_sec!r}) must be finite positive numbers",
                    "message": f"Invalid timeout budget: timeout_sec={timeout_sec!r}, total_timeout_sec={total_timeout_sec!r}",
                    "line": 1,
                    "col": 1,
                }
            ],
        }
    deadline = start_monotonic + eff_total_budget

    resolved_lean = _discover_lean_binary(lean_bin)
    if resolved_lean is None:
        return {
            "verdict": "REJECT",
            "passed": False,
            "primary_code": "REJECT_LEAN_TOOLCHAIN_MISSING",
            "violations": ["REJECT_LEAN_TOOLCHAIN_MISSING"],
            "target_module": target_module,
            "policy_version": POLICY_VERSION,
            "sealed": False,
            "merkle_root_sha256": None,
            "olean_artifacts": [],
            "findings": [{"code": "REJECT_LEAN_TOOLCHAIN_MISSING", "message": "lean binary not found"}],
        }

    def _is_within_proj(candidate: pathlib.Path) -> bool:
        try:
            resolved = candidate.resolve(strict=False)
            resolved.relative_to(proj)
            return True
        except ValueError:
            return False

    project_candidates = sorted(
        p for p in proj.rglob("*")
        if ".lake" not in p.parts and p.suffix in (".lean", ".olean") and not p.name.startswith("PgRunner")
    )
    symlink_escapes = [
        str(p.relative_to(proj))
        for p in project_candidates
        if p.is_symlink() or not _is_within_proj(p)
    ]
    if symlink_escapes:
        return {
            "verdict": "REJECT",
            "passed": False,
            "primary_code": "REJECT_SYMLINK_ESCAPE_IN_PROJECT",
            "violations": ["REJECT_SYMLINK_ESCAPE_IN_PROJECT"],
            "target_module": target_module,
            "policy_version": POLICY_VERSION,
            "sealed": False,
            "merkle_root_sha256": None,
            "olean_artifacts": [],
            "findings": [
                {
                    "code": "REJECT_SYMLINK_ESCAPE_IN_PROJECT",
                    "kind": "SYMLINK_ESCAPE_IN_PROJECT",
                    "decl": target_module,
                    "detail": f"symlink or out-of-project artifacts detected: {symlink_escapes}",
                    "message": f"Refusing symlink or out-of-project Lean/.olean artifacts in project scope: {symlink_escapes}",
                    "line": 1,
                    "col": 1,
                }
            ],
        }

    if compile_sources:
        source_stems = {
            p.relative_to(proj).with_suffix("")
            for p in project_candidates
            if p.suffix == ".lean"
        }
        rogue_oleans = sorted(
            str(p.relative_to(proj))
            for p in project_candidates
            if p.suffix == ".olean" and p.relative_to(proj).with_suffix("") not in source_stems
        )
        if rogue_oleans:
            return {
                "verdict": "REJECT",
                "passed": False,
                "primary_code": "REJECT_PREEXISTING_ROGUE_OLEAN_IN_PROJECT",
                "violations": ["REJECT_PREEXISTING_ROGUE_OLEAN_IN_PROJECT"],
                "target_module": target_module,
                "policy_version": POLICY_VERSION,
                "sealed": False,
                "merkle_root_sha256": None,
                "olean_artifacts": [],
                "findings": [
                    {
                        "code": "REJECT_PREEXISTING_ROGUE_OLEAN_IN_PROJECT",
                        "kind": "PREEXISTING_ROGUE_OLEAN_IN_PROJECT",
                        "decl": target_module,
                        "detail": f"pre-existing .olean without .lean source in compile_sources=True mode: {rogue_oleans}",
                        "message": f"Refusing pre-existing sourceless .olean artifacts in compile mode: {rogue_oleans}",
                        "line": 1,
                        "col": 1,
                    }
                ],
            }

    with tempfile.TemporaryDirectory(prefix="pg_strict_olean_seal_") as td:
        lib_dir = pathlib.Path(td)
        lib_lean = lib_dir / "PgStrictAuditLibV2.lean"
        lib_olean = lib_dir / "PgStrictAuditLibV2.olean"
        lib_lean.write_text(STRICT_OLEAN_AUDIT_LIB_V2_SRC, encoding="utf-8")

        env = os.environ.copy()
        lean_bin_dir = str(pathlib.Path(resolved_lean).parent)
        env["PATH"] = f"{lean_bin_dir}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else lean_bin_dir
        existing_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = f"{proj}{os.pathsep}{lib_dir}" + (f"{os.pathsep}{existing_lp}" if existing_lp else "")

        r_lib, lib_timed_out = _run_subprocess_with_deadline(
            [resolved_lean, "-R", str(lib_dir), "-o", str(lib_olean), str(lib_lean)],
            env=env,
            deadline=deadline,
            per_call_timeout_sec=per_call_timeout,
        )
        if lib_timed_out or r_lib is None:
            return _build_timeout_rejection(
                target_module=target_module,
                interrupted_module="PgStrictAuditLibV2",
                interrupted_stage="lib_compile",
                total_timeout_sec=eff_total_budget,
                start_monotonic=start_monotonic,
            )
        if r_lib.returncode != 0:
            return {
                "verdict": "REJECT",
                "passed": False,
                "primary_code": "REJECT_STRICT_OLEAN_LIB_COMPILE",
                "violations": ["REJECT_STRICT_OLEAN_LIB_COMPILE"],
                "target_module": target_module,
                "policy_version": POLICY_VERSION,
                "sealed": False,
                "merkle_root_sha256": None,
                "olean_artifacts": [],
                "findings": [{"code": "REJECT_STRICT_OLEAN_LIB_COMPILE", "message": (r_lib.stdout + r_lib.stderr)[:400]}],
            }

        compiled_oleans: List[pathlib.Path] = []
        if compile_sources:
            lean_files = sorted(
                p for p in proj.rglob("*.lean")
                if ".lake" not in p.parts and not p.name.startswith("PgRunner")
            )
            target_rel = pathlib.Path(*target_module.split(".")).with_suffix(".lean")
            ordered = sorted(lean_files, key=lambda p: (p.relative_to(proj) == target_rel, len(p.relative_to(proj).parts), str(p)))
            for lf in ordered:
                out_olean = lf.with_suffix(".olean")
                mod_i = _module_name_from_relpath(lf.relative_to(proj))
                r_mod, mod_timed_out = _run_subprocess_with_deadline(
                    [resolved_lean, "--trust=0", "-DwarningAsError=true", "-R", str(proj), "-o", str(out_olean), str(lf)],
                    env=env,
                    deadline=deadline,
                    per_call_timeout_sec=per_call_timeout,
                )
                if mod_timed_out or r_mod is None:
                    return _build_timeout_rejection(
                        target_module=target_module,
                        interrupted_module=mod_i,
                        interrupted_stage="module_compile",
                        total_timeout_sec=eff_total_budget,
                        start_monotonic=start_monotonic,
                    )
                if r_mod.returncode != 0:
                    return {
                        "verdict": "REJECT",
                        "passed": False,
                        "primary_code": "REJECT_LEAN_COMPILE",
                        "violations": ["REJECT_LEAN_COMPILE"],
                        "target_module": target_module,
                        "policy_version": POLICY_VERSION,
                        "sealed": False,
                        "merkle_root_sha256": None,
                        "olean_artifacts": [],
                        "findings": [{"code": "REJECT_LEAN_COMPILE", "file": str(lf), "message": (r_mod.stdout + r_mod.stderr)[:400]}],
                    }
                compiled_oleans.append(out_olean)
        else:
            compiled_oleans = sorted(p for p in proj.rglob("*.olean") if ".lake" not in p.parts)

        audit_nonce = secrets.token_hex(16)
        audit_nonce_sha256 = hashlib.sha256(audit_nonce.encode("utf-8")).hexdigest()
        runner_lean = lib_dir / "PgRunner.lean"
        runner_lean.write_text(
            build_strict_olean_audit_runner_v2(target_module, eff_policy, nonce=audit_nonce),
            encoding="utf-8",
        )
        r_run, run_timed_out = _run_subprocess_with_deadline(
            [resolved_lean, "-R", str(lib_dir), str(runner_lean)],
            env=env,
            deadline=deadline,
            per_call_timeout_sec=per_call_timeout,
        )
        if run_timed_out or r_run is None:
            return _build_timeout_rejection(
                target_module=target_module,
                interrupted_module=target_module,
                interrupted_stage="policy_audit",
                total_timeout_sec=eff_total_budget,
                start_monotonic=start_monotonic,
            )
        dec = evaluate_strict_olean_policy_v2(
            r_run.stdout,
            r_run.stderr,
            r_run.returncode,
            policy=eff_policy,
            expected_nonce=audit_nonce,
            require_audited_modules=True,
        )
        if time.monotonic() >= deadline:
            return _build_timeout_rejection(
                target_module=target_module,
                interrupted_module=target_module,
                interrupted_stage="policy_audit",
                total_timeout_sec=eff_total_budget,
                start_monotonic=start_monotonic,
            )

    passed = dec.verdict == "ACCEPT"
    payload = dec.to_dict()
    payload["passed"] = passed
    payload["target_module"] = target_module
    payload["audit_nonce_sha256"] = audit_nonce_sha256
    payload["load_exts"] = eff_policy.load_exts
    payload["set_exporting_false"] = eff_policy.set_exporting_false
    payload["primary_code"] = dec.primary_code
    payload["violations"] = list(dec.violations)
    norm_findings = []
    for f in dec.findings:
        if isinstance(f, dict):
            f_kind = str(f.get("kind", ""))
            f_decl = str(f.get("decl", f.get("declaration", "")))
            f_detail = str(f.get("detail", ""))
            f_code = f.get("code")
            f_msg = str(f.get("message", ""))
        else:
            f_kind = str(getattr(f, "kind", ""))
            f_decl = str(getattr(f, "decl", getattr(f, "declaration", "")))
            f_detail = str(getattr(f, "detail", ""))
            f_code = getattr(f, "code", None)
            f_msg = str(getattr(f, "message", ""))
        if not f_code:
            f_code = f"REJECT_{f_kind}" if f_kind else "REJECT_POLICY_AUDIT_ERROR"
        norm_findings.append({
            "code": f_code,
            "kind": f_kind,
            "decl": f_decl,
            "detail": f_detail,
            "message": f_msg if f_msg else f"[{f_kind}] {f_decl}: {f_detail}",
            "line": 1,
            "col": 1,
        })
    payload["findings"] = norm_findings
    payload["sealed"] = False
    payload["merkle_root_sha256"] = None
    payload["olean_artifacts"] = []
    payload["kernel_replay_verified"] = False
    payload["kernel_replay_modules"] = []

    if seal_olean and not compiled_oleans:
        unsealed_finding = {
            "code": "REJECT_UNSEALED_OLEAN_ARTIFACT",
            "kind": "UNSEALED_OLEAN_ARTIFACT",
            "decl": target_module,
            "detail": "seal_olean=True requested but no .olean artifacts were available to seal",
            "message": f"[UNSEALED_OLEAN_ARTIFACT] {target_module}: seal_olean=True requested but no .olean artifacts were available to seal",
            "line": 1,
            "col": 1,
        }
        if passed:
            payload["verdict"] = "REJECT"
            payload["passed"] = False
            payload["primary_code"] = "REJECT_UNSEALED_OLEAN_ARTIFACT"
            payload["violations"] = ["REJECT_UNSEALED_OLEAN_ARTIFACT"]
            payload["findings"] = [unsealed_finding]
            return payload
        if dec.saw_ok_sentinel and "REJECT_UNSEALED_OLEAN_ARTIFACT" not in payload["violations"]:
            payload["violations"].append("REJECT_UNSEALED_OLEAN_ARTIFACT")
            payload["findings"].append(unsealed_finding)

    if passed and seal_olean and compiled_oleans:
        compiled_by_mod = {
            _module_name_from_relpath(op.relative_to(proj)): op
            for op in compiled_oleans
        }
        if target_module not in compiled_by_mod:
            payload["verdict"] = "REJECT"
            payload["passed"] = False
            payload["primary_code"] = "REJECT_TARGET_OLEAN_MISSING_FROM_PROJECT"
            payload["violations"] = ["REJECT_TARGET_OLEAN_MISSING_FROM_PROJECT"]
            payload["findings"] = [
                {
                    "code": "REJECT_TARGET_OLEAN_MISSING_FROM_PROJECT",
                    "kind": "TARGET_OLEAN_MISSING_FROM_PROJECT",
                    "decl": target_module,
                    "detail": f"target module '{target_module}' .olean missing from project directory (found: {sorted(compiled_by_mod)})",
                    "message": f"Target module '{target_module}' .olean is missing from project directory; refusing to seal unrelated artifacts.",
                    "line": 1,
                    "col": 1,
                }
            ]
            return payload
        audited_set = set(dec.audited_modules)
        unaudited = sorted(m for m in compiled_by_mod if m not in audited_set)
        if unaudited:
            payload["verdict"] = "REJECT"
            payload["passed"] = False
            payload["primary_code"] = "REJECT_UNAUDITED_OLEAN_IN_SEAL_SCOPE"
            payload["violations"] = ["REJECT_UNAUDITED_OLEAN_IN_SEAL_SCOPE"]
            payload["findings"] = [
                {
                    "code": "REJECT_UNAUDITED_OLEAN_IN_SEAL_SCOPE",
                    "kind": "UNAUDITED_OLEAN_IN_SEAL_SCOPE",
                    "decl": target_module,
                    "detail": f"unaudited .olean modules in project seal scope: {unaudited}",
                    "message": f"Refusing to seal unaudited .olean modules not in target audit closure: {unaudited}",
                    "line": 1,
                    "col": 1,
                }
            ]
            return payload
        missing_from_seal = sorted(m for m in audited_set if m not in compiled_by_mod)
        if missing_from_seal:
            payload["verdict"] = "REJECT"
            payload["passed"] = False
            payload["primary_code"] = "REJECT_MISSING_AUDITED_OLEAN_IN_SEAL_SCOPE"
            payload["violations"] = ["REJECT_MISSING_AUDITED_OLEAN_IN_SEAL_SCOPE"]
            payload["findings"] = [
                {
                    "code": "REJECT_MISSING_AUDITED_OLEAN_IN_SEAL_SCOPE",
                    "kind": "MISSING_AUDITED_OLEAN_IN_SEAL_SCOPE",
                    "decl": target_module,
                    "detail": f"audited .olean modules missing from project seal scope: {missing_from_seal}",
                    "message": f"Refusing partial Merkle seal: audited modules not present in project .olean seal scope: {missing_from_seal}",
                    "line": 1,
                    "col": 1,
                }
            ]
            return payload

    # Run fail-closed C++ leanchecker replay before accepting or sealing pre-existing .olean files
    effective_replay = (not compile_sources) if verify_kernel_replay is None else bool(verify_kernel_replay)
    if passed and effective_replay:
        resolved_lc = _discover_leanchecker_binary(resolved_lean, leanchecker_bin)
        if resolved_lc is None:
            payload["verdict"] = "REJECT"
            payload["passed"] = False
            payload["primary_code"] = "REJECT_LEANCHECKER_MISSING"
            payload["violations"] = ["REJECT_LEANCHECKER_MISSING"]
            payload["findings"] = [
                {
                    "code": "REJECT_LEANCHECKER_MISSING",
                    "kind": "LEANCHECKER_MISSING",
                    "decl": target_module,
                    "detail": "leanchecker binary not found for pre-existing .olean kernel replay",
                    "message": "Refusing --no-compile .olean audit without C++ leanchecker binary (fail-closed).",
                    "line": 1,
                    "col": 1,
                }
            ]
            return payload

        replay_modules: List[str] = [target_module]
        for amod in dec.audited_modules:
            if amod not in replay_modules:
                replay_modules.append(amod)
        for op in sorted(compiled_oleans):
            mod_i = _module_name_from_relpath(op.relative_to(proj))
            if mod_i not in replay_modules:
                replay_modules.append(mod_i)

        replay_env = os.environ.copy()
        lean_bin_dir = str(pathlib.Path(resolved_lean).parent)
        replay_env["PATH"] = f"{lean_bin_dir}{os.pathsep}{replay_env.get('PATH', '')}" if replay_env.get("PATH") else lean_bin_dir
        existing_lp = replay_env.get("LEAN_PATH", "")
        replay_env["LEAN_PATH"] = str(proj) + (f"{os.pathsep}{existing_lp}" if existing_lp else "")

        completed_replays: List[str] = []
        for rmod in replay_modules:
            r_lc, lc_timed_out = _run_subprocess_with_deadline(
                [resolved_lc, rmod],
                env=replay_env,
                deadline=deadline,
                per_call_timeout_sec=per_call_timeout,
                stdin_devnull=True,
            )
            if lc_timed_out or r_lc is None:
                return _build_timeout_rejection(
                    target_module=target_module,
                    interrupted_module=rmod,
                    interrupted_stage="leanchecker_replay",
                    total_timeout_sec=eff_total_budget,
                    start_monotonic=start_monotonic,
                    completed_replay_modules=completed_replays,
                    base_payload=payload,
                )

            if r_lc.returncode != 0:
                lc_err = (r_lc.stderr or r_lc.stdout or f"leanchecker exited with rc={r_lc.returncode}").strip()[:400]
                payload["verdict"] = "REJECT"
                payload["passed"] = False
                payload["primary_code"] = "REJECT_LEANCHECKER_REPLAY"
                payload["violations"] = ["REJECT_LEANCHECKER_REPLAY"]
                payload["leanchecker_rc"] = r_lc.returncode
                payload["findings"] = [
                    {
                        "code": "REJECT_LEANCHECKER_REPLAY",
                        "kind": "LEANCHECKER_REPLAY",
                        "decl": rmod,
                        "detail": f"leanchecker rc={r_lc.returncode}: {lc_err}",
                        "message": f"[LEANCHECKER_REPLAY] {rmod}: C++ leanchecker rejected .olean (rc={r_lc.returncode}): {lc_err}",
                        "line": 1,
                        "col": 1,
                    }
                ]
                return payload

            completed_replays.append(rmod)

        if time.monotonic() >= deadline:
            return _build_timeout_rejection(
                target_module=target_module,
                interrupted_module=replay_modules[-1] if replay_modules else target_module,
                interrupted_stage="leanchecker_replay",
                total_timeout_sec=eff_total_budget,
                start_monotonic=start_monotonic,
                completed_replay_modules=completed_replays,
                base_payload=payload,
            )

        payload["kernel_replay_verified"] = True
        payload["kernel_replay_modules"] = completed_replays
        payload["leanchecker_rc"] = 0

    if passed and seal_olean and compiled_oleans:
        from .rfc6962_olean_merkle import RFC6962MerkleTree, hash_olean_file

        artifacts = []
        for op in sorted(compiled_oleans):
            mod_i = _module_name_from_relpath(op.relative_to(proj))
            if time.monotonic() >= deadline:
                return _build_timeout_rejection(
                    target_module=target_module,
                    interrupted_module=mod_i,
                    interrupted_stage="merkle_seal",
                    total_timeout_sec=eff_total_budget,
                    start_monotonic=start_monotonic,
                    completed_replay_modules=payload.get("kernel_replay_modules"),
                    base_payload=payload,
                )
            artifacts.append(hash_olean_file(op, theorem_id=mod_i))
        if time.monotonic() >= deadline:
            return _build_timeout_rejection(
                target_module=target_module,
                interrupted_module=target_module,
                interrupted_stage="merkle_seal",
                total_timeout_sec=eff_total_budget,
                start_monotonic=start_monotonic,
                completed_replay_modules=payload.get("kernel_replay_modules"),
                base_payload=payload,
            )
        tree = RFC6962MerkleTree.from_olean_artifacts(artifacts)
        if time.monotonic() >= deadline:
            return _build_timeout_rejection(
                target_module=target_module,
                interrupted_module=target_module,
                interrupted_stage="merkle_seal",
                total_timeout_sec=eff_total_budget,
                start_monotonic=start_monotonic,
                completed_replay_modules=payload.get("kernel_replay_modules"),
                base_payload=payload,
            )
        payload["sealed"] = True
        payload["merkle_root_sha256"] = tree.root_hex
        payload["olean_artifacts"] = [
            {
                "module": art.theorem_id,
                "path": str(pathlib.Path(art.olean_path).relative_to(proj)),
                "sha256": art.olean_sha256,
                "size_bytes": pathlib.Path(art.olean_path).stat().st_size,
            }
            for art in artifacts
        ]
    if passed and time.monotonic() >= deadline:
        return _build_timeout_rejection(
            target_module=target_module,
            interrupted_module=target_module,
            interrupted_stage="final_accept",
            total_timeout_sec=eff_total_budget,
            start_monotonic=start_monotonic,
            completed_replay_modules=payload.get("kernel_replay_modules"),
            base_payload=payload,
        )
    return payload
