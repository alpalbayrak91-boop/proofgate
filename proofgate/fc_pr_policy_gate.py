# SPDX-License-Identifier: MIT
"""PR policy gate for google-deepmind/formal-conjectures (CONTRIBUTING.md).

Zero external dependencies (Python standard library only).
Checks Lean 4 files and unified diffs against formal-conjectures PR rules:
- Long inline proof limit (25-50 lines; CONTRIBUTING.md L064-L073)
- FormalConjecturesForMathlib exemption (CONTRIBUTING.md L072-L073)
- Preservation of `by sorry` for external Palomar proofs (CONTRIBUTING.md L275-L278)
- `@[formal_proof using <kind> at "<url>"]` attribute and Palomar URL shape
  (CONTRIBUTING.md L083-L088, L253-L279)
- `type_of%` signature-preservation check extraction and optional enforcement
- Forbidden axiom and kernel escape tokens (`sorryAx`, `Lean.ofReduceBool`,
  `Lean.trustCompiler`, `native_decide`, `axiom `; CONTRIBUTING.md L390-L391)
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re
import sys
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

DEFAULT_SOFT_PROOF_LINE_LIMIT = 25
DEFAULT_HARD_PROOF_LINE_LIMIT = 50

VALID_FORMAL_PROOF_KINDS = ("formal_conjectures", "lean4", "other_system")
MATHLIB_EXEMPT_PREFIX = "FormalConjecturesForMathlib/"
PALOMAR_URL_RE = re.compile(
    r"^https://palomar-registry\.org/entry\.html\?id=[A-Za-z0-9._-]+(?:&version=[0-9]+)?\Z"
)

FORBIDDEN_TOKEN_SPECS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("Lean.trustCompiler", re.compile(r"\bLean\.trustCompiler\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom ", re.compile(r"(?:^|[\s;])axiom\s+")),
)

DECL_HEADER_RE = re.compile(
    r"^[ \t]*(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
    r"(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)",
    re.MULTILINE,
)

BOUNDARY_LINE_RE = re.compile(
    r"^[ \t]*(?:"
    r"@\[|"
    r"set_option\b|"
    r"(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|example)\b|"
    r"namespace\b|end\b|section\b|open\b|variable\b|#"
    r")"
)

CATEGORY_RE = re.compile(
    r"\bcategory\s+(research\s+open|research\s+solved|textbook|API|test)\b"
)
FORMAL_PROOF_RE = re.compile(
    r'\bformal_proof\s+using\s+([A-Za-z0-9_]+)\s+at\s+"([^"]+)"',
    re.DOTALL,
)
PALOMAR_LINTER_DISABLE_RE = re.compile(
    r"set_option\s+linter\.style\.formal_proof_palomar\s+false\s+in\b"
)
TYPE_OF_RE = re.compile(r"\btype_of%\s+@?([A-Za-z_][A-Za-z0-9_.']*)")
BARE_TYPE_OF_RE = re.compile(r"\btype_of%")


@dataclass(frozen=True)
class PolicyViolation:
    code: str
    severity: str
    file_path: str
    declaration: Optional[str]
    line: int
    message: str
    rule_ref: str


@dataclass(frozen=True)
class DeclarationAudit:
    name: str
    kind: str
    start_line: int
    end_line: int
    category: Optional[str]
    formal_proof_kind: Optional[str]
    formal_proof_url: Optional[str]
    palomar_linter_disabled: bool
    preserves_by_sorry: bool
    proof_line_count: int
    non_empty_proof_line_count: int
    has_type_of: bool
    type_of_targets: Tuple[str, ...]
    is_mathlib_exempt: bool


@dataclass(frozen=True)
class FilePolicyReport:
    file_path: str
    passed: bool
    declarations: Tuple[DeclarationAudit, ...]
    violations: Tuple[PolicyViolation, ...]
    forbidden_tokens: Tuple[str, ...]
    type_of_targets: Tuple[str, ...]
    max_proof_lines: int
    total_added_lines: Optional[int] = None


@dataclass(frozen=True)
class PRPolicyReport:
    passed: bool
    files: Tuple[FilePolicyReport, ...]
    error_count: int
    warning_count: int
    summary: str


def mask_lean_source(source: str, *, mask_strings: bool = False) -> str:
    """Replace Lean comments (and optionally string literals) with spaces."""
    out: List[str] = []
    n = len(source)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                if mask_strings:
                    out.append(" " if nxt != "\n" else " \n")
                    if nxt != "\n":
                        out.append(" ")
                else:
                    out.append(ch)
                    out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" " if mask_strings else ch)
                i += 1
                continue
            if mask_strings:
                out.append("\n" if ch == "\n" else " ")
            else:
                out.append(ch)
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" " if mask_strings else ch)
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def is_mathlib_exempt_path(file_path: str) -> bool:
    normalized = file_path.replace("\\", "/").lstrip("./")
    return (
        normalized.startswith(MATHLIB_EXEMPT_PREFIX)
        or ("/" + MATHLIB_EXEMPT_PREFIX) in normalized
    )


def _extract_preceding_metadata(lines: Sequence[str], decl_line_idx: int) -> Tuple[
    Optional[str], Optional[str], Optional[str], bool
]:
    collected: List[str] = []
    idx = decl_line_idx - 1
    while idx >= 0:
        raw = lines[idx]
        stripped = raw.strip()
        if not stripped:
            idx -= 1
            continue
        if (
            stripped.startswith("@[")
            or stripped.startswith("set_option ")
            or stripped.startswith('"')
            or stripped.endswith("]")
            or "formal_proof" in stripped
            or "category" in stripped
            or "AMS" in stripped
        ):
            collected.append(raw)
            idx -= 1
            continue
        break

    meta_block = "\n".join(reversed(collected))
    cat_match = CATEGORY_RE.search(meta_block)
    category = re.sub(r"\s+", " ", cat_match.group(1)) if cat_match else None

    fp_match = FORMAL_PROOF_RE.search(meta_block)
    fp_kind = fp_match.group(1) if fp_match else None
    fp_url = fp_match.group(2) if fp_match else None

    linter_disabled = bool(PALOMAR_LINTER_DISABLE_RE.search(meta_block))
    return category, fp_kind, fp_url, linter_disabled


def _find_decl_end_line(lines: Sequence[str], start_idx: int) -> int:
    n = len(lines)
    for idx in range(start_idx + 1, n):
        line = lines[idx]
        if not line.strip():
            continue
        if line[0] not in (" ", "\t") and BOUNDARY_LINE_RE.match(line):
            return idx
    return n


def _measure_proof_body(decl_text: str) -> Tuple[bool, int, int]:
    assign_idx = decl_text.find(":=")
    if assign_idx == -1:
        return False, 0, 0

    body = decl_text[assign_idx + 2 :]
    if re.fullmatch(r"\s*(?:by\s+)?sorry\s*", body):
        return True, 1, 1

    body_stripped = body.lstrip()
    if body_stripped.startswith("by"):
        rest = body_stripped[2:]
        if not rest or rest[0].isspace():
            body = rest

    raw_lines = body.splitlines()
    while raw_lines and not raw_lines[0].strip():
        raw_lines.pop(0)
    while raw_lines and not raw_lines[-1].strip():
        raw_lines.pop()

    non_empty = [ln for ln in raw_lines if ln.strip()]
    return False, len(raw_lines), len(non_empty)


def extract_declarations(source: str, file_path: str) -> List[DeclarationAudit]:
    no_comments = mask_lean_source(source, mask_strings=False)
    lines = no_comments.splitlines()
    exempt = is_mathlib_exempt_path(file_path)
    audits: List[DeclarationAudit] = []

    for idx, line in enumerate(lines):
        match = DECL_HEADER_RE.match(line)
        if not match:
            continue
        kind = match.group(1)
        name = match.group(2)
        end_idx = _find_decl_end_line(lines, idx)
        decl_text = "\n".join(lines[idx:end_idx])
        category, fp_kind, fp_url, linter_disabled = _extract_preceding_metadata(
            lines, idx
        )
        preserves_sorry, proof_lines, non_empty_lines = _measure_proof_body(decl_text)
        targets = tuple(TYPE_OF_RE.findall(decl_text))
        audits.append(
            DeclarationAudit(
                name=name,
                kind=kind,
                start_line=idx + 1,
                end_line=end_idx,
                category=category,
                formal_proof_kind=fp_kind,
                formal_proof_url=fp_url,
                palomar_linter_disabled=linter_disabled,
                preserves_by_sorry=preserves_sorry,
                proof_line_count=proof_lines,
                non_empty_proof_line_count=non_empty_lines,
                has_type_of=bool(BARE_TYPE_OF_RE.search(decl_text)),
                type_of_targets=targets,
                is_mathlib_exempt=exempt,
            )
        )
    return audits


def scan_forbidden_tokens(
    source: str, file_path: str
) -> Tuple[List[PolicyViolation], Tuple[str, ...]]:
    masked = mask_lean_source(source, mask_strings=True)
    violations: List[PolicyViolation] = []
    found: List[str] = []

    for line_no, line in enumerate(masked.splitlines(), start=1):
        for label, pattern in FORBIDDEN_TOKEN_SPECS:
            if pattern.search(line):
                found.append(label)
                violations.append(
                    PolicyViolation(
                        code="FORBIDDEN_AXIOM_OR_ESCAPE",
                        severity="ERROR",
                        file_path=file_path,
                        declaration=None,
                        line=line_no,
                        message=f"Forbidden axiom/escape token detected: {label.strip()}",
                        rule_ref="CONTRIBUTING.md L390-L391",
                    )
                )
    return violations, tuple(dict.fromkeys(found))


def analyze_lean_source(
    source: str,
    file_path: str = "<memory>.lean",
    *,
    soft_limit: int = DEFAULT_SOFT_PROOF_LINE_LIMIT,
    hard_limit: int = DEFAULT_HARD_PROOF_LINE_LIMIT,
    require_type_of: bool = False,
    total_added_lines: Optional[int] = None,
) -> FilePolicyReport:
    declarations = extract_declarations(source, file_path)
    violations, forbidden_tokens = scan_forbidden_tokens(source, file_path)

    no_comments = mask_lean_source(source, mask_strings=False)
    file_type_of_targets = tuple(TYPE_OF_RE.findall(no_comments))
    has_any_type_of = bool(BARE_TYPE_OF_RE.search(no_comments))

    if has_any_type_of and not file_type_of_targets:
        violations.append(
            PolicyViolation(
                code="MALFORMED_TYPE_OF_CHECK",
                severity="ERROR",
                file_path=file_path,
                declaration=None,
                line=1,
                message="Found `type_of%` without a valid target declaration identifier.",
                rule_ref="ProofGate type_of% integrity check",
            )
        )
    if require_type_of and not file_type_of_targets:
        violations.append(
            PolicyViolation(
                code="MISSING_TYPE_OF_CHECK",
                severity="ERROR",
                file_path=file_path,
                declaration=None,
                line=1,
                message="Expected `type_of% <theorem>` signature check but none was found.",
                rule_ref="ProofGate type_of% integrity check",
            )
        )

    max_proof_lines = 0
    for decl in declarations:
        if not decl.preserves_by_sorry:
            max_proof_lines = max(max_proof_lines, decl.non_empty_proof_line_count)

        if not decl.is_mathlib_exempt and not decl.preserves_by_sorry:
            if decl.non_empty_proof_line_count > hard_limit:
                violations.append(
                    PolicyViolation(
                        code="LONG_INLINE_PROOF_REJECTED",
                        severity="ERROR",
                        file_path=file_path,
                        declaration=decl.name,
                        line=decl.start_line,
                        message=(
                            f"Inline proof for `{decl.name}` has "
                            f"{decl.non_empty_proof_line_count} non-empty lines "
                            f"(hard limit: {hard_limit}). Host externally, link via "
                            f"`formal_proof using lean4 at Palomar`, and keep `by sorry`."
                        ),
                        rule_ref="CONTRIBUTING.md L067-L071",
                    )
                )
            elif decl.non_empty_proof_line_count > soft_limit:
                violations.append(
                    PolicyViolation(
                        code="PROOF_NEAR_LINE_LIMIT",
                        severity="WARNING",
                        file_path=file_path,
                        declaration=decl.name,
                        line=decl.start_line,
                        message=(
                            f"Inline proof for `{decl.name}` has "
                            f"{decl.non_empty_proof_line_count} non-empty lines "
                            f"(recommended short proof threshold: {soft_limit}-{hard_limit})."
                        ),
                        rule_ref="CONTRIBUTING.md L067-L068",
                    )
                )

        if decl.formal_proof_kind is not None:
            if decl.formal_proof_kind not in VALID_FORMAL_PROOF_KINDS:
                violations.append(
                    PolicyViolation(
                        code="INVALID_FORMAL_PROOF_KIND",
                        severity="ERROR",
                        file_path=file_path,
                        declaration=decl.name,
                        line=decl.start_line,
                        message=(
                            f"Invalid `formal_proof` kind `{decl.formal_proof_kind}` "
                            f"on `{decl.name}`; expected one of {VALID_FORMAL_PROOF_KINDS}."
                        ),
                        rule_ref="CONTRIBUTING.md L259-L265",
                    )
                )

            if (
                decl.category == "research solved"
                and not decl.palomar_linter_disabled
                and (
                    decl.formal_proof_url is None
                    or not PALOMAR_URL_RE.match(decl.formal_proof_url)
                )
            ):
                violations.append(
                    PolicyViolation(
                        code="INVALID_PALOMAR_URL",
                        severity="ERROR",
                        file_path=file_path,
                        declaration=decl.name,
                        line=decl.start_line,
                        message=(
                            f"`research solved` declaration `{decl.name}` must link to a "
                            f"Palomar entry (`https://palomar-registry.org/entry.html?id=...`), "
                            f"got `{decl.formal_proof_url}`."
                        ),
                        rule_ref="CONTRIBUTING.md L267-L271",
                    )
                )

            if (
                decl.formal_proof_kind in ("lean4", "other_system")
                and not decl.is_mathlib_exempt
                and not decl.preserves_by_sorry
                and decl.non_empty_proof_line_count > hard_limit
            ):
                violations.append(
                    PolicyViolation(
                        code="EXTERNAL_PROOF_MUST_KEEP_BY_SORRY",
                        severity="ERROR",
                        file_path=file_path,
                        declaration=decl.name,
                        line=decl.start_line,
                        message=(
                            f"Externally linked proof `{decl.name}` should preserve `by sorry` "
                            f"in formal-conjectures instead of inlining "
                            f"{decl.non_empty_proof_line_count} lines."
                        ),
                        rule_ref="CONTRIBUTING.md L067-L071, L275-L278",
                    )
                )

            if decl.formal_proof_kind == "formal_conjectures" and decl.preserves_by_sorry:
                violations.append(
                    PolicyViolation(
                        code="INLINE_PROOF_MISSING_FOR_LOCAL_TAG",
                        severity="ERROR",
                        file_path=file_path,
                        declaration=decl.name,
                        line=decl.start_line,
                        message=(
                            f"Declaration `{decl.name}` uses `formal_proof using "
                            f"formal_conjectures` but still has `by sorry`."
                        ),
                        rule_ref="CONTRIBUTING.md L261",
                    )
                )

    passed = not any(v.severity == "ERROR" for v in violations)
    return FilePolicyReport(
        file_path=file_path,
        passed=passed,
        declarations=tuple(declarations),
        violations=tuple(violations),
        forbidden_tokens=forbidden_tokens,
        type_of_targets=file_type_of_targets,
        max_proof_lines=max_proof_lines,
        total_added_lines=total_added_lines,
    )


def parse_unified_diff(diff_text: str) -> Dict[str, Tuple[str, int]]:
    files: Dict[str, Tuple[List[str], int]] = {}
    current_path: Optional[str] = None
    in_hunk = False

    for raw_line in diff_text.splitlines():
        if raw_line.startswith("+++ "):
            path_token = raw_line[4:].strip().split("\t", 1)[0]
            if path_token.startswith("b/"):
                path_token = path_token[2:]
            if path_token == "/dev/null" or not path_token.endswith(".lean"):
                current_path = None
                in_hunk = False
            else:
                current_path = path_token
                files.setdefault(current_path, ([], 0))
                in_hunk = False
            continue
        if raw_line.startswith("--- ") or raw_line.startswith("diff --git "):
            in_hunk = False
            continue
        if raw_line.startswith("@@ "):
            in_hunk = True
            continue
        if not in_hunk or current_path is None:
            continue
        if raw_line.startswith("+"):
            buf, added = files[current_path]
            buf.append(raw_line[1:])
            files[current_path] = (buf, added + 1)
        elif raw_line.startswith(" "):
            buf, added = files[current_path]
            buf.append(raw_line[1:])
            files[current_path] = (buf, added)
        elif raw_line.startswith("-") or raw_line.startswith("\\ No newline"):
            continue

    return {path: ("\n".join(buf), added) for path, (buf, added) in files.items()}


def evaluate_pr_files(
    files: Mapping[str, str],
    *,
    soft_limit: int = DEFAULT_SOFT_PROOF_LINE_LIMIT,
    hard_limit: int = DEFAULT_HARD_PROOF_LINE_LIMIT,
    require_type_of: bool = False,
    added_line_counts: Optional[Mapping[str, int]] = None,
) -> PRPolicyReport:
    reports: List[FilePolicyReport] = []
    for path, content in files.items():
        if not path.endswith(".lean"):
            continue
        added = added_line_counts.get(path) if added_line_counts else None
        reports.append(
            analyze_lean_source(
                content,
                path,
                soft_limit=soft_limit,
                hard_limit=hard_limit,
                require_type_of=require_type_of,
                total_added_lines=added,
            )
        )

    error_count = sum(
        1 for r in reports for v in r.violations if v.severity == "ERROR"
    )
    warning_count = sum(
        1 for r in reports for v in r.violations if v.severity == "WARNING"
    )
    passed = error_count == 0
    status = "PASS" if passed else "FAIL"
    summary = (
        f"{status}: audited {len(reports)} Lean file(s), "
        f"{error_count} error(s), {warning_count} warning(s)."
    )
    return PRPolicyReport(
        passed=passed,
        files=tuple(reports),
        error_count=error_count,
        warning_count=warning_count,
        summary=summary,
    )


def analyze_unified_diff(
    diff_text: str,
    *,
    soft_limit: int = DEFAULT_SOFT_PROOF_LINE_LIMIT,
    hard_limit: int = DEFAULT_HARD_PROOF_LINE_LIMIT,
    require_type_of: bool = False,
) -> PRPolicyReport:
    parsed = parse_unified_diff(diff_text)
    sources = {path: content for path, (content, _added) in parsed.items()}
    added_counts = {path: added for path, (_content, added) in parsed.items()}
    return evaluate_pr_files(
        sources,
        soft_limit=soft_limit,
        hard_limit=hard_limit,
        require_type_of=require_type_of,
        added_line_counts=added_counts,
    )


def report_to_json(report: PRPolicyReport) -> str:
    return json.dumps(asdict(report), indent=2, ensure_ascii=False)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="formal-conjectures CONTRIBUTING.md PR policy gate"
    )
    parser.add_argument("files", nargs="*", help="Lean files to audit")
    parser.add_argument("--diff", help="Path to unified git diff file")
    parser.add_argument("--hard-limit", type=int, default=DEFAULT_HARD_PROOF_LINE_LIMIT)
    parser.add_argument("--soft-limit", type=int, default=DEFAULT_SOFT_PROOF_LINE_LIMIT)
    parser.add_argument("--require-type-of", action="store_true")
    args = parser.parse_args(argv)

    if args.diff:
        diff_text = Path(args.diff).read_text(encoding="utf-8")
        report = analyze_unified_diff(
            diff_text,
            soft_limit=args.soft_limit,
            hard_limit=args.hard_limit,
            require_type_of=args.require_type_of,
        )
    else:
        file_map = {
            f: Path(f).read_text(encoding="utf-8") for f in args.files
        }
        report = evaluate_pr_files(
            file_map,
            soft_limit=args.soft_limit,
            hard_limit=args.hard_limit,
            require_type_of=args.require_type_of,
        )
    print(report_to_json(report))
    return 0 if report.passed else 1


if __name__ == "__main__":
    sys.exit(main())
