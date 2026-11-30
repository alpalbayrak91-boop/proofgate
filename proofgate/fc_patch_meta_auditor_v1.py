"""4-Gate Pre-Build Meta-Auditor for google-deepmind/formal-conjectures PR patches.

Enforces INV-FC-01..04 prior to running `lake --wfail build`:
- INV-FC-01 (no_duplicate_decl): Rejects duplicate declaration names across public/private scopes.
- INV-FC-02 (category_and_ams_attributes): Enforces CategoryLinter, AMSLinter,
  CategoryDocstringLinter, and check_category_warnings (`research_open_with_proof`).
- INV-FC-03 (gh007_and_style_100col): Enforces GitHub noreply email (GH007), <=100 column lines,
  and namespace containment.
- INV-FC-04 (sorry_delta_and_forbidden_tokens): Enforces strict sorry count reduction and rejects
  forbidden soundness bypass tokens (`admit`, `native_decide`, `sorryAx`, `set_option linter.*`).
"""

from __future__ import annotations

from dataclasses import dataclass
import re

VALID_CATEGORIES = frozenset(
    {"research open", "research solved", "textbook", "API", "test"}
)
DOCSTRING_REQUIRED_CATEGORIES = frozenset(
    {"research open", "research solved", "textbook"}
)

FORBIDDEN_BYPASS_RE = re.compile(
    r"\b(?:admit|native_decide|sorryAx|implemented_by|extern|unsafe|"
    r"Lean\.ofReduceBool|Lean\.trustCompiler|debug\.skipKernelTC)\b|"
    r"^\s*axiom\s+|"
    r"set_option\s+linter\.[A-Za-z0-9_.]+\s+false",
    re.MULTILINE,
)

SORRY_TOKEN_RE = re.compile(r"\bsorry\b")

DECL_HEAD_RE = re.compile(
    r"^(?P<private>private\s+)?(?P<kind>theorem|lemma|def|noncomputable\s+def|example)\s+"
    r"(?P<name>[A-Za-z0-9_'.]+)?",
    re.MULTILINE,
)

CATEGORY_ATTR_RE = re.compile(
    r"\bcategory\s+(research\s+open|research\s+solved|textbook|API|test)\b"
)
AMS_ATTR_RE = re.compile(r"\bAMS\b([^,\]]*)")


@dataclass(frozen=True)
class DeclAuditRecord:
    kind: str
    name: str
    is_private: bool
    categories: tuple[str, ...]
    ams_groups: tuple[tuple[str, ...], ...]
    has_docstring: bool
    has_sorry: bool
    in_namespace: bool
    line_no: int


@dataclass(frozen=True)
class AuditVerdict:
    passed: bool
    gate_results: dict[str, bool]
    violations: tuple[str, ...]
    upstream_sorry_count: int
    patched_sorry_count: int
    max_line_cols: int
    decl_count: int


def strip_comments_and_docstrings_keep_lines(lean_src: str) -> str:
    """Replaces block comments `/- ... -/` and line comments `-- ...` with spaces/newlines."""
    out: list[str] = []
    i = 0
    n = len(lean_src)
    depth = 0
    nl = chr(10)
    while i < n:
        if depth == 0 and lean_src.startswith("--", i):
            while i < n and lean_src[i] != nl:
                out.append(" ")
                i += 1
        elif lean_src.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth > 0 and lean_src.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        else:
            ch = lean_src[i]
            out.append(nl if ch == nl else (" " if depth > 0 else ch))
            i += 1
    return "".join(out)


def count_code_sorries(lean_src: str) -> int:
    code_only = strip_comments_and_docstrings_keep_lines(lean_src)
    return len(SORRY_TOKEN_RE.findall(code_only))


def parse_declarations(lean_src: str) -> list[DeclAuditRecord]:
    """Extracts top-level declarations together with preceding docstrings/attributes."""
    nl = chr(10)
    lines = lean_src.splitlines()
    code_lines = strip_comments_and_docstrings_keep_lines(lean_src).splitlines()

    ns_depth = 0
    ns_at_line: list[int] = []
    for cl in code_lines:
        stripped = cl.strip()
        if stripped.startswith("namespace "):
            ns_depth += 1
        elif stripped.startswith("end "):
            ns_depth = max(0, ns_depth - 1)
        ns_at_line.append(ns_depth)

    decl_starts: list[tuple[int, bool, str, str]] = []
    for idx, cl in enumerate(code_lines):
        m = DECL_HEAD_RE.match(cl)
        if m:
            is_priv = bool(m.group("private"))
            kind_raw = " ".join(m.group("kind").split())
            kind = "def" if "def" in kind_raw else kind_raw
            name = m.group("name") or f"<example@{idx + 1}>"
            decl_starts.append((idx, is_priv, kind, name))

    records: list[DeclAuditRecord] = []
    for pos, (line_idx, is_priv, kind, name) in enumerate(decl_starts):
        prev_end = decl_starts[pos - 1][0] + 1 if pos > 0 else 0
        next_start = decl_starts[pos + 1][0] if pos + 1 < len(decl_starts) else len(lines)

        mod_start = line_idx
        j = line_idx - 1
        in_doc = False
        while j >= prev_end:
            raw_s = lines[j].strip()
            if in_doc:
                mod_start = j
                if raw_s.startswith("/--"):
                    in_doc = False
                j -= 1
                continue
            if not raw_s:
                break
            if raw_s.startswith("@[ ".strip()) or raw_s.endswith("]"):
                mod_start = j
                j -= 1
                continue
            if raw_s.endswith("-/"):
                mod_start = j
                if not raw_s.startswith("/--"):
                    in_doc = True
                j -= 1
                continue
            break

        modifier_raw = nl.join(lines[mod_start:line_idx])
        modifier_code = nl.join(code_lines[mod_start:line_idx])
        has_doc = "/--" in modifier_raw

        cats = tuple(CATEGORY_ATTR_RE.findall(modifier_code))
        ams_groups: list[tuple[str, ...]] = []
        for ams_m in AMS_ATTR_RE.finditer(modifier_code):
            nums = tuple(tok for tok in ams_m.group(1).split() if tok)
            ams_groups.append(nums)

        body_end = next_start
        k = next_start - 1
        in_next_doc = False
        while k > line_idx:
            rs = lines[k].strip()
            if in_next_doc:
                body_end = k
                if rs.startswith("/--"):
                    in_next_doc = False
                k -= 1
                continue
            if rs.startswith("@["):
                body_end = k
                k -= 1
                continue
            if rs.endswith("-/"):
                body_end = k
                if not rs.startswith("/--"):
                    in_next_doc = True
                k -= 1
                continue
            break

        body_code = nl.join(code_lines[line_idx:body_end])
        has_sorry = bool(SORRY_TOKEN_RE.search(body_code))
        in_ns = ns_at_line[line_idx] > 0 or "." in name

        records.append(
            DeclAuditRecord(
                kind=kind,
                name=name,
                is_private=is_priv,
                categories=cats,
                ams_groups=tuple(ams_groups),
                has_docstring=has_doc,
                has_sorry=has_sorry,
                in_namespace=in_ns,
                line_no=line_idx + 1,
            )
        )
    return records


def extract_patch_author_email(patch_text: str) -> str | None:
    for line in patch_text.splitlines()[:10]:
        if line.startswith("From: "):
            m = re.search(r"<([^>]+)>", line)
            return m.group(1) if m else line[len("From: ") :].strip()
    return None


def audit_fc_patch(
    upstream_lean: str,
    patched_lean: str,
    patch_text: str,
    require_noreply: bool = True,
    max_cols: int = 100,
) -> AuditVerdict:
    violations: list[str] = []
    decls = parse_declarations(patched_lean)

    g1_ok = True
    seen_names: dict[str, int] = {}
    for d in decls:
        if d.kind == "example":
            continue
        if d.name in seen_names:
            g1_ok = False
            violations.append(
                f"INV-FC-01: Duplicate declaration '{d.name}' at line {d.line_no} "
                f"(previously declared at line {seen_names[d.name]})"
            )
        else:
            seen_names[d.name] = d.line_no

    g2_ok = True
    for d in decls:
        if d.kind in ("theorem", "lemma", "example"):
            if len(d.categories) == 0:
                g2_ok = False
                violations.append(
                    f"INV-FC-02: Missing @[category ...] attribute on {d.kind} '{d.name}' (line {d.line_no})"
                )
            elif len(d.categories) > 1:
                g2_ok = False
                violations.append(
                    f"INV-FC-02: Duplicate @[category ...] attribute on {d.kind} '{d.name}' (line {d.line_no})"
                )
            else:
                cat = d.categories[0]
                if cat not in VALID_CATEGORIES:
                    g2_ok = False
                    violations.append(f"INV-FC-02: Invalid category '{cat}' on '{d.name}'")
                if cat == "research open" and not d.has_sorry and d.kind != "example":
                    g2_ok = False
                    violations.append(
                        f"INV-FC-02: Blocking research_open_with_proof on '{d.name}' (line {d.line_no})"
                    )
                if cat in DOCSTRING_REQUIRED_CATEGORIES and not d.has_docstring and d.kind in ("theorem", "lemma"):
                    g2_ok = False
                    violations.append(
                        f"INV-FC-02: Missing docstring for category '{cat}' on '{d.name}' (line {d.line_no})"
                    )

            if len(d.ams_groups) == 0:
                g2_ok = False
                violations.append(
                    f"INV-FC-02: Missing @[AMS ...] attribute on {d.kind} '{d.name}' (line {d.line_no})"
                )
            elif len(d.ams_groups) > 1:
                g2_ok = False
                violations.append(
                    f"INV-FC-02: Multiple AMS tags on '{d.name}' (line {d.line_no}); combine into single AMS tag"
                )
            else:
                nums = d.ams_groups[0]
                if len(nums) == 0:
                    g2_ok = False
                    violations.append(f"INV-FC-02: Empty AMS tag on '{d.name}' (line {d.line_no})")
                else:
                    parsed_ints: list[int] = []
                    for tok in nums:
                        if (len(tok) > 1 and tok.startswith("0")) or not tok.isdigit():
                            g2_ok = False
                            violations.append(
                                f"INV-FC-02: Invalid or zero-padded AMS subject '{tok}' on '{d.name}'"
                            )
                        else:
                            parsed_ints.append(int(tok))
                    if len(parsed_ints) == len(nums):
                        if parsed_ints != sorted(set(parsed_ints)):
                            g2_ok = False
                            violations.append(
                                f"INV-FC-02: Unsorted or duplicate AMS subjects {nums} on '{d.name}'"
                            )
        elif d.kind == "def":
            if "research open" in d.categories and not d.has_sorry:
                g2_ok = False
                violations.append(
                    f"INV-FC-02: research open definition '{d.name}' has no sorry (line {d.line_no})"
                )

    g3_ok = True
    email = extract_patch_author_email(patch_text)
    if require_noreply:
        if not email or not email.endswith("@users.noreply.github.com"):
            g3_ok = False
            violations.append(
                f"INV-FC-03: Author email '{email}' is not a GitHub noreply address (GH007 risk)"
            )

    patched_lines = patched_lean.splitlines()
    observed_max_cols = max((len(l) for l in patched_lines), default=0)
    for idx, line in enumerate(patched_lines, start=1):
        if len(line) > max_cols:
            g3_ok = False
            violations.append(
                f"INV-FC-03: Line {idx} has {len(line)} columns (> {max_cols})"
            )

    for d in decls:
        if not d.in_namespace:
            g3_ok = False
            violations.append(
                f"INV-FC-03: Declaration '{d.name}' at line {d.line_no} is outside any namespace"
            )

    g4_ok = True
    up_sorries = count_code_sorries(upstream_lean)
    pat_sorries = count_code_sorries(patched_lean)
    if not (pat_sorries < up_sorries):
        g4_ok = False
        violations.append(
            f"INV-FC-04: Expected strict sorry reduction, got {up_sorries} -> {pat_sorries}"
        )

    code_only_patched = strip_comments_and_docstrings_keep_lines(patched_lean)
    for bm in FORBIDDEN_BYPASS_RE.finditer(code_only_patched):
        g4_ok = False
        violations.append(f"INV-FC-04: Forbidden soundness bypass token '{bm.group(0).strip()}'")

    gates = {
        "INV-FC-01": g1_ok,
        "INV-FC-02": g2_ok,
        "INV-FC-03": g3_ok,
        "INV-FC-04": g4_ok,
    }
    return AuditVerdict(
        passed=g1_ok and g2_ok and g3_ok and g4_ok,
        gate_results=gates,
        violations=tuple(violations),
        upstream_sorry_count=up_sorries,
        patched_sorry_count=pat_sorries,
        max_line_cols=observed_max_cols,
        decl_count=len(decls),
    )
