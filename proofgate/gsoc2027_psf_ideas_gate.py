# SPDX-License-Identifier: MIT
"""Deterministic validator for ProofGate GSoC 2027 PSF Sub-Org Project Ideas & Co-Mentor Roster.

Enforces the structural requirements of https://python-gsoc.org/mentors.html:
  1. Mandatory top-level sub-org template sections (About, Contacting, Getting Started,
     Writing Your GSoC Application, Project Ideas, Proposing Your Own Project Idea).
  2. Minimum difficulty & hour distribution (>= 2 Easy/Beginner, >= 2 Intermediate 175h,
     >= 1 Hard 350h) ordered monotonically from Easy -> Intermediate -> Hard.
  3. Mandatory 6 PSF per-idea fields (Project description, Skills, Difficulty level,
     Related Readings/Links, Potential mentors, Project Length).
  4. Referential integrity of all relative repository links inside docs/GSOC_2027_PROJECT_IDEAS.md.
  5. Honest pre-February 2027 PSF 1st cutoff co-mentor roster (>= 2 external open-source
     co-mentor candidates explicitly marked UNCONFIRMED_CANDIDATE, zero cold-email directive).
  6. Strict KURAL-3 zero ASCII-36 byte hygiene and zero local host-path leaks.
"""
from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import pathlib
import re
import sys
from typing import Dict, List, Optional, Sequence, Tuple

GATE_ID: str = "PG-GSOC2027-PSF-IDEAS-v1.0.0"
FORBIDDEN_HOST_PREFIX: str = "/" + "home" + "/" + "alp"

REQUIRED_TEMPLATE_SECTIONS: Tuple[str, ...] = (
    "About ProofGate",
    "Contacting ProofGate",
    "Getting Started",
    "Writing Your GSoC Application",
    "Project Ideas",
    "Proposing Your Own Project Idea",
)

REQUIRED_IDEA_FIELDS: Tuple[str, ...] = (
    "Project description",
    "Skills",
    "Difficulty level",
    "Related Readings/Links",
    "Potential mentors",
    "Project Length",
)

DIFFICULTY_ORDER: Dict[str, int] = {
    "EASY": 0,
    "INTERMEDIATE": 1,
    "HARD": 2,
}


@dataclasses.dataclass(frozen=True)
class ParsedProjectIdea:
    index: int
    title: str
    difficulty_bucket: str
    hours: int
    present_fields: Tuple[str, ...]


@dataclasses.dataclass(frozen=True)
class IdeasAuditReport:
    gate_id: str
    admitted: bool
    verdict_code: str
    total_ideas: int
    beginner_count: int
    intermediate_175h_count: int
    hard_350h_count: int
    ordered_easiest_to_hardest: bool
    unconfirmed_external_comentor_count: int
    verified_relative_links_count: int
    missing_sections: Tuple[str, ...]
    missing_links: Tuple[str, ...]
    findings: Tuple[str, ...]
    receipt_sha256: str


def _classify_difficulty(raw_value: str) -> Optional[str]:
    upper = raw_value.upper()
    if "EASY" in upper or "BEGINNER" in upper:
        return "EASY"
    if "INTERMEDIATE" in upper:
        return "INTERMEDIATE"
    if "HARD" in upper:
        return "HARD"
    return None


def _extract_hours(raw_value: str) -> Optional[int]:
    match = re.search(r"\b(90|175|350)\s*hours\b", raw_value, flags=re.IGNORECASE)
    if not match:
        return None
    return int(match.group(1))


def parse_project_ideas_markdown(markdown_text: str) -> List[ParsedProjectIdea]:
    ideas_sec_match = re.search(
        r"^##\s+Project Ideas\b(.*?)(?=^##\s+|\Z)",
        markdown_text,
        flags=re.MULTILINE | re.DOTALL,
    )
    if not ideas_sec_match:
        return []
    body = ideas_sec_match.group(1)
    headings = list(re.finditer(r"^###\s+(\d+)\.\s+([^\r\n]+)", body, flags=re.MULTILINE))
    parsed: List[ParsedProjectIdea] = []
    for idx, hm in enumerate(headings):
        start = hm.end()
        end = headings[idx + 1].start() if idx + 1 < len(headings) else len(body)
        chunk = body[start:end]
        present: List[str] = []
        for field in REQUIRED_IDEA_FIELDS:
            if re.search(r"-\s+\*\*" + re.escape(field) + r":\*\*", chunk):
                present.append(field)
        diff_match = re.search(r"-\s+\*\*Difficulty level:\*\*\s*([^\r\n]+)", chunk)
        len_match = re.search(r"-\s+\*\*Project Length:\*\*\s*([^\r\n]+)", chunk)
        diff_bucket = _classify_difficulty(diff_match.group(1)) if diff_match else None
        hours = _extract_hours(len_match.group(1)) if len_match else None
        parsed.append(
            ParsedProjectIdea(
                index=int(hm.group(1)),
                title=hm.group(2).strip(),
                difficulty_bucket=diff_bucket or "UNKNOWN",
                hours=hours if hours is not None else 0,
                present_fields=tuple(present),
            )
        )
    return parsed


def _extract_relative_markdown_links(markdown_text: str) -> List[str]:
    raw_targets = re.findall(r"\[[^\]]+\]\(([^)\s]+)\)", markdown_text)
    rel: List[str] = []
    for target in raw_targets:
        cleaned = target.split("#", 1)[0].strip()
        if not cleaned:
            continue
        if cleaned.startswith(("http://", "https://", "mailto:")):
            continue
        rel.append(cleaned)
    return sorted(set(rel))


def _count_external_comentor_candidates(markdown_text: str) -> int:
    count = 0
    for line in markdown_text.splitlines():
        stripped = line.strip()
        if not stripped.startswith("|"):
            continue
        if "UNCONFIRMED_CANDIDATE" in stripped and "https://github.com/" in stripped:
            if "alpalbayrak91-boop" not in stripped:
                count += 1
    return count


def audit_gsoc2027_ideas_bundle(
    repo_root: pathlib.Path,
    md_rel_path: str = "docs/GSOC_2027_PROJECT_IDEAS.md",
    html_rel_path: str = "docs/gsoc-2027-ideas.html",
) -> IdeasAuditReport:
    findings: List[str] = []
    md_path = repo_root / md_rel_path
    html_path = repo_root / html_rel_path

    if not md_path.is_file():
        findings.append(f"MISSING_MD:{md_rel_path}")
        md_bytes = b""
        md_text = ""
    else:
        md_bytes = md_path.read_bytes()
        md_text = md_bytes.decode("utf-8")

    if not html_path.is_file():
        findings.append(f"MISSING_HTML:{html_rel_path}")
        html_bytes = b""
        html_text = ""
    else:
        html_bytes = html_path.read_bytes()
        html_text = html_bytes.decode("utf-8")

    if md_bytes.count(36) > 0:
        findings.append("KURAL3_CHR36_VIOLATION_MD")
    if html_bytes.count(36) > 0:
        findings.append("KURAL3_CHR36_VIOLATION_HTML")
    if FORBIDDEN_HOST_PREFIX in md_text or FORBIDDEN_HOST_PREFIX in html_text:
        findings.append("OPSEC_HOST_PATH_LEAK")

    missing_sections: List[str] = []
    for sec in REQUIRED_TEMPLATE_SECTIONS:
        pattern = r"^##\s+" + re.escape(sec) + r"\b"
        if not re.search(pattern, md_text, flags=re.MULTILINE):
            missing_sections.append(sec)
    if missing_sections:
        findings.append("MISSING_PSF_SECTIONS:" + ",".join(missing_sections))

    if "ProofGate:" not in md_text or "ProofGate:" not in html_text:
        findings.append("MISSING_SUBORG_TITLE_PREFIX_RULE")

    ideas = parse_project_ideas_markdown(md_text)
    for idea in ideas:
        missing_f = [f for f in REQUIRED_IDEA_FIELDS if f not in idea.present_fields]
        if missing_f:
            findings.append(f"IDEA_{idea.index}_MISSING_FIELDS:" + ",".join(missing_f))
        if idea.difficulty_bucket == "UNKNOWN":
            findings.append(f"IDEA_{idea.index}_UNKNOWN_DIFFICULTY")
        if idea.hours not in (175, 350):
            findings.append(f"IDEA_{idea.index}_INVALID_HOURS:{idea.hours}")

    beginner_count = sum(1 for i in ideas if i.difficulty_bucket == "EASY" and i.hours in (175, 350))
    intermediate_175h_count = sum(
        1 for i in ideas if i.difficulty_bucket == "INTERMEDIATE" and i.hours == 175
    )
    hard_350h_count = sum(1 for i in ideas if i.difficulty_bucket == "HARD" and i.hours == 350)

    if beginner_count < 2:
        findings.append(f"INSUFFICIENT_BEGINNER_IDEAS:{beginner_count}")
    if intermediate_175h_count < 2:
        findings.append(f"INSUFFICIENT_INTERMEDIATE_175H_IDEAS:{intermediate_175h_count}")
    if hard_350h_count < 1:
        findings.append(f"INSUFFICIENT_HARD_350H_IDEAS:{hard_350h_count}")

    ranks = [DIFFICULTY_ORDER.get(i.difficulty_bucket, 99) for i in ideas]
    ordered = bool(ideas) and ranks == sorted(ranks)
    if not ordered:
        findings.append("IDEAS_NOT_ORDERED_EASIEST_TO_HARDEST")

    rel_links = _extract_relative_markdown_links(md_text)
    missing_links: List[str] = []
    if md_path.is_file():
        base_dir = md_path.parent
        for rel in rel_links:
            resolved = (base_dir / rel).resolve()
            if not resolved.exists():
                missing_links.append(rel)
    if missing_links:
        findings.append("BROKEN_RELATIVE_LINKS:" + ",".join(missing_links))

    comentor_count = _count_external_comentor_candidates(md_text)
    if comentor_count < 2:
        findings.append(f"INSUFFICIENT_EXTERNAL_COMENTOR_CANDIDATES:{comentor_count}")
    if "zero cold email" not in md_text.lower() and "no cold email" not in md_text.lower():
        findings.append("MISSING_NO_COLD_EMAIL_GUARD")

    admitted = len(findings) == 0
    verdict = "PSF_SUBORG_IDEAS_READY" if admitted else "PSF_SUBORG_IDEAS_REJECT"
    canonical_payload = {
        "admitted": admitted,
        "beginner_count": beginner_count,
        "findings": findings,
        "gate_id": GATE_ID,
        "hard_350h_count": hard_350h_count,
        "intermediate_175h_count": intermediate_175h_count,
        "missing_links": missing_links,
        "missing_sections": missing_sections,
        "ordered_easiest_to_hardest": ordered,
        "total_ideas": len(ideas),
        "unconfirmed_external_comentor_count": comentor_count,
        "verdict_code": verdict,
        "verified_relative_links_count": len(rel_links) - len(missing_links),
    }
    raw = json.dumps(canonical_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(raw).hexdigest()

    return IdeasAuditReport(
        gate_id=GATE_ID,
        admitted=admitted,
        verdict_code=verdict,
        total_ideas=len(ideas),
        beginner_count=beginner_count,
        intermediate_175h_count=intermediate_175h_count,
        hard_350h_count=hard_350h_count,
        ordered_easiest_to_hardest=ordered,
        unconfirmed_external_comentor_count=comentor_count,
        verified_relative_links_count=len(rel_links) - len(missing_links),
        missing_sections=tuple(missing_sections),
        missing_links=tuple(missing_links),
        findings=tuple(findings),
        receipt_sha256=digest,
    )


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Audit ProofGate GSoC 2027 PSF Sub-Org Ideas bundle.")
    parser.add_argument("--repo-root", default=".", help="Repository root directory.")
    parser.add_argument("--self-test", action="store_true", help="Run audit on current repository root.")
    args = parser.parse_args(argv)

    root = pathlib.Path(args.repo_root).resolve()
    if args.self_test and not (root / "docs" / "GSOC_2027_PROJECT_IDEAS.md").is_file():
        root = pathlib.Path(__file__).resolve().parent.parent

    report = audit_gsoc2027_ideas_bundle(root)
    payload = dataclasses.asdict(report)
    out = json.dumps(payload, indent=2, sort_keys=True)
    if out.encode("utf-8").count(36) > 0:
        raise RuntimeError("ASCII-36 violation in serialized report")
    print(out)
    return 0 if report.admitted else 1


if __name__ == "__main__":
    sys.exit(main())
