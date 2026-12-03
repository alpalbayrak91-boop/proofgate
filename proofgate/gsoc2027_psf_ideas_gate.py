# SPDX-License-Identifier: MIT
"""Deterministic validator for ProofGate GSoC 2027 PSF Sub-Org Ideas & FLOSS/fund Manifest (v2.0.0).

Enforces the structural, consent, mirror-parity, and funding-manifest invariants of:
  - https://python-gsoc.org/mentors.html (PSF Sub-Org Template & 3-person mentor quorum)
  - https://developers.google.com/open-source/gsoc/faq (90h Small, 175h Medium, 350h Large)
  - https://fundingjson.org/ & https://floss.fund/faq/ (funding.json v1.1.0 & 10k-100k USD bounds)

Remediates six concrete audit findings from IS-BLG-0D9B139E:
  1. Consent-first public roster guard: blocks unconsented personal GitHub profile rows
     marked UNCONFIRMED_CANDIDATE on public pages while requiring >= 2 open role tracks.
  2. Canonical author attribution guard: rejects 'Mehmet Alp Albayrak' prefix drift.
  3. Repository-root path confinement across both Markdown and HTML relative links.
  4. Strict 1-to-1 Markdown <-> HTML mirror parity (idea count, titles, difficulty, hours, CSP).
  5. Fenced-code-block stripping prior to Markdown heading/idea extraction & 90/175/350h tier rules.
  6. FLOSS/fund funding.json + .well-known/funding-manifest-urls schema and USD tranche audit.
"""
from __future__ import annotations

import argparse
import dataclasses
from html.parser import HTMLParser
import hashlib
import json
import pathlib
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

GATE_ID: str = "PG-GSOC2027-PSF-FLOSS-v2.0.0"
FORBIDDEN_HOST_PREFIX: str = "/" + "home" + "/" + "alp"
FORBIDDEN_AUTHOR_DRIFT: str = "Mehmet Alp Albayrak"
CANONICAL_OWNER_HANDLE: str = "alpalbayrak91-boop"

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
class FlossFundManifestReport:
    admitted: bool
    verdict_code: str
    manifest_version: str
    entity_name: str
    project_guid: str
    floss_annual_usd: int
    well_known_url: str
    findings: Tuple[str, ...]
    receipt_sha256: str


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
    open_comentor_role_track_count: int = 0
    html_mirror_parity: bool = False
    verified_html_relative_links_count: int = 0
    floss_manifest_admitted: bool = True


def strip_markdown_fenced_blocks(markdown_text: str) -> str:
    """Replace lines inside fenced Markdown code blocks (``` or ~~~) with empty lines."""
    out_lines: List[str] = []
    active_fence: Optional[str] = None
    for line in markdown_text.splitlines():
        stripped = line.lstrip()
        m_fence = re.match(r"^(`{3,}|~{3,})", stripped)
        if m_fence:
            marker = m_fence.group(1)[0]
            if active_fence is None:
                active_fence = marker
                out_lines.append("")
                continue
            if active_fence == marker:
                active_fence = None
                out_lines.append("")
                continue
        if active_fence is not None:
            out_lines.append("")
        else:
            out_lines.append(line)
    return "\n".join(out_lines)


def _normalize_idea_title(raw_title: str) -> str:
    cleaned = raw_title.replace("`", "")
    return re.sub(r"\s+", " ", cleaned).strip()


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


def _tier_hours_valid(difficulty_bucket: str, hours: int) -> bool:
    if difficulty_bucket == "EASY":
        return hours in (90, 175, 350)
    if difficulty_bucket == "INTERMEDIATE":
        return hours in (175, 350)
    if difficulty_bucket == "HARD":
        return hours == 350
    return False


def parse_project_ideas_markdown(markdown_text: str) -> List[ParsedProjectIdea]:
    defenced = strip_markdown_fenced_blocks(markdown_text)
    ideas_sec_match = re.search(
        r"^##\s+Project Ideas\b(.*?)(?=^##\s+|\Z)",
        defenced,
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


class _IdeasHtmlMirrorParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.csp_content: str = ""
        self.relative_links: List[str] = []
        self.ideas: List[ParsedProjectIdea] = []
        self._idea_depth: int = 0
        self._in_h3: bool = False
        self._cur_h3_parts: List[str] = []
        self._cur_idea_parts: List[str] = []

    def handle_starttag(self, tag: str, attrs: List[Tuple[str, Optional[str]]]) -> None:
        attr_map = {k.lower(): (v or "") for k, v in attrs}
        if tag.lower() == "meta" and attr_map.get("http-equiv", "").lower() == "content-security-policy":
            self.csp_content = attr_map.get("content", "")
        if tag.lower() in ("a", "link"):
            href = attr_map.get("href", "").strip()
            if href:
                cleaned = href.split("#", 1)[0].split("?", 1)[0].strip()
                if cleaned and not cleaned.startswith(("http://", "https://", "mailto:", "data:", "javascript:")):
                    self.relative_links.append(cleaned)
        if tag.lower() == "div":
            classes = attr_map.get("class", "").split()
            if self._idea_depth > 0:
                self._idea_depth += 1
            elif "idea" in classes:
                self._idea_depth = 1
                self._cur_h3_parts = []
                self._cur_idea_parts = []
        if self._idea_depth > 0 and tag.lower() == "h3":
            self._in_h3 = True

    def handle_endtag(self, tag: str) -> None:
        if self._idea_depth > 0 and tag.lower() == "h3":
            self._in_h3 = False
        if self._idea_depth > 0 and tag.lower() == "div":
            self._idea_depth -= 1
            if self._idea_depth == 0:
                h3_raw = "".join(self._cur_h3_parts).strip()
                body_raw = " ".join(self._cur_idea_parts)
                m_h3 = re.match(r"^(\d+)\.\s+(.+)\Z", h3_raw, flags=re.DOTALL)
                idx = int(m_h3.group(1)) if m_h3 else 0
                title = m_h3.group(2).strip() if m_h3 else h3_raw
                m_diff = re.search(r"Difficulty:\s*([^\n<]+?)(?:Project Length:|\Z)", body_raw)
                diff_bucket = _classify_difficulty(m_diff.group(1)) if m_diff else _classify_difficulty(body_raw)
                hours = _extract_hours(body_raw)
                present: List[str] = []
                for field in ("Project description", "Skills", "Related Readings/Links", "Potential mentors"):
                    if field + ":" in body_raw:
                        present.append(field)
                if diff_bucket:
                    present.append("Difficulty level")
                if hours:
                    present.append("Project Length")
                self.ideas.append(
                    ParsedProjectIdea(
                        index=idx,
                        title=title,
                        difficulty_bucket=diff_bucket or "UNKNOWN",
                        hours=hours if hours is not None else 0,
                        present_fields=tuple(present),
                    )
                )

    def handle_data(self, data: str) -> None:
        if self._idea_depth > 0:
            self._cur_idea_parts.append(data)
            if self._in_h3:
                self._cur_h3_parts.append(data)


def parse_project_ideas_html(html_text: str) -> Tuple[List[ParsedProjectIdea], bool, List[str]]:
    parser = _IdeasHtmlMirrorParser()
    parser.feed(html_text)
    csp_ok = "default-src 'none'" in parser.csp_content.lower()
    return parser.ideas, csp_ok, sorted(set(parser.relative_links))


def _extract_relative_markdown_links(markdown_text: str) -> List[str]:
    defenced = strip_markdown_fenced_blocks(markdown_text)
    raw_targets = re.findall(r"\[[^\]]+\]\(([^)]+)\)", defenced)
    rel: List[str] = []
    for target in raw_targets:
        token = target.strip()
        if not token:
            continue
        first = token.split()[0].strip("<>\"'")
        cleaned = first.split("#", 1)[0].split("?", 1)[0].strip()
        if not cleaned:
            continue
        if cleaned.startswith(("http://", "https://", "mailto:", "data:", "javascript:")):
            continue
        rel.append(cleaned)
    return sorted(set(rel))


def _verify_repo_confined_links(
    repo_root: pathlib.Path,
    base_dir: pathlib.Path,
    rel_links: Sequence[str],
) -> Tuple[int, List[str], List[str]]:
    root_resolved = repo_root.resolve()
    missing: List[str] = []
    escaped: List[str] = []
    verified = 0
    for rel in rel_links:
        resolved = (base_dir / rel).resolve()
        if not resolved.is_relative_to(root_resolved):
            escaped.append(rel)
            continue
        if not resolved.exists():
            missing.append(rel)
            continue
        verified += 1
    return verified, missing, escaped


def _count_unconsented_personal_comentors(md_text: str, html_text: str) -> int:
    """Count unconsented third-party personal GitHub user profile listings on public pages."""
    leaked_handles = set()
    combined = strip_markdown_fenced_blocks(md_text) + "\n" + html_text
    for line in combined.splitlines():
        if "UNCONFIRMED_CANDIDATE" not in line:
            continue
        for m_gh in re.finditer(r"https://github\.com/([A-Za-z0-9_.-]+)(?:/([A-Za-z0-9_.-]+))?", line):
            owner, repo = m_gh.group(1), m_gh.group(2)
            if owner.lower() != CANONICAL_OWNER_HANDLE.lower() and not repo:
                leaked_handles.add(owner.lower())
    return len(leaked_handles)


def _count_open_comentor_role_tracks(markdown_text: str) -> int:
    defenced = strip_markdown_fenced_blocks(markdown_text)
    count = 0
    for line in defenced.splitlines():
        stripped = line.strip()
        if stripped.startswith("|") and "OPEN_ROLE_OPT_IN_REQUIRED" in stripped:
            count += 1
    return count


def audit_floss_fund_manifest(
    repo_root: pathlib.Path,
    manifest_rel_path: str = "funding.json",
    well_known_rel_path: str = ".well-known/funding-manifest-urls",
) -> FlossFundManifestReport:
    findings: List[str] = []
    manifest_path = repo_root / manifest_rel_path
    wk_path = repo_root / well_known_rel_path
    pyproject_path = repo_root / "pyproject.toml"

    manifest_version = ""
    entity_name = ""
    project_guid = ""
    floss_annual_usd = 0
    well_known_url = ""

    if not manifest_path.is_file():
        findings.append(f"MISSING_FUNDING_JSON:{manifest_rel_path}")
        data: Dict[str, Any] = {}
    else:
        raw_bytes = manifest_path.read_bytes()
        if raw_bytes.count(36) > 0:
            findings.append("KURAL3_CHR36_VIOLATION_FUNDING_JSON")
        raw_text = raw_bytes.decode("utf-8")
        if FORBIDDEN_HOST_PREFIX in raw_text:
            findings.append("OPSEC_HOST_PATH_LEAK_FUNDING_JSON")
        if FORBIDDEN_AUTHOR_DRIFT in raw_text:
            findings.append("AUTHOR_ATTRIBUTION_DRIFT_FUNDING_JSON")
        try:
            loaded = json.loads(raw_text)
            data = loaded if isinstance(loaded, dict) else {}
            if not isinstance(loaded, dict):
                findings.append("INVALID_FUNDING_JSON_ROOT")
        except ValueError:
            findings.append("MALFORMED_FUNDING_JSON")
            data = {}

    if not wk_path.is_file():
        findings.append(f"MISSING_WELL_KNOWN:{well_known_rel_path}")
    else:
        wk_bytes = wk_path.read_bytes()
        if wk_bytes.count(36) > 0:
            findings.append("KURAL3_CHR36_VIOLATION_WELL_KNOWN")
        wk_lines = [ln.strip() for ln in wk_bytes.decode("utf-8").splitlines() if ln.strip()]
        if not wk_lines:
            findings.append("EMPTY_WELL_KNOWN_URLS")
        else:
            well_known_url = wk_lines[0]
            if not well_known_url.startswith("https://") or not well_known_url.endswith("/funding.json"):
                findings.append("INVALID_WELL_KNOWN_MANIFEST_URL")

    if data:
        manifest_version = str(data.get("version", ""))
        if manifest_version not in ("v1.0.0", "v1.1.0"):
            findings.append(f"UNSUPPORTED_FUNDING_VERSION:{manifest_version}")
        entity = data.get("entity")
        if not isinstance(entity, dict):
            findings.append("MISSING_ENTITY_BLOCK")
        else:
            entity_name = str(entity.get("name", ""))
            if entity_name != "Alp Albayrak":
                findings.append(f"NON_CANONICAL_ENTITY_NAME:{entity_name}")
            if entity.get("type") != "individual":
                findings.append("INVALID_ENTITY_TYPE")

        projects = data.get("projects")
        if not isinstance(projects, list) or not projects or not isinstance(projects[0], dict):
            findings.append("MISSING_PROJECTS_LIST")
        else:
            proj0 = projects[0]
            project_guid = str(proj0.get("guid", ""))
            if not re.match(r"\A[a-z0-9-]+\Z", project_guid) or len(project_guid) > 32:
                findings.append(f"INVALID_PROJECT_GUID:{project_guid}")
            licenses = proj0.get("licenses")
            if not isinstance(licenses, list) or "spdx:MIT" not in licenses:
                findings.append("MISSING_SPDX_MIT_LICENSE")
            if pyproject_path.is_file():
                py_txt = pyproject_path.read_text(encoding="utf-8")
                if 'license = { text = "MIT" }' not in py_txt and 'license = "MIT"' not in py_txt:
                    findings.append("PYPROJECT_MIT_LICENSE_DRIFT")

        funding_blk = data.get("funding")
        if not isinstance(funding_blk, dict):
            findings.append("MISSING_FUNDING_BLOCK")
        else:
            channels = funding_blk.get("channels")
            plans = funding_blk.get("plans")
            channel_guids = set()
            if not isinstance(channels, list) or not channels:
                findings.append("MISSING_FUNDING_CHANNELS")
            else:
                for ch in channels:
                    if isinstance(ch, dict) and ch.get("guid"):
                        channel_guids.add(str(ch["guid"]))
            if not isinstance(plans, list) or not plans:
                findings.append("MISSING_FUNDING_PLANS")
            else:
                floss_plans_seen = 0
                for pl in plans:
                    if not isinstance(pl, dict):
                        findings.append("INVALID_PLAN_ENTRY")
                        continue
                    if pl.get("currency") != "USD":
                        findings.append(f"NON_USD_PLAN_CURRENCY:{pl.get('currency')}")
                    pl_channels = pl.get("channels")
                    if not isinstance(pl_channels, list) or not pl_channels or not set(pl_channels).issubset(channel_guids):
                        findings.append(f"DANGLING_PLAN_CHANNEL:{pl.get('guid')}")
                    p_guid = str(pl.get("guid", ""))
                    amt = pl.get("amount")
                    if not isinstance(amt, int) or isinstance(amt, bool) or amt < 0:
                        findings.append(f"INVALID_PLAN_AMOUNT:{p_guid}")
                    elif "floss-fund" in p_guid:
                        floss_plans_seen += 1
                        floss_annual_usd = amt
                        if amt < 10000 or amt > 100000:
                            findings.append(f"FLOSS_FUND_TRANCHE_OUT_OF_BOUNDS:{amt}")
                if floss_plans_seen == 0:
                    findings.append("MISSING_FLOSS_FUND_TIER_PLAN")

    admitted = len(findings) == 0
    verdict = "FLOSS_MANIFEST_READY" if admitted else "FLOSS_MANIFEST_REJECT"
    payload = {
        "admitted": admitted,
        "entity_name": entity_name,
        "findings": findings,
        "floss_annual_usd": floss_annual_usd,
        "manifest_version": manifest_version,
        "project_guid": project_guid,
        "verdict_code": verdict,
        "well_known_url": well_known_url,
    }
    digest = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return FlossFundManifestReport(
        admitted=admitted,
        verdict_code=verdict,
        manifest_version=manifest_version,
        entity_name=entity_name,
        project_guid=project_guid,
        floss_annual_usd=floss_annual_usd,
        well_known_url=well_known_url,
        findings=tuple(findings),
        receipt_sha256=digest,
    )


def audit_gsoc2027_ideas_bundle(
    repo_root: pathlib.Path,
    md_rel_path: str = "docs/GSOC_2027_PROJECT_IDEAS.md",
    html_rel_path: str = "docs/gsoc-2027-ideas.html",
    check_floss_manifest: bool = False,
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
    if FORBIDDEN_AUTHOR_DRIFT in md_text or FORBIDDEN_AUTHOR_DRIFT in html_text:
        findings.append("AUTHOR_ATTRIBUTION_DRIFT_MEHMET_PREFIX")

    defenced_md = strip_markdown_fenced_blocks(md_text)
    missing_sections: List[str] = []
    for sec in REQUIRED_TEMPLATE_SECTIONS:
        pattern = r"^##\s+" + re.escape(sec) + r"\b"
        if not re.search(pattern, defenced_md, flags=re.MULTILINE):
            missing_sections.append(sec)
    if missing_sections:
        findings.append("MISSING_PSF_SECTIONS:" + ",".join(missing_sections))

    if "ProofGate:" not in defenced_md or "ProofGate:" not in html_text:
        findings.append("MISSING_SUBORG_TITLE_PREFIX_RULE")

    ideas = parse_project_ideas_markdown(md_text)
    for idea in ideas:
        missing_f = [f for f in REQUIRED_IDEA_FIELDS if f not in idea.present_fields]
        if missing_f:
            findings.append(f"IDEA_{idea.index}_MISSING_FIELDS:" + ",".join(missing_f))
        if idea.difficulty_bucket == "UNKNOWN":
            findings.append(f"IDEA_{idea.index}_UNKNOWN_DIFFICULTY")
        elif not _tier_hours_valid(idea.difficulty_bucket, idea.hours):
            findings.append(f"IDEA_{idea.index}_INVALID_TIER_HOURS:{idea.difficulty_bucket}:{idea.hours}")

    beginner_count = sum(1 for i in ideas if i.difficulty_bucket == "EASY" and _tier_hours_valid("EASY", i.hours))
    intermediate_175h_count = sum(
        1 for i in ideas if i.difficulty_bucket == "INTERMEDIATE" and _tier_hours_valid("INTERMEDIATE", i.hours)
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
    verified_md_links = 0
    if md_path.is_file():
        verified_md_links, missing_md, escaped_md = _verify_repo_confined_links(
            repo_root, md_path.parent, rel_links
        )
        missing_links.extend(missing_md)
        for esc in escaped_md:
            findings.append(f"PATH_TRAVERSAL_MD_LINK:{esc}")

    html_ideas, csp_ok, html_rel_links = parse_project_ideas_html(html_text)
    verified_html_links = 0
    if html_path.is_file():
        if not csp_ok:
            findings.append("HTML_MISSING_STRICT_CSP")
        verified_html_links, missing_html, escaped_html = _verify_repo_confined_links(
            repo_root, html_path.parent, html_rel_links
        )
        for m_lnk in missing_html:
            missing_links.append(f"html:{m_lnk}")
        for esc in escaped_html:
            findings.append(f"PATH_TRAVERSAL_HTML_LINK:{esc}")

    if missing_links:
        findings.append("BROKEN_RELATIVE_LINKS:" + ",".join(missing_links))

    md_sig = [(i.index, _normalize_idea_title(i.title), i.difficulty_bucket, i.hours) for i in ideas]
    html_sig = [(i.index, _normalize_idea_title(i.title), i.difficulty_bucket, i.hours) for i in html_ideas]
    html_parity = bool(ideas) and md_sig == html_sig
    if html_path.is_file() and not html_parity:
        findings.append(f"HTML_MIRROR_PARITY_DRIFT:md={len(md_sig)}:html={len(html_sig)}")

    unconsented_count = _count_unconsented_personal_comentors(md_text, html_text)
    if unconsented_count > 0:
        findings.append(f"UNCONSENTED_PUBLIC_COMENTOR_LISTING:{unconsented_count}")

    open_role_tracks = _count_open_comentor_role_tracks(md_text)
    if open_role_tracks < 2:
        findings.append(f"INSUFFICIENT_OPEN_COMENTOR_ROLE_TRACKS:{open_role_tracks}")
    if "1 / 3" not in defenced_md:
        findings.append("MISSING_HONEST_1_OF_3_QUORUM_DISCLOSURE")
    if "zero cold email" not in defenced_md.lower() and "no cold email" not in defenced_md.lower():
        findings.append("MISSING_NO_COLD_EMAIL_GUARD")

    floss_ok = True
    if check_floss_manifest:
        floss_rep = audit_floss_fund_manifest(repo_root)
        floss_ok = floss_rep.admitted
        for fl_f in floss_rep.findings:
            findings.append(f"FLOSS_MANIFEST:{fl_f}")

    admitted = len(findings) == 0
    verdict = "PSF_SUBORG_IDEAS_READY" if admitted else "PSF_SUBORG_IDEAS_REJECT"
    canonical_payload = {
        "admitted": admitted,
        "beginner_count": beginner_count,
        "findings": findings,
        "floss_manifest_admitted": floss_ok,
        "gate_id": GATE_ID,
        "hard_350h_count": hard_350h_count,
        "html_mirror_parity": html_parity,
        "intermediate_175h_count": intermediate_175h_count,
        "missing_links": missing_links,
        "missing_sections": missing_sections,
        "open_comentor_role_track_count": open_role_tracks,
        "ordered_easiest_to_hardest": ordered,
        "total_ideas": len(ideas),
        "unconfirmed_external_comentor_count": unconsented_count,
        "verdict_code": verdict,
        "verified_html_relative_links_count": verified_html_links,
        "verified_relative_links_count": verified_md_links,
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
        unconfirmed_external_comentor_count=unconsented_count,
        verified_relative_links_count=verified_md_links,
        missing_sections=tuple(missing_sections),
        missing_links=tuple(missing_links),
        findings=tuple(findings),
        receipt_sha256=digest,
        open_comentor_role_track_count=open_role_tracks,
        html_mirror_parity=html_parity,
        verified_html_relative_links_count=verified_html_links,
        floss_manifest_admitted=floss_ok,
    )


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Audit ProofGate GSoC 2027 PSF Sub-Org Ideas & FLOSS/fund manifest bundle."
    )
    parser.add_argument("--repo-root", default=".", help="Repository root directory.")
    parser.add_argument("--self-test", action="store_true", help="Run audit on current repository root.")
    parser.add_argument(
        "--check-floss-manifest",
        action="store_true",
        help="Also validate funding.json and .well-known/funding-manifest-urls.",
    )
    args = parser.parse_args(argv)

    root = pathlib.Path(args.repo_root).resolve()
    if args.self_test and not (root / "docs" / "GSOC_2027_PROJECT_IDEAS.md").is_file():
        root = pathlib.Path(__file__).resolve().parent.parent

    check_floss = bool(args.check_floss_manifest or (args.self_test and (root / "funding.json").is_file()))
    report = audit_gsoc2027_ideas_bundle(root, check_floss_manifest=check_floss)
    payload = dataclasses.asdict(report)
    out = json.dumps(payload, indent=2, sort_keys=True)
    if out.encode("utf-8").count(36) > 0:
        raise RuntimeError("ASCII-36 violation in serialized report")
    print(out)
    return 0 if report.admitted else 1


if __name__ == "__main__":
    sys.exit(main())
