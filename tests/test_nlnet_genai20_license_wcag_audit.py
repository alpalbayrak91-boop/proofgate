# SPDX-License-Identifier: MIT
"""Deterministic audit for NLnet GenAI Policy v2.0 README transparency, MIT OSI SPDX headers, and WCAG 2.1 AA static HTML."""
from __future__ import annotations

import base64
import hashlib
from html.parser import HTMLParser
import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
SOURCE_EXTS = {'.py', '.lean', '.rs', '.js', '.mjs', '.sql', '.sh'}
SKIP_DIRS = {'.git', '__pycache__', '.pytest_cache', 'node_modules', '.lake', 'target', '.egg-info'}


def _hex_to_rgb(hex_color: str) -> tuple[float, float, float]:
    h = hex_color.lstrip('#')
    if len(h) == 3:
        h = ''.join(c * 2 for c in h)
    return (int(h[0:2], 16) / 255.0, int(h[2:4], 16) / 255.0, int(h[4:6], 16) / 255.0)


def _relative_luminance(rgb: tuple[float, float, float]) -> float:
    def _lin(c: float) -> float:
        return c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4
    r, g, b = (_lin(c) for c in rgb)
    return 0.2126 * r + 0.7152 * g + 0.0722 * b


def _contrast_ratio(fg_hex: str, bg_hex: str) -> float:
    l1 = _relative_luminance(_hex_to_rgb(fg_hex))
    l2 = _relative_luminance(_hex_to_rgb(bg_hex))
    hi, lo = max(l1, l2), min(l1, l2)
    return (hi + 0.05) / (lo + 0.05)


class _WcagStaticHtmlAuditor(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.html_lang: str | None = None
        self.title_text: str = ''
        self._in_title: bool = False
        self.viewport: str | None = None
        self.headings: list[int] = []
        self.main_ids: list[str] = []
        self.skip_targets: list[str] = []
        self.imgs: list[dict[str, str]] = []
        self.svgs: list[dict[str, str]] = []
        self.th_scopes: list[str | None] = []
        self.links: list[dict[str, str]] = []
        self._cur_link: dict[str, str] | None = None
        self.labels_for: set[str] = set()
        self.controls: list[dict[str, str]] = []
        self._in_label: bool = False

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        a = {k: (v or '') for k, v in attrs}
        if tag == 'html':
            self.html_lang = a.get('lang', '').strip() or None
        elif tag == 'title':
            self._in_title = True
        elif tag == 'meta' and a.get('name', '').lower() == 'viewport':
            self.viewport = a.get('content', '')
        elif tag in ('h1', 'h2', 'h3', 'h4', 'h5', 'h6'):
            self.headings.append(int(tag[1]))
        elif tag == 'main':
            self.main_ids.append(a.get('id', ''))
        elif tag == 'a':
            href = a.get('href', '')
            cls = a.get('class', '')
            if href.startswith('#') and ('skip' in cls.lower() or 'main' in href.lower()):
                self.skip_targets.append(href[1:])
            self._cur_link = {'href': href, 'aria-label': a.get('aria-label', ''), 'target': a.get('target', ''), 'rel': a.get('rel', ''), 'text': ''}
        elif tag == 'img':
            self.imgs.append(a)
        elif tag == 'svg':
            self.svgs.append(a)
        elif tag == 'th':
            self.th_scopes.append(a.get('scope') or None)
        elif tag == 'label':
            self._in_label = True
            if a.get('for'):
                self.labels_for.add(a['for'])
        elif tag in ('input', 'textarea', 'select'):
            if a.get('type', '').lower() != 'hidden':
                self.controls.append({'tag': tag, 'id': a.get('id', ''), 'aria-label': a.get('aria-label', ''), 'aria-labelledby': a.get('aria-labelledby', ''), 'wrapped_in_label': '1' if self._in_label else ''})

    def handle_endtag(self, tag: str) -> None:
        if tag == 'title':
            self._in_title = False
        elif tag == 'a' and self._cur_link is not None:
            self.links.append(self._cur_link)
            self._cur_link = None
        elif tag == 'label':
            self._in_label = False

    def handle_data(self, data: str) -> None:
        if self._in_title:
            self.title_text += data
        if self._cur_link is not None:
            self._cur_link['text'] += data


class TestNlnetGenAi20LicenseAndWcagAudit(unittest.TestCase):
    def test_readme_nlnet_genai_v20_transparency_and_no_grant_prose(self) -> None:
        readme = (REPO_ROOT / 'README.md').read_text(encoding='utf-8')
        self.assertIn('https://nlnet.nl/foundation/policies/generativeAI/', readme)
        self.assertIn('October 20, 2026', readme)
        self.assertIn('Historical AI-Assisted Contributions', readme)
        self.assertIn('Read-Only GenAI', readme)
        self.assertIn('Deterministic Automation & Formal Proof Scope', readme)
        self.assertIn('SPDX-License-Identifier: MIT', readme)
        self.assertNotIn('37,800.00 USD', readme)
        self.assertNotIn('token-request@nlnet.nl', readme)
        self.assertEqual(readme.count(chr(36)), 0)

    def test_mit_osi_license_file_and_all_source_spdx_headers(self) -> None:
        lic = (REPO_ROOT / 'LICENSE').read_text(encoding='utf-8')
        self.assertIn('MIT License', lic)
        self.assertIn('Permission is hereby granted, free of charge', lic)
        missing: list[str] = []
        checked = 0
        for path in sorted(REPO_ROOT.rglob('*')):
            if not path.is_file():
                continue
            if any(part in SKIP_DIRS for part in path.parts):
                continue
            if path.suffix.lower() not in SOURCE_EXTS:
                continue
            checked += 1
            with path.open('r', encoding='utf-8', errors='replace') as fh:
                head = ''.join(fh.readline() for _ in range(15))
            sidecar = pathlib.Path(str(path) + '.license')
            sidecar_ok = sidecar.is_file() and 'SPDX-License-Identifier: MIT' in sidecar.read_text(encoding='utf-8', errors='replace')
            if 'SPDX-License-Identifier: MIT' not in head and not sidecar_ok:
                missing.append(path.relative_to(REPO_ROOT).as_posix())
        self.assertGreater(checked, 0)
        self.assertEqual(missing, [], f'Source files missing SPDX-License-Identifier: MIT: {missing[:20]}')

    def test_static_html_docs_wcag_21_aa_compliance(self) -> None:
        html_files = [p for p in sorted(REPO_ROOT.rglob('*.html')) if p.is_file() and not any(part in SKIP_DIRS for part in p.parts)]
        for html_path in html_files:
            rel = html_path.relative_to(REPO_ROOT).as_posix()
            raw = html_path.read_text(encoding='utf-8')
            self.assertEqual(raw.count(chr(36)), 0, f'chr(36) found in {rel}')
            auditor = _WcagStaticHtmlAuditor()
            auditor.feed(raw)
            self.assertIsNotNone(auditor.html_lang, f'{rel}: missing <html lang>')
            self.assertTrue(auditor.title_text.strip(), f'{rel}: missing <title>')
            self.assertIsNotNone(auditor.viewport, f'{rel}: missing viewport meta')
            vp_low = (auditor.viewport or '').lower()
            self.assertNotIn('user-scalable=no', vp_low, f'{rel}: zoom disabled')
            self.assertNotIn('maximum-scale=1', vp_low, f'{rel}: zoom locked')
            self.assertTrue(any(tid and tid in auditor.main_ids for tid in auditor.skip_targets), f'{rel}: missing skip-link targeting <main id=...>')
            self.assertEqual(auditor.headings.count(1), 1, f'{rel}: expected exactly one <h1>')
            for prev_h, cur_h in zip(auditor.headings, auditor.headings[1:]):
                self.assertLessEqual(cur_h, prev_h + 1, f'{rel}: skipped heading level h{prev_h} -> h{cur_h}')
            for img in auditor.imgs:
                self.assertIn('alt', img, f'{rel}: <img> missing alt')
            for svg in auditor.svgs:
                has_a11y = svg.get('aria-hidden') == 'true' or (svg.get('role') == 'img' and bool(svg.get('aria-label')))
                self.assertTrue(has_a11y, f'{rel}: <svg> missing aria-hidden or role=img+aria-label')
            self.assertTrue(all(s in ('col', 'row', 'colgroup', 'rowgroup') for s in auditor.th_scopes), f'{rel}: <th> missing valid scope attribute')
            for lnk in auditor.links:
                self.assertTrue(lnk['text'].strip() or lnk['aria-label'].strip(), f"{rel}: empty link href={lnk['href']}")
            for ctrl in auditor.controls:
                labeled = bool(ctrl['aria-label'].strip()) or bool(ctrl['aria-labelledby'].strip()) or bool(ctrl['wrapped_in_label']) or (ctrl['id'] in auditor.labels_for)
                self.assertTrue(labeled, f'{rel}: unlabeled form control {ctrl}')
            self.assertRegex(raw, r':focus(-visible)?\s*\{', f'{rel}: missing visible focus style')
            css_vars = dict(re.findall(r'(--[\w-]+)\s*:\s*(#[0-9a-fA-F]{3,6})', raw))
            bg_keys = [k for k in ('--bg', '--panel', '--card') if k in css_vars]
            fg_keys = [k for k in ('--ink', '--muted', '--acc', '--ok', '--warn', '--bad', '--easy', '--med', '--hard') if k in css_vars]
            for bgk in bg_keys:
                for fgk in fg_keys:
                    ratio = _contrast_ratio(css_vars[fgk], css_vars[bgk])
                    self.assertGreaterEqual(ratio, 4.5, f'{rel}: contrast {fgk}({css_vars[fgk]}) vs {bgk}({css_vars[bgk]}) = {ratio:.2f}:1 < 4.5:1')
            m_csp = re.search(r'<meta\s+http-equiv="Content-Security-Policy"\s+content="([^"]+)"', raw)
            m_style = re.search(r'<style>([\s\S]*?)</style>', raw)
            if m_csp and m_style and "style-src 'sha256-" in m_csp.group(1):
                style_b64 = base64.b64encode(hashlib.sha256(m_style.group(1).encode('utf-8')).digest()).decode('ascii')
                self.assertIn(f"style-src 'sha256-{style_b64}'", m_csp.group(1), f'{rel}: stale CSP style hash')


if __name__ == '__main__':
    unittest.main()
