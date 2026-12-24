# SPDX-License-Identifier: MIT
"""Repository-wide hygiene, KURAL-3 chr(36)==0, Strict-CSP3 docs/index.html, and formal Lean hygiene tests."""
from __future__ import annotations

import base64
import hashlib
import pathlib
import re
import unittest

import proofgate
from proofgate.lean_gate import strip_lean_comments_and_strings

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestDocsAndHygiene(unittest.TestCase):
    def test_package_version_and_pyproject_v1(self) -> None:
        expected = "2.10.1"
        self.assertEqual(proofgate.__version__, expected)
        pyproj = (REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8")
        self.assertIn(f'version = "{expected}"', pyproj)
        cff = (REPO_ROOT / "CITATION.cff").read_text(encoding="utf-8")
        self.assertIn(f'version: "{expected}"', cff)
        self.assertIn(f'title: "ProofGate v{expected}:', cff)
        self.assertIn("0009-0008-9737-4477", cff)
        zenodo = (REPO_ROOT / ".zenodo.json").read_text(encoding="utf-8")
        self.assertIn(f'"version": "{expected}"', zenodo)
        self.assertIn(f'"title": "ProofGate v{expected}:', zenodo)
        self.assertIn("0009-0008-9737-4477", zenodo)

    def test_repo_wide_zero_chr36_kural3_compliance(self) -> None:
        violations = []
        for path in sorted(REPO_ROOT.rglob("*")):
            if path.is_dir():
                continue
            rel = path.relative_to(REPO_ROOT).as_posix()
            # faruki985310 2026-12-05: ignore transient Lake and PG-34 .olean build directories as in license audit
            if rel == ".git" or rel.startswith(".git/") or "__pycache__/" in rel or ".egg-info/" in rel or "/.lake/" in f"/{rel}" or "/.pg34_olean_cache/" in f"/{rel}" or "/.pytest_cache/" in f"/{rel}":
                continue
            raw = path.read_bytes()
            if path.suffix == ".sh":
                # POSIX/Bash scripts require chr(36) for variable expansion;
                # reject currency amounts (chr(36) followed by decimal/comma digits).
                pat = re.escape(bytes([36])) + rb"[0-9]+(?:[.,][0-9]+)+"
                currency_amount_hits = len(re.findall(pat, raw))
                if currency_amount_hits:
                    violations.append((rel, currency_amount_hits))
                continue
            cnt = raw.count(36)
            if cnt:
                violations.append((rel, cnt))
        self.assertEqual(violations, [], f"Found literal chr(36) in repo files: {violations}")

    def test_docs_index_html_strict_csp3_hashes_and_zero_external_urls(self) -> None:
        html_text = (REPO_ROOT / "docs" / "index.html").read_text(encoding="utf-8")

        self.assertNotIn(chr(36), html_text)
        self.assertNotIn(chr(96), html_text)
        self.assertNotIn("unsafe-inline", html_text.lower())
        self.assertNotIn("http://", html_text.lower())
        self.assertNotIn("https://", html_text.lower())

        m_csp = re.search(
            r'<meta\s+http-equiv="Content-Security-Policy"\s+content="([^"]+)"',
            html_text,
        )
        self.assertIsNotNone(m_csp)
        csp = m_csp.group(1)
        for req in ("default-src 'none'", "connect-src 'none'", "object-src 'none'", "form-action 'none'", "base-uri 'none'"):
            self.assertIn(req, csp)

        m_style = re.search(r"<style>([\s\S]*?)</style>", html_text)
        m_script = re.search(r"<script>([\s\S]*?)</script>", html_text)
        self.assertIsNotNone(m_style)
        self.assertIsNotNone(m_script)

        style_b64 = base64.b64encode(hashlib.sha256(m_style.group(1).encode("utf-8")).digest()).decode("ascii")
        script_b64 = base64.b64encode(hashlib.sha256(m_script.group(1).encode("utf-8")).digest()).decode("ascii")

        self.assertIn(f"style-src 'sha256-{style_b64}'", csp)
        self.assertIn(f"script-src 'sha256-{script_b64}'", csp)

        # Ensure no inline style="..." or on*= attributes exist outside <script>
        html_no_script = re.sub(r"<script>[\s\S]*?</script>", "", html_text)
        self.assertIsNone(re.search(r'\sstyle\s*=', html_no_script, re.I))
        self.assertIsNone(re.search(r'\son[a-z]+\s*=', html_no_script, re.I))

    def test_docs_index_html_studio_sections_present(self) -> None:
        html_text = (REPO_ROOT / "docs" / "index.html").read_text(encoding="utf-8")
        for marker in (
            f"ProofGate v{proofgate.__version__} Omni-Gate",
            "panelLean",
            "panelAst",
            "panelCrypto",
            "panelEval",
            "panelMatrix",
            "<svg",
        ):
            self.assertIn(marker, html_text)

    def test_formal_omnigate_soundness_lean_hygiene(self) -> None:
        specs = [
            ("ProofGateV1OmniGateSoundness.lean", 14),
            ("ProofGateTrajectoryDIFC.lean", 15),
            ("ProofGateTryStarContextVarV2Soundness.lean", 11),
            ("ProofGateTryStarContextVarV22Soundness.lean", 18),
            ("ProofGateCliAstV3ActionVendiSoundness.lean", 20),
            ("StatementPin.lean", 2),
            ("ProofGatePg34CiV2LiveOleanReplayVendiSoundness.lean", 22),
            ("ProofGateAstV32CloudRunGapVendiSoundness.lean", 15),
            ("ProofGateRepoReuseCliSarifV23Soundness.lean", 24),
            ("ProofGateRepoReuseD8D14DifferentialSoundness.lean", 11),
            ("ProofGateG77V2HardenedSoundness.lean", 28),
            ("ProofGateV210SfdrBoseBartroffOmniGateSoundness.lean", 24),
            ("ProofGateSpecGuardPreExecV12Soundness.lean", 34),
            ("ProofGateCiV271SarifActionHookSoundness.lean", 24),
            ("ProofGateCliCheckG72V21Soundness.lean", 18),
            ("ProofGatePytestUnittestParitySoundness.lean", 20),
        ]
        for fname, min_thms in specs:
            lean_text = (REPO_ROOT / "formal" / fname).read_text(encoding="utf-8")
            self.assertNotIn("sorry", strip_lean_comments_and_strings(lean_text)[0].lower(), fname)
            self.assertIn("set_option autoImplicit false", lean_text, fname)
            self.assertIn("set_option warningAsError true", lean_text, fname)
            theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_text)
            self.assertGreaterEqual(len(theorems), min_thms, fname)
            for thm in theorems:
                self.assertIn(f"#print axioms {thm}", lean_text, f"{fname}: {thm}")

    def test_repo_wide_zero_host_path_opsec_leaks(self) -> None:
        forbidden_prefix = "/" + "home" + "/" + "alp"
        leaks = []
        for path in sorted(REPO_ROOT.rglob("*")):
            if path.is_dir():
                continue
            rel = path.relative_to(REPO_ROOT).as_posix()
            # faruki985310 2026-12-05: ignore transient Lake and PG-34 .olean build directories
            if rel == ".git" or rel.startswith(".git/") or "__pycache__/" in rel or ".pytest_cache/" in rel or "/.lake/" in f"/{rel}" or "/.pg34_olean_cache/" in f"/{rel}":
                continue
            txt = path.read_text(encoding="utf-8", errors="ignore")
            if forbidden_prefix in txt:
                leaks.append(rel)
        self.assertEqual(leaks, [], f"Found host path leak in files: {leaks}")


    def test_every_test_module_discoverable_by_unittest_ci(self) -> None:
        from proofgate.v271_ci_sarif_action_hook import audit_unittest_discover_parity

        parity = audit_unittest_discover_parity(REPO_ROOT)
        self.assertTrue(parity["passed"], f"Test modules invisible to unittest discover: {parity['blind_modules']}")
        self.assertGreaterEqual(parity["total_unittest_cases"], 360)


    def test_readme_slsa_verify_envelope_docs_and_commands(self) -> None:
        import json
        import os
        import subprocess
        import sys
        import tempfile

        readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
        for needle in (
            "--verify-envelope attestation.json",
            "--verify-envelope dsse.json",
            "ACCEPT",
            "REJECT_SLSA_SUBJECT_DIGEST_MISMATCH",
            "--format sarif",
            "--format junit",
            "REJECT_VERIFY_WITH_EPHEMERAL_KEY",
            "--ephemeral-key",
        ):
            self.assertIn(needle, readme, f"Missing README documentation marker: {needle}")

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            art = root / "artifact.lean"
            att = root / "attestation.json"
            raw_dsse = root / "dsse.json"
            art.write_text("theorem demo : 1 + 1 = 2 := rfl\n", encoding="utf-8")
            env = os.environ.copy()
            env["PROOFGATE_HMAC_KEY"] = "demo-persistent-hmac-key"

            sign = subprocess.run(
                [sys.executable, "-m", "proofgate", "slsa-attest", str(art), "--merkle", "--hmac-key-env", "PROOFGATE_HMAC_KEY", "--verify"],
                capture_output=True, text=True, env=env, check=False,
            )
            self.assertEqual(sign.returncode, 0, sign.stderr)
            att_data = json.loads(sign.stdout)
            att.write_text(json.dumps(att_data), encoding="utf-8")
            raw_dsse.write_text(json.dumps(att_data["dsse"]), encoding="utf-8")

            for target in (att, raw_dsse):
                ok = subprocess.run(
                    [sys.executable, "-m", "proofgate", "slsa-attest", str(art), "--verify-envelope", str(target), "--hmac-key-env", "PROOFGATE_HMAC_KEY"],
                    capture_output=True, text=True, env=env, check=False,
                )
                self.assertEqual(ok.returncode, 0, ok.stderr)
                self.assertEqual(json.loads(ok.stdout)["verdict"], "ACCEPT")

            art.write_text("theorem demo : 1 + 1 = 2 := by sorry\n", encoding="utf-8")
            rej = subprocess.run(
                [sys.executable, "-m", "proofgate", "slsa-attest", str(art), "--verify-envelope", str(att), "--hmac-key-env", "PROOFGATE_HMAC_KEY"],
                capture_output=True, text=True, env=env, check=False,
            )
            self.assertEqual(rej.returncode, 1)
            self.assertNotIn("Traceback", rej.stderr)
            self.assertIn("REJECT_SLSA_SUBJECT_DIGEST_MISMATCH", json.loads(rej.stdout)["verification"]["violations"])

            sarif = subprocess.run(
                [sys.executable, "-m", "proofgate", "slsa-attest", str(art), "--verify-envelope", str(att), "--hmac-key-env", "PROOFGATE_HMAC_KEY", "--format", "sarif"],
                capture_output=True, text=True, env=env, check=False,
            )
            self.assertEqual(sarif.returncode, 1)
            self.assertTrue(json.loads(sarif.stdout)["runs"][0]["results"])

            junit = subprocess.run(
                [sys.executable, "-m", "proofgate", "slsa-attest", str(art), "--verify-envelope", str(att), "--hmac-key-env", "PROOFGATE_HMAC_KEY", "--format", "junit"],
                capture_output=True, text=True, env=env, check=False,
            )
            self.assertEqual(junit.returncode, 1)
            self.assertIn("<failure", junit.stdout)

            eph = subprocess.run(
                [sys.executable, "-m", "proofgate", "slsa-attest", str(art), "--verify-envelope", str(att), "--ephemeral-key"],
                capture_output=True, text=True, env=env, check=False,
            )
            self.assertEqual(eph.returncode, 1)
            self.assertEqual(json.loads(eph.stdout)["primary_code"], "REJECT_VERIFY_WITH_EPHEMERAL_KEY")


if __name__ == "__main__":
    unittest.main()
