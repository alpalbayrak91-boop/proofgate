"""End-to-end and unit regression tests for tools/lean4_meta_audit_gate.py (FLEX-202612051525-54EB07)."""

from __future__ import annotations

import json
import pathlib
import shutil
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import lean4_meta_audit_gate as gate  # noqa: E402


def _find_lean_bin() -> str | None:
    for cand in ("/home/alp/.elan/bin/lean", shutil.which("lean")):
        if cand and pathlib.Path(cand).exists():
            return cand
    return None


class TestLean4MetaAuditGateUnit(gate.MetaAuditGateSelfTests):
    """Inherits all 9 deterministic self-tests from lean4_meta_audit_gate."""

    def test_empty_file_rejected(self) -> None:
        hdr = gate.parse_rule_b_header("")
        self.assertFalse(hdr["valid"])

    def test_lean4checker_graceful_missing_binary(self) -> None:
        res = gate.run_lean4checker_fresh("DummyModule", checker_bin="nonexistent_lean4checker_xyz")
        self.assertFalse(res["available"])
        self.assertIsNone(res["returncode"])


class TestLean4MetaAuditGateLiveLean(unittest.TestCase):
    """Runs live Lean 4.36.0 MetaM audit gate against CleanSample and Red-Team Tests."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = _find_lean_bin()
        cls.formal_dir = ROOT / "formal"
        cls.olean = cls.formal_dir / "Lean4MetaAudit.olean"

    def test_clean_sample_passes_exit_0(self) -> None:
        if not self.lean_bin or not self.olean.exists():
            self.skipTest("Lean binary or Lean4MetaAudit.olean not available")
        target = self.formal_dir / "Lean4MetaAuditCleanSample.lean"
        with tempfile.TemporaryDirectory() as tmp:
            manifest_path = pathlib.Path(tmp) / "clean_manifest.json"
            rc = gate.main([
                "--target", str(target),
                "--lean-bin", self.lean_bin,
                "--lean-path", str(self.formal_dir),
                "--emit-manifest", str(manifest_path),
            ])
            self.assertEqual(rc, 0)
            data = json.loads(manifest_path.read_text(encoding="utf-8"))
            self.assertTrue(data["passed"])
            self.assertEqual(data["lean_exit_code"], 0)
            self.assertEqual(len(data["records"]), 3)
            for rec in data["records"]:
                self.assertEqual(rec["verdict"], "GECTI_GENEL_KOSULSUZ")

    def test_red_team_tests_blocked_exit_2(self) -> None:
        if not self.lean_bin or not self.olean.exists():
            self.skipTest("Lean binary or Lean4MetaAudit.olean not available")
        target = self.formal_dir / "Lean4MetaAuditTests.lean"
        with tempfile.TemporaryDirectory() as tmp:
            manifest_path = pathlib.Path(tmp) / "tests_manifest.json"
            rc = gate.main([
                "--target", str(target),
                "--lean-bin", self.lean_bin,
                "--lean-path", str(self.formal_dir),
                "--emit-manifest", str(manifest_path),
            ])
            self.assertEqual(rc, 2)
            data = json.loads(manifest_path.read_text(encoding="utf-8"))
            self.assertFalse(data["passed"])
            self.assertEqual(data["lean_exit_code"], 0)
            verdicts = {r["declName"].split(".")[-1]: r["verdict"] for r in data["records"]}
            self.assertEqual(verdicts["valid_add_comm"], "GECTI_GENEL_KOSULSUZ")
            self.assertEqual(verdicts["valid_succ_ne_self"], "GECTI_GENEL_KOSULSUZ")
            self.assertEqual(verdicts["trap_sorry"], "RED_SORRY_AKSIYOMU")
            self.assertEqual(verdicts["trap_custom_axiom"], "RED_STANDART_DISI_AKSIYOM")
            self.assertEqual(verdicts["trap_trivial_def"], "RED_TANIM_TRIVIAL_TRUE")
            self.assertEqual(verdicts["trap_circular"], "RED_DONGUSEL_HIPOTEZ")
            self.assertEqual(verdicts["trap_vacuous_ground"], "RED_CELISKILI_BOS_HIPOTEZ")
            self.assertEqual(verdicts["trap_vacuous_pair"], "RED_CELISKILI_BOS_HIPOTEZ")
            self.assertEqual(verdicts["trap_vacuous_empty"], "RED_CELISKILI_BOS_HIPOTEZ")
            self.assertEqual(verdicts["trap_vacuous_fin0"], "RED_CELISKILI_BOS_HIPOTEZ")
            self.assertEqual(verdicts["trap_native_decide"], "UYARI_DERLEYICI_GUVENI_NATIVE_DECIDE")
            self.assertEqual(verdicts["trap_finite_bound"], "UYARI_SONLU_NOKTA_SINAMASI")
            self.assertEqual(verdicts["trap_conditional"], "UYARI_HIPOTEZLI_TEOREM")


if __name__ == "__main__":
    unittest.main()
