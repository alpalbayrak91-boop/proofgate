#!/usr/bin/env python3
"""
lean4_meta_audit_gate.py
Konu: KONU-3-LEAN4-META-DENETIM | Paket: SAAT-mahokardas1-202612051320 (FLEX-202612051525-54EB07)
Standart kutuphane tabanli Kural-(a) ve Kural-(b) Lean 4 Meta-Denetim CI Kapisi.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from typing import Any


FORBIDDEN_SURFACE_PATTERNS: list[tuple[str, str]] = [
    (r"@\[\s*implemented_by\b", "Cekirdek disi uygulama degistirme (@[implemented_by]) yasaktir."),
    (r"@\[\s*extern\b", "Dis C sembol baglama (@[extern]) kanit dosyalarinda yasaktir."),
    (r"\bunsafe\s+(?:def|inductive|theorem|axiom|opaque|instance|structure|class|abbrev)\b", "Guvenli olmayan (unsafe) tanim yasaktir."),
    (r"\bIO\.Process\b", "Derleme zamaninda dis alt-islem cagrisi (IO.Process) yasaktir."),
    (r"\b(?:local|scoped)?\s*notation\b", "Operator golgeleme riski tasiyan ozel notation tanimi yasaktir."),
]

DECL_RE = re.compile(
    r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|axiom|opaque)\s+([A-Za-z_][A-Za-z0-9_']*)"
)


def strip_lean_comments(text: str) -> str:
    """Ic ice Lean blok yorumlarini (/- ... -/) ve satir yorumlarini (-- ...) temizler."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    escaped = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_str and ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if not in_str and ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
        out.append(ch)
        i += 1
    return "".join(out)


def _strip_leading_imports(source_text: str) -> str:
    """Lean 4'te `import` satirlari modul belge yorumundan (`/-! ... -/`) once gelmek zorundadir."""
    lines = source_text.splitlines(keepends=True)
    idx = 0
    while idx < len(lines):
        s = lines[idx].strip()
        if not s or s.startswith("import ") or s == "prelude" or s.startswith("module"):
            idx += 1
            continue
        break
    return "".join(lines[idx:]).lstrip()


def parse_rule_b_header(source_text: str) -> dict[str, Any]:
    """Kural-(b) uyarinca dosya basindaki KANITLANAN ve KANITLANMAYAN beyanlarini cozumler."""
    candidate = _strip_leading_imports(source_text)
    if not candidate.startswith("/-!"):
        return {
            "valid": False,
            "reason": "Dosya (import satirlarinin hemen ardindan) '/-! ... -/' modul basligi ile baslamalidir (Kural-b).",
            "general_claims": [],
        }
    end_idx = candidate.find("-/")
    if end_idx == -1:
        return {
            "valid": False,
            "reason": "Acilan '/-!' baslik blogu kapatilmamis.",
            "general_claims": [],
        }
    header_body = candidate[3:end_idx]
    has_proved = re.search(r"KANITLANAN\b[^\n]*\n\s*\S+", header_body) is not None
    has_unproved = re.search(r"KANITLANMAYAN\b[^\n]*\n\s*\S+", header_body) is not None
    if not (has_proved and has_unproved):
        return {
            "valid": False,
            "reason": "Baslik blogunda dolu 'KANITLANAN' ve 'KANITLANMAYAN' bolumleri zorunludur (Kural-b).",
            "general_claims": [],
        }

    general_claims: list[str] = []
    for line in header_body.splitlines():
        clean_line = line.strip()
        if clean_line.startswith("@genel_kanit:"):
            raw_items = clean_line.split(":", 1)[1]
            for token in raw_items.replace(",", " ").split():
                if token:
                    general_claims.append(token.strip())

    return {
        "valid": True,
        "reason": "OK",
        "general_claims": general_claims,
    }


def scan_unsafe_surface(source_text: str) -> list[str]:
    """Yorum disi aktif Lean kodunda cekirdek atlatma kaliplarini tarar."""
    clean_code = strip_lean_comments(source_text)
    findings: list[str] = []
    for pattern, message in FORBIDDEN_SURFACE_PATTERNS:
        if re.search(pattern, clean_code):
            findings.append(message)
    return findings


def discover_declarations(source_text: str) -> list[str]:
    """Aktif koddaki tum theorem, lemma, axiom ve opaque bildirim adlarini dondurur."""
    clean_code = strip_lean_comments(source_text)
    return [match.group(2) for match in DECL_RE.finditer(clean_code)]


def match_short_name(full_decl_name: str, short_name: str) -> bool:
    return full_decl_name == short_name or full_decl_name.endswith("." + short_name)


def evaluate_audit_records(
    header_info: dict[str, Any],
    surface_issues: list[str],
    records: list[dict[str, Any]],
    declared_names: list[str],
) -> dict[str, Any]:
    """Baslik sozlesmesi, yuzey taramasi ve MetaM JSON kararlarini birlestirir."""
    blocking_errors: list[str] = []
    warnings: list[str] = []

    if not header_info.get("valid", False):
        blocking_errors.append(str(header_info.get("reason", "Gecersiz baslik.")))

    blocking_errors.extend(surface_issues)

    for short_decl in declared_names:
        matched = [r for r in records if match_short_name(str(r.get("declName", "")), short_decl)]
        if not matched:
            blocking_errors.append(f"Denetim disi birakilmis bildirim tespit edildi: {short_decl}")

    general_claims = set(header_info.get("general_claims", []))

    for rec in records:
        dname = str(rec.get("declName", "<unknown>"))
        verdict = str(rec.get("verdict", "BILINMIYOR"))
        if verdict.startswith("RED_"):
            blocking_errors.append(f"{dname}: Kesin red karari ({verdict}).")
        elif verdict.startswith("UYARI_"):
            warnings.append(f"{dname}: Kisitli kapsam uyarisi ({verdict}).")
            claimed_as_general = any(match_short_name(dname, gc) for gc in general_claims)
            if claimed_as_general:
                blocking_errors.append(
                    f"{dname}: '@genel_kanit' olarak beyan edildi ancak MetaM sonucu '{verdict}' (Kural-b ihlali)."
                )

    for gc in general_claims:
        if not any(match_short_name(str(r.get("declName", "")), gc) for r in records):
            blocking_errors.append(f"'@genel_kanit' listesindeki bildirim dosyada bulunamadi: {gc}")

    return {
        "passed": len(blocking_errors) == 0,
        "blocking_errors": blocking_errors,
        "warnings": warnings,
    }


def sha256_of_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def run_lean_meta_audit(
    target_file: pathlib.Path,
    lean_bin: str = "lean",
    lean_path_dirs: list[pathlib.Path] | None = None,
) -> tuple[int, list[dict[str, Any]], str]:
    """Hedef dosyadaki tum bildirimler icin gecici bir surucu ile #meta_audit_json calistirir."""
    source_text = target_file.read_text(encoding="utf-8")
    decls = discover_declarations(source_text)

    ns_match = re.search(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", strip_lean_comments(source_text))
    prefix = (ns_match.group(1) + ".") if ns_match else ""

    has_meta_import = re.search(r"(?m)^\s*import\s+Lean4MetaAudit\b", source_text) is not None
    preamble = "" if has_meta_import else "import Lean4MetaAudit\n"

    audit_lines = ["", "section AlpLabAutoGate"]
    for d in decls:
        audit_lines.append(f"#meta_audit_json {prefix}{d}")
    audit_lines.append("end AlpLabAutoGate")

    augmented_source = preamble + source_text + "\n" + "\n".join(audit_lines) + "\n"

    env = os.environ.copy()
    search_dirs: list[str] = [str(target_file.parent)]
    if lean_path_dirs:
        search_dirs.extend(str(p.resolve()) for p in lean_path_dirs)
    if env.get("LEAN_PATH"):
        search_dirs.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(search_dirs)

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_file = pathlib.Path(tmpdir) / f"audit_{target_file.name}"
        tmp_file.write_text(augmented_source, encoding="utf-8")
        proc = subprocess.run(
            [lean_bin, "--trust=0", str(tmp_file)],
            cwd=tmpdir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )

    combined_out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    records: list[dict[str, Any]] = []
    for line in combined_out.splitlines():
        marker = "META_AUDIT_JSON:"
        idx = line.find(marker)
        if idx != -1:
            payload = line[idx + len(marker) :].strip()
            records.append(json.loads(payload))

    return proc.returncode, records, combined_out


def run_lean4checker_fresh(module_name: str, checker_bin: str = "lean4checker") -> dict[str, Any]:
    """Varsa lean4checker --fresh adimini calistirir; kurulu degilse durustce bildirir."""
    resolved = shutil.which(checker_bin)
    if not resolved:
        return {
            "available": False,
            "returncode": None,
            "module": module_name,
            "detail": f"{checker_bin} binary not found in PATH",
        }
    proc = subprocess.run(
        [resolved, "--fresh", module_name],
        capture_output=True,
        text=True,
        check=False,
    )
    return {
        "available": True,
        "returncode": proc.returncode,
        "module": module_name,
        "stdout": proc.stdout.strip(),
        "stderr": proc.stderr.strip(),
    }


class MetaAuditGateSelfTests(unittest.TestCase):
    """Deterministik birim test paketi (--self-test)."""

    VALID_HEADER = (
        "import Lean4MetaAudit\n\n"
        "/-!\n"
        "@genel_kanit: main_thm\n"
        "KANITLANAN:\n"
        "- main_thm tum dogal sayilar icin dogrulandi.\n"
        "KANITLANMAYAN:\n"
        "- Rasyonel genelleme kapsam disidir.\n"
        "-/\n"
    )

    def test_missing_rule_b_header_rejected(self) -> None:
        src = "theorem main_thm (n : Nat) : n = n := rfl\n"
        hdr = parse_rule_b_header(src)
        self.assertFalse(hdr["valid"])

    def test_import_before_module_docstring_accepted(self) -> None:
        hdr = parse_rule_b_header(self.VALID_HEADER)
        self.assertTrue(hdr["valid"])
        self.assertEqual(hdr["general_claims"], ["main_thm"])

    def test_surface_smuggling_ignores_docstrings_catches_code(self) -> None:
        safe_src = self.VALID_HEADER + "-- @[implemented_by fake]\ntheorem main_thm (n : Nat) : n = n := rfl\n"
        self.assertEqual(scan_unsafe_surface(safe_src), [])

        bad_src = self.VALID_HEADER + "@[implemented_by fake]\ndef evil : Nat := 0\n"
        self.assertEqual(len(scan_unsafe_surface(bad_src)), 1)

    def test_unsafe_theorem_caught_without_leading_space_bug(self) -> None:
        bad_src = self.VALID_HEADER + "unsafe theorem bad_thm : True := trivial\n"
        self.assertEqual(len(scan_unsafe_surface(bad_src)), 1)

    def test_escaped_backslash_quote_in_string_strip(self) -> None:
        src = r'def s : String := "abc\\" -- real comment' + "\ntheorem ok : True := trivial\n"
        cleaned = strip_lean_comments(src)
        self.assertNotIn("real comment", cleaned)
        self.assertIn("theorem ok", cleaned)

    def test_vacuous_and_circular_verdicts_blocked(self) -> None:
        hdr = parse_rule_b_header(self.VALID_HEADER)
        records = [{"declName": "Demo.main_thm", "verdict": "RED_CELISKILI_BOS_HIPOTEZ"}]
        res = evaluate_audit_records(hdr, [], records, ["main_thm"])
        self.assertFalse(res["passed"])

    def test_finite_or_conditional_claimed_as_general_blocked(self) -> None:
        hdr = parse_rule_b_header(self.VALID_HEADER)
        records = [{"declName": "Demo.main_thm", "verdict": "UYARI_SONLU_NOKTA_SINAMASI"}]
        res = evaluate_audit_records(hdr, [], records, ["main_thm"])
        self.assertFalse(res["passed"])
        self.assertTrue(any("Kural-b ihlali" in err for err in res["blocking_errors"]))

    def test_disclosed_helper_lemma_passes_with_warning(self) -> None:
        hdr = parse_rule_b_header(self.VALID_HEADER)
        records = [
            {"declName": "Demo.helper_lemma", "verdict": "UYARI_HIPOTEZLI_TEOREM"},
            {"declName": "Demo.main_thm", "verdict": "GECTI_GENEL_KOSULSUZ"},
        ]
        res = evaluate_audit_records(hdr, [], records, ["helper_lemma", "main_thm"])
        self.assertTrue(res["passed"])
        self.assertEqual(len(res["warnings"]), 1)

    def test_unaudited_declaration_bypass_blocked(self) -> None:
        hdr = parse_rule_b_header(self.VALID_HEADER)
        records = [{"declName": "Demo.main_thm", "verdict": "GECTI_GENEL_KOSULSUZ"}]
        res = evaluate_audit_records(hdr, [], records, ["main_thm", "hidden_thm"])
        self.assertFalse(res["passed"])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Lean 4 Meta-Denetim CI Kapisi")
    parser.add_argument("--self-test", action="store_true", help="Dahili birim testlerini calistirir.")
    parser.add_argument("--target", type=pathlib.Path, help="Denetlenecek .lean dosyasi.")
    parser.add_argument("--lean-bin", default="lean", help="Lean 4 ikili calistirilabilir yolu.")
    parser.add_argument("--lean-path", action="append", type=pathlib.Path, default=[], help="Ek LEAN_PATH dizini.")
    parser.add_argument("--lean4checker-module", default=None, help="Opsiyonel lean4checker --fresh modul adi.")
    parser.add_argument("--emit-manifest", type=pathlib.Path, help="Kanit Kurali-(a) SHA-256 manifest cikti yolu.")
    args = parser.parse_args(argv)

    if args.self_test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(MetaAuditGateSelfTests)
        runner = unittest.TextTestRunner(verbosity=2)
        result = runner.run(suite)
        return 0 if result.wasSuccessful() else 1

    if args.target is None:
        parser.error("Ya --self-test ya da --target verilmelidir.")

    target_path: pathlib.Path = args.target.resolve()
    source_text = target_path.read_text(encoding="utf-8")
    header_info = parse_rule_b_header(source_text)
    surface_issues = scan_unsafe_surface(source_text)
    declared_names = discover_declarations(source_text)
    lean_rc, records, raw_log = run_lean_meta_audit(
        target_path,
        lean_bin=args.lean_bin,
        lean_path_dirs=args.lean_path,
    )

    eval_res = evaluate_audit_records(header_info, surface_issues, records, declared_names)
    if lean_rc != 0:
        eval_res["passed"] = False
        eval_res["blocking_errors"].append(f"Lean derleyici cikis kodu sifir degil: {lean_rc}")

    checker_res = None
    if args.lean4checker_module:
        checker_res = run_lean4checker_fresh(args.lean4checker_module)
        if checker_res["available"] and checker_res["returncode"] != 0:
            eval_res["passed"] = False
            eval_res["blocking_errors"].append(
                f"lean4checker --fresh basarisiz (rc={checker_res['returncode']})."
            )

    exit_code = 0 if eval_res["passed"] else 2
    manifest = {
        "konu": "KONU-3-LEAN4-META-DENETIM",
        "target_file": str(target_path),
        "target_sha256": sha256_of_file(target_path),
        "lean_exit_code": lean_rc,
        "gate_exit_code": exit_code,
        "passed": eval_res["passed"],
        "blocking_errors": eval_res["blocking_errors"],
        "warnings": eval_res["warnings"],
        "records": records,
        "lean4checker": checker_res,
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
    }

    if args.emit_manifest:
        args.emit_manifest.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        manifest["manifest_sha256"] = sha256_of_file(args.emit_manifest)

    print(json.dumps(manifest, indent=2, ensure_ascii=False))
    if lean_rc != 0 and not records:
        print(raw_log, file=sys.stderr)
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
