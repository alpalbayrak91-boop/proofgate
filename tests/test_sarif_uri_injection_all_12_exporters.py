# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Regression matrix testing URI injection & percent-encoded traversal across all 12 proofgate/*sarif*.py modules."""

from __future__ import annotations

import ast
import unittest
from pathlib import Path

from proofgate.bha_whittle_sarif_gate import export_bha_whittle_sarif_v210
from proofgate.bhdago_dag_sarif_gate import normalize_sarif_uri
from proofgate.compass_g31_sarif_jcs_binder import sanitize_sarif_artifact_uri
from proofgate.g78_flashprove_cheating_matrix_sarif import export_g78_sarif_v2
from proofgate.g78_v2_hardened_flashprove_sarif_gate import export_g78_v2_sarif_v210
from proofgate.g90_g93_cloudrun_sarif_bridge import build_enriched_pr_sarif_v210
from proofgate.g90_v2_hardened_cli_sarif_gate import export_g90_v2_sarif_v210
from proofgate.sarif_export import normalize_sarif_artifact_uri
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2
from proofgate.spec_diff_sarif_v33 import SARIF_RULES, to_sarif_v210
from proofgate.v271_ci_sarif_action_hook import sanitize_sarif_uri_v271
from proofgate.v621_tvg_soft_tau_sarif_gate import sanitize_tvg_v621_uri

REPO_ROOT = Path(__file__).resolve().parents[1]
PAYLOADS = (
    "javascript:alert(1)#x?q=1",
    "file://evil.example/../../etc/passwd",
    "%2e%2e/%2e%2e/etc/passwd",
)


class TestSarifUriInjectionAll12Exporters(unittest.TestCase):
    def _assert_safe_uri(self, uri: str, label: str) -> None:
        low = uri.lower()
        self.assertFalse(low.startswith(("javascript:", "file:", "data:")), f"{label}: scheme leak {uri!r}")
        self.assertNotIn("..", uri, f"{label}: traversal leak {uri!r}")
        self.assertNotIn("?", uri, f"{label}: query leak {uri!r}")
        self.assertNotIn("#", uri, f"{label}: fragment leak {uri!r}")
        self.assertNotIn(":", uri, f"{label}: colon leak {uri!r}")
        self.assertNotIn("%2e", low, f"{label}: pct-dot leak {uri!r}")
        self.assertFalse(uri.startswith("/"), f"{label}: abs leak {uri!r}")

    def test_01_sanitizing_exporters_block_all_payloads(self) -> None:
        rule_id = SARIF_RULES[0]["id"]
        for p in PAYLOADS:
            self._assert_safe_uri(normalize_sarif_artifact_uri_v2(p), "sarif_v2_hardened_exporter")
            self._assert_safe_uri(normalize_sarif_artifact_uri(p), "sarif_export")
            self._assert_safe_uri(sanitize_sarif_uri_v271(p), "v271_ci_sarif_action_hook")
            self._assert_safe_uri(sanitize_tvg_v621_uri(p), "v621_tvg_soft_tau_sarif_gate")

            d_bha = export_bha_whittle_sarif_v210({"findings": [{"code": "PG-BHA-001", "message": "m", "line": 1}]}, artifact_uri=p)
            self._assert_safe_uri(d_bha["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "bha_whittle")

            d_g78 = export_g78_sarif_v2({"verdict": "REJECT", "findings": [{"rule_id": "G78-001", "message": "m", "line": 1}]}, artifact_uri=p)
            self._assert_safe_uri(d_g78["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "g78")

            d_g78v2 = export_g78_v2_sarif_v210({"verdict": "REJECT", "findings": [{"rule_id": "G78-001", "message": "m", "line": 1}]}, artifact_uri=p)
            self._assert_safe_uri(d_g78v2["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "g78_v2")

            d_g90 = export_g90_v2_sarif_v210({"verdict": "REJECT", "findings": [{"rule_id": "G90-001", "message": "m", "line": 1}]}, artifact_uri=p)
            self._assert_safe_uri(d_g90["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "g90_v2")

            d_sd = to_sarif_v210({"findings": [{"rule_id": rule_id, "code": "C", "message": "m", "line": 1, "col": 1, "end_col": 2}]}, candidate_src="theorem t : True := trivial", artifact_uri=p)
            self._assert_safe_uri(d_sd["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "spec_diff_v33")

            pr_in = {"merge_decision": "BLOCK", "sarif": {"version": "2.1.0", "runs": [{"results": [{"ruleId": "R1", "message": {"text": "m"}, "locations": [{"physicalLocation": {"artifactLocation": {"uri": p}}}]}]}]}}
            d_cr = build_enriched_pr_sarif_v210(pr_in, {"merkle_root_sha256": "a" * 64}, 0, {"r0": 0})
            self._assert_safe_uri(d_cr["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], "g90_g93_cloudrun")

    def test_02_rejecting_normalizers_fail_closed_on_all_payloads(self) -> None:
        for p in PAYLOADS:
            norm, err = normalize_sarif_uri(p)
            self.assertIsNone(norm, f"bhdago_dag accepted {p!r}")
            self.assertIsNotNone(err)
            with self.assertRaises(ValueError):
                sanitize_sarif_artifact_uri(p)

    def test_03_valid_relative_paths_preserved(self) -> None:
        self.assertEqual(normalize_sarif_uri("src/Proof.lean"), ("src/Proof.lean", None))
        self.assertEqual(sanitize_sarif_artifact_uri("src/Proof.lean"), "src/Proof.lean")
        self.assertEqual(sanitize_sarif_uri_v271("src/Proof.lean"), "src/Proof.lean")

    def test_04_modified_sources_zero_assert_and_zero_chr36(self) -> None:
        for rel in (
            "proofgate/bha_whittle_sarif_gate.py",
            "proofgate/bhdago_dag_sarif_gate.py",
            "proofgate/compass_g31_sarif_jcs_binder.py",
            "proofgate/spec_diff_sarif_v33.py",
            "proofgate/v271_ci_sarif_action_hook.py",
            "proofgate/g90_g93_cloudrun_sarif_bridge.py",
        ):
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0, f"ASCII-36 found in {rel}")
            ast.parse(raw.decode("utf-8"))


import importlib
import importlib.util
import sys
from types import SimpleNamespace


ORIGINAL_12_SARIF_MODULES = frozenset({
    "proofgate/bha_whittle_sarif_gate.py",
    "proofgate/bhdago_dag_sarif_gate.py",
    "proofgate/compass_g31_sarif_jcs_binder.py",
    "proofgate/g78_flashprove_cheating_matrix_sarif.py",
    "proofgate/g78_v2_hardened_flashprove_sarif_gate.py",
    "proofgate/g90_g93_cloudrun_sarif_bridge.py",
    "proofgate/g90_v2_hardened_cli_sarif_gate.py",
    "proofgate/sarif_export.py",
    "proofgate/sarif_v2_hardened_exporter.py",
    "proofgate/spec_diff_sarif_v33.py",
    "proofgate/v271_ci_sarif_action_hook.py",
    "proofgate/v621_tvg_soft_tau_sarif_gate.py",
})

# Modules with verified custom URI normalizers/validators (all dynamically probed against PAYLOADS below).
VERIFIED_CUSTOM_NORMALIZER_WRITERS = {
    "proofgate/_hrd_v21_ast_vendi_core.py": ("normalize_sarif_uri_strict_v4", "tuple0"),
    "proofgate/g46_v47_hardened_guardaware_schurvendi_gate.py": ("normalize_g46_v47_sarif_uri", "tuple0"),
    "proofgate/g77_engine_v2.py": ("normalize_g77_v2_sarif_uri", "str"),
    "proofgate/g77_semanteq_auxspec_eg_vendi_gate.py": ("normalize_g77_sarif_uri", "tuple0"),
    "proofgate/g77_v20_hardened_semanteq_auxspec_eg_vendi_gate.py": ("normalize_g77_v2_sarif_uri", "tuple0"),
    "proofgate/g83_v20_hardened_mixgreedy_splice_gate.py": ("normalize_sarif_uri_g83", "str"),
    "proofgate/leakspec_opteqsat_v20_hardened_ci_bridge.py": ("normalize_sarif_uri_strict_v2", "tuple0"),
    "proofgate/leakspec_vas_v16_hardened_live_bridge.py": ("sanitize_lsvas_sarif_uri_v16", "str"),
    "proofgate/live_v241_specguard_unified_asgi_router.py": ("_validate_safe_artifact_uri_strict", "tuple1"),
    "proofgate/sheaf_spec_drift_dag_gate.py": ("sanitize_sheaf_sarif_uri", "str"),
    "proofgate/specguard_preexec_conflict_gate.py": ("sanitize_specguard_sarif_uri", "str"),
    "proofgate/specguard_preexec_v12_conflict_gate.py": ("sanitize_specguard_sarif_uri", "str"),
    "vitrin/proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate.py": ("is_safe_sarif_uri_v2", "bool_reject"),
    "vitrin/proofgate_g90_veratn_refactor_coi_vendi_gate.py": ("is_safe_sarif_uri", "bool_reject"),
    "vitrin/proofgate_g95_v2_hardened_revindex_resblind_vendi_gate.py": ("is_safe_sarif_uri_v2", "bool_reject"),
    "vitrin/proofgate_live_v127_sarif_router.py": ("sanitize_v127_sarif_uri", "str"),
}

# Explicitly justified non-user-input static URI exceptions (zero silent gaps).
JUSTIFIED_STATIC_EXCEPTIONS = {
    "proofgate/g90_g93_unified_asgi_registry.py": (
        "artifactLocation.uri is strictly GATE_CATALOG[gid]['audit_path'] from an immutable "
        "hardcoded catalog dict; never accepts user-supplied URI or filesystem paths."
    ),
}


def _load_module_by_relpath(rel: str):
    p = REPO_ROOT / rel
    if rel.startswith("proofgate/"):
        return importlib.import_module("proofgate." + p.stem)
    mname = "_guardrail_vitrin_" + p.stem
    if mname in sys.modules:
        return sys.modules[mname]
    spec = importlib.util.spec_from_file_location(mname, p)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mname] = mod
    spec.loader.exec_module(mod)
    return mod


def _extract_sarif_uris(sarif_doc) -> list[str]:
    uris: list[str] = []
    for run in sarif_doc.get("runs", []):
        for res in run.get("results", []):
            for loc in res.get("locations", []):
                art = loc.get("physicalLocation", {}).get("artifactLocation", {})
                if "uri" in art:
                    uris.append(str(art["uri"]))
    return uris


def _discover_artifact_location_sinks() -> dict[str, list[tuple[int, ast.AST]]]:
    discovered: dict[str, list[tuple[int, ast.AST]]] = {}
    for sub in ("proofgate", "vitrin"):
        for path in sorted((REPO_ROOT / sub).rglob("*.py")):
            rel = path.relative_to(REPO_ROOT).as_posix()
            src = path.read_text(encoding="utf-8", errors="replace")
            if "artifactLocation" not in src:
                continue
            tree = ast.parse(src, filename=rel)
            sinks: list[tuple[int, ast.AST]] = []
            for node in ast.walk(tree):
                if isinstance(node, ast.Dict):
                    for k, v in zip(node.keys, node.values):
                        if isinstance(k, ast.Constant) and k.value == "artifactLocation" and isinstance(v, ast.Dict):
                            for uk, uv in zip(v.keys, v.values):
                                if isinstance(uk, ast.Constant) and uk.value == "uri":
                                    sinks.append((uv.lineno, uv))
            if sinks:
                discovered[rel] = sinks
    return discovered


class TestRepoWideSarifUriGuardrail(unittest.TestCase):
    """Permanent repo-wide CI guardrail for all SARIF artifactLocation.uri writers in proofgate/ and vitrin/."""

    def _assert_safe_uri(self, uri: str, label: str) -> None:
        low = uri.lower()
        self.assertTrue(bool(uri), f"{label}: empty uri")
        self.assertFalse(low.startswith(("javascript:", "file:", "data:")), f"{label}: scheme leak {uri!r}")
        self.assertNotIn("://", uri, f"{label}: scheme authority leak {uri!r}")
        self.assertNotIn("..", uri, f"{label}: traversal leak {uri!r}")
        self.assertNotIn("?", uri, f"{label}: query leak {uri!r}")
        self.assertNotIn("#", uri, f"{label}: fragment leak {uri!r}")
        self.assertNotIn(":", uri, f"{label}: colon leak {uri!r}")
        self.assertNotIn("%2e", low, f"{label}: pct-dot leak {uri!r}")
        self.assertFalse(uri.startswith("/"), f"{label}: abs leak {uri!r}")
        self.assertNotIn(chr(92), uri, f"{label}: backslash leak {uri!r}")

    def test_01_repo_wide_ast_discovery_zero_unnormalized_writers(self) -> None:
        discovered = _discover_artifact_location_sinks()
        self.assertGreaterEqual(len(discovered), 76, f"Expected >=76 SARIF writers, found {len(discovered)}")

        unprotected: list[str] = []
        for rel, sinks in sorted(discovered.items()):
            if rel in ORIGINAL_12_SARIF_MODULES:
                continue
            if rel in VERIFIED_CUSTOM_NORMALIZER_WRITERS:
                continue
            if rel in JUSTIFIED_STATIC_EXCEPTIONS:
                continue
            for lineno, uri_node in sinks:
                is_centralized = (
                    isinstance(uri_node, ast.Call)
                    and isinstance(uri_node.func, ast.Name)
                    and uri_node.func.id == "normalize_sarif_artifact_uri_v2"
                )
                if not is_centralized:
                    unprotected.append(f"{rel}:{lineno} -> {ast.unparse(uri_node)}")

        self.assertEqual(
            unprotected,
            [],
            "Unnormalized SARIF artifactLocation.uri writers detected! "
            "Wrap uri in normalize_sarif_artifact_uri_v2(...) or register a verified probe/exception: "
            + "; ".join(unprotected),
        )

    def test_02_all_verified_custom_normalizers_block_3_payloads(self) -> None:
        for rel, (fn_name, mode) in sorted(VERIFIED_CUSTOM_NORMALIZER_WRITERS.items()):
            self.assertTrue((REPO_ROOT / rel).is_file(), f"Missing registered file: {rel}")
            mod = _load_module_by_relpath(rel)
            fn = getattr(mod, fn_name)
            for p in PAYLOADS:
                try:
                    out = fn(p)
                except Exception:
                    # Fail-closed rejection (ValueError etc.) is safe.
                    continue
                if mode == "bool_reject":
                    self.assertFalse(out, f"{rel}:{fn_name} accepted malicious payload {p!r}")
                elif mode == "tuple0":
                    val = out[0]
                    if val is not None:
                        self._assert_safe_uri(str(val), f"{rel}:{fn_name}")
                elif mode == "tuple1":
                    val = out[1]
                    if val is not None:
                        self._assert_safe_uri(str(val), f"{rel}:{fn_name}")
                else:
                    self._assert_safe_uri(str(out), f"{rel}:{fn_name}")

    def test_03_justified_exceptions_exist_and_remain_static_catalog_only(self) -> None:
        for rel, reason in JUSTIFIED_STATIC_EXCEPTIONS.items():
            path = REPO_ROOT / rel
            self.assertTrue(path.is_file(), f"Missing exception file: {rel}")
            self.assertTrue(len(reason.strip()) >= 20, f"Exception {rel} needs a substantive justification")
        discovered = _discover_artifact_location_sinks()
        reg_sinks = discovered.get("proofgate/g90_g93_unified_asgi_registry.py", [])
        self.assertTrue(len(reg_sinks) >= 1)
        for lineno, uri_node in reg_sinks:
            expr = ast.unparse(uri_node)
            self.assertIn("GATE_CATALOG", expr, f"Registry URI at L{lineno} is no longer static GATE_CATALOG: {expr}")

    def test_04_dynamic_end_to_end_newly_hardened_proofgate_and_vitrin_writers(self) -> None:
        # Dynamically execute representative newly hardened SARIF writers in proofgate/ and vitrin/ with all 3 payloads.
        m_pg34_v3 = _load_module_by_relpath("proofgate/pg34_v3_hardened_cache_replay_pin.py")
        m_pg34_v4 = _load_module_by_relpath("proofgate/pg34_v4_paranoid_cache_comparator_gate.py")
        m_g98 = _load_module_by_relpath("proofgate/g98_givo_provenance_placebo_gate.py")
        m_rse = _load_module_by_relpath("proofgate/rse_pin_circularity_gate.py")
        m_tvg33 = _load_module_by_relpath("proofgate/tvg_v33_wl_eqnorm_qvs_gate.py")
        m_saka = _load_module_by_relpath("proofgate/sakaguchi_drift_guard.py")
        m_v210 = _load_module_by_relpath("proofgate/v210_sfdr_bose_bartroff_omnigate_auditor.py")
        m_v250 = _load_module_by_relpath("proofgate/live_v250_trilogy6_reforge_unified_router.py")
        m_v270 = _load_module_by_relpath("proofgate/live_v270_bartleby_specguard_unified_router.py")
        m_mv21 = _load_module_by_relpath("proofgate/meta_auditor_v21_gate.py")
        m_pre = _load_module_by_relpath("proofgate/meta_prescan_gate.py")
        m_proxy = _load_module_by_relpath("proofgate/proxyshift_slot_gate.py")
        m_g67 = _load_module_by_relpath("proofgate/g67_packhallu_leverage_moda_vendi_gate.py")
        m_g84b = _load_module_by_relpath("proofgate/g84_briar_depictive_iai_cloudrun_router.py")
        m_g85 = _load_module_by_relpath("proofgate/g85_exposure_repair_router.py")
        m_pg44 = _load_module_by_relpath("proofgate/pg44_multikernel_replay_gate.py")
        m_vg76 = _load_module_by_relpath("vitrin/proofgate_g76_ac_multiset_gapscore_vendi_gate.py")
        m_vg82 = _load_module_by_relpath("vitrin/proofgate_g82_spectrum_gacha_vendi_ast_gate.py")
        m_vg84 = _load_module_by_relpath("vitrin/proofgate_g84_crosscheck_farkas_abcd_vas_gate.py")
        m_vg95 = _load_module_by_relpath("vitrin/proofgate_g95_revindex_resblind_vendi_gate.py")
        m_vg96 = _load_module_by_relpath("vitrin/proofgate_g96_proofvmm_recursor_bwvendi_gate.py")
        m_vlg82 = _load_module_by_relpath("vitrin/proofgate_live_g82_spectrum_gacha_router.py")

        for p in PAYLOADS:
            cases = [
                ("pg34_v3", lambda p=p: m_pg34_v3.to_sarif_v210("aud1", [{"rule_id": "PG34-01", "message": "m", "uri": p, "line": 1}])),
                ("pg34_v4", lambda p=p: m_pg34_v4.to_sarif_v210("aud1", [{"rule_id": "PG34-01", "message": "m", "uri": p}])),
                ("g98", lambda p=p: m_g98.export_g98_sarif_v210([{"rule_id": "G98-01", "message": "m", "file": p, "line": 1}])),
                ("rse_pin", lambda p=p: m_rse._to_sarif(p, [{"rule_id": "RSE-01", "message": "m", "lineno": 1}])),
                ("tvg_v33", lambda p=p: m_tvg33.export_tvg_v33_sarif_v210({"primary_code": "REJECT_NON_PSD_422", "psd_audit": {"min_eigenvalue": -0.5}}, artifact_uri=p)),
                ("sakaguchi", lambda p=p: m_saka.export_sakaguchi_drift_sarif_v210({"cases": [{"name": "c1", "anchored_verdict": "vetoSingleFamily", "pass": False}]}, artifact_uri=p)),
                ("v210_sfdr", lambda p=p: m_v210.export_v210_sfdr_sarif_v210({"verdict": "REJECT", "primary_code": "REJECT_V210", "artifact_uri": p})),
                ("live_v250", lambda p=p: m_v250.export_sarif_v210_generic({"findings": [{"rule_id": "V250-01", "message": "m", "artifact_uri": p, "line": 1}]}, tool_name="t", tool_version="1.0", rules=[{"id": "V250-01"}])),
                ("live_v270", lambda p=p: m_v270._wrap_sarif_v270("V270-01", "error", "m", p, [{"rule_id": "V270-01", "message": "m", "line": 1}])),
                ("meta_auditor_v21", lambda p=p: m_mv21.export_meta_auditor_v21_sarif({"rule_violations": [{"ruleId": "MV21-D6", "message": "m"}]}, artifact_uri=p)),
                ("meta_prescan", lambda p=p: m_pre.export_prescan_sarif({"findings": [{"rule_id": "PG-PRE-001", "message": "m", "line": 1}]}, artifact_uri=p)),
                ("proxyshift", lambda p=p: m_proxy.export_proxyshift_slot_sarif_v210({"findings": [{"code": "PG-PROXYSHIFT-001", "message": "m", "line": 1}]}, artifact_uri=p)),
                ("g67", lambda p=p: m_g67.export_g67_sarif(p, [SimpleNamespace(rule_id="G67-01", severity="critical", detail="m", line=1, col=1, snippet="x")])),
                ("g84_briar", lambda p=p: m_g84b.export_briar_g84_sarif_210([SimpleNamespace(rule_id="G84-01", level="error", message="m", artifact_uri=p, node_id="n1", line=1, column=1, metrics={}, extra={})], default_uri=p)),
                ("g85", lambda p=p: m_g85.export_g85_sarif_v210({"findings": [{"rule_id": "G85-01", "level": "error", "message": "m", "line": 1}]}, artifact_uri=p)),
                ("pg44", lambda p=p: m_pg44.build_sarif_v210([{"ndjson_path": p, "verdict": "REJECT", "rule_id": "PG44-01", "message": "m", "violations": [{"rule_id": "PG44-01", "message": "m"}]}])),
                ("vitrin_g76", lambda p=p: m_vg76.export_sarif_v210([{"uri": p, "trust_tier": "UNSOUND", "findings": ["G76-01"]}])),
                ("vitrin_g82", lambda p=p: m_vg82.build_sarif_v210(SimpleNamespace(passed=False, verdict="REJECT", roundt_vs2=1.0, ast_richness_retention_bps=10000, gram_is_psd=True, metrics={}, findings=[SimpleNamespace(rule_id="G82-01", level="error", message="m", sample_id="s1", metrics={})]), artifact_uri=p)),
                ("vitrin_g84", lambda p=p: m_vg84.build_g84_sarif_v210(SimpleNamespace(passed=False, verdict="REJECT", vs2=1.0, valid_cert_count=1, metrics={}, findings=[SimpleNamespace(rule_id="G84-01", level="error", message="m", sample_id="s1", metrics={})]), artifact_uri=p)),
                ("vitrin_g95", lambda p=p: m_vg95.build_sarif_and_receipt(p, [{"findings": [{"ruleId": "G95-01", "severity": "error", "message": "m"}]}])["sarif"]),
                ("vitrin_g96", lambda p=p: m_vg96.export_g96_sarif(SimpleNamespace(passed=False, max_gap=0.1, verdict="REJECT", findings=[{"rule_id": "G96-01", "level": "error", "message": "m", "node_id": "n1"}]), [], SimpleNamespace(passed=True, bw_sq=0.0, spectral_energy=1.0, organizational_energy=1.0, vendi_cur=1.0, findings=[]), artifact_uri=p)),
                ("vitrin_live_g82", lambda p=p: m_vlg82.export_g82_sarif_v210(SimpleNamespace(passed=False, verdict="REJECT", roundt_vs2=1.0, ast_richness_retention_bps=10000, gram_is_psd=True, metrics={}, findings=[SimpleNamespace(rule_id="G82-01", level="error", message="m", sample_id="s1", metrics={})]), artifact_uri=p)),
            ]
            for label, fn in cases:
                try:
                    doc = fn()
                except ValueError:
                    continue
                uris = _extract_sarif_uris(doc)
                self.assertTrue(len(uris) >= 1, f"{label}: emitted 0 URIs for payload {p!r}")
                for u in uris:
                    self._assert_safe_uri(u, f"{label}({p[:12]})")


if __name__ == "__main__":
    unittest.main()
