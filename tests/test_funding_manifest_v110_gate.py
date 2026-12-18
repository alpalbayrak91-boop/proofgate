# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate FLOSS funding.json v1.1.0 and PG17 NLnet civil-time deadline gate."""
from __future__ import annotations

import copy
import json
import pathlib
import re
import unittest

from proofgate.funding_manifest_v110_gate import (
    audit_funding_manifest_v110,
    audit_well_known_manifest_urls,
    evaluate_pg17_nlnet_1100z_check,
    evaluate_pg17_nlnet_amsterdam_noon_check,
)
from proofgate.lean_gate import strip_lean_comments_and_strings

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestFundingManifestV110AndNlnetCivilTimeGate(unittest.TestCase):
    def _load_repo_funding(self) -> dict:
        return json.loads((REPO_ROOT / "funding.json").read_text(encoding="utf-8"))

    def test_repo_funding_json_passes_v110_draft07_and_def02(self) -> None:
        payload = self._load_repo_funding()
        res = audit_funding_manifest_v110(payload)
        self.assertTrue(res["valid"], f"Unexpected funding.json errors: {res['errors']}")
        self.assertEqual(res["errors"], [])
        self.assertEqual(res["stats"]["projects"], 1)
        self.assertEqual(res["stats"]["channels"], 3)
        self.assertEqual(res["stats"]["plans"], 3)
        self.assertEqual(res["stats"]["active_plans"], 3)
        self.assertEqual(len(res["warnings"]), 3)

    def test_repo_well_known_funding_manifest_urls_valid(self) -> None:
        wk_text = (REPO_ROOT / ".well-known" / "funding-manifest-urls").read_text(encoding="utf-8")
        res = audit_well_known_manifest_urls(
            wk_text,
            expected_manifest_url="https://raw.githubusercontent.com/alpalbayrak91-boop/proofgate/main/funding.json",
        )
        self.assertTrue(res["valid"], f"Unexpected well-known errors: {res['errors']}")
        self.assertEqual(len(res["urls"]), 1)

    def test_strict_raw_wellknown_flags_github_blob_html_wrapper(self) -> None:
        payload = self._load_repo_funding()
        res = audit_funding_manifest_v110(payload, strict_raw_wellknown=True)
        self.assertFalse(res["valid"])
        self.assertEqual(len(res["errors"]), 3)
        for err in res["errors"]:
            self.assertIn("github_blob_returns_text_html_prefer_raw_path", err)

    def test_rejects_def02_personal_gmail_empty_channels_and_dangling_refs(self) -> None:
        bad = {
            "version": "v1.0.0",
            "entity": {
                "type": "individual",
                "role": "owner",
                "name": "Test Maintainer",
                "email": "maintainer@gmail.com",
                "description": "Reach me at backup@googlemail.com",
                "webpageUrl": {"url": "https://github.com/example"},
            },
            "funding": {"channels": [], "plans": []},
        }
        res = audit_funding_manifest_v110(bad)
        self.assertFalse(res["valid"])
        self.assertIn("version:expected_v1.1.0_got_v1.0.0", res["errors"])
        self.assertIn("entity.email:personal_gmail_pii_forbidden", res["errors"])
        self.assertIn("entity.description:personal_gmail_pii_forbidden", res["errors"])
        self.assertIn("funding.channels:empty_channels_def02", res["errors"])
        self.assertIn("funding.plans:empty_plans_def02", res["errors"])

    def test_rejects_dangling_channel_duplicate_guid_and_bool_number_confusion(self) -> None:
        payload = copy.deepcopy(self._load_repo_funding())
        payload["funding"]["channels"].append(
            {
                "guid": "github-sponsors-channel",
                "type": "other",
                "address": "https://example.org",
            }
        )
        payload["funding"]["plans"][0]["channels"] = ["nonexistent-channel"]
        payload["funding"]["plans"][0]["amount"] = True
        payload["funding"]["plans"][0]["currency"] = "usd"
        payload["funding"]["history"] = [{"year": True, "currency": "USD"}]
        res = audit_funding_manifest_v110(payload)
        self.assertFalse(res["valid"])
        self.assertIn("funding.channels[3].guid:duplicate:github-sponsors-channel", res["errors"])
        self.assertIn("funding.plans[0].channels[0]:dangling_channel_ref:nonexistent-channel", res["errors"])
        self.assertIn("funding.plans[0].amount:type_not_number", res["errors"])
        self.assertIn("funding.plans[0].currency:invalid_iso4217:usd", res["errors"])
        self.assertIn("funding.history[0].year:type_not_integer", res["errors"])

    def test_rejects_well_known_cross_hostname_spoofing(self) -> None:
        payload = copy.deepcopy(self._load_repo_funding())
        payload["entity"]["webpageUrl"]["wellKnown"] = (
            "https://attacker.example/.well-known/funding-manifest-urls"
        )
        res = audit_funding_manifest_v110(payload)
        self.assertFalse(res["valid"])
        self.assertIn(
            "entity.webpageUrl.wellKnown:hostname_mismatch:attacker.example!=github.com",
            res["errors"],
        )

    def test_pg17_nlnet_1100z_24_case_utc_and_non_utc_boundary_matrix(self) -> None:
        cases = [
            ("P01_UTC_Z", "NLnet Foundation", "2027-01-03 11:00:00Z", True, "00000"),
            ("P02_UTC_PLUS00", "NLnet Foundation", "2027-02-01 11:00:00+00:00", True, "00000"),
            ("P03_CET_PLUS01", "NLnet Foundation", "2027-02-01 12:00:00+01:00", True, "00000"),
            ("P04_TRT_PLUS03", "NLnet Foundation", "2027-02-01 14:00:00+03:00", True, "00000"),
            ("P05_EST_MINUS05", "NLnet Foundation", "2027-02-01 06:00:00-05:00", True, "00000"),
            ("P06_IST_HALF_HOUR_PLUS0530", "NLnet Foundation", "2027-02-01 16:30:00+05:30", True, "00000"),
            ("P07_NPT_QUARTER_HOUR_PLUS0545", "NLnet Foundation", "2027-02-01 16:45:00+05:45", True, "00000"),
            ("P08_NEXT_DAY_PLUS13", "NLnet Foundation", "2027-02-02 00:00:00+13:00", True, "00000"),
            ("P09_PREV_DAY_MINUS12", "NLnet Foundation", "2027-01-31 23:00:00-12:00", True, "00000"),
            ("P10_IANA_AMS_WINTER_CET", "NLnet Foundation", "2027-02-01 12:00:00 Europe/Amsterdam", True, "00000"),
            ("P11_UTC_ZERO_MICROSEC", "NLnet Foundation", "2027-02-01 11:00:00.000000+00:00", True, "00000"),
            ("P12_NON_NLNET_BYPASS", "Sovereign Tech Agency", "2027-02-21 15:48:30+00:00", True, "00000"),
            ("N01_UTC_MINUS_1S", "NLnet Foundation", "2027-01-03 10:59:59Z", False, "23514"),
            ("N02_UTC_PLUS_1S", "NLnet Foundation", "2027-01-03 11:00:01Z", False, "23514"),
            ("N03_UTC_MINUS_1US", "NLnet Foundation", "2027-01-03 10:59:59.999999+00:00", False, "23514"),
            ("N04_UTC_PLUS_1US", "NLnet Foundation", "2027-01-03 11:00:00.000001+00:00", False, "23514"),
            ("N05_DEF04_PLUS_13S_UTC", "NLnet Foundation", "2027-01-03 11:00:13+00:00", False, "23514"),
            ("N06_MIDNIGHT_PLUS_13H_UTC", "NLnet Foundation", "2027-01-04 00:00:00+00:00", False, "23514"),
            ("N07_UNCONVERTED_1100_CET_PLUS01", "NLnet Foundation", "2027-02-01 11:00:00+01:00", False, "23514"),
            ("N08_UNCONVERTED_1100_TRT_PLUS03", "NLnet Foundation", "2027-02-01 11:00:00+03:00", False, "23514"),
            ("N09_UNCONVERTED_1100_EST_MINUS05", "NLnet Foundation", "2027-02-01 11:00:00-05:00", False, "23514"),
            ("N10_HALF_HOUR_IST_PLUS_1S", "NLnet Foundation", "2027-02-01 16:30:01+05:30", False, "23514"),
            ("N11_SUMMER_CEST_1200_AMS", "NLnet Foundation", "2027-04-01 12:00:00 Europe/Amsterdam", False, "23514"),
            ("N12_NULL_NOT_NULL_COL", "NLnet Foundation", None, False, "23502"),
        ]
        for cid, prov, ts_lit, exp_acc, exp_state in cases:
            with self.subTest(case_id=cid):
                out = evaluate_pg17_nlnet_1100z_check(prov, ts_lit)
                self.assertEqual(out["accepted"], exp_acc, cid)
                self.assertEqual(out["sqlstate"], exp_state, cid)

    def test_2027_bimonthly_nlnet_cet_cest_phase_shift_and_amsterdam_unification(self) -> None:
        bimonthly_2027 = [
            ("2027-01-03 12:00:00 Europe/Amsterdam", False, True),
            ("2027-02-01 12:00:00 Europe/Amsterdam", False, True),
            ("2027-04-01 12:00:00 Europe/Amsterdam", True, False),
            ("2027-06-01 12:00:00 Europe/Amsterdam", True, False),
            ("2027-08-01 12:00:00 Europe/Amsterdam", True, False),
            ("2027-10-01 12:00:00 Europe/Amsterdam", True, False),
            ("2027-12-01 12:00:00 Europe/Amsterdam", False, True),
        ]
        for lit, exp_cest, exp_static_1100z in bimonthly_2027:
            static_res = evaluate_pg17_nlnet_1100z_check("NLnet Foundation", lit)
            ams_res = evaluate_pg17_nlnet_amsterdam_noon_check("NLnet Foundation", lit)
            self.assertEqual(static_res["accepted"], exp_static_1100z, lit)
            self.assertTrue(ams_res["accepted"], lit)
            self.assertEqual(ams_res["is_cest"], exp_cest, lit)

        # Static 11:00Z in summer (13:00 CEST = 1h late!) is properly rejected by Amsterdam 12:00 lock
        late_summer = evaluate_pg17_nlnet_amsterdam_noon_check("NLnet Foundation", "2027-04-01 11:00:00Z")
        self.assertFalse(late_summer["accepted"])
        self.assertEqual(late_summer["sqlstate"], "23514")

    def test_formal_lean_module_hygiene_and_12_theorems(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateFundingV110AndNlnetCivilTimeSoundness.lean"
        lean_text = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_text)
        self.assertNotIn("sorry", strip_lean_comments_and_strings(lean_text)[0].lower())
        self.assertIn("set_option autoImplicit false", lean_text)
        self.assertIn("set_option warningAsError true", lean_text)
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_text)
        self.assertEqual(len(theorems), 12)
        for thm in theorems:
            self.assertIn(f"#print axioms {thm}", lean_text, thm)


if __name__ == "__main__":
    unittest.main()
