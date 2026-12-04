# -*- coding: utf-8 -*-
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Boundary, XML Integration, Adversarial & Formal Replay Tests for ADR 1.1.3.6 Pre-e-Irsaliye Gate (EYLEM-2409)."""

from __future__ import annotations

from decimal import Decimal
from fractions import Fraction
import os
from pathlib import Path
import random
import shutil
import subprocess
import tempfile
import unittest

from alpess.adr_1136_eirsaliye_precheck import (
    ADR1136ValidationError,
    ADR_1136_MULTIPLIERS,
    ADR_1136_POINT_LIMIT,
    Adr1136CargoItem,
    CarrierPrecheckContext,
    compute_adr_1136_points,
    evaluate_eirsaliye_adr_1136_precheck,
    evaluate_ubl_despatch_xml_adr_1136,
)
from alpess.alpess_ubltr_reconcile import (
    UBLParseError,
    UBLSecurityError,
    UBLTaxIdError,
    precheck_despatch_advice_adr_1136,
)
from tools.adr_1136_eirsaliye_precheck import main as cli_main, run_self_test

REPO_ROOT = Path(__file__).resolve().parents[1]

# Official check-digit-valid GIB VKNs and MERNIS TCKNs
VALID_SUPPLIER_VKN = "1234567890"
VALID_CUSTOMER_VKN = "9876543217"
VALID_CARRIER_VKN = "5555555553"
VALID_DRIVER_TCKN = "10000000146"


def _make_despatch_xml(
    lines_xml: str,
    *,
    supplier_vkn: str = VALID_SUPPLIER_VKN,
    customer_vkn: str = VALID_CUSTOMER_VKN,
    carrier_vkn: str = VALID_CARRIER_VKN,
    plate: str = "41ALP2026",
    handling_instructions: str = "",
    doc_note: str = "",
) -> str:
    hi_xml = (
        f"<cbc:HandlingInstructions>{handling_instructions}</cbc:HandlingInstructions>"
        if handling_instructions
        else ""
    )
    note_xml = f"<cbc:Note>{doc_note}</cbc:Note>" if doc_note else ""
    return (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<DespatchAdvice xmlns="urn:oasis:names:specification:ubl:schema:xsd:DespatchAdvice-2" '
        'xmlns:cac="urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2" '
        'xmlns:cbc="urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2">\n'
        "  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>\n"
        "  <cbc:CustomizationID>TR1.2.1</cbc:CustomizationID>\n"
        "  <cbc:ProfileID>TEMELIRSALIYE</cbc:ProfileID>\n"
        "  <cbc:ID>IRS2026000002409</cbc:ID>\n"
        "  <cbc:CopyIndicator>false</cbc:CopyIndicator>\n"
        "  <cbc:UUID>11111111-2222-4333-8444-555555552409</cbc:UUID>\n"
        "  <cbc:IssueDate>2026-12-04</cbc:IssueDate>\n"
        "  <cbc:IssueTime>09:30:00+03:00</cbc:IssueTime>\n"
        "  <cbc:DespatchAdviceTypeCode>SEVK</cbc:DespatchAdviceTypeCode>\n"
        f"  {note_xml}\n"
        "  <cac:DespatchSupplierParty>\n"
        "    <cac:Party>\n"
        "      <cac:PartyIdentification>"
        f'<cbc:ID schemeID="VKN">{supplier_vkn}</cbc:ID>'
        "</cac:PartyIdentification>\n"
        "    </cac:Party>\n"
        "  </cac:DespatchSupplierParty>\n"
        "  <cac:DeliveryCustomerParty>\n"
        "    <cac:Party>\n"
        "      <cac:PartyIdentification>"
        f'<cbc:ID schemeID="VKN">{customer_vkn}</cbc:ID>'
        "</cac:PartyIdentification>\n"
        "    </cac:Party>\n"
        "  </cac:DeliveryCustomerParty>\n"
        "  <cac:Shipment>\n"
        "    <cbc:ID>SHP-2409</cbc:ID>\n"
        f"    {hi_xml}\n"
        '    <cbc:GrossWeightMeasure unitCode="KGM">1250.000</cbc:GrossWeightMeasure>\n'
        "    <cac:ShipmentStage>\n"
        "      <cac:TransportMeans>\n"
        "        <cac:RoadTransport>"
        f'<cbc:LicensePlateID schemeID="PLAKA">{plate}</cbc:LicensePlateID>'
        "</cac:RoadTransport>\n"
        "      </cac:TransportMeans>\n"
        "      <cac:DriverPerson>\n"
        f"        <cbc:NationalityID>{VALID_DRIVER_TCKN}</cbc:NationalityID>\n"
        "      </cac:DriverPerson>\n"
        "    </cac:ShipmentStage>\n"
        "    <cac:Delivery>\n"
        "      <cac:CarrierParty>\n"
        "        <cac:PartyIdentification>"
        f'<cbc:ID schemeID="VKN">{carrier_vkn}</cbc:ID>'
        "</cac:PartyIdentification>\n"
        "      </cac:CarrierParty>\n"
        "      <cac:Despatch>\n"
        "        <cbc:ActualDespatchDate>2026-12-04</cbc:ActualDespatchDate>\n"
        "        <cbc:ActualDespatchTime>10:00:00+03:00</cbc:ActualDespatchTime>\n"
        "      </cac:Despatch>\n"
        "    </cac:Delivery>\n"
        "  </cac:Shipment>\n"
        f"{lines_xml}\n"
        "</DespatchAdvice>\n"
    )


class TestAdr1136EirsaliyePrecheck(unittest.TestCase):
    def test_01_statutory_multipliers_immutable(self) -> None:
        self.assertEqual(dict(ADR_1136_MULTIPLIERS), {1: 50, 2: 3, 3: 1, 4: 0})
        self.assertEqual(ADR_1136_POINT_LIMIT, 1000)
        with self.assertRaises(TypeError):
            ADR_1136_MULTIPLIERS[1] = 10  # type: ignore[index]

    def test_02_kat1_x50_sharp_boundaries(self) -> None:
        # 19.999 kg * 50 = 999.95 <= 1000 (exempt)
        r_below = compute_adr_1136_points([Adr1136CargoItem("1", "UN1092", "6.1", 1, "19.999", "KGM")])
        self.assertEqual(r_below.total_points, Decimal("999.95"))
        self.assertTrue(r_below.exempt_1136)
        self.assertTrue(r_below.can_issue_eirsaliye)

        # Exact 20.000 kg * 50 = 1000 <= 1000 (exempt)
        r_exact = compute_adr_1136_points([Adr1136CargoItem("1", "UN1092", "6.1", 1, "20.000", "KGM")])
        self.assertEqual(r_exact.total_points, Decimal("1000"))
        self.assertEqual(r_exact.headroom_points, Decimal("0"))
        self.assertTrue(r_exact.exempt_1136)
        self.assertTrue(r_exact.can_issue_eirsaliye)

        # 20 kg + 1 mg (20.000001 kg) * 50 = 1000.00005 > 1000 (full ADR mandatory)
        r_over_mg = compute_adr_1136_points([Adr1136CargoItem("1", "UN1092", "6.1", 1, "20.000001", "KGM")])
        self.assertEqual(r_over_mg.total_points, Decimal("1000.00005"))
        self.assertFalse(r_over_mg.exempt_1136)
        self.assertIn("ADR_1136_POINTS_EXCEED_1000", r_over_mg.disqualifier_reasons)
        self.assertFalse(r_over_mg.can_issue_eirsaliye)

    def test_03_kat2_x3_sharp_boundaries_and_table_333_option(self) -> None:
        # 333 kg * 3 = 999 <= 1000
        r_333 = compute_adr_1136_points([Adr1136CargoItem("1", "UN1263", "3", 2, 333, "LTR")])
        self.assertEqual(r_333.total_points, Decimal("999"))
        self.assertFalse(r_333.cat2_exceeds_333_table_note)
        self.assertTrue(r_333.exempt_1136)

        # 333.333 L * 3 = 999.999 <= 1000 under multiplier rule; flagged for Table 1.1.3.6.3 333-cap
        r_frac = compute_adr_1136_points([Adr1136CargoItem("1", "UN1263", "3", 2, "333.333", "LTR")])
        self.assertEqual(r_frac.total_points, Decimal("999.999"))
        self.assertTrue(r_frac.cat2_exceeds_333_table_note)
        self.assertTrue(r_frac.exempt_1136)

        r_strict_tbl = compute_adr_1136_points(
            [Adr1136CargoItem("1", "UN1263", "3", 2, "333.333", "LTR")],
            enforce_table_11363_cat2_333_cap=True,
        )
        self.assertFalse(r_strict_tbl.exempt_1136)
        self.assertIn("ADR_11363_TABLE_CAT2_EXCEEDS_333", r_strict_tbl.disqualifier_reasons)

        # 333.334 L * 3 = 1000.002 > 1000 -> never exempt
        r_over = compute_adr_1136_points([Adr1136CargoItem("1", "UN1263", "3", 2, "333.334", "LTR")])
        self.assertEqual(r_over.total_points, Decimal("1000.002"))
        self.assertFalse(r_over.exempt_1136)

    def test_04_kat3_x1_and_kat4_x0_boundaries(self) -> None:
        r_1000 = compute_adr_1136_points(
            [
                Adr1136CargoItem("1", "UN1202", "3", 3, "1000.000", "LTR"),
                Adr1136CargoItem("2", "UN1350", "4.1", 4, "50", "TNE"),
            ]
        )
        self.assertEqual(r_1000.total_points, Decimal("1000"))
        self.assertEqual(r_1000.category_points[4], Decimal("0"))
        self.assertTrue(r_1000.exempt_1136)

        r_1000_plus_g = compute_adr_1136_points(
            [
                Adr1136CargoItem("1", "UN1202", "3", 3, "1000.000", "LTR"),
                Adr1136CargoItem("2", "UN1993", "3", 3, "1", "GRM"),
            ]
        )
        self.assertEqual(r_1000_plus_g.total_points, Decimal("1000.001"))
        self.assertFalse(r_1000_plus_g.exempt_1136)

    def test_05_mixed_load_anti_premature_ceiling_and_subpackage_invariance(self) -> None:
        # 166.4 kg Cat 2 (499.2 pts) + 500.4 kg Cat 3 (500.4 pts) = 999.6 <= 1000.
        # A buggy per-category ceil implementation would compute ceil(499.2)+ceil(500.4)=500+501=1001 > 1000!
        res_mixed = compute_adr_1136_points(
            [
                Adr1136CargoItem("1", "UN1263", "3", 2, "166.4", "KGM"),
                Adr1136CargoItem("2", "UN1202", "3", 3, "500.4", "LTR"),
            ]
        )
        self.assertEqual(res_mixed.total_points, Decimal("999.6"))
        self.assertEqual(res_mixed.total_points_ceiling_int, 1000)
        self.assertTrue(res_mixed.exempt_1136)

        # 200 sub-packages of 100 GRM Cat 1 == 20 KGM == 1000 points
        sub_pkgs = [
            Adr1136CargoItem(str(i), "UN1092", "6.1", 1, 100, "GRM") for i in range(1, 201)
        ]
        res_split = compute_adr_1136_points(sub_pkgs)
        self.assertEqual(res_split.total_points, Decimal("1000"))
        self.assertTrue(res_split.exempt_1136)

    def test_06_cat0_empty_uncleaned_and_tank_bulk_disqualifiers(self) -> None:
        # 1 mg of Cat 0 immediately disqualifies
        res_cat0 = compute_adr_1136_points([Adr1136CargoItem("1", "UN0081", "1", 0, 1, "MGM")])
        self.assertFalse(res_cat0.exempt_1136)
        self.assertTrue(res_cat0.has_cat0)
        self.assertIn("ADR_1136_CAT0_FORBIDDEN", res_cat0.disqualifier_reasons)

        # Empty uncleaned Cat 1/2/3 maps to Cat 4 (0 points -> exempt)
        res_emp_ok = compute_adr_1136_points(
            [
                Adr1136CargoItem("1", "UN1092", "6.1", 1, 500, "KGM", empty_uncleaned_packaging=True),
                Adr1136CargoItem("2", "UN1263", "3", 2, 800, "LTR", empty_uncleaned_packaging=True),
            ]
        )
        self.assertEqual(res_emp_ok.total_points, Decimal("0"))
        self.assertTrue(res_emp_ok.exempt_1136)

        # Empty uncleaned Cat 0 STILL forbidden under ADR 1.1.3.6.3
        res_emp_cat0 = compute_adr_1136_points(
            [Adr1136CargoItem("1", "UN0081", "1", 0, 0, "KGM", empty_uncleaned_packaging=True)]
        )
        self.assertFalse(res_emp_cat0.exempt_1136)
        self.assertIn("ADR_1136_CAT0_FORBIDDEN", res_emp_cat0.disqualifier_reasons)

        # Tank & Bulk never exempt even for 5 L of Cat 3 (5 points)
        for mode, code in (("TANK", "ADR_1136_NON_PACKAGED_TANK"), ("BULK", "ADR_1136_NON_PACKAGED_BULK")):
            res_m = compute_adr_1136_points(
                [Adr1136CargoItem("1", "UN1202", "3", 3, 5, "LTR")],
                carriage_mode=mode,
            )
            self.assertFalse(res_m.exempt_1136)
            self.assertIn(code, res_m.disqualifier_reasons)

    def test_07_warning_and_surcharge_suppression_vs_full_adr_enforcement(self) -> None:
        partial_load = [
            Adr1136CargoItem("1", "UN1263", "3", 2, 200, "LTR"),  # 600 pts
            Adr1136CargoItem("2", "UN1202", "3", 3, 250, "LTR"),  # 250 pts -> 850 <= 1000
        ]
        std_carrier = CarrierPrecheckContext(
            carrier_vkn_tckn=VALID_CARRIER_VKN,
            vehicle_plate="34ABC123",
            carrier_license="K1",
            uetds_active=True,
            has_orange_plate=False,
            has_src5_driver_cert=False,
            has_t9_vehicle_cert=False,
            has_written_instructions_543=False,
            has_2kg_fire_extinguisher=True,
            quoted_adr_surcharge_usd=Decimal("145.00"),
        )
        res_ex = evaluate_eirsaliye_adr_1136_precheck(partial_load, std_carrier)
        self.assertTrue(res_ex.exempt_1136)
        self.assertTrue(res_ex.can_issue_eirsaliye)
        self.assertEqual(res_ex.active_adr_warnings, ())
        self.assertEqual(res_ex.blocking_errors, ())
        self.assertEqual(res_ex.suppressed_adr_surcharge_usd, Decimal("145.00"))
        for expected_suppressed in (
            "WARN_ADR_ORANGE_PLATE_REQUIRED",
            "WARN_ADR_FULL_SRC5_DRIVER_COST",
            "WARN_ADR_T9_VEHICLE_APPROVAL_REQUIRED",
            "WARN_ADR_5_4_3_WRITTEN_INSTRUCTIONS_REQUIRED",
            "WARN_ADR_8_6_4_TUNNEL_RESTRICTION",
            "WARN_UNNECESSARY_ADR_SURCHARGE_SUPPRESSED",
        ):
            self.assertIn(expected_suppressed, res_ex.suppressed_adr_warnings)

        # Exceed 1000 points (add 200 L Cat 3 -> 1050 pts): standard carrier blocked, full ADR carrier allowed
        heavy_load = partial_load + [Adr1136CargoItem("3", "UN1993", "3", 3, 200, "LTR")]
        res_blocked = evaluate_eirsaliye_adr_1136_precheck(heavy_load, std_carrier)
        self.assertFalse(res_blocked.exempt_1136)
        self.assertFalse(res_blocked.can_issue_eirsaliye)
        self.assertEqual(res_blocked.suppressed_adr_warnings, ())
        self.assertIn("ADR_ORANGE_PLATE_REQUIRED", res_blocked.blocking_errors)
        self.assertIn("ADR_FULL_SRC5_DRIVER_CERT_REQUIRED", res_blocked.blocking_errors)

        full_adr_carrier = CarrierPrecheckContext(
            carrier_vkn_tckn=VALID_CARRIER_VKN,
            vehicle_plate="34ADR999",
            carrier_license="K1",
            uetds_active=True,
            has_orange_plate=True,
            has_src5_driver_cert=True,
            has_t9_vehicle_cert=True,
            has_written_instructions_543=True,
            has_2kg_fire_extinguisher=True,
        )
        res_allowed = evaluate_eirsaliye_adr_1136_precheck(heavy_load, full_adr_carrier)
        self.assertTrue(res_allowed.can_issue_eirsaliye)
        self.assertEqual(res_allowed.blocking_errors, ())

    def test_08_non_waivable_safety_still_enforced_under_1000_points(self) -> None:
        # 1) Missing 2 kg fire extinguisher (ADR 8.1.4.2)
        no_ext_carrier = CarrierPrecheckContext(has_2kg_fire_extinguisher=False)
        r_ext = evaluate_eirsaliye_adr_1136_precheck(
            [Adr1136CargoItem("1", "UN1263", "3", 2, 10, "LTR")],
            no_ext_carrier,
        )
        self.assertTrue(r_ext.exempt_1136)
        self.assertFalse(r_ext.can_issue_eirsaliye)
        self.assertIn("ADR_8_1_4_2_FIRE_EXTINGUISHER_2KG_MISSING", r_ext.blocking_errors)

        # 2) ADR 7.5.2 mixed-loading incompatibility (Class 1 + Class 3)
        r_mix = evaluate_eirsaliye_adr_1136_precheck(
            [
                Adr1136CargoItem("1", "UN0336", "1", 2, 5, "KGM"),
                Adr1136CargoItem("2", "UN1263", "3", 2, 10, "LTR"),
            ]
        )
        self.assertTrue(r_mix.exempt_1136)
        self.assertFalse(r_mix.can_issue_eirsaliye)
        self.assertIn("ADR_7_5_2_MIXED_LOAD_CONFLICT", r_mix.blocking_errors)

        # 3) K2 carrier without active U-ETDS
        k2_inactive = CarrierPrecheckContext(carrier_license="K2", uetds_active=False)
        r_uetds = evaluate_eirsaliye_adr_1136_precheck(
            [Adr1136CargoItem("1", "UN1263", "3", 2, 10, "LTR")],
            k2_inactive,
        )
        self.assertFalse(r_uetds.can_issue_eirsaliye)
        self.assertIn("KTY_M40_6_K2_HAZMAT_UETDS_INACTIVE", r_uetds.blocking_errors)

    def test_09_non_hazmat_clean_manifest(self) -> None:
        res_clean = evaluate_eirsaliye_adr_1136_precheck(())
        self.assertFalse(res_clean.has_hazmat)
        self.assertFalse(res_clean.exempt_1136)
        self.assertEqual(res_clean.regime, "NON_HAZMAT")
        self.assertEqual(res_clean.total_points, Decimal("0"))
        self.assertTrue(res_clean.can_issue_eirsaliye)
        self.assertEqual(res_clean.suppressed_adr_warnings, ())
        self.assertEqual(res_clean.active_adr_warnings, ())

    def test_10_ubl_tr_despatch_advice_xml_end_to_end_precheck(self) -> None:
        lines_xml = (
            "  <cac:DespatchLine>\n"
            "    <cbc:ID>1</cbc:ID>\n"
            '    <cbc:DeliveredQuantity unitCode="GRM">5000</cbc:DeliveredQuantity>\n'
            "    <cac:Item>\n"
            "      <cbc:Name>Akrilik Tiner Kutusu</cbc:Name>\n"
            "      <cac:HazardousItem>\n"
            "        <cbc:UNDGCode>UN1263</cbc:UNDGCode>\n"
            "        <cbc:HazardClassID>3</cbc:HazardClassID>\n"
            "        <cbc:CategoryName>KAT 2</cbc:CategoryName>\n"
            "      </cac:HazardousItem>\n"
            "    </cac:Item>\n"
            "  </cac:DespatchLine>\n"
            "  <cac:DespatchLine>\n"
            "    <cbc:ID>2</cbc:ID>\n"
            '    <cbc:DeliveredQuantity unitCode="LTR">985</cbc:DeliveredQuantity>\n'
            "    <cbc:Note>ADR Tasima Kategorisi: 3</cbc:Note>\n"
            "    <cac:Item>\n"
            "      <cbc:Name>Motorin Bidon</cbc:Name>\n"
            "      <cac:HazardousItem>\n"
            "        <cbc:UNDGCode>UN1202</cbc:UNDGCode>\n"
            "        <cbc:HazardClassID>3</cbc:HazardClassID>\n"
            "      </cac:HazardousItem>\n"
            "    </cac:Item>\n"
            "  </cac:DespatchLine>\n"
            "  <cac:DespatchLine>\n"
            "    <cbc:ID>3</cbc:ID>\n"
            '    <cbc:DeliveredQuantity unitCode="C62">12</cbc:DeliveredQuantity>\n'
            "    <cac:Item><cbc:Name>Standart Paletli Yedek Parca</cbc:Name></cac:Item>\n"
            "  </cac:DespatchLine>"
        )
        xml_str = _make_despatch_xml(lines_xml)
        doc, res = evaluate_ubl_despatch_xml_adr_1136(xml_str)
        # 5 kg * 3 (15) + 985 L * 1 (985) = 1000 points exactly!
        self.assertEqual(doc.doc_type, "DespatchAdvice")
        self.assertEqual(res.total_points, Decimal("1000"))
        self.assertTrue(res.exempt_1136)
        self.assertTrue(res.can_issue_eirsaliye)
        self.assertIn("WARN_ADR_ORANGE_PLATE_REQUIRED", res.suppressed_adr_warnings)
        self.assertIn("WARN_ADR_FULL_SRC5_DRIVER_COST", res.suppressed_adr_warnings)

        # Tanker HandlingInstructions triggers non-packaged tank disqualifier
        tank_xml = _make_despatch_xml(lines_xml, handling_instructions="ADR TANKER SEVK")
        _, res_tank = precheck_despatch_advice_adr_1136(tank_xml)
        self.assertFalse(res_tank.exempt_1136)
        self.assertIn("ADR_1136_NON_PACKAGED_TANK", res_tank.disqualifier_reasons)
        self.assertFalse(res_tank.can_issue_eirsaliye)

    def test_11_ubl_tr_xml_adversarial_xxe_vkn_and_schema_rejections(self) -> None:
        # XXE DOCTYPE blocked
        xxe_xml = (
            '<?xml version="1.0" encoding="UTF-8"?>'
            '<!DOCTYPE DespatchAdvice [<!ENTITY xxe SYSTEM "file:///etc/passwd">]>'
            "<DespatchAdvice>&xxe;</DespatchAdvice>"
        )
        with self.assertRaises(UBLSecurityError):
            precheck_despatch_advice_adr_1136(xxe_xml)

        # Invalid supplier VKN checksum blocked
        bad_vkn_xml = _make_despatch_xml(
            "<cac:DespatchLine><cbc:ID>1</cbc:ID>"
            '<cbc:DeliveredQuantity unitCode="KGM">10</cbc:DeliveredQuantity>'
            "<cac:Item><cbc:Name>X</cbc:Name></cac:Item></cac:DespatchLine>",
            supplier_vkn="1234567899",
        )
        with self.assertRaises(UBLTaxIdError):
            precheck_despatch_advice_adr_1136(bad_vkn_xml)

        # Missing transport category on hazardous line fails closed
        missing_cat_xml = _make_despatch_xml(
            "<cac:DespatchLine><cbc:ID>1</cbc:ID>"
            '<cbc:DeliveredQuantity unitCode="KGM">10</cbc:DeliveredQuantity>'
            "<cac:Item><cbc:Name>Boya</cbc:Name><cac:HazardousItem>"
            "<cbc:UNDGCode>UN1263</cbc:UNDGCode><cbc:HazardClassID>3</cbc:HazardClassID>"
            "</cac:HazardousItem></cac:Item></cac:DespatchLine>"
        )
        with self.assertRaises(ADR1136ValidationError) as ctx_cat:
            precheck_despatch_advice_adr_1136(missing_cat_xml)
        self.assertEqual(ctx_cat.exception.error_code, "ERR_MISSING_TRANSPORT_CATEGORY")

        # Ambiguous piece count unitCode=C62 on hazmat line fails closed
        bad_unit_xml = _make_despatch_xml(
            "<cac:DespatchLine><cbc:ID>1</cbc:ID>"
            '<cbc:DeliveredQuantity unitCode="C62">10</cbc:DeliveredQuantity>'
            "<cac:Item><cbc:Name>Boya</cbc:Name><cac:HazardousItem>"
            "<cbc:UNDGCode>UN1263</cbc:UNDGCode><cbc:HazardClassID>3</cbc:HazardClassID>"
            "<cbc:CategoryName>KAT 2</cbc:CategoryName>"
            "</cac:HazardousItem></cac:Item></cac:DespatchLine>"
        )
        with self.assertRaises(ADR1136ValidationError) as ctx_unit:
            precheck_despatch_advice_adr_1136(bad_unit_xml)
        self.assertEqual(ctx_unit.exception.error_code, "ERR_UNSUPPORTED_ADR_UNIT_CODE")

        # Non-DespatchAdvice document rejected
        receipt_xml = (
            '<?xml version="1.0" encoding="UTF-8"?>'
            '<ReceiptAdvice xmlns="urn:oasis:names:specification:ubl:schema:xsd:ReceiptAdvice-2" '
            'xmlns:cac="urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2" '
            'xmlns:cbc="urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2">'
            "<cbc:UBLVersionID>2.1</cbc:UBLVersionID>"
            "<cbc:CustomizationID>TR1.2.1</cbc:CustomizationID>"
            "<cbc:ProfileID>TEMELIRSALIYE</cbc:ProfileID>"
            "<cbc:ID>YNT2026000002409</cbc:ID>"
            "<cbc:UUID>22222222-2222-4333-8444-555555552409</cbc:UUID>"
            "<cbc:IssueDate>2026-12-04</cbc:IssueDate>"
            "<cac:DespatchSupplierParty><cac:Party><cac:PartyIdentification>"
            f'<cbc:ID schemeID="VKN">{VALID_SUPPLIER_VKN}</cbc:ID>'
            "</cac:PartyIdentification></cac:Party></cac:DespatchSupplierParty>"
            "<cac:DeliveryCustomerParty><cac:Party><cac:PartyIdentification>"
            f'<cbc:ID schemeID="VKN">{VALID_CUSTOMER_VKN}</cbc:ID>'
            "</cac:PartyIdentification></cac:Party></cac:DeliveryCustomerParty>"
            "<cac:Shipment><cbc:ID>1</cbc:ID>"
            '<cbc:GrossWeightMeasure unitCode="KGM">100</cbc:GrossWeightMeasure></cac:Shipment>'
            "<cac:ReceiptLine><cbc:ID>1</cbc:ID>"
            '<cbc:ReceivedQuantity unitCode="KGM">100</cbc:ReceivedQuantity>'
            "<cac:Item><cbc:Name>X</cbc:Name></cac:Item></cac:ReceiptLine>"
            "</ReceiptAdvice>"
        )
        with self.assertRaises(UBLParseError):
            precheck_despatch_advice_adr_1136(receipt_xml)

    def test_12_strict_type_and_range_validation_and_cli(self) -> None:
        with self.assertRaises(ADR1136ValidationError):
            Adr1136CargoItem("1", "UN1263", "3", True, 10, "KGM")  # type: ignore[arg-type]
        with self.assertRaises(ADR1136ValidationError):
            Adr1136CargoItem("1", "UN1263", "3", 2, True, "KGM")
        with self.assertRaises(ADR1136ValidationError):
            Adr1136CargoItem("1", "UN1263", "3", 2, float("nan"), "KGM")
        with self.assertRaises(ADR1136ValidationError):
            Adr1136CargoItem("1", "UN1263", "3", 2, float("inf"), "KGM")
        with self.assertRaises(ADR1136ValidationError):
            Adr1136CargoItem("1", "UN1263", "3", 2, -1, "KGM")
        with self.assertRaises(ADR1136ValidationError):
            Adr1136CargoItem("1", "UN0001", "1", 1, 1, "KGM")
        with self.assertRaises(ADR1136ValidationError):
            Adr1136CargoItem("1", "UN1263", "10", 2, 1, "KGM")

        out = run_self_test()
        self.assertEqual(out["status"], "PASS")
        self.assertEqual(cli_main(["--self-test"]), 0)

    def test_13_deterministic_1500_pbt_invariants(self) -> None:
        rng = random.Random(202612042409)
        units = [("KGM", Fraction(1, 1)), ("GRM", Fraction(1, 1000)), ("LTR", Fraction(1, 1)), ("MLT", Fraction(1, 1000))]
        for trial in range(1500):
            n_a = rng.randint(1, 4)
            n_b = rng.randint(1, 3)
            part_a = []
            part_b = []
            exact_pts_a = Fraction(0, 1)
            exact_pts_b = Fraction(0, 1)
            for idx in range(n_a):
                cat = rng.choice((1, 2, 3, 4))
                u_code, u_fac = rng.choice(units)
                q_int = rng.randint(1, 400)
                emp = rng.random() < 0.15
                eff_c = 4 if emp else cat
                exact_pts_a += Fraction(q_int, 1) * u_fac * ADR_1136_MULTIPLIERS[eff_c]
                part_a.append(
                    Adr1136CargoItem(f"A-{trial}-{idx}", "UN1263", "3", cat, q_int, u_code, empty_uncleaned_packaging=emp)
                )
            for idx in range(n_b):
                cat = rng.choice((1, 2, 3, 4))
                u_code, u_fac = rng.choice(units)
                q_int = rng.randint(1, 400)
                emp = rng.random() < 0.15
                eff_c = 4 if emp else cat
                exact_pts_b += Fraction(q_int, 1) * u_fac * ADR_1136_MULTIPLIERS[eff_c]
                part_b.append(
                    Adr1136CargoItem(f"B-{trial}-{idx}", "UN1202", "3", cat, q_int, u_code, empty_uncleaned_packaging=emp)
                )

            ra = compute_adr_1136_points(part_a)
            rb = compute_adr_1136_points(part_b)
            rab = compute_adr_1136_points(part_a + part_b)

            pts_a = Fraction(ra.total_points_exact_num, ra.total_points_exact_den)
            pts_b = Fraction(rb.total_points_exact_num, rb.total_points_exact_den)
            pts_ab = Fraction(rab.total_points_exact_num, rab.total_points_exact_den)

            self.assertEqual(pts_a, exact_pts_a)
            self.assertEqual(pts_ab, pts_a + pts_b)
            self.assertGreaterEqual(pts_ab, pts_a)
            self.assertEqual(rab.exempt_1136, pts_ab <= Fraction(1000, 1))
            self.assertEqual(rab.can_issue_eirsaliye, pts_ab <= Fraction(1000, 1))

    def test_14_formal_lean_soundness_hygiene_and_kernel_replay(self) -> None:
        lean_file = REPO_ROOT / "formal" / "AlpessAdr1136EirsaliyePrecheckSoundness.lean"
        self.assertTrue(lean_file.is_file())
        text = lean_file.read_text(encoding="utf-8")
        self.assertEqual(lean_file.read_bytes().count(36), 0)
        self.assertIn("set_option autoImplicit false", text)
        self.assertIn("set_option warningAsError true", text)
        self.assertEqual(text.count("theorem "), 15)  # 13 public + 2 private helper lemmas

        lean_bin = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
        if not Path(lean_bin).is_file():
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
                self.fail("Lean toolchain required when PROOFGATE_REQUIRE_LEAN_TESTS=1")
            return
        with tempfile.TemporaryDirectory() as tmpdir:
            olean_out = Path(tmpdir) / "AlpessAdr1136EirsaliyePrecheckSoundness.olean"
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", "-o", str(olean_out), str(lean_file)],
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)
            self.assertNotIn("Classical.choice", proc.stdout)
            self.assertNotIn("sorryAx", proc.stdout)


if __name__ == "__main__":
    unittest.main()
