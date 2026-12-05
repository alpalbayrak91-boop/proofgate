#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit, Security, AST-Provenance & Property Tests for `alpess_ubltr_reconcile.py`.

Task ID: IS-AALPESS-22A51C / EYLEM-15365-12021350
Status : DOGRULANDI (v1.3 — 42 unit & property tests covering C-Expat `parse_xml_hardened`,
         GIB VKN/MERNIS TCKN `validate_party_tax_id`, XSW singleton/namespace defense,
         SBDH envelopes, Invoice-2 multi-line reconciliation, and Kuramoto phase-coherence gate)
Zero chr(36) enforcement and USD-only currency invariant verified.
"""

from __future__ import annotations

import ast
from datetime import datetime, timedelta, timezone
from decimal import Decimal
from pathlib import Path
import random
import sys
import time
import unittest

_REPO_ROOT = Path(__file__).resolve().parents[1]
_ALPESS_DIR = _REPO_ROOT / "alpess"
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))
if str(_ALPESS_DIR) not in sys.path:
    sys.path.insert(0, str(_ALPESS_DIR))

from alpess_ubltr_reconcile import (  # noqa: E402
    GPSTelemetryProof,
    MAX_XML_BYTES,
    ShipmentContractSpec,
    UBLParseError,
    UBLSecurityError,
    UBLTaxIdError,
    UBLUnitError,
    _decode_and_guard_xml,
    _extract_party_tax_id,
    compute_pod_phase_coherence_bps,
    parse_ubl_tr_advice_xml,
    parse_ubl_tr_xml,
    reconcile_three_way,
)
from alpess.ubltr_21_xxe_vkn_tckn_guard import (  # noqa: E402
    UBLGuardError,
    UBLSecurityError as GuardUBLSecurityError,
    UBLTaxIdError as GuardUBLTaxIdError,
)

VALID_SUPPLIER_VKN = "1234567890"   # GIB mod-10/mod-9 check digit = 0
VALID_CARRIER_VKN = "9876543217"    # GIB mod-10/mod-9 check digit = 7 (9876543210 is invalid)
VALID_CUSTOMER_VKN = "5555555553"   # GIB mod-10/mod-9 check digit = 3
VALID_ALT_VKN_1 = "1111111114"      # GIB mod-10/mod-9 check digit = 4
VALID_ALT_VKN_2 = "7777777770"      # GIB mod-10/mod-9 check digit = 0
VALID_CARRIER_TCKN = "10000000146"  # MERNIS d10=4, d11=6


def make_despatch_xml(
    doc_id: str = "IRS2026000000142",
    uuid_str: str = "550e8400-e29b-41d4-a716-446655440001",
    gross_weight: str = "24000.000",
    weight_unit: str = "KGM",
    despatch_date: str = "2026-11-28",
    despatch_time: str = "06:15:00+03:00",
    supplier_vkn: str = VALID_SUPPLIER_VKN,
    supplier_scheme: str = "VKN",
    carrier_vkn: str = VALID_CARRIER_VKN,
    carrier_scheme: str = "VKN",
    customer_vkn: str = VALID_CUSTOMER_VKN,
    customer_scheme: str = "VKN",
    plate: str = "34ALP758",
    qty: str = "33",
    qty_unit: str = "C62",
    include_header_gross: bool = True,
    line_gross_weight: str = "",
    extra_supplier_party_id_xml: str = "",
    header_note: str = "",
) -> str:
    gw_xml = (
        f'<cbc:GrossWeightMeasure unitCode="{weight_unit}">{gross_weight}</cbc:GrossWeightMeasure>'
        if include_header_gross
        else ""
    )
    lgw_xml = (
        f'<cac:Shipment><cbc:GrossWeightMeasure unitCode="KGM">{line_gross_weight}</cbc:GrossWeightMeasure></cac:Shipment>'
        if line_gross_weight
        else ""
    )
    note_xml = f"<cbc:Note>{header_note}</cbc:Note>" if header_note else ""
    sup_scheme_attr = f' schemeID="{supplier_scheme}"' if supplier_scheme else ""
    cus_scheme_attr = f' schemeID="{customer_scheme}"' if customer_scheme else ""
    car_scheme_attr = f' schemeID="{carrier_scheme}"' if carrier_scheme else ""
    return f"""<?xml version="1.0" encoding="UTF-8"?>
<DespatchAdvice xmlns="urn:oasis:names:specification:ubl:schema:xsd:DespatchAdvice-2"
                xmlns:cac="urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2"
                xmlns:cbc="urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2">
  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>
  <cbc:CustomizationID>TR1.2.1</cbc:CustomizationID>
  <cbc:ProfileID>TEMELIRSALIYE</cbc:ProfileID>
  <cbc:ID>{doc_id}</cbc:ID>
  <cbc:UUID>{uuid_str}</cbc:UUID>
  <cbc:IssueDate>{despatch_date}</cbc:IssueDate>
  <cbc:IssueTime>06:00:00+03:00</cbc:IssueTime>
  {note_xml}
  <cac:OrderReference>
    <cbc:ID>SIP-ALPESS-2026-889</cbc:ID>
  </cac:OrderReference>
  <cac:DespatchSupplierParty>
    <cac:Party>
      <cac:PartyIdentification>
        <cbc:ID{sup_scheme_attr}>{supplier_vkn}</cbc:ID>
      </cac:PartyIdentification>
      {extra_supplier_party_id_xml}
    </cac:Party>
  </cac:DespatchSupplierParty>
  <cac:DeliveryCustomerParty>
    <cac:Party>
      <cac:PartyIdentification>
        <cbc:ID{cus_scheme_attr}>{customer_vkn}</cbc:ID>
      </cac:PartyIdentification>
    </cac:Party>
  </cac:DeliveryCustomerParty>
  <cac:Shipment>
    <cbc:ID>SHP-2026-142</cbc:ID>
    {gw_xml}
    <cbc:NetWeightMeasure unitCode="KGM">23200.000</cbc:NetWeightMeasure>
    <cac:ShipmentStage>
      <cac:TransportMeans>
        <cac:RoadTransport>
          <cbc:LicensePlateID schemeID="PLAKA">{plate}</cbc:LicensePlateID>
        </cac:RoadTransport>
      </cac:TransportMeans>
    </cac:ShipmentStage>
    <cac:Delivery>
      <cac:CarrierParty>
        <cac:Party>
          <cac:PartyIdentification>
            <cbc:ID{car_scheme_attr}>{carrier_vkn}</cbc:ID>
          </cac:PartyIdentification>
        </cac:Party>
      </cac:CarrierParty>
      <cac:Despatch>
        <cbc:ActualDespatchDate>{despatch_date}</cbc:ActualDespatchDate>
        <cbc:ActualDespatchTime>{despatch_time}</cbc:ActualDespatchTime>
      </cac:Despatch>
    </cac:Delivery>
  </cac:Shipment>
  <cac:DespatchLine>
    <cbc:ID>1</cbc:ID>
    <cbc:DeliveredQuantity unitCode="{qty_unit}">{qty}</cbc:DeliveredQuantity>
    <cac:Item>
      <cbc:Name>Endustriyel Aluminyum Bobin</cbc:Name>
    </cac:Item>
    {lgw_xml}
  </cac:DespatchLine>
</DespatchAdvice>"""


def make_receipt_xml(
    doc_id: str = "YAN2026000000142",
    despatch_ref_id: str = "IRS2026000000142",
    gross_weight: str = "24000.000",
    weight_unit: str = "KGM",
    delivery_date: str = "2026-11-28",
    delivery_time: str = "13:45:00+03:00",
    header_note: str = "Hasarsız ve eksiksiz teslim alındı.",
    received_qty: str = "33",
    qty_unit: str = "C62",
    short_qty: str = "0",
    rejected_qty: str = "0",
    reject_code: str = "",
    reject_reason: str = "",
    include_gross_measure: bool = True,
    customer_vkn: str = VALID_CUSTOMER_VKN,
    customer_scheme: str = "VKN",
) -> str:
    gw_xml = (
        f'<cbc:GrossWeightMeasure unitCode="{weight_unit}">{gross_weight}</cbc:GrossWeightMeasure>'
        if include_gross_measure
        else ""
    )
    rc_xml = f"<cbc:RejectReasonCode>{reject_code}</cbc:RejectReasonCode>" if reject_code else ""
    rr_xml = f"<cbc:RejectReason>{reject_reason}</cbc:RejectReason>" if reject_reason else ""
    cus_scheme_attr = f' schemeID="{customer_scheme}"' if customer_scheme else ""
    return f"""<?xml version="1.0" encoding="UTF-8"?>
<ReceiptAdvice xmlns="urn:oasis:names:specification:ubl:schema:xsd:ReceiptAdvice-2"
               xmlns:cac="urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2"
               xmlns:cbc="urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2">
  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>
  <cbc:CustomizationID>TR1.2.1</cbc:CustomizationID>
  <cbc:ProfileID>TEMELIRSALIYE</cbc:ProfileID>
  <cbc:ID>{doc_id}</cbc:ID>
  <cbc:UUID>550e8400-e29b-41d4-a716-446655440002</cbc:UUID>
  <cbc:IssueDate>{delivery_date}</cbc:IssueDate>
  <cbc:IssueTime>14:00:00+03:00</cbc:IssueTime>
  <cbc:Note>{header_note}</cbc:Note>
  <cac:DespatchDocumentReference>
    <cbc:ID>{despatch_ref_id}</cbc:ID>
  </cac:DespatchDocumentReference>
  <cac:DeliveryCustomerParty>
    <cac:Party>
      <cac:PartyIdentification>
        <cbc:ID{cus_scheme_attr}>{customer_vkn}</cbc:ID>
      </cac:PartyIdentification>
    </cac:Party>
  </cac:DeliveryCustomerParty>
  <cac:Shipment>
    <cbc:ID>SHP-2026-142</cbc:ID>
    {gw_xml}
    <cac:Delivery>
      <cbc:ActualDeliveryDate>{delivery_date}</cbc:ActualDeliveryDate>
      <cbc:ActualDeliveryTime>{delivery_time}</cbc:ActualDeliveryTime>
    </cac:Delivery>
  </cac:Shipment>
  <cac:ReceiptLine>
    <cbc:ID>1</cbc:ID>
    <cbc:ReceivedQuantity unitCode="{qty_unit}">{received_qty}</cbc:ReceivedQuantity>
    <cbc:ShortQuantity unitCode="{qty_unit}">{short_qty}</cbc:ShortQuantity>
    <cbc:RejectedQuantity unitCode="{qty_unit}">{rejected_qty}</cbc:RejectedQuantity>
    {rc_xml}
    {rr_xml}
    <cac:Item>
      <cbc:Name>Endustriyel Aluminyum Bobin</cbc:Name>
    </cac:Item>
  </cac:ReceiptLine>
</ReceiptAdvice>"""


def make_invoice_xml(
    doc_id: str = "FAT2026000000891",
    despatch_ref_id: str = "IRS2026000000142",
    supplier_vkn: str = VALID_CARRIER_VKN,
    payable_amount: str = "1200.00",
    currency: str = "USD",
    invoiced_tonnes: str = "24.000",
    line_extension_amount: str = "1200.00",
) -> str:
    return f"""<?xml version="1.0" encoding="UTF-8"?>
<Invoice xmlns="urn:oasis:names:specification:ubl:schema:xsd:Invoice-2"
         xmlns:cac="urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2"
         xmlns:cbc="urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2">
  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>
  <cbc:CustomizationID>TR1.2.1</cbc:CustomizationID>
  <cbc:ProfileID>TICARIFATURA</cbc:ProfileID>
  <cbc:ID>{doc_id}</cbc:ID>
  <cbc:UUID>550e8400-e29b-41d4-a716-446655440003</cbc:UUID>
  <cbc:IssueDate>2026-11-28</cbc:IssueDate>
  <cbc:DocumentCurrencyCode>{currency}</cbc:DocumentCurrencyCode>
  <cac:DespatchDocumentReference>
    <cbc:ID>{despatch_ref_id}</cbc:ID>
  </cac:DespatchDocumentReference>
  <cac:AccountingSupplierParty>
    <cac:Party>
      <cac:PartyIdentification>
        <cbc:ID schemeID="VKN">{supplier_vkn}</cbc:ID>
      </cac:PartyIdentification>
    </cac:Party>
  </cac:AccountingSupplierParty>
  <cac:LegalMonetaryTotal>
    <cbc:LineExtensionAmount currencyID="{currency}">{payable_amount}</cbc:LineExtensionAmount>
    <cbc:PayableAmount currencyID="{currency}">{payable_amount}</cbc:PayableAmount>
  </cac:LegalMonetaryTotal>
  <cac:InvoiceLine>
    <cbc:ID>1</cbc:ID>
    <cbc:InvoicedQuantity unitCode="TNE">{invoiced_tonnes}</cbc:InvoicedQuantity>
    <cbc:LineExtensionAmount currencyID="{currency}">{line_extension_amount}</cbc:LineExtensionAmount>
    <cac:Item>
      <cbc:Name>Istanbul-Ankara FTL Navlun Bedeli</cbc:Name>
    </cac:Item>
    <cac:Price>
      <cbc:PriceAmount currencyID="{currency}">50.00</cbc:PriceAmount>
    </cac:Price>
  </cac:InvoiceLine>
</Invoice>"""


def wrap_in_sbdh_xml(
    inner_xml: str,
    sender_vkn: str = VALID_SUPPLIER_VKN,
    receiver_vkn: str = VALID_CUSTOMER_VKN,
    instance_id: str = "SBDH-ENV-2026-000142",
) -> str:
    body = inner_xml.split("?>", 1)[1].strip() if "?>" in inner_xml else inner_xml
    return f"""<?xml version="1.0" encoding="UTF-8"?>
<sh:StandardBusinessDocument xmlns:sh="http://www.unece.org/cefact/namespaces/StandardBusinessDocumentHeader"
                             xmlns:ef="http://www.efatura.gov.tr/package-namespace">
  <sh:StandardBusinessDocumentHeader>
    <sh:HeaderVersion>1.0</sh:HeaderVersion>
    <sh:Sender>
      <sh:Identifier>urn:mail:defaultgb@alpess.com</sh:Identifier>
      <sh:ContactInformation>
        <sh:Contact>{sender_vkn}</sh:Contact>
        <sh:ContactTypeIdentifier>VKN_TCKN</sh:ContactTypeIdentifier>
      </sh:ContactInformation>
    </sh:Sender>
    <sh:Receiver>
      <sh:Identifier>urn:mail:defaultpk@customer.com</sh:Identifier>
      <sh:ContactInformation>
        <sh:Contact>{receiver_vkn}</sh:Contact>
        <sh:ContactTypeIdentifier>VKN_TCKN</sh:ContactTypeIdentifier>
      </sh:ContactInformation>
    </sh:Receiver>
    <sh:DocumentIdentification>
      <sh:Standard>UBL-TR</sh:Standard>
      <sh:TypeVersion>2.1</sh:TypeVersion>
      <sh:InstanceIdentifier>{instance_id}</sh:InstanceIdentifier>
      <sh:Type>DespatchAdvice</sh:Type>
      <sh:CreationDateAndTime>2026-11-28T06:00:00+03:00</sh:CreationDateAndTime>
    </sh:DocumentIdentification>
  </sh:StandardBusinessDocumentHeader>
  <ef:Package>
    <Elements>
      <ElementList>
        {body}
      </ElementList>
    </Elements>
  </ef:Package>
</sh:StandardBusinessDocument>"""


class TestAlpessUBLTRReconcile(unittest.TestCase):
    def setUp(self) -> None:
        self.base_contract = ShipmentContractSpec(
            shipment_id="SHP-ALPESS-2026-142",
            contracted_weight_kg=Decimal("24000.000"),
            agreed_rate_per_ton_usd=Decimal("50.00"),
            platform_fee_bps=800,
            sla_deadline_utc=datetime(2026, 11, 28, 12, 0, 0, tzinfo=timezone.utc),
            destination_lat=39.9334,
            destination_lon=32.8597,
            geofence_radius_m=500.0,
            prior_carrier_ewma=0.90,
        )

    def test_01_clean_three_way_match_and_escrow_conservation(self) -> None:
        desp = make_despatch_xml()
        rec = make_receipt_xml(header_note="Hasarsız ve eksiksiz teslim alındı. Kırık veya hasar yoktur.")
        inv = make_invoice_xml(payable_amount="1200.00")
        gps = GPSTelemetryProof(
            ping_lat=39.9340,
            ping_lon=32.8601,
            ping_timestamp_utc=datetime(2026, 11, 28, 10, 42, 0, tzinfo=timezone.utc),
            weighbridge_kg=Decimal("24000.000"),
        )
        res = reconcile_three_way(self.base_contract, desp, rec, inv, gps)
        self.assertEqual(res.status, "TAM_MUTABAKAT_ONAYLANDI")
        self.assertFalse(res.has_damage_annotation)
        self.assertEqual(res.damage_severity, "NONE")
        self.assertEqual(res.dispatched_weight_kg, Decimal("24000.000"))
        self.assertEqual(res.accepted_weight_kg, Decimal("24000.000"))
        self.assertEqual(res.delivery_timestamp_utc, datetime(2026, 11, 28, 10, 45, 0, tzinfo=timezone.utc))
        self.assertEqual(res.escrow_total_micro_usd, 1_200_000_000)
        self.assertEqual(res.platform_fee_micro_usd, 96_000_000)
        self.assertEqual(res.carrier_payout_micro_usd, 1_104_000_000)
        self.assertEqual(res.dispute_reserve_micro_usd, 0)
        self.assertEqual(res.conservation_delta_micro_usd, 0)
        self.assertGreater(res.updated_carrier_ewma, 0.90)
        self.assertGreaterEqual(res.pod_phase_coherence_bps, 9900)

    def test_02_unit_conversion_tonnes_grams_pounds(self) -> None:
        self.assertEqual(
            parse_ubl_tr_xml(make_despatch_xml(gross_weight="24.000", weight_unit="TNE")).gross_weight_kg,
            Decimal("24000.000"),
        )
        self.assertEqual(
            parse_ubl_tr_xml(make_despatch_xml(gross_weight="500000", weight_unit="GRM")).gross_weight_kg,
            Decimal("500.000"),
        )
        self.assertEqual(
            parse_ubl_tr_xml(make_despatch_xml(gross_weight="1000", weight_unit="LBR")).gross_weight_kg,
            Decimal("453.592"),
        )

    def test_03_unsupported_weight_unit_rejected(self) -> None:
        with self.assertRaises(UBLUnitError):
            parse_ubl_tr_xml(make_despatch_xml(gross_weight="24", weight_unit="LTR"))

    def test_04_turkish_negation_guard_prevents_false_positive_damage(self) -> None:
        clean_notes = [
            "Malzeme sağlam, hasarsız ve eksiksiz teslim alındı.",
            "Kolilerde hasar yoktur; mühür sağlamdır.",
            "No damage or shortage observed upon unloading.",
            "Herhangi bir kırık görülmedi, ıslanma bulunmamaktadır.",
        ]
        for note in clean_notes:
            doc = parse_ubl_tr_xml(make_receipt_xml(header_note=note))
            self.assertFalse(doc.damage.has_damage, f"False positive on: {note}")
            self.assertFalse(doc.damage.has_shortage, f"False positive shortage on: {note}")

    def test_05_mixed_clause_conjunction_detects_real_damage(self) -> None:
        note = "Araç mührü sağlam teslim alındı ancak 3 palet ıslak ve ezik çıktı, tutanak tutuldu."
        doc = parse_ubl_tr_xml(
            make_receipt_xml(
                header_note=note,
                received_qty="30",
                rejected_qty="3",
                reject_code="ISLANMA",
                reject_reason="3 palet su almış ve ambalaj ezik",
            )
        )
        self.assertTrue(doc.damage.has_damage)
        self.assertEqual(doc.damage.severity, "CARGO_DAMAGE")
        self.assertEqual(doc.damage.rejected_weight_kg, Decimal("2181.818"))
        self.assertEqual(doc.accepted_weight_kg, Decimal("21818.182"))

    def test_06_cmr_833_sdr_cap_vs_declared_value_and_escrow_reserve(self) -> None:
        high_val_contract = ShipmentContractSpec(
            shipment_id="SHP-CMR-CAP-01",
            contracted_weight_kg=Decimal("10000.000"),
            agreed_rate_per_ton_usd=Decimal("200.00"),
            declared_cargo_value_per_kg_usd=Decimal("25.00"),
            sla_deadline_utc=datetime(2026, 11, 28, 12, 0, 0, tzinfo=timezone.utc),
        )
        desp = make_despatch_xml(gross_weight="10000.000", qty="100", qty_unit="C62")
        rec = make_receipt_xml(
            gross_weight="10000.000",
            received_qty="99",
            rejected_qty="1",
            qty_unit="C62",
            header_note="1 palet kırık ve hasarlı teslim alındı.",
            reject_code="DAMAGED",
        )
        res = reconcile_three_way(high_val_contract, desp, rec)
        self.assertEqual(res.status, "KISMI_HAKEDIS_HASAR_REZERVLI")
        self.assertEqual(res.damaged_weight_kg, Decimal("100.000"))
        self.assertEqual(res.cmr_cap_per_kg_usd, Decimal("11.19"))
        self.assertEqual(res.cmr_capped_claim_usd, Decimal("1119.00"))
        self.assertEqual(res.dispute_reserve_micro_usd, 1_119_000_000)
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_07_cold_chain_seal_breach_and_cmr29_uncapped_mode(self) -> None:
        contract_cmr29 = ShipmentContractSpec(
            shipment_id="SHP-COLD-29",
            contracted_weight_kg=Decimal("10000.000"),
            agreed_rate_per_ton_usd=Decimal("300.00"),
            declared_cargo_value_per_kg_usd=Decimal("20.00"),
            wilful_misconduct_cmr29=True,
        )
        desp = make_despatch_xml(gross_weight="10000.000", qty="100", qty_unit="C62")
        rec = make_receipt_xml(
            gross_weight="10000.000",
            received_qty="99",
            rejected_qty="1",
            qty_unit="C62",
            header_note="Mühür kırık ve soğuk zincir ihlali (+14C termograf kaydı).",
        )
        res = reconcile_three_way(contract_cmr29, desp, rec)
        self.assertEqual(res.damage_severity, "COLD_CHAIN_OR_SEAL_BREACH")
        self.assertEqual(res.cmr_capped_claim_usd, Decimal("2000.00"))
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_08_partial_shortage_deduction_without_damage(self) -> None:
        desp = make_despatch_xml(gross_weight="24000.000", qty="24000", qty_unit="KGM")
        rec = make_receipt_xml(
            gross_weight="22800.000",
            received_qty="22800",
            short_qty="1200",
            qty_unit="KGM",
            header_note="Kantar farkı: 1200 kg eksik teslim alındı.",
        )
        inv = make_invoice_xml(
            payable_amount="1140.00",
            invoiced_tonnes="22.800",
            line_extension_amount="1140.00",
        )
        res = reconcile_three_way(self.base_contract, desp, rec, inv)
        self.assertEqual(res.status, "OTOMATIK_MUTABAKAT_KESINTILI")
        self.assertFalse(res.has_damage_annotation)
        self.assertEqual(res.shortage_weight_kg, Decimal("1200.000"))
        self.assertEqual(res.shortage_ratio_pct, Decimal("5.000"))
        self.assertEqual(res.shortage_refund_micro_usd, 60_000_000)
        self.assertEqual(res.platform_fee_micro_usd, 96_000_000)
        self.assertEqual(res.carrier_payout_micro_usd, 1_044_000_000)
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_09_invoice_overcharge_triggers_hold(self) -> None:
        desp = make_despatch_xml(gross_weight="24000.000", qty="24000", qty_unit="KGM")
        rec = make_receipt_xml(
            gross_weight="22000.000",
            received_qty="22000",
            short_qty="2000",
            qty_unit="KGM",
            header_note="2000 kg noksan teslim.",
        )
        inv = make_invoice_xml(payable_amount="1200.00")
        res = reconcile_three_way(self.base_contract, desp, rec, inv)
        self.assertEqual(res.status, "HOLD_INVOICE_OVERCHARGE")
        self.assertEqual(res.expected_billable_usd, Decimal("1100.00"))
        self.assertEqual(res.invoice_overcharge_usd, Decimal("100.00"))
        self.assertEqual(res.carrier_payout_micro_usd, 0)
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_10_naive_turkish_time_defaults_to_trt_utc_plus_3(self) -> None:
        rec_naive = make_receipt_xml(delivery_date="2026-11-28", delivery_time="15:30:00")
        doc = parse_ubl_tr_xml(rec_naive)
        self.assertEqual(doc.delivery_timestamp_utc, datetime(2026, 11, 28, 12, 30, 0, tzinfo=timezone.utc))

    def test_11_chronology_violation_delivery_before_despatch_rejected(self) -> None:
        desp = make_despatch_xml(despatch_date="2026-11-28", despatch_time="14:00:00+03:00")
        rec = make_receipt_xml(delivery_date="2026-11-28", delivery_time="10:00:00+03:00")
        with self.assertRaises(UBLParseError):
            reconcile_three_way(self.base_contract, desp, rec)

    def test_12_schematron_waybill_reference_mismatch_blocks_payout(self) -> None:
        desp = make_despatch_xml(doc_id="IRS2026000000142")
        rec = make_receipt_xml(despatch_ref_id="IRS2026999999999")
        res = reconcile_three_way(self.base_contract, desp, rec)
        self.assertEqual(res.status, "HOLD_DISPUTE_ESCROW_LOCKED")
        self.assertTrue(any("HOLD_WAYBILL_REF_MISMATCH" in h for h in res.hold_reasons))
        self.assertEqual(res.carrier_payout_micro_usd, 0)

    def test_13_gps_geofence_and_time_skew_enforcement(self) -> None:
        desp = make_despatch_xml()
        rec = make_receipt_xml()
        bad_gps = GPSTelemetryProof(
            ping_lat=41.0082,
            ping_lon=28.9784,
            ping_timestamp_utc=datetime(2026, 11, 28, 13, 0, 0, tzinfo=timezone.utc),
        )
        res = reconcile_three_way(self.base_contract, desp, rec, None, bad_gps)
        self.assertEqual(res.status, "HOLD_DISPUTE_ESCROW_LOCKED")
        self.assertTrue(any("HOLD_GPS_GEOFENCE_OUTSIDE" in h for h in res.hold_reasons))
        self.assertTrue(any("HOLD_GPS_TIME_SKEW" in h for h in res.hold_reasons))

    def test_14_xxe_and_billion_laughs_dtd_blocked(self) -> None:
        xxe_payload = """<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE foo [ <!ENTITY xxe SYSTEM "file:///etc/passwd"> ]>
<DespatchAdvice><cbc:ID>&xxe;</cbc:ID></DespatchAdvice>"""
        with self.assertRaises(UBLSecurityError) as ctx:
            parse_ubl_tr_xml(xxe_payload)
        self.assertIsInstance(ctx.exception, GuardUBLSecurityError)
        self.assertIsInstance(ctx.exception, UBLGuardError)

    def test_15_utf8_bom_accepted_and_iso8859_9_encoding_smuggling_rejected(self) -> None:
        utf8_bom_bytes = b"\xef\xbb\xbf" + make_receipt_xml(
            header_note="Şoför gözetiminde 2 koli kırık ve ıslanmış tespit edildi."
        ).encode("utf-8")
        doc = parse_ubl_tr_xml(utf8_bom_bytes)
        self.assertTrue(doc.damage.has_damage)
        self.assertEqual(doc.damage.severity, "CARGO_DAMAGE")

        iso_xml = make_receipt_xml(
            header_note="Şoför gözetiminde 2 koli kırık ve ıslanmış tespit edildi."
        ).replace('encoding="UTF-8"', 'encoding="ISO-8859-9"')
        with self.assertRaises(UBLSecurityError) as ctx:
            parse_ubl_tr_xml(iso_xml.encode("iso-8859-9"))
        self.assertIn(ctx.exception.error_code, ("XML_INVALID_UTF8", "XML_FORBIDDEN_ENCODING"))

    def test_16_non_usd_invoice_currency_rejected(self) -> None:
        with self.assertRaises(UBLUnitError):
            parse_ubl_tr_xml(make_invoice_xml(currency="EUR"))

    def test_17_proportional_weight_fallback_when_receipt_omits_gross_measure(self) -> None:
        desp = make_despatch_xml(gross_weight="24000.000", qty="24", qty_unit="C62")
        rec_no_gw = make_receipt_xml(
            include_gross_measure=False,
            received_qty="21",
            short_qty="3",
            qty_unit="C62",
            header_note="3 palet eksik teslim alındı.",
        )
        res = reconcile_three_way(self.base_contract, desp, rec_no_gw)
        self.assertEqual(res.accepted_weight_kg, Decimal("21000.000"))
        self.assertEqual(res.shortage_weight_kg, Decimal("3000.000"))
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_18_sla_late_penalty_capped_and_conserved(self) -> None:
        desp = make_despatch_xml()
        rec_late = make_receipt_xml(delivery_date="2026-11-28", delivery_time="20:00:00+03:00")
        res = reconcile_three_way(self.base_contract, desp, rec_late)
        self.assertEqual(res.status, "OTOMATIK_MUTABAKAT_KESINTILI")
        self.assertEqual(res.sla_delay_hours, Decimal("5.000"))
        self.assertEqual(res.sla_refund_micro_usd, 75_000_000)
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_19_zero_chr36_in_module_and_test_files(self) -> None:
        for fpath in (
            _ALPESS_DIR / "alpess_ubltr_reconcile.py",
            _ALPESS_DIR / "ubltr_21_xxe_vkn_tckn_guard.py",
            _REPO_ROOT / "tools" / "alpess_ubltr_reconcile.py",
            _REPO_ROOT / "formal" / "AlpessUbltrSbdhThreeWayReconSoundness.lean",
            _REPO_ROOT / "formal" / "AlpessUbltrReconcileHardenedGateSoundness.lean",
            Path(__file__).resolve(),
        ):
            if fpath.exists():
                content = fpath.read_text(encoding="utf-8")
                self.assertEqual(content.count(chr(36)), 0, f"Forbidden chr(36) found in {fpath.name}")

    def test_20_line_level_gross_weight_sum_when_header_absent(self) -> None:
        desp_line_gw = make_despatch_xml(
            include_header_gross=False,
            line_gross_weight="18750.250",
        )
        doc = parse_ubl_tr_xml(desp_line_gw)
        self.assertEqual(doc.weight_derivation_mode, "LINE_SHIPMENT_GROSS_SUM")
        self.assertEqual(doc.gross_weight_kg, Decimal("18750.250"))

    def test_21_header_vs_line_weight_mismatch_schematron_warning(self) -> None:
        desp_mismatch = make_despatch_xml(
            gross_weight="24000.000",
            line_gross_weight="23500.000",
        )
        doc = parse_ubl_tr_xml(desp_mismatch)
        self.assertTrue(any("WARN_HEADER_LINE_WEIGHT_MISMATCH" in w for w in doc.schematron_warnings))

    def test_22_supplier_vkn_mismatch_blocks_invoice_settlement(self) -> None:
        desp = make_despatch_xml(supplier_vkn=VALID_SUPPLIER_VKN, carrier_vkn=VALID_CARRIER_VKN)
        rec = make_receipt_xml()
        inv_spoofed = make_invoice_xml(supplier_vkn=VALID_ALT_VKN_1, payable_amount="1200.00")
        res = reconcile_three_way(self.base_contract, desp, rec, inv_spoofed)
        self.assertEqual(res.status, "HOLD_DISPUTE_ESCROW_LOCKED")
        self.assertTrue(any("HOLD_INVOICE_VKN_MISMATCH" in h for h in res.hold_reasons))
        self.assertEqual(res.carrier_payout_micro_usd, 0)

    def test_23_weighbridge_discrepancy_locks_escrow(self) -> None:
        desp = make_despatch_xml()
        rec = make_receipt_xml(gross_weight="24000.000")
        gps_wb = GPSTelemetryProof(
            ping_lat=39.9335,
            ping_lon=32.8598,
            ping_timestamp_utc=datetime(2026, 11, 28, 10, 44, 0, tzinfo=timezone.utc),
            weighbridge_kg=Decimal("22950.000"),
        )
        res = reconcile_three_way(self.base_contract, desp, rec, None, gps_wb)
        self.assertEqual(res.status, "HOLD_DISPUTE_ESCROW_LOCKED")
        self.assertTrue(any("HOLD_WEIGHBRIDGE_DISCREPANCY" in h for h in res.hold_reasons))
        self.assertEqual(res.accepted_weight_kg, Decimal("22950.000"))

    def test_24_escrow_conservation_across_2000_randomized_scenarios(self) -> None:
        rng = random.Random(20261128)
        for idx in range(2000):
            contracted_kg = Decimal(str(rng.randint(1000, 30000)))
            rate_usd = Decimal(f"{rng.uniform(20.0, 250.0):.2f}")
            short_frac = rng.choice([0.0, 0.0, rng.uniform(0.001, 0.25)])
            dmg_frac = rng.choice([0.0, 0.0, rng.uniform(0.005, 0.30)])
            rec_kg = max(Decimal("0"), (contracted_kg * Decimal(str(1.0 - short_frac - dmg_frac)))).quantize(
                Decimal("0.001")
            )
            sh_kg = (contracted_kg * Decimal(str(short_frac))).quantize(Decimal("0.001"))
            rj_kg = max(Decimal("0"), contracted_kg - rec_kg - sh_kg)
            delay_min = rng.choice([0, 0, rng.randint(15, 900)])
            base_dt = datetime(2026, 11, 28, 9, 0, 0, tzinfo=timezone.utc)
            deliv_dt = base_dt + timedelta(minutes=delay_min)
            deliv_trt = deliv_dt.astimezone(timezone(timedelta(hours=3)))

            note = (
                "Hasarlı ve kırık ambalaj tespit edildi."
                if rj_kg > Decimal("0")
                else ("Eksik teslimat." if sh_kg > Decimal("0") else "Hasarsız ve eksiksiz teslim alındı.")
            )
            contract = ShipmentContractSpec(
                shipment_id=f"PBT-{idx:04d}",
                contracted_weight_kg=contracted_kg,
                agreed_rate_per_ton_usd=rate_usd,
                sla_deadline_utc=base_dt + timedelta(hours=2),
            )
            desp = make_despatch_xml(
                gross_weight=str(contracted_kg),
                qty=str(contracted_kg),
                qty_unit="KGM",
                despatch_date="2026-11-28",
                despatch_time="08:00:00+03:00",
            )
            rec = make_receipt_xml(
                gross_weight=str(contracted_kg),
                received_qty=str(rec_kg),
                short_qty=str(sh_kg),
                rejected_qty=str(rj_kg),
                qty_unit="KGM",
                delivery_date=deliv_trt.strftime("%Y-%m-%d"),
                delivery_time=deliv_trt.strftime("%H:%M:%S+03:00"),
                header_note=note,
            )
            res = reconcile_three_way(contract, desp, rec)
            self.assertEqual(res.conservation_delta_micro_usd, 0)
            total_parts = (
                res.carrier_payout_micro_usd
                + res.shortage_refund_micro_usd
                + res.sla_refund_micro_usd
                + res.platform_fee_micro_usd
                + res.dispute_reserve_micro_usd
            )
            self.assertEqual(total_parts, res.escrow_total_micro_usd)

    def test_25_sbdh_envelope_unwrapping_and_parse_ubl_tr_advice_xml(self) -> None:
        desp_sbdh = wrap_in_sbdh_xml(
            make_despatch_xml(supplier_vkn=VALID_SUPPLIER_VKN, customer_vkn=VALID_CUSTOMER_VKN),
            sender_vkn=VALID_SUPPLIER_VKN,
            receiver_vkn=VALID_CUSTOMER_VKN,
            instance_id="SBDH-DESP-2026-142",
        )
        rec_sbdh = wrap_in_sbdh_xml(
            make_receipt_xml(customer_vkn=VALID_CUSTOMER_VKN),
            sender_vkn=VALID_CUSTOMER_VKN,
            receiver_vkn=VALID_SUPPLIER_VKN,
            instance_id="SBDH-REC-2026-142",
        )
        doc_d = parse_ubl_tr_advice_xml(desp_sbdh)
        doc_r = parse_ubl_tr_advice_xml(rec_sbdh)
        self.assertTrue(doc_d.is_sbdh_wrapped)
        self.assertEqual(doc_d.sbdh_sender_vkn, VALID_SUPPLIER_VKN)
        self.assertEqual(doc_d.sbdh_receiver_vkn, VALID_CUSTOMER_VKN)
        self.assertEqual(doc_d.sbdh_instance_id, "SBDH-DESP-2026-142")
        self.assertTrue(doc_r.is_sbdh_wrapped)
        self.assertEqual(doc_r.sbdh_sender_vkn, VALID_CUSTOMER_VKN)
        res = reconcile_three_way(self.base_contract, desp_sbdh, rec_sbdh)
        self.assertEqual(res.status, "TAM_MUTABAKAT_ONAYLANDI")
        self.assertEqual(res.carrier_payout_micro_usd, 1_104_000_000)
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_26_sbdh_envelope_vkn_spoofing_triggers_hold_and_zero_payout(self) -> None:
        desp_sbdh = wrap_in_sbdh_xml(
            make_despatch_xml(supplier_vkn=VALID_SUPPLIER_VKN, carrier_vkn=VALID_CARRIER_VKN),
            sender_vkn=VALID_ALT_VKN_2,
            receiver_vkn=VALID_CUSTOMER_VKN,
        )
        rec = make_receipt_xml()
        res = reconcile_three_way(self.base_contract, desp_sbdh, rec)
        self.assertEqual(res.status, "HOLD_DISPUTE_ESCROW_LOCKED")
        self.assertTrue(any("HOLD_SBDH_ENVELOPE_VKN_MISMATCH" in h for h in res.hold_reasons))
        self.assertEqual(res.carrier_payout_micro_usd, 0)
        self.assertEqual(res.dispute_reserve_micro_usd, 1_104_000_000)
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_27_invoice_line_sum_mismatch_detected_and_locked(self) -> None:
        desp = make_despatch_xml()
        rec = make_receipt_xml()
        inv_bad_lines = make_invoice_xml(
            payable_amount="1200.00",
            line_extension_amount="950.00",
        )
        res = reconcile_three_way(self.base_contract, desp, rec, inv_bad_lines)
        self.assertEqual(res.status, "HOLD_DISPUTE_ESCROW_LOCKED")
        self.assertTrue(any("HOLD_INVOICE_LINE_SUM_MISMATCH" in h for h in res.hold_reasons))
        self.assertEqual(res.carrier_payout_micro_usd, 0)
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_28_invoice_line_mass_overbilling_detected_and_locked(self) -> None:
        desp = make_despatch_xml(gross_weight="24000.000", qty="24000", qty_unit="KGM")
        rec = make_receipt_xml(
            gross_weight="21000.000",
            received_qty="21000",
            short_qty="3000",
            qty_unit="KGM",
            header_note="3000 kg eksik teslim alındı.",
        )
        inv_mass_over = make_invoice_xml(
            payable_amount="1050.00",
            invoiced_tonnes="24.000",
            line_extension_amount="1050.00",
        )
        res = reconcile_three_way(self.base_contract, desp, rec, inv_mass_over)
        self.assertEqual(res.status, "HOLD_DISPUTE_ESCROW_LOCKED")
        self.assertTrue(any("HOLD_INVOICE_LINE_MASS_OVERBILLING" in h for h in res.hold_reasons))
        self.assertEqual(res.carrier_payout_micro_usd, 0)
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_29_kuramoto_phase_coherence_and_single_channel_veto(self) -> None:
        c_perfect = compute_pod_phase_coherence_bps(
            contracted_weight_kg=Decimal("24000.000"),
            shortage_weight_kg=Decimal("0.000"),
            damaged_weight_kg=Decimal("0.000"),
            gps_distance_m=0.0,
            geofence_radius_m=500.0,
            gps_time_skew_min=0.0,
            gps_time_skew_tolerance_min=45.0,
            weighbridge_diff_kg=Decimal("0.000"),
            weighbridge_tol_kg=Decimal("120.000"),
        )
        self.assertEqual(c_perfect, 10000)
        c_diverged = compute_pod_phase_coherence_bps(
            contracted_weight_kg=Decimal("24000.000"),
            shortage_weight_kg=Decimal("0.000"),
            damaged_weight_kg=Decimal("0.000"),
            gps_distance_m=1000.0,
            geofence_radius_m=500.0,
            gps_time_skew_min=90.0,
            gps_time_skew_tolerance_min=45.0,
            weighbridge_diff_kg=Decimal("1200.000"),
            weighbridge_tol_kg=Decimal("120.000"),
        )
        self.assertLess(c_diverged, 2000)

    def test_30_to_usd_summary_dict_formatting_and_no_chr36(self) -> None:
        desp = make_despatch_xml()
        rec = make_receipt_xml()
        inv = make_invoice_xml()
        res = reconcile_three_way(self.base_contract, desp, rec, inv)
        summary = res.to_usd_summary_dict()
        self.assertEqual(summary["escrow_total_usd"], "1200.00 USD")
        self.assertEqual(summary["carrier_payout_usd"], "1104.00 USD")
        self.assertEqual(summary["pod_phase_coherence_bps"], 10000)
        self.assertEqual(str(summary).count(chr(36)), 0)

    def test_31_subthreshold_kuramoto_coherence_vetoes_auto_release(self) -> None:
        desp = make_despatch_xml()
        rec = make_receipt_xml()
        strict_contract = ShipmentContractSpec(
            shipment_id="SHP-KURAMOTO-VETO-31",
            contracted_weight_kg=Decimal("24000.000"),
            agreed_rate_per_ton_usd=Decimal("50.00"),
            destination_lat=41.0082,
            destination_lon=28.9784,
            geofence_radius_m=500.0,
            gps_time_skew_tolerance_min=45.0,
            min_pod_phase_coherence_bps=8000,
        )
        gps_edge = GPSTelemetryProof(
            ping_lat=41.0122,
            ping_lon=28.9784,
            ping_timestamp_utc=datetime(2026, 11, 28, 12, 5, 0, tzinfo=timezone.utc),
        )
        res = reconcile_three_way(strict_contract, desp, rec, None, gps_edge)
        self.assertLess(res.pod_phase_coherence_bps, 8000)
        self.assertEqual(res.status, "HOLD_DISPUTE_ESCROW_LOCKED")
        self.assertTrue(
            any(h.startswith("HOLD_KURAMOTO_PHASE_COHERENCE_LOW:") for h in res.hold_reasons)
        )
        self.assertEqual(res.carrier_payout_micro_usd, 0)
        self.assertEqual(res.conservation_delta_micro_usd, 0)

    def test_32_preparsed_wrong_invoice_type_and_tools_mirror_import(self) -> None:
        desp_doc = parse_ubl_tr_advice_xml(make_despatch_xml())
        rec_doc = parse_ubl_tr_advice_xml(make_receipt_xml())
        with self.assertRaises(UBLParseError) as ctx:
            reconcile_three_way(self.base_contract, desp_doc, rec_doc, invoice_xml_or_doc=desp_doc)
        self.assertIn("ERR_EXPECTED_INVOICE:DespatchAdvice", str(ctx.exception))

        import importlib.util

        tools_mirror = _REPO_ROOT / "tools" / "alpess_ubltr_reconcile.py"
        spec = importlib.util.spec_from_file_location("alpess_ubltr_reconcile", tools_mirror)
        self.assertIsNotNone(spec)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        prev = sys.modules.get("alpess_ubltr_reconcile")
        sys.modules["alpess_ubltr_reconcile"] = mod
        try:
            spec.loader.exec_module(mod)
            self.assertTrue(callable(mod.parse_ubl_tr_advice_xml))
            self.assertTrue(callable(mod.reconcile_three_way))
            self.assertTrue(callable(mod.compute_pod_phase_coherence_bps))
            self.assertTrue(callable(mod.validate_party_tax_id))
            self.assertTrue(callable(mod.parse_xml_hardened))
        finally:
            if prev is None:
                sys.modules.pop("alpess_ubltr_reconcile", None)
            else:
                sys.modules["alpess_ubltr_reconcile"] = prev

    # --- EYLEM-15365: validate_party_tax_id & parse_xml_hardened Gate Tests ---

    def test_33_extract_party_tax_id_valid_vkn_tckn_and_auxiliary_schemes(self) -> None:
        self.assertIsNone(_extract_party_tax_id(None))

        desp_tckn_and_mersis = make_despatch_xml(
            supplier_vkn=VALID_SUPPLIER_VKN,
            supplier_scheme="VKN",
            carrier_vkn=VALID_CARRIER_TCKN,
            carrier_scheme="TCKN",
            customer_vkn=VALID_CUSTOMER_VKN,
            customer_scheme="",  # unschemed 10-digit -> inferred VKN and check-digit verified
            extra_supplier_party_id_xml=(
                '<cac:PartyIdentification><cbc:ID schemeID="MERSISNO">0123456789000019</cbc:ID></cac:PartyIdentification>'
                '<cac:PartyIdentification><cbc:ID schemeID="TICARETSICILNO">9988776655</cbc:ID></cac:PartyIdentification>'
            ),
        )
        doc = parse_ubl_tr_xml(desp_tckn_and_mersis)
        self.assertEqual(doc.supplier_vkn_tckn, VALID_SUPPLIER_VKN)
        self.assertEqual(doc.carrier_vkn_tckn, VALID_CARRIER_TCKN)
        self.assertEqual(doc.customer_vkn_tckn, VALID_CUSTOMER_VKN)

    def test_34_extract_party_tax_id_rejects_invalid_vkn_checksum(self) -> None:
        for bad_vkn in ("9876543210", "5555555555", "1111111111", "1234567899", "12345"):
            with self.assertRaises(UBLTaxIdError) as ctx:
                parse_ubl_tr_xml(make_despatch_xml(carrier_vkn=bad_vkn, carrier_scheme="VKN"))
            self.assertEqual(ctx.exception.error_code, "INVALID_VKN")
            self.assertIsInstance(ctx.exception, GuardUBLTaxIdError)
            self.assertIsInstance(ctx.exception, UBLParseError)

    def test_35_extract_party_tax_id_rejects_invalid_tckn_and_leading_zero(self) -> None:
        for bad_tckn in ("00000000146", "10000000140", "10000000156", "1234567890"):
            with self.assertRaises(UBLTaxIdError) as ctx:
                parse_ubl_tr_xml(make_despatch_xml(carrier_vkn=bad_tckn, carrier_scheme="TCKN"))
            self.assertEqual(ctx.exception.error_code, "INVALID_TCKN")

    def test_36_extract_party_tax_id_rejects_unicode_digits_and_unsupported_scheme(self) -> None:
        arabic_indic_vkn = "\u0661\u0662\u0663\u0664\u0665\u0666\u0667\u0668\u0669\u0660"
        with self.assertRaises(UBLTaxIdError) as ctx1:
            parse_ubl_tr_xml(make_despatch_xml(supplier_vkn=arabic_indic_vkn, supplier_scheme="VKN"))
        self.assertEqual(ctx1.exception.error_code, "INVALID_VKN")
        self.assertIn("VKN_NON_ASCII_DIGITS", ctx1.exception.detail)

        with self.assertRaises(UBLTaxIdError) as ctx2:
            parse_ubl_tr_xml(make_despatch_xml(supplier_vkn=VALID_SUPPLIER_VKN, supplier_scheme="EIN"))
        self.assertEqual(ctx2.exception.error_code, "UNSUPPORTED_TAX_SCHEME")

        with self.assertRaises(UBLTaxIdError) as ctx3:
            parse_ubl_tr_xml(make_despatch_xml(supplier_vkn="", supplier_scheme="VKN"))
        self.assertEqual(ctx3.exception.error_code, "INVALID_VKN")

    def test_37_extract_party_tax_id_rejects_duplicate_cardinality_and_invalid_sbdh_vkn(self) -> None:
        dup_party_xml = make_despatch_xml(
            supplier_vkn=VALID_SUPPLIER_VKN,
            extra_supplier_party_id_xml=(
                f'<cac:PartyIdentification><cbc:ID schemeID="VKN">{VALID_ALT_VKN_1}</cbc:ID></cac:PartyIdentification>'
            ),
        )
        with self.assertRaises(UBLTaxIdError) as ctx1:
            parse_ubl_tr_xml(dup_party_xml)
        self.assertEqual(ctx1.exception.error_code, "PARTY_TAX_ID_CARDINALITY")

        bad_sbdh = wrap_in_sbdh_xml(make_despatch_xml(), sender_vkn="9876543210")
        with self.assertRaises(UBLTaxIdError) as ctx2:
            parse_ubl_tr_xml(bad_sbdh)
        self.assertEqual(ctx2.exception.error_code, "INVALID_VKN")

    def test_38_decode_and_guard_xml_blocks_pi_xinclude_schemalocation_nul_and_utf16(self) -> None:
        pi_xml = (
            '<?xml version="1.0" encoding="UTF-8"?>'
            '<?xml-stylesheet type="text/xsl" href="http://attacker.invalid/evil.xsl"?>'
            + make_despatch_xml().split("?>", 1)[1]
        )
        with self.assertRaises(UBLSecurityError) as c_pi:
            _decode_and_guard_xml(pi_xml)
        self.assertEqual(c_pi.exception.error_code, "XML_PI_FORBIDDEN")

        xinc_xml = make_despatch_xml().replace(
            "</DespatchAdvice>",
            '<xi:include xmlns:xi="http://www.w3.org/2001/XInclude" href="file:///etc/hostname"/></DespatchAdvice>',
        )
        with self.assertRaises(UBLSecurityError) as c_xi:
            parse_ubl_tr_xml(xinc_xml)
        self.assertEqual(c_xi.exception.error_code, "XML_XINCLUDE_FORBIDDEN")

        sloc_xml = make_despatch_xml().replace(
            "<DespatchAdvice ",
            '<DespatchAdvice xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" '
            'xsi:schemaLocation="urn:oasis:names:specification:ubl:schema:xsd:DespatchAdvice-2 http://attacker.invalid/a.xsd" ',
            1,
        )
        with self.assertRaises(UBLSecurityError) as c_sl:
            parse_ubl_tr_xml(sloc_xml)
        self.assertEqual(c_sl.exception.error_code, "XML_SCHEMA_LOCATION_FORBIDDEN")

        with self.assertRaises(UBLSecurityError) as c_nul:
            _decode_and_guard_xml(make_despatch_xml() + "\x00")
        self.assertEqual(c_nul.exception.error_code, "XML_NUL_BYTE")

        with self.assertRaises(UBLSecurityError) as c_bom:
            _decode_and_guard_xml(make_despatch_xml().encode("utf-16"))
        self.assertEqual(c_bom.exception.error_code, "XML_FORBIDDEN_ENCODING_BOM")

        with self.assertRaises(UBLSecurityError) as c_empty:
            _decode_and_guard_xml("   ")
        self.assertEqual(c_empty.exception.error_code, "XML_EMPTY")

    def test_39_decode_and_guard_xml_allows_system_public_percent_in_legitimate_notes(self) -> None:
        note_text = "SYSTEM 'ERP-01' PUBLIC 'DAGITIM' %20; onayli hasarsiz sevkiyat."
        doc = parse_ubl_tr_xml(make_despatch_xml(header_note=note_text))
        self.assertIn(note_text, doc.damage.raw_notes)
        self.assertFalse(doc.damage.has_damage)

    def test_40_decode_and_guard_xml_enforces_depth_attr_size_and_syntax_bounds(self) -> None:
        deep_xml = "<a>" * 34 + "x" + "</a>" * 34
        with self.assertRaises(UBLSecurityError) as c_depth:
            _decode_and_guard_xml(deep_xml)
        self.assertEqual(c_depth.exception.error_code, "XML_MAX_DEPTH_EXCEEDED")

        attrs = " ".join(f'a{i}="{i}"' for i in range(34))
        many_attrs_xml = f"<DespatchAdvice {attrs}/>"
        with self.assertRaises(UBLSecurityError) as c_attr:
            _decode_and_guard_xml(many_attrs_xml)
        self.assertEqual(c_attr.exception.error_code, "XML_MAX_ATTRS_EXCEEDED")

        oversized = b"<r>" + (b"A" * (MAX_XML_BYTES + 10)) + b"</r>"
        with self.assertRaises(UBLSecurityError) as c_size:
            _decode_and_guard_xml(oversized)
        self.assertEqual(c_size.exception.error_code, "XML_TOO_LARGE")

        with self.assertRaises(UBLParseError) as c_syn:
            parse_ubl_tr_xml("<DespatchAdvice><unclosed></DespatchAdvice>")
        self.assertIn("ERR_MALFORMED_XML", str(c_syn.exception))

    def test_41_xsw_duplicate_singleton_and_foreign_namespace_spoof_rejected(self) -> None:
        inv_dup_lmt = make_invoice_xml(payable_amount="1200.00").replace(
            "<cac:LegalMonetaryTotal>",
            "<cac:LegalMonetaryTotal><cbc:PayableAmount currencyID=\"USD\">0.01</cbc:PayableAmount></cac:LegalMonetaryTotal><cac:LegalMonetaryTotal>",
            1,
        )
        with self.assertRaises(UBLSecurityError) as c_dup:
            parse_ubl_tr_xml(inv_dup_lmt)
        self.assertEqual(c_dup.exception.error_code, "XSW_DUPLICATE_ELEMENT")

        inv_foreign_ns = make_invoice_xml(payable_amount="1200.00").replace(
            "<cac:LegalMonetaryTotal>",
            '<evil:LegalMonetaryTotal xmlns:evil="urn:attacker:xsw"><evil:PayableAmount currencyID="USD">0.01</evil:PayableAmount></evil:LegalMonetaryTotal><cac:LegalMonetaryTotal>',
            1,
        )
        with self.assertRaises(UBLSecurityError) as c_fns:
            parse_ubl_tr_xml(inv_foreign_ns)
        self.assertEqual(c_fns.exception.error_code, "XSW_FOREIGN_NAMESPACE_ELEMENT")

    def test_42_ast_provenance_zero_unhardened_et_and_live_gate_wiring(self) -> None:
        src = (_ALPESS_DIR / "alpess_ubltr_reconcile.py").read_text(encoding="utf-8")
        tree = ast.parse(src)

        forbidden_et_calls = {"fromstring", "parse", "iterparse", "XML", "XMLParser"}
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "ET":
                    self.assertNotIn(
                        node.func.attr,
                        forbidden_et_calls,
                        f"Unhardened ET.{node.func.attr} forbidden in alpess_ubltr_reconcile.py",
                    )

        func_calls: dict[str, set[str]] = {}
        for node in tree.body:
            if isinstance(node, ast.FunctionDef):
                called: set[str] = set()
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Call):
                        if isinstance(sub.func, ast.Name):
                            called.add(sub.func.id)
                        elif isinstance(sub.func, ast.Attribute):
                            called.add(sub.func.attr)
                func_calls[node.name] = called

        self.assertIn("parse_xml_hardened", func_calls.get("_decode_and_guard_xml", set()))
        self.assertIn("validate_party_tax_id", func_calls.get("_extract_party_tax_id", set()))
        self.assertIn("_decode_and_guard_xml", func_calls.get("parse_ubl_tr_xml", set()))
        self.assertIn("_extract_party_tax_id", func_calls.get("parse_ubl_tr_xml", set()))

    def test_43_xsw_empty_namespace_undeclaration_rejected(self) -> None:
        inv_xmlns_reset = make_invoice_xml(payable_amount="1200.00").replace(
            "<cac:InvoiceLine>",
            '<InvoiceLine xmlns=""><ID xmlns="">99</ID>' +
            '<InvoicedQuantity xmlns="" unitCode="KGM">1.000</InvoicedQuantity>' +
            '<LineExtensionAmount xmlns="" currencyID="USD">0.01</LineExtensionAmount></InvoiceLine>' +
            "<cac:InvoiceLine>",
            1,
        )
        with self.assertRaises(UBLSecurityError) as ctx:
            parse_ubl_tr_xml(inv_xmlns_reset)
        self.assertEqual(ctx.exception.error_code, "XSW_EMPTY_NAMESPACE_ELEMENT")

    def test_44_xsw_line_and_delivery_duplicate_singletons_rejected(self) -> None:
        inv = make_invoice_xml(payable_amount="1200.00")
        # Duplicate cbc:InvoicedQuantity inside cac:InvoiceLine
        inv_dup_qty = inv.replace(
            '<cbc:InvoicedQuantity unitCode="TNE">24.000</cbc:InvoicedQuantity>',
            '<cbc:InvoicedQuantity unitCode="TNE">24.000</cbc:InvoicedQuantity>'
            '<cbc:InvoicedQuantity unitCode="TNE">1.000</cbc:InvoicedQuantity>',
            1,
        )
        with self.assertRaises(UBLSecurityError) as c1:
            parse_ubl_tr_xml(inv_dup_qty)
        self.assertEqual(c1.exception.error_code, "XSW_DUPLICATE_ELEMENT")

        desp_dup_carrier = make_despatch_xml().replace(
            "</cac:CarrierParty>",
            f'</cac:CarrierParty><cac:CarrierParty><cac:Party><cac:PartyIdentification>'
            f'<cbc:ID schemeID="VKN">{VALID_ALT_VKN_1}</cbc:ID></cac:PartyIdentification>'
            f'</cac:Party></cac:CarrierParty>',
            1,
        )
        with self.assertRaises(UBLSecurityError) as c2:
            parse_ubl_tr_xml(desp_dup_carrier)
        self.assertEqual(c2.exception.error_code, "XSW_DUPLICATE_ELEMENT")

    def test_45_party_mixed_wrapper_and_party_tax_scheme_mismatch_rejected(self) -> None:
        mixed_wrapper_xml = make_despatch_xml().replace(
            "<cac:DespatchSupplierParty>\n    <cac:Party>",
            f'<cac:DespatchSupplierParty>'
            f'<cac:PartyIdentification><cbc:ID schemeID="VKN">{VALID_ALT_VKN_1}</cbc:ID></cac:PartyIdentification>'
            f'<cac:Party>',
            1,
        )
        with self.assertRaises(UBLSecurityError) as c_mix:
            parse_ubl_tr_xml(mixed_wrapper_xml)
        self.assertEqual(c_mix.exception.error_code, "XSW_MIXED_PARTY_WRAPPER")

        pts_mismatch_xml = make_despatch_xml(
            supplier_vkn=VALID_SUPPLIER_VKN,
            extra_supplier_party_id_xml=(
                f'<cac:PartyTaxScheme><cbc:CompanyID schemeID="VKN">{VALID_ALT_VKN_1}</cbc:CompanyID></cac:PartyTaxScheme>'
            ),
        )
        with self.assertRaises(UBLTaxIdError) as c_pts:
            parse_ubl_tr_xml(pts_mismatch_xml)
        self.assertEqual(c_pts.exception.error_code, "PARTY_TAX_SCHEME_MISMATCH")

        pts_consistent_xml = make_despatch_xml(
            supplier_vkn=VALID_SUPPLIER_VKN,
            extra_supplier_party_id_xml=(
                f'<cac:PartyTaxScheme><cbc:CompanyID schemeID="VKN">{VALID_SUPPLIER_VKN}</cbc:CompanyID></cac:PartyTaxScheme>'
            ),
        )
        doc_ok = parse_ubl_tr_xml(pts_consistent_xml)
        self.assertEqual(doc_ok.supplier_vkn_tckn, VALID_SUPPLIER_VKN)

    def test_46_sbdh_urn_corrupted_vkn_fails_closed(self) -> None:
        sbdh_bad_urn = (
            wrap_in_sbdh_xml(make_despatch_xml(), sender_vkn=VALID_SUPPLIER_VKN)
            .replace(
                "<sh:Identifier>urn:mail:defaultgb@alpess.com</sh:Identifier>",
                "<sh:Identifier>urn:ubltr:vkn:9876543210</sh:Identifier>",
            )
            .replace(f"<sh:Contact>{VALID_SUPPLIER_VKN}</sh:Contact>", "")
            .replace("<sh:ContactTypeIdentifier>VKN_TCKN</sh:ContactTypeIdentifier>", "")
        )
        with self.assertRaises(UBLTaxIdError) as c_urn:
            parse_ubl_tr_xml(sbdh_bad_urn)
        self.assertEqual(c_urn.exception.error_code, "INVALID_VKN")

        sbdh_good_urn = (
            wrap_in_sbdh_xml(make_despatch_xml(), sender_vkn=VALID_SUPPLIER_VKN)
            .replace(
                "<sh:Identifier>urn:mail:defaultgb@alpess.com</sh:Identifier>",
                f"<sh:Identifier>urn:ubltr:vkn:{VALID_SUPPLIER_VKN}</sh:Identifier>",
            )
            .replace(f"<sh:Contact>{VALID_SUPPLIER_VKN}</sh:Contact>", "")
            .replace("<sh:ContactTypeIdentifier>VKN_TCKN</sh:ContactTypeIdentifier>", "")
        )
        doc_urn = parse_ubl_tr_xml(sbdh_good_urn)
        self.assertEqual(doc_urn.sbdh_sender_vkn, VALID_SUPPLIER_VKN)


if __name__ == "__main__":
    t0 = time.perf_counter()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestAlpessUBLTRReconcile)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    print(f"SUMMARY: ran={result.testsRun} ok={result.wasSuccessful()} elapsed_ms={elapsed_ms:.2f}")
    if not result.wasSuccessful():
        raise SystemExit(1)
