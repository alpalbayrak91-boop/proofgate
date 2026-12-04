#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit & Adversarial Tests for Alpess GIB UBL-TR 2.1 -> ThreeWayEvidence & ProofGate Merkle Bridge.

Task ID : IS-AALPESS-6198F1 / EYLEM-15365-12021350
Currency: Strictly USD / integer micro_usd (0 chr(36))
"""

from __future__ import annotations

from dataclasses import replace
from datetime import datetime, timezone
from decimal import Decimal
import unittest

from alpess.alpess_ubltr_reconcile import GPSTelemetryProof, ShipmentContractSpec
from alpess.ubltr_21_xxe_vkn_tckn_guard import (
    UBLSchemaError,
    UBLSecurityError,
    UBLTaxIdError,
    compute_tckn_check_digits,
    compute_vkn_check_digit,
)
from alpess.ubltr_proofgate_evidence_bridge import (
    build_rfc6962_audit_path,
    build_three_way_evidence,
    rfc6962_leaf_hash,
    rfc6962_merkle_tree_hash,
    rfc8785_jcs,
    verify_rfc6962_audit_path,
    verify_three_way_evidence_proof,
)

SUPPLIER_VKN = "123456789" + str(compute_vkn_check_digit("123456789"))
CUSTOMER_VKN = "987654321" + str(compute_vkn_check_digit("987654321"))
_D10, _D11 = compute_tckn_check_digits("100000001")
CARRIER_TCKN = f"100000001{_D10}{_D11}"

DESPATCH_UUID = "550e8400-e29b-41d4-a716-446655440000"
INVOICE_UUID = "550e8400-e29b-41d4-a716-446655440001"
RECEIPT_UUID = "550e8400-e29b-41d4-a716-446655440002"


def make_despatch_xml(
    doc_id: str = "IRS2026000000001",
    weight_val: str = "24000.000",
    weight_unit: str = "KGM",
    supplier_vkn: str = SUPPLIER_VKN,
    customer_vkn: str = CUSTOMER_VKN,
) -> str:
    return f"""<?xml version="1.0" encoding="UTF-8"?>
<DespatchAdvice xmlns="urn:oasis:names:specification:ubl:schema:xsd:DespatchAdvice-2"
                xmlns:cac="urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2"
                xmlns:cbc="urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2">
  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>
  <cbc:CustomizationID>TR1.2.1</cbc:CustomizationID>
  <cbc:ProfileID>TEMELIRSALIYE</cbc:ProfileID>
  <cbc:ID>{doc_id}</cbc:ID>
  <cbc:UUID>{DESPATCH_UUID}</cbc:UUID>
  <cbc:IssueDate>2026-11-30</cbc:IssueDate>
  <cbc:IssueTime>08:00:00+03:00</cbc:IssueTime>
  <cbc:LineCountNumeric>1</cbc:LineCountNumeric>
  <cac:DespatchSupplierParty>
    <cac:Party>
      <cac:PartyIdentification>
        <cbc:ID schemeID="VKN">{supplier_vkn}</cbc:ID>
      </cac:PartyIdentification>
      <cac:PartyName><cbc:Name>Gebze Celik Sanayi AS</cbc:Name></cac:PartyName>
    </cac:Party>
  </cac:DespatchSupplierParty>
  <cac:DeliveryCustomerParty>
    <cac:Party>
      <cac:PartyIdentification>
        <cbc:ID schemeID="VKN">{customer_vkn}</cbc:ID>
      </cac:PartyIdentification>
      <cac:PartyName><cbc:Name>Dilovasi Lojistik Depo AS</cbc:Name></cac:PartyName>
    </cac:Party>
  </cac:DeliveryCustomerParty>
  <cac:Shipment>
    <cbc:ID>SHP-2026-6198F1</cbc:ID>
    <cbc:GrossWeightMeasure unitCode="{weight_unit}">{weight_val}</cbc:GrossWeightMeasure>
    <cac:Delivery>
      <cbc:ActualDeliveryDate>2026-11-30</cbc:ActualDeliveryDate>
      <cbc:ActualDeliveryTime>13:00:00+03:00</cbc:ActualDeliveryTime>
      <cac:Despatch>
        <cbc:ActualDespatchDate>2026-11-30</cbc:ActualDespatchDate>
        <cbc:ActualDespatchTime>08:30:00+03:00</cbc:ActualDespatchTime>
      </cac:Despatch>
    </cac:Delivery>
  </cac:Shipment>
  <cac:DespatchLine>
    <cbc:ID>1</cbc:ID>
    <cbc:DeliveredQuantity unitCode="KGM">24000.000</cbc:DeliveredQuantity>
    <cac:Item><cbc:Name>Soguk Haddelenmis Rulo Sac</cbc:Name></cac:Item>
  </cac:DespatchLine>
</DespatchAdvice>"""


def make_invoice_xml(
    doc_id: str = "FAT2026000000001",
    payable_usd: str = "1200.00",
    currency: str = "USD",
    supplier_vkn: str = SUPPLIER_VKN,
    customer_vkn: str = CUSTOMER_VKN,
    despatch_ref: str = "IRS2026000000001",
    invoiced_kg: str = "24000.000",
) -> str:
    return f"""<?xml version="1.0" encoding="UTF-8"?>
<Invoice xmlns="urn:oasis:names:specification:ubl:schema:xsd:Invoice-2"
         xmlns:cac="urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2"
         xmlns:cbc="urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2">
  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>
  <cbc:CustomizationID>TR1.2</cbc:CustomizationID>
  <cbc:ProfileID>TICARIFATURA</cbc:ProfileID>
  <cbc:ID>{doc_id}</cbc:ID>
  <cbc:UUID>{INVOICE_UUID}</cbc:UUID>
  <cbc:IssueDate>2026-11-30</cbc:IssueDate>
  <cbc:DocumentCurrencyCode>{currency}</cbc:DocumentCurrencyCode>
  <cbc:LineCountNumeric>1</cbc:LineCountNumeric>
  <cac:DespatchDocumentReference>
    <cbc:ID>{despatch_ref}</cbc:ID>
  </cac:DespatchDocumentReference>
  <cac:AccountingSupplierParty>
    <cac:Party>
      <cac:PartyIdentification>
        <cbc:ID schemeID="VKN">{supplier_vkn}</cbc:ID>
      </cac:PartyIdentification>
      <cac:PartyName><cbc:Name>Gebze Celik Sanayi AS</cbc:Name></cac:PartyName>
    </cac:Party>
  </cac:AccountingSupplierParty>
  <cac:AccountingCustomerParty>
    <cac:Party>
      <cac:PartyIdentification>
        <cbc:ID schemeID="VKN">{customer_vkn}</cbc:ID>
      </cac:PartyIdentification>
      <cac:PartyName><cbc:Name>Dilovasi Lojistik Depo AS</cbc:Name></cac:PartyName>
    </cac:Party>
  </cac:AccountingCustomerParty>
  <cac:TaxTotal>
    <cbc:TaxAmount currencyID="{currency}">0.00</cbc:TaxAmount>
  </cac:TaxTotal>
  <cac:LegalMonetaryTotal>
    <cbc:LineExtensionAmount currencyID="{currency}">{payable_usd}</cbc:LineExtensionAmount>
    <cbc:TaxExclusiveAmount currencyID="{currency}">{payable_usd}</cbc:TaxExclusiveAmount>
    <cbc:TaxInclusiveAmount currencyID="{currency}">{payable_usd}</cbc:TaxInclusiveAmount>
    <cbc:PayableAmount currencyID="{currency}">{payable_usd}</cbc:PayableAmount>
  </cac:LegalMonetaryTotal>
  <cac:InvoiceLine>
    <cbc:ID>1</cbc:ID>
    <cbc:InvoicedQuantity unitCode="KGM">{invoiced_kg}</cbc:InvoicedQuantity>
    <cbc:LineExtensionAmount currencyID="{currency}">{payable_usd}</cbc:LineExtensionAmount>
    <cac:Item><cbc:Name>Soguk Haddelenmis Rulo Sac Navlun</cbc:Name></cac:Item>
  </cac:InvoiceLine>
</Invoice>"""


def make_receipt_xml(
    received_kg: str = "24000.000",
    short_kg: str = "0.000",
    rejected_kg: str = "0.000",
    note: str = "Teslimat hasarsiz ve eksiksiz tamamlandi.",
    despatch_ref: str = "IRS2026000000001",
    customer_vkn: str = "",
) -> str:
    cust_block = (
        f"""<cac:DeliveryCustomerParty>
    <cac:Party>
      <cac:PartyIdentification>
        <cbc:ID schemeID="VKN">{customer_vkn}</cbc:ID>
      </cac:PartyIdentification>
    </cac:Party>
  </cac:DeliveryCustomerParty>"""
        if customer_vkn
        else ""
    )
    return f"""<?xml version="1.0" encoding="UTF-8"?>
<ReceiptAdvice xmlns="urn:oasis:names:specification:ubl:schema:xsd:ReceiptAdvice-2"
               xmlns:cac="urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2"
               xmlns:cbc="urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2">
  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>
  <cbc:CustomizationID>TR1.2.1</cbc:CustomizationID>
  <cbc:ProfileID>TEMELIRSALIYE</cbc:ProfileID>
  <cbc:ID>TES2026000000001</cbc:ID>
  <cbc:UUID>{RECEIPT_UUID}</cbc:UUID>
  <cbc:IssueDate>2026-11-30</cbc:IssueDate>
  <cbc:IssueTime>13:05:00+03:00</cbc:IssueTime>
  <cbc:Note>{note}</cbc:Note>
  <cac:DespatchDocumentReference>
    <cbc:ID>{despatch_ref}</cbc:ID>
  </cac:DespatchDocumentReference>
  {cust_block}
  <cac:Shipment>
    <cbc:ID>SHP-2026-6198F1</cbc:ID>
    <cbc:GrossWeightMeasure unitCode="KGM">{received_kg}</cbc:GrossWeightMeasure>
    <cac:Delivery>
      <cbc:ActualDeliveryDate>2026-11-30</cbc:ActualDeliveryDate>
      <cbc:ActualDeliveryTime>13:00:00+03:00</cbc:ActualDeliveryTime>
    </cac:Delivery>
  </cac:Shipment>
  <cac:ReceiptLine>
    <cbc:ID>1</cbc:ID>
    <cbc:ReceivedQuantity unitCode="KGM">{received_kg}</cbc:ReceivedQuantity>
    <cbc:ShortQuantity unitCode="KGM">{short_kg}</cbc:ShortQuantity>
    <cbc:RejectedQuantity unitCode="KGM">{rejected_kg}</cbc:RejectedQuantity>
    <cac:Item><cbc:Name>Soguk Haddelenmis Rulo Sac</cbc:Name></cac:Item>
  </cac:ReceiptLine>
</ReceiptAdvice>"""


class TestUBLTRProofGateEvidenceBridge(unittest.TestCase):
    def setUp(self) -> None:
        self.contract = ShipmentContractSpec(
            shipment_id="SHP-2026-6198F1",
            contracted_weight_kg=Decimal("24000.000"),
            agreed_rate_per_ton_usd=Decimal("50.00"),
            platform_fee_bps=800,
            sla_deadline_utc=datetime(2026, 11, 30, 11, 0, tzinfo=timezone.utc),
            destination_lat=40.7833,
            destination_lon=29.5333,
            geofence_radius_m=500.0,
        )

    def test_01_clean_3way_reconciliation_and_merkle_proof(self) -> None:
        ev = build_three_way_evidence(
            contract=self.contract,
            despatch_xml=make_despatch_xml(),
            invoice_xml=make_invoice_xml(payable_usd="1200.00"),
            receipt_xml=make_receipt_xml(),
            gps_pod=GPSTelemetryProof(
                ping_lat=40.7835,
                ping_lon=29.5335,
                ping_timestamp_utc=datetime(2026, 11, 30, 10, 0, tzinfo=timezone.utc),
                weighbridge_kg=Decimal("24000.000"),
            ),
        )
        self.assertEqual(ev.status, "TAM_MUTABAKAT_ONAYLANDI")
        self.assertEqual(ev.escrow_total_micro_usd, 1_200_000_000)
        self.assertEqual(ev.platform_fee_micro_usd, 96_000_000)
        self.assertEqual(ev.carrier_payout_micro_usd, 1_104_000_000)
        self.assertEqual(ev.conservation_delta_micro_usd, 0)
        self.assertTrue(ev.proofgate_receipt_id.startswith("PGUBL3W-"))
        ok, msg = verify_three_way_evidence_proof(ev)
        self.assertTrue(ok, msg)

    def test_02_synthesized_receipt_when_only_despatch_and_invoice_given(self) -> None:
        ev = build_three_way_evidence(
            contract=self.contract,
            despatch_xml=make_despatch_xml(weight_val="24.000", weight_unit="TNE"),
            invoice_xml=make_invoice_xml(payable_usd="1200.00"),
            receipt_xml=None,
        )
        self.assertEqual(ev.status, "TAM_MUTABAKAT_ONAYLANDI")
        self.assertEqual(ev.dispatched_weight_mg, 24_000_000_000)
        self.assertEqual(ev.accepted_weight_mg, 24_000_000_000)
        ok, msg = verify_three_way_evidence_proof(ev)
        self.assertTrue(ok, msg)

    def test_03_shortage_and_damage_cmr_reserve_conservation(self) -> None:
        ev = build_three_way_evidence(
            contract=self.contract,
            despatch_xml=make_despatch_xml(),
            invoice_xml=make_invoice_xml(payable_usd="1075.00", invoiced_kg="21500.000"),
            receipt_xml=make_receipt_xml(
                received_kg="22000.000",
                short_kg="2000.000",
                rejected_kg="500.000",
                note="Kantar farki 2000 kg eksik, ancak 500 kg rulo islak ve hasarli reddedildi.",
            ),
        )
        self.assertEqual(ev.status, "KISMI_HAKEDIS_HASAR_REZERVLI")
        self.assertEqual(ev.shortage_weight_mg, 2_500_000_000)
        self.assertEqual(ev.damaged_weight_mg, 500_000_000)
        self.assertEqual(ev.shortage_refund_micro_usd, 125_000_000)
        self.assertGreater(ev.dispute_reserve_micro_usd, 0)
        self.assertEqual(ev.conservation_delta_micro_usd, 0)
        ok, msg = verify_three_way_evidence_proof(ev)
        self.assertTrue(ok, msg)

    def test_04_invoice_overcharge_triggers_hold_and_locks_escrow(self) -> None:
        ev = build_three_way_evidence(
            contract=self.contract,
            despatch_xml=make_despatch_xml(),
            invoice_xml=make_invoice_xml(payable_usd="1350.00"),
            receipt_xml=make_receipt_xml(),
        )
        self.assertEqual(ev.status, "HOLD_INVOICE_OVERCHARGE")
        self.assertEqual(ev.carrier_payout_micro_usd, 0)
        self.assertEqual(
            ev.platform_fee_micro_usd + ev.dispute_reserve_micro_usd,
            ev.escrow_total_micro_usd,
        )
        ok, msg = verify_three_way_evidence_proof(ev)
        self.assertTrue(ok, msg)

    def test_05_tamper_detection_on_leaf_hash_root_and_conservation(self) -> None:
        ev = build_three_way_evidence(
            contract=self.contract,
            despatch_xml=make_despatch_xml(),
            invoice_xml=make_invoice_xml(payable_usd="1200.00"),
        )
        bad_leaf_ev = replace(
            ev,
            leaf_payloads_jcs=(
                ev.leaf_payloads_jcs[0],
                ev.leaf_payloads_jcs[1].replace("1200000000", "9999000000"),
                ev.leaf_payloads_jcs[2],
                ev.leaf_payloads_jcs[3],
            ),
        )
        ok1, msg1 = verify_three_way_evidence_proof(bad_leaf_ev)
        self.assertFalse(ok1)
        self.assertEqual(msg1, "ERR_LEAF_HASH_MISMATCH_1")

        bad_root_ev = replace(ev, merkle_root_sha256="00" * 32)
        ok2, msg2 = verify_three_way_evidence_proof(bad_root_ev)
        self.assertFalse(ok2)
        self.assertEqual(msg2, "ERR_AUDIT_PATH_INVALID_0")

        bad_cons_ev = replace(ev, carrier_payout_micro_usd=ev.carrier_payout_micro_usd + 1)
        ok3, msg3 = verify_three_way_evidence_proof(bad_cons_ev)
        self.assertFalse(ok3)
        self.assertEqual(msg3, "ERR_ESCROW_CONSERVATION_VIOLATION")

    def test_06_xxe_vkn_and_party_mismatch_rejections(self) -> None:
        xxe_xml = '<?xml version="1.0"?><!DOCTYPE foo [<!ENTITY xxe SYSTEM "file:///etc/passwd">]><Invoice/>'
        with self.assertRaises(UBLSecurityError):
            build_three_way_evidence(self.contract, make_despatch_xml(), xxe_xml)

        bad_vkn = SUPPLIER_VKN[:-1] + ("0" if SUPPLIER_VKN[-1] != "0" else "1")
        with self.assertRaises(UBLTaxIdError):
            build_three_way_evidence(
                self.contract,
                make_despatch_xml(supplier_vkn=bad_vkn),
                make_invoice_xml(),
            )

        with self.assertRaises(ValueError):
            build_three_way_evidence(
                self.contract,
                make_despatch_xml(),
                make_invoice_xml(supplier_vkn=CUSTOMER_VKN),
            )

        with self.assertRaises(UBLSchemaError):
            build_three_way_evidence(
                self.contract,
                make_despatch_xml(),
                make_invoice_xml(currency="EUR"),
            )

    def test_07_cve_2012_2459_merkle_domain_separation_and_kural3(self) -> None:
        h_a = rfc6962_leaf_hash('{"id":1}')
        h_b = rfc6962_leaf_hash('{"id":2}')
        root_3 = rfc6962_merkle_tree_hash([h_a, h_b, h_a])
        root_4_dup = rfc6962_merkle_tree_hash([h_a, h_b, h_a, h_a])
        self.assertNotEqual(root_3, root_4_dup)
        for idx in range(3):
            path = build_rfc6962_audit_path([h_a, h_b, h_a], idx)
            self.assertTrue(verify_rfc6962_audit_path([h_a, h_b, h_a][idx], path, root_3))
        with self.assertRaises(ValueError):
            rfc8785_jcs({"bad": "price " + chr(36) + "10"})

    def test_08_receipt_advice_hardened_expat_pi_and_vkn_guard(self) -> None:
        pi_receipt = (
            '<?xml version="1.0" encoding="UTF-8"?>'
            '<?xml-stylesheet type="text/xsl" href="http://attacker.invalid/r.xsl"?>'
            + make_receipt_xml().split("?>", 1)[1]
        )
        with self.assertRaises(UBLSecurityError):
            build_three_way_evidence(
                self.contract,
                make_despatch_xml(),
                make_invoice_xml(payable_usd="1200.00"),
                receipt_xml=pi_receipt,
            )

        with self.assertRaises(UBLTaxIdError):
            build_three_way_evidence(
                self.contract,
                make_despatch_xml(),
                make_invoice_xml(payable_usd="1200.00"),
                receipt_xml=make_receipt_xml(customer_vkn="9876543210"),
            )


if __name__ == "__main__":
    unittest.main()
