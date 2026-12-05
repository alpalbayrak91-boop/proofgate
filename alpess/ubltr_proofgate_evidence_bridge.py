#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Alpess GIB UBL-TR 2.1 Invoice/DespatchAdvice -> ThreeWayEvidence & ProofGate Merkle Tree Bridge.

Task ID       : IS-AALPESS-6198F1
Package       : SAAT-taylanyaylan-202611302020
Topic         : KONU-9-MIKRO-URUN-KREDI / DünyaLab Bilim
Cross-Findings: BLG-63619F21, BLG-11485CF9, BLG-81F11F44
Currency      : Strictly USD / integer micro_usd (1 USD = 1_000_000 micro_usd, zero chr(36))

Provides:
  1. Deterministic conversion of GIB UBL-TR 2.1 Invoice (e-Fatura), DespatchAdvice
     (e-Irsaliye), and optional ReceiptAdvice (e-Irsaliye Yaniti) XML documents into
     an immutable `ThreeWayEvidence` object using C-level Expat security hardening
     (`alpess.ubltr_21_xxe_vkn_tckn_guard`) and 3-way escrow conservation
     (`alpess.alpess_ubltr_reconcile`).
  2. RFC 8785 JCS canonicalization and RFC 6962 domain-separated Merkle Tree (`0x00`
     leaf prefix, `0x01` internal node prefix) over 4 deterministic leaves:
       - Leaf 0: DespatchAdvice canonical digest & line/weight summary
       - Leaf 1: Invoice canonical digest, VKN/TCKN identity & micro-USD totals
       - Leaf 2: ReceiptAdvice / POD delivery & damage summary
       - Leaf 3: 3-Way Escrow Conservation & CMR Art. 23/25 settlement vector
  3. Inclusion proof (`build_rfc6962_audit_path`, `verify_rfc6962_audit_path`) and
     full bundle verification (`verify_three_way_evidence_proof`) compatible with
     ProofGate and Muhur offline receipts (`PGUBL3W-<12HEX>`).
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal
import hashlib
import json
import math
from typing import Any, Dict, List, Optional, Sequence, Tuple

from alpess.alpess_ubltr_reconcile import (
    GPSTelemetryProof,
    ParsedUBLDocument,
    ShipmentContractSpec,
    ThreeWayReconciliationResult,
    parse_ubl_tr_xml,
    reconcile_three_way,
    usd_to_micro,
)
from alpess.ubltr_21_xxe_vkn_tckn_guard import (
    ParsedUBLTRDocument,
    parse_and_validate_ubl_tr,
)


def rfc8785_jcs(value: Any) -> str:
    """Deterministic RFC 8785 JSON Canonicalization Scheme serializer (0 chr(36) enforced)."""
    if value is None:
        return "null"
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError("RFC 8785 forbids NaN/Infinity")
        return json.dumps(0 if value == 0.0 else value)
    if isinstance(value, str):
        if chr(36) in value:
            raise ValueError("KURAL-3 violation: chr(36) forbidden in JCS string")
        return json.dumps(value, ensure_ascii=False)
    if isinstance(value, (list, tuple)):
        return "[" + ",".join(rfc8785_jcs(item) for item in value) + "]"
    if isinstance(value, dict):
        parts: List[str] = []
        for k in sorted(value.keys()):
            if not isinstance(k, str):
                raise TypeError(f"RFC 8785 object keys must be str, got {type(k)}")
            if chr(36) in k:
                raise ValueError("KURAL-3 violation: chr(36) forbidden in JCS key")
            parts.append(json.dumps(k, ensure_ascii=False) + ":" + rfc8785_jcs(value[k]))
        return "{" + ",".join(parts) + "}"
    raise TypeError(f"Unsupported JCS type: {type(value)}")


def rfc6962_leaf_hash(canonical_leaf_jcs: str) -> str:
    """RFC 6962 Section 2.1 leaf hash: SHA-256(0x00 || utf8(canonical_leaf_jcs))."""
    if chr(36) in canonical_leaf_jcs:
        raise ValueError("KURAL-3 violation: chr(36) in leaf payload")
    return hashlib.sha256(b"\x00" + canonical_leaf_jcs.encode("utf-8")).hexdigest()


def rfc6962_node_hash(left_hex: str, right_hex: str) -> str:
    """RFC 6962 Section 2.1 internal node hash: SHA-256(0x01 || left_bytes || right_bytes)."""
    left_b = bytes.fromhex(left_hex)
    right_b = bytes.fromhex(right_hex)
    if len(left_b) != 32 or len(right_b) != 32:
        raise ValueError("Merkle child hashes must be 32-byte SHA-256 digests")
    return hashlib.sha256(b"\x01" + left_b + right_b).hexdigest()


def rfc6962_merkle_tree_hash(leaf_hashes_hex: Sequence[str]) -> str:
    """RFC 6962 MTH over pre-hashed leaf hex digests (CVE-2012-2459 domain-separated)."""
    n = len(leaf_hashes_hex)
    if n == 0:
        return hashlib.sha256(b"").hexdigest()
    if n == 1:
        b0 = bytes.fromhex(leaf_hashes_hex[0])
        if len(b0) != 32:
            raise ValueError("Invalid 32-byte leaf digest")
        return leaf_hashes_hex[0]
    k = 1
    while (k << 1) < n:
        k <<= 1
    left_root = rfc6962_merkle_tree_hash(leaf_hashes_hex[:k])
    right_root = rfc6962_merkle_tree_hash(leaf_hashes_hex[k:])
    return rfc6962_node_hash(left_root, right_root)


@dataclass(frozen=True)
class MerkleSiblingStep:
    direction: str  # "LEFT" (sibling is on the left) or "RIGHT" (sibling is on the right)
    sibling_hash_sha256: str


def build_rfc6962_audit_path(
    leaf_hashes_hex: Sequence[str],
    leaf_index: int,
) -> Tuple[MerkleSiblingStep, ...]:
    """Builds RFC 6962 Section 2.1.1 Merkle audit path for `leaf_index` in `0..n-1`."""
    n = len(leaf_hashes_hex)
    if not (0 <= leaf_index < n):
        raise IndexError(f"leaf_index {leaf_index} out of range for {n} leaves")
    if n == 1:
        return ()
    k = 1
    while (k << 1) < n:
        k <<= 1
    if leaf_index < k:
        sub_path = build_rfc6962_audit_path(leaf_hashes_hex[:k], leaf_index)
        right_root = rfc6962_merkle_tree_hash(leaf_hashes_hex[k:])
        return sub_path + (MerkleSiblingStep(direction="RIGHT", sibling_hash_sha256=right_root),)
    sub_path = build_rfc6962_audit_path(leaf_hashes_hex[k:], leaf_index - k)
    left_root = rfc6962_merkle_tree_hash(leaf_hashes_hex[:k])
    return sub_path + (MerkleSiblingStep(direction="LEFT", sibling_hash_sha256=left_root),)


def verify_rfc6962_audit_path(
    leaf_hash_hex: str,
    audit_path: Sequence[MerkleSiblingStep],
    expected_root_hex: str,
) -> bool:
    """Verifies an RFC 6962 inclusion proof from leaf hash up to expected Merkle root."""
    try:
        if len(bytes.fromhex(leaf_hash_hex)) != 32:
            return False
        if len(bytes.fromhex(expected_root_hex)) != 32:
            return False
        cur = leaf_hash_hex.lower()
        for step in audit_path:
            if step.direction == "RIGHT":
                cur = rfc6962_node_hash(cur, step.sibling_hash_sha256)
            elif step.direction == "LEFT":
                cur = rfc6962_node_hash(step.sibling_hash_sha256, cur)
            else:
                return False
        return cur == expected_root_hex.lower()
    except (ValueError, TypeError):
        return False


@dataclass(frozen=True)
class ThreeWayEvidence:
    shipment_id: str
    status: str
    hold_reasons: Tuple[str, ...]
    despatch_id: str
    despatch_uuid_ettn: str
    despatch_xml_sha256: str
    invoice_id: str
    invoice_uuid_ettn: str
    invoice_xml_sha256: str
    receipt_id: str
    receipt_uuid_ettn: str
    receipt_xml_sha256: str
    supplier_tax_scheme: str
    supplier_tax_id: str
    customer_tax_scheme: str
    customer_tax_id: str
    dispatched_weight_mg: int
    accepted_weight_mg: int
    shortage_weight_mg: int
    damaged_weight_mg: int
    invoiced_payable_micro_usd: int
    expected_billable_micro_usd: int
    escrow_total_micro_usd: int
    platform_fee_micro_usd: int
    shortage_refund_micro_usd: int
    sla_refund_micro_usd: int
    dispute_reserve_micro_usd: int
    carrier_payout_micro_usd: int
    conservation_delta_micro_usd: int
    leaf_payloads_jcs: Tuple[str, str, str, str]
    leaf_hashes_sha256: Tuple[str, str, str, str]
    merkle_root_sha256: str
    proofgate_receipt_id: str

    def get_inclusion_proof(self, leaf_index: int) -> Tuple[MerkleSiblingStep, ...]:
        return build_rfc6962_audit_path(self.leaf_hashes_sha256, leaf_index)

    def to_canonical_dict(self) -> Dict[str, Any]:
        return {
            "accepted_weight_mg": self.accepted_weight_mg,
            "carrier_payout_micro_usd": self.carrier_payout_micro_usd,
            "conservation_delta_micro_usd": self.conservation_delta_micro_usd,
            "customer_tax_id": f"{self.customer_tax_scheme}:{self.customer_tax_id}",
            "damaged_weight_mg": self.damaged_weight_mg,
            "despatch_id": self.despatch_id,
            "despatch_uuid_ettn": self.despatch_uuid_ettn,
            "despatch_xml_sha256": self.despatch_xml_sha256,
            "dispatched_weight_mg": self.dispatched_weight_mg,
            "dispute_reserve_micro_usd": self.dispute_reserve_micro_usd,
            "escrow_total_micro_usd": self.escrow_total_micro_usd,
            "expected_billable_micro_usd": self.expected_billable_micro_usd,
            "hold_reasons": list(self.hold_reasons),
            "invoice_id": self.invoice_id,
            "invoice_uuid_ettn": self.invoice_uuid_ettn,
            "invoice_xml_sha256": self.invoice_xml_sha256,
            "invoiced_payable_micro_usd": self.invoiced_payable_micro_usd,
            "leaf_hashes_sha256": list(self.leaf_hashes_sha256),
            "merkle_root_sha256": self.merkle_root_sha256,
            "platform_fee_micro_usd": self.platform_fee_micro_usd,
            "proofgate_receipt_id": self.proofgate_receipt_id,
            "receipt_id": self.receipt_id,
            "receipt_uuid_ettn": self.receipt_uuid_ettn,
            "receipt_xml_sha256": self.receipt_xml_sha256,
            "shipment_id": self.shipment_id,
            "shortage_refund_micro_usd": self.shortage_refund_micro_usd,
            "shortage_weight_mg": self.shortage_weight_mg,
            "sla_refund_micro_usd": self.sla_refund_micro_usd,
            "status": self.status,
            "supplier_tax_id": f"{self.supplier_tax_scheme}:{self.supplier_tax_id}",
        }


def _kg_to_mg(weight_kg: Decimal) -> int:
    return int((weight_kg * Decimal("1000000")).quantize(Decimal("1")))


def _synthesize_clean_receipt_from_despatch(despatch_doc: ParsedUBLDocument) -> ParsedUBLDocument:
    """Synthesizes a deterministic clean POD ReceiptAdvice when only DespatchAdvice + Invoice are supplied."""
    deliv_ts = despatch_doc.delivery_timestamp_utc or despatch_doc.despatch_timestamp_utc or despatch_doc.issue_timestamp_utc
    if deliv_ts is None:
        raise ValueError("DespatchAdvice must contain at least one timestamp for POD synthesis")
    synth_payload = f"SYNTH_RECEIPT|{despatch_doc.document_id}|{despatch_doc.uuid_ettn}|{despatch_doc.xml_sha256}"
    synth_sha = hashlib.sha256(synth_payload.encode("utf-8")).hexdigest()
    return ParsedUBLDocument(
        doc_type="ReceiptAdvice",
        ubl_version_id=despatch_doc.ubl_version_id or "2.1",
        customization_id=despatch_doc.customization_id or "TR1.2.1",
        profile_id="TEMELIRSALIYE",
        document_id=despatch_doc.document_id,
        uuid_ettn=despatch_doc.uuid_ettn,
        issue_timestamp_utc=deliv_ts,
        despatch_timestamp_utc=despatch_doc.despatch_timestamp_utc,
        delivery_timestamp_utc=deliv_ts,
        delivery_timestamp_source="SYNTHESIZED_FROM_DESPATCH",
        gross_weight_kg=despatch_doc.gross_weight_kg,
        net_weight_kg=despatch_doc.net_weight_kg,
        accepted_weight_kg=despatch_doc.gross_weight_kg,
        weight_derivation_mode="SYNTHESIZED_CLEAN_POD",
        supplier_vkn_tckn=despatch_doc.supplier_vkn_tckn,
        customer_vkn_tckn=despatch_doc.customer_vkn_tckn,
        carrier_vkn_tckn=despatch_doc.carrier_vkn_tckn,
        vehicle_plate=despatch_doc.vehicle_plate,
        despatch_reference_id=despatch_doc.document_id,
        order_reference_id=despatch_doc.order_reference_id,
        currency_code="USD",
        payable_amount_usd=None,
        damage=despatch_doc.damage,
        lines=despatch_doc.lines,
        schematron_warnings=(),
        xml_sha256=synth_sha,
    )


def build_three_way_evidence(
    contract: ShipmentContractSpec,
    despatch_xml: bytes | str,
    invoice_xml: bytes | str,
    receipt_xml: Optional[bytes | str] = None,
    gps_pod: Optional[GPSTelemetryProof] = None,
) -> ThreeWayEvidence:
    """Parses and validates UBL-TR 2.1 DespatchAdvice & Invoice XMLs, reconciles 3-way, and builds ProofGate Merkle Evidence."""
    # 1. Hardened Expat + VKN/TCKN + OASIS namespace validation on DespatchAdvice & Invoice
    guarded_despatch: ParsedUBLTRDocument = parse_and_validate_ubl_tr(despatch_xml, strict_usd_only=True)
    if guarded_despatch.document_type != "DespatchAdvice":
        raise ValueError(f"Expected DespatchAdvice XML, got {guarded_despatch.document_type}")

    guarded_invoice: ParsedUBLTRDocument = parse_and_validate_ubl_tr(invoice_xml, strict_usd_only=True)
    if guarded_invoice.document_type != "Invoice":
        raise ValueError(f"Expected Invoice XML, got {guarded_invoice.document_type}")

    if (
        guarded_despatch.supplier.scheme_id != guarded_invoice.supplier.scheme_id
        or guarded_despatch.supplier.tax_id != guarded_invoice.supplier.tax_id
    ):
        raise ValueError(
            f"SUPPLIER_TAX_ID_MISMATCH: Despatch {guarded_despatch.supplier.tax_id} != Invoice {guarded_invoice.supplier.tax_id}"
        )
    if (
        guarded_despatch.customer.scheme_id != guarded_invoice.customer.scheme_id
        or guarded_despatch.customer.tax_id != guarded_invoice.customer.tax_id
    ):
        raise ValueError(
            f"CUSTOMER_TAX_ID_MISMATCH: Despatch {guarded_despatch.customer.tax_id} != Invoice {guarded_invoice.customer.tax_id}"
        )

    # 2. Extract logistics & 3-way settlement fields
    despatch_doc = parse_ubl_tr_xml(despatch_xml)
    invoice_doc = parse_ubl_tr_xml(invoice_xml)
    if receipt_xml is not None:
        receipt_doc = parse_ubl_tr_xml(receipt_xml, reference_despatch_weight_kg=despatch_doc.gross_weight_kg)
    else:
        receipt_doc = _synthesize_clean_receipt_from_despatch(despatch_doc)

    recon: ThreeWayReconciliationResult = reconcile_three_way(
        contract=contract,
        despatch_xml_or_doc=despatch_doc,
        receipt_xml_or_doc=receipt_doc,
        invoice_xml_or_doc=invoice_doc,
        gps_pod=gps_pod,
    )

    assert guarded_invoice.payable_amount_micro_usd is not None
    invoiced_micro = guarded_invoice.payable_amount_micro_usd
    expected_billable_micro = usd_to_micro(recon.expected_billable_usd)

    dispatched_mg = _kg_to_mg(recon.dispatched_weight_kg)
    accepted_mg = _kg_to_mg(recon.accepted_weight_kg)
    shortage_mg = _kg_to_mg(recon.shortage_weight_kg)
    damaged_mg = _kg_to_mg(recon.damaged_weight_kg)

    # 3. Construct 4 deterministic RFC 8785 JCS leaves
    leaf0_despatch = rfc8785_jcs({
        "customer": f"{guarded_despatch.customer.scheme_id}:{guarded_despatch.customer.tax_id}",
        "dispatched_weight_mg": dispatched_mg,
        "doc_type": "DespatchAdvice",
        "document_id": guarded_despatch.document_id,
        "guard_merkle_leaf": guarded_despatch.merkle_leaf_sha256,
        "issue_date": guarded_despatch.issue_date,
        "line_count": guarded_despatch.line_count,
        "leaf_slot": 0,
        "profile_id": guarded_despatch.profile_id,
        "supplier": f"{guarded_despatch.supplier.scheme_id}:{guarded_despatch.supplier.tax_id}",
        "uuid_ettn": guarded_despatch.uuid_ettn,
        "xml_sha256": guarded_despatch.security_metrics.xml_sha256,
    })
    leaf1_invoice = rfc8785_jcs({
        "currency_code": "USD",
        "customer": f"{guarded_invoice.customer.scheme_id}:{guarded_invoice.customer.tax_id}",
        "doc_type": "Invoice",
        "document_id": guarded_invoice.document_id,
        "guard_merkle_leaf": guarded_invoice.merkle_leaf_sha256,
        "issue_date": guarded_invoice.issue_date,
        "leaf_slot": 1,
        "line_count": guarded_invoice.line_count,
        "line_extension_sum_micro_usd": guarded_invoice.line_extension_sum_micro_usd,
        "payable_amount_micro_usd": invoiced_micro,
        "profile_id": guarded_invoice.profile_id,
        "supplier": f"{guarded_invoice.supplier.scheme_id}:{guarded_invoice.supplier.tax_id}",
        "uuid_ettn": guarded_invoice.uuid_ettn,
        "xml_sha256": guarded_invoice.security_metrics.xml_sha256,
    })
    leaf2_receipt = rfc8785_jcs({
        "accepted_weight_mg": accepted_mg,
        "damage_severity": recon.damage_severity,
        "damaged_weight_mg": damaged_mg,
        "delivery_timestamp_utc": recon.delivery_timestamp_utc.isoformat(),
        "despatch_reference_id": receipt_doc.despatch_reference_id or "",
        "doc_type": "ReceiptAdvice",
        "document_id": receipt_doc.document_id,
        "has_damage_annotation": recon.has_damage_annotation,
        "leaf_slot": 2,
        "shortage_weight_mg": shortage_mg,
        "uuid_ettn": receipt_doc.uuid_ettn,
        "xml_sha256": receipt_doc.xml_sha256,
    })
    leaf3_settlement = rfc8785_jcs({
        "carrier_payout_micro_usd": recon.carrier_payout_micro_usd,
        "conservation_delta_micro_usd": recon.conservation_delta_micro_usd,
        "dispute_reserve_micro_usd": recon.dispute_reserve_micro_usd,
        "escrow_total_micro_usd": recon.escrow_total_micro_usd,
        "expected_billable_micro_usd": expected_billable_micro,
        "hold_reasons": list(recon.hold_reasons),
        "invoiced_payable_micro_usd": invoiced_micro,
        "leaf_slot": 3,
        "platform_fee_micro_usd": recon.platform_fee_micro_usd,
        "shipment_id": recon.shipment_id,
        "shortage_refund_micro_usd": recon.shortage_refund_micro_usd,
        "sla_refund_micro_usd": recon.sla_refund_micro_usd,
        "status": recon.status,
    })

    leaf_payloads = (leaf0_despatch, leaf1_invoice, leaf2_receipt, leaf3_settlement)
    leaf_hashes = (
        rfc6962_leaf_hash(leaf0_despatch),
        rfc6962_leaf_hash(leaf1_invoice),
        rfc6962_leaf_hash(leaf2_receipt),
        rfc6962_leaf_hash(leaf3_settlement),
    )
    merkle_root = rfc6962_merkle_tree_hash(leaf_hashes)
    receipt_id = "PGUBL3W-" + merkle_root[:12].upper()

    return ThreeWayEvidence(
        shipment_id=recon.shipment_id,
        status=recon.status,
        hold_reasons=recon.hold_reasons,
        despatch_id=guarded_despatch.document_id,
        despatch_uuid_ettn=guarded_despatch.uuid_ettn,
        despatch_xml_sha256=guarded_despatch.security_metrics.xml_sha256,
        invoice_id=guarded_invoice.document_id,
        invoice_uuid_ettn=guarded_invoice.uuid_ettn,
        invoice_xml_sha256=guarded_invoice.security_metrics.xml_sha256,
        receipt_id=receipt_doc.document_id,
        receipt_uuid_ettn=receipt_doc.uuid_ettn,
        receipt_xml_sha256=receipt_doc.xml_sha256,
        supplier_tax_scheme=guarded_despatch.supplier.scheme_id,
        supplier_tax_id=guarded_despatch.supplier.tax_id,
        customer_tax_scheme=guarded_despatch.customer.scheme_id,
        customer_tax_id=guarded_despatch.customer.tax_id,
        dispatched_weight_mg=dispatched_mg,
        accepted_weight_mg=accepted_mg,
        shortage_weight_mg=shortage_mg,
        damaged_weight_mg=damaged_mg,
        invoiced_payable_micro_usd=invoiced_micro,
        expected_billable_micro_usd=expected_billable_micro,
        escrow_total_micro_usd=recon.escrow_total_micro_usd,
        platform_fee_micro_usd=recon.platform_fee_micro_usd,
        shortage_refund_micro_usd=recon.shortage_refund_micro_usd,
        sla_refund_micro_usd=recon.sla_refund_micro_usd,
        dispute_reserve_micro_usd=recon.dispute_reserve_micro_usd,
        carrier_payout_micro_usd=recon.carrier_payout_micro_usd,
        conservation_delta_micro_usd=recon.conservation_delta_micro_usd,
        leaf_payloads_jcs=leaf_payloads,
        leaf_hashes_sha256=leaf_hashes,
        merkle_root_sha256=merkle_root,
        proofgate_receipt_id=receipt_id,
    )


def verify_three_way_evidence_proof(evidence: ThreeWayEvidence) -> Tuple[bool, str]:
    """Verifies all 4 RFC 6962 leaves, audit paths, Merkle root, receipt prefix, and micro-USD conservation."""
    if not isinstance(evidence, ThreeWayEvidence):
        return False, "ERR_NOT_THREE_WAY_EVIDENCE"
    if len(evidence.leaf_payloads_jcs) != 4 or len(evidence.leaf_hashes_sha256) != 4:
        return False, "ERR_LEAF_ARITY_NOT_4"
    for idx in range(4):
        payload = evidence.leaf_payloads_jcs[idx]
        if chr(36) in payload:
            return False, f"ERR_KURAL3_CHR36_IN_LEAF_{idx}"
        recomputed_leaf = rfc6962_leaf_hash(payload)
        if recomputed_leaf != evidence.leaf_hashes_sha256[idx]:
            return False, f"ERR_LEAF_HASH_MISMATCH_{idx}"
        path = evidence.get_inclusion_proof(idx)
        if not verify_rfc6962_audit_path(recomputed_leaf, path, evidence.merkle_root_sha256):
            return False, f"ERR_AUDIT_PATH_INVALID_{idx}"

    recomputed_root = rfc6962_merkle_tree_hash(evidence.leaf_hashes_sha256)
    if recomputed_root != evidence.merkle_root_sha256:
        return False, "ERR_MERKLE_ROOT_MISMATCH"
    expected_receipt = "PGUBL3W-" + recomputed_root[:12].upper()
    if evidence.proofgate_receipt_id != expected_receipt:
        return False, "ERR_RECEIPT_ID_MISMATCH"

    # Micro-USD conservation invariant check
    split_sum = (
        evidence.platform_fee_micro_usd
        + evidence.shortage_refund_micro_usd
        + evidence.sla_refund_micro_usd
        + evidence.dispute_reserve_micro_usd
        + evidence.carrier_payout_micro_usd
    )
    if split_sum != evidence.escrow_total_micro_usd or evidence.conservation_delta_micro_usd != 0:
        return False, "ERR_ESCROW_CONSERVATION_VIOLATION"
    if any(
        x < 0
        for x in (
            evidence.escrow_total_micro_usd,
            evidence.platform_fee_micro_usd,
            evidence.shortage_refund_micro_usd,
            evidence.sla_refund_micro_usd,
            evidence.dispute_reserve_micro_usd,
            evidence.carrier_payout_micro_usd,
        )
    ):
        return False, "ERR_NEGATIVE_ESCROW_COMPONENT"
    return True, "VERIFIED_OK"
