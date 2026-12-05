#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Alpess UBL-TR 2.1 Deterministic XML Parser, SBDH Envelope Unwrapper & 3-Way ERP/GPS Reconciliation Engine.

Task ID   : IS-AALPESS-22A51C / EYLEM-15365-12021350
Topic     : KONU-4-ONCU-ARGE-VITRIN x KONU-8-ALPESS-PLATFORM
Status    : DOGRULANDI (v1.3 — Expat Hardened XML + VKN/TCKN Check-Digit + XSW + SBDH + Kuramoto Gate)
Currency  : Strictly USD / integer micro_usd (1 USD = 1_000_000 micro_usd, zero chr(36))

Extracts deterministic logistics & financial fields from GIB UBL-TR 2.1 XML documents
(DespatchAdvice / e-Irsaliye, ReceiptAdvice / e-Irsaliye Yaniti, Invoice / e-Fatura),
including UN/CEFACT StandardBusinessDocument (SBDH) & GIB Package envelopes:
  1. C-level Expat hardened XML parsing (`parse_xml_hardened`) blocking XXE, DTD/ENTITY,
     Processing Instructions, XInclude, remote schemaLocation, NUL bytes, non-UTF-8/BOM
     smuggling, amplification bombs, and XSW foreign-namespace / duplicate-singleton spoofing,
  2. Official GIB VKN (10-digit mod-10/mod-9) & MERNIS TCKN (11-digit) check-digit
     verification (`validate_party_tax_id`) with ASCII-digit & cardinality=1 enforcement,
  3. Gross & accepted weight in kg (UN/CEFACT Rec 20 exact Decimal normalization),
  4. Negation-aware Turkish/English damage & shortage annotations (hasar ve eksik serhi),
  5. Timezone-normalized UTC delivery & despatch timestamps (TRT +03:00 default for naive),
  6. July 2026 GIB UBL-TR Schematron checks (16-char GIB ID, UUIDv4 ETTN,
     DespatchIdisSevkiyatNoCheck cross-reference, SBDH Sender/Receiver VKN integrity),
  7. Invoice-2 multi-line (InvoiceLine) mass and LineExtensionAmount cross-reconciliation,
  8. Interdisciplinary Kuramoto phase-coherence multi-sensor consensus gate (BLG-5CF75801),
and feeds them into `reconcile_three_way(...)` with exact micro-USD escrow conservation,
CMR Art. 23/29 (8.33 SDR/kg -> USD/kg) liability capping, GPS Haversine POD verification,
and closed-loop EWMA carrier reliability scoring.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import date, datetime, time, timedelta, timezone
from decimal import Decimal, InvalidOperation, ROUND_HALF_UP
import hashlib
import importlib.util
import math
from pathlib import Path
import re
import sys
from typing import Dict, List, Mapping, Optional, Sequence, Tuple
import uuid
import xml.etree.ElementTree as ET

try:
    from alpess.ubltr_21_xxe_vkn_tckn_guard import (
        MAX_ATTRS_PER_ELEM,
        MAX_XML_BYTES,
        MAX_XML_DEPTH,
        MAX_XML_ELEMENTS,
        UBLGuardError,
        UBLSchemaError as _GuardUBLSchemaError,
        UBLSecurityError as _GuardUBLSecurityError,
        UBLTaxIdError as _GuardUBLTaxIdError,
        XMLSecurityMetrics,
        parse_xml_hardened,
        validate_party_tax_id,
    )
except ImportError:
    try:
        from ubltr_21_xxe_vkn_tckn_guard import (  # type: ignore[no-redef]
            MAX_ATTRS_PER_ELEM,
            MAX_XML_BYTES,
            MAX_XML_DEPTH,
            MAX_XML_ELEMENTS,
            UBLGuardError,
            UBLSchemaError as _GuardUBLSchemaError,
            UBLSecurityError as _GuardUBLSecurityError,
            UBLTaxIdError as _GuardUBLTaxIdError,
            XMLSecurityMetrics,
            parse_xml_hardened,
            validate_party_tax_id,
        )
    except ImportError:
        _guard_path = Path(__file__).resolve().with_name("ubltr_21_xxe_vkn_tckn_guard.py")
        _guard_spec = importlib.util.spec_from_file_location(
            "_ubltr_21_xxe_vkn_tckn_guard", _guard_path
        )
        if _guard_spec is None or _guard_spec.loader is None:
            raise ImportError("Cannot load ubltr_21_xxe_vkn_tckn_guard companion module")
        _guard_mod = importlib.util.module_from_spec(_guard_spec)
        sys.modules[_guard_spec.name] = _guard_mod
        _guard_spec.loader.exec_module(_guard_mod)
        MAX_ATTRS_PER_ELEM = _guard_mod.MAX_ATTRS_PER_ELEM
        MAX_XML_BYTES = _guard_mod.MAX_XML_BYTES
        MAX_XML_DEPTH = _guard_mod.MAX_XML_DEPTH
        MAX_XML_ELEMENTS = _guard_mod.MAX_XML_ELEMENTS
        UBLGuardError = _guard_mod.UBLGuardError
        _GuardUBLSchemaError = _guard_mod.UBLSchemaError
        _GuardUBLSecurityError = _guard_mod.UBLSecurityError
        _GuardUBLTaxIdError = _guard_mod.UBLTaxIdError
        XMLSecurityMetrics = _guard_mod.XMLSecurityMetrics
        parse_xml_hardened = _guard_mod.parse_xml_hardened
        validate_party_tax_id = _guard_mod.validate_party_tax_id

try:
    from alpess.adr_1136_eirsaliye_precheck import (
        ADR1136ValidationError,
        ADR_1136_MULTIPLIERS,
        ADR_1136_POINT_LIMIT,
        Adr1136CargoItem,
        Adr1136PrecheckResult,
        CarrierPrecheckContext,
        EMPTY_UNCLEANED_HINT_RE,
        REC20_NOMINAL_FACTORS,
        TANK_OR_BULK_HINT_RE,
        compute_adr_1136_points,
        evaluate_eirsaliye_adr_1136_precheck,
        normalize_adr_class,
        normalize_un_code,
        parse_category_from_text_hint,
    )
except ImportError:
    try:
        from adr_1136_eirsaliye_precheck import (  # type: ignore[no-redef]
            ADR1136ValidationError,
            ADR_1136_MULTIPLIERS,
            ADR_1136_POINT_LIMIT,
            Adr1136CargoItem,
            Adr1136PrecheckResult,
            CarrierPrecheckContext,
            EMPTY_UNCLEANED_HINT_RE,
            REC20_NOMINAL_FACTORS,
            TANK_OR_BULK_HINT_RE,
            compute_adr_1136_points,
            evaluate_eirsaliye_adr_1136_precheck,
            normalize_adr_class,
            normalize_un_code,
            parse_category_from_text_hint,
        )
    except ImportError:
        _adr_path = Path(__file__).resolve().with_name("adr_1136_eirsaliye_precheck.py")
        _adr_spec = importlib.util.spec_from_file_location("_adr_1136_eirsaliye_precheck", _adr_path)
        if _adr_spec is None or _adr_spec.loader is None:
            raise ImportError("Cannot load adr_1136_eirsaliye_precheck companion module")
        _adr_mod = importlib.util.module_from_spec(_adr_spec)
        sys.modules[_adr_spec.name] = _adr_mod
        _adr_spec.loader.exec_module(_adr_mod)
        ADR1136ValidationError = _adr_mod.ADR1136ValidationError
        ADR_1136_MULTIPLIERS = _adr_mod.ADR_1136_MULTIPLIERS
        ADR_1136_POINT_LIMIT = _adr_mod.ADR_1136_POINT_LIMIT
        Adr1136CargoItem = _adr_mod.Adr1136CargoItem
        Adr1136PrecheckResult = _adr_mod.Adr1136PrecheckResult
        CarrierPrecheckContext = _adr_mod.CarrierPrecheckContext
        EMPTY_UNCLEANED_HINT_RE = _adr_mod.EMPTY_UNCLEANED_HINT_RE
        REC20_NOMINAL_FACTORS = _adr_mod.REC20_NOMINAL_FACTORS
        TANK_OR_BULK_HINT_RE = _adr_mod.TANK_OR_BULK_HINT_RE
        compute_adr_1136_points = _adr_mod.compute_adr_1136_points
        evaluate_eirsaliye_adr_1136_precheck = _adr_mod.evaluate_eirsaliye_adr_1136_precheck
        normalize_adr_class = _adr_mod.normalize_adr_class
        normalize_un_code = _adr_mod.normalize_un_code
        parse_category_from_text_hint = _adr_mod.parse_category_from_text_hint

MICRO_USD_PER_USD = Decimal("1000000")
CENT_QUANT = Decimal("0.01")
KG_QUANT = Decimal("0.001")
PCT_QUANT = Decimal("0.001")
TRT_TZ = timezone(timedelta(hours=3))

NS_DESPATCH = "urn:oasis:names:specification:ubl:schema:xsd:DespatchAdvice-2"
NS_RECEIPT = "urn:oasis:names:specification:ubl:schema:xsd:ReceiptAdvice-2"
NS_INVOICE = "urn:oasis:names:specification:ubl:schema:xsd:Invoice-2"
NS_CBC = "urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2"
NS_CAC = "urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2"
NS_EXT = "urn:oasis:names:specification:ubl:schema:xsd:CommonExtensionComponents-2"
NS_DSIG = "http://www.w3.org/2000/09/xmldsig#"

EXPECTED_ROOT_NS_BY_DOC_TYPE: Dict[str, str] = {
    "DespatchAdvice": NS_DESPATCH,
    "ReceiptAdvice": NS_RECEIPT,
    "Invoice": NS_INVOICE,
}

ALLOWED_UBL_PAYLOAD_NAMESPACES = frozenset({
    NS_DESPATCH,
    NS_RECEIPT,
    NS_INVOICE,
    NS_CBC,
    NS_CAC,
    NS_EXT,
    NS_DSIG,
})

ROOT_SINGLETON_TAGS: Tuple[str, ...] = (
    "UBLVersionID",
    "CustomizationID",
    "ProfileID",
    "ID",
    "UUID",
    "IssueDate",
    "IssueTime",
    "DocumentCurrencyCode",
    "DespatchSupplierParty",
    "DeliveryCustomerParty",
    "AccountingSupplierParty",
    "AccountingCustomerParty",
    "LegalMonetaryTotal",
    "Shipment",
)

MONETARY_TOTAL_SINGLETON_TAGS: Tuple[str, ...] = (
    "LineExtensionAmount",
    "TaxExclusiveAmount",
    "TaxInclusiveAmount",
    "PayableAmount",
)

SHIPMENT_SINGLETON_TAGS: Tuple[str, ...] = (
    "GrossWeightMeasure",
    "NetWeightMeasure",
    "Delivery",
)

DELIVERY_SINGLETON_TAGS: Tuple[str, ...] = (
    "ActualDeliveryDate",
    "ActualDeliveryTime",
    "CarrierParty",
    "Despatch",
)

DESPATCH_SINGLETON_TAGS: Tuple[str, ...] = (
    "ActualDespatchDate",
    "ActualDespatchTime",
)

LINE_SINGLETON_TAGS: Tuple[str, ...] = (
    "ID",
    "DeliveredQuantity",
    "ReceivedQuantity",
    "InvoicedQuantity",
    "ShortQuantity",
    "RejectedQuantity",
    "LineExtensionAmount",
    "Item",
    "Price",
)

AUXILIARY_GIB_PARTY_SCHEMES = frozenset({
    "MERSISNO",
    "TICARETSICILNO",
    "SUBENO",
    "MUSTERINO",
    "BAYINO",
    "ABONENO",
    "SAYACNO",
    "HIZMETNO",
    "EPDKNO",
    "TAPDKNO",
    "CIFTCINO",
    "IMALATCINO",
    "DOSYANO",
    "HASTANO",
    "KURUMNO",
    "GTIPNO",
})

# UN/CEFACT Recommendation 20 mass unit multipliers to kilograms (KGM)
MASS_UNIT_TO_KG: Dict[str, Decimal] = {
    "KGM": Decimal("1"),
    "KG": Decimal("1"),
    "TNE": Decimal("1000"),
    "TON": Decimal("1000"),
    "GRM": Decimal("0.001"),
    "GM": Decimal("0.001"),
    "MGM": Decimal("0.000001"),
    "LBR": Decimal("0.45359237"),
    "LB": Decimal("0.45359237"),
}

COUNT_UNIT_CODES = frozenset({"C62", "NIU", "EA", "PA", "PK", "BX", "CT", "DZN", "PAL"})

# GIB 16-character document ID pattern: 3 alphanumeric + 20YY + 9 digits (no chr(36) used; \Z anchors end)
GIB_DOC_ID_RE = re.compile(r"^[A-Z0-9]{3}20[0-9]{2}[0-9]{9}\Z")

TR_FOLD_MAP = str.maketrans({
    "ı": "i",
    "İ": "i",
    "I": "i",
    "ş": "s",
    "Ş": "s",
    "ğ": "g",
    "Ğ": "g",
    "ü": "u",
    "Ü": "u",
    "ö": "o",
    "Ö": "o",
    "ç": "c",
    "Ç": "c",
})

NEGATED_SAFE_WORDS = frozenset({
    "hasarsiz",
    "hasarsizdir",
    "eksiksiz",
    "eksiksizdir",
    "kusursuz",
    "kusursuzdur",
    "zararsiz",
    "arizasiz",
    "sorunsuz",
    "saglam",
    "tamdir",
    "intact",
    "undamaged",
})

POST_NEGATION_TOKENS = frozenset({
    "yok",
    "yoktur",
    "bulunmamaktadir",
    "bulunmadi",
    "gorulmedi",
    "rastlanmadi",
    "degil",
    "degildir",
    "olmadan",
    "olmaksizin",
})

PRE_NEGATION_TOKENS = frozenset({
    "no",
    "not",
    "without",
    "zero",
    "hicbir",
    "hic",
})

COLD_CHAIN_SEAL_PATTERNS: Tuple[str, ...] = (
    "soguk zincir",
    "isi ihlal",
    "sicaklik ihlal",
    "termograf",
    "muhur kirik",
    "muhur kopuk",
    "muhur bozuk",
    "seal broken",
    "seal tampered",
    "temp excursion",
    "temperature breach",
    "cold chain breach",
)

DAMAGE_STEMS: Tuple[str, ...] = (
    "hasar",
    "hasarli",
    "kirik",
    "ezik",
    "islak",
    "islanma",
    "islanmis",
    "yirtik",
    "delik",
    "bozuk",
    "curuk",
    "dokulme",
    "sizinti",
    "zayi",
    "reddedildi",
    "damaged",
    "broken",
    "crushed",
    "wet",
    "leaking",
    "spoiled",
    "contaminated",
)

SHORTAGE_STEMS: Tuple[str, ...] = (
    "eksik",
    "noksan",
    "kismi teslim",
    "kantar fark",
    "shortage",
    "missing",
    "short delivered",
)

STRUCTURED_DAMAGE_CODES = frozenset({
    "DAMAGED",
    "HASARLI",
    "KIRIK",
    "ISLANMA",
    "SOGUK_ZINCIR_IHLALI",
    "TEMP_BREACH",
    "SEAL_BROKEN",
    "MUHUR_BOZUK",
    "REJECTED_QUALITY",
})

STRUCTURED_SHORTAGE_CODES = frozenset({
    "SHORTAGE",
    "EKSIK",
    "NOKSAN",
    "MISSING",
    "PARTIAL_DELIVERY",
})


class UBLParseError(ValueError):
    """Base deterministic exception for UBL-TR XML validation or parsing failures."""


class UBLSecurityError(UBLParseError, _GuardUBLSecurityError):
    """Raised when XXE, DTD/ENTITY, PI, XInclude, XSW, non-UTF-8/BOM, or DoS bombs are detected."""

    def __init__(self, error_code: str, detail: str = "") -> None:
        if detail:
            _GuardUBLSecurityError.__init__(self, error_code, detail)
        else:
            _GuardUBLSecurityError.__init__(self, "UBL_SECURITY_ERROR", error_code)


class UBLTaxIdError(UBLParseError, _GuardUBLTaxIdError):
    """Raised when GIB VKN (10-digit mod-10/mod-9) or MERNIS TCKN (11-digit) validation fails."""

    def __init__(self, error_code: str, detail: str = "") -> None:
        if detail:
            _GuardUBLTaxIdError.__init__(self, error_code, detail)
        else:
            _GuardUBLTaxIdError.__init__(self, "UBL_TAX_ID_ERROR", error_code)


class UBLUnitError(UBLParseError):
    """Raised when an unsupported or non-convertible measurement unit is encountered."""


@dataclass(frozen=True)
class DamageAnnotation:
    has_damage: bool
    has_shortage: bool
    severity: str  # NONE, SHORTAGE_ONLY, CARGO_DAMAGE, COLD_CHAIN_OR_SEAL_BREACH, TOTAL_REJECTION
    reject_reason_codes: Tuple[str, ...]
    matched_clauses: Tuple[str, ...]
    raw_notes: Tuple[str, ...]
    rejected_weight_kg: Decimal
    short_weight_kg: Decimal


@dataclass(frozen=True)
class UBLLineSummary:
    line_id: str
    item_name: str
    delivered_or_received_qty: Decimal
    qty_unit_code: str
    short_qty: Decimal
    rejected_qty: Decimal
    line_gross_weight_kg: Optional[Decimal]
    reject_reason_code: Optional[str]
    notes: Tuple[str, ...]
    line_extension_amount_usd: Optional[Decimal] = None
    unit_price_usd: Optional[Decimal] = None
    adr_un_code: Optional[str] = None
    adr_hazard_class: Optional[str] = None
    adr_transport_category: Optional[int] = None
    adr_empty_uncleaned: bool = False


@dataclass(frozen=True)
class ParsedUBLDocument:
    doc_type: str  # DespatchAdvice, ReceiptAdvice, Invoice
    ubl_version_id: str
    customization_id: str
    profile_id: str
    document_id: str
    uuid_ettn: str
    issue_timestamp_utc: Optional[datetime]
    despatch_timestamp_utc: Optional[datetime]
    delivery_timestamp_utc: Optional[datetime]
    delivery_timestamp_source: str
    gross_weight_kg: Decimal
    net_weight_kg: Optional[Decimal]
    accepted_weight_kg: Decimal
    weight_derivation_mode: str
    supplier_vkn_tckn: Optional[str]
    customer_vkn_tckn: Optional[str]
    carrier_vkn_tckn: Optional[str]
    vehicle_plate: Optional[str]
    despatch_reference_id: Optional[str]
    order_reference_id: Optional[str]
    currency_code: Optional[str]
    payable_amount_usd: Optional[Decimal]
    damage: DamageAnnotation
    lines: Tuple[UBLLineSummary, ...]
    schematron_warnings: Tuple[str, ...]
    xml_sha256: str
    is_sbdh_wrapped: bool = False
    sbdh_sender_vkn: Optional[str] = None
    sbdh_receiver_vkn: Optional[str] = None
    sbdh_instance_id: Optional[str] = None


@dataclass(frozen=True)
class ShipmentContractSpec:
    shipment_id: str
    contracted_weight_kg: Decimal
    agreed_rate_per_ton_usd: Decimal
    escrow_total_usd: Optional[Decimal] = None
    platform_fee_bps: int = 800
    weight_tolerance_pct: Decimal = Decimal("0.500")
    sla_deadline_utc: Optional[datetime] = None
    sla_late_penalty_per_hour_usd: Decimal = Decimal("15.00")
    sla_max_penalty_bps: int = 1500
    declared_cargo_value_per_kg_usd: Decimal = Decimal("8.00")
    cmr_sdr_per_kg: Decimal = Decimal("8.33")
    sdr_to_usd_rate: Decimal = Decimal("1.343337")
    wilful_misconduct_cmr29: bool = False
    destination_lat: Optional[float] = None
    destination_lon: Optional[float] = None
    geofence_radius_m: float = 500.0
    gps_time_skew_tolerance_min: float = 45.0
    prior_carrier_ewma: float = 0.90
    min_pod_phase_coherence_bps: int = 5000


@dataclass(frozen=True)
class GPSTelemetryProof:
    ping_lat: float
    ping_lon: float
    ping_timestamp_utc: datetime
    weighbridge_kg: Optional[Decimal] = None


@dataclass(frozen=True)
class ThreeWayReconciliationResult:
    shipment_id: str
    status: str
    hold_reasons: Tuple[str, ...]
    despatch_id: str
    receipt_id: str
    invoice_id: Optional[str]
    contracted_weight_kg: Decimal
    dispatched_weight_kg: Decimal
    accepted_weight_kg: Decimal
    shortage_weight_kg: Decimal
    shortage_ratio_pct: Decimal
    damaged_weight_kg: Decimal
    has_damage_annotation: bool
    damage_severity: str
    delivery_timestamp_utc: datetime
    sla_delay_hours: Decimal
    gps_distance_m: Optional[float]
    gps_time_skew_min: Optional[float]
    cmr_cap_per_kg_usd: Decimal
    cmr_capped_claim_usd: Decimal
    expected_billable_usd: Decimal
    invoiced_amount_usd: Optional[Decimal]
    invoice_overcharge_usd: Decimal
    escrow_total_micro_usd: int
    platform_fee_micro_usd: int
    shortage_refund_micro_usd: int
    sla_refund_micro_usd: int
    dispute_reserve_micro_usd: int
    carrier_payout_micro_usd: int
    conservation_delta_micro_usd: int
    updated_carrier_ewma: float
    adjusted_arc_multiplier: float
    audit_hash_sha256: str
    pod_phase_coherence_bps: int = 10000

    def to_usd_summary_dict(self) -> Dict[str, object]:
        return {
            "shipment_id": self.shipment_id,
            "status": self.status,
            "hold_reasons": list(self.hold_reasons),
            "despatch_id": self.despatch_id,
            "receipt_id": self.receipt_id,
            "invoice_id": self.invoice_id,
            "contracted_weight_kg": str(self.contracted_weight_kg),
            "dispatched_weight_kg": str(self.dispatched_weight_kg),
            "accepted_weight_kg": str(self.accepted_weight_kg),
            "shortage_weight_kg": str(self.shortage_weight_kg),
            "shortage_ratio_pct": str(self.shortage_ratio_pct),
            "damaged_weight_kg": str(self.damaged_weight_kg),
            "has_damage_annotation": self.has_damage_annotation,
            "damage_severity": self.damage_severity,
            "delivery_timestamp_utc": self.delivery_timestamp_utc.isoformat(),
            "sla_delay_hours": str(self.sla_delay_hours),
            "cmr_cap_per_kg_usd": f"{self.cmr_cap_per_kg_usd} USD",
            "cmr_capped_claim_usd": f"{self.cmr_capped_claim_usd} USD",
            "expected_billable_usd": f"{self.expected_billable_usd} USD",
            "invoiced_amount_usd": (
                f"{self.invoiced_amount_usd} USD" if self.invoiced_amount_usd is not None else None
            ),
            "escrow_total_usd": f"{micro_to_usd_str(self.escrow_total_micro_usd)} USD",
            "platform_fee_usd": f"{micro_to_usd_str(self.platform_fee_micro_usd)} USD",
            "shortage_refund_usd": f"{micro_to_usd_str(self.shortage_refund_micro_usd)} USD",
            "sla_refund_usd": f"{micro_to_usd_str(self.sla_refund_micro_usd)} USD",
            "dispute_reserve_usd": f"{micro_to_usd_str(self.dispute_reserve_micro_usd)} USD",
            "carrier_payout_usd": f"{micro_to_usd_str(self.carrier_payout_micro_usd)} USD",
            "conservation_delta_micro_usd": self.conservation_delta_micro_usd,
            "updated_carrier_ewma": round(self.updated_carrier_ewma, 6),
            "adjusted_arc_multiplier": round(self.adjusted_arc_multiplier, 6),
            "pod_phase_coherence_bps": self.pod_phase_coherence_bps,
            "audit_hash_sha256": self.audit_hash_sha256,
        }


def usd_to_micro(amount_usd: Decimal) -> int:
    return int((amount_usd * MICRO_USD_PER_USD).quantize(Decimal("1"), rounding=ROUND_HALF_UP))


def micro_to_usd_str(micro_usd: int) -> str:
    val = (Decimal(micro_usd) / MICRO_USD_PER_USD).quantize(CENT_QUANT, rounding=ROUND_HALF_UP)
    return f"{val:.2f}"


def _namespace_uri(tag: str) -> str:
    if tag.startswith("{") and "}" in tag:
        return tag[1:tag.index("}")]
    return ""


def _local_name(tag: str) -> str:
    if "}" in tag:
        return tag.split("}", 1)[1]
    if ":" in tag:
        return tag.split(":", 1)[1]
    return tag


def _find_child(elem: Optional[ET.Element], local_target: str) -> Optional[ET.Element]:
    if elem is None:
        return None
    for child in elem:
        if _local_name(child.tag) == local_target:
            return child
    return None


def _find_children(elem: Optional[ET.Element], local_target: str) -> List[ET.Element]:
    if elem is None:
        return []
    return [child for child in elem if _local_name(child.tag) == local_target]


def _find_path(elem: Optional[ET.Element], path_parts: Sequence[str]) -> Optional[ET.Element]:
    cur = elem
    for part in path_parts:
        cur = _find_child(cur, part)
        if cur is None:
            return None
    return cur


def _find_text(elem: Optional[ET.Element], path_parts: Sequence[str]) -> Optional[str]:
    node = _find_path(elem, path_parts)
    if node is None or node.text is None:
        return None
    stripped = node.text.strip()
    return stripped if stripped else None


def _assert_singleton_children(parent: Optional[ET.Element], singleton_locals: Sequence[str], scope: str) -> None:
    if parent is None:
        return
    counts: Dict[str, int] = {}
    target_set = frozenset(singleton_locals)
    for child in parent:
        lname = _local_name(child.tag)
        if lname in target_set:
            counts[lname] = counts.get(lname, 0) + 1
            if counts[lname] > 1:
                raise UBLSecurityError(
                    "XSW_DUPLICATE_ELEMENT",
                    f"Duplicate singleton element {lname!r} under {scope}.",
                )


def _guard_ubl_xsw_surface(ubl_root: ET.Element) -> None:
    """Defends UBL-TR 2.1 payload against XML Signature Wrapping (XSW) foreign-namespace
    shadowing and duplicate-singleton element injection.
    """
    doc_type = _local_name(ubl_root.tag)
    root_ns = _namespace_uri(ubl_root.tag)
    expected_ns = EXPECTED_ROOT_NS_BY_DOC_TYPE.get(doc_type)
    if root_ns and expected_ns and root_ns != expected_ns:
        raise UBLSecurityError(
            "XSW_INVALID_ROOT_NAMESPACE",
            f"Unexpected namespace {root_ns!r} for {doc_type}; expected {expected_ns!r}.",
        )

    def _walk_non_extension(node: ET.Element) -> None:
        for child in node:
            lname = _local_name(child.tag)
            if lname in ("UBLExtensions", "Signature"):
                continue
            c_ns = _namespace_uri(child.tag)
            if root_ns and not c_ns:
                raise UBLSecurityError(
                    "XSW_EMPTY_NAMESPACE_ELEMENT",
                    f"Un-namespaced element {lname!r} (xmlns='') rejected inside {doc_type}.",
                )
            if c_ns and c_ns not in ALLOWED_UBL_PAYLOAD_NAMESPACES:
                raise UBLSecurityError(
                    "XSW_FOREIGN_NAMESPACE_ELEMENT",
                    f"Foreign namespace element {child.tag!r} rejected inside {doc_type}.",
                )
            _walk_non_extension(child)

    _walk_non_extension(ubl_root)
    _assert_singleton_children(ubl_root, ROOT_SINGLETON_TAGS, doc_type)
    _assert_singleton_children(
        _find_child(ubl_root, "LegalMonetaryTotal"),
        MONETARY_TOTAL_SINGLETON_TAGS,
        f"{doc_type}.LegalMonetaryTotal",
    )
    shipment_el = _find_child(ubl_root, "Shipment")
    _assert_singleton_children(shipment_el, SHIPMENT_SINGLETON_TAGS, f"{doc_type}.Shipment")
    delivery_el = (
        _find_child(shipment_el, "Delivery")
        if shipment_el is not None
        else _find_child(ubl_root, "Delivery")
    )
    _assert_singleton_children(delivery_el, DELIVERY_SINGLETON_TAGS, f"{doc_type}.Delivery")
    if delivery_el is not None:
        _assert_singleton_children(
            _find_child(delivery_el, "Despatch"),
            DESPATCH_SINGLETON_TAGS,
            f"{doc_type}.Delivery.Despatch",
        )
    for line_tag in ("DespatchLine", "ReceiptLine", "InvoiceLine"):
        for idx, line_el in enumerate(_find_children(ubl_root, line_tag), start=1):
            _assert_singleton_children(
                line_el, LINE_SINGLETON_TAGS, f"{doc_type}.{line_tag}[{idx}]"
            )


def _parse_decimal(raw: Optional[str], field_label: str) -> Decimal:
    if raw is None:
        raise UBLParseError(f"ERR_MISSING_NUMERIC_FIELD:{field_label}")
    cleaned = raw.strip()
    if "," in cleaned and "." not in cleaned:
        cleaned = cleaned.replace(",", ".")
    try:
        val = Decimal(cleaned)
    except InvalidOperation as exc:
        raise UBLParseError(f"ERR_INVALID_DECIMAL:{field_label}:{raw}") from exc
    if not val.is_finite():
        raise UBLParseError(f"ERR_NONFINITE_DECIMAL:{field_label}:{raw}")
    return val


def convert_mass_to_kg(value: Decimal, unit_code: Optional[str]) -> Decimal:
    code = (unit_code or "KGM").strip().upper()
    if code not in MASS_UNIT_TO_KG:
        raise UBLUnitError(f"ERR_UNSUPPORTED_WEIGHT_UNIT:{code}")
    if value < Decimal("0"):
        raise UBLParseError(f"ERR_NEGATIVE_WEIGHT:{value}")
    return (value * MASS_UNIT_TO_KG[code]).quantize(KG_QUANT, rounding=ROUND_HALF_UP)


def _decode_and_guard_xml(xml_input: bytes | str) -> Tuple[ET.Element, str]:
    """Parses and guards `xml_input` through C-level Expat `parse_xml_hardened`.

    Replaces legacy regex XXE checks and unhardened `ET.fromstring` with strict C-level
    Expat callback enforcement (`DOCTYPE`, `ENTITY`, external entity refs, notations,
    Processing Instructions, `xi:include`, remote `xsi:schemaLocation`, NUL bytes,
    UTF-8-only encoding/BOM policy, max size/depth/attribute/element/text bounds).
    Returns `(hardened_root_element, xml_sha256)`.
    """
    try:
        root, sec_metrics = parse_xml_hardened(xml_input)
    except _GuardUBLSecurityError as exc:
        raise UBLSecurityError(exc.error_code, exc.detail) from exc
    except _GuardUBLSchemaError as exc:
        raise UBLParseError(f"ERR_MALFORMED_XML:{exc.error_code}:{exc.detail}") from exc
    return root, sec_metrics.xml_sha256


def parse_ubl_datetime_utc(
    date_str: Optional[str],
    time_str: Optional[str],
    default_tz: timezone = TRT_TZ,
) -> Optional[datetime]:
    if not date_str:
        return None
    d_raw = date_str.strip()
    if len(d_raw) > 10 and (d_raw[10] in ("+", "-", "Z")):
        d_part = d_raw[:10]
    else:
        d_part = d_raw
    try:
        parsed_date = date.fromisoformat(d_part)
    except ValueError as exc:
        raise UBLParseError(f"ERR_INVALID_UBL_DATE:{date_str}") from exc

    if not time_str:
        dt = datetime.combine(parsed_date, time(0, 0, 0), tzinfo=default_tz)
        return dt.astimezone(timezone.utc)

    t_raw = time_str.strip()
    if t_raw.endswith("Z"):
        t_raw = t_raw[:-1] + "+00:00"
    try:
        parsed_time = time.fromisoformat(t_raw)
    except ValueError as exc:
        raise UBLParseError(f"ERR_INVALID_UBL_TIME:{time_str}") from exc

    if parsed_time.tzinfo is None:
        dt = datetime.combine(parsed_date, parsed_time, tzinfo=default_tz)
    else:
        dt = datetime.combine(parsed_date, parsed_time)
    return dt.astimezone(timezone.utc)


def _fold_tr(text: str) -> str:
    folded = text.translate(TR_FOLD_MAP).lower()
    folded = re.sub(r"[^a-z0-9\s]", " ", folded)
    return re.sub(r"\s+", " ", folded).strip()


def _clause_is_negated(tokens: Sequence[str], hit_start_idx: int, hit_end_idx: int) -> bool:
    pre_window = tokens[max(0, hit_start_idx - 3):hit_start_idx]
    post_window = tokens[hit_end_idx:min(len(tokens), hit_end_idx + 4)]
    if any(tok in PRE_NEGATION_TOKENS for tok in pre_window):
        return True
    if any(tok in POST_NEGATION_TOKENS for tok in post_window):
        return True
    return False


def classify_damage_and_shortage(
    raw_notes: Sequence[str],
    reject_reason_codes: Sequence[str],
    rejected_weight_kg: Decimal,
    short_weight_kg: Decimal,
    dispatched_or_total_kg: Decimal,
) -> DamageAnnotation:
    norm_codes = tuple(sorted({c.strip().upper() for c in reject_reason_codes if c and c.strip()}))
    has_damage = rejected_weight_kg > Decimal("0") or any(
        c in STRUCTURED_DAMAGE_CODES for c in norm_codes
    )
    has_shortage = short_weight_kg > Decimal("0") or any(
        c in STRUCTURED_SHORTAGE_CODES for c in norm_codes
    )
    cold_chain_or_seal = any(
        c in {"SOGUK_ZINCIR_IHLALI", "TEMP_BREACH", "SEAL_BROKEN", "MUHUR_BOZUK"}
        for c in norm_codes
    )
    matched_clauses: List[str] = []

    for note in raw_notes:
        clauses = re.split(r"[.;,\n]+|\b(?:ancak|fakat|lakin|ama|but|however)\b", note, flags=re.IGNORECASE)
        for clause in clauses:
            clause_clean = clause.strip()
            if not clause_clean:
                continue
            folded = _fold_tr(clause_clean)
            if not folded:
                continue
            tokens = folded.split()
            filtered_tokens = [t for t in tokens if t not in NEGATED_SAFE_WORDS]
            if not filtered_tokens:
                continue
            rejoined = " ".join(filtered_tokens)

            for cc_pat in COLD_CHAIN_SEAL_PATTERNS:
                if cc_pat in rejoined:
                    pat_tokens = cc_pat.split()
                    for idx in range(len(filtered_tokens) - len(pat_tokens) + 1):
                        if filtered_tokens[idx:idx + len(pat_tokens)] == pat_tokens:
                            if not _clause_is_negated(filtered_tokens, idx, idx + len(pat_tokens)):
                                cold_chain_or_seal = True
                                has_damage = True
                                matched_clauses.append(clause_clean)
                            break

            for idx, tok in enumerate(filtered_tokens):
                if any(tok == stem or tok.startswith(stem) for stem in DAMAGE_STEMS):
                    if tok not in NEGATED_SAFE_WORDS and not tok.endswith("siz") and not tok.endswith("suz"):
                        if not _clause_is_negated(filtered_tokens, idx, idx + 1):
                            has_damage = True
                            if clause_clean not in matched_clauses:
                                matched_clauses.append(clause_clean)

            for s_pat in SHORTAGE_STEMS:
                pat_tokens = s_pat.split()
                if len(pat_tokens) == 1:
                    stem = pat_tokens[0]
                    for idx, tok in enumerate(filtered_tokens):
                        if (tok == stem or tok.startswith(stem)) and not tok.endswith("siz"):
                            if not _clause_is_negated(filtered_tokens, idx, idx + 1):
                                has_shortage = True
                                if clause_clean not in matched_clauses:
                                    matched_clauses.append(clause_clean)
                elif s_pat in rejoined:
                    for idx in range(len(filtered_tokens) - len(pat_tokens) + 1):
                        if filtered_tokens[idx:idx + len(pat_tokens)] == pat_tokens:
                            if not _clause_is_negated(filtered_tokens, idx, idx + len(pat_tokens)):
                                has_shortage = True
                                if clause_clean not in matched_clauses:
                                    matched_clauses.append(clause_clean)

    if has_damage and dispatched_or_total_kg > Decimal("0") and rejected_weight_kg >= dispatched_or_total_kg:
        severity = "TOTAL_REJECTION"
    elif cold_chain_or_seal:
        severity = "COLD_CHAIN_OR_SEAL_BREACH"
    elif has_damage:
        severity = "CARGO_DAMAGE"
    elif has_shortage:
        severity = "SHORTAGE_ONLY"
    else:
        severity = "NONE"

    return DamageAnnotation(
        has_damage=has_damage,
        has_shortage=has_shortage,
        severity=severity,
        reject_reason_codes=norm_codes,
        matched_clauses=tuple(matched_clauses),
        raw_notes=tuple(n.strip() for n in raw_notes if n and n.strip()),
        rejected_weight_kg=rejected_weight_kg.quantize(KG_QUANT, rounding=ROUND_HALF_UP),
        short_weight_kg=short_weight_kg.quantize(KG_QUANT, rounding=ROUND_HALF_UP),
    )


def _extract_party_tax_id(party_container: Optional[ET.Element]) -> Optional[str]:
    """Extracts and validates GIB 10-digit VKN or 11-digit MERNIS TCKN via `validate_party_tax_id`.

    Enforces ASCII-only digits, official GIB VKN mod-10/mod-9 & MERNIS TCKN d10/d11
    check-digit verification, scheme integrity, and single-tax-ID cardinality per Party.
    """
    if party_container is None:
        return None
    parties = _find_children(party_container, "Party")
    if len(parties) > 1:
        raise UBLSecurityError("XSW_DUPLICATE_ELEMENT", "Duplicate cac:Party under party container.")
    if parties and (
        _find_children(party_container, "PartyIdentification")
        or _find_children(party_container, "PartyTaxScheme")
    ):
        raise UBLSecurityError(
            "XSW_MIXED_PARTY_WRAPPER",
            "Mixed direct PartyIdentification/PartyTaxScheme and inner cac:Party rejected.",
        )
    party = parties[0] if parties else party_container

    validated_tax_ids: List[Tuple[str, str]] = []
    for pid in _find_children(party, "PartyIdentification"):
        id_children = _find_children(pid, "ID")
        if len(id_children) > 1:
            raise UBLSecurityError(
                "XSW_DUPLICATE_ELEMENT",
                "Duplicate cbc:ID under cac:PartyIdentification.",
            )
        id_el = id_children[0] if id_children else None
        if id_el is None:
            continue
        raw_val = (id_el.text or "").strip()
        scheme = (id_el.attrib.get("schemeID") or "").strip().upper()
        if not scheme:
            if not raw_val:
                continue
            effective_scheme = "TCKN" if len(raw_val) == 11 else "VKN"
        elif scheme in ("VKN", "TCKN"):
            effective_scheme = scheme
        elif scheme in AUXILIARY_GIB_PARTY_SCHEMES:
            continue
        else:
            effective_scheme = scheme

        try:
            checked_scheme, checked_val = validate_party_tax_id(raw_val, effective_scheme)
        except _GuardUBLTaxIdError as exc:
            raise UBLTaxIdError(exc.error_code, exc.detail) from exc
        validated_tax_ids.append((checked_scheme, checked_val))

    if len(validated_tax_ids) > 1:
        raise UBLTaxIdError(
            "PARTY_TAX_ID_CARDINALITY",
            f"Party must declare at most 1 VKN/TCKN, found {len(validated_tax_ids)}.",
        )

    tax_scheme_ids: List[Tuple[str, str]] = []
    for pts in _find_children(party, "PartyTaxScheme"):
        cid_children = _find_children(pts, "CompanyID")
        if len(cid_children) > 1:
            raise UBLSecurityError(
                "XSW_DUPLICATE_ELEMENT",
                "Duplicate cbc:CompanyID under cac:PartyTaxScheme.",
            )
        cid_el = cid_children[0] if cid_children else None
        if cid_el is None:
            continue
        raw_cid = (cid_el.text or "").strip()
        cid_scheme = (cid_el.attrib.get("schemeID") or "").strip().upper()
        if not raw_cid and not cid_scheme:
            continue
        if cid_scheme in AUXILIARY_GIB_PARTY_SCHEMES:
            continue
        if cid_scheme in ("VKN", "TCKN"):
            eff_cid_scheme = cid_scheme
        elif not cid_scheme:
            eff_cid_scheme = "TCKN" if len(raw_cid) == 11 else "VKN"
        else:
            eff_cid_scheme = cid_scheme
        try:
            checked_cs, checked_cv = validate_party_tax_id(raw_cid, eff_cid_scheme)
        except _GuardUBLTaxIdError as exc:
            raise UBLTaxIdError(exc.error_code, exc.detail) from exc
        tax_scheme_ids.append((checked_cs, checked_cv))

    if len(tax_scheme_ids) > 1:
        raise UBLTaxIdError(
            "PARTY_TAX_ID_CARDINALITY",
            f"PartyTaxScheme must declare at most 1 VKN/TCKN, found {len(tax_scheme_ids)}.",
        )
    if validated_tax_ids and tax_scheme_ids and validated_tax_ids[0][1] != tax_scheme_ids[0][1]:
        raise UBLTaxIdError(
            "PARTY_TAX_SCHEME_MISMATCH",
            f"PartyIdentification ({validated_tax_ids[0][1]}) != PartyTaxScheme ({tax_scheme_ids[0][1]}).",
        )
    if validated_tax_ids:
        return validated_tax_ids[0][1]
    return tax_scheme_ids[0][1] if tax_scheme_ids else None


def _extract_sbdh_party_vkn(party_el: Optional[ET.Element]) -> Optional[str]:
    """Extracts and validates 10/11-digit VKN/TCKN from UN/CEFACT SBDH Sender or Receiver element."""
    if party_el is None:
        return None
    for ci in _find_children(party_el, "ContactInformation"):
        ctype = (_find_text(ci, ("ContactTypeIdentifier",)) or "").strip().upper()
        cval = (_find_text(ci, ("Contact",)) or "").strip()
        if ctype in ("VKN_TCKN", "VKN", "TCKN") and cval:
            scheme = ctype if ctype in ("VKN", "TCKN") else ("TCKN" if len(cval) == 11 else "VKN")
            try:
                _, checked_val = validate_party_tax_id(cval, scheme)
            except _GuardUBLTaxIdError as exc:
                raise UBLTaxIdError(exc.error_code, exc.detail) from exc
            return checked_val
    ident = (_find_text(party_el, ("Identifier",)) or "").strip()
    if ident.isascii() and ident.isdigit() and len(ident) in (10, 11):
        scheme = "TCKN" if len(ident) == 11 else "VKN"
        try:
            _, checked_val = validate_party_tax_id(ident, scheme)
        except _GuardUBLTaxIdError as exc:
            raise UBLTaxIdError(exc.error_code, exc.detail) from exc
        return checked_val
    vkn_match = re.search(r"\b([0-9]{10,11})\b", ident)
    if vkn_match:
        cand = vkn_match.group(1)
        scheme = "TCKN" if len(cand) == 11 else "VKN"
        try:
            _, checked_val = validate_party_tax_id(cand, scheme)
            return checked_val
        except _GuardUBLTaxIdError as exc:
            raise UBLTaxIdError(exc.error_code, exc.detail) from exc
    return None


def _unwrap_sbdh_or_package_root(
    root: ET.Element,
) -> Tuple[ET.Element, bool, Optional[str], Optional[str], Optional[str]]:
    """Unwraps UN/CEFACT StandardBusinessDocument (SBDH) or GIB Package/Envelope root."""
    top_name = _local_name(root.tag)
    if top_name in ("DespatchAdvice", "ReceiptAdvice", "Invoice"):
        return root, False, None, None, None

    if top_name not in ("StandardBusinessDocument", "Package", "Envelope", "ElementList"):
        raise UBLParseError(f"ERR_UNSUPPORTED_UBL_ROOT:{top_name}")

    sbdh_header = _find_child(root, "StandardBusinessDocumentHeader")
    sender_vkn = _extract_sbdh_party_vkn(_find_child(sbdh_header, "Sender"))
    receiver_vkn = _extract_sbdh_party_vkn(_find_child(sbdh_header, "Receiver"))
    instance_id = _find_text(sbdh_header, ("DocumentIdentification", "InstanceIdentifier"))

    payload_candidates = [
        elem
        for elem in root.iter()
        if elem is not root and _local_name(elem.tag) in ("DespatchAdvice", "ReceiptAdvice", "Invoice")
    ]
    if len(payload_candidates) > 1:
        raise UBLSecurityError(
            "XSW_DUPLICATE_UBL_PAYLOAD",
            f"Envelope {top_name} contains {len(payload_candidates)} UBL payloads; expected 1.",
        )
    if payload_candidates:
        return payload_candidates[0], True, sender_vkn, receiver_vkn, instance_id

    raise UBLParseError(f"ERR_SBDH_MISSING_UBL_PAYLOAD:{top_name}")


def parse_ubl_tr_xml(
    xml_input: bytes | str,
    reference_despatch_weight_kg: Optional[Decimal] = None,
) -> ParsedUBLDocument:
    """Deterministically parses GIB UBL-TR 2.1 DespatchAdvice, ReceiptAdvice, or Invoice XML
    (standalone or wrapped inside an UN/CEFACT StandardBusinessDocument / GIB Package envelope).
    """
    raw_root, xml_sha256 = _decode_and_guard_xml(xml_input)

    root, is_sbdh, sbdh_sender_vkn, sbdh_receiver_vkn, sbdh_instance_id = (
        _unwrap_sbdh_or_package_root(raw_root)
    )
    _guard_ubl_xsw_surface(root)
    doc_type = _local_name(root.tag)

    warnings: List[str] = []
    ubl_version = _find_text(root, ("UBLVersionID",)) or ""
    if ubl_version and ubl_version != "2.1":
        warnings.append(f"WARN_UBL_VERSION_NOT_2_1:{ubl_version}")

    customization_id = _find_text(root, ("CustomizationID",)) or ""
    if customization_id and not customization_id.startswith("TR1.2"):
        warnings.append(f"WARN_CUSTOMIZATION_ID:{customization_id}")

    profile_id = _find_text(root, ("ProfileID",)) or ""
    document_id = _find_text(root, ("ID",))
    if not document_id:
        raise UBLParseError("ERR_MISSING_DOCUMENT_ID")
    if not GIB_DOC_ID_RE.match(document_id):
        warnings.append(f"WARN_GIB_16CHAR_ID_FORMAT:{document_id}")

    uuid_ettn = _find_text(root, ("UUID",)) or ""
    if uuid_ettn:
        try:
            uuid.UUID(uuid_ettn)
        except ValueError:
            warnings.append(f"WARN_INVALID_UUID_ETTN:{uuid_ettn}")
    else:
        warnings.append("WARN_MISSING_UUID_ETTN")

    issue_ts = parse_ubl_datetime_utc(
        _find_text(root, ("IssueDate",)),
        _find_text(root, ("IssueTime",)),
    )

    despatch_ref_id = _find_text(root, ("DespatchDocumentReference", "ID"))
    if doc_type == "ReceiptAdvice":
        if not despatch_ref_id:
            warnings.append("ERR_SCHEMATRON_MISSING_DESPATCH_REF_ID")
        elif not GIB_DOC_ID_RE.match(despatch_ref_id):
            warnings.append(f"WARN_SCHEMATRON_DESPATCH_REF_FORMAT:{despatch_ref_id}")

    order_ref_id = _find_text(root, ("OrderReference", "ID"))

    supplier_vkn = (
        _extract_party_tax_id(_find_child(root, "DespatchSupplierParty"))
        or _extract_party_tax_id(_find_child(root, "AccountingSupplierParty"))
    )
    customer_vkn = (
        _extract_party_tax_id(_find_child(root, "DeliveryCustomerParty"))
        or _extract_party_tax_id(_find_child(root, "AccountingCustomerParty"))
    )

    shipment_el = _find_child(root, "Shipment")
    if shipment_el is None and doc_type == "Invoice":
        delivery_top = _find_child(root, "Delivery")
        shipment_el = _find_child(delivery_top, "Shipment") if delivery_top is not None else None
    else:
        delivery_top = None

    delivery_el = _find_child(shipment_el, "Delivery") if shipment_el is not None else delivery_top
    carrier_vkn = _extract_party_tax_id(_find_child(delivery_el, "CarrierParty"))
    plate = _find_text(
        shipment_el,
        ("ShipmentStage", "TransportMeans", "RoadTransport", "LicensePlateID"),
    )

    if is_sbdh and sbdh_sender_vkn:
        if doc_type in ("DespatchAdvice", "Invoice"):
            allowed_senders = {v for v in (supplier_vkn, carrier_vkn) if v}
            if allowed_senders and sbdh_sender_vkn not in allowed_senders:
                warnings.append(f"ERR_SBDH_SENDER_VKN_MISMATCH:{sbdh_sender_vkn}")
        elif doc_type == "ReceiptAdvice":
            if customer_vkn and sbdh_sender_vkn != customer_vkn:
                warnings.append(f"ERR_SBDH_SENDER_VKN_MISMATCH:{sbdh_sender_vkn}!={customer_vkn}")

    if is_sbdh and sbdh_receiver_vkn:
        if doc_type in ("DespatchAdvice", "Invoice"):
            if customer_vkn and sbdh_receiver_vkn != customer_vkn:
                warnings.append(f"ERR_SBDH_RECEIVER_VKN_MISMATCH:{sbdh_receiver_vkn}!={customer_vkn}")
        elif doc_type == "ReceiptAdvice":
            allowed_receivers = {v for v in (supplier_vkn, carrier_vkn) if v}
            if allowed_receivers and sbdh_receiver_vkn not in allowed_receivers:
                warnings.append(f"ERR_SBDH_RECEIVER_VKN_MISMATCH:{sbdh_receiver_vkn}")

    despatch_ts = parse_ubl_datetime_utc(
        _find_text(delivery_el, ("Despatch", "ActualDespatchDate")),
        _find_text(delivery_el, ("Despatch", "ActualDespatchTime")),
    )

    actual_deliv_date = _find_text(delivery_el, ("ActualDeliveryDate",))
    actual_deliv_time = _find_text(delivery_el, ("ActualDeliveryTime",))
    transit_end_date = _find_text(shipment_el, ("ShipmentStage", "TransitPeriod", "EndDate"))
    transit_end_time = _find_text(shipment_el, ("ShipmentStage", "TransitPeriod", "EndTime"))

    if actual_deliv_date:
        delivery_ts = parse_ubl_datetime_utc(actual_deliv_date, actual_deliv_time)
        delivery_source = "ACTUAL_DELIVERY_DATETIME"
    elif transit_end_date:
        delivery_ts = parse_ubl_datetime_utc(transit_end_date, transit_end_time)
        delivery_source = "TRANSIT_PERIOD_END"
    elif doc_type == "ReceiptAdvice" and issue_ts is not None:
        delivery_ts = issue_ts
        delivery_source = "RECEIPT_ISSUE_FALLBACK"
    else:
        delivery_ts = None
        delivery_source = "NOT_PRESENT"

    if despatch_ts is not None and delivery_ts is not None and delivery_ts < despatch_ts:
        raise UBLParseError(
            f"ERR_CHRONOLOGY_DELIVERY_BEFORE_DESPATCH:{delivery_ts.isoformat()}<{despatch_ts.isoformat()}"
        )

    raw_notes: List[str] = []
    for note_el in _find_children(root, "Note"):
        if note_el.text and note_el.text.strip():
            raw_notes.append(note_el.text.strip())
    if shipment_el is not None:
        hi = _find_text(shipment_el, ("HandlingInstructions",))
        if hi:
            raw_notes.append(hi)

    currency_code = _find_text(root, ("DocumentCurrencyCode",))

    line_tag = {
        "DespatchAdvice": "DespatchLine",
        "ReceiptAdvice": "ReceiptLine",
        "Invoice": "InvoiceLine",
    }[doc_type]
    qty_tag = {
        "DespatchAdvice": "DeliveredQuantity",
        "ReceiptAdvice": "ReceivedQuantity",
        "Invoice": "InvoicedQuantity",
    }[doc_type]

    lines: List[UBLLineSummary] = []
    reject_codes: List[str] = []
    line_gross_sum_kg = Decimal("0")
    has_any_line_gross = False
    line_mass_qty_sum_kg = Decimal("0")
    has_all_lines_mass_qty = True

    total_primary_qty = Decimal("0")
    total_short_qty = Decimal("0")
    total_rejected_qty = Decimal("0")
    short_mass_kg = Decimal("0")
    rejected_mass_kg = Decimal("0")
    line_ext_sum_usd = Decimal("0.00")
    has_any_line_ext_usd = False

    raw_line_elems = _find_children(root, line_tag)
    if not raw_line_elems:
        has_all_lines_mass_qty = False

    for idx, le in enumerate(raw_line_elems, start=1):
        lid = _find_text(le, ("ID",)) or str(idx)
        iname = _find_text(le, ("Item", "Name")) or f"ITEM-{lid}"
        q_el = _find_child(le, qty_tag)
        if q_el is not None and q_el.text:
            q_val = _parse_decimal(q_el.text, f"{line_tag}.{qty_tag}")
            q_unit = (q_el.attrib.get("unitCode") or "C62").strip().upper()
        else:
            q_val = Decimal("0")
            q_unit = "C62"

        total_primary_qty += q_val
        if q_unit in MASS_UNIT_TO_KG:
            line_mass_qty_sum_kg += convert_mass_to_kg(q_val, q_unit)
        else:
            has_all_lines_mass_qty = False

        sh_el = _find_child(le, "ShortQuantity")
        if sh_el is not None and sh_el.text:
            sh_val = _parse_decimal(sh_el.text, "ShortQuantity")
            sh_unit = (sh_el.attrib.get("unitCode") or q_unit).strip().upper()
            total_short_qty += sh_val
            if sh_unit in MASS_UNIT_TO_KG:
                short_mass_kg += convert_mass_to_kg(sh_val, sh_unit)
        else:
            sh_val = Decimal("0")

        rj_el = _find_child(le, "RejectedQuantity")
        if rj_el is not None and rj_el.text:
            rj_val = _parse_decimal(rj_el.text, "RejectedQuantity")
            rj_unit = (rj_el.attrib.get("unitCode") or q_unit).strip().upper()
            total_rejected_qty += rj_val
            if rj_unit in MASS_UNIT_TO_KG:
                rejected_mass_kg += convert_mass_to_kg(rj_val, rj_unit)
        else:
            rj_val = Decimal("0")

        l_gw_el = _find_path(le, ("Shipment", "GrossWeightMeasure"))
        if l_gw_el is None:
            l_gw_el = _find_path(le, ("Item", "GrossWeightMeasure"))
        if l_gw_el is None:
            l_gw_el = _find_path(le, ("Shipment", "GoodsItem", "GrossWeightMeasure"))
        if l_gw_el is not None and l_gw_el.text:
            l_gw_kg = convert_mass_to_kg(
                _parse_decimal(l_gw_el.text, "Line.GrossWeightMeasure"),
                l_gw_el.attrib.get("unitCode"),
            )
            line_gross_sum_kg += l_gw_kg
            has_any_line_gross = True
        else:
            l_gw_kg = None

        lea_el = _find_child(le, "LineExtensionAmount")
        if lea_el is not None and lea_el.text:
            lea_curr = (lea_el.attrib.get("currencyID") or currency_code or "USD").strip().upper()
            if lea_curr != "USD":
                raise UBLUnitError(f"ERR_NON_USD_CURRENCY_NOT_ALLOWED:{lea_curr}")
            line_ext_usd = _parse_decimal(lea_el.text, "LineExtensionAmount").quantize(
                CENT_QUANT, rounding=ROUND_HALF_UP
            )
            line_ext_sum_usd += line_ext_usd
            has_any_line_ext_usd = True
        else:
            line_ext_usd = None

        pr_el = _find_path(le, ("Price", "PriceAmount"))
        if pr_el is not None and pr_el.text:
            pr_curr = (pr_el.attrib.get("currencyID") or currency_code or "USD").strip().upper()
            if pr_curr != "USD":
                raise UBLUnitError(f"ERR_NON_USD_CURRENCY_NOT_ALLOWED:{pr_curr}")
            unit_price_usd = _parse_decimal(pr_el.text, "PriceAmount").quantize(
                CENT_QUANT, rounding=ROUND_HALF_UP
            )
        else:
            unit_price_usd = None

        r_code = _find_text(le, ("RejectReasonCode",))
        if r_code:
            reject_codes.append(r_code)

        l_notes: List[str] = []
        for r_reason in _find_children(le, "RejectReason"):
            if r_reason.text and r_reason.text.strip():
                l_notes.append(r_reason.text.strip())
                raw_notes.append(r_reason.text.strip())
        for ln_el in _find_children(le, "Note"):
            if ln_el.text and ln_el.text.strip():
                l_notes.append(ln_el.text.strip())
                raw_notes.append(ln_el.text.strip())

        haz_el = _find_path(le, ("Item", "HazardousItem"))
        adr_un_val: Optional[str] = None
        adr_cls_val: Optional[str] = None
        adr_cat_val: Optional[int] = None
        adr_emp_val = False
        if haz_el is not None:
            raw_un = _find_text(haz_el, ("UNDGCode",))
            raw_cls = _find_text(haz_el, ("HazardClassID",))
            if raw_un:
                adr_un_val = normalize_un_code(raw_un)
            if raw_cls:
                adr_cls_val = normalize_adr_class(raw_cls)
            for tag_cand in (
                "CategoryName",
                "TransportCategory",
                "EmergencyProceduresCode",
                "AdditionalInformation",
                "TechnicalName",
            ):
                parsed_cat = parse_category_from_text_hint(_find_text(haz_el, (tag_cand,)))
                if parsed_cat is not None:
                    adr_cat_val = parsed_cat
                    break
            if adr_cat_val is None:
                for n_txt in l_notes:
                    parsed_cat = parse_category_from_text_hint(n_txt)
                    if parsed_cat is not None:
                        adr_cat_val = parsed_cat
                        break
            haz_blob = " ".join(
                filter(
                    None,
                    [
                        iname,
                        _find_text(haz_el, ("AdditionalInformation",)),
                        _find_text(haz_el, ("TechnicalName",)),
                        *l_notes,
                    ],
                )
            )
            if EMPTY_UNCLEANED_HINT_RE.search(haz_blob):
                adr_emp_val = True

        lines.append(
            UBLLineSummary(
                line_id=lid,
                item_name=iname,
                delivered_or_received_qty=q_val,
                qty_unit_code=q_unit,
                short_qty=sh_val,
                rejected_qty=rj_val,
                line_gross_weight_kg=l_gw_kg,
                reject_reason_code=r_code,
                notes=tuple(l_notes),
                line_extension_amount_usd=line_ext_usd,
                unit_price_usd=unit_price_usd,
                adr_un_code=adr_un_val,
                adr_hazard_class=adr_cls_val,
                adr_transport_category=adr_cat_val,
                adr_empty_uncleaned=adr_emp_val,
            )
        )

    gw_el = _find_child(shipment_el, "GrossWeightMeasure") if shipment_el is not None else None
    if gw_el is None and shipment_el is not None:
        gw_el = _find_path(shipment_el, ("GoodsItem", "GrossWeightMeasure"))

    nw_el = _find_child(shipment_el, "NetWeightMeasure") if shipment_el is not None else None
    net_weight_kg = (
        convert_mass_to_kg(_parse_decimal(nw_el.text, "NetWeightMeasure"), nw_el.attrib.get("unitCode"))
        if (nw_el is not None and nw_el.text)
        else None
    )

    if gw_el is not None and gw_el.text:
        gross_weight_kg = convert_mass_to_kg(
            _parse_decimal(gw_el.text, "GrossWeightMeasure"),
            gw_el.attrib.get("unitCode"),
        )
        weight_mode = "HEADER_GROSS_WEIGHT_MEASURE"
        if has_any_line_gross and abs(gross_weight_kg - line_gross_sum_kg) > Decimal("0.050"):
            warnings.append(
                f"WARN_HEADER_LINE_WEIGHT_MISMATCH:{gross_weight_kg}!={line_gross_sum_kg}"
            )
    elif has_any_line_gross:
        gross_weight_kg = line_gross_sum_kg.quantize(KG_QUANT, rounding=ROUND_HALF_UP)
        weight_mode = "LINE_SHIPMENT_GROSS_SUM"
    elif has_all_lines_mass_qty:
        gross_weight_kg = (line_mass_qty_sum_kg + short_mass_kg + rejected_mass_kg).quantize(
            KG_QUANT, rounding=ROUND_HALF_UP
        )
        weight_mode = "LINE_QUANTITY_MASS_SUM"
    elif reference_despatch_weight_kg is not None and (
        total_primary_qty + total_short_qty + total_rejected_qty
    ) > Decimal("0"):
        gross_weight_kg = reference_despatch_weight_kg.quantize(KG_QUANT, rounding=ROUND_HALF_UP)
        weight_mode = "PROPORTIONAL_FROM_DESPATCH_REF"
    elif doc_type == "Invoice":
        gross_weight_kg = Decimal("0.000")
        weight_mode = "INVOICE_NO_WEIGHT_DECLARED"
    else:
        raise UBLParseError(f"ERR_MISSING_GROSS_WEIGHT:{doc_type}:{document_id}")

    denom_qty = total_primary_qty + total_short_qty + total_rejected_qty
    if short_mass_kg == Decimal("0") and total_short_qty > Decimal("0") and denom_qty > Decimal("0"):
        short_mass_kg = (gross_weight_kg * total_short_qty / denom_qty).quantize(
            KG_QUANT, rounding=ROUND_HALF_UP
        )
    if rejected_mass_kg == Decimal("0") and total_rejected_qty > Decimal("0") and denom_qty > Decimal("0"):
        rejected_mass_kg = (gross_weight_kg * total_rejected_qty / denom_qty).quantize(
            KG_QUANT, rounding=ROUND_HALF_UP
        )

    if doc_type == "ReceiptAdvice":
        if has_all_lines_mass_qty and weight_mode == "LINE_QUANTITY_MASS_SUM":
            accepted_weight_kg = line_mass_qty_sum_kg.quantize(KG_QUANT, rounding=ROUND_HALF_UP)
        elif weight_mode == "PROPORTIONAL_FROM_DESPATCH_REF" and denom_qty > Decimal("0"):
            accepted_weight_kg = (gross_weight_kg * total_primary_qty / denom_qty).quantize(
                KG_QUANT, rounding=ROUND_HALF_UP
            )
        elif gw_el is not None and gw_el.text:
            accepted_weight_kg = max(
                Decimal("0.000"),
                (gross_weight_kg - rejected_mass_kg).quantize(KG_QUANT, rounding=ROUND_HALF_UP),
            )
        else:
            accepted_weight_kg = max(
                Decimal("0.000"),
                (gross_weight_kg - short_mass_kg - rejected_mass_kg).quantize(
                    KG_QUANT, rounding=ROUND_HALF_UP
                ),
            )
    else:
        accepted_weight_kg = gross_weight_kg

    damage_info = classify_damage_and_shortage(
        raw_notes=raw_notes,
        reject_reason_codes=reject_codes,
        rejected_weight_kg=rejected_mass_kg,
        short_weight_kg=short_mass_kg,
        dispatched_or_total_kg=gross_weight_kg,
    )

    payable_el = _find_path(root, ("LegalMonetaryTotal", "PayableAmount"))
    if payable_el is not None and payable_el.text:
        pay_curr = (payable_el.attrib.get("currencyID") or currency_code or "USD").strip().upper()
        if pay_curr != "USD":
            raise UBLUnitError(f"ERR_NON_USD_CURRENCY_NOT_ALLOWED:{pay_curr}")
        payable_usd = _parse_decimal(payable_el.text, "PayableAmount").quantize(
            CENT_QUANT, rounding=ROUND_HALF_UP
        )
        currency_code = "USD"
    else:
        payable_usd = None

    if doc_type == "Invoice" and has_any_line_ext_usd and payable_usd is not None:
        lmt_lea_el = _find_path(root, ("LegalMonetaryTotal", "LineExtensionAmount"))
        if lmt_lea_el is not None and lmt_lea_el.text:
            ref_line_total = _parse_decimal(
                lmt_lea_el.text, "LegalMonetaryTotal.LineExtensionAmount"
            ).quantize(CENT_QUANT, rounding=ROUND_HALF_UP)
        else:
            ref_line_total = payable_usd
        if abs(line_ext_sum_usd - ref_line_total) > Decimal("0.05"):
            warnings.append(
                f"ERR_INVOICE_LINE_SUM_MISMATCH:{line_ext_sum_usd}!={ref_line_total}"
            )

    return ParsedUBLDocument(
        doc_type=doc_type,
        ubl_version_id=ubl_version,
        customization_id=customization_id,
        profile_id=profile_id,
        document_id=document_id,
        uuid_ettn=uuid_ettn,
        issue_timestamp_utc=issue_ts,
        despatch_timestamp_utc=despatch_ts,
        delivery_timestamp_utc=delivery_ts,
        delivery_timestamp_source=delivery_source,
        gross_weight_kg=gross_weight_kg,
        net_weight_kg=net_weight_kg,
        accepted_weight_kg=accepted_weight_kg,
        weight_derivation_mode=weight_mode,
        supplier_vkn_tckn=supplier_vkn,
        customer_vkn_tckn=customer_vkn,
        carrier_vkn_tckn=carrier_vkn,
        vehicle_plate=plate,
        despatch_reference_id=despatch_ref_id,
        order_reference_id=order_ref_id,
        currency_code=currency_code,
        payable_amount_usd=payable_usd,
        damage=damage_info,
        lines=tuple(lines),
        schematron_warnings=tuple(warnings),
        xml_sha256=xml_sha256,
        is_sbdh_wrapped=is_sbdh,
        sbdh_sender_vkn=sbdh_sender_vkn,
        sbdh_receiver_vkn=sbdh_receiver_vkn,
        sbdh_instance_id=sbdh_instance_id,
    )


def parse_ubl_tr_advice_xml(
    xml_input: bytes | str,
    reference_despatch_weight_kg: Optional[Decimal] = None,
) -> ParsedUBLDocument:
    """Public alias for `parse_ubl_tr_xml` supporting SBDH-wrapped DespatchAdvice, ReceiptAdvice, and Invoice-2 XML."""
    return parse_ubl_tr_xml(
        xml_input=xml_input,
        reference_despatch_weight_kg=reference_despatch_weight_kg,
    )


def haversine_distance_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    earth_r_m = 6371008.8
    p1 = math.radians(lat1)
    p2 = math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = math.sin(dp / 2.0) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2.0) ** 2
    return 2.0 * earth_r_m * math.asin(min(1.0, math.sqrt(a)))


def compute_pod_phase_coherence_bps(
    contracted_weight_kg: Decimal,
    shortage_weight_kg: Decimal,
    damaged_weight_kg: Decimal,
    gps_distance_m: Optional[float],
    geofence_radius_m: float,
    gps_time_skew_min: Optional[float],
    gps_time_skew_tolerance_min: float,
    weighbridge_diff_kg: Optional[Decimal] = None,
    weighbridge_tol_kg: Optional[Decimal] = None,
) -> int:
    """Computes Kuramoto order-parameter phase coherence R^2 in basis points [0, 10000]
    across physical-financial POD observation channels (transfer from BLG-5CF75801).
    """
    if contracted_weight_kg <= Decimal("0"):
        return 0
    loss_frac = min(
        1.0,
        max(0.0, float((shortage_weight_kg + damaged_weight_kg) / contracted_weight_kg)),
    )
    phases: List[float] = [math.pi * loss_frac]

    if gps_distance_m is not None or gps_time_skew_min is not None:
        d_norm = (
            min(1.0, max(0.0, gps_distance_m / max(1.0, geofence_radius_m * 2.0)))
            if gps_distance_m is not None
            else 0.0
        )
        t_norm = (
            min(1.0, max(0.0, gps_time_skew_min / max(1.0, gps_time_skew_tolerance_min * 2.0)))
            if gps_time_skew_min is not None
            else 0.0
        )
        phases.append(math.pi * min(1.0, 0.5 * d_norm + 0.5 * t_norm))

    if weighbridge_diff_kg is not None and weighbridge_tol_kg is not None and weighbridge_tol_kg > Decimal("0"):
        wb_norm = min(1.0, max(0.0, float(weighbridge_diff_kg / (weighbridge_tol_kg * Decimal("10")))))
        phases.append(math.pi * wb_norm)

    n = len(phases)
    mean_cos = sum(math.cos(th) for th in phases) / n
    mean_sin = sum(math.sin(th) for th in phases) / n
    r_sq = min(1.0, max(0.0, mean_cos * mean_cos + mean_sin * mean_sin))
    return int(round(r_sq * 10000.0))


def build_canonical_escrow_split(
    escrow_micro: int,
    fee_micro: int,
    shortage_micro: int,
    sla_micro: int,
    reserve_micro: int,
) -> Tuple[int, int, int, int, int]:
    """Exact integer mirror of formal/AlpessUbltrSbdhThreeWayReconSoundness.lean `buildCanonicalSplit`."""
    if escrow_micro < 0:
        raise ValueError("escrow_micro must be non-negative")
    f = min(escrow_micro, max(0, fee_micro))
    rem1 = escrow_micro - f
    sh = min(rem1, max(0, shortage_micro))
    rem2 = rem1 - sh
    sl = min(rem2, max(0, sla_micro))
    rem3 = rem2 - sl
    rs = min(rem3, max(0, reserve_micro))
    payout = rem3 - rs
    return f, sh, sl, rs, payout


def reconcile_three_way(
    contract: ShipmentContractSpec,
    despatch_xml_or_doc: bytes | str | ParsedUBLDocument,
    receipt_xml_or_doc: bytes | str | ParsedUBLDocument,
    invoice_xml_or_doc: Optional[bytes | str | ParsedUBLDocument] = None,
    gps_pod: Optional[GPSTelemetryProof] = None,
) -> ThreeWayReconciliationResult:
    """Deterministic 3-way reconciliation across GIB DespatchAdvice, ReceiptAdvice, Invoice & GPS."""
    despatch_doc = (
        despatch_xml_or_doc
        if isinstance(despatch_xml_or_doc, ParsedUBLDocument)
        else parse_ubl_tr_xml(despatch_xml_or_doc)
    )
    if despatch_doc.doc_type != "DespatchAdvice":
        raise UBLParseError(f"ERR_EXPECTED_DESPATCH_ADVICE:{despatch_doc.doc_type}")

    receipt_doc = (
        receipt_xml_or_doc
        if isinstance(receipt_xml_or_doc, ParsedUBLDocument)
        else parse_ubl_tr_xml(
            receipt_xml_or_doc,
            reference_despatch_weight_kg=despatch_doc.gross_weight_kg,
        )
    )
    if receipt_doc.doc_type != "ReceiptAdvice":
        raise UBLParseError(f"ERR_EXPECTED_RECEIPT_ADVICE:{receipt_doc.doc_type}")

    invoice_doc: Optional[ParsedUBLDocument]
    if invoice_xml_or_doc is None:
        invoice_doc = None
    elif isinstance(invoice_xml_or_doc, ParsedUBLDocument):
        invoice_doc = invoice_xml_or_doc
    else:
        invoice_doc = parse_ubl_tr_xml(invoice_xml_or_doc)
    if invoice_doc is not None and invoice_doc.doc_type != "Invoice":
        raise UBLParseError(f"ERR_EXPECTED_INVOICE:{invoice_doc.doc_type}")

    if receipt_doc.delivery_timestamp_utc is None:
        raise UBLParseError("ERR_MISSING_RECEIPT_DELIVERY_TIMESTAMP")

    if (
        despatch_doc.despatch_timestamp_utc is not None
        and receipt_doc.delivery_timestamp_utc < despatch_doc.despatch_timestamp_utc
    ):
        raise UBLParseError("ERR_RECEIPT_DELIVERY_BEFORE_DESPATCH")

    hold_reasons: List[str] = []

    for doc_label, doc_obj in (
        ("DESPATCH", despatch_doc),
        ("RECEIPT", receipt_doc),
        ("INVOICE", invoice_doc),
    ):
        if doc_obj is None:
            continue
        for warn in doc_obj.schematron_warnings:
            if warn.startswith("ERR_SBDH_"):
                hold_reasons.append(f"HOLD_SBDH_ENVELOPE_VKN_MISMATCH:{doc_label}:{warn}")
            elif warn.startswith("ERR_INVOICE_LINE_SUM_MISMATCH"):
                hold_reasons.append(f"HOLD_INVOICE_LINE_SUM_MISMATCH:{warn}")

    if not receipt_doc.despatch_reference_id:
        hold_reasons.append("HOLD_MISSING_DESPATCH_REF_IN_RECEIPT")
    elif receipt_doc.despatch_reference_id != despatch_doc.document_id:
        hold_reasons.append(
            f"HOLD_WAYBILL_REF_MISMATCH:{receipt_doc.despatch_reference_id}!={despatch_doc.document_id}"
        )

    if invoice_doc is not None and invoice_doc.despatch_reference_id:
        if invoice_doc.despatch_reference_id != despatch_doc.document_id:
            hold_reasons.append(
                f"HOLD_INVOICE_WAYBILL_MISMATCH:{invoice_doc.despatch_reference_id}!={despatch_doc.document_id}"
            )

    expected_issuer_vkns = {
        v for v in (despatch_doc.carrier_vkn_tckn, despatch_doc.supplier_vkn_tckn) if v
    }
    if (
        invoice_doc is not None
        and invoice_doc.supplier_vkn_tckn
        and expected_issuer_vkns
        and invoice_doc.supplier_vkn_tckn not in expected_issuer_vkns
    ):
        hold_reasons.append(f"HOLD_INVOICE_VKN_MISMATCH:{invoice_doc.supplier_vkn_tckn}")

    dispatched_kg = despatch_doc.gross_weight_kg
    effective_accepted_kg = min(dispatched_kg, receipt_doc.accepted_weight_kg)

    wb_diff_kg: Optional[Decimal] = None
    wb_tol_kg = (contract.contracted_weight_kg * contract.weight_tolerance_pct / Decimal("100")).quantize(
        KG_QUANT, rounding=ROUND_HALF_UP
    )
    if gps_pod is not None and gps_pod.weighbridge_kg is not None:
        wb_diff_kg = abs(gps_pod.weighbridge_kg - receipt_doc.accepted_weight_kg)
        if wb_diff_kg > wb_tol_kg:
            hold_reasons.append(
                f"HOLD_WEIGHBRIDGE_DISCREPANCY:{gps_pod.weighbridge_kg}kg_vs_{receipt_doc.accepted_weight_kg}kg"
            )
            effective_accepted_kg = min(effective_accepted_kg, gps_pod.weighbridge_kg)

    shortage_kg = max(Decimal("0.000"), contract.contracted_weight_kg - effective_accepted_kg).quantize(
        KG_QUANT, rounding=ROUND_HALF_UP
    )
    if contract.contracted_weight_kg <= Decimal("0"):
        raise ValueError("contracted_weight_kg must be positive")

    shortage_ratio_pct = (
        (shortage_kg / contract.contracted_weight_kg) * Decimal("100")
    ).quantize(PCT_QUANT, rounding=ROUND_HALF_UP)

    contracted_freight_usd = (
        (contract.contracted_weight_kg / Decimal("1000")) * contract.agreed_rate_per_ton_usd
    ).quantize(CENT_QUANT, rounding=ROUND_HALF_UP)
    escrow_usd = (
        contract.escrow_total_usd.quantize(CENT_QUANT, rounding=ROUND_HALF_UP)
        if contract.escrow_total_usd is not None
        else contracted_freight_usd
    )
    escrow_micro = usd_to_micro(escrow_usd)
    platform_fee_micro = (escrow_micro * contract.platform_fee_bps + 5000) // 10000

    if shortage_ratio_pct > contract.weight_tolerance_pct or (
        receipt_doc.damage.has_shortage and shortage_kg > Decimal("0")
    ):
        shortage_usd = (
            (shortage_kg / Decimal("1000")) * contract.agreed_rate_per_ton_usd
        ).quantize(CENT_QUANT, rounding=ROUND_HALF_UP)
        shortage_micro = usd_to_micro(shortage_usd)
    else:
        shortage_micro = 0

    delivery_utc = receipt_doc.delivery_timestamp_utc
    if contract.sla_deadline_utc is not None and delivery_utc > contract.sla_deadline_utc:
        delay_sec = Decimal(str((delivery_utc - contract.sla_deadline_utc).total_seconds()))
        sla_delay_hours = (delay_sec / Decimal("3600")).quantize(PCT_QUANT, rounding=ROUND_HALF_UP)
        raw_sla_usd = (sla_delay_hours * contract.sla_late_penalty_per_hour_usd).quantize(
            CENT_QUANT, rounding=ROUND_HALF_UP
        )
        max_sla_micro = (escrow_micro * contract.sla_max_penalty_bps) // 10000
        sla_micro = min(usd_to_micro(raw_sla_usd), max_sla_micro)
    else:
        sla_delay_hours = Decimal("0.000")
        sla_micro = 0

    gps_distance_m: Optional[float] = None
    gps_skew_min: Optional[float] = None
    if gps_pod is not None:
        gps_skew_min = abs((delivery_utc - gps_pod.ping_timestamp_utc).total_seconds()) / 60.0
        if gps_skew_min > contract.gps_time_skew_tolerance_min:
            hold_reasons.append(f"HOLD_GPS_TIME_SKEW:{gps_skew_min:.1f}min")
        if contract.destination_lat is not None and contract.destination_lon is not None:
            gps_distance_m = haversine_distance_m(
                gps_pod.ping_lat,
                gps_pod.ping_lon,
                contract.destination_lat,
                contract.destination_lon,
            )
            if gps_distance_m > contract.geofence_radius_m:
                hold_reasons.append(f"HOLD_GPS_GEOFENCE_OUTSIDE:{gps_distance_m:.1f}m")

    cmr_cap_per_kg_usd = (contract.cmr_sdr_per_kg * contract.sdr_to_usd_rate).quantize(
        CENT_QUANT, rounding=ROUND_HALF_UP
    )
    if receipt_doc.damage.has_damage:
        if receipt_doc.damage.rejected_weight_kg > Decimal("0"):
            damaged_kg = receipt_doc.damage.rejected_weight_kg
        elif receipt_doc.damage.severity == "TOTAL_REJECTION":
            damaged_kg = dispatched_kg
        else:
            damaged_kg = (dispatched_kg * Decimal("0.10")).quantize(KG_QUANT, rounding=ROUND_HALF_UP)

        gross_claim_usd = (damaged_kg * contract.declared_cargo_value_per_kg_usd).quantize(
            CENT_QUANT, rounding=ROUND_HALF_UP
        )
        cmr_limit_usd = (damaged_kg * cmr_cap_per_kg_usd).quantize(
            CENT_QUANT, rounding=ROUND_HALF_UP
        )
        effective_claim_usd = (
            gross_claim_usd
            if contract.wilful_misconduct_cmr29
            else min(gross_claim_usd, cmr_limit_usd)
        )
        damage_reserve_micro = usd_to_micro(effective_claim_usd)
    else:
        damaged_kg = Decimal("0.000")
        effective_claim_usd = Decimal("0.00")
        damage_reserve_micro = 0

    billable_weight_kg = (
        effective_accepted_kg
        if shortage_micro > 0
        else contract.contracted_weight_kg
    )
    expected_billable_usd = (
        (billable_weight_kg / Decimal("1000")) * contract.agreed_rate_per_ton_usd
        - (Decimal(sla_micro) / MICRO_USD_PER_USD)
    ).quantize(CENT_QUANT, rounding=ROUND_HALF_UP)
    expected_billable_usd = max(Decimal("0.00"), expected_billable_usd)

    if invoice_doc is not None and invoice_doc.lines:
        inv_mass_lines_kg = Decimal("0.000")
        has_inv_mass_lines = False
        for iline in invoice_doc.lines:
            if iline.qty_unit_code in MASS_UNIT_TO_KG:
                inv_mass_lines_kg += convert_mass_to_kg(
                    iline.delivered_or_received_qty, iline.qty_unit_code
                )
                has_inv_mass_lines = True
        if has_inv_mass_lines and inv_mass_lines_kg > billable_weight_kg + wb_tol_kg:
            hold_reasons.append(
                f"HOLD_INVOICE_LINE_MASS_OVERBILLING:{inv_mass_lines_kg}kg_vs_{billable_weight_kg}kg"
            )

    invoiced_usd = invoice_doc.payable_amount_usd if invoice_doc is not None else None
    invoice_overcharge_usd = Decimal("0.00")
    if invoiced_usd is not None and invoiced_usd > expected_billable_usd + Decimal("0.05"):
        invoice_overcharge_usd = (invoiced_usd - expected_billable_usd).quantize(
            CENT_QUANT, rounding=ROUND_HALF_UP
        )
        hold_reasons.append(
            f"HOLD_INVOICE_OVERCHARGE:{invoiced_usd}_USD_vs_{expected_billable_usd}_USD"
        )

    pod_coherence_bps = compute_pod_phase_coherence_bps(
        contracted_weight_kg=contract.contracted_weight_kg,
        shortage_weight_kg=shortage_kg,
        damaged_weight_kg=damaged_kg,
        gps_distance_m=gps_distance_m,
        geofence_radius_m=contract.geofence_radius_m,
        gps_time_skew_min=gps_skew_min,
        gps_time_skew_tolerance_min=contract.gps_time_skew_tolerance_min,
        weighbridge_diff_kg=wb_diff_kg,
        weighbridge_tol_kg=wb_tol_kg,
    )
    if pod_coherence_bps < contract.min_pod_phase_coherence_bps:
        hold_reasons.append(
            f"HOLD_KURAMOTO_PHASE_COHERENCE_LOW:{pod_coherence_bps}bps<{contract.min_pod_phase_coherence_bps}bps"
        )

    if hold_reasons:
        provisional_reserve_micro = max(damage_reserve_micro, escrow_micro)
    else:
        provisional_reserve_micro = damage_reserve_micro

    f_m, sh_m, sl_m, rs_m, payout_m = build_canonical_escrow_split(
        escrow_micro=escrow_micro,
        fee_micro=platform_fee_micro,
        shortage_micro=shortage_micro,
        sla_micro=sla_micro,
        reserve_micro=provisional_reserve_micro,
    )
    conservation_delta = (payout_m + sh_m + sl_m + f_m + rs_m) - escrow_micro

    if hold_reasons:
        if any(h.startswith("HOLD_INVOICE_OVERCHARGE") for h in hold_reasons):
            status = "HOLD_INVOICE_OVERCHARGE"
        else:
            status = "HOLD_DISPUTE_ESCROW_LOCKED"
    elif rs_m > 0 or receipt_doc.damage.has_damage:
        status = "KISMI_HAKEDIS_HASAR_REZERVLI"
    elif sh_m > 0 or sl_m > 0:
        status = "OTOMATIK_MUTABAKAT_KESINTILI"
    else:
        status = "TAM_MUTABAKAT_ONAYLANDI"

    on_time_ind = 1.0 if sla_delay_hours == Decimal("0.000") else 0.0
    loss_ratio = float((shortage_kg + damaged_kg) / contract.contracted_weight_kg)
    clean_3way_ind = 1.0 if status == "TAM_MUTABAKAT_ONAYLANDI" else 0.0
    s_t = 0.45 * on_time_ind + 0.35 * max(0.0, 1.0 - loss_ratio) + 0.20 * clean_3way_ind
    alpha = 0.20
    updated_ewma = max(0.05, min(1.0, alpha * s_t + (1.0 - alpha) * contract.prior_carrier_ewma))
    arc_multiplier = max(0.85, min(1.45, 1.0 + 1.25 * (0.90 - updated_ewma)))

    audit_payload = "|".join([
        contract.shipment_id,
        status,
        despatch_doc.xml_sha256,
        receipt_doc.xml_sha256,
        invoice_doc.xml_sha256 if invoice_doc else "NO_INVOICE",
        str(escrow_micro),
        str(f_m),
        str(sh_m),
        str(sl_m),
        str(rs_m),
        str(payout_m),
    ])
    audit_sha256 = hashlib.sha256(audit_payload.encode("utf-8")).hexdigest()

    return ThreeWayReconciliationResult(
        shipment_id=contract.shipment_id,
        status=status,
        hold_reasons=tuple(hold_reasons),
        despatch_id=despatch_doc.document_id,
        receipt_id=receipt_doc.document_id,
        invoice_id=invoice_doc.document_id if invoice_doc else None,
        contracted_weight_kg=contract.contracted_weight_kg,
        dispatched_weight_kg=dispatched_kg,
        accepted_weight_kg=effective_accepted_kg,
        shortage_weight_kg=shortage_kg,
        shortage_ratio_pct=shortage_ratio_pct,
        damaged_weight_kg=damaged_kg,
        has_damage_annotation=receipt_doc.damage.has_damage,
        damage_severity=receipt_doc.damage.severity,
        delivery_timestamp_utc=delivery_utc,
        sla_delay_hours=sla_delay_hours,
        gps_distance_m=gps_distance_m,
        gps_time_skew_min=gps_skew_min,
        cmr_cap_per_kg_usd=cmr_cap_per_kg_usd,
        cmr_capped_claim_usd=effective_claim_usd,
        expected_billable_usd=expected_billable_usd,
        invoiced_amount_usd=invoiced_usd,
        invoice_overcharge_usd=invoice_overcharge_usd,
        escrow_total_micro_usd=escrow_micro,
        platform_fee_micro_usd=f_m,
        shortage_refund_micro_usd=sh_m,
        sla_refund_micro_usd=sl_m,
        dispute_reserve_micro_usd=rs_m,
        carrier_payout_micro_usd=payout_m,
        conservation_delta_micro_usd=conservation_delta,
        updated_carrier_ewma=updated_ewma,
        adjusted_arc_multiplier=arc_multiplier,
        audit_hash_sha256=audit_sha256,
        pod_phase_coherence_bps=pod_coherence_bps,
    )


def precheck_despatch_advice_adr_1136(
    despatch_xml: bytes | str,
    carrier: Optional[CarrierPrecheckContext] = None,
    *,
    carriage_mode: Optional[str] = None,
    line_category_overrides: Optional[Mapping[str, int]] = None,
    enforce_table_11363_cat2_333_cap: bool = False,
) -> Tuple[ParsedUBLDocument, Adr1136PrecheckResult]:
    """Execute deterministic ADR 1.1.3.6 1000-point precheck on a GIB UBL-TR 2.1
    DespatchAdvice (e-Irsaliye) XML document prior to carrier dispatch.
    """
    doc = parse_ubl_tr_xml(despatch_xml)
    if doc.doc_type != "DespatchAdvice":
        raise UBLParseError(
            f"ERR_EXPECTED_DESPATCH_ADVICE_FOR_ADR_PRECHECK:{doc.doc_type}"
        )
    if carriage_mode is not None:
        eff_mode = carriage_mode
    else:
        notes_blob = " ".join(doc.damage.raw_notes)
        if TANK_OR_BULK_HINT_RE.search(notes_blob):
            upper_notes = notes_blob.upper()
            eff_mode = "TANK" if "TANK" in upper_notes else "BULK"
        else:
            eff_mode = "PACKAGED"

    cargo_items: List[Adr1136CargoItem] = []
    overrides = dict(line_category_overrides or {})
    for ln in doc.lines:
        has_override = ln.line_id in overrides
        is_haz_line = (
            ln.adr_un_code is not None
            or ln.adr_hazard_class is not None
            or has_override
        )
        if not is_haz_line:
            continue
        if not ln.adr_un_code or not ln.adr_hazard_class:
            raise ADR1136ValidationError(
                "ERR_INCOMPLETE_HAZARDOUS_ITEM",
                f"DespatchLine {ln.line_id} declares partial HazardousItem without both UNDGCode and HazardClassID.",
            )
        cat = overrides[ln.line_id] if has_override else ln.adr_transport_category
        if cat is None:
            raise ADR1136ValidationError(
                "ERR_MISSING_TRANSPORT_CATEGORY",
                f"DespatchLine {ln.line_id} ({ln.adr_un_code}) missing ADR 1.1.3.6 Transport Category (0..4).",
            )
        cargo_items.append(
            Adr1136CargoItem(
                line_id=ln.line_id,
                un_code=ln.adr_un_code,
                adr_class=ln.adr_hazard_class,
                transport_category=cat,
                net_quantity=ln.delivered_or_received_qty,
                unit_code=ln.qty_unit_code,
                empty_uncleaned_packaging=ln.adr_empty_uncleaned,
                item_name=ln.item_name,
            )
        )

    eff_carrier = carrier
    if eff_carrier is None and (doc.carrier_vkn_tckn or doc.vehicle_plate):
        eff_carrier = CarrierPrecheckContext(
            carrier_vkn_tckn=doc.carrier_vkn_tckn,
            vehicle_plate=doc.vehicle_plate,
        )

    result = evaluate_eirsaliye_adr_1136_precheck(
        cargo_items,
        carrier=eff_carrier,
        carriage_mode=eff_mode,
        enforce_table_11363_cat2_333_cap=enforce_table_11363_cat2_333_cap,
    )
    return doc, result
