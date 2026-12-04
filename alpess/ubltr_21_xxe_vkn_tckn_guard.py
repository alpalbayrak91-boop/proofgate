#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Alpess Connect UBL-TR 2.1 Invoice & DespatchAdvice Hardened Parser + VKN/TCKN Guard.

Package : FLEX-202611291541-81F0D9
Topic   : KONU-8-ALPESS-PLATFORM
Basis   : V15-TUR-20261129154132-3C9D90 (IS-SEVKIYAT-04-ALPESS-CONNECT-FASTAPI-DEMO)
Currency: Strictly USD / integer micro_usd (1 USD = 1_000_000 micro_usd, zero chr(36))

Zero-dependency pure Python 3.11+ stdlib security-hardened XML parser built on
C-level xml.parsers.expat callbacks (no regex-only XXE heuristics, no external
defusedxml/lxml requirement) combined with strict OASIS UBL 2.1 / GIB UBL-TR 1.2
namespace validation, VKN (10-digit mod-10/mod-9) & TCKN (11-digit MERNIS)
check-digit verification, and exact Decimal monetary/line conservation checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import date
from decimal import Decimal, InvalidOperation, ROUND_HALF_UP
import hashlib
import json
import re
import time
from typing import Any, Dict, List, Optional, Tuple
import uuid
import xml.etree.ElementTree as ET
from xml.parsers import expat

NS_INVOICE = "urn:oasis:names:specification:ubl:schema:xsd:Invoice-2"
NS_DESPATCH = "urn:oasis:names:specification:ubl:schema:xsd:DespatchAdvice-2"
NS_CBC = "urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2"
NS_CAC = "urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2"
NS_EXT = "urn:oasis:names:specification:ubl:schema:xsd:CommonExtensionComponents-2"
NS_XINCLUDE = "http://www.w3.org/2001/XInclude"
NS_XSI = "http://www.w3.org/2001/XMLSchema-instance"

ALLOWED_ROOT_TAGS: Dict[str, str] = {
    f"{{{NS_INVOICE}}}Invoice": "Invoice",
    f"{{{NS_DESPATCH}}}DespatchAdvice": "DespatchAdvice",
}

ALLOWED_PROFILES_INVOICE = frozenset({
    "TEMELFATURA", "TICARIFATURA", "IHRACAT", "YOLCUBERABERFATURA", "EARSIVFATURA", "KAMU", "HKS",
})
ALLOWED_PROFILES_DESPATCH = frozenset({"TEMELIRSALIYE", "HKSIRSALIYE"})

MAX_XML_BYTES = 262_144
MAX_XML_DEPTH = 32
MAX_XML_ELEMENTS = 10_000
MAX_ATTRS_PER_ELEM = 32
MAX_TEXT_NODE_CHARS = 65_536
MAX_BILLION_LAUGHS_AMP = 1.0
BLAP_ACTIVATION_THRESHOLD = 1024

GIB_DOC_ID_RE = re.compile(r"^[A-Z0-9]{3}20[0-9]{2}[0-9]{9}\Z")
ALLOWED_XML_ENCODINGS = frozenset({"UTF-8", "UTF8", "US-ASCII", "ASCII"})

MICRO_USD_PER_USD = Decimal("1000000")
KG_QUANT = Decimal("0.001")
MASS_UNIT_TO_KG: Dict[str, Decimal] = {
    "KGM": Decimal("1"), "KG": Decimal("1"), "TNE": Decimal("1000"), "TON": Decimal("1000"),
    "GRM": Decimal("0.001"), "MGM": Decimal("0.000001"), "LBR": Decimal("0.45359237"),
}


class UBLGuardError(ValueError):
    def __init__(self, error_code: str, detail: str) -> None:
        super().__init__(f"{error_code}: {detail}")
        self.error_code = error_code
        self.detail = detail


class UBLSecurityError(UBLGuardError):
    pass


class UBLTaxIdError(UBLGuardError):
    pass


class UBLSchemaError(UBLGuardError):
    pass


def compute_vkn_check_digit(first9: str) -> int:
    if not (isinstance(first9, str) and len(first9) == 9 and first9.isascii() and first9.isdigit()):
        raise UBLTaxIdError("VKN_PREFIX_INVALID", "VKN prefix must be exactly 9 ASCII digits.")
    total = 0
    for i, ch in enumerate(first9):
        d = ord(ch) - 48
        t = (d + 9 - i) % 10
        q = (t * (1 << (9 - i))) % 9
        if t != 0 and q == 0:
            q = 9
        total += q
    return (10 - (total % 10)) % 10


def validate_vkn(vkn: str) -> Tuple[bool, str]:
    if not isinstance(vkn, str):
        return False, "VKN_NOT_STRING"
    if not vkn.isascii():
        return False, "VKN_NON_ASCII_DIGITS"
    if not vkn.isdigit():
        return False, "VKN_NON_DIGIT_CHARS"
    if len(vkn) != 10:
        return False, "VKN_INVALID_LENGTH"
    expected = compute_vkn_check_digit(vkn[:9])
    actual = ord(vkn[9]) - 48
    if actual != expected:
        return False, f"VKN_CHECKSUM_MISMATCH:expected_{expected}_got_{actual}"
    return True, "OK"


def compute_tckn_check_digits(first9: str) -> Tuple[int, int]:
    if not (isinstance(first9, str) and len(first9) == 9 and first9.isascii() and first9.isdigit()):
        raise UBLTaxIdError("TCKN_PREFIX_INVALID", "TCKN prefix must be exactly 9 ASCII digits.")
    if first9[0] == "0":
        raise UBLTaxIdError("TCKN_LEADING_ZERO", "TCKN cannot start with 0.")
    digits = [ord(c) - 48 for c in first9]
    odd_sum = digits[0] + digits[2] + digits[4] + digits[6] + digits[8]
    even_sum = digits[1] + digits[3] + digits[5] + digits[7]
    d10 = (7 * odd_sum - even_sum) % 10
    d11 = (sum(digits) + d10) % 10
    return d10, d11


def validate_tckn(tckn: str) -> Tuple[bool, str]:
    if not isinstance(tckn, str):
        return False, "TCKN_NOT_STRING"
    if not tckn.isascii():
        return False, "TCKN_NON_ASCII_DIGITS"
    if not tckn.isdigit():
        return False, "TCKN_NON_DIGIT_CHARS"
    if len(tckn) != 11:
        return False, "TCKN_INVALID_LENGTH"
    if tckn[0] == "0":
        return False, "TCKN_LEADING_ZERO"
    d10_exp, d11_exp = compute_tckn_check_digits(tckn[:9])
    d10_act = ord(tckn[9]) - 48
    d11_act = ord(tckn[10]) - 48
    if d10_act != d10_exp:
        return False, f"TCKN_D10_MISMATCH:expected_{d10_exp}_got_{d10_act}"
    if d11_act != d11_exp:
        return False, f"TCKN_D11_MISMATCH:expected_{d11_exp}_got_{d11_act}"
    return True, "OK"


def validate_party_tax_id(value: str, scheme_id: str) -> Tuple[str, str]:
    scheme = (scheme_id or "").strip().upper()
    val = (value or "").strip()
    if scheme == "VKN":
        ok, reason = validate_vkn(val)
        if not ok:
            raise UBLTaxIdError("INVALID_VKN", f"{val}: {reason}")
        return "VKN", val
    if scheme == "TCKN":
        ok, reason = validate_tckn(val)
        if not ok:
            raise UBLTaxIdError("INVALID_TCKN", f"{val}: {reason}")
        return "TCKN", val
    raise UBLTaxIdError("UNSUPPORTED_TAX_SCHEME", f"Expected VKN or TCKN, got {scheme!r}")


@dataclass(frozen=True)
class XMLSecurityMetrics:
    xml_bytes: int
    element_count: int
    max_depth: int
    max_attrs_seen: int
    expat_version: str
    xml_sha256: str


def _normalize_xml_bytes(xml_input: bytes | str) -> bytes:
    if isinstance(xml_input, str):
        if "\x00" in xml_input:
            raise UBLSecurityError("XML_NUL_BYTE", "NUL byte forbidden in XML string.")
        raw = xml_input.encode("utf-8")
    elif isinstance(xml_input, bytes):
        raw = xml_input
    else:
        raise UBLSecurityError("XML_INVALID_TYPE", "Expected bytes or str.")

    if len(raw) > MAX_XML_BYTES:
        raise UBLSecurityError("XML_TOO_LARGE", f"Payload {len(raw)} B exceeds {MAX_XML_BYTES} B.")
    if not raw or not raw.strip():
        raise UBLSecurityError("XML_EMPTY", "Empty XML payload.")
    if raw.startswith((b"\xff\xfe", b"\xfe\xff", b"\x00\x00\xfe\xff", b"\xff\xfe\x00\x00")):
        raise UBLSecurityError("XML_FORBIDDEN_ENCODING_BOM", "Non-UTF-8 BOM rejected (UTF-8 required).")
    if raw.startswith(b"\xef\xbb\xbf"):
        raw = raw[3:]
    if b"\x00" in raw:
        raise UBLSecurityError("XML_NUL_BYTE", "NUL byte forbidden in UTF-8 XML bytes.")
    try:
        raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise UBLSecurityError("XML_INVALID_UTF8", f"Strict UTF-8 decode failed: {exc}") from exc
    return raw


def parse_xml_hardened(xml_input: bytes | str) -> Tuple[ET.Element, XMLSecurityMetrics]:
    raw = _normalize_xml_bytes(xml_input)
    xml_sha256 = hashlib.sha256(raw).hexdigest()
    ns_sep = "\x01"
    parser = expat.ParserCreate(encoding="UTF-8", namespace_separator=ns_sep)
    parser.buffer_text = True
    if hasattr(parser, "SetBillionLaughsAttackProtectionMaximumAmplification"):
        parser.SetBillionLaughsAttackProtectionMaximumAmplification(MAX_BILLION_LAUGHS_AMP)
    if hasattr(parser, "SetBillionLaughsAttackProtectionActivationThreshold"):
        parser.SetBillionLaughsAttackProtectionActivationThreshold(BLAP_ACTIVATION_THRESHOLD)

    stack: List[ET.Element] = []
    root_holder: List[ET.Element] = []
    elem_count = max_depth = max_attrs = 0
    sec_error: List[UBLSecurityError] = []

    def _abort(code: str, msg: str) -> None:
        if not sec_error:
            sec_error.append(UBLSecurityError(code, msg))
        raise sec_error[0]

    def _on_xml_decl(version: str, encoding: Optional[str], standalone: int) -> None:
        _ = standalone
        if version and version != "1.0":
            _abort("XML_UNSUPPORTED_VERSION", f"Only XML 1.0 supported, got {version!r}.")
        if encoding is not None and encoding.strip().upper() not in ALLOWED_XML_ENCODINGS:
            _abort("XML_FORBIDDEN_ENCODING", f"Encoding {encoding!r} rejected; UTF-8 required.")

    parser.XmlDeclHandler = _on_xml_decl
    parser.StartDoctypeDeclHandler = lambda *a: _abort("XXE_DOCTYPE_FORBIDDEN", f"DOCTYPE rejected: {a[:1]}")
    parser.EntityDeclHandler = lambda *a: _abort("XXE_ENTITY_DECL_FORBIDDEN", f"ENTITY rejected: {a[:1]}")
    parser.UnparsedEntityDeclHandler = lambda *a: _abort("XXE_UNPARSED_ENTITY_FORBIDDEN", f"Unparsed ENTITY rejected: {a[:1]}")
    parser.ExternalEntityRefHandler = lambda *a: (_abort("XXE_EXTERNAL_REF_FORBIDDEN", "External ref rejected"), 0)[1]
    parser.NotationDeclHandler = lambda *a: _abort("XXE_NOTATION_FORBIDDEN", f"NOTATION rejected: {a[:1]}")
    parser.ProcessingInstructionHandler = lambda t, d: _abort("XML_PI_FORBIDDEN", f"PI <?{t}?> rejected")

    def _qname(raw_name: str) -> str:
        if ns_sep in raw_name:
            uri, local = raw_name.split(ns_sep, 1)
            return f"{{{uri}}}{local}"
        return raw_name

    def _on_start_element(name: str, attrs: Dict[str, str]) -> None:
        nonlocal elem_count, max_depth, max_attrs
        elem_count += 1
        if elem_count > MAX_XML_ELEMENTS:
            _abort("XML_MAX_ELEMENTS_EXCEEDED", f"Element count exceeds {MAX_XML_ELEMENTS}.")
        depth = len(stack) + 1
        if depth > MAX_XML_DEPTH:
            _abort("XML_MAX_DEPTH_EXCEEDED", f"Nesting depth {depth} exceeds {MAX_XML_DEPTH}.")
        if depth > max_depth:
            max_depth = depth
        if len(attrs) > MAX_ATTRS_PER_ELEM:
            _abort("XML_MAX_ATTRS_EXCEEDED", f"Attribute count {len(attrs)} exceeds {MAX_ATTRS_PER_ELEM}.")
        if len(attrs) > max_attrs:
            max_attrs = len(attrs)
        qtag = _qname(name)
        if qtag.startswith(f"{{{NS_XINCLUDE}}}"):
            _abort("XML_XINCLUDE_FORBIDDEN", f"XInclude element {qtag} rejected.")
        clean_attrs: Dict[str, str] = {}
        for ak, av in attrs.items():
            aq = _qname(ak)
            if aq in (f"{{{NS_XSI}}}schemaLocation", f"{{{NS_XSI}}}noNamespaceSchemaLocation"):
                _abort("XML_SCHEMA_LOCATION_FORBIDDEN", f"Remote schema attribute {aq} rejected.")
            clean_attrs[aq] = av
        elem = ET.Element(qtag, clean_attrs)
        if stack:
            stack[-1].append(elem)
        else:
            root_holder.append(elem)
        stack.append(elem)

    def _on_char_data(data: str) -> None:
        if not stack:
            return
        cur = stack[-1]
        if len(cur) == 0:
            new_text = (cur.text or "") + data
            if len(new_text) > MAX_TEXT_NODE_CHARS:
                _abort("XML_TEXT_TOO_LONG", f"Text node exceeds {MAX_TEXT_NODE_CHARS} chars.")
            cur.text = new_text
        else:
            last = cur[-1]
            new_tail = (last.tail or "") + data
            if len(new_tail) > MAX_TEXT_NODE_CHARS:
                _abort("XML_TEXT_TOO_LONG", f"Tail text exceeds {MAX_TEXT_NODE_CHARS} chars.")
            last.tail = new_tail

    parser.StartElementHandler = _on_start_element
    parser.CharacterDataHandler = _on_char_data
    parser.EndElementHandler = lambda n: stack.pop() if stack else None

    try:
        parser.Parse(raw, True)
    except UBLSecurityError:
        raise
    except expat.ExpatError as exc:
        if sec_error:
            raise sec_error[0] from exc
        raise UBLSchemaError("XML_SYNTAX_ERROR", f"Expat parse failure: {exc}") from exc

    if not root_holder:
        raise UBLSchemaError("XML_NO_ROOT", "No root element found.")
    return root_holder[0], XMLSecurityMetrics(len(raw), elem_count, max_depth, max_attrs, expat.EXPAT_VERSION, xml_sha256)


def _cbc(local: str) -> str:
    return f"{{{NS_CBC}}}{local}"


def _cac(local: str) -> str:
    return f"{{{NS_CAC}}}{local}"


def _find_unique_child(parent: ET.Element, qtag: str, required: bool = False) -> Optional[ET.Element]:
    matches = [c for c in parent if c.tag == qtag]
    if len(matches) > 1:
        raise UBLSchemaError("XSW_DUPLICATE_ELEMENT", f"Duplicate element {qtag} under {parent.tag}.")
    if not matches:
        if required:
            raise UBLSchemaError("UBL_MISSING_ELEMENT", f"Missing required element {qtag}.")
        return None
    return matches[0]


def _find_unique_text(parent: ET.Element, qtag: str, required: bool = False) -> Optional[str]:
    el = _find_unique_child(parent, qtag, required=required)
    if el is None:
        return None
    txt = (el.text or "").strip()
    if required and not txt:
        raise UBLSchemaError("UBL_EMPTY_ELEMENT", f"Required element {qtag} is empty.")
    return txt or None


def _parse_strict_decimal(raw: Optional[str], field: str) -> Decimal:
    if raw is None or not raw.strip():
        raise UBLSchemaError("UBL_MISSING_DECIMAL", f"Missing numeric field {field}.")
    try:
        val = Decimal(raw.strip())
    except InvalidOperation as exc:
        raise UBLSchemaError("UBL_INVALID_DECIMAL", f"Invalid decimal for {field}: {raw!r}") from exc
    if not val.is_finite():
        raise UBLSchemaError("UBL_NONFINITE_DECIMAL", f"Non-finite decimal for {field}: {raw!r}")
    return val


def _to_micro_usd(val: Decimal) -> int:
    return int((val * MICRO_USD_PER_USD).quantize(Decimal("1"), rounding=ROUND_HALF_UP))


@dataclass(frozen=True)
class PartyTaxIdentity:
    role: str
    scheme_id: str
    tax_id: str
    party_name: Optional[str]


def _extract_validated_party(root: ET.Element, wrapper_local: str, role: str, required: bool = True) -> Optional[PartyTaxIdentity]:
    wrapper = _find_unique_child(root, _cac(wrapper_local), required=required)
    if wrapper is None:
        return None
    party = _find_unique_child(wrapper, _cac("Party"), required=True)
    assert party is not None
    tax_ids: List[Tuple[str, str]] = []
    for pid in [c for c in party if c.tag == _cac("PartyIdentification")]:
        id_el = _find_unique_child(pid, _cbc("ID"), required=True)
        assert id_el is not None
        scheme = (id_el.attrib.get("schemeID") or "").strip().upper()
        if scheme in ("VKN", "TCKN"):
            tax_ids.append(validate_party_tax_id(id_el.text or "", scheme))
    if len(tax_ids) != 1:
        raise UBLTaxIdError("PARTY_TAX_ID_CARDINALITY", f"{role} must have exactly 1 VKN/TCKN.")
    party_name_el = _find_unique_child(party, _cac("PartyName"), required=False)
    party_name = _find_unique_text(party_name_el, _cbc("Name")) if party_name_el is not None else None
    return PartyTaxIdentity(role=role, scheme_id=tax_ids[0][0], tax_id=tax_ids[0][1], party_name=party_name)


@dataclass(frozen=True)
class ParsedUBLTRDocument:
    document_type: str
    ubl_version_id: str
    customization_id: str
    profile_id: str
    document_id: str
    uuid_ettn: str
    issue_date: str
    supplier: PartyTaxIdentity
    customer: PartyTaxIdentity
    line_count: int
    total_quantity: str
    currency_code: Optional[str]
    line_extension_sum_micro_usd: Optional[int]
    payable_amount_micro_usd: Optional[int]
    gross_weight_kg: Optional[str]
    notes_count: int
    security_metrics: XMLSecurityMetrics
    merkle_leaf_sha256: str


def merkle_leaf_sha256(canonical_payload: str) -> str:
    if chr(36) in canonical_payload:
        raise AssertionError("KURAL-3 violation: chr(36) detected.")
    return hashlib.sha256(b"\x00" + canonical_payload.encode("utf-8")).hexdigest()


def parse_and_validate_ubl_tr(xml_input: bytes | str, strict_usd_only: bool = True) -> ParsedUBLTRDocument:
    root, sec_metrics = parse_xml_hardened(xml_input)
    if root.tag not in ALLOWED_ROOT_TAGS:
        raise UBLSchemaError("UNSUPPORTED_UBL_ROOT_OR_NS", f"Root tag {root.tag!r} invalid.")
    doc_type = ALLOWED_ROOT_TAGS[root.tag]
    ubl_version = _find_unique_text(root, _cbc("UBLVersionID"), required=True)
    if ubl_version != "2.1":
        raise UBLSchemaError("UNSUPPORTED_UBL_VERSION", f"Expected 2.1, got {ubl_version!r}.")
    customization_id = _find_unique_text(root, _cbc("CustomizationID"), required=True)
    if not (customization_id and customization_id.startswith("TR1.2")):
        raise UBLSchemaError("UNSUPPORTED_CUSTOMIZATION_ID", f"Expected TR1.2*, got {customization_id!r}.")
    profile_id = _find_unique_text(root, _cbc("ProfileID"), required=True)
    allowed_profiles = ALLOWED_PROFILES_INVOICE if doc_type == "Invoice" else ALLOWED_PROFILES_DESPATCH
    if profile_id not in allowed_profiles:
        raise UBLSchemaError("UNSUPPORTED_PROFILE_ID", f"ProfileID {profile_id!r} invalid for {doc_type}.")
    doc_id = _find_unique_text(root, _cbc("ID"), required=True)
    assert doc_id is not None
    if not GIB_DOC_ID_RE.match(doc_id):
        raise UBLSchemaError("INVALID_GIB_DOCUMENT_ID", f"Document ID {doc_id!r} invalid.")
    uuid_ettn = _find_unique_text(root, _cbc("UUID"), required=True)
    assert uuid_ettn is not None
    try:
        uuid.UUID(uuid_ettn)
    except ValueError as exc:
        raise UBLSchemaError("INVALID_UUID_ETTN", f"Invalid ETTN UUID: {uuid_ettn!r}") from exc
    issue_date_str = _find_unique_text(root, _cbc("IssueDate"), required=True)
    assert issue_date_str is not None
    try:
        date.fromisoformat(issue_date_str[:10])
    except ValueError as exc:
        raise UBLSchemaError("INVALID_ISSUE_DATE", f"Invalid ISO IssueDate: {issue_date_str!r}") from exc

    notes_count = sum(1 for c in root if c.tag == _cbc("Note"))
    if doc_type == "Invoice":
        supplier = _extract_validated_party(root, "AccountingSupplierParty", "SUPPLIER", required=True)
        customer = _extract_validated_party(root, "AccountingCustomerParty", "CUSTOMER", required=True)
    else:
        supplier = _extract_validated_party(root, "DespatchSupplierParty", "SUPPLIER", required=True)
        customer = _extract_validated_party(root, "DeliveryCustomerParty", "CUSTOMER", required=True)
    assert supplier is not None and customer is not None

    declared_line_count_raw = _find_unique_text(root, _cbc("LineCountNumeric"), required=False)
    total_qty = Decimal("0")
    currency_code: Optional[str] = None
    line_ext_sum_micro: Optional[int] = None
    payable_micro: Optional[int] = None
    gross_weight_kg_str: Optional[str] = None

    if doc_type == "Invoice":
        currency_code = (_find_unique_text(root, _cbc("DocumentCurrencyCode"), required=True) or "").upper()
        if strict_usd_only and currency_code != "USD":
            raise UBLSchemaError("NON_USD_CURRENCY", f"Strict USD mode rejects {currency_code!r}.")
        inv_lines = [c for c in root if c.tag == _cac("InvoiceLine")]
        if not inv_lines:
            raise UBLSchemaError("UBL_NO_LINES", "Invoice requires at least one cac:InvoiceLine.")
        line_count = len(inv_lines)
        line_ext_sum = Decimal("0")
        for idx, line in enumerate(inv_lines, start=1):
            q_el = _find_unique_child(line, _cbc("InvoicedQuantity"), required=True)
            assert q_el is not None
            q_val = _parse_strict_decimal(q_el.text, f"InvoiceLine[{idx}].InvoicedQuantity")
            if q_val < Decimal("0"):
                raise UBLSchemaError("NEGATIVE_LINE_QTY", f"Line {idx} negative qty.")
            total_qty += q_val
            le_el = _find_unique_child(line, _cbc("LineExtensionAmount"), required=True)
            assert le_el is not None
            if (le_el.attrib.get("currencyID") or "").upper() != currency_code:
                raise UBLSchemaError("LINE_CURRENCY_MISMATCH", f"Line {idx} currency mismatch.")
            le_val = _parse_strict_decimal(le_el.text, f"InvoiceLine[{idx}].LineExtensionAmount")
            if le_val < Decimal("0"):
                raise UBLSchemaError("NEGATIVE_LINE_AMOUNT", f"Line {idx} negative amount.")
            line_ext_sum += le_val
        lmt = _find_unique_child(root, _cac("LegalMonetaryTotal"), required=True)
        assert lmt is not None
        hdr_le_el = _find_unique_child(lmt, _cbc("LineExtensionAmount"), required=True)
        pay_el = _find_unique_child(lmt, _cbc("PayableAmount"), required=True)
        assert hdr_le_el is not None and pay_el is not None
        hdr_le_val = _parse_strict_decimal(hdr_le_el.text, "LegalMonetaryTotal.LineExtensionAmount")
        pay_val = _parse_strict_decimal(pay_el.text, "LegalMonetaryTotal.PayableAmount")
        if (pay_el.attrib.get("currencyID") or "").upper() != currency_code:
            raise UBLSchemaError("PAYABLE_CURRENCY_MISMATCH", "PayableAmount currencyID mismatch.")
        if pay_val < Decimal("0"):
            raise UBLSchemaError("NEGATIVE_PAYABLE", "PayableAmount cannot be negative.")
        line_ext_sum_micro = _to_micro_usd(line_ext_sum)
        if abs(line_ext_sum_micro - _to_micro_usd(hdr_le_val)) > 10_000:
            raise UBLSchemaError("INVOICE_LINE_CONSERVATION_VIOLATION", "LineExtensionAmount sum mismatch.")
        tax_excl_el = _find_unique_child(lmt, _cbc("TaxExclusiveAmount"), required=False)
        tax_incl_el = _find_unique_child(lmt, _cbc("TaxInclusiveAmount"), required=False)
        tax_total_el = _find_unique_child(root, _cac("TaxTotal"), required=False)
        if tax_excl_el is not None and tax_incl_el is not None and tax_total_el is not None:
            tax_amt_el = _find_unique_child(tax_total_el, _cbc("TaxAmount"), required=True)
            assert tax_amt_el is not None
            te_m = _to_micro_usd(_parse_strict_decimal(tax_excl_el.text, "TaxExclusiveAmount"))
            ta_m = _to_micro_usd(_parse_strict_decimal(tax_amt_el.text, "TaxAmount"))
            ti_m = _to_micro_usd(_parse_strict_decimal(tax_incl_el.text, "TaxInclusiveAmount"))
            if abs((te_m + ta_m) - ti_m) > 10_000:
                raise UBLSchemaError("INVOICE_TAX_CONSERVATION_VIOLATION", "TaxExclusiveAmount + TaxAmount != TaxInclusiveAmount.")
        payable_micro = _to_micro_usd(pay_val)
    else:
        dsp_lines = [c for c in root if c.tag == _cac("DespatchLine")]
        if not dsp_lines:
            raise UBLSchemaError("UBL_NO_LINES", "DespatchAdvice requires at least one cac:DespatchLine.")
        line_count = len(dsp_lines)
        for idx, line in enumerate(dsp_lines, start=1):
            q_el = _find_unique_child(line, _cbc("DeliveredQuantity"), required=True)
            assert q_el is not None
            q_val = _parse_strict_decimal(q_el.text, f"DespatchLine[{idx}].DeliveredQuantity")
            if q_val < Decimal("0"):
                raise UBLSchemaError("NEGATIVE_LINE_QTY", f"DespatchLine {idx} negative qty.")
            total_qty += q_val
        shipment = _find_unique_child(root, _cac("Shipment"), required=False)
        if shipment is not None:
            gw_el = _find_unique_child(shipment, _cbc("GrossWeightMeasure"), required=False)
            if gw_el is not None and gw_el.text:
                gw_val = _parse_strict_decimal(gw_el.text, "Shipment.GrossWeightMeasure")
                unit = (gw_el.attrib.get("unitCode") or "KGM").strip().upper()
                if unit not in MASS_UNIT_TO_KG:
                    raise UBLSchemaError("UNSUPPORTED_MASS_UNIT", f"Unsupported unitCode: {unit!r}")
                if gw_val <= Decimal("0"):
                    raise UBLSchemaError("NON_POSITIVE_WEIGHT", "GrossWeightMeasure must be > 0.")
                gross_weight_kg_str = str((gw_val * MASS_UNIT_TO_KG[unit]).quantize(KG_QUANT, rounding=ROUND_HALF_UP))

    if declared_line_count_raw is not None:
        try:
            decl_cnt = int(declared_line_count_raw)
        except ValueError as exc:
            raise UBLSchemaError("INVALID_LINE_COUNT", "Non-integer LineCountNumeric.") from exc
        if decl_cnt != line_count:
            raise UBLSchemaError("LINE_COUNT_MISMATCH", f"LineCountNumeric={decl_cnt} != {line_count}.")

    canonical = json.dumps(
        {
            "doc_type": doc_type, "document_id": doc_id, "uuid_ettn": uuid_ettn,
            "supplier": f"{supplier.scheme_id}:{supplier.tax_id}",
            "customer": f"{customer.scheme_id}:{customer.tax_id}",
            "line_count": line_count, "payable_micro_usd": payable_micro,
            "gross_weight_kg": gross_weight_kg_str, "xml_sha256": sec_metrics.xml_sha256,
        },
        sort_keys=True, separators=(",", ":"),
    )
    return ParsedUBLTRDocument(
        document_type=doc_type, ubl_version_id=ubl_version, customization_id=customization_id,
        profile_id=profile_id, document_id=doc_id, uuid_ettn=uuid_ettn, issue_date=issue_date_str,
        supplier=supplier, customer=customer, line_count=line_count, total_quantity=str(total_qty),
        currency_code=currency_code, line_extension_sum_micro_usd=line_ext_sum_micro,
        payable_amount_micro_usd=payable_micro, gross_weight_kg=gross_weight_kg_str,
        notes_count=notes_count, security_metrics=sec_metrics, merkle_leaf_sha256=merkle_leaf_sha256(canonical),
    )
