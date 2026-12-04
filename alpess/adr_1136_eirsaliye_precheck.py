# -*- coding: utf-8 -*-
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""UNECE ADR 1.1.3.6 1000-Point Rule Deterministic Pre-e-Irsaliye (DespatchAdvice) Gate.

Implements deterministic pre-issuance control before cutting a GIB UBL-TR 2.1
DespatchAdvice (e-Irsaliye) to a road freight carrier:
  - Statutory Transport Category multipliers (ADR 1.1.3.6.3 / 1.1.3.6.4):
      Kat 1: x50, Kat 2: x3, Kat 3: x1, Kat 4: x0
      (Kat 0: maximum allowed quantity is 0; any positive quantity disqualifies 1.1.3.6).
  - Exact rational / Decimal arithmetic with UN/ECE Rec 20 mass & volume normalization
    (KGM, GRM, MGM, TNE, LTR, MLT, DMQ, CMQ, MTQ -> nominal kg / L),
    zero binary64 floating-point drift, and zero premature per-line or per-category ceiling.
  - Empty uncleaned packagings (ADR 1.1.3.6.3): Cat 1/2/3 map to Cat 4 (x0), whereas
    Cat 0 empty uncleaned packagings remain Cat 0 (forbidden under 1.1.3.6).
  - Carriage mode enforcement: only PACKAGED partial loads qualify; TANK and BULK
    shipments always require full ADR regardless of point total.
  - Automatic suppression of unnecessary ADR orange-plate, T9 vehicle approval,
    ADR 5.4.3 written instructions, ADR 8.6.4 tunnel restriction, and full SRC-5 driver
    cost warnings on qualifying <= 1000-point partial loads, while still enforcing
    non-waivable safety invariants (valid UN code, ADR 7.5.2 mixed-loading compatibility,
    ADR 8.1.4.2 2 kg fire extinguisher, and Turkish U-ETDS registration).

Currency Policy: Strictly USD (Decimal cents / integer micro-USD); zero chr(36).
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, InvalidOperation, ROUND_HALF_UP
from fractions import Fraction
import hashlib
import json
import math
import re
from types import MappingProxyType
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

ADR_1136_MULTIPLIERS: Mapping[int, int] = MappingProxyType({1: 50, 2: 3, 3: 1, 4: 0})
ADR_1136_POINT_LIMIT: int = 1000
ADR_1136_CAT2_TABLE_SINGLE_LIMIT_KG_OR_L: int = 333
MICRO_SCALE: int = 1_000_000
CENT_QUANT = Decimal("0.01")
QTY_QUANT = Decimal("0.000001")

VALID_TRANSPORT_CATEGORIES = frozenset({0, 1, 2, 3, 4})
VALID_CARRIAGE_MODES = frozenset({"PACKAGED", "TANK", "BULK"})
VALID_CARRIER_LICENSES = frozenset({"K1", "K2", "K3", "L1"})
VALID_ADR_CLASSES = frozenset(
    {"1", "2", "3", "4.1", "4.2", "4.3", "5.1", "5.2", "6.1", "6.2", "7", "8", "9"}
)

UN_CODE_RE = re.compile(r"\A(?:UN)?([0-9]{4})\Z")
ASCII_DECIMAL_RE = re.compile(r"\A[+-]?(?:[0-9]+(?:\.[0-9]+)?|\.[0-9]+)\Z")
CATEGORY_HINT_RE = re.compile(
    r"\b(?:ADR[_\s-]*)?(?:KAT(?:EGORI)?|CAT(?:EGORY)?|TASIMA[_\s-]*KATEGORISI)\s*[:=]?\s*([0-4])\b",
    re.IGNORECASE,
)
EMPTY_UNCLEANED_HINT_RE = re.compile(
    r"\b(?:EMPTY[_\s-]*UNCLEANED|BOS[_\s-]*TEMIZLENMEMIS)\b",
    re.IGNORECASE,
)
TANK_OR_BULK_HINT_RE = re.compile(
    r"\b(?:ADR[_\s-]*TANK|TANKER|DOKME[_\s-]*YUK|BULK[_\s-]*CONTAINER)\b",
    re.IGNORECASE,
)

# Exact UN/ECE Rec 20 conversion to nominal kg (mass) or L (volume) per ADR 1.1.3.6.3 Note a
REC20_NOMINAL_FACTORS: Mapping[str, Fraction] = MappingProxyType(
    {
        "KGM": Fraction(1, 1),
        "KG": Fraction(1, 1),
        "GRM": Fraction(1, 1000),
        "G": Fraction(1, 1000),
        "MGM": Fraction(1, 1_000_000),
        "TNE": Fraction(1000, 1),
        "TON": Fraction(1000, 1),
        "LTR": Fraction(1, 1),
        "LT": Fraction(1, 1),
        "L": Fraction(1, 1),
        "DMQ": Fraction(1, 1),
        "MLT": Fraction(1, 1000),
        "ML": Fraction(1, 1000),
        "CMQ": Fraction(1, 1000),
        "MTQ": Fraction(1000, 1),
    }
)

SUPPRESSIBLE_PARTIAL_LOAD_WARNINGS: Tuple[str, ...] = (
    "WARN_ADR_ORANGE_PLATE_REQUIRED",
    "WARN_ADR_FULL_SRC5_DRIVER_COST",
    "WARN_ADR_T9_VEHICLE_APPROVAL_REQUIRED",
    "WARN_ADR_5_4_3_WRITTEN_INSTRUCTIONS_REQUIRED",
    "WARN_ADR_8_6_4_TUNNEL_RESTRICTION",
)


class ADR1136ValidationError(ValueError):
    """Fail-closed validation error for ADR 1.1.3.6 pre-e-Irsaliye checks."""

    def __init__(self, error_code: str, detail: str = "") -> None:
        self.error_code = error_code
        self.detail = detail or error_code
        super().__init__(f"{error_code}: {self.detail}" if detail else error_code)


def _require_strict_bool(value: Any, field_name: str) -> bool:
    if type(value) is not bool:
        raise ADR1136ValidationError(
            "ERR_INVALID_BOOL_FIELD",
            f"Field '{field_name}' must be strict bool, got {type(value).__name__}.",
        )
    return value


def normalize_un_code(raw_un: str) -> str:
    if not isinstance(raw_un, str):
        raise ADR1136ValidationError("ERR_INVALID_UN_CODE", "UN code must be a string.")
    cleaned = raw_un.strip().upper()
    if not cleaned.isascii():
        raise ADR1136ValidationError("ERR_INVALID_UN_CODE", f"Non-ASCII UN code: {raw_un!r}.")
    m = UN_CODE_RE.match(cleaned)
    if not m:
        raise ADR1136ValidationError("ERR_INVALID_UN_CODE", f"Malformed UN code: {raw_un!r}.")
    digits = m.group(1)
    num = int(digits)
    if not (4 <= num <= 3599):
        raise ADR1136ValidationError(
            "ERR_UN_CODE_OUT_OF_RANGE",
            f"UN number UN{digits} outside statutory 0004..3599 range.",
        )
    return f"UN{digits}"


def normalize_adr_class(raw_class: str) -> str:
    if not isinstance(raw_class, str):
        raise ADR1136ValidationError("ERR_INVALID_ADR_CLASS", "ADR class must be a string.")
    cleaned = raw_class.strip().upper()
    if cleaned.startswith("CLASS_"):
        cleaned = cleaned[len("CLASS_") :]
    if cleaned not in VALID_ADR_CLASSES:
        raise ADR1136ValidationError(
            "ERR_INVALID_ADR_CLASS",
            f"Unsupported ADR hazard class: {raw_class!r}.",
        )
    return cleaned


def _major_class_prefix(adr_class: str) -> str:
    return adr_class.split(".", 1)[0]


def adr_752_pair_compatible(class_a: str, class_b: str) -> bool:
    """Symmetric ADR 7.5.2.1 mixed-loading compatibility gate for packaged goods."""
    ma = _major_class_prefix(class_a)
    mb = _major_class_prefix(class_b)
    if ma == "1" and mb == "1":
        return True
    if ma == "1" or mb == "1":
        return False
    incompat_5 = {"2", "3", "4", "7", "8"}
    if (ma == "5" and mb in incompat_5) or (mb == "5" and ma in incompat_5):
        return False
    if (ma == "4" and mb == "2") or (mb == "4" and ma == "2"):
        return False
    return True


def adr_752_manifest_compatible(classes: Sequence[str]) -> bool:
    n = len(classes)
    for i in range(n):
        for j in range(i + 1, n):
            if not adr_752_pair_compatible(classes[i], classes[j]):
                return False
    return True


def _parse_exact_nonneg_decimal(value: Any, field_name: str) -> Decimal:
    if isinstance(value, bool):
        raise ADR1136ValidationError(
            "ERR_BOOL_QUANTITY_FORBIDDEN",
            f"Boolean value rejected for '{field_name}'.",
        )
    if isinstance(value, int):
        dec = Decimal(value)
    elif isinstance(value, Decimal):
        if not value.is_finite():
            raise ADR1136ValidationError(
                "ERR_NON_FINITE_QUANTITY",
                f"Non-finite Decimal rejected for '{field_name}'.",
            )
        dec = value
    elif isinstance(value, float):
        if not math.isfinite(value):
            raise ADR1136ValidationError(
                "ERR_NON_FINITE_QUANTITY",
                f"Non-finite float rejected for '{field_name}'.",
            )
        dec = Decimal(str(value))
    elif isinstance(value, str):
        s = value.strip()
        if not s or not s.isascii() or not ASCII_DECIMAL_RE.match(s):
            raise ADR1136ValidationError(
                "ERR_INVALID_DECIMAL_STRING",
                f"Invalid ASCII decimal quantity for '{field_name}': {value!r}.",
            )
        try:
            dec = Decimal(s)
        except InvalidOperation as exc:
            raise ADR1136ValidationError("ERR_INVALID_DECIMAL_STRING", str(exc)) from exc
    else:
        raise ADR1136ValidationError(
            "ERR_UNSUPPORTED_QUANTITY_TYPE",
            f"Unsupported type {type(value).__name__} for '{field_name}'.",
        )
    if dec < Decimal("0"):
        raise ADR1136ValidationError(
            "ERR_NEGATIVE_QUANTITY",
            f"Negative quantity {dec} rejected for '{field_name}'.",
        )
    return dec


def _decimal_to_fraction(dec: Decimal) -> Fraction:
    sign, digits, exp = dec.as_tuple()
    if not isinstance(exp, int):
        raise ADR1136ValidationError("ERR_NON_FINITE_QUANTITY", "Non-finite Decimal exponent.")
    int_val = 0
    for d in digits:
        int_val = int_val * 10 + d
    if sign:
        int_val = -int_val
    if exp >= 0:
        return Fraction(int_val * (10**exp), 1)
    return Fraction(int_val, 10 ** (-exp))


def _fraction_to_clean_decimal_str(frac: Fraction) -> str:
    """Convert rational Fraction whose denominator divides 10^k to exact Decimal string,
    or round to 6 decimal places only for display while preserving exact numerator/denominator in JCS."""
    if frac == 0:
        return "0"
    num = frac.numerator
    den = frac.denominator
    d_rem = den
    pow2 = 0
    pow5 = 0
    while d_rem % 2 == 0:
        d_rem //= 2
        pow2 += 1
    while d_rem % 5 == 0:
        d_rem //= 5
        pow5 += 1
    if d_rem == 1:
        k = max(pow2, pow5)
        scaled = num * (5 ** (k - pow5)) * (2 ** (k - pow2))
        dec = Decimal(scaled).scaleb(-k).normalize()
        s = format(dec, "f")
        return "0" if s == "-0" else s
    dec_approx = (Decimal(num) / Decimal(den)).quantize(QTY_QUANT, rounding=ROUND_HALF_UP)
    return format(dec_approx, "f")


def convert_rec20_to_nominal_kg_or_l(quantity: Any, unit_code: str) -> Fraction:
    """Convert UN/ECE Rec 20 mass or volume quantity to exact nominal kg or L Fraction."""
    dec = _parse_exact_nonneg_decimal(quantity, "net_quantity")
    if not isinstance(unit_code, str) or not unit_code.strip():
        raise ADR1136ValidationError("ERR_MISSING_UNIT_CODE", "Unit code must be non-empty.")
    norm_unit = unit_code.strip().upper()
    factor = REC20_NOMINAL_FACTORS.get(norm_unit)
    if factor is None:
        raise ADR1136ValidationError(
            "ERR_UNSUPPORTED_ADR_UNIT_CODE",
            f"Unit '{norm_unit}' cannot be deterministically mapped to ADR 1.1.3.6 kg/L without net mass/volume.",
        )
    return _decimal_to_fraction(dec) * factor


def effective_transport_category(transport_category: int, empty_uncleaned_packaging: bool) -> int:
    """Apply UNECE ADR 1.1.3.6.3 empty uncleaned packaging category transition.

    Empty uncleaned packagings having contained substances of Cat 1, 2, or 3 map to Cat 4 (x0),
    whereas empty uncleaned packagings having contained Cat 0 remain Cat 0 (forbidden).
    """
    if type(transport_category) is not int or transport_category not in VALID_TRANSPORT_CATEGORIES:
        raise ADR1136ValidationError(
            "ERR_INVALID_TRANSPORT_CATEGORY",
            f"Transport category must be strict int in 0..4, got {transport_category!r}.",
        )
    _require_strict_bool(empty_uncleaned_packaging, "empty_uncleaned_packaging")
    if empty_uncleaned_packaging and transport_category in (1, 2, 3):
        return 4
    return transport_category


def _jcs_sha256(obj: Mapping[str, Any]) -> str:
    def _guard(v: Any) -> None:
        if isinstance(v, float):
            raise TypeError("Floats are forbidden in canonical JCS receipts.")
        if isinstance(v, Mapping):
            for val in v.values():
                _guard(val)
        elif isinstance(v, (list, tuple)):
            for item in v:
                _guard(item)

    _guard(obj)
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    if raw.count(36) != 0:
        raise AssertionError("KURAL-3 violation: chr(36) detected in canonical JCS payload.")
    return hashlib.sha256(raw).hexdigest()


@dataclass(frozen=True)
class Adr1136CargoItem:
    line_id: str
    un_code: str
    adr_class: str
    transport_category: int
    net_quantity: int | Decimal | str | float
    unit_code: str = "KGM"
    empty_uncleaned_packaging: bool = False
    item_name: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.line_id, str) or not self.line_id.strip():
            raise ADR1136ValidationError("ERR_EMPTY_LINE_ID", "line_id must be a non-empty string.")
        object.__setattr__(self, "un_code", normalize_un_code(self.un_code))
        object.__setattr__(self, "adr_class", normalize_adr_class(self.adr_class))
        if type(self.transport_category) is not int or self.transport_category not in VALID_TRANSPORT_CATEGORIES:
            raise ADR1136ValidationError(
                "ERR_INVALID_TRANSPORT_CATEGORY",
                f"Line {self.line_id}: transport_category must be strict int in 0..4.",
            )
        _require_strict_bool(self.empty_uncleaned_packaging, "empty_uncleaned_packaging")
        convert_rec20_to_nominal_kg_or_l(self.net_quantity, self.unit_code)


@dataclass(frozen=True)
class CarrierPrecheckContext:
    carrier_vkn_tckn: Optional[str] = None
    vehicle_plate: Optional[str] = None
    carrier_license: str = "K1"
    uetds_active: bool = True
    has_orange_plate: bool = False
    has_src5_driver_cert: bool = False
    has_t9_vehicle_cert: bool = False
    has_written_instructions_543: bool = False
    has_2kg_fire_extinguisher: bool = True
    quoted_adr_surcharge_usd: Decimal | int | str = Decimal("0.00")

    def __post_init__(self) -> None:
        lic = str(self.carrier_license or "").strip().upper()
        if lic not in VALID_CARRIER_LICENSES:
            raise ADR1136ValidationError(
                "ERR_INVALID_CARRIER_LICENSE",
                f"Unsupported carrier license: {self.carrier_license!r}.",
            )
        object.__setattr__(self, "carrier_license", lic)
        for b_fld in (
            "uetds_active",
            "has_orange_plate",
            "has_src5_driver_cert",
            "has_t9_vehicle_cert",
            "has_written_instructions_543",
            "has_2kg_fire_extinguisher",
        ):
            _require_strict_bool(getattr(self, b_fld), b_fld)
        surcharge = _parse_exact_nonneg_decimal(self.quoted_adr_surcharge_usd, "quoted_adr_surcharge_usd")
        object.__setattr__(self, "quoted_adr_surcharge_usd", surcharge.quantize(CENT_QUANT, rounding=ROUND_HALF_UP))


@dataclass(frozen=True)
class Adr1136PrecheckResult:
    has_hazmat: bool
    carriage_mode: str
    category_quantities_kg_or_l: Dict[int, Decimal]
    category_points: Dict[int, Decimal]
    total_points: Decimal
    total_points_exact_num: int
    total_points_exact_den: int
    total_points_ceiling_int: int
    point_limit: int
    headroom_points: Decimal
    has_cat0: bool
    cat2_exceeds_333_table_note: bool
    exempt_1136: bool
    regime: str
    disqualifier_reasons: Tuple[str, ...]
    requires_orange_plate: bool
    requires_full_src5_driver: bool
    requires_t9_vehicle_cert: bool
    requires_written_instructions_543: bool
    suppressed_adr_warnings: Tuple[str, ...]
    active_adr_warnings: Tuple[str, ...]
    blocking_errors: Tuple[str, ...]
    can_issue_eirsaliye: bool
    suppressed_adr_surcharge_usd: Decimal
    ubl_despatch_note: str
    audit_jcs_sha256: str


def evaluate_eirsaliye_adr_1136_precheck(
    items: Sequence[Adr1136CargoItem],
    carrier: Optional[CarrierPrecheckContext] = None,
    *,
    carriage_mode: str = "PACKAGED",
    enforce_table_11363_cat2_333_cap: bool = False,
) -> Adr1136PrecheckResult:
    """Deterministically compute ADR 1.1.3.6 points (Kat1 x50, Kat2 x3, Kat3 x1, Kat4 x0)
    and suppress unnecessary ADR orange-plate & full-SRC5 warnings on <= 1000-point partial loads
    before issuing GIB UBL-TR DespatchAdvice (e-Irsaliye) to the carrier."""
    if not isinstance(carriage_mode, str) or carriage_mode.strip().upper() not in VALID_CARRIAGE_MODES:
        raise ADR1136ValidationError(
            "ERR_INVALID_CARRIAGE_MODE",
            f"carriage_mode must be one of {sorted(VALID_CARRIAGE_MODES)}, got {carriage_mode!r}.",
        )
    norm_mode = carriage_mode.strip().upper()
    _require_strict_bool(enforce_table_11363_cat2_333_cap, "enforce_table_11363_cat2_333_cap")
    eff_carrier = carrier if carrier is not None else CarrierPrecheckContext()

    cat_qty_frac: Dict[int, Fraction] = {0: Fraction(0), 1: Fraction(0), 2: Fraction(0), 3: Fraction(0), 4: Fraction(0)}
    seen_line_ids: set[str] = set()
    active_hazmat_classes: List[str] = []
    positive_hazmat_count = 0
    has_cat0 = False

    for item in items:
        if not isinstance(item, Adr1136CargoItem):
            raise ADR1136ValidationError(
                "ERR_INVALID_CARGO_ITEM",
                f"Expected Adr1136CargoItem, got {type(item).__name__}.",
            )
        if item.line_id in seen_line_ids:
            raise ADR1136ValidationError(
                "ERR_DUPLICATE_LINE_ID",
                f"Duplicate cargo line_id: {item.line_id!r}.",
            )
        seen_line_ids.add(item.line_id)
        q_frac = convert_rec20_to_nominal_kg_or_l(item.net_quantity, item.unit_code)
        eff_cat = effective_transport_category(item.transport_category, item.empty_uncleaned_packaging)
        if q_frac == 0 and not item.empty_uncleaned_packaging:
            continue
        positive_hazmat_count += 1
        active_hazmat_classes.append(item.adr_class)
        if eff_cat == 0 and (q_frac > 0 or item.empty_uncleaned_packaging):
            has_cat0 = True
        cat_qty_frac[eff_cat] += q_frac

    has_hazmat = positive_hazmat_count > 0
    cat_pts_frac: Dict[int, Fraction] = {
        c: cat_qty_frac[c] * ADR_1136_MULTIPLIERS[c] for c in (1, 2, 3, 4)
    }
    total_pts_frac: Fraction = cat_pts_frac[1] + cat_pts_frac[2] + cat_pts_frac[3] + cat_pts_frac[4]
    total_pts_ceil = math.ceil(total_pts_frac)
    cat2_over_333 = cat_qty_frac[2] > Fraction(ADR_1136_CAT2_TABLE_SINGLE_LIMIT_KG_OR_L, 1)

    disqualifiers: List[str] = []
    if has_hazmat:
        if norm_mode != "PACKAGED":
            disqualifiers.append(f"ADR_1136_NON_PACKAGED_{norm_mode}")
        if has_cat0:
            disqualifiers.append("ADR_1136_CAT0_FORBIDDEN")
        if total_pts_frac > Fraction(ADR_1136_POINT_LIMIT, 1):
            disqualifiers.append("ADR_1136_POINTS_EXCEED_1000")
        if enforce_table_11363_cat2_333_cap and cat2_over_333:
            disqualifiers.append("ADR_11363_TABLE_CAT2_EXCEEDS_333")

    exempt_1136 = bool(has_hazmat and not disqualifiers)

    if not has_hazmat:
        regime = "NON_HAZMAT"
    elif exempt_1136:
        regime = "ADR_1_1_3_6_EXEMPT_PARTIAL_LOAD"
    else:
        regime = "FULL_ADR_MANDATORY"

    requires_full_adr = bool(has_hazmat and not exempt_1136)
    suppressed_warnings: List[str] = []
    active_warnings: List[str] = []
    blocking_errors: List[str] = []

    if has_hazmat:
        if not adr_752_manifest_compatible(active_hazmat_classes):
            blocking_errors.append("ADR_7_5_2_MIXED_LOAD_CONFLICT")
        if not eff_carrier.has_2kg_fire_extinguisher:
            blocking_errors.append("ADR_8_1_4_2_FIRE_EXTINGUISHER_2KG_MISSING")
        if not eff_carrier.uetds_active:
            blocking_errors.append(
                "KTY_M40_6_K2_HAZMAT_UETDS_INACTIVE"
                if eff_carrier.carrier_license == "K2"
                else "UETDS_CARRIER_INACTIVE"
            )

    suppressed_surcharge_usd = Decimal("0.00")
    if exempt_1136:
        if not eff_carrier.has_orange_plate:
            suppressed_warnings.append("WARN_ADR_ORANGE_PLATE_REQUIRED")
        if not eff_carrier.has_src5_driver_cert:
            suppressed_warnings.append("WARN_ADR_FULL_SRC5_DRIVER_COST")
        if not eff_carrier.has_t9_vehicle_cert:
            suppressed_warnings.append("WARN_ADR_T9_VEHICLE_APPROVAL_REQUIRED")
        if not eff_carrier.has_written_instructions_543:
            suppressed_warnings.append("WARN_ADR_5_4_3_WRITTEN_INSTRUCTIONS_REQUIRED")
        suppressed_warnings.append("WARN_ADR_8_6_4_TUNNEL_RESTRICTION")
        if eff_carrier.quoted_adr_surcharge_usd > Decimal("0.00"):
            suppressed_surcharge_usd = eff_carrier.quoted_adr_surcharge_usd
            suppressed_warnings.append("WARN_UNNECESSARY_ADR_SURCHARGE_SUPPRESSED")
    elif requires_full_adr:
        if not eff_carrier.has_orange_plate:
            active_warnings.append("WARN_ADR_ORANGE_PLATE_REQUIRED")
            blocking_errors.append("ADR_ORANGE_PLATE_REQUIRED")
        if not eff_carrier.has_src5_driver_cert:
            active_warnings.append("WARN_ADR_FULL_SRC5_DRIVER_COST")
            blocking_errors.append("ADR_FULL_SRC5_DRIVER_CERT_REQUIRED")
        if not eff_carrier.has_t9_vehicle_cert:
            active_warnings.append("WARN_ADR_T9_VEHICLE_APPROVAL_REQUIRED")
            blocking_errors.append("ADR_T9_VEHICLE_CERT_REQUIRED")
        if not eff_carrier.has_written_instructions_543:
            active_warnings.append("WARN_ADR_5_4_3_WRITTEN_INSTRUCTIONS_REQUIRED")
            blocking_errors.append("ADR_5_4_3_WRITTEN_INSTRUCTIONS_REQUIRED")

    can_issue = len(blocking_errors) == 0

    cat_qty_dec: Dict[int, Decimal] = {
        c: Decimal(_fraction_to_clean_decimal_str(cat_qty_frac[c])) for c in (0, 1, 2, 3, 4)
    }
    cat_pts_dec: Dict[int, Decimal] = {
        c: Decimal(_fraction_to_clean_decimal_str(cat_pts_frac[c])) for c in (1, 2, 3, 4)
    }
    total_pts_str = _fraction_to_clean_decimal_str(total_pts_frac)
    total_pts_dec = Decimal(total_pts_str)
    if exempt_1136 or not has_hazmat:
        headroom_frac = max(Fraction(0, 1), Fraction(ADR_1136_POINT_LIMIT, 1) - total_pts_frac)
    else:
        headroom_frac = Fraction(0, 1)
    headroom_dec = Decimal(_fraction_to_clean_decimal_str(headroom_frac))

    if not has_hazmat:
        note_text = "ADR 1.1.3.6 Kontrolu: Tehlikeli madde satiri yok (0/1000 puan, standart e-Irsaliye)."
    elif exempt_1136:
        note_text = (
            f"ADR 1.1.3.6 Kismi Muafiyet (Parsiyel Yuk): "
            f"Kat1={cat_qty_dec[1]}x50={cat_pts_dec[1]}, "
            f"Kat2={cat_qty_dec[2]}x3={cat_pts_dec[2]}, "
            f"Kat3={cat_qty_dec[3]}x1={cat_pts_dec[3]}, "
            f"Kat4={cat_qty_dec[4]}x0=0 | "
            f"Toplam={total_pts_str}/1000 puan (Turuncu plaka ve tam ADR SRC-5 muaf)."
        )
    else:
        reasons_joined = ",".join(disqualifiers)
        note_text = (
            f"ADR Tam Rejim Zorunlu ({reasons_joined}): "
            f"Kat1={cat_qty_dec[1]}x50={cat_pts_dec[1]}, "
            f"Kat2={cat_qty_dec[2]}x3={cat_pts_dec[2]}, "
            f"Kat3={cat_qty_dec[3]}x1={cat_pts_dec[3]}, "
            f"Kat4={cat_qty_dec[4]}x0=0 | "
            f"Toplam={total_pts_str}/1000 puan (Turuncu plaka, T9 ve SRC-5 zorunlu)."
        )

    jcs_payload = {
        "schema": "alpess.adr1136.eirsaliye.precheck.v1",
        "has_hazmat": has_hazmat,
        "carriage_mode": norm_mode,
        "cat_qty_str": {str(c): _fraction_to_clean_decimal_str(cat_qty_frac[c]) for c in (0, 1, 2, 3, 4)},
        "total_points_num": total_pts_frac.numerator,
        "total_points_den": total_pts_frac.denominator,
        "point_limit": ADR_1136_POINT_LIMIT,
        "has_cat0": has_cat0,
        "exempt_1136": exempt_1136,
        "regime": regime,
        "disqualifier_reasons": list(disqualifiers),
        "suppressed_adr_warnings": list(suppressed_warnings),
        "active_adr_warnings": list(active_warnings),
        "blocking_errors": list(blocking_errors),
        "can_issue_eirsaliye": can_issue,
        "suppressed_adr_surcharge_usd_cents": int(
            (suppressed_surcharge_usd * 100).to_integral_value(rounding=ROUND_HALF_UP)
        ),
    }
    audit_hash = _jcs_sha256(jcs_payload)

    return Adr1136PrecheckResult(
        has_hazmat=has_hazmat,
        carriage_mode=norm_mode,
        category_quantities_kg_or_l=cat_qty_dec,
        category_points=cat_pts_dec,
        total_points=total_pts_dec,
        total_points_exact_num=total_pts_frac.numerator,
        total_points_exact_den=total_pts_frac.denominator,
        total_points_ceiling_int=total_pts_ceil,
        point_limit=ADR_1136_POINT_LIMIT,
        headroom_points=headroom_dec,
        has_cat0=has_cat0,
        cat2_exceeds_333_table_note=cat2_over_333,
        exempt_1136=exempt_1136,
        regime=regime,
        disqualifier_reasons=tuple(disqualifiers),
        requires_orange_plate=requires_full_adr,
        requires_full_src5_driver=requires_full_adr,
        requires_t9_vehicle_cert=requires_full_adr,
        requires_written_instructions_543=requires_full_adr,
        suppressed_adr_warnings=tuple(suppressed_warnings),
        active_adr_warnings=tuple(active_warnings),
        blocking_errors=tuple(blocking_errors),
        can_issue_eirsaliye=can_issue,
        suppressed_adr_surcharge_usd=suppressed_surcharge_usd,
        ubl_despatch_note=note_text,
        audit_jcs_sha256=audit_hash,
    )


def compute_adr_1136_points(
    items: Sequence[Adr1136CargoItem],
    *,
    carriage_mode: str = "PACKAGED",
    enforce_table_11363_cat2_333_cap: bool = False,
) -> Adr1136PrecheckResult:
    """Convenience wrapper computing ADR 1.1.3.6 points for default K1 partial-load precheck."""
    return evaluate_eirsaliye_adr_1136_precheck(
        items,
        carrier=None,
        carriage_mode=carriage_mode,
        enforce_table_11363_cat2_333_cap=enforce_table_11363_cat2_333_cap,
    )


def parse_category_from_text_hint(text: Optional[str]) -> Optional[int]:
    """Extract explicit ADR Transport Category 0..4 from UBL HazardousItem / Note text."""
    if not text:
        return None
    cleaned = text.strip()
    if cleaned in ("0", "1", "2", "3", "4"):
        return int(cleaned)
    m = CATEGORY_HINT_RE.search(cleaned)
    if m:
        return int(m.group(1))
    return None


def evaluate_ubl_despatch_xml_adr_1136(
    despatch_xml: bytes | str,
    carrier: Optional[CarrierPrecheckContext] = None,
    *,
    carriage_mode: Optional[str] = None,
    line_category_overrides: Optional[Mapping[str, int]] = None,
    enforce_table_11363_cat2_333_cap: bool = False,
) -> Tuple[Any, Adr1136PrecheckResult]:
    """Parse hardened GIB UBL-TR 2.1 DespatchAdvice XML and execute ADR 1.1.3.6 precheck."""
    from alpess.alpess_ubltr_reconcile import precheck_despatch_advice_adr_1136

    return precheck_despatch_advice_adr_1136(
        despatch_xml,
        carrier=carrier,
        carriage_mode=carriage_mode,
        line_category_overrides=line_category_overrides,
        enforce_table_11363_cat2_333_cap=enforce_table_11363_cat2_333_cap,
    )


__all__ = [
    "ADR1136ValidationError",
    "ADR_1136_CAT2_TABLE_SINGLE_LIMIT_KG_OR_L",
    "ADR_1136_MULTIPLIERS",
    "ADR_1136_POINT_LIMIT",
    "Adr1136CargoItem",
    "Adr1136PrecheckResult",
    "CarrierPrecheckContext",
    "EMPTY_UNCLEANED_HINT_RE",
    "MICRO_SCALE",
    "REC20_NOMINAL_FACTORS",
    "SUPPRESSIBLE_PARTIAL_LOAD_WARNINGS",
    "TANK_OR_BULK_HINT_RE",
    "adr_752_manifest_compatible",
    "adr_752_pair_compatible",
    "compute_adr_1136_points",
    "convert_rec20_to_nominal_kg_or_l",
    "effective_transport_category",
    "evaluate_eirsaliye_adr_1136_precheck",
    "evaluate_ubl_despatch_xml_adr_1136",
    "normalize_adr_class",
    "normalize_un_code",
    "parse_category_from_text_hint",
]
