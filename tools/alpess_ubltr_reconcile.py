#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Tool entry-point mirror of `alpess/alpess_ubltr_reconcile.py` for IS-AALPESS-22A51C, EYLEM-15365 & EYLEM-2409."""

from __future__ import annotations

import importlib.util
from pathlib import Path
import sys

_IMPL_MOD_NAME = "_alpess_ubltr_reconcile_impl"
_IMPL_PATH = Path(__file__).resolve().parents[1] / "alpess" / "alpess_ubltr_reconcile.py"

if _IMPL_MOD_NAME in sys.modules:
    _impl = sys.modules[_IMPL_MOD_NAME]
else:
    _spec = importlib.util.spec_from_file_location(_IMPL_MOD_NAME, _IMPL_PATH)
    if _spec is None or _spec.loader is None:
        raise ImportError("Cannot load alpess_ubltr_reconcile implementation")
    _impl = importlib.util.module_from_spec(_spec)
    sys.modules[_IMPL_MOD_NAME] = _impl
    _spec.loader.exec_module(_impl)

ADR1136ValidationError = _impl.ADR1136ValidationError
ADR_1136_MULTIPLIERS = _impl.ADR_1136_MULTIPLIERS
ADR_1136_POINT_LIMIT = _impl.ADR_1136_POINT_LIMIT
Adr1136CargoItem = _impl.Adr1136CargoItem
Adr1136PrecheckResult = _impl.Adr1136PrecheckResult
CENT_QUANT = _impl.CENT_QUANT
COUNT_UNIT_CODES = _impl.COUNT_UNIT_CODES
CarrierPrecheckContext = _impl.CarrierPrecheckContext
DamageAnnotation = _impl.DamageAnnotation
GIB_DOC_ID_RE = _impl.GIB_DOC_ID_RE
GPSTelemetryProof = _impl.GPSTelemetryProof
KG_QUANT = _impl.KG_QUANT
MASS_UNIT_TO_KG = _impl.MASS_UNIT_TO_KG
MICRO_USD_PER_USD = _impl.MICRO_USD_PER_USD
PCT_QUANT = _impl.PCT_QUANT
ParsedUBLDocument = _impl.ParsedUBLDocument
ShipmentContractSpec = _impl.ShipmentContractSpec
TRT_TZ = _impl.TRT_TZ
ThreeWayReconciliationResult = _impl.ThreeWayReconciliationResult
UBLLineSummary = _impl.UBLLineSummary
UBLParseError = _impl.UBLParseError
UBLSecurityError = _impl.UBLSecurityError
UBLTaxIdError = _impl.UBLTaxIdError
UBLUnitError = _impl.UBLUnitError
build_canonical_escrow_split = _impl.build_canonical_escrow_split
classify_damage_and_shortage = _impl.classify_damage_and_shortage
compute_adr_1136_points = _impl.compute_adr_1136_points
compute_pod_phase_coherence_bps = _impl.compute_pod_phase_coherence_bps
convert_mass_to_kg = _impl.convert_mass_to_kg
evaluate_eirsaliye_adr_1136_precheck = _impl.evaluate_eirsaliye_adr_1136_precheck
haversine_distance_m = _impl.haversine_distance_m
micro_to_usd_str = _impl.micro_to_usd_str
parse_ubl_datetime_utc = _impl.parse_ubl_datetime_utc
parse_ubl_tr_advice_xml = _impl.parse_ubl_tr_advice_xml
parse_ubl_tr_xml = _impl.parse_ubl_tr_xml
parse_xml_hardened = _impl.parse_xml_hardened
precheck_despatch_advice_adr_1136 = _impl.precheck_despatch_advice_adr_1136
reconcile_three_way = _impl.reconcile_three_way
usd_to_micro = _impl.usd_to_micro
validate_party_tax_id = _impl.validate_party_tax_id

__all__ = [
    "ADR1136ValidationError",
    "ADR_1136_MULTIPLIERS",
    "ADR_1136_POINT_LIMIT",
    "Adr1136CargoItem",
    "Adr1136PrecheckResult",
    "CENT_QUANT",
    "COUNT_UNIT_CODES",
    "CarrierPrecheckContext",
    "DamageAnnotation",
    "GIB_DOC_ID_RE",
    "GPSTelemetryProof",
    "KG_QUANT",
    "MASS_UNIT_TO_KG",
    "MICRO_USD_PER_USD",
    "PCT_QUANT",
    "ParsedUBLDocument",
    "ShipmentContractSpec",
    "TRT_TZ",
    "ThreeWayReconciliationResult",
    "UBLLineSummary",
    "UBLParseError",
    "UBLSecurityError",
    "UBLTaxIdError",
    "UBLUnitError",
    "build_canonical_escrow_split",
    "classify_damage_and_shortage",
    "compute_adr_1136_points",
    "compute_pod_phase_coherence_bps",
    "convert_mass_to_kg",
    "evaluate_eirsaliye_adr_1136_precheck",
    "haversine_distance_m",
    "micro_to_usd_str",
    "parse_ubl_datetime_utc",
    "parse_ubl_tr_advice_xml",
    "parse_ubl_tr_xml",
    "parse_xml_hardened",
    "precheck_despatch_advice_adr_1136",
    "reconcile_three_way",
    "usd_to_micro",
    "validate_party_tax_id",
]
