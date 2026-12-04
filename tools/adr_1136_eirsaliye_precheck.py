#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""CLI & tool entry-point mirror of `alpess/adr_1136_eirsaliye_precheck.py` (EYLEM-2409)."""

from __future__ import annotations

import argparse
from decimal import Decimal
import json
from pathlib import Path
import sys
from typing import Any, Dict, Optional, Sequence

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from alpess.adr_1136_eirsaliye_precheck import (  # noqa: E402
    ADR1136ValidationError,
    ADR_1136_CAT2_TABLE_SINGLE_LIMIT_KG_OR_L,
    ADR_1136_MULTIPLIERS,
    ADR_1136_POINT_LIMIT,
    Adr1136CargoItem,
    Adr1136PrecheckResult,
    CarrierPrecheckContext,
    EMPTY_UNCLEANED_HINT_RE,
    MICRO_SCALE,
    REC20_NOMINAL_FACTORS,
    SUPPRESSIBLE_PARTIAL_LOAD_WARNINGS,
    TANK_OR_BULK_HINT_RE,
    adr_752_manifest_compatible,
    adr_752_pair_compatible,
    compute_adr_1136_points,
    convert_rec20_to_nominal_kg_or_l,
    effective_transport_category,
    evaluate_eirsaliye_adr_1136_precheck,
    evaluate_ubl_despatch_xml_adr_1136,
    normalize_adr_class,
    normalize_un_code,
    parse_category_from_text_hint,
)


def run_self_test() -> Dict[str, Any]:
    partial_items = (
        Adr1136CargoItem("1", "UN1263", "3", 2, Decimal("300"), "LTR", item_name="Endustriyel Boya"),
        Adr1136CargoItem("2", "UN1202", "3", 3, Decimal("100"), "LTR", item_name="Motorin Bidon"),
        Adr1136CargoItem("3", "UN1350", "4.1", 4, Decimal("2500"), "KGM", item_name="Kati Kukurt"),
    )
    std_carrier = CarrierPrecheckContext(
        carrier_license="K1",
        uetds_active=True,
        has_orange_plate=False,
        has_src5_driver_cert=False,
        has_t9_vehicle_cert=False,
        has_written_instructions_543=False,
        has_2kg_fire_extinguisher=True,
        quoted_adr_surcharge_usd=Decimal("125.00"),
    )
    res_exempt = evaluate_eirsaliye_adr_1136_precheck(partial_items, std_carrier)
    assert res_exempt.total_points == Decimal("1000")
    assert res_exempt.exempt_1136 is True
    assert res_exempt.can_issue_eirsaliye is True
    assert res_exempt.active_adr_warnings == ()
    assert "WARN_ADR_ORANGE_PLATE_REQUIRED" in res_exempt.suppressed_adr_warnings
    assert "WARN_ADR_FULL_SRC5_DRIVER_COST" in res_exempt.suppressed_adr_warnings
    assert res_exempt.suppressed_adr_surcharge_usd == Decimal("125.00")

    over_items = partial_items + (
        Adr1136CargoItem("4", "UN1090", "3", 2, Decimal("1"), "KGM", item_name="Aseton Ek Koli"),
    )
    res_over = evaluate_eirsaliye_adr_1136_precheck(over_items, std_carrier)
    assert res_over.total_points == Decimal("1003")
    assert res_over.exempt_1136 is False
    assert res_over.can_issue_eirsaliye is False
    assert "ADR_ORANGE_PLATE_REQUIRED" in res_over.blocking_errors
    assert "ADR_FULL_SRC5_DRIVER_CERT_REQUIRED" in res_over.blocking_errors

    return {
        "status": "PASS",
        "exempt_1000_points": str(res_exempt.total_points),
        "exempt_suppressed_warnings": list(res_exempt.suppressed_adr_warnings),
        "suppressed_surcharge_usd": f"{res_exempt.suppressed_adr_surcharge_usd} USD",
        "over_1003_blocked": not res_over.can_issue_eirsaliye,
        "audit_jcs_sha256": res_exempt.audit_jcs_sha256,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ADR 1.1.3.6 1000-Point Pre-e-Irsaliye Gate")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic self-test")
    args = parser.parse_args(argv)
    if args.self_test:
        out = run_self_test()
        print(json.dumps(out, indent=2, ensure_ascii=False))
        return 0
    parser.print_help()
    return 0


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
    "main",
    "normalize_adr_class",
    "normalize_un_code",
    "parse_category_from_text_hint",
    "run_self_test",
]

if __name__ == "__main__":
    raise SystemExit(main())
