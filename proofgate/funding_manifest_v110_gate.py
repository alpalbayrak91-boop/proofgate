# SPDX-License-Identifier: MIT
"""Zero-dependency verifier for FLOSS funding.json v1.1.0 (Draft-07) and PG17 NLnet civil-time locks.

Enforces every structural rule of official https://fundingjson.org/schema/v1.1.0.json plus:
  1. Referential foreign-key closure (every plan.channels[*] GUID exists in funding.channels[*].guid).
  2. Globally unique GUIDs within projects[], channels[], and plans[].
  3. Cross-host wellKnown hostname parity and GitHub /blob/ vs /raw/ MIME advisory.
  4. Personal Gmail PII rejection across entity and channel fields.
  5. Exact microsecond-epoch PostgreSQL 17 TIMESTAMPTZ + AT TIME ZONE 'UTC' (11:00Z) vs
     Europe/Amsterdam (12:00 CET/CEST) EU Directive 2000/84/EC DST boundary verification.
"""
from __future__ import annotations

import calendar
import datetime
import math
import re
import urllib.parse
from typing import Any

US_PER_SECOND = 1_000_000
US_PER_MINUTE = 60_000_000
US_PER_HOUR = 3_600_000_000
US_PER_DAY = 86_400_000_000
UTC_1000Z_US = 10 * US_PER_HOUR
UTC_1100Z_US = 11 * US_PER_HOUR
UTC_1200Z_US = 12 * US_PER_HOUR

ENTITY_TYPES = frozenset({"individual", "group", "organisation", "other"})
ENTITY_ROLES = frozenset({"owner", "steward", "maintainer", "contributor", "other"})
CHANNEL_TYPES = frozenset({"bank", "payment-provider", "cheque", "cash", "other"})
PLAN_STATUSES = frozenset({"active", "inactive"})
PLAN_FREQUENCIES = frozenset({"one-time", "weekly", "fortnightly", "monthly", "yearly", "other"})

RE_HTTP_URL = re.compile(r"\Ahttps?://")
RE_WELL_KNOWN = re.compile(r"\Ahttps?://.*/\.well-known/funding-manifest-urls\Z")
RE_SLUG_NONEMPTY = re.compile(r"\A[a-z0-9-]+\Z")
RE_SLUG_OPT = re.compile(r"\A[a-z0-9-]*\Z")
RE_CURRENCY_ISO4217 = re.compile(r"\A[A-Z]{3}\Z")
RE_PERSONAL_GMAIL = re.compile(r"@[a-z0-9._-]*g(?:oogle)?mail\.com\b", re.IGNORECASE)

RE_PG_TIMESTAMPTZ = re.compile(
    r"\A"
    r"(?P<year>\d{4})-(?P<month>\d{2})-(?P<day>\d{2})"
    r"[T ]"
    r"(?P<hour>\d{2}):(?P<minute>\d{2}):(?P<second>\d{2})"
    r"(?:\.(?P<frac>\d{1,6}))?"
    r"\s*"
    r"(?P<tz>Z|[+-]\d{2}(?::?\d{2})?|[A-Za-z_]+/[A-Za-z_]+)"
    r"\Z"
)


def _is_plain_number(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val))


def _is_plain_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _validate_url_obj(
    obj: Any,
    path: str,
    *, 
    allow_empty_url: bool,
    strict_raw_wellknown: bool,
    errors: list[str],
    warnings: list[str],
) -> None:
    if not isinstance(obj, dict):
        errors.append(f"{path}:type_not_object")
        return
    if "url" not in obj:
        errors.append(f"{path}.url:missing_required")
        return
    url_val = obj.get("url")
    if not isinstance(url_val, str):
        errors.append(f"{path}.url:type_not_string")
        return
    if len(url_val) > 250:
        errors.append(f"{path}.url:maxLength_250_exceeded")
    if url_val == "":
        if not allow_empty_url:
            errors.append(f"{path}.url:pattern_http_required")
    elif not RE_HTTP_URL.match(url_val):
        errors.append(f"{path}.url:pattern_http_required")

    if "wellKnown" in obj and obj["wellKnown"] is not None:
        wk_val = obj["wellKnown"]
        if not isinstance(wk_val, str):
            errors.append(f"{path}.wellKnown:type_not_string")
            return
        if len(wk_val) > 250:
            errors.append(f"{path}.wellKnown:maxLength_250_exceeded")
        if wk_val != "" and not RE_WELL_KNOWN.match(wk_val):
            errors.append(f"{path}.wellKnown:pattern_invalid")
        if wk_val != "" and url_val != "":
            u_host = (urllib.parse.urlparse(url_val).hostname or "").lower()
            wk_host = (urllib.parse.urlparse(wk_val).hostname or "").lower()
            if u_host and wk_host and u_host != wk_host:
                errors.append(f"{path}.wellKnown:hostname_mismatch:{wk_host}!={u_host}")
            if wk_host == "github.com" and "/blob/" in wk_val:
                msg = f"{path}.wellKnown:github_blob_returns_text_html_prefer_raw_path"
                if strict_raw_wellknown:
                    errors.append(msg)
                else:
                    warnings.append(msg)


def audit_funding_manifest_v110(
    payload: Any,
    *,
    strict_v110: bool = True,
    forbid_personal_gmail: bool = True,
    strict_raw_wellknown: bool = False,
) -> dict[str, Any]:
    """Validate a parsed funding.json payload against FLOSS v1.1.0 Draft-07 and DEF-02 rules."""
    errors: list[str] = []
    warnings: list[str] = []

    if not isinstance(payload, dict):
        return {
            "valid": False,
            "errors": ["root:type_not_object"],
            "warnings": [],
            "stats": {"channels": 0, "plans": 0, "projects": 0},
        }

    for req_top in ("entity", "funding"):
        if req_top not in payload:
            errors.append(f"root.{req_top}:missing_required")

    version = payload.get("version")
    if version is not None and not isinstance(version, str):
        errors.append("version:type_not_string")
    if strict_v110 and version != "v1.1.0":
        errors.append(f"version:expected_v1.1.0_got_{version}")

    entity = payload.get("entity")
    if isinstance(entity, dict):
        for req_ent in ("type", "role", "name", "email", "description", "webpageUrl"):
            if req_ent not in entity:
                errors.append(f"entity.{req_ent}:missing_required")
        ent_type = entity.get("type")
        if ent_type is not None and (not isinstance(ent_type, str) or ent_type not in ENTITY_TYPES):
            errors.append(f"entity.type:enum_invalid:{ent_type}")
        ent_role = entity.get("role")
        if ent_role is not None and (not isinstance(ent_role, str) or ent_role not in ENTITY_ROLES):
            errors.append(f"entity.role:enum_invalid:{ent_role}")
        for s_field, max_len in (("name", 250), ("email", 250), ("phone", 32), ("description", 2000)):
            if s_field in entity and entity[s_field] is not None:
                val = entity[s_field]
                if not isinstance(val, str):
                    errors.append(f"entity.{s_field}:type_not_string")
                elif len(val) > max_len:
                    errors.append(f"entity.{s_field}:maxLength_{max_len}_exceeded")
        email_val = entity.get("email")
        if isinstance(email_val, str):
            if not email_val.strip():
                errors.append("entity.email:empty_email")
            if forbid_personal_gmail and RE_PERSONAL_GMAIL.search(email_val):
                errors.append("entity.email:personal_gmail_pii_forbidden")
        desc_val = entity.get("description")
        if forbid_personal_gmail and isinstance(desc_val, str) and RE_PERSONAL_GMAIL.search(desc_val):
            errors.append("entity.description:personal_gmail_pii_forbidden")
        if "webpageUrl" in entity:
            _validate_url_obj(
                entity["webpageUrl"],
                "entity.webpageUrl",
                allow_empty_url=True,
                strict_raw_wellknown=strict_raw_wellknown,
                errors=errors,
                warnings=warnings,
            )
    elif "entity" in payload:
        errors.append("entity:type_not_object")

    projects = payload.get("projects")
    project_count = 0
    if projects is not None:
        if not isinstance(projects, list):
            errors.append("projects:type_not_array")
        else:
            project_count = len(projects)
            seen_proj_guids: set[str] = set()
            for idx, proj in enumerate(projects):
                ppath = f"projects[{idx}]"
                if not isinstance(proj, dict):
                    errors.append(f"{ppath}:type_not_object")
                    continue
                for req_p in ("guid", "name", "description", "webpageUrl", "repositoryUrl", "licenses", "tags"):
                    if req_p not in proj:
                        errors.append(f"{ppath}.{req_p}:missing_required")
                pguid = proj.get("guid")
                if isinstance(pguid, str):
                    if len(pguid) > 32 or not RE_SLUG_OPT.match(pguid):
                        errors.append(f"{ppath}.guid:invalid_slug")
                    elif pguid:
                        if pguid in seen_proj_guids:
                            errors.append(f"{ppath}.guid:duplicate:{pguid}")
                        seen_proj_guids.add(pguid)
                elif "guid" in proj:
                    errors.append(f"{ppath}.guid:type_not_string")
                for s_field, max_len in (("name", 250), ("description", 2000)):
                    if s_field in proj:
                        val = proj[s_field]
                        if not isinstance(val, str):
                            errors.append(f"{ppath}.{s_field}:type_not_string")
                        elif len(val) > max_len:
                            errors.append(f"{ppath}.{s_field}:maxLength_{max_len}_exceeded")
                if "webpageUrl" in proj:
                    _validate_url_obj(
                        proj["webpageUrl"],
                        f"{ppath}.webpageUrl",
                        allow_empty_url=False,
                        strict_raw_wellknown=strict_raw_wellknown,
                        errors=errors,
                        warnings=warnings,
                    )
                if "repositoryUrl" in proj:
                    _validate_url_obj(
                        proj["repositoryUrl"],
                        f"{ppath}.repositoryUrl",
                        allow_empty_url=False,
                        strict_raw_wellknown=strict_raw_wellknown,
                        errors=errors,
                        warnings=warnings,
                    )
                lics = proj.get("licenses")
                if isinstance(lics, list):
                    if len(lics) > 5:
                        errors.append(f"{ppath}.licenses:maxItems_5_exceeded")
                    for l_idx, lic in enumerate(lics):
                        if not isinstance(lic, str):
                            errors.append(f"{ppath}.licenses[{l_idx}]:type_not_string")
                elif "licenses" in proj:
                    errors.append(f"{ppath}.licenses:type_not_array")
                tags = proj.get("tags")
                if isinstance(tags, list):
                    if len(tags) > 10:
                        errors.append(f"{ppath}.tags:maxItems_10_exceeded")
                    for t_idx, tag in enumerate(tags):
                        if not isinstance(tag, str):
                            errors.append(f"{ppath}.tags[{t_idx}]:type_not_string")
                        elif len(tag) > 32 or not RE_SLUG_NONEMPTY.match(tag):
                            errors.append(f"{ppath}.tags[{t_idx}]:invalid_slug:{tag}")
                elif "tags" in proj:
                    errors.append(f"{ppath}.tags:type_not_array")

    funding = payload.get("funding")
    channel_count = 0
    plan_count = 0
    active_plan_count = 0
    if isinstance(funding, dict):
        for req_f in ("channels", "plans"):
            if req_f not in funding:
                errors.append(f"funding.{req_f}:missing_required")
        channels = funding.get("channels")
        channel_guids: set[str] = set()
        if isinstance(channels, list):
            channel_count = len(channels)
            if channel_count == 0:
                errors.append("funding.channels:empty_channels_def02")
            for idx, ch in enumerate(channels):
                cpath = f"funding.channels[{idx}]"
                if not isinstance(ch, dict):
                    errors.append(f"{cpath}:type_not_object")
                    continue
                for req_c in ("guid", "type"):
                    if req_c not in ch:
                        errors.append(f"{cpath}.{req_c}:missing_required")
                cguid = ch.get("guid")
                if isinstance(cguid, str):
                    if len(cguid) > 32 or not RE_SLUG_NONEMPTY.match(cguid):
                        errors.append(f"{cpath}.guid:invalid_slug:{cguid}")
                    else:
                        if cguid in channel_guids:
                            errors.append(f"{cpath}.guid:duplicate:{cguid}")
                        channel_guids.add(cguid)
                elif "guid" in ch:
                    errors.append(f"{cpath}.guid:type_not_string")
                ctype = ch.get("type")
                if ctype is not None and (not isinstance(ctype, str) or ctype not in CHANNEL_TYPES):
                    errors.append(f"{cpath}.type:enum_invalid:{ctype}")
                for s_field, max_len in (("address", 250), ("description", 500)):
                    if s_field in ch and ch[s_field] is not None:
                        val = ch[s_field]
                        if not isinstance(val, str):
                            errors.append(f"{cpath}.{s_field}:type_not_string")
                        else:
                            if len(val) > max_len:
                                errors.append(f"{cpath}.{s_field}:maxLength_{max_len}_exceeded")
                            if forbid_personal_gmail and RE_PERSONAL_GMAIL.search(val):
                                errors.append(f"{cpath}.{s_field}:personal_gmail_pii_forbidden")
        elif "channels" in funding:
            errors.append("funding.channels:type_not_array")

        plans = funding.get("plans")
        seen_plan_guids: set[str] = set()
        if isinstance(plans, list):
            plan_count = len(plans)
            if plan_count == 0:
                errors.append("funding.plans:empty_plans_def02")
            for idx, plan in enumerate(plans):
                plpath = f"funding.plans[{idx}]"
                if not isinstance(plan, dict):
                    errors.append(f"{plpath}:type_not_object")
                    continue
                for req_pl in ("guid", "status", "name", "amount", "currency", "frequency", "channels"):
                    if req_pl not in plan:
                        errors.append(f"{plpath}.{req_pl}:missing_required")
                plguid = plan.get("guid")
                if isinstance(plguid, str):
                    if len(plguid) > 32 or not RE_SLUG_NONEMPTY.match(plguid):
                        errors.append(f"{plpath}.guid:invalid_slug:{plguid}")
                    else:
                        if plguid in seen_plan_guids:
                            errors.append(f"{plpath}.guid:duplicate:{plguid}")
                        seen_plan_guids.add(plguid)
                elif "guid" in plan:
                    errors.append(f"{plpath}.guid:type_not_string")
                st = plan.get("status")
                if isinstance(st, str) and st in PLAN_STATUSES:
                    if st == "active":
                        active_plan_count += 1
                elif "status" in plan:
                    errors.append(f"{plpath}.status:enum_invalid:{st}")
                nm = plan.get("name")
                if "name" in plan:
                    if not isinstance(nm, str):
                        errors.append(f"{plpath}.name:type_not_string")
                    elif len(nm) > 250:
                        errors.append(f"{plpath}.name:maxLength_250_exceeded")
                if "description" in plan and plan["description"] is not None and not isinstance(plan["description"], str):
                    errors.append(f"{plpath}.description:type_not_string")
                amt = plan.get("amount")
                if "amount" in plan:
                    if not _is_plain_number(amt):
                        errors.append(f"{plpath}.amount:type_not_number")
                    elif float(amt) < 0.0:
                        errors.append(f"{plpath}.amount:negative_amount")
                curr = plan.get("currency")
                if "currency" in plan:
                    if not isinstance(curr, str) or not RE_CURRENCY_ISO4217.match(curr):
                        errors.append(f"{plpath}.currency:invalid_iso4217:{curr}")
                freq = plan.get("frequency")
                if "frequency" in plan:
                    if not isinstance(freq, str) or freq not in PLAN_FREQUENCIES:
                        errors.append(f"{plpath}.frequency:enum_invalid:{freq}")
                pchs = plan.get("channels")
                if isinstance(pchs, list):
                    if len(pchs) == 0:
                        errors.append(f"{plpath}.channels:empty_plan_channels")
                    for r_idx, ch_ref in enumerate(pchs):
                        if not isinstance(ch_ref, str) or len(ch_ref) > 32 or not RE_SLUG_NONEMPTY.match(ch_ref):
                            errors.append(f"{plpath}.channels[{r_idx}]:invalid_slug:{ch_ref}")
                        elif ch_ref not in channel_guids:
                            errors.append(f"{plpath}.channels[{r_idx}]:dangling_channel_ref:{ch_ref}")
                elif "channels" in plan:
                    errors.append(f"{plpath}.channels:type_not_array")
        elif "plans" in funding:
            errors.append("funding.plans:type_not_array")

        history = funding.get("history")
        if history is not None:
            if not isinstance(history, list):
                errors.append("funding.history:type_not_array")
            else:
                for idx, h_item in enumerate(history):
                    hpath = f"funding.history[{idx}]"
                    if not isinstance(h_item, dict):
                        errors.append(f"{hpath}:type_not_object")
                        continue
                    for req_h in ("year", "currency"):
                        if req_h not in h_item:
                            errors.append(f"{hpath}.{req_h}:missing_required")
                    if "year" in h_item and not _is_plain_int(h_item["year"]):
                        errors.append(f"{hpath}.year:type_not_integer")
                    if "currency" in h_item:
                        hc = h_item["currency"]
                        if not isinstance(hc, str) or not RE_CURRENCY_ISO4217.match(hc):
                            errors.append(f"{hpath}.currency:invalid_iso4217:{hc}")
                    for num_f in ("income", "expenses", "taxes"):
                        if num_f in h_item and h_item[num_f] is not None and not _is_plain_number(h_item[num_f]):
                            errors.append(f"{hpath}.{num_f}:type_not_number")
                    if "description" in h_item and h_item["description"] is not None:
                        hd = h_item["description"]
                        if not isinstance(hd, str):
                            errors.append(f"{hpath}.description:type_not_string")
                        elif len(hd) > 500:
                            errors.append(f"{hpath}.description:maxLength_500_exceeded")
    elif "funding" in payload:
        errors.append("funding:type_not_object")

    return {
        "valid": len(errors) == 0,
        "errors": errors,
        "warnings": warnings,
        "stats": {
            "projects": project_count,
            "channels": channel_count,
            "plans": plan_count,
            "active_plans": active_plan_count,
        },
    }


def audit_well_known_manifest_urls(
    raw_text: str,
    *,
    expected_manifest_url: str | None = None,
) -> dict[str, Any]:
    """Audit .well-known/funding-manifest-urls plaintext endpoint listing."""
    errors: list[str] = []
    lines = [ln.strip() for ln in raw_text.splitlines() if ln.strip()]
    if not lines:
        errors.append("well_known:empty_file")
    for idx, ln in enumerate(lines):
        if not RE_HTTP_URL.match(ln) or not ln.endswith("funding.json"):
            errors.append(f"well_known.line[{idx}]:invalid_manifest_url:{ln}")
    if expected_manifest_url is not None and expected_manifest_url not in lines:
        errors.append(f"well_known:missing_expected_url:{expected_manifest_url}")
    return {"valid": len(errors) == 0, "errors": errors, "urls": lines}


def _last_sunday_of_month(year: int, month: int) -> int:
    _, last_day = calendar.monthrange(year, month)
    dt = datetime.date(year, month, last_day)
    # Python weekday(): Monday=0 .. Sunday=6
    offset_from_sunday = (dt.weekday() + 1) % 7
    return last_day - offset_from_sunday


def is_europe_amsterdam_cest_utc(utc_epoch_us: int) -> bool:
    """EU Directive 2000/84/EC DST rule for Europe/Amsterdam: last Sun Mar 01:00Z .. last Sun Oct 01:00Z."""
    sec, _ = divmod(utc_epoch_us, US_PER_SECOND)
    dt = datetime.datetime.fromtimestamp(sec, tz=datetime.timezone.utc)
    y = dt.year
    mar_sun = _last_sunday_of_month(y, 3)
    oct_sun = _last_sunday_of_month(y, 10)
    dst_start = int(datetime.datetime(y, 3, mar_sun, 1, 0, 0, tzinfo=datetime.timezone.utc).timestamp()) * US_PER_SECOND
    dst_end = int(datetime.datetime(y, 10, oct_sun, 1, 0, 0, tzinfo=datetime.timezone.utc).timestamp()) * US_PER_SECOND
    return dst_start <= utc_epoch_us < dst_end


def parse_pg17_timestamptz_to_utc_micros(ts_literal: str) -> int:
    """Parse a PostgreSQL 17 TIMESTAMPTZ literal into exact UTC epoch microseconds."""
    m = RE_PG_TIMESTAMPTZ.match(ts_literal.strip())
    if m is None:
        raise ValueError(f"Invalid TIMESTAMPTZ literal: {ts_literal!r}")
    year = int(m.group("year"))
    month = int(m.group("month"))
    day = int(m.group("day"))
    hour = int(m.group("hour"))
    minute = int(m.group("minute"))
    second = int(m.group("second"))
    frac_raw = m.group("frac") or ""
    micros = int(frac_raw.ljust(6, "0")) if frac_raw else 0
    tz_raw = m.group("tz")

    naive_dt = datetime.datetime(year, month, day, hour, minute, second, tzinfo=datetime.timezone.utc)
    local_epoch_us = int(naive_dt.timestamp()) * US_PER_SECOND + micros

    if tz_raw == "Z":
        offset_us = 0
    elif tz_raw[0] in ("+", "-"):
        sign = 1 if tz_raw[0] == "+" else -1
        digits = tz_raw[1:].replace(":", "")
        if len(digits) == 2:
            tz_h, tz_m = int(digits), 0
        elif len(digits) == 4:
            tz_h, tz_m = int(digits[:2]), int(digits[2:])
        else:
            raise ValueError(f"Unsupported numeric offset in {ts_literal!r}")
        offset_us = sign * (tz_h * US_PER_HOUR + tz_m * US_PER_MINUTE)
    elif tz_raw == "Europe/Amsterdam":
        # Tentative winter CET (+01:00); refine if resulting UTC instant lies in EU CEST (+02:00).
        cand_cet_utc = local_epoch_us - 1 * US_PER_HOUR
        cand_cest_utc = local_epoch_us - 2 * US_PER_HOUR
        if is_europe_amsterdam_cest_utc(cand_cest_utc):
            offset_us = 2 * US_PER_HOUR
        elif not is_europe_amsterdam_cest_utc(cand_cet_utc):
            offset_us = 1 * US_PER_HOUR
        else:
            offset_us = 2 * US_PER_HOUR
    elif tz_raw in ("UTC", "Etc/UTC"):
        offset_us = 0
    else:
        raise ValueError(f"Unsupported timezone token: {tz_raw!r}")

    return local_epoch_us - offset_us


def evaluate_pg17_nlnet_1100z_check(
    provider_name: str,
    ts_literal: str | None,
    *,
    column_not_null: bool = True,
) -> dict[str, Any]:
    """Exact reference semantics of firsat_kota.firsat_katalogu + chk_firsat_katalogu_nlnet_1100z_utc."""
    if ts_literal is None:
        if column_not_null:
            return {
                "accepted": False,
                "sqlstate": "23502",
                "constraint": "son_basvuru_zamani",
                "utc_epoch_us": None,
            }
        return {"accepted": True, "sqlstate": "00000", "constraint": None, "utc_epoch_us": None}

    utc_us = parse_pg17_timestamptz_to_utc_micros(ts_literal)
    day_mod = utc_us % US_PER_DAY
    ext_hour = day_mod // US_PER_HOUR
    ext_minute = (day_mod % US_PER_HOUR) // US_PER_MINUTE
    ext_second_us = day_mod % US_PER_MINUTE

    if provider_name != "NLnet Foundation":
        return {
            "accepted": True,
            "sqlstate": "00000",
            "constraint": None,
            "utc_epoch_us": utc_us,
            "extracted_utc_hms_us": (ext_hour, ext_minute, ext_second_us),
        }

    ok = ext_hour == 11 and ext_minute == 0 and ext_second_us == 0
    return {
        "accepted": ok,
        "sqlstate": "00000" if ok else "23514",
        "constraint": None if ok else "chk_firsat_katalogu_nlnet_1100z_utc",
        "utc_epoch_us": utc_us,
        "extracted_utc_hms_us": (ext_hour, ext_minute, ext_second_us),
    }


def evaluate_pg17_nlnet_amsterdam_noon_check(
    provider_name: str,
    ts_literal: str | None,
    *,
    column_not_null: bool = True,
) -> dict[str, Any]:
    """DST-aware IANA Europe/Amsterdam 12:00 noon constraint (handles both CET 11:00Z and CEST 10:00Z)."""
    if ts_literal is None:
        if column_not_null:
            return {"accepted": False, "sqlstate": "23502", "constraint": "son_basvuru_zamani"}
        return {"accepted": True, "sqlstate": "00000", "constraint": None}

    utc_us = parse_pg17_timestamptz_to_utc_micros(ts_literal)
    is_cest = is_europe_amsterdam_cest_utc(utc_us)
    ams_offset_us = (2 if is_cest else 1) * US_PER_HOUR
    ams_mod = (utc_us + ams_offset_us) % US_PER_DAY
    ams_hour = ams_mod // US_PER_HOUR
    ams_minute = (ams_mod % US_PER_HOUR) // US_PER_MINUTE
    ams_second_us = ams_mod % US_PER_MINUTE

    if provider_name != "NLnet Foundation":
        return {
            "accepted": True,
            "sqlstate": "00000",
            "is_cest": is_cest,
            "amsterdam_hms_us": (ams_hour, ams_minute, ams_second_us),
        }

    ok = ams_hour == 12 and ams_minute == 0 and ams_second_us == 0
    return {
        "accepted": ok,
        "sqlstate": "00000" if ok else "23514",
        "constraint": None if ok else "chk_firsat_katalogu_nlnet_1200_amsterdam",
        "is_cest": is_cest,
        "amsterdam_hms_us": (ams_hour, ams_minute, ams_second_us),
    }
