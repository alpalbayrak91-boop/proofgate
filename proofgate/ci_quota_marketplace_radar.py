"""KONU-5 ProofGate v2.1.0 GitHub Actions Quota, Ceiling-Rounding & Marketplace Gate.

Zero external dependencies, zero literal chr(36), deterministic integer micro-USD
accounting (1 USD = 1,000,000 micro_usd), Bayesian Gamma-Poisson monthly CI quota
forecasting, official GitHub Marketplace metadata validation (description <= 125 chars),
and ecosystem funding gate evaluation.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import math
import re
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Tuple

from .muhur_rfc6962 import MerkleTree, canonical_json_bytes

MODULE_VERSION_KONU5_QUOTA = "2.1.0"
MICRO_USD_PER_USD = 1_000_000
MARKETPLACE_MAX_DESCRIPTION_LEN = 125


@dataclass(frozen=True)
class RunnerSkuSpec:
    sku: str
    label: str
    os_family: str
    rate_micro_usd_per_min: int
    is_larger_runner: bool
    supports_docker_action: bool


GITHUB_RUNNER_SKUS: Dict[str, RunnerSkuSpec] = {
    "actions_linux_slim": RunnerSkuSpec("actions_linux_slim", "ubuntu-slim", "linux", 2_000, False, False),
    "actions_linux_arm": RunnerSkuSpec("actions_linux_arm", "ubuntu-24.04-arm", "linux", 5_000, False, True),
    "actions_linux": RunnerSkuSpec("actions_linux", "ubuntu-latest", "linux", 6_000, False, True),
    "actions_windows": RunnerSkuSpec("actions_windows", "windows-latest", "windows", 10_000, False, False),
    "actions_windows_arm": RunnerSkuSpec("actions_windows_arm", "windows-11-arm", "windows", 10_000, False, False),
    "actions_macos": RunnerSkuSpec("actions_macos", "macos-latest", "macos", 62_000, False, False),
    "linux_4_core": RunnerSkuSpec("linux_4_core", "linux-4-core", "linux", 12_000, True, True),
    "linux_8_core": RunnerSkuSpec("linux_8_core", "linux-8-core", "linux", 22_000, True, True),
    "linux_4_core_gpu": RunnerSkuSpec("linux_4_core_gpu", "linux-4-core-gpu", "linux", 52_000, True, True),
    "macos_l": RunnerSkuSpec("macos_l", "macos-12-core", "macos", 77_000, True, False),
    "macos_xl": RunnerSkuSpec("macos_xl", "macos-m2-pro", "macos", 102_000, True, False),
}


@dataclass(frozen=True)
class PlanQuotaSpec:
    plan_id: str
    included_compute_micro_usd: int
    artifact_storage_mb: int
    cache_storage_gb: int
    max_concurrent_jobs: int
    max_concurrent_macos_jobs: int
    github_token_req_per_hour: int


GITHUB_PLAN_QUOTAS: Dict[str, PlanQuotaSpec] = {
    "github_free": PlanQuotaSpec("github_free", 12_000_000, 500, 10, 20, 5, 1_000),
    "github_free_org": PlanQuotaSpec("github_free_org", 12_000_000, 500, 10, 20, 5, 1_000),
    "github_pro": PlanQuotaSpec("github_pro", 18_000_000, 1_024, 10, 40, 5, 1_000),
    "github_team": PlanQuotaSpec("github_team", 18_000_000, 2_048, 10, 60, 5, 1_000),
    "github_enterprise_cloud": PlanQuotaSpec("github_enterprise_cloud", 300_000_000, 51_200, 10, 500, 50, 15_000),
}

ALLOWED_BRANDING_COLORS: FrozenSet[str] = frozenset({
    "white", "black", "yellow", "blue", "green", "orange", "red", "purple", "gray-dark",
})

OMITTED_FEATHER_ICONS: FrozenSet[str] = frozenset({
    "coffee", "columns", "divide-circle", "divide-square", "divide", "frown",
    "hexagon", "key", "meh", "mouse-pointer", "smile", "tool", "x-octagon",
})

ALLOWED_FEATHER_ICONS: FrozenSet[str] = frozenset({
    "activity", "airplay", "alert-circle", "alert-octagon", "alert-triangle",
    "anchor", "aperture", "archive", "award", "bar-chart-2", "bar-chart",
    "bell", "book-open", "book", "bookmark", "box", "briefcase", "calendar",
    "check-circle", "check-square", "check", "clipboard", "clock", "cloud",
    "code", "command", "compass", "copy", "cpu", "credit-card", "database",
    "download", "eye", "feather", "file-text", "file", "filter", "flag",
    "folder", "git-branch", "git-commit", "git-merge", "git-pull-request",
    "globe", "grid", "hard-drive", "hash", "info", "layers", "layout",
    "link", "list", "lock", "package", "play-circle", "play", "refresh-cw",
    "save", "search", "send", "server", "settings", "share-2", "shield-off",
    "shield", "sliders", "star", "tag", "target", "terminal", "trending-up",
    "unlock", "upload", "user-check", "users", "watch", "zap",
})

RESERVED_MARKETPLACE_NAMES: FrozenSet[str] = frozenset({
    "github", "actions", "code quality", "security", "continuous integration",
    "deployment", "monitoring", "project management", "testing", "utilities",
    "copilot", "codespaces", "dependabot",
})


def format_usd(micro_usd: int, decimals: int = 4) -> str:
    sign = "-" if micro_usd < 0 else ""
    val = abs(int(micro_usd)) / float(MICRO_USD_PER_USD)
    return f"{sign}{val:.{decimals}f} USD"


def ceil_billed_minutes(seconds: int) -> int:
    if seconds < 0:
        raise ValueError(f"seconds must be non-negative, got {seconds}")
    return (int(seconds) + 59) // 60


def compute_job_cost_micro_usd(
    sku_id: str,
    seconds: int,
    *,
    is_public_repo: bool = False,
    uses_docker_action: bool = False,
) -> Dict[str, Any]:
    if sku_id not in GITHUB_RUNNER_SKUS:
        raise ValueError(f"Unknown GitHub runner SKU: {sku_id!r}")
    spec = GITHUB_RUNNER_SKUS[sku_id]
    if uses_docker_action and not spec.supports_docker_action:
        return {
            "valid": False,
            "violation": "REJECT_DOCKER_ACTION_NON_LINUX_RUNNER",
            "sku": sku_id,
            "seconds": int(seconds),
            "billed_minutes": 0,
            "cost_micro_usd": 0,
            "cost_usd": format_usd(0),
        }
    billed_min = ceil_billed_minutes(seconds)
    if is_public_repo and not spec.is_larger_runner:
        cost_micro = 0
    else:
        cost_micro = billed_min * spec.rate_micro_usd_per_min
    billed_sec = billed_min * 60
    inflation = (billed_sec / float(seconds)) if seconds > 0 else 1.0
    return {
        "valid": True,
        "violation": None,
        "sku": sku_id,
        "runner_label": spec.label,
        "seconds": int(seconds),
        "billed_minutes": billed_min,
        "rounding_inflation_ratio": round(inflation, 4),
        "cost_micro_usd": cost_micro,
        "cost_usd": format_usd(cost_micro),
    }


def evaluate_workflow_batching_savings(
    jobs: Sequence[Mapping[str, Any]],
    *,
    plan_id: str = "github_free",
    is_public_repo: bool = False,
) -> Dict[str, Any]:
    if plan_id not in GITHUB_PLAN_QUOTAS:
        raise ValueError(f"Unknown GitHub plan: {plan_id!r}")
    plan = GITHUB_PLAN_QUOTAS[plan_id]
    violations: List[str] = []
    baseline_micro = 0
    baseline_billed_min = 0
    total_actual_sec = 0
    batchable_slim_sec = 0
    non_slim_jobs: List[Tuple[str, int, bool]] = []

    for j in jobs:
        sku = str(j.get("sku", "actions_linux"))
        sec = int(j.get("seconds", 0))
        uses_docker = bool(j.get("uses_docker_action", False))
        needs_full = bool(j.get("needs_multi_core", False)) or uses_docker
        res = compute_job_cost_micro_usd(sku, sec, is_public_repo=is_public_repo, uses_docker_action=uses_docker)
        if not res["valid"]:
            violations.append(str(res["violation"]))
            continue
        baseline_micro += int(res["cost_micro_usd"])
        baseline_billed_min += int(res["billed_minutes"])
        total_actual_sec += sec
        if GITHUB_RUNNER_SKUS[sku].os_family == "linux" and not needs_full and not GITHUB_RUNNER_SKUS[sku].is_larger_runner:
            batchable_slim_sec += sec
        else:
            opt_sku = "actions_linux_arm" if (sku == "actions_linux" and not uses_docker) else sku
            non_slim_jobs.append((opt_sku, sec, uses_docker))

    opt_micro = 0
    opt_billed_min = 0
    if batchable_slim_sec > 0:
        r_slim = compute_job_cost_micro_usd(
            "actions_linux_slim", batchable_slim_sec, is_public_repo=is_public_repo, uses_docker_action=False
        )
        opt_micro += int(r_slim["cost_micro_usd"])
        opt_billed_min += int(r_slim["billed_minutes"])
    for opt_sku, sec, uses_docker in non_slim_jobs:
        r_other = compute_job_cost_micro_usd(
            opt_sku, sec, is_public_repo=is_public_repo, uses_docker_action=uses_docker
        )
        opt_micro += int(r_other["cost_micro_usd"])
        opt_billed_min += int(r_other["billed_minutes"])

    saved_micro = max(0, baseline_micro - opt_micro)
    savings_pct = round((100.0 * saved_micro / baseline_micro), 2) if baseline_micro > 0 else 0.0
    baseline_max_runs = (plan.included_compute_micro_usd // baseline_micro) if baseline_micro > 0 else None
    opt_max_runs = (plan.included_compute_micro_usd // opt_micro) if opt_micro > 0 else None

    return {
        "plan_id": plan_id,
        "is_public_repo": is_public_repo,
        "included_allowance_usd": format_usd(plan.included_compute_micro_usd, 2),
        "total_actual_seconds": total_actual_sec,
        "baseline_billed_minutes": baseline_billed_min,
        "baseline_cost_micro_usd": baseline_micro,
        "baseline_cost_usd": format_usd(baseline_micro),
        "optimized_billed_minutes": opt_billed_min,
        "optimized_cost_micro_usd": opt_micro,
        "optimized_cost_usd": format_usd(opt_micro),
        "saved_per_run_usd": format_usd(saved_micro),
        "savings_pct": savings_pct,
        "baseline_monthly_run_cap": baseline_max_runs,
        "optimized_monthly_run_cap": opt_max_runs,
        "violations": violations,
    }


def _negbin_pmf(k: int, r: float, p: float) -> float:
    if k < 0:
        return 0.0
    log_prob = (
        math.lgamma(r + k)
        - math.lgamma(r)
        - math.lgamma(k + 1.0)
        + r * math.log(p)
        + k * math.log(max(1e-15, 1.0 - p))
    )
    return math.exp(log_prob)


def forecast_monthly_ci_quota_bayesian(
    *,
    observed_runs: int,
    observed_days: float,
    days_remaining: float,
    cost_per_run_micro_usd: int,
    plan_id: str = "github_free",
    prior_alpha: float = 2.0,
    prior_beta: float = 1.0,
) -> Dict[str, Any]:
    if observed_runs < 0 or observed_days < 0.0 or days_remaining < 0.0:
        raise ValueError("Observed runs and day windows must be non-negative.")
    if prior_alpha <= 0.0 or prior_beta <= 0.0:
        raise ValueError("Gamma prior hyperparameters must be strictly positive.")
    plan = GITHUB_PLAN_QUOTAS[plan_id]
    alpha_post = prior_alpha + float(observed_runs)
    beta_post = prior_beta + float(observed_days)
    posterior_daily_rate = alpha_post / beta_post
    accrued_micro = int(observed_runs) * int(cost_per_run_micro_usd)

    if days_remaining == 0.0 or cost_per_run_micro_usd == 0:
        exp_rem_runs = posterior_daily_rate * days_remaining
        overage_prob = 1.0 if accrued_micro > plan.included_compute_micro_usd else 0.0
        u95_rem_runs = int(math.ceil(exp_rem_runs))
    else:
        p_nb = beta_post / (beta_post + days_remaining)
        exp_rem_runs = alpha_post * (1.0 - p_nb) / p_nb
        rem_budget_micro = plan.included_compute_micro_usd - accrued_micro
        if rem_budget_micro < 0:
            overage_prob = 1.0
        else:
            k_max = int(rem_budget_micro // cost_per_run_micro_usd)
            cdf_at_cap = 0.0
            for k in range(0, min(k_max + 1, 20_000)):
                cdf_at_cap += _negbin_pmf(k, alpha_post, p_nb)
                if cdf_at_cap >= 1.0:
                    cdf_at_cap = 1.0
                    break
            overage_prob = max(0.0, min(1.0, 1.0 - cdf_at_cap))

        cdf_q = 0.0
        u95_rem_runs = 0
        for k in range(0, 20_000):
            cdf_q += _negbin_pmf(k, alpha_post, p_nb)
            if cdf_q >= 0.95:
                u95_rem_runs = k
                break
        else:
            u95_rem_runs = int(math.ceil(exp_rem_runs * 2.0))

    expected_total_micro = accrued_micro + int(round(exp_rem_runs * cost_per_run_micro_usd))
    u95_total_micro = accrued_micro + u95_rem_runs * int(cost_per_run_micro_usd)

    if overage_prob >= 0.50:
        policy = "HARD_BUDGET_STOP_AT_90PCT_AND_PUBLIC_STANDARD_RUNNER"
    elif overage_prob >= 0.10:
        policy = "PR_CONCURRENCY_CANCEL_IN_PROGRESS_AND_SLIM_BATCHING"
    else:
        policy = "UNRESTRICTED_WITH_90PCT_BILLING_ALERT"

    return {
        "plan_id": plan_id,
        "allowance_usd": format_usd(plan.included_compute_micro_usd, 2),
        "posterior_alpha": round(alpha_post, 4),
        "posterior_beta": round(beta_post, 4),
        "posterior_daily_runs": round(posterior_daily_rate, 4),
        "accrued_spend_usd": format_usd(accrued_micro),
        "expected_total_spend_usd": format_usd(expected_total_micro),
        "u95_total_spend_usd": format_usd(u95_total_micro),
        "overage_probability": round(overage_prob, 6),
        "recommended_window_policy": policy,
    }


def _unquote_yaml_scalar(raw: str) -> str:
    val = raw.strip()
    if len(val) >= 2 and ((val[0] == val[-1] == '"') or (val[0] == val[-1] == "'")):
        return val[1:-1]
    return val


def audit_action_yml_marketplace(
    action_yml_text: str,
    runner_allowed_modes: FrozenSet[str],
) -> Dict[str, Any]:
    violations: List[str] = []
    if chr(36) in action_yml_text:
        violations.append("REJECT_KURAL3_CHR36_BYTE")
    if chr(0) in action_yml_text or chr(13) in action_yml_text:
        violations.append("REJECT_ACTION_CONTROL_CHAR_INJECTION")

    top_fields: Dict[str, str] = {}
    branding: Dict[str, str] = {}
    runs: Dict[str, str] = {}
    inputs: Dict[str, Dict[str, str]] = {}
    outputs: Dict[str, Dict[str, str]] = {}

    section = ""
    current_item = ""
    for line in action_yml_text.splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        indent = len(line) - len(line.lstrip(" "))
        stripped = line.strip()
        if indent == 0 and ":" in stripped:
            k, v = stripped.split(":", 1)
            k = k.strip()
            v_clean = _unquote_yaml_scalar(v)
            if v_clean:
                top_fields[k] = v_clean
                section = ""
            else:
                section = k
            current_item = ""
        elif indent == 2 and ":" in stripped:
            k, v = stripped.split(":", 1)
            k = k.strip()
            v_clean = _unquote_yaml_scalar(v)
            if section == "branding":
                branding[k] = v_clean
            elif section == "runs":
                runs[k] = v_clean
            elif section == "inputs":
                current_item = k
                inputs.setdefault(k, {})
            elif section == "outputs":
                current_item = k
                outputs.setdefault(k, {})
        elif indent == 4 and ":" in stripped and current_item:
            k, v = stripped.split(":", 1)
            k = k.strip()
            v_clean = _unquote_yaml_scalar(v)
            if section == "inputs":
                inputs[current_item][k] = v_clean
            elif section == "outputs":
                outputs[current_item][k] = v_clean

    name_val = top_fields.get("name", "").strip()
    desc_val = top_fields.get("description", "").strip()
    if not name_val or name_val.lower() in RESERVED_MARKETPLACE_NAMES:
        violations.append("REJECT_MARKETPLACE_INVALID_NAME")
    if not desc_val or len(desc_val) > MARKETPLACE_MAX_DESCRIPTION_LEN:
        violations.append("REJECT_MARKETPLACE_DESCRIPTION_TOO_LONG")

    icon_val = branding.get("icon", "").strip()
    color_val = branding.get("color", "").strip()
    if icon_val in OMITTED_FEATHER_ICONS or icon_val not in ALLOWED_FEATHER_ICONS:
        violations.append("REJECT_MARKETPLACE_INVALID_BRANDING")
    if color_val not in ALLOWED_BRANDING_COLORS:
        if "REJECT_MARKETPLACE_INVALID_BRANDING" not in violations:
            violations.append("REJECT_MARKETPLACE_INVALID_BRANDING")

    advertised_modes: List[str] = []
    mode_desc = inputs.get("mode", {}).get("description", "")
    if ":" in mode_desc:
        after_colon = mode_desc.split(":", 1)[1]
        for token in after_colon.split(","):
            m_tok = token.strip().split()[0] if token.strip() else ""
            if re.fullmatch(r"[a-z0-9-]+", m_tok):
                advertised_modes.append(m_tok)
    missing_in_runner = sorted(set(advertised_modes) - set(runner_allowed_modes))
    if missing_in_runner:
        violations.append("REJECT_ACTION_MODE_PARITY_DRIFT")

    if not outputs:
        violations.append("REJECT_ACTION_MISSING_OUTPUTS")

    verdict = "ACCEPT" if not violations else "REJECT"
    return {
        "verdict": verdict,
        "primary_code": "MARKETPLACE_METADATA_PASS" if verdict == "ACCEPT" else violations[0],
        "violations": violations,
        "name": name_val,
        "description_length": len(desc_val),
        "max_description_length": MARKETPLACE_MAX_DESCRIPTION_LEN,
        "branding": branding,
        "runs": runs,
        "input_keys": sorted(inputs.keys()),
        "output_keys": sorted(outputs.keys()),
        "advertised_modes": advertised_modes,
        "missing_modes_in_runner": missing_in_runner,
    }


def evaluate_ecosystem_funding_gates(
    *,
    has_public_repo: bool = True,
    has_mit_license: bool = True,
    has_funding_json_v11: bool = True,
    has_github_sponsors_profile: bool = False,
    has_partner_affiliation: bool = False,
    has_outside_equity_funding: bool = False,
) -> List[Dict[str, Any]]:
    return [
        {
            "gate_id": "FLOSS_FUND_25K",
            "program": "FLOSS/fund (funding.json v1.1.0 + .well-known/funding-manifest-urls)",
            "ceiling_usd": "25000.00 USD",
            "fee_or_dilution": "0.00% non-dilutive",
            "status": "READY_TO_SUBMIT" if (has_public_repo and has_mit_license and has_funding_json_v11) else "BLOCKED",
            "blocker": "none" if (has_public_repo and has_mit_license and has_funding_json_v11) else "missing_funding_json",
            "official_url": "https://fundingjson.org",
        },
        {
            "gate_id": "GITHUB_SECURE_OSS_FUND_10K",
            "program": "GitHub Secure Open Source Fund (6000 + 2000 + 2000 USD tranches)",
            "ceiling_usd": "10000.00 USD",
            "fee_or_dilution": "0.00% non-dilutive via GitHub Sponsors",
            "status": "READY_TO_SUBMIT" if (has_public_repo and has_mit_license and has_github_sponsors_profile) else "ACTION_REQUIRED_SPONSORS",
            "blocker": "none" if has_github_sponsors_profile else "activate_github_sponsors_profile_and_2fa",
            "official_url": "https://github.com/open-source/github-secure-open-source-fund",
        },
        {
            "gate_id": "GITHUB_ARTIFACT_ATTESTATIONS_PUBLIC",
            "program": "GitHub Actions Sigstore OIDC Artifact Attestations + Public Standard Runners",
            "ceiling_usd": "0.00 USD cost (unlimited standard public Linux/Windows/macOS minutes)",
            "fee_or_dilution": "0.00 USD on public repositories",
            "status": "ACTIVE_FREE_TIER" if has_public_repo else "ENTERPRISE_REQUIRED",
            "blocker": "none" if has_public_repo else "private_repo_attestation_requires_ghec",
            "official_url": "https://docs.github.com/actions/security-for-github-actions/using-artifact-attestations/using-artifact-attestations-to-establish-provenance-for-builds",
        },
        {
            "gate_id": "GITHUB_SPONSORS_DIRECT",
            "program": "GitHub Sponsors Maintainer Payouts",
            "ceiling_usd": "uncapped USD recurring/one-time",
            "fee_or_dilution": "0.00% personal sponsor fee; up to 6.00% (3% card + 3% service) org sponsor fee",
            "status": "READY_TO_SUBMIT" if has_github_sponsors_profile else "ACTION_REQUIRED_SPONSORS",
            "blocker": "none" if has_github_sponsors_profile else "complete_sponsors_stripe_onboarding",
            "official_url": "https://docs.github.com/en/sponsors/receiving-sponsorships-through-github-sponsors/about-github-sponsors-for-open-source-contributors",
        },
        {
            "gate_id": "GITHUB_FOR_STARTUPS_10K",
            "program": "GitHub for Startups Enterprise Cloud & Actions Credits (12 months)",
            "ceiling_usd": "10000.00 USD",
            "fee_or_dilution": "non-transferable credit; auto-converts to paid billing at expiry",
            "status": "READY_TO_SUBMIT" if (has_partner_affiliation and has_outside_equity_funding) else "DISQUALIFIED_NEGATIVE_FINDING",
            "blocker": "none" if (has_partner_affiliation and has_outside_equity_funding) else "requires_approved_vc_partner_AND_outside_equity_funding_non_equity_credits_excluded",
            "official_url": "https://github.com/enterprise/startups",
        },
    ]


def run_konu5_ci_quota_self_test(
    action_yml_text: Optional[str] = None,
    runner_allowed_modes: Optional[FrozenSet[str]] = None,
) -> Dict[str, Any]:
    proofgate_ci_jobs = [
        {"name": "unit-tests-py310", "sku": "actions_linux", "seconds": 12, "uses_docker_action": False},
        {"name": "unit-tests-py311", "sku": "actions_linux", "seconds": 12, "uses_docker_action": False},
        {"name": "unit-tests-py312", "sku": "actions_linux", "seconds": 12, "uses_docker_action": False},
        {"name": "lean-kernel-replay", "sku": "actions_linux", "seconds": 95, "uses_docker_action": False, "needs_multi_core": True},
    ]
    public_audit = evaluate_workflow_batching_savings(proofgate_ci_jobs, plan_id="github_free", is_public_repo=True)
    private_audit = evaluate_workflow_batching_savings(proofgate_ci_jobs, plan_id="github_free", is_public_repo=False)
    matrix_trap = evaluate_workflow_batching_savings(
        [{"name": f"file_{i}", "sku": "actions_linux", "seconds": 4} for i in range(26)],
        plan_id="github_free",
        is_public_repo=False,
    )
    forecast_baseline = forecast_monthly_ci_quota_bayesian(
        observed_runs=150,
        observed_days=10.0,
        days_remaining=20.0,
        cost_per_run_micro_usd=private_audit["baseline_cost_micro_usd"],
        plan_id="github_free",
    )
    forecast_optimized = forecast_monthly_ci_quota_bayesian(
        observed_runs=150,
        observed_days=10.0,
        days_remaining=20.0,
        cost_per_run_micro_usd=private_audit["optimized_cost_micro_usd"],
        plan_id="github_free",
    )
    docker_macos_bad = compute_job_cost_micro_usd(
        "actions_macos", 30, is_public_repo=True, uses_docker_action=True
    )
    nl = chr(10)
    long_desc_yml = (
        "name: Demo Action" + nl
        + "description: " + ("A" * 140) + nl
        + "branding:" + nl + "  icon: shield" + nl + "  color: green" + nl
        + "outputs:" + nl + "  verdict:" + nl + "    description: ok" + nl
        + "runs:" + nl + "  using: docker" + nl + "  image: Dockerfile" + nl
    )
    long_desc_audit = audit_action_yml_marketplace(long_desc_yml, frozenset({"check-lean"}))

    live_action_audit: Optional[Dict[str, Any]] = None
    if action_yml_text is not None and runner_allowed_modes is not None:
        live_action_audit = audit_action_yml_marketplace(action_yml_text, runner_allowed_modes)

    gates = evaluate_ecosystem_funding_gates(
        has_public_repo=True,
        has_mit_license=True,
        has_funding_json_v11=True,
        has_github_sponsors_profile=False,
        has_partner_affiliation=False,
        has_outside_equity_funding=False,
    )

    checks_ok = (
        public_audit["baseline_cost_micro_usd"] == 0
        and private_audit["baseline_cost_micro_usd"] == 30_000
        and private_audit["optimized_cost_micro_usd"] == 12_000
        and private_audit["savings_pct"] == 60.0
        and matrix_trap["baseline_cost_micro_usd"] == 156_000
        and matrix_trap["optimized_cost_micro_usd"] == 4_000
        and forecast_baseline["overage_probability"] > forecast_optimized["overage_probability"]
        and not docker_macos_bad["valid"]
        and long_desc_audit["verdict"] == "REJECT"
        and "REJECT_MARKETPLACE_DESCRIPTION_TOO_LONG" in long_desc_audit["violations"]
        and (live_action_audit is None or live_action_audit["verdict"] == "ACCEPT")
    )

    leaves = [
        canonical_json_bytes(public_audit),
        canonical_json_bytes(private_audit),
        canonical_json_bytes(matrix_trap),
        canonical_json_bytes(forecast_baseline),
        canonical_json_bytes(forecast_optimized),
        canonical_json_bytes({"gates": gates}),
    ]
    if live_action_audit is not None:
        leaves.append(canonical_json_bytes(live_action_audit))
    merkle_root = MerkleTree(leaves).root_hex

    payload: Dict[str, Any] = {
        "verdict": "ACCEPT" if checks_ok else "REJECT",
        "primary_code": "KONU5_CI_QUOTA_RADAR_PASS" if checks_ok else "REJECT_KONU5_CI_QUOTA_SELFTEST",
        "violations": [] if checks_ok else (live_action_audit["violations"] if live_action_audit else ["REJECT_KONU5_CI_QUOTA_SELFTEST"]),
        "module_version": MODULE_VERSION_KONU5_QUOTA,
        "currency_policy": "USD",
        "public_repo_audit": public_audit,
        "private_repo_audit": private_audit,
        "subminute_matrix_26x4s_audit": matrix_trap,
        "bayesian_forecast_baseline": forecast_baseline,
        "bayesian_forecast_optimized": forecast_optimized,
        "live_action_marketplace_audit": live_action_audit,
        "ecosystem_funding_gates": gates,
        "merkle_root": merkle_root,
    }
    payload["receipt_sha256"] = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return payload
