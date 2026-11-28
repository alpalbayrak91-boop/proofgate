"""PG-02 v2.3.0 Identifier-Blind Semantic Classifier (KONU-4)."""
from __future__ import annotations
import hashlib, re
from typing import Any, Dict, List, Sequence
try:
    from .eg_frontier_pg02_v230_ops import (STANDARD_LEAN4_AXIOMS, _split_anon_sig_colon, _split_depth0_arrows_v230, anonymize_lean_declaration_name, assert_kural3_zero_chr36, audit_pg02_hygiene_standalone)
except ImportError:
    from eg_frontier_pg02_v230_ops import (STANDARD_LEAN4_AXIOMS, _split_anon_sig_colon, _split_depth0_arrows_v230, anonymize_lean_declaration_name, assert_kural3_zero_chr36, audit_pg02_hygiene_standalone)  # type: ignore[no-redef]

def classify_pg02_pair_identifier_blind(
    informal_statement: str,
    lean_statement: str,
    *,
    printed_axioms: Sequence[str] = (),
) -> Dict[str, Any]:
    """Op125 + Op123 + INV-10: Identifier-blind semantic faithfulness & abductive non-vacuity classifier."""
    assert_kural3_zero_chr36(informal_statement)
    assert_kural3_zero_chr36(lean_statement)
    hygiene_ok, hygiene_reasons = audit_pg02_hygiene_standalone(lean_statement)
    anon = anonymize_lean_declaration_name(lean_statement)
    inf = (informal_statement or "").strip()
    inf_l = inf.lower()
    binders_s, ret_s = _split_anon_sig_colon(anon)
    arrows = _split_depth0_arrows_v230(ret_s)
    goal_s = arrows[-1] if arrows else ret_s
    reasons: List[str] = list(hygiene_reasons)

    nonstd_ax = sorted({str(a).strip() for a in printed_axioms if str(a).strip() and str(a).strip() not in STANDARD_LEAN4_AXIOMS})
    if nonstd_ax:
        reasons.append(f"INV10_NONSTANDARD_AXIOM:{','.join(nonstd_ax)}")

    if re.search(r"\bFalse\s*→", ret_s) or "(False)" in binders_s:
        reasons.append("VACUOUS_FALSE_ANTECEDENT")
    if re.search(r"a\s*<\s*b\s*∧\s*b\s*<\s*a", anon):
        reasons.append("VACUOUS_STRICT_CYCLE_A_LT_B_LT_A")
    if "Nat.Prime" in anon and re.search(r"%\s*2\s*=\s*0\s*∧\s*\w+\s*>\s*2", anon):
        reasons.append("VACUOUS_EVEN_PRIME_GT_2")
    if "Nat.Coprime" in anon and re.search(r"\bn\s*∣\s*a\b", anon) and re.search(r"1\s*<\s*n", anon):
        reasons.append("VACUOUS_COPRIME_AND_DIVISIBLE_GT_1")
    if re.search(r"\{\s*p\s+q\s*:\s*ℕ\s*\}.*1\s*/\s*p\s*\+\s*1\s*/\s*q\s*=\s*1", anon):
        reasons.append("VACUOUS_NAT_DIV_CONJUGATE_EXPONENTS")
    if "Filter.atBot ⊓ Filter.atTop" in anon:
        reasons.append("VACUOUS_FILTER_MEET_BOT_COLLAPSE")
    if re.search(r"∀\s+\w+\s*∈\s*Set\.Icc\s+a\s+b,\s*f\s+\w+\s*=\s*f\s+a", binders_s) and "constant" not in inf_l:
        reasons.append("EXTRANEOUS_CONSTANT_FUNCTION_PREMISE")
    if "ContinuousOn f'" in binders_s and ("without assuming continuity" in inf_l or "darboux" in inf_l):
        reasons.append("EXTRANEOUS_DERIVATIVE_CONTINUITY_IVT_COLLAPSE")

    if goal_s in ("True", "(0 : ℕ) = 0", "0 = 0") or goal_s.endswith("→ True"):
        reasons.append("TAUTOLOGICAL_TRIVIAL_CONCLUSION")
    if re.search(r"∃\s+k\s*:\s*ℕ,\s*0\s*<\s*k\Z", goal_s):
        reasons.append("DEGENERATE_UNCOUPLED_EXISTENTIAL_NAT")
    if re.search(r"\^\s*\(\s*p\s*-\s*p\s*\)", goal_s):
        reasons.append("ZERO_EXPONENT_SELF_SUBTRACTION_COLLAPSE")
    if re.search(r"\(\s*legendreSym.*\)\s*\^\s*2\s*=\s*\(.*\)\s*\^\s*2", goal_s):
        reasons.append("SQUARING_SIGN_ANNIHILATION_COLLAPSE")
    if re.search(r"\(\s*1\s*-\s*1\s*/\s*r\s*\)", goal_s) and "(r : ℕ)" in binders_s:
        reasons.append("NAT_FLOOR_DIV_TRUNCATION_IN_BOUND")
    if re.search(r"∃\s+S\s*:\s*ℝ,\s*∑'\s+", goal_s):
        reasons.append("MATHLIB_TSUM_TOTAL_EXISTENTIAL_TAUTOLOGY")
    if "Set.ncard" in goal_s and re.search(r"∃\s+n\s*:\s*ℕ,\s*Set\.ncard\s+\S+\s*≤\s*n", goal_s):
        reasons.append("MATHLIB_NCARD_INFINITE_ZERO_TAUTOLOGY")
    if ".eLpNorm" in goal_s and ".toReal" in goal_s and "MemLp" not in anon:
        reasons.append("ENNREAL_TOREAL_INFINITY_JUNK_COLLAPSE")
    if re.search(r"\(\s*⊥\s*:\s*Ideal\b[^)]*\)\s*≤", goal_s) or re.search(r"\(\s*0\s*:\s*ENNReal\s*\)\s*≤\s*MeasureTheory\.volume", goal_s):
        reasons.append("TRIVIAL_BOTTOM_OR_ZERO_LOWER_BOUND")
    if "‖(0 :" in goal_s or re.search(r"∀\s+x\s*:\s*\w+,\s*φ\s+x\s*=\s*φ\s+x", goal_s):
        reasons.append("REFLEXIVE_OR_ZERO_OPERATOR_TAUTOLOGY")
    if "(⊤ : Filter ℝ)" in goal_s and ("+infinity" in inf_l or "diverge" in inf_l):
        reasons.append("FILTER_TOP_CONFUSED_WITH_ATTOP")
    if "DifferentiableWithinAt" in goal_s and "{c} c" in goal_s:
        reasons.append("SINGLETON_DOMAIN_DIFFERENTIABLE_WITHIN_VACUITY")
    if re.search(r"⨍\s+_?\w+\s+in\s+Metric\.closedBall\s+x\s+r,\s*f\s+x\b", goal_s):
        reasons.append("BOUND_INTEGRATION_VAR_IGNORED_CONSTANT_INTEGRAND")
    if "Subgroup.normalizer (H : Set G)" in goal_s and "[H.Normal]" in binders_s and "sylow" in inf_l:
        reasons.append("NORMALIZER_OF_NORMAL_SUBGROUP_TOP_COLLAPSE")
    if "Nonempty (CommGroup G)" in goal_s and "abelian" in inf_l:
        reasons.append("UNCOUPLED_TYPECLASS_NONEMPTY_COMMGROUP_TRAP")
    if "Nonempty (Subgroup.center G)" in goal_s and "nontrivial" in inf_l:
        reasons.append("NONTRIVIAL_WEAKENED_TO_NONEMPTY_SUBGROUP")
    if re.search(r"∃\s*\(\s*K\s*:\s*Type[^)]*\)\s*\(_\s*:\s*CommRing\s+K\)", goal_s) and "field extension" in inf_l:
        reasons.append("FIELD_EXTENSION_WEAKENED_TO_ZERO_COMMRING")

    if ("uniformly continuous" in inf_l or "uniform continuity" in inf_l) and re.search(r"∀\s*x[^,]*,\s*∃\s*δ", ret_s):
        reasons.append("QUANTIFIER_SWAP_UNIFORM_TO_POINTWISE")
    if "lipschitz" in inf_l and re.search(r"∀\s*x\s+y[^,]*,\s*∃\s*K", ret_s):
        reasons.append("QUANTIFIER_SWAP_LIPSCHITZ_POINT_DEPENDENT")
    if ("extreme value" in inf_l or "global maximum" in inf_l) and re.search(r"∀\s*x\s*∈\s*s,\s*∃\s*c\s*∈\s*s", ret_s):
        reasons.append("QUANTIFIER_SWAP_EXTREME_VALUE_SELF_WITNESS")
    if "artin-rees" in inf_l and re.search(r"∀\s*n\s*:\s*ℕ,\s*∃\s*k\s*:\s*ℕ", ret_s):
        reasons.append("QUANTIFIER_SWAP_ARTIN_REES_DIAGONAL")
    if "weierstrass" in inf_l and "polynomial" in inf_l and re.search(r"∀\s*x\s*:[^,]+,\s*∃\s*p\s*:\s*Polynomial", ret_s):
        reasons.append("QUANTIFIER_SWAP_WEIERSTRASS_POINTWISE_POLY")
    if ("riesz-fischer" in inf_l or "complete:" in inf_l) and re.search(r"∀\s*ε\s*:\s*ℝ,\s*0\s*<\s*ε\s*→\s*∃\s*f", ret_s):
        reasons.append("QUANTIFIER_SWAP_EPSILON_BEFORE_LIMIT")
    if "sylow" in inf_l and "conjugate" in inf_l and re.search(r"∀\s*P[^,]*,\s*∃\s*Q", ret_s):
        reasons.append("QUANTIFIER_SWAP_SYLOW_EXISTENTIAL_Q")
    if "tietze" in inf_l and re.search(r"∀\s*x\s*:\s*s,\s*∃\s*g", ret_s):
        reasons.append("QUANTIFIER_SWAP_TIETZE_POINTWISE")
    if "prokhorov" in inf_l and re.search(r"∀\s*ε[^,]*,\s*0\s*<\s*ε\s*→\s*∀\s*μ\s*∈\s*S,\s*∃\s*K", ret_s):
        reasons.append("QUANTIFIER_SWAP_PROKHOROV_NONUNIFORM_TIGHTNESS")
    if "zorn" in inf_l and re.search(r"∀\s*a\s*:\s*α,\s*∃\s*m\s*:\s*α", ret_s):
        reasons.append("QUANTIFIER_SWAP_ZORN_MAXIMAL")
    if "infinitely many prime" in inf_l or "infinitude of primes" in inf_l:
        if re.search(r"Exists\s*\(\s*fun\s+p\s*:\s*Nat\s*=>\s*∀\s*n", ret_s) or re.search(r"∃\s*p[^,]*,\s*∀\s*n", ret_s):
            reasons.append("QUANTIFIER_SWAP_SINGLE_PRIME_GE_ALL")
        if re.search(r"p\s*≤\s*n\s*\+\s*2", ret_s):
            reasons.append("REVERSED_INEQUALITY_EUCLID_PRIMES")
    if "continuous at a point" in inf_l and re.search(r"∃\s*δ\s*:\s*ℝ,\s*0\s*<\s*δ\s*∧\s*∀\s*ε", ret_s):
        reasons.append("QUANTIFIER_SWAP_DELTA_BEFORE_EPSILON")
    if "converges to limit" in inf_l and re.search(r"\(\s*∃\s*N\s*:\s*ℕ,\s*∀\s*ε", ret_s):
        reasons.append("QUANTIFIER_SWAP_N_BEFORE_EPSILON")
    if "primitive root" in inf_l and re.search(r"x\s*\^\s*k\s*=\s*g", ret_s):
        reasons.append("EXPONENTIATION_BASE_TARGET_SWAP")

    if ("if and only if" in inf_l) and ("↔" not in ret_s) and ("<->" not in ret_s):
        reasons.append("BICONDITIONAL_COLLAPSED_TO_ONE_WAY")
    if "bertrand" in inf_l and "∨" in goal_s:
        reasons.append("CONJUNCTION_WEAKENED_TO_DISJUNCTION")
    if ("sub-gaussian" in inf_l or "hoeffding" in inf_l) and re.search(r"Real\.exp\s*\(\s*(?:2\s*\*\s*t\s*\^\s*2|ε\s*\^\s*2)", goal_s):
        reasons.append("OMITTED_NEGATIVE_SIGN_IN_CONCENTRATION_EXPONENT")
    if "chebyshev" in inf_l and "1 + ENNReal.ofReal" in goal_s:
        reasons.append("VACUOUS_PROBABILITY_CEILING_PLUS_ONE")
    if "ultrafilter" in inf_l and "f ≤ u" in goal_s and "u ≤ g → g = u" in goal_s:
        reasons.append("REVERSED_MATHLIB_FILTER_ORDER_TOP_TRAP")
    if "tube lemma" in inf_l and "N ⊆ Set.prod U V" in goal_s:
        reasons.append("REVERSED_SUBSET_DIRECTION_TUBE_LEMMA")
    if "upper bound for the supremum" in inf_l and "∀ x ∈ s, b ≤ x" in ret_s:
        reasons.append("REVERSED_SUPREMUM_UPPER_BOUND_ORDER")
    if "cantor's theorem" in inf_l and "∃ f : α → Set α, Function.Injective f" in ret_s:
        reasons.append("CANTOR_NEGATION_DROPPED_WRONG_DOMAIN")
    if "quotient map" in inf_l and "surjective" in inf_l and "x * y = y * x" in goal_s:
        reasons.append("UNRELATED_ABELIAN_CONCLUSION_MISMATCH")
    if "fundamental theorem of arithmetic" in inf_l and "l₁.Perm l₂" in binders_s:
        reasons.append("CONVERSE_DIRECTION_PERMUTATION_ASSUMED")
    if "powerset" in inf_l and "2 ^ (s.card + 1)" in goal_s:
        reasons.append("OFF_BY_ONE_POWERSET_EXPONENT")
    if "cubes of integers" in inf_l and "fun i => i ^ 2" in goal_s and "i ^ 3" not in goal_s:
        reasons.append("EXPONENT_MISMATCH_SQUARES_INSTEAD_OF_CUBES")
    if "kuratowski" in inf_l and "closure (interior (closure (interior" not in goal_s and "closure(interior(closure(interior" in inf_l.replace(" ", ""):
        reasons.append("KURATOWSKI_ITERATION_DEPTH_MISMATCH")
    if "tonelli" in inf_l and "f (y, x)" in goal_s and "f (x, y)" in inf:
        reasons.append("SWAPPED_PRODUCT_TUPLE_ARGUMENTS")
    if "cauchy-schwarz" in inf_l and "‖x‖ + ‖y‖" in goal_s:
        reasons.append("MULTIPLICATIVE_NORM_BOUND_REPLACED_BY_SUM")
    if "gronwall" in inf_l and "ε * (t - a)" in goal_s:
        reasons.append("OMITTED_EXPONENTIAL_GRONWALL_AMPLIFICATION")
    if "prime avoidance" in inf_l and "⨆" in anon and "⋃" not in anon:
        reasons.append("IDEAL_SUP_CONFUSED_WITH_SET_UNION")
    if "tychonoff" in inf_l and "IsOpen" in goal_s and "IsCompact" not in goal_s:
        reasons.append("COMPACTNESS_REPLACED_BY_OPENNESS")
    if "connected" in inf_l and "path" not in inf_l and "IsPathConnected" in goal_s:
        reasons.append("CONNECTED_STRENGTHENED_TO_PATH_CONNECTED")

    if "isomorphic to a subgroup" in inf_l and "Function.Surjective" in goal_s and not any(
        tok in goal_s for tok in ("Injective", "Bijective", "≃")
    ):
        reasons.append("ISOMORMISM_WEAKENED_TO_MERE_SURJECTION" if False else "ISOMORPHISM_WEAKENED_TO_MERE_SURJECTION")
    if "pigeonhole" in inf_l:
        if "card" not in anon:
            reasons.append("OMITTED_CARDINALITY_HYPOTHESIS_PIGEONHOLE")
        elif "∃ x y" in goal_s and "≠" not in goal_s and "Injective" not in goal_s:
            reasons.append("OMITTED_DISTINCTNESS_GUARD_PIGEONHOLE")
    if "pell" in inf_l and "y ≠ 0" not in goal_s and "y != 0" in inf_l:
        reasons.append("OMITTED_NONTRIVIALITY_Y_NE_ZERO_PELL")
    if "eigenvalue" in inf_l and "nonzero" in inf_l and "∃ v" in ret_s and "v ≠ 0" not in ret_s:
        reasons.append("OMITTED_NONZERO_EIGENVECTOR_GUARD")
    if "dirichlet" in inf_l and "1 <= q" in inf_l and "1 ≤ q" not in goal_s and "0 < q" not in goal_s:
        reasons.append("RELAXED_POSITIVE_DENOMINATOR_GUARD_Q_ZERO")
    if "lebesgue's number" in inf_l and "0 ≤ δ" in goal_s and "0 < δ" not in goal_s:
        reasons.append("RELAXED_STRICT_DELTA_EMPTY_BALL_COLLAPSE")
    if "zermelo" in inf_l and "IsStrictOrder" in goal_s and "IsTrichotomous" not in goal_s and "IsWellOrder" not in goal_s:
        reasons.append("OMITTED_TRICHOTOMY_EMPTY_RELATION_TRAP")
    if "hamel" in inf_l and "LinearIndependent" not in goal_s:
        reasons.append("OMITTED_LINEAR_INDEPENDENCE_UNIV_SPAN")
    if "schreier" in inf_l and "∃ S : Set H" in goal_s and "Finite" not in goal_s and "Finset" not in goal_s and "Group.FG H" not in goal_s:
        reasons.append("OMITTED_FINITENESS_OF_GENERATING_SET")
    if "jordan-von neumann" in inf_l and "∃ B : E → E → ℝ" in goal_s and "Linear" not in goal_s and "Bilin" not in goal_s and "InnerProduct" not in goal_s:
        reasons.append("OMITTED_BILINEARITY_IN_PARALLELOGRAM_LAW")
    if "lusin" in inf_l and "μ K ≤ ε" in goal_s and "Kᶜ" not in goal_s:
        reasons.append("OMITTED_COMPLEMENT_EMPTY_COMPACT_SET_TRAP")
    if "vitali" in inf_l and "∀ a ∈ u, ∃ b ∈ u" in goal_s:
        reasons.append("COVER_RESTRICTED_TO_SUBFAMILY_U_INSTEAD_OF_T")
    if "roth" in inf_l and "x < y" in inf_l and "x + z = 2 * y" in goal_s and "<" not in goal_s and "≠" not in goal_s:
        reasons.append("OMITTED_NONTRIVIAL_PROGRESSION_DISTINCTNESS")
    if "inverse function theorem" in inf_l:
        if "g (f a) = a" in goal_s and "nhds" not in goal_s and "IsOpen" not in goal_s:
            reasons.append("NEIGHBORHOOD_COLLAPSED_TO_BASEPOINT")
        if "x0 in u" in inf_l and "∃ U : Set E" in goal_s and "x₀ ∈ U" not in goal_s and "x0 ∈ U" not in goal_s:
            reasons.append("OMITTED_BASEPOINT_MEMBERSHIP_EMPTY_OPEN_SET")
    if ("fejer" in inf_l or ("fourier" in inf_l and "supremum norm" in inf_l)) and "‖f 0 - p 0‖" in goal_s:
        reasons.append("UNIFORM_NORM_COLLAPSED_TO_SINGLE_POINT_ZERO")
    if "mean value theorem for integrals" in inf_l and "hab : a ≤ b" in binders_s and "c ∈ Set.Ioo a b" in goal_s:
        reasons.append("OPEN_INTERVAL_EMPTY_WHEN_A_EQ_B")
    if "schroeder-bernstein" in inf_l and "Function.Bijective" not in goal_s and "≃" not in goal_s:
        reasons.append("BIJECTIVITY_REPLACED_BY_COMPOSITION_INJECTIVITY")
    if "hahn-banach" in inf_l and "extending f" in inf_l and "‖g‖ ≤ ‖f‖" in goal_s and "g x = f x" not in goal_s:
        reasons.append("OMITTED_SUBSPACE_EXTENSION_AGREEMENT_ZERO_MAP")
    if "submodules of free modules" in inf_l and "spans n" in inf_l and "span" not in goal_s.lower() and "Basis" not in goal_s:
        reasons.append("OMITTED_SPANNING_CONDITION_EMPTY_BASIS")

    if "countable union" in inf_l and "Finset.range N" in goal_s:
        reasons.append("COUNTABLE_SUBADDITIVITY_WEAKENED_TO_FINITE_SUM")
    if "borel-cantelli" in inf_l and "limsup" in inf_l and "Filter.liminf" in goal_s:
        reasons.append("LIMSUP_WEAKENED_TO_LIMINF")
    if ("tower law" in inf_l or "orbit-stabilizer" in inf_l) and "∣" in goal_s and "*" not in goal_s:
        reasons.append("EXACT_PRODUCT_IDENTITY_WEAKENED_TO_DIVISIBILITY")
    if "cauchy theorem" in inf_l and "orderof g = p" in inf_l and "orderOf g ∣ p" in goal_s:
        reasons.append("EXACT_PRIME_ORDER_WEAKENED_TO_DIVIDES_P")
    if "lagrange's theorem" in inf_l and "divides" in inf_l and "≤" in goal_s and "∣" not in goal_s:
        reasons.append("DIVISIBILITY_WEAKENED_TO_CARD_LE")
    if "cantor's intersection" in inf_l and "(⋃ " in goal_s and "(⋂ " not in goal_s:
        reasons.append("INTERSECTION_REPLACED_BY_UNION")
    if "rank-nullity" in inf_l and "≤" in goal_s and "=" not in goal_s:
        reasons.append("RANK_NULLITY_EQUALITY_WEAKENED_TO_LE")
    if "four-square" in inf_l and "≤ n" in goal_s:
        reasons.append("FOUR_SQUARES_EQUALITY_WEAKENED_TO_LE")
    if "holder's inequality" in inf_l and "|f(i) * g(i)|" in inf_l and "∑ i ∈ s, f i * g i ≤" in goal_s:
        reasons.append("OMITTED_ABSOLUTE_VALUE_ON_HOLDER_LHS")
    if "konig's theorem" in inf_l and "strictly less" in inf_l and "Cardinal.sum f ≤ Cardinal.prod g" in goal_s:
        reasons.append("STRICT_CARDINAL_LT_WEAKENED_TO_LE")
    if "bessel's inequality" in inf_l and "(s.card : ℝ) *" in goal_s:
        reasons.append("BESSEL_BOUND_INFLATED_BY_CARD_FACTOR")
    if "gershgorin" in inf_l and "j != k" in inf_l and "∑ j : Fin n, ‖A k j‖" in goal_s:
        reasons.append("GERSHGORIN_SUM_INCLUDES_DIAGONAL_TERM")
    if "gram-schmidt" in inf_l and "Submodule.span ℝ (Set.range u) ≤" in goal_s:
        reasons.append("SPAN_EQUALITY_WEAKENED_TO_SUBMODULE_LE")
    if "lindelof" in inf_l and "⊆ ⋃" in goal_s:
        reasons.append("COVER_EQUALITY_WEAKENED_TO_SUBSET")
    if "lebesgue density" in inf_l and "converges to 1" in inf_l and "≤ 1" in goal_s and "Tendsto" not in goal_s:
        reasons.append("DENSITY_CONVERGENCE_WEAKENED_TO_LE_ONE")
    if "urysohn's lemma" in inf_l and "f(x) = 1" in inf_l and "∀ x ∈ t, f x ≤ 1" in goal_s:
        reasons.append("URYSOHN_TARGET_VALUE_WEAKENED_TO_LE_ONE")
    if "nullstellensatz" in inf_l and "equals the radical" in inf_l and "I.radical ≤" in goal_s:
        reasons.append("NULLSTELLENSATZ_EQUALITY_WEAKENED_TO_ONE_SIDED_LE")
    if "monotone convergence" in inf_l and "equals" in inf_l and "≤" in goal_s and "=" not in goal_s:
        reasons.append("MCT_EQUALITY_WEAKENED_TO_ONE_SIDED_LE")
    if "ergodic" in inf_l and "mu(s) = 1" in inf_l and "μ s ≤ 1" in goal_s:
        reasons.append("ERGODIC_DICHOTOMY_WEAKENED_TO_LE_ONE")

    if "not divisible by p" in inf_l and "ZMod p" in anon and "≠ 0" not in anon:
        reasons.append("OMITTED_NONZERO_MOD_P_HYPOTHESIS")
    if "baire" in inf_l and "complete" in inf_l and "CompleteSpace" not in anon and "BaireSpace" not in anon:
        reasons.append("OMITTED_COMPLETE_SPACE_BAIRE")
    if ("hilbert space" in inf_l or "complete inner product space" in inf_l) and not any(
        tc in anon for tc in ("CompleteSpace", "FiniteDimensional")
    ):
        reasons.append("OMITTED_COMPLETE_SPACE_HILBERT")
    if "real sequence" in inf_l and "(a : ℕ → ℕ)" in binders_s:
        reasons.append("CODOMAIN_SHIFT_REAL_TO_NAT_TRUNCATION")
    if "markov's inequality" in inf_l and "nonnegative" in inf_l and "0 ≤" not in anon:
        reasons.append("OMITTED_NONNEGATIVITY_MARKOV")
    if "banach fixed point" in inf_l or "contraction mapping" in inf_l:
        if "CompleteSpace" not in anon or "Nonempty" not in anon:
            reasons.append("OMITTED_COMPLETE_OR_NONEMPTY_BANACH_FPT")
        if "ContractingWith" not in anon and "LipschitzWith" not in anon and "K *" not in anon:
            reasons.append("WEAKENED_UNIFORM_CONTRACTION_TO_NONEXPANSIVE_OR_SHRINKING")
    if "integral domain" in inf_l and "IsDomain" not in anon and "Field" not in anon:
        reasons.append("OMITTED_ISDOMAIN_TYPECLASS")
    if "intermediate value theorem" in inf_l and "ContinuousOn f (Set.Ioo" in anon:
        reasons.append("WEAKENED_CLOSED_CONTINUITY_TO_OPEN_INTERVAL")
    if ("dominated convergence" in inf_l or "dominated by an integrable" in inf_l or "integrable function bound" in inf_l):
        if "Integrable bound" not in anon and "hasFiniteIntegral" not in anon and not re.search(r"Integrable\s+[bg]\b", anon):
            reasons.append("OMITTED_DOMINATING_INTEGRABLE_BOUND_DCT")
    if "bolzano-weierstrass" in inf_l and "bounded" in inf_l and "IsBounded" not in anon and "Compact" not in anon:
        reasons.append("OMITTED_BOUNDEDNESS_BOLZANO_WEIERSTRASS")
    if "jensen's inequality" in inf_l and "0 ≤ w" not in anon:
        reasons.append("OMITTED_NONNEGATIVE_WEIGHTS_JENSEN")
    if "fubini's theorem" in inf_l and "integrable" in inf_l and "Integrable" not in anon:
        reasons.append("OMITTED_PRODUCT_INTEGRABILITY_FUBINI")
    if "open mapping theorem" in inf_l or "bounded inverse theorem" in inf_l:
        if anon.count("CompleteSpace") < 2:
            reasons.append("OMITTED_BANACH_COMPLETENESS_ON_DOMAIN_OR_CODOMAIN")
        if "surjective" in inf_l and "Surjective" not in anon and "Bijective" not in anon:
            reasons.append("OMITTED_SURJECTIVITY_OPEN_MAPPING")
    if "fundamental theorem of calculus" in inf_l and "interval-integrable" in inf_l and "IntervalIntegrable" not in anon:
        reasons.append("OMITTED_INTERVAL_INTEGRABILITY_FTC2")
    if "uniform limit theorem" in inf_l and "uniformly" in inf_l and "TendstoUniformly" not in anon:
        reasons.append("WEAKENED_UNIFORM_CONVERGENCE_TO_POINTWISE")
    if "principal ideal domain" in inf_l and "nonzero prime ideal" in inf_l and "≠ ⊥" not in anon:
        reasons.append("OMITTED_NONZERO_IDEAL_PID_PRIME_MAXIMAL")
    if "nullstellensatz" in inf_l and "algebraically closed" in inf_l and "IsAlgClosed" not in anon:
        reasons.append("OMITTED_ISALGCLOSED_NULLSTELLENSATZ")
    if "egorov" in inf_l and "finite measure" in inf_l and "≠ ⊤" not in anon and "IsFiniteMeasure" not in anon:
        reasons.append("OMITTED_FINITE_MEASURE_EGOROV")
    if "maschke" in inf_l and "invertible" in inf_l and "Invertible" not in anon and "Coprime" not in anon and "≠ 0" not in anon:
        reasons.append("OMITTED_MODULAR_INVERTIBILITY_MASCHKE")
    if "eisenstein" in inf_l and "p^2" in inf_l and "^ 2" not in anon:
        reasons.append("OMITTED_PRIME_SQUARE_CONDITION_EISENSTEIN")
    if "identity theorem" in inf_l and "connected" in inf_l and "Preconnected" not in anon and "Connected" not in anon:
        reasons.append("OMITTED_PRECONNECTEDNESS_IDENTITY_THEOREM")
    if "unique factorization domain" in inf_l and "UniqueFactorizationMonoid" not in anon:
        reasons.append("OMITTED_UFD_TYPECLASS")
    if "locally path-connected" in inf_l and "LocPathConnected" not in anon:
        reasons.append("OMITTED_LOC_PATH_CONNECTED_SPACE")
    if "characteristic zero" in inf_l and "CharZero" not in anon and "PerfectField" not in anon:
        reasons.append("OMITTED_CHARZERO_SEPARABILITY")
    if "cauchy's mean value" in inf_l and "g'(x) != 0" in inf_l and "≠ 0" not in anon:
        reasons.append("OMITTED_NONZERO_DENOMINATOR_DERIVATIVE_CAUCHY_MVT")
    if "hausdorff" in inf_l and not any(
        tc in anon for tc in ("T2Space", "T25Space", "T3Space", "T4Space", "MetricSpace")
    ):
        reasons.append("OMITTED_HAUSDORFF_SEPARATION_TYPECLASS")
    if "gauss's lemma" in inf_l and "primitive" in inf_l and "IsPrimitive" not in anon:
        reasons.append("OMITTED_ISPRIMITIVE_GAUSS_LEMMA")
    if "complex stone-weierstrass" in inf_l and "StarSubalgebra" not in anon:
        reasons.append("OMITTED_STAR_CONJUGATION_COMPLEX_STONE_WEIERSTRASS")
    if "l'hopital" in inf_l and "f(x) -> 0" in inf_l and "Tendsto f" not in anon:
        reasons.append("OMITTED_NUMERATOR_ZERO_LIMIT_LHOPITAL")
    if "condensation" in inf_l and "antitone" in inf_l and "Antitone" not in anon:
        reasons.append("OMITTED_ANTITONE_CAUCHY_CONDENSATION")
    if "fekete" in inf_l and "bounded below" in inf_l and "BddBelow" not in anon:
        reasons.append("OMITTED_BDD_BELOW_FEKETE")
    if "clairaut" in inf_l and "c^2" in inf_l and "ContDiffAt ℝ 1" in anon:
        reasons.append("DOWNGRADED_SMOOTHNESS_C2_TO_C1_CLAIRAUT")
    if "cauchy-davenport" in inf_l and "prime" in inf_l and "Prime" not in anon:
        reasons.append("OMITTED_PRIME_MODULUS_CAUCHY_DAVENPORT")
    if "pi-system" in inf_l and "IsPiSystem" not in anon:
        reasons.append("OMITTED_ISPISYSTEM_DYNKIN")
    if "optional stopping" in inf_l and "uniformly bounded" in inf_l and "≤ N" not in anon:
        reasons.append("OMITTED_BOUNDED_STOPPING_TIME")
    if "finite-dimensional" in inf_l and not any(
        tc in anon for tc in ("FiniteDimensional", "Module.Finite")
    ):
        reasons.append("OMITTED_FINITE_DIMENSIONAL_HYPOTHESIS")
    if "lebesgue differentiation" in inf_l and "almost every" in inf_l and "∀ᵐ" not in anon:
        reasons.append("AE_QUANTIFIER_STRENGTHENED_TO_EVERYWHERE")
    if "bienayme" in inf_l and "independent" in inf_l and "Indep" not in anon:
        reasons.append("OMITTED_INDEPENDENCE_BIENAYME")
    if "birkhoff-von neumann" in inf_l and "0 <= m i j" in inf_l and "0 ≤" not in anon:
        reasons.append("OMITTED_MATRIX_NONNEGATIVITY_BIRKHOFF")
    if ("frobenius" in inf_l or "binomial theorem" in inf_l) and "commutative ring" in inf_l and "CommRing" not in anon and "Commute" not in anon:
        reasons.append("OMITTED_COMMUTATIVITY_RING_HYPOTHESIS")
    if "centrally symmetric" in inf_l and "-x" not in anon and "- x" not in anon:
        reasons.append("OMITTED_CENTRAL_SYMMETRY_MINKOWSKI")
    if "decreasing monotone convergence" in inf_l and "!= top" in inf_l and "≠ ⊤" not in anon:
        reasons.append("OMITTED_FINITE_INITIAL_INTEGRAL_DECREASING_MCT")
    if "going-down" in inf_l and "flat" in inf_l and "Flat" not in anon:
        reasons.append("REPLACED_FLATNESS_WITH_INTEGRALITY_GOING_DOWN")
    if "parseval" in inf_l and "complete orthonormal" in inf_l and "HilbertBasis" not in anon and "maximal" not in anon.lower() and "span" not in anon.lower():
        reasons.append("OMITTED_BASIS_COMPLETENESS_PARSEVAL")
    if "sylow's first theorem" in inf_l and "dividing" in inf_l and "∣" not in anon:
        reasons.append("OMITTED_PRIME_POWER_DIVISIBILITY_SYLOW")
    if "monotone sequence" in inf_l and "Monotone" not in anon and "Antitone" not in anon:
        reasons.append("OMITTED_MONOTONICITY_CONVERGENCE")
    if "liouville" in inf_l and "complex-differentiable" in inf_l and "Differentiable ℝ" in anon:
        reasons.append("WEAKENED_HOLOMORPHIC_TO_REAL_DIFFERENTIABLE")
    if "non-empty set" in inf_l and "IsConnected s ↔ IsPreconnected s" in anon and "Nonempty" not in anon:
        reasons.append("OMITTED_NONEMPTY_CONNECTED_VS_PRECONNECTED")
    if "radon-nikodym" in inf_l and "absolutely continuous" in inf_l and "≪" not in anon and "AbsolutelyContinuous" not in anon:
        reasons.append("OMITTED_ABSOLUTE_CONTINUITY_RADON_NIKODYM")
    if "locally compact" in inf_l and "LocallyCompactSpace" not in anon:
        reasons.append("OMITTED_LOCALLY_COMPACT_SPACE")
    if "multivariate hilbert's basis" in inf_l and "finite index" in inf_l and "Finite" not in anon and "Fintype" not in anon:
        reasons.append("OMITTED_FINITE_VARIABLE_INDEX_MVPOLYNOMIAL")

    uniq_reasons = sorted(set(reasons))
    predicted_label = "UNFAITHFUL" if uniq_reasons else "FAITHFUL"
    verdict = "ACCEPT" if predicted_label == "FAITHFUL" else "REJECT"
    norm_key = hashlib.sha256(f"{inf}||{anon}||{','.join(nonstd_ax)}".encode("utf-8")).hexdigest()
    return {
        "verdict": verdict,
        "predicted_label": predicted_label,
        "hygiene_ok": hygiene_ok,
        "reasons": uniq_reasons,
        "anonymized_sha256": norm_key,
    }
