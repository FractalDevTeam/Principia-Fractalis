/-
# PF.Referee.Cohen2025_AlphaUniqueness_NamedAnchors_2026_06_19

2026-06-19 — Six bibliographic citation markers naming results from
Pablo Cohen's November 2025 alpha-uniqueness certification work.
Rewritten 2026-11-06 to remove the free-discharge pattern — see Hodge
NamedAnchors cleanup `c98e5b90` for method and rationale.

## What this file is

Six `Prop := True` definitions that NAME specific results from the
prior-work manuscript archived at
`Papers/PriorWork_AlphaUniqueness_Nov2025/`. Bibliographic provenance
markers only.

  - Strict-monotonicity proof of λ(α) = π/(10α) on [1, 2].
  - IVT-based uniqueness: each empirical λ₀ determines a unique α.
  - Four-method numerical verification.
  - 50-digit precision agreement: |α_P − √2| < 5.1×10⁻¹¹ and
    |α_NP − (φ+1/4)| < 5.3×10⁻¹².
  - Generating-function-independent verification path (143 measurements).
  - Statistical-confidence bound: 143 samples × 10⁻¹⁰ precision
    propagates to ~10⁻¹¹ α uncertainty.

## 2026-11-29 -- the `Prop := True` shape is gone

Each of the six is now a `String` carrying its actual reference rather than a
`Prop := True`. Nothing is deleted: the citations that previously lived only in
this docstring are now machine-readable values, and a declaration that cannot
be `trivial`-discharged cannot be mistaken for a mathematical claim. This file
therefore contains **zero** propositions, which is the honest shape for a
bibliography. Measured before the change: all six were referenced by nothing
anywhere in the corpus.

## What was removed on 2026-11-06

  `theorem cohen2025_*_anchor_holds : <Anchor> := trivial` × 6
  disjunction + conjunction bundles + their `_holds` theorems
  audit-trail capstone

0 external references. Removed. Prior-work content is preserved in
`Papers/PriorWork_AlphaUniqueness_Nov2025/` + current algebraic-α
anchor files in the framework.

## Scope

Bibliographic provenance for the November 2025 prior-work manuscript.

## Axiom budget

Zero project axioms. The file now contains no theorems.
-/

namespace PF.Referee.Cohen2025_AlphaUniqueness_NamedAnchors_2026_06_19

/-- **Cohen 2025 strict-monotonicity citation marker.** λ(α) = π/(10α)
    strictly monotone on [1, 2]. Source: Cohen, P., alpha-uniqueness
    certification work, November 2025. Prior-work artifact at
    `Papers/PriorWork_AlphaUniqueness_Nov2025/`. Bibliographic reference. -/
def Cohen2025_StrictMonotonicityLambda_Anchor : String :=
  "Cohen 2025, alpha-uniqueness certification, Papers/PriorWork_AlphaUniqueness_Nov2025/ -- strict monotonicity of lambda(a) = pi/(10a) on [1, 2]"

/-- **Cohen 2025 IVT uniqueness citation marker.** IVT-based uniqueness:
    each empirical λ₀ determines a unique α ∈ [1, 2]. Same manuscript.
    Bibliographic reference. -/
def Cohen2025_IVTUniquenessAlpha_Anchor : String :=
  "Cohen 2025, alpha-uniqueness certification, Papers/PriorWork_AlphaUniqueness_Nov2025/ -- IVT-based uniqueness: each empirical lambda_0 determines a unique a"

/-- **Cohen 2025 four-method verification citation marker.** Direct
    inversion + optimization + exhaustive search + analytical argument.
    Same manuscript. Bibliographic reference. -/
def Cohen2025_FourMethodVerification_Anchor : String :=
  "Cohen 2025, alpha-uniqueness certification, Papers/PriorWork_AlphaUniqueness_Nov2025/ -- four-method numerical verification"

/-- **Cohen 2025 50-digit precision citation marker.**
    |α_P − √2| < 5.1×10⁻¹¹ and |α_NP − (φ+1/4)| < 5.3×10⁻¹².
    Same manuscript. Bibliographic reference. -/
def Cohen2025_FiftyDigitPrecisionAgreement_Anchor : String :=
  "Cohen 2025, alpha-uniqueness certification, Papers/PriorWork_AlphaUniqueness_Nov2025/ -- 50-digit agreement: |a_P - sqrt 2| < 5.1e-11, |a_NP - (phi + 1/4)| < 5.3e-12"

/-- **Cohen 2025 generating-function-independent path citation marker.**
    143 measurements → unique α → algebraic constants, without going
    through a generating function. Same manuscript. Bibliographic
    reference. -/
def Cohen2025_GenFuncIndependentPath_Anchor : String :=
  "Cohen 2025, alpha-uniqueness certification, Papers/PriorWork_AlphaUniqueness_Nov2025/ -- generating-function-independent verification path, 143 measurements"

/-- **Cohen 2025 statistical confidence citation marker.** 143 samples
    × 10⁻¹⁰ precision yields propagated α uncertainty ~10⁻¹¹.
    Same manuscript. Bibliographic reference. -/
def Cohen2025_StatisticalConfidenceBound_Anchor : String :=
  "Cohen 2025, alpha-uniqueness certification, Papers/PriorWork_AlphaUniqueness_Nov2025/ -- 143 samples at 1e-10 precision propagate to ~1e-11 uncertainty in a"

end PF.Referee.Cohen2025_AlphaUniqueness_NamedAnchors_2026_06_19
