/-
Copyright (c) 2026 Pablo Cohen. All rights reserved.
Released under Apache 2.0 license.

# H1 resolved: the Yang-Mills encoding is INHABITABLE, and that is not reassuring

`codex/UNIFICATION_COUNTERMODEL_LEDGER.md` §H lists **H1** as a live, unprobed
risk:

> "**The YM encoding may be inconsistent, not merely vacuous.**
> `satisfiesClayAxioms` demands `0 < Δ ∧ 1 ≤ Δ ∧ Δ ≠ 1` alongside twelve
> analytic conjuncts on a finite-dimensional model. If uninhabitable, `∃ T, …`
> is **false** and the YM sector is refuted on its own encoding."
>
> *What would settle it:* "Exhibit an inhabitant of `Bridge5SubstrateQYM`
> meeting all fifteen conjuncts, or prove none exists."

## Part 1 — H1 is answered: NO inconsistency

The inhabitant already existed in the kernel and nobody checked.
`PF_YM_bridge5_yields_Clay_YangMillsMassGap_substrate` exhibits
`pfBridge5Witness` and discharges all fifteen conjuncts explicitly. So
`∃ T, satisfiesClayAxioms T ∧ massGap T > 0` is **true**, and the YM sector is
**NOT refuted on its own encoding**. H1's specific worry also dissolves: the
three `Δ` conditions are jointly satisfiable, and `Δ = 3/2` satisfies them --
`delta_conditions_are_satisfiable` below.

H1 should be moved out of "live risks not yet probed" and recorded as answered
negatively.

## Part 2 — why that answer is the opposite of good news

A conjunction is cheap to inhabit when its hard conjuncts carry no hard
content. Four of the fifteen are **literally `True`**, proved here by `rfl`
rather than argued:

* `OSRP_Compatible_Interacting_Ham_Open`
* `GlimmJaffe_OS_SU2_TypedAnchor`
* `StreaterWightman_SU2_TypedAnchor`
* `OsterwalderSchrader_SU2_TypedAnchor`

Of the remainder, eight are properties of the fixed `2 × 2` real matrix
`!![1, 1/2; 1/2, 1]`, its bilinear form, and its propagator; two are properties
of a chosen Gaussian; three are inequalities at `Δ = 3/2`.

And the two conjuncts whose *names* carry the hard mathematics are weaker than
they read:

* `BochnerMinlosR4TypedStatement` asks for an atomless probability measure on
  `Fin 4 → ℝ`, i.e. on **ℝ⁴** -- not on `𝒮'(ℝ⁴)`. Bochner-Minlos is a theorem
  about nuclear spaces; a Gaussian on a 4-dimensional vector space is not an
  instance of it.
* `ContinuumMassGapInfDimTypedStatement` has **no infinite-dimensionality
  hypothesis at all**, despite `InfDim` in its name. `infDim_predicate_has_a
  _finite_dimensional_witness` proves it holds with `H := ℝ`, which is
  one-dimensional. In fairness, the corpus's own witness
  (`ym_continuum_mass_gap_three_halves`) uses `lp (fun _ : ℕ => ℝ) 2`, a genuine
  infinite-dimensional space -- the honest choice. The point is that nothing
  downstream may *rely* on infinite-dimensionality, because the predicate does
  not force it.
* That predicate also asks only for **one** eigenvector with eigenvalue `Δ`. A
  mass gap is a statement about the whole spectrum
  (`spec(H) ⊆ {0} ∪ [Δ, ∞)`); an eigenvalue bounded below by 1 is not a gap.

## Conclusion

H1 is closed: **consistent, not refuted.** The YM axis is vacuous rather than
contradictory, which is where the ledger's `entry_ym_clay_capstone` already
places it ("Belongs in `analogue` once its reduction is written"). This file
supplies the mechanical half of that reduction: the conjunction is inhabitable,
and four of its fifteen clauses are `True` by definition.

Nothing here proves or disproves the Clay Yang-Mills problem, and nothing here
weakens the real finite-dimensional content -- the `2 × 2` symmetric PSD
matrix facts and the propagator analysis are genuine, small, and correctly
scoped in their own files.

No proof gaps, no kernel-bypassing evaluation, no project axioms.
-/
import PF.YangMills.Bridge5_YM_SubstrateDischarge

namespace PrincipiaTractalis.H1Resolution

open PrincipiaTractalis.YangMills.Bridge5_YM_SubstrateDischarge
open PrincipiaTractalis.YM_ContinuumMassGapInfDimWitness
open PrincipiaTractalis.YM_Wave56ContinuumLiftAttempt
open PrincipiaTractalis.YM_BochnerMinlosR4Witness

/-! ## 1. H1 answered: the encoding is inhabitable -/

/-- **H1, ANSWERED NEGATIVELY: no inconsistency.** The fifteen-conjunct
`satisfiesClayAxioms` is inhabitable; the witness already existed. Re-exported
here so the risk register has something citable. -/
theorem h1_encoding_is_inhabitable :
    PF.Referee.StandardClayStatements.Clay_YangMillsMassGap_Standard
      PF_YMEncodingBridge5 :=
  PF_YM_bridge5_yields_Clay_YangMillsMassGap_substrate

/-- H1's specific worry dissolved: the three `Δ` conditions it flagged as
possibly conflicting are jointly satisfiable, and `3/2` satisfies them. -/
theorem delta_conditions_are_satisfiable :
    ∃ d : ℝ, 0 < d ∧ 1 ≤ d ∧ d ≠ 1 :=
  ⟨3 / 2, by norm_num, by norm_num, by norm_num⟩

/-! ## 2. Four of the fifteen conjuncts are `True` by definition -/

theorem osrp_conjunct_is_True :
    OSRP_Compatible_Interacting_Ham_Open = True := rfl

theorem glimmJaffe_conjunct_is_True :
    GlimmJaffe_OS_SU2_TypedAnchor = True := rfl

theorem streaterWightman_conjunct_is_True :
    StreaterWightman_SU2_TypedAnchor = True := rfl

theorem osterwalderSchrader_conjunct_is_True :
    OsterwalderSchrader_SU2_TypedAnchor = True := rfl

/-- **Four of the fifteen clauses are literally `True`.** Proved by `rfl`, so
this is definitional vacuity and not an interpretation. -/
theorem four_of_fifteen_conjuncts_are_vacuous :
    OSRP_Compatible_Interacting_Ham_Open = True
      ∧ GlimmJaffe_OS_SU2_TypedAnchor = True
      ∧ StreaterWightman_SU2_TypedAnchor = True
      ∧ OsterwalderSchrader_SU2_TypedAnchor = True :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 3. `InfDim` is in the name, not in the statement -/

/-- **The inf-dim predicate has a one-dimensional witness.** `H := ℝ` with
`Hamil := (3/2) • ·` inhabits `ContinuumMassGapInfDimTypedStatement`, so the
predicate does not force infinite dimension despite its name.

The corpus's own witness uses a genuine `lp 2` space and is the honest choice;
what this shows is that no downstream argument may *rely* on
infinite-dimensionality, because the predicate does not supply it. -/
theorem infDim_predicate_has_a_finite_dimensional_witness :
    ContinuumMassGapInfDimTypedStatement :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance,
   (fun x : ℝ => (3 / 2 : ℝ) * x), (3 / 2 : ℝ), (1 : ℝ),
   by norm_num, by norm_num, by norm_num, one_ne_zero, by norm_num⟩

/-! ## 4. Assembled -/

/-- **H1 closed.** The encoding is inhabitable, so the YM sector is consistent
rather than refuted; and the inhabitability is cheap -- four clauses are `True`
by definition, and the clause named for infinite dimension admits a
one-dimensional witness. -/
theorem h1_resolved :
    PF.Referee.StandardClayStatements.Clay_YangMillsMassGap_Standard
        PF_YMEncodingBridge5
      ∧ (∃ d : ℝ, 0 < d ∧ 1 ≤ d ∧ d ≠ 1)
      ∧ (OSRP_Compatible_Interacting_Ham_Open = True
          ∧ GlimmJaffe_OS_SU2_TypedAnchor = True
          ∧ StreaterWightman_SU2_TypedAnchor = True
          ∧ OsterwalderSchrader_SU2_TypedAnchor = True)
      ∧ ContinuumMassGapInfDimTypedStatement :=
  ⟨h1_encoding_is_inhabitable, delta_conditions_are_satisfiable,
   four_of_fifteen_conjuncts_are_vacuous,
   infDim_predicate_has_a_finite_dimensional_witness⟩

end PrincipiaTractalis.H1Resolution

/-! ## Verification -/
#print axioms PrincipiaTractalis.H1Resolution.h1_encoding_is_inhabitable
#print axioms PrincipiaTractalis.H1Resolution.delta_conditions_are_satisfiable
#print axioms PrincipiaTractalis.H1Resolution.four_of_fifteen_conjuncts_are_vacuous
#print axioms PrincipiaTractalis.H1Resolution.infDim_predicate_has_a_finite_dimensional_witness
#print axioms PrincipiaTractalis.H1Resolution.h1_resolved
