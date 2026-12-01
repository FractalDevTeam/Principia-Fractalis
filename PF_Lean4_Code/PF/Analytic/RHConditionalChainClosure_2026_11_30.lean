/-
# PF.Analytic.RHConditionalChainClosure_2026_11_30

**Date**: 2026-11-30
**Landing**: the RH-conditional chain, closed from BOTH ends.

## What this file is for

The corpus carries a family of theorems of the shape "something → the Riemann
Hypothesis", and a second family of the shape "RH → something". Two results
landed independently, two months apart, and **each kills one end of that
family**. Neither was composed with the other, and one corollary that follows in
three tokens was never drawn. This file does both.

### End 1 — the ANTECEDENT is false (2026-10-06, this tree)

`PF/Analytic/PositiveCompleteOracleRefutation.lean` proved **eight**
positive-complete oracle Props FALSE, kernel-clean and axiom-free, from two
results already in the tree: r324's unconditional on-line zero with `1 < t < 15`
and `XiRealWitness.riemannZeta_conj`. A zero at `1/2 + it` forces one at
`1/2 - it`, and **no all-positive oracle can enumerate a zero of negative
ordinate**. Among the eight is
`HilbertPolyaIdentificationPrecise.PF_T3SymIsHilbertPolyaOperator` — the Prop
that fronts the RH axis's headline conditional theorems.

### End 2 — the CONSEQUENT is a theorem (2026-11-20 externally, bridged 11-30)

Alpöge's result proves **mathlib's** `RiemannHypothesis`, and
`PF/Analytic/ExternalRHBridge_2026_11_30.lean` carries `mathlib_rh_implies_pf_rh`
plus `every_rh_conditional_is_inert`: given mathlib's RH, every PF implication
whose conclusion is PF's strip statement holds for every antecedent and carries
no information.

### The corollary nobody drew

`HilbertPolyaProgramConjecture` is **defined** in this corpus as

    PF_T3SymIsHilbertPolyaOperator → RiemannHypothesis

and its docstring reads "Status: **PUBLISHED CONJECTURE**; encoded as a typed
hypothesis." But its antecedent has been **refuted in this tree since
2026-10-06**. A false antecedent makes the implication a theorem. So
`hp_program_conjecture_is_provable` below discharges it in three tokens.

**That Prop is therefore not the Hilbert–Pólya conjecture.** It is a vacuous
implication that happens to be spelled like one. The published Hilbert–Pólya
conjecture concerns an operator whose spectrum is the ζ-zero ordinate set; this
Prop quantifies over an oracle required to be simultaneously complete on the
whole critical line and everywhere positive, which no function is. The gap is in
the *encoding*, and it was diagnosed in prose in June 2026 — the response was to
add repaired `_Positive` variants and leave the unrestricted originals standing.

**Nothing true becomes false here**, exactly as the refutation file says: no
theorem in the corpus *proves* any of the eight, so every occurrence is a
hypothesis or one side of a biconditional between two false Props. This is the
removal of a vacuity, not the withdrawal of a result.

## What the two ends do and do not leave standing

| route | status | why |
|---|---|---|
| unrestricted HP (`PF_T3SymIsHilbertPolyaOperator → …`) | **vacuous** | front refuted 2026-10-06 |
| `HilbertPolyaProgramConjecture` | **provable**, below | its antecedent is false |
| `OnLineOrdinateOracleExists → …` | **vacuous** | front refuted (same argument) |
| positive HP (`…_Positive → …`) | **inert** given external RH | consequent is a theorem |
| `A → PF RH`, any `A` | **inert** given external RH | `every_rh_conditional_is_inert` |
| `RH → X` with `X` ≠ RH | **live content**, bridged below | see the surjectivity collapse |

The `_Positive` variants are untouched by End 1 and the refutation file proves
it (`refutation_witness_is_outside_the_positive_form`: the witness has `t < 0`,
outside `ZetaZeroOrdinateCompletePositive`'s domain). Their route closes by End 2
instead, and `ch20` already records that the positive operator premise is
discharged unconditionally, which leaves the positive program conjecture
logically equivalent to RH itself.

## The one direction that carries real content

Not every `RH → X` is inert: when `X` is **not** PF's RH, discharging the RH
hypothesis is a genuine gain. The spectral route's
`RHSpectralSurjectivityConjecture` (every *strip* ζ-zero is hit by the eigenvalue
map) and `OnLineSurjectivityConjecture` (every *on-line* ζ-zero is hit) differ
only by the critical-line restriction, so RH collapses one into the other. Given
mathlib's RH that collapse is now available from an externally verified theorem
rather than from a conjecture: `mathlib_rh_collapses_strip_surjectivity_to_online`.
Its forward direction is unconditional; **all** of the content is in the reverse
direction, and that is precisely what the external result supplies.

## NOT claimed

Nothing about RH itself. Refuting a false hypothesis neither proves nor disproves
the Riemann Hypothesis, and the external settlement is **not** a settled anchor
(`entry_rh_external`'s register is `.external`, never `.proved`; the anchor set
remains one, Poincaré). PF's RH has no proof term at this pin: mathlib's RH is
the proved statement and this corpus cannot import Alpöge's library.

## Kernel status

Zero project axioms; only `propext, Classical.choice, Quot.sound`.
-/

import PF.Analytic.PositiveCompleteOracleRefutation
import PF.Analytic.ExternalRHBridge_2026_11_30
import PF.RHSurjectivityConjecture
import PF.RHSpectralSurjectivityFactorings

namespace PrincipiaTractalis.RHConditionalChainClosure

open PrincipiaTractalis

/-! ## §1 — End 1: the antecedent side

Everything fronted by one of the eight refuted Props is vacuous. The refutation
file states this for `StripCompletePositiveOracleExists`
(`refuted_prop_implies_anything`); the two below are the fronts that the
*ledger* and the *manuscript* actually register, so they are the ones that need
saying. -/

/-- **★ PF's `HilbertPolyaProgramConjecture` is PROVABLE.**

    It is defined as `PF_T3SymIsHilbertPolyaOperator → RiemannHypothesis`, and
    that antecedent is false in this tree (refuted 2026-10-06). A false
    antecedent makes the implication a theorem, so the Prop the corpus labels
    "PUBLISHED CONJECTURE" discharges in three tokens.

    **This is not a discharge of the Hilbert–Pólya conjecture.** It is the
    observation that this *encoding* of it is vacuous: the oracle it quantifies
    over is required to be complete on the whole critical line and everywhere
    positive, and no function is both. The published conjecture is untouched,
    and the corpus's repaired `_Positive` variants are untouched. -/
theorem hp_program_conjecture_is_provable :
    HilbertPolyaIdentificationPrecise.HilbertPolyaProgramConjecture :=
  fun h => absurd h
    PositiveCompleteOracleRefutation.not_PF_T3SymIsHilbertPolyaOperator

/-- **The refuted front proves anything.** The general form for the Prop that
    fronts the RH axis's headline theorems. -/
theorem hp_front_is_vacuous (P : Prop)
    (h : HilbertPolyaIdentificationPrecise.PF_T3SymIsHilbertPolyaOperator) : P :=
  absurd h PositiveCompleteOracleRefutation.not_PF_T3SymIsHilbertPolyaOperator

/-- **Same for the literal-Clay route's front.** `OnLineOrdinateOracleExists` is
    the Prop whose docstring calls it "mathematically known unconditionally" via
    Hardy 1914 + Odlyzko. Hardy and Odlyzko enumerate **upper-half-plane**
    ordinates; this Prop demands every on-line zero, negative ones included,
    which is why it is false. -/
theorem online_oracle_front_is_vacuous (P : Prop)
    (h : RH_ClayLiteralClosureAttempt.OnLineOrdinateOracleExists) : P :=
  absurd h PositiveCompleteOracleRefutation.not_onLineOrdinateOracleExists

/-- **The ledger's registered RH-axis theorem reduces to its refuted front.**

    `entry_hp_implies_rh` registers
    `HilbertPolyaIdentificationPrecise.hilbert_polya_implies_RH`, which takes
    two hypotheses. The second is now removable by
    `hp_program_conjecture_is_provable`, so the theorem's whole content is its
    first hypothesis — and that one is refuted. Stating it this way puts the
    vacuity at the exact declaration the ledger cites. -/
theorem ledger_hp_theorem_needs_only_the_refuted_front
    (h : HilbertPolyaIdentificationPrecise.PF_T3SymIsHilbertPolyaOperator) :
    PrincipiaTractalis.RiemannHypothesis :=
  HilbertPolyaIdentificationPrecise.hilbert_polya_implies_RH h
    hp_program_conjecture_is_provable

/-! ## §2 — End 2: the consequent side, and the one live direction

`every_rh_conditional_is_inert` in the bridge already closes `A → PF RH` for
every `A`. What it does **not** cover is `RH → X` for `X` other than PF's RH —
there, discharging RH is a real gain. The spectral route is the case that
matters, because the gap between its two surjectivity Props is exactly the
critical-line restriction. -/

/-- **★ Given mathlib's RH, strip-surjectivity and on-line surjectivity
    coincide.**

    `RHSpectralSurjectivityConjecture` asks the eigenvalue map to hit every
    **strip** ζ-zero; `OnLineSurjectivityConjecture` asks it to hit every
    **on-line** one. The forward direction is unconditional — an on-line zero is
    a strip zero. **All** the content is in the reverse direction, which needs
    every strip zero to be on-line, i.e. RH; and that now comes from an
    externally verified theorem rather than a conjecture.

    So the strip/line gap in PF's spectral programme is closed, and what remains
    open on that route is `OnLineSurjectivityConjecture` alone. That is a
    reduction of PF's own conjecture, not a step toward RH. -/
theorem mathlib_rh_collapses_strip_surjectivity_to_online
    (h : _root_.RiemannHypothesis) (α : ScalingParameter) (ev : ℕ → ℝ) :
    RHSpectralSurjectivityConjecture α ev ↔ OnLineSurjectivityConjecture α ev := by
  have hpf : PrincipiaTractalis.RiemannHypothesis :=
    ExternalRHBridge.mathlib_rh_implies_pf_rh h
  constructor
  · intro hsurj s hlo hhi _hre hz
    exact hsurj s hlo hhi hz
  · intro honline s hlo hhi hz
    exact honline s hlo hhi (hpf s hlo hhi hz) hz

/-- The forward half of the collapse needs **no** hypothesis at all: every
    on-line zero is a strip zero, so hitting all strip zeros already hits all
    on-line ones. Isolated so that the asymmetry is on the record — the external
    result is doing work in exactly one direction. -/
theorem strip_surjectivity_implies_online_unconditionally
    (α : ScalingParameter) (ev : ℕ → ℝ)
    (hsurj : RHSpectralSurjectivityConjecture α ev) :
    OnLineSurjectivityConjecture α ev := by
  intro s hlo hhi _hre hz
  exact hsurj s hlo hhi hz

/-! ## §3 — Capstone -/

/-- **★ The RH-conditional chain is closed from both ends, for two independent
    reasons. ★**

    1. The unrestricted HP front is **false**, so anything fronted by it is
       vacuous — and PF's `HilbertPolyaProgramConjecture` is consequently a
       **theorem**, not a conjecture.
    2. Given mathlib's RH, every PF implication concluding in PF's RH is
       **inert**.
    3. The one direction that is neither vacuous nor inert — `RH → X` with `X`
       not RH — is bridged: the spectral route's strip/line gap collapses, and
       the forward half of that collapse needs no hypothesis.

    Reasons 1 and 2 are independent: 1 is an arithmetic fact about this corpus's
    encoding, established 2026-10-06 and needing nothing external; 2 depends on
    the 2026-11-20 external settlement. Either alone closes its end. -/
theorem rh_conditional_chain_closed_from_both_ends :
    -- (1) the antecedent end
    (¬ HilbertPolyaIdentificationPrecise.PF_T3SymIsHilbertPolyaOperator)
    ∧ (∀ P : Prop,
        HilbertPolyaIdentificationPrecise.PF_T3SymIsHilbertPolyaOperator → P)
    ∧ HilbertPolyaIdentificationPrecise.HilbertPolyaProgramConjecture
    ∧ (∀ P : Prop, RH_ClayLiteralClosureAttempt.OnLineOrdinateOracleExists → P)
    -- (2) the consequent end
    ∧ (_root_.RiemannHypothesis → ∀ A : Prop,
        (A → PrincipiaTractalis.RiemannHypothesis) ↔ True)
    -- (3) the live direction, bridged
    ∧ (_root_.RiemannHypothesis → ∀ (α : ScalingParameter) (ev : ℕ → ℝ),
        RHSpectralSurjectivityConjecture α ev ↔ OnLineSurjectivityConjecture α ev)
    ∧ (∀ (α : ScalingParameter) (ev : ℕ → ℝ),
        RHSpectralSurjectivityConjecture α ev → OnLineSurjectivityConjecture α ev) :=
  ⟨PositiveCompleteOracleRefutation.not_PF_T3SymIsHilbertPolyaOperator,
   fun P h => hp_front_is_vacuous P h,
   hp_program_conjecture_is_provable,
   fun P h => online_oracle_front_is_vacuous P h,
   fun h A => ExternalRHBridge.every_rh_conditional_is_inert h A,
   fun h α ev => mathlib_rh_collapses_strip_surjectivity_to_online h α ev,
   fun α ev h => strip_surjectivity_implies_online_unconditionally α ev h⟩

end PrincipiaTractalis.RHConditionalChainClosure

/-! ## Axiom audit — LIVE, not commented out -/

#print axioms PrincipiaTractalis.RHConditionalChainClosure.hp_program_conjecture_is_provable
#print axioms PrincipiaTractalis.RHConditionalChainClosure.hp_front_is_vacuous
#print axioms PrincipiaTractalis.RHConditionalChainClosure.online_oracle_front_is_vacuous
#print axioms PrincipiaTractalis.RHConditionalChainClosure.ledger_hp_theorem_needs_only_the_refuted_front
#print axioms PrincipiaTractalis.RHConditionalChainClosure.mathlib_rh_collapses_strip_surjectivity_to_online
#print axioms PrincipiaTractalis.RHConditionalChainClosure.strip_surjectivity_implies_online_unconditionally
#print axioms PrincipiaTractalis.RHConditionalChainClosure.rh_conditional_chain_closed_from_both_ends
