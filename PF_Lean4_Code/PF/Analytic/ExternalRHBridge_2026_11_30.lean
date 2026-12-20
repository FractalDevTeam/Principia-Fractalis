/-
Copyright (c) 2026 Pablo Cohen. All rights reserved.
Released under Apache 2.0 license.

# The external-RH bridge: `Mathlib.RiemannHypothesis ⟹ PrincipiaTractalis.RiemannHypothesis`

On 2026-11-20 Levent Alpöge released a Lean proof of the Riemann Hypothesis and
of the Dirichlet GRH, and on 2026-11-21 the Lean FRO and the Mathlib Initiative
stated full confidence in the classical-RH proof. **The statement proved is
Mathlib's own `RiemannHypothesis`**, compared against Mathlib's statement by two
independent tools.

This corpus has its own `RiemannHypothesis`, and **it is not the same Prop.**
That is the whole reason this file exists.

## The two statements, side by side

```
Mathlib   ∀ (s) (_ : riemannZeta s = 0) (_ : ¬∃ n, s = -2*(n+1)) (_ : s ≠ 1), s.re = 1/2
PF        ∀ s, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1/2
```

Mathlib's quantifies over the **whole plane** and excludes the trivial zeros by
*naming* them. PF's restricts to the **open critical strip**. So Mathlib's is
**strictly stronger**, the two are classically equivalent only via "no zeros
outside the closed strip" -- which is a theorem, not a definitional unfolding --
and Alpöge's result therefore does **not** discharge PF's RH by `rfl`. It needs
the bridge below, and `pf_rh_unfolds` / `mathlib_rh_unfolds` pin both statements
by `rfl` so the comparison is machine-checked rather than asserted.

## What is proved here

* `mathlib_rh_implies_pf_rh` -- the bridge. A zero strictly inside the strip
  cannot be a trivial zero (those have `re ≤ -2 < 0`) and cannot be the pole
  (`re = 1` is not `< 1`), so Mathlib's two side conditions are discharged from
  the strip bounds alone.
* `mathlib_rh_implies_clay_standard` -- and therefore
  `Clay_RiemannHypothesis_Standard`, which `StandardClayStatements` defines to
  *be* PF's `RiemannHypothesis`, follows too.
* `pf_rh_implies_mathlib_rh_of_noZerosOutsideStrip` -- the **converse is not
  available**, and rather than say so in prose this names the missing input as
  `NoZerosOutsideStrip` and proves the converse *from* it. What is missing is
  exactly one classical theorem, and it is not in this corpus.

## The honest cost, stated as a theorem rather than a caveat

`provable_consequent_is_inert` is the dual of
`ODetImpossibility_2026_11_29`'s `provable_antecedent_is_inert`: if the
*consequent* of an implication is a theorem, the implication carries no
information. Applied here, `hp_program_inert_given_mathlib_rh` shows that given
Mathlib's RH the published Hilbert--Pólya program conjecture --
`PF_T3Sym…_Positive → RiemannHypothesis` -- is **simply true, and says nothing
about the operator**. The same applies to every PF theorem whose conclusion is
PF's RH.

So this file both *gains* and *costs*. It gains: every PF result conditional on
PF's RH is now reducible to an externally verified statement instead of an open
conjecture. It costs: the RH-axis work -- the box march, `rh_below_15_conditional`,
the Hilbert--Pólya operator route -- remains valid mathematics but is **no longer
a contribution to an open problem**. That is said plainly because it is true.

## What this is NOT

**It is not a proof of PF's RH at this pin.** Alpöge's library requires current
Mathlib; this corpus pins `eed770a4` (2025-09-15) and **cannot import it**. So
`_root_.RiemannHypothesis` has no proof term available here, and what this file
delivers is a **reduction**, not a discharge.

**The anchor set of this book is UNCHANGED, and remains one: Poincaré.** The
external settlement is **not Clay-certified** -- publication, two years and
general acceptance are all still required -- which is why the kernel ledger
carries it as `entry_rh_external` with register `.external`, never `.proved`.
Nothing in this file is an anchor, and nothing here is this corpus's result.

No proof gaps, no kernel-bypassing evaluation, no project axioms.
-/
import PF.SpectralBijection
import PF.Referee.StandardClayStatements
import PF.Analytic.HilbertPolyaIdentificationPositive

namespace PrincipiaTractalis.ExternalRHBridge

/-! ## 1. The two Props, pinned by `rfl`

Both are named `RiemannHypothesis`. Inside `namespace PrincipiaTractalis` the
bare name resolves to PF's, so Mathlib's is written `_root_.RiemannHypothesis`
throughout. Getting this wrong would make the bridge a tautology. -/

/-- PF's RH is the critical-strip statement. -/
theorem pf_rh_unfolds :
    PrincipiaTractalis.RiemannHypothesis
      = (∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) :=
  rfl

/-- Mathlib's RH quantifies over the whole plane and names the trivial zeros. -/
theorem mathlib_rh_unfolds :
    _root_.RiemannHypothesis
      = (∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1))
          (_ : s ≠ 1), s.re = 1 / 2) :=
  rfl

/-! ## 2. The bridge -/

/-- **THE BRIDGE.** Mathlib's RH implies PF's.

A zero strictly inside the critical strip discharges both of Mathlib's side
conditions from the strip bounds alone: a trivial zero `-2(n+1)` has real part
`-2(n+1) ≤ -2 < 0`, contradicting `0 < s.re`; and `s = 1` has real part `1`,
contradicting `s.re < 1`. -/
theorem mathlib_rh_implies_pf_rh (h : _root_.RiemannHypothesis) :
    PrincipiaTractalis.RiemannHypothesis := by
  intro s hlo hhi hzero
  refine h s hzero ?_ ?_
  · rintro ⟨n, rfl⟩
    have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [hre] at hlo
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · rintro rfl
    simp at hhi

/-- And therefore the corpus's standard Clay statement, which
`StandardClayStatements` defines to *be* PF's `RiemannHypothesis`. -/
theorem mathlib_rh_implies_clay_standard (h : _root_.RiemannHypothesis) :
    PF.Referee.StandardClayStatements.Clay_RiemannHypothesis_Standard :=
  mathlib_rh_implies_pf_rh h

/-! ## 3. The converse is NOT available — and this is exactly what is missing -/

/-- The one classical input the converse needs: every zeta zero that is neither
trivial nor the pole lies strictly inside the critical strip. **Not proved in
this corpus, and not assumed anywhere outside this section.** -/
def NoZerosOutsideStrip : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → ¬(∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    0 < s.re ∧ s.re < 1

/-- **The converse, from the missing input and not otherwise.** Stating it this
way makes the gap a named Prop rather than a prose caveat: PF's RH gives
Mathlib's exactly when `NoZerosOutsideStrip` is supplied. -/
theorem pf_rh_implies_mathlib_rh_of_noZerosOutsideStrip
    (hout : NoZerosOutsideStrip) (h : PrincipiaTractalis.RiemannHypothesis) :
    _root_.RiemannHypothesis := by
  intro s hzero htriv hone
  obtain ⟨hlo, hhi⟩ := hout s hzero htriv hone
  exact h s hlo hhi hzero

/-! ## 4. The honest cost: a provable consequent makes an implication inert -/

/-- **Dual of `provable_antecedent_is_inert`.** If the *consequent* is a theorem,
the implication carries no information: it is equivalent to `True` for every
antecedent whatsoever. Axiom-free. -/
theorem provable_consequent_is_inert {Q : Prop} (hQ : Q) (A : Prop) :
    (A → Q) ↔ True :=
  ⟨fun _ => trivial, fun _ _ => hQ⟩

/-- **So the published Hilbert--Pólya program conjecture is inert given Mathlib's
RH.** `HilbertPolyaProgramConjecture_Positive` is
`PF_T3Sym…_Positive → RiemannHypothesis`; with the conclusion available the
implication holds for any antecedent and therefore says nothing about the
operator. This is the cost of the bridge, and it is a theorem, not a remark. -/
theorem hp_program_inert_given_mathlib_rh (h : _root_.RiemannHypothesis) :
    PrincipiaTractalis.HilbertPolyaIdentificationPositive.HilbertPolyaProgramConjecture_Positive :=
  fun _ => mathlib_rh_implies_pf_rh h

/-- The inertness in its sharp form: given Mathlib's RH, *every* implication
whose conclusion is PF's RH is equivalent to `True`. -/
theorem every_rh_conditional_is_inert (h : _root_.RiemannHypothesis) (A : Prop) :
    (A → PrincipiaTractalis.RiemannHypothesis) ↔ True :=
  provable_consequent_is_inert (mathlib_rh_implies_pf_rh h) A

/-! ## 5. Capstone -/

/-- **The external-RH bridge, in one statement.**

1. the two `RiemannHypothesis` Props are the ones displayed above, by `rfl`;
2. Mathlib's implies PF's;
3. hence it implies `Clay_RiemannHypothesis_Standard`;
4. the converse holds exactly when `NoZerosOutsideStrip` is supplied, which this
   corpus does not prove;
5. and given Mathlib's RH every PF implication concluding in PF's RH is inert.

**Not a proof of PF's RH at this pin** -- Alpöge's library needs current Mathlib
and cannot be imported here, so `_root_.RiemannHypothesis` has no proof term
available and this is a reduction. **The anchor set remains one, Poincaré**; the
external settlement is not Clay-certified and the ledger register stays
`.external`. -/
theorem external_rh_bridge_established :
    (PrincipiaTractalis.RiemannHypothesis
        = (∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2))
      ∧ (_root_.RiemannHypothesis → PrincipiaTractalis.RiemannHypothesis)
      ∧ (_root_.RiemannHypothesis →
          PF.Referee.StandardClayStatements.Clay_RiemannHypothesis_Standard)
      ∧ (NoZerosOutsideStrip → PrincipiaTractalis.RiemannHypothesis →
          _root_.RiemannHypothesis)
      ∧ (_root_.RiemannHypothesis → ∀ A : Prop,
          (A → PrincipiaTractalis.RiemannHypothesis) ↔ True) :=
  ⟨pf_rh_unfolds, mathlib_rh_implies_pf_rh, mathlib_rh_implies_clay_standard,
   pf_rh_implies_mathlib_rh_of_noZerosOutsideStrip,
   fun h A => every_rh_conditional_is_inert h A⟩

end PrincipiaTractalis.ExternalRHBridge

/-! ## Verification -/
#print axioms PrincipiaTractalis.ExternalRHBridge.pf_rh_unfolds
#print axioms PrincipiaTractalis.ExternalRHBridge.mathlib_rh_unfolds
#print axioms PrincipiaTractalis.ExternalRHBridge.mathlib_rh_implies_pf_rh
#print axioms PrincipiaTractalis.ExternalRHBridge.mathlib_rh_implies_clay_standard
#print axioms PrincipiaTractalis.ExternalRHBridge.pf_rh_implies_mathlib_rh_of_noZerosOutsideStrip
#print axioms PrincipiaTractalis.ExternalRHBridge.provable_consequent_is_inert
#print axioms PrincipiaTractalis.ExternalRHBridge.hp_program_inert_given_mathlib_rh
#print axioms PrincipiaTractalis.ExternalRHBridge.every_rh_conditional_is_inert
#print axioms PrincipiaTractalis.ExternalRHBridge.external_rh_bridge_established
