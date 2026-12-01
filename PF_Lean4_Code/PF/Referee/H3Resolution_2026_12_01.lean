/-
# PF.Referee.H3Resolution_2026_12_01

**Date**: 2026-12-01
**Landing**: countermodel risk **H3**, settled — and settled NEGATIVELY.

## What H3 asks

`codex/UNIFICATION_COUNTERMODEL_LEDGER.md`: *"**H3** — The substrate may be too
weak to express any Clay problem. Nothing in the completion construction
mentions ζ, elliptic curves, Hodge classes or Navier–Stokes. [Test:] exhibit any
nonvacuous"* theorem mentioning both `TimelessFieldCompletion` and a standard
object, whose proof uses a substrate property. Status: *"open-ended"*, and
**unprobed since it was written** — the open-state audit lists it as the one
edge test the program has.

It is also the test that bears on §13's success criterion, because an edge
between the substrate layer and a sector object is exactly what §13 asks for.

## The measurement first

Measured 2026-12-01 across all **10,912** `PF/**/*.lean` sources. **49** files
mention `TimelessFieldCompletion`. **Three** mention both it and any of
`riemannZeta`, `WeierstrassCurve`, `EllipticCurve`, `LSeries`, `NavierStokes`,
`HodgeClass`, `Module.rank`. All three are prose:

* `SubstrateUHFCanonicalTrace.lean` — "zeta and L-factor traces" sits in the
  **module docstring**; the file's actual theorem,
  `substrate_canonical_trace_exists`, is about `Fin 9 → ℂ`, a *commutative*
  nine-dimensional algebra, and mentions no ζ. `TimelessFieldCompletion` occurs
  there only in docstrings, as "the future extension will inherit".
* `Audit/PremiseAudit.lean` — `WeierstrassCurve` appears in a **comment**
  explaining that mathlib structures are noise in that sweep.
* `Referee/BookClaimLedger_2026_11_21.lean` — in `note` **string literals**.

**Not one line in the tree has the substrate and a standard object together.**
So H3's test is unsatisfied as a matter of fact. This file says why it is
unsatisfiable by the two routes available, and names the one route that is not
closed.

## Route one — the logical route is INERT

Every substrate property the corpus has is a **theorem**: `PFSubstrateAntecedents`
(`substrate_antecedents_hold_unconditionally`), non-commutativity
(`substrate_not_commutative`), the empty Gelfand spectrum
(`gelfandSpectrum_eq_empty`). By `ODetImpossibility.provable_antecedent_is_inert`,
a provable antecedent `A` gives `(A → Q) ↔ Q` for **every** `Q` — so an
implication from a substrate fact to a Clay statement is logically equivalent to
the Clay statement alone. The substrate contributes nothing to it. §1 states
this at the actual substrate theorems rather than schematically.

This is O-DET's argument, and H3 is the same obstruction met from the other
side: O-DET asked whether some *consequence* could make the edge informative;
H3 asks whether some *standard object* could. Neither can, for one reason.

## Route two — the multiplicative-evaluation route is EMPTY

A Clay statement's content is numerical: a zero of ζ, a rank, a mass gap. To get
a number out of the substrate the natural move is a character — a multiplicative
ℂ-linear functional. There are **none**:
`no_nonzero_multiplicative_functional` forces any such φ to vanish identically,
and `gelfandSpectrum_eq_empty` records it as `Spec(T_∞) = ∅`. §2 draws the
consequence H3 needs: no multiplicative functional can take any nonzero value
anywhere on the substrate, so no Clay number can be read off it this way.

## What is NOT closed, named precisely

A **linear but not multiplicative** functional — a **trace** — escapes §2, and
the corpus has one (the canonical UHF trace). That is the only route left open
by this file, and it is not a fresh opportunity: **it is exactly where J1 died.**
`entry_pi_obstruction` records that the trace range is `ℤ[1/3]` and the ratio the
α-web needs lies outside it. So the surviving route is the one already measured
and found obstructed on the α-axis.

Together with `informative_edge_requires_unprovable_antecedent`, the design
constraint is explicit: **an informative substrate edge needs a substrate
hypothesis that is NOT provable, and an evaluation that is NOT multiplicative.**
Nothing in the corpus currently has either property.

## Scope, stated narrowly

This settles H3's *edge test*, which is about transmission and evaluation. It is
**not** a theorem that no Clay problem is definable from the substrate — that is
a statement about definability, not provable here, and this file does not claim
it. It also does not diminish the substrate results: `T_infinity_rigidity` is
real and `.proved`. What is established is that those results cannot, by either
available route, be made to say anything about a standard object.

## Kernel status

Zero project axioms; only `propext, Classical.choice, Quot.sound`.
-/

import PF.Referee.ODetImpossibility_2026_11_29
import PF.SubstrateNotCommutative_r217
import PF.SubstrateTheoremContent_r216

namespace PF.Referee.H3Resolution

open PrincipiaTractalis
open PrincipiaTractalis.ODetImpossibility
open PrincipiaTractalis.SubstrateNotCommutative
-- TimelessFieldCompletion is declared in this sub-namespace, and opening the
-- parent does NOT bring it into scope; SubstrateNotCommutative_r217 opens it
-- the same way. PFSubstrateAntecedents lives under PF.Referee, not here.
open PrincipiaTractalis.SubstrateTimelessFieldCompletion
open PrincipiaTractalis.SubstrateTheoremContent
open PF.Referee.PrincipiaFractalisSubstrateTheorem

/-! ## §1 — The logical route: every substrate fact is inert

Instantiated at the actual theorems, not schematically, so a reader can see
which facts are covered. -/

/-- **Non-commutativity is inert.** For every `Q` whatsoever — any Clay
    statement included — assuming the substrate is non-commutative and deriving
    `Q` is logically the same as asserting `Q`. -/
theorem noncommutativity_is_inert (Q : Prop) :
    ((∃ a b : TimelessFieldCompletion, a * b ≠ b * a) → Q) ↔ Q :=
  provable_antecedent_is_inert substrate_not_commutative Q

/-- **The empty Gelfand spectrum is inert**, by the same argument. -/
theorem empty_spectrum_is_inert (Q : Prop) :
    ((GelfandSpectrum = ∅) → Q) ↔ Q :=
  provable_antecedent_is_inert gelfandSpectrum_eq_empty Q

/-- **The substrate antecedents are inert** — already in
    `ODetImpossibility`; re-exported here so the three live substrate facts
    appear together. -/
theorem antecedents_are_inert (Q : Prop) :
    (PFSubstrateAntecedents → Q) ↔ Q :=
  provable_antecedent_is_inert
    substrate_antecedents_hold_unconditionally Q

/-- **★ No substrate fact is ever informative.** `Informative A Q` is
    `¬ ((A → Q) ↔ Q)`; each of the three facts fails it for every `Q`. -/
theorem substrate_facts_are_never_informative (Q : Prop) :
    ¬ Informative (∃ a b : TimelessFieldCompletion, a * b ≠ b * a) Q
    ∧ ¬ Informative (GelfandSpectrum = ∅) Q
    ∧ ¬ Informative
        PFSubstrateAntecedents Q :=
  ⟨fun h => h (noncommutativity_is_inert Q),
   fun h => h (empty_spectrum_is_inert Q),
   fun h => h (antecedents_are_inert Q)⟩

/-! ## §2 — The multiplicative-evaluation route is empty

A Clay statement is about numbers. The natural way to get one out of an algebra
is a character. The substrate has none, so no nonzero value is reachable. -/

/-- **No multiplicative functional on the substrate takes a nonzero value.**

    The direct consequence `no_nonzero_multiplicative_functional` has for H3: a
    character cannot deliver any Clay number, because it cannot deliver any
    nonzero number at all. -/
theorem no_multiplicative_route_to_a_nonzero_value
    (φ : TimelessFieldCompletion → ℂ)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hsmul : ∀ (c : ℂ) (x : TimelessFieldCompletion), φ (c • x) = c * φ x)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (x : TimelessFieldCompletion) {v : ℂ} (hv : v ≠ 0) :
    φ x ≠ v := by
  intro hxv
  have h0 : φ x = 0 := no_nonzero_multiplicative_functional φ hadd hsmul hmul x
  rw [hxv] at h0
  exact hv h0

/-- **And therefore no character exists at all**, which is the same fact in the
    spectrum's language. Cited, not reproved. -/
theorem spectrum_is_empty : GelfandSpectrum = ∅ := gelfandSpectrum_eq_empty

/-! ## §3 — The verdict, and what the payload requires -/

/-- **★★ H3 SETTLED, NEGATIVELY, on both available routes. ★★**

    1. **Logical route inert** — each of the three live substrate facts gives
       `(fact → Q) ↔ Q` for every `Q`, so none is ever `Informative`.
    2. **Multiplicative route empty** — no character takes a nonzero value, and
       the spectrum is literally `∅`.
    3. **The payload** — an informative edge needs an antecedent that is *not*
       provable, which is `informative_edge_requires_unprovable_antecedent`
       applied to the substrate.

    The route this does **not** close is the linear-non-multiplicative one, the
    canonical trace — and that is where J1 was already closed negatively, the
    trace range being `ℤ[1/3]`. So H3 and J1 fail through the same channel.

    Not claimed: that no Clay problem is *definable* from the substrate. That is
    a definability question and is not settled here. -/
theorem h3_settled_negatively :
    (∀ Q : Prop,
      ¬ Informative (∃ a b : TimelessFieldCompletion, a * b ≠ b * a) Q
      ∧ ¬ Informative (GelfandSpectrum = ∅) Q
      ∧ ¬ Informative
          PFSubstrateAntecedents Q)
    ∧ (GelfandSpectrum = ∅)
    ∧ (∀ (φ : TimelessFieldCompletion → ℂ),
        (∀ x y, φ (x + y) = φ x + φ y) →
        (∀ (c : ℂ) (x : TimelessFieldCompletion), φ (c • x) = c * φ x) →
        (∀ x y, φ (x * y) = φ x * φ y) →
        ∀ x, φ x = 0)
    ∧ (∀ A Q : Prop, Informative A Q → ¬ A) :=
  ⟨substrate_facts_are_never_informative,
   gelfandSpectrum_eq_empty,
   fun φ hadd hsmul hmul => no_nonzero_multiplicative_functional φ hadd hsmul hmul,
   fun _ _ h => informative_edge_requires_unprovable_antecedent h⟩

end PF.Referee.H3Resolution

/-! ## Axiom audit — LIVE, not commented out -/

#print axioms PF.Referee.H3Resolution.noncommutativity_is_inert
#print axioms PF.Referee.H3Resolution.empty_spectrum_is_inert
#print axioms PF.Referee.H3Resolution.antecedents_are_inert
#print axioms PF.Referee.H3Resolution.substrate_facts_are_never_informative
#print axioms PF.Referee.H3Resolution.no_multiplicative_route_to_a_nonzero_value
#print axioms PF.Referee.H3Resolution.spectrum_is_empty
#print axioms PF.Referee.H3Resolution.h3_settled_negatively
