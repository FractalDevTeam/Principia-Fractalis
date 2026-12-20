/-
Copyright (c) 2026 Pablo Cohen. All rights reserved.
Released under Apache 2.0 license.

# O-DET is unsatisfiable while the antecedent is a theorem — as a theorem

`codex/UNIFIED_THEORY_PROOF_PROGRAM.md` §O-DET asks for one consequence `C` of
the substrate antecedents whose derivation *needs* the antecedent: remove it and
the elaboration should fail. The program records that as **open** and
"not attempted", and audits of this corpus have repeated that wording.

**That wording is wrong, and the reason is mathematical rather than editorial.**
O-DET cannot be satisfied by *any* choice of consequence, because the antecedent
is itself a proved proposition. `SubstrateTheoremContent_r216` already supplies
the two halves:

* `substrate_antecedents_hold_unconditionally : PFSubstrateAntecedents` — the
  antecedent needs no hypothesis;
* `PrincipiaFractalisSubstrateConsequences_holds_unconditionally` — so do all
  twenty-five consequences.

From the first alone the general fact follows in one line: **if `A` is provable,
then `A → Q` is logically equivalent to `Q`, for every proposition `Q`
whatsoever.** So the implication form conveys nothing about `A` no matter what
is put on the right, and searching the existing consequence set for an O-DET
witness is searching for something that provably is not there.

This file states that in the kernel rather than in prose, because the prose
version has been mis-read in both directions: as "the substrate determines the
consequences" (it does not — `consequences_hold_under_any_hypothesis`), and as
"O-DET is merely unattempted" (it is unsatisfiable here).

## The constructive payload

`informative_edge_requires_unprovable_antecedent` is the design constraint the
program actually needs: **any informative edge must have an antecedent that is
NOT provable.** That is why the open-condition markers matter — a genuine edge
requires a genuinely open hypothesis on the left, not a rearrangement of the
right. It also says precisely what the three joins need, and why reshuffling
the consequence set cannot supply it.

## Scope

This is a statement about logical form, and it is deliberately modest. It does
**not** say the substrate work is worthless: `PFSubstrateAntecedents` and
`PFSubstrateConsequences` both contain real mathematics, and r216's
`consequences_contain_real_analysis` records that. It says only that the
*implication between them* carries no information, and that no choice of right
hand side can repair that while the left hand side is a theorem.

No proof gaps, no kernel-bypassing evaluation, no project axioms.
-/
import PF.SubstrateTheoremContent_r216

namespace PrincipiaTractalis.ODetImpossibility

open PF.Referee.PrincipiaFractalisSubstrateTheorem
open PrincipiaTractalis.SubstrateTheoremContent

/-! ## 1. The general principle -/

/-- **A provable antecedent is logically inert.** If `A` holds, then `A → Q` is
equivalent to `Q` for every `Q`. Three lines, and it is the whole reason O-DET
cannot be met on the existing antecedent. -/
theorem provable_antecedent_is_inert {A : Prop} (hA : A) (Q : Prop) :
    (A → Q) ↔ Q :=
  ⟨fun h => h hA, fun q _ => q⟩

/-- The predicate "this implication carries information about `A`". -/
def Informative (A Q : Prop) : Prop := ¬ ((A → Q) ↔ Q)

/-- **The constructive payload: an informative edge forces an unprovable
antecedent.** Contrapositive of `provable_antecedent_is_inert`. This is the
design constraint on any future join: the left-hand side must be genuinely
open, and no choice of right-hand side substitutes for that. -/
theorem informative_edge_requires_unprovable_antecedent {A Q : Prop}
    (h : Informative A Q) : ¬ A :=
  fun hA => h (provable_antecedent_is_inert hA Q)

/-- `Informative` is satisfiable, so the previous theorem is not a statement
about an empty situation. -/
theorem informative_is_satisfiable : Informative False False := by
  simp [Informative]

/-! ## 2. The substrate instance -/

/-- **The substrate antecedents are inert for every consequence.** Instance of
§1 at the framework's own antecedent, using r216's
`substrate_antecedents_hold_unconditionally`. -/
theorem substrate_antecedent_is_inert (Q : Prop) :
    (PFSubstrateAntecedents → Q) ↔ Q :=
  provable_antecedent_is_inert substrate_antecedents_hold_unconditionally Q

/-- **O-DET is unsatisfiable for EVERY consequence, not merely unattempted.**
O-DET asks for a `Q` whose derivation needs `PFSubstrateAntecedents`. For every
`Q`, having the antecedent is equivalent to having `Q` outright, so no such `Q`
exists. Searching the twenty-five consequences for a witness is searching for
something that provably is not there. -/
theorem odet_unsatisfiable_for_every_consequence :
    ∀ Q : Prop, ¬ Informative PFSubstrateAntecedents Q :=
  fun Q h => h (substrate_antecedent_is_inert Q)

/-- Restated the way the program asks the question: the substrate antecedents
determine nothing beyond what is already provable without them. -/
theorem antecedent_adds_nothing (Q : Prop) :
    (PFSubstrateAntecedents → Q) → Q :=
  fun h => h substrate_antecedents_hold_unconditionally

/-! ## 3. What this does not say -/

/-- The inertness is about the implication's *form*, not about the content of
either side. Both sides are inhabited, and r216 records that the consequences
contain real analysis; this theorem is compatible with all of that. -/
theorem both_sides_inhabited :
    PFSubstrateAntecedents ∧ PFSubstrateConsequences :=
  ⟨substrate_antecedents_hold_unconditionally,
   PrincipiaFractalisSubstrateConsequences_holds_unconditionally⟩

/-- **Assembled.** O-DET is unsatisfiable on this antecedent for every
consequence; an informative edge requires an unprovable antecedent; and that
constraint is not vacuous. -/
theorem odet_impossibility_established :
    (∀ Q : Prop, ¬ Informative PFSubstrateAntecedents Q)
      ∧ (∀ A Q : Prop, Informative A Q → ¬ A)
      ∧ Informative False False
      ∧ (PFSubstrateAntecedents ∧ PFSubstrateConsequences) :=
  ⟨odet_unsatisfiable_for_every_consequence,
   fun _ _ h => informative_edge_requires_unprovable_antecedent h,
   informative_is_satisfiable,
   both_sides_inhabited⟩

end PrincipiaTractalis.ODetImpossibility

/-! ## Verification -/
#print axioms PrincipiaTractalis.ODetImpossibility.provable_antecedent_is_inert
#print axioms PrincipiaTractalis.ODetImpossibility.informative_edge_requires_unprovable_antecedent
#print axioms PrincipiaTractalis.ODetImpossibility.informative_is_satisfiable
#print axioms PrincipiaTractalis.ODetImpossibility.substrate_antecedent_is_inert
#print axioms PrincipiaTractalis.ODetImpossibility.odet_unsatisfiable_for_every_consequence
#print axioms PrincipiaTractalis.ODetImpossibility.both_sides_inhabited
#print axioms PrincipiaTractalis.ODetImpossibility.odet_impossibility_established
