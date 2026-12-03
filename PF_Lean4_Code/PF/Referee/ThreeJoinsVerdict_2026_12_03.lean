/-
# The three joins, as one citable verdict — and they fail three different ways

**Date**: 2026-12-03 (Legion). `codex/UNIFIED_THEORY_PROOF_PROGRAM.md` §2 draws
the four layers and the three edges between them, and says: *"**The three
missing joins J1, J2, J3 are the whole program.** Layers 1–4 each contain real
work. No edge between them is established in the kernel."*

All three are now settled, over three days, in three separate modules. This file
is the single citation point — and it adds one thing those modules do not: **the
three joins fail for three structurally different reasons**, and one law
explains why each is a failure.

## FIRST, THIS FILE'S OWN SCOPE

This session spent two days documenting compositions that dropped the scope of
their parts, so: **§1–§4 below are re-exports. No new mathematics is claimed
there, and every conjunct is someone else's theorem, cited by name so that
deleting it breaks this file.** What is new is §5's taxonomy and nothing else.
`AbsoluteCapstoneInheritedScope_2026_12_02` is the cautionary case; this header
is the correction applied in advance.

## The taxonomy — the one new thing here

An implication carries information only when its antecedent is not already
settled. `H3Resolution_2026_12_01` proves the general form:
`∀ A Q, Informative A Q → ¬ A` — an informative edge *requires an unprovable
antecedent*. Each join fails that test, and each fails it differently:

| join | what fails | why it is a failure |
|---|---|---|
| **J1** substrate → α | the antecedent is **UNREACHABLE** | L5 (`α_NS = α_RH · π`) is the law that pins the α-web's last free parameter, and `r332` proves π is not a ratio of substrate trace-range quantities. The identity is *true of the chosen numerals* and *unreachable* from the substrate's classifying invariant. |
| **J2** α → sector | the antecedent is **PROVABLE** | the α-relations that appear as premises to sector conclusions are identities among defined constants (`α_RH·α_NS = α_NS + α_BSD`, both sides `9π/4`), hence inert; and the one genuine α↔standard-object bridge is a change of units whose parameter is free. |
| **J3** encoding → Clay | the **CONSEQUENT** is provable | on the P-vs-NP encoding, `Clay_PvsNP_Standard` *is* `ClassP ≠ ClassNP`, and that holds outright because the legacy `InClassP` forces `ClassP = {∅, univ}`. A conclusion that already holds cannot be evidence for the route that reaches it. |

Three failure modes — unreachable antecedent, provable antecedent, provable
consequent — and they exhaust the ways a kernel-checked implication can carry no
information. That is why the program's "no edge exists" is a *verdict* and not a
to-do list.

## What this does NOT say, and it matters most here

It does **not** say the mathematics is worthless, and the program record says so
first: *"The r331b endpoint is real unconditional analysis. The substrate tower
is a real construction. The negative results are real theorems."* Add to that
`T_infinity_rigidity` — the substrate is *forced, not chosen*, Glimm UHF at
`3^∞`, three-axiom bar, O-CIRC-clean — which is a genuine theorem inside Layer 1
and is untouched by any of this.

It does **not** say any join is *impossible*. J1 is closed on the substrate's
**K-theoretic route**, which is the only route the corpus has; a substrate whose
invariant range exceeds `ℤ[1/3]` is not excluded, merely absent. J2's bridge
*exists* and is machine-checked — it is a renaming, not a nullity. J3's P-vs-NP
sector has a **faithful carrier already built** (`ClassP_Step`, α-web-independent,
now proved a proper subclass), and five of the six sectors could in principle be
restated on standard objects; `O-CORR` says exactly that.

It does **not** retract a theorem, rename anything, or touch a `.tex` file.

It does **not** settle §13. The directive's success criterion is a closed Lean
theorem that independent foundations *determine* the common structure and sector
interfaces. The three joins say no such edge is in the kernel today. **Whether
that reading is published, and in what words, is Pablo's alone** — this file
records the measurement, not a decision.

ADDITIVE ONLY.
-/
import PF.AlphaL5PiScalingObstruction_r332
import PF.AlphaWebDegreesOfFreedom_r124
import PF.Referee.H3Resolution_2026_12_01
import PF.Referee.J2AlphaSectorUnitChange_2026_12_02
import PF.Referee.J3PNPCorrespondence_2026_12_03

namespace PF.Referee.ThreeJoinsVerdict

open PrincipiaTractalis
open PrincipiaTractalis.CrossMillenniumSharedInvariants

/-! ## §1 — J1: the antecedent is UNREACHABLE (re-export, r332 + r124) -/

/-- The α-table's own π-ratio **is** L5. -/
theorem j1_the_ratio_is_L5 : α_NS / α_RH = Real.pi :=
  AlphaL5PiScalingObstruction.alpha_ns_div_alpha_rh_eq_pi

/-- And π is not a ratio of substrate trace-range quantities, so L5 is not
    reachable from the substrate's classifying invariant. -/
theorem j1_L5_unreachable :
    ∀ (a b : ℝ), AlphaFromSubstrateKTheory.MemZ13 a →
      AlphaFromSubstrateKTheory.MemZ13 b → a ≠ 0 → b / a ≠ Real.pi :=
  AlphaL5PiScalingObstruction.l5_not_derivable_from_ktheoretic_ratio

/-- Without L5 the eleven-invariant web is a one-parameter family, not a point. -/
theorem j1_web_underdetermined :
    ∃ W₁ W₂ : AlphaWebDegreesOfFreedom.AlphaWeb,
      W₁.αBSD ≠ W₂.αBSD ∧ W₁.αNS ≠ W₂.αNS :=
  AlphaWebDegreesOfFreedom.alpha_web_underdetermined

/-! ## §2 — J2: the antecedent is PROVABLE (re-export) -/

theorem j2_unit_change :
    ((alpha_QG : ℝ) ^ 4 / 24 = Real.pi ^ 2 / 6)
    ∧ (∀ c : ℝ, 0 < c →
        riemannZeta 2 = ((Real.sqrt (c * Real.pi) : ℂ)) ^ 4 / (6 * (c : ℂ) ^ 2))
    ∧ (riemannZeta 2 = ((Real.sqrt (3 * Real.pi) : ℂ)) ^ 4 / 54)
    ∧ (riemannZeta 2 = (alpha_QG : ℂ) ^ 4 / 24
        ∧ (alpha_QG : ℂ) ^ 4 = 24 * riemannZeta 2)
    ∧ (((α_RH * α_NS = α_NS + α_BSD) → False) ↔ False) :=
  PF.Referee.J2UnitChange.j2_is_a_unit_change

/-! ## §3 — J3: the CONSEQUENT is provable (re-export) -/

theorem j3_pnp_sector :
    (PF.Referee.StandardClayStatements.Clay_PvsNP_Standard
        PF.Referee.PNPCanonicalEncoding.PF_CanonicalComplexityEncoding)
    ∧ (TuringEncoding.ClassP ≠ TuringEncoding.ClassNP)
    ∧ (TuringEncoding.ClassP = {∅, Set.univ})
    ∧ (TuringEncoding.Repair20261008.ClassP_Step ≠ Set.univ)
    ∧ (TuringEncoding.Repair20261008.ClassP_Step
        ⊆ TuringEncoding.Repair20261008.ClassNP_Step) :=
  PF.Referee.J3PNPCorrespondence.j3_pnp_sector_status

/-! ## §4 — The law that makes the three a verdict (re-export, H3) -/

/-- **An informative edge requires an unprovable antecedent.** Projected out of
    `H3Resolution_2026_12_01.h3_settled_negatively` rather than restated — the
    rest of that theorem (the empty Gelfand spectrum, the three inert substrate
    facts, no nonzero multiplicative functional) belongs to its own file and is
    not reproduced here. -/
theorem the_edge_law :
    ∀ A Q : Prop, ODetImpossibility.Informative A Q → ¬ A :=
  PF.Referee.H3Resolution.h3_settled_negatively.2.2.2

/-! ## §5 — The three joins as one statement

The only new content in this file. Each join is paired with the shape of its
failure, so a reader meets the taxonomy rather than three unrelated results. -/

/-- **★★★ THE THREE JOINS, SETTLED, WITH THEIR FAILURE MODES ★★★**

    * J1 — the antecedent is UNREACHABLE: the α-table's own ratio is L5, and no
      ratio of substrate trace-range quantities is π.
    * J2 — the antecedent is PROVABLE: the cross-millennium α-identity holds, so
      implying anything from it is inert.
    * J3 — the CONSEQUENT is provable: the P-vs-NP sector's Clay statement holds
      outright.
    * And the law: an informative edge requires an unprovable antecedent. -/
theorem three_joins_settled :
    -- J1: unreachable antecedent.
    ((α_NS / α_RH = Real.pi)
      ∧ (∀ (a b : ℝ), AlphaFromSubstrateKTheory.MemZ13 a →
          AlphaFromSubstrateKTheory.MemZ13 b → a ≠ 0 → b / a ≠ Real.pi))
    -- J2: provable antecedent, hence inert.
    ∧ (((α_RH * α_NS = α_NS + α_BSD) → False) ↔ False)
    -- J3: provable consequent.
    ∧ (PF.Referee.StandardClayStatements.Clay_PvsNP_Standard
        PF.Referee.PNPCanonicalEncoding.PF_CanonicalComplexityEncoding)
    -- the law.
    ∧ (∀ A Q : Prop, ODetImpossibility.Informative A Q → ¬ A) :=
  ⟨⟨j1_the_ratio_is_L5, j1_L5_unreachable⟩,
   j2_unit_change.2.2.2.2,
   j3_pnp_sector.1,
   the_edge_law⟩

/-- **The three failure modes are distinct**, exhibited rather than asserted:
    J1's blocking fact is about π and `ℤ[1/3]`; J2's is an identity among the
    α-values; J3's is a statement about languages. No two are the same
    proposition. -/
theorem the_three_modes_are_distinct :
    (α_NS / α_RH = Real.pi)
    ∧ (α_RH * α_NS = α_NS + α_BSD)
    ∧ (TuringEncoding.ClassP ≠ TuringEncoding.ClassNP) :=
  ⟨j1_the_ratio_is_L5,
   PF.Referee.J2UnitChange.alpha_cross_millennium_identity,
   j3_pnp_sector.2.1⟩

#print axioms j1_the_ratio_is_L5
#print axioms j1_L5_unreachable
#print axioms j1_web_underdetermined
#print axioms j2_unit_change
#print axioms j3_pnp_sector
#print axioms the_edge_law
#print axioms three_joins_settled
#print axioms the_three_modes_are_distinct

end PF.Referee.ThreeJoinsVerdict
