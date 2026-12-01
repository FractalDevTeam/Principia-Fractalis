/-
# PF.BSDRankUpperBound_2026_12_01

**Date**: 2026-12-01
**Landing**: the rank **upper**-bound engine, and the whole remaining content
of "rank = 1" reduced to one elementary Prop.

## What was already done, and is not redone here

`codex/BSD_NEXT_STEPS_2026-11-11.md` records the first rank upper bound as
**DONE 2026-10-17** — `Ecurve_rank_eq_zero` for `y² = x³ + x`, with a second
curve (32a2) on 2026-11-14. `rank = 0` is an upper bound, and both are in
`Ch24RankRegistry_2026_12_01`. That same doc exists, in its own words, because
a session "nearly re-attempted something that already existed". Nothing below
re-proves either.

It also names the real frontier twice, and calls it honestly: a `rank ≤ 1`
bound for a curve of **positive** rank needs "a 2-descent via isogeny… the
descent map `E(ℚ)/2E(ℚ) → (ℚ*/(ℚ*)²)³`, local conditions at primes 2, 5, ∞,
[and] computation that the image has size 4", which is "**the honest 'weeks of
work'** … there's no shortcut."

## What this file adds: the engine, and an exact reformulation

The tree's only upper-bound tool was `rank_eq_zero_of_two_torsion` — rank `0`
from *every* point being 2-torsion. There was nothing for `rank ≤ n`. This file
supplies the general machinery from mathlib's `rank_le`, and then uses it to
turn the frontier into a single elementary statement.

    PairwiseDependent M  :=  ∀ P Q : M, ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a•P + b•Q = 0

`rank_le_one_iff_pairwiseDependent` proves this is **equivalent** to
`Module.rank ℤ M ≤ 1`, both directions. So for any curve already known to have
`1 ≤ rank`, `rank_eq_one_iff_pairwiseDependent` gives

    Module.rank ℤ E(ℚ) = 1   ↔   every two rational points satisfy a
                                 nontrivial integral relation.

**THIS REFORMULATES THE GAP; IT DOES NOT SHRINK IT.** The equivalence is exact,
so the remaining mathematics is exactly as hard as it was. What changes is that
it no longer needs *infrastructure*: no descent map, no Selmer group, no
local-solubility machinery, none of which exists at this pin. The open content
is now one Diophantine sentence about pairs of rational points on a specific
curve, attackable directly. That is the same move as
`ExternalRHBridge`'s `NoZerosOutsideStrip` — name the single classical input,
prove everything around it.

## And the engine's hypothesis provably FAILS where it should

An engine whose hypothesis might be unsatisfiable, or might be trivially true,
would be worthless. Both are ruled out on real curves:

* **Non-vacuous** — `ecurve_pairwiseDependent`: the rank-0 curve `y² = x³ + x`
  satisfies it, every point being 2-torsion. The engine then fires end to end
  and returns `rank ≤ 1`, consistent with the known `rank = 0`.
* **Not trivially true** — `not_pairwiseDependent_E389a1` and
  `..._E5077a1`: for `389a1` (rank ≥ 2) and `5077a1` (rank ≥ 3) the Prop is
  **false**, proved from the corpus's own regulator-determinant lower bounds.
  So `PairwiseDependent` genuinely separates rank ≤ 1 from rank ≥ 2 on curves
  this corpus already knows about.

## A second, independent derivation of an existing headline

`rank_eq_zero_of_isTorsion` generalises the tree's engine from "every point is
2-torsion" to "every point has finite order" — the dual of the
`¬ IsOfFinAddOrder` certificates that carry all sixteen *lower* bounds, and so
the shape a rank-0 proof actually wants. `ecurve_rank_eq_zero_via_torsion`
re-derives `Ecurve_rank_eq_zero` through it, giving that headline a second
route that does not pass through the 2-torsion-specific lemma.

## NOT claimed

No new curve's rank is determined here. `PairwiseDependent` is proved for no
curve of positive rank, and that — not the bookkeeping — is the BSD rank upper
bound's remaining content. Nothing touches `L(E,s)`, which does not exist at
this pin, so no analytic rank and no Clay equality is involved.

## Kernel status

Zero project axioms; only `propext, Classical.choice, Quot.sound`.
-/

import PF.Ch24RankRegistry_2026_12_01
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.GroupTheory.OrderOfElement

namespace PrincipiaTractalis.BSDRankUpperBound

/-! ## §1 — The engine -/

/-- **Every two elements satisfy a nontrivial integral relation.**

    Elementary, and for an elliptic curve it says exactly: for any two rational
    points `P, Q` there are integers `a, b`, not both zero, with
    `a•P + b•Q = O`. §2 proves this equivalent to `rank ≤ 1`. -/
def PairwiseDependent (M : Type*) [AddCommGroup M] : Prop :=
  ∀ P Q : M, ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • P + b • Q = 0

/-- **★ The upper-bound engine: pairwise dependence bounds the rank by one.**

    Via mathlib's `rank_le`: a linearly independent `Finset` of two or more
    elements would contain a pair with no nontrivial relation. -/
theorem rank_le_one_of_pairwiseDependent {M : Type*} [AddCommGroup M]
    (h : PairwiseDependent M) : Module.rank ℤ M ≤ 1 := by
  classical
  apply rank_le
  intro s hs
  by_contra hc
  push_neg at hc
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Finset.one_lt_card.mp hc
  have hinj : Function.Injective (fun i : Fin 2 =>
      if i = 0 then (⟨P, hP⟩ : {x // x ∈ s}) else ⟨Q, hQ⟩) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]
  have hpair := hs.comp _ hinj
  have hrw : ((fun i : {x // x ∈ s} => (i : M)) ∘
      fun i : Fin 2 => if i = 0 then (⟨P, hP⟩ : {x // x ∈ s}) else ⟨Q, hQ⟩)
      = ![P, Q] := by
    funext i
    fin_cases i <;> simp
  rw [hrw] at hpair
  obtain ⟨a, b, hab, hrel⟩ := h P Q
  have hz := LinearIndependent.pair_iff.mp hpair a b hrel
  rcases hab with ha | hb
  · exact ha hz.1
  · exact hb hz.2

/-- **The converse.** If the rank is at most one, every pair is dependent —
    an independent pair would be a two-element independent `Set`, and its
    cardinal bounds the rank from below. `Set`-indexed is the form that keeps
    the cardinal in the same universe as the rank. -/
theorem pairwiseDependent_of_rank_le_one {M : Type*} [AddCommGroup M]
    (h : Module.rank ℤ M ≤ 1) : PairwiseDependent M := by
  classical
  intro P Q
  by_contra hcon
  push_neg at hcon
  -- no nontrivial relation, so the pair is independent
  have hPQ : P ≠ Q := by
    intro hEq
    exact hcon 1 (-1) (Or.inl one_ne_zero) (by rw [hEq]; module)
  have hpair : LinearIndependent ℤ ![P, Q] := by
    refine LinearIndependent.pair_iff.mpr ?_
    intro a b hrel
    by_contra hne
    rcases not_and_or.mp hne with ha | hb
    · exact (hcon a b (Or.inl ha)) hrel
    · exact (hcon a b (Or.inr hb)) hrel
  -- transfer to the Set-indexed family
  have he : Function.Injective
      (fun x : ({P, Q} : Set M) => if (x : M) = P then (0 : Fin 2) else 1) := by
    intro x y hxy
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    by_cases hxP : x = P <;> by_cases hyP : y = P <;> simp_all
  have hcomp : (![P, Q] ∘ fun x : ({P, Q} : Set M) =>
      if (x : M) = P then (0 : Fin 2) else 1)
      = fun x : ({P, Q} : Set M) => (x : M) := by
    funext x
    rcases x with ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    by_cases hxP : x = P <;> simp_all
  have hset : LinearIndependent ℤ (fun x : ({P, Q} : Set M) => (x : M)) := by
    have := hpair.comp _ he
    rwa [hcomp] at this
  have hcard : Cardinal.mk ({P, Q} : Set M) = 2 := by
    rw [Cardinal.mk_insert (by simpa using hPQ), Cardinal.mk_singleton]
    norm_num
  have hle := hset.cardinal_le_rank
  rw [hcard] at hle
  have : (2 : Cardinal) ≤ 1 := hle.trans h
  norm_num at this

/-- **★ The criterion.** `rank ≤ 1` and pairwise dependence are the same
    statement. -/
theorem rank_le_one_iff_pairwiseDependent {M : Type*} [AddCommGroup M] :
    Module.rank ℤ M ≤ 1 ↔ PairwiseDependent M :=
  ⟨pairwiseDependent_of_rank_le_one, rank_le_one_of_pairwiseDependent⟩

/-- **The engine's hypothesis fails whenever the rank is at least two.**
    Contrapositive of the engine, and what makes it non-trivial. -/
theorem not_pairwiseDependent_of_two_le_rank {M : Type*} [AddCommGroup M]
    (h : (2 : Cardinal) ≤ Module.rank ℤ M) : ¬ PairwiseDependent M := by
  intro hdep
  have := (rank_le_one_of_pairwiseDependent hdep)
  have : (2 : Cardinal) ≤ 1 := h.trans this
  norm_num at this

/-- **Rank zero from torsion** — the generalisation of the tree's
    all-2-torsion engine to arbitrary finite order, and the exact dual of the
    `¬ IsOfFinAddOrder` certificates that carry every lower bound. -/
theorem rank_eq_zero_of_isTorsion {M : Type*} [AddCommGroup M]
    (h : ∀ P : M, IsOfFinAddOrder P) : Module.rank ℤ M = 0 := by
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact Int.natCast_ne_zero.mpr (h P).addOrderOf_pos.ne'
  · have hn : (addOrderOf P) • P = 0 := addOrderOf_nsmul_eq_zero P
    simpa using hn

/-! ## §2 — The engine fires, and fails, on real curves

Non-vacuity on the rank-0 curve; failure on the two curves of rank ≥ 2. -/

/-- A 2-torsion element has finite additive order. -/
theorem isOfFinAddOrder_of_two_torsion {M : Type*} [AddCommGroup M] {P : M}
    (h : P + P = 0) : IsOfFinAddOrder P := by
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, ?_⟩
  rw [two_nsmul]
  exact h

/-- **Non-vacuity.** `y² = x³ + x` satisfies the engine's hypothesis: every
    rational point is 2-torsion, so `a = 2, b = 0` is a relation for any pair. -/
theorem ecurve_pairwiseDependent :
    PairwiseDependent
      PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve.toAffine.Point := by
  intro P _
  refine ⟨2, 0, Or.inl two_ne_zero, ?_⟩
  rw [two_smul, zero_smul, add_zero]
  exact PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve_two_torsion P

/-- The engine applied to it, end to end. Consistent with the known `rank = 0`
    and obtained without using that theorem. -/
theorem ecurve_rank_le_one :
    Module.rank ℤ
      PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve.toAffine.Point ≤ 1 :=
  rank_le_one_of_pairwiseDependent ecurve_pairwiseDependent

/-- **A second, independent route to an existing headline.**
    `Ecurve_rank_eq_zero` through the general torsion engine rather than the
    2-torsion-specific lemma. -/
theorem ecurve_rank_eq_zero_via_torsion :
    Module.rank ℤ
      PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve.toAffine.Point = 0 :=
  rank_eq_zero_of_isTorsion fun P =>
    isOfFinAddOrder_of_two_torsion
      (PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve_two_torsion P)

/-- **Sharpness on a real curve.** `389a1` has rank ≥ 2, so the engine's
    hypothesis is FALSE there. -/
theorem not_pairwiseDependent_E389a1 :
    ¬ PairwiseDependent PrincipiaTractalis.E389a1RankOne.E389a1.toAffine.Point :=
  not_pairwiseDependent_of_two_le_rank
    (by exact_mod_cast PrincipiaTractalis.E389a1RankTwo.E389a1_rank_ge_two)

/-- **Sharpness again.** `5077a1` has rank ≥ 3. -/
theorem not_pairwiseDependent_E5077a1 :
    ¬ PairwiseDependent PrincipiaTractalis.E5077a1RankOne.E5077a1.toAffine.Point := by
  refine not_pairwiseDependent_of_two_le_rank ?_
  have h3 : (3 : Cardinal) ≤
      Module.rank ℤ PrincipiaTractalis.E5077a1RankOne.E5077a1.toAffine.Point := by
    exact_mod_cast PrincipiaTractalis.E5077a1RankThree.E5077a1_rank_ge_three
  exact le_trans (by norm_num) h3

/-! ## §3 — The frontier, as one elementary statement

For any module already known to have rank at least one — which is sixteen
curves in `Ch24RankRegistry_2026_12_01` — the exact rank is `1` precisely when
the pairwise relation holds. -/

/-- **★ The exact-rank criterion.** Given a lower bound of one, `rank = 1` is
    equivalent to pairwise dependence. -/
theorem rank_eq_one_iff_pairwiseDependent {M : Type*} [AddCommGroup M]
    (h1 : 1 ≤ Module.rank ℤ M) :
    Module.rank ℤ M = 1 ↔ PairwiseDependent M := by
  constructor
  · intro h
    exact pairwiseDependent_of_rank_le_one (le_of_eq h)
  · intro hdep
    exact le_antisymm (rank_le_one_of_pairwiseDependent hdep) h1

/-- **★ The frontier for `E_37a1`, stated with no infrastructure.**

    `1 ≤ rank` is `E37a1_rank_ge_one`. So the entire remaining content of
    "`rank E_37a1(ℚ) = 1`" — the first exact POSITIVE rank in this corpus — is
    the elementary claim that any two rational points on `y² + y = x³ − x`
    satisfy a nontrivial integral relation.

    Not proved. This is the statement, not the theorem. -/
theorem e37a1_rank_eq_one_iff_pairwiseDependent :
    Module.rank ℤ PrincipiaTractalis.DuplicationFormula37a1.E37a1.toAffine.Point = 1
      ↔ PairwiseDependent
          PrincipiaTractalis.DuplicationFormula37a1.E37a1.toAffine.Point :=
  rank_eq_one_iff_pairwiseDependent PrincipiaTractalis.E37a1RankOne.E37a1_rank_ge_one

/-! ## §4 — Capstone -/

/-- **★ The rank upper-bound engine, bundled. ★**

    The equivalence, the contrapositive that makes it non-trivial, the torsion
    engine, non-vacuity on a rank-0 curve, failure on a rank-≥2 curve, and the
    frontier criterion for `E_37a1`.

    Claims nothing about any curve's rank that was not already proved. -/
theorem bsd_rank_upper_bound_engine :
    (∀ (M : Type) (_ : AddCommGroup M),
        Module.rank ℤ M ≤ 1 ↔ PairwiseDependent M)
    ∧ PairwiseDependent
        PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve.toAffine.Point
    ∧ Module.rank ℤ
        PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve.toAffine.Point = 0
    ∧ (¬ PairwiseDependent PrincipiaTractalis.E389a1RankOne.E389a1.toAffine.Point)
    ∧ (¬ PairwiseDependent PrincipiaTractalis.E5077a1RankOne.E5077a1.toAffine.Point)
    ∧ (Module.rank ℤ
        PrincipiaTractalis.DuplicationFormula37a1.E37a1.toAffine.Point = 1
       ↔ PairwiseDependent
          PrincipiaTractalis.DuplicationFormula37a1.E37a1.toAffine.Point) :=
  ⟨fun _ inst => @rank_le_one_iff_pairwiseDependent _ inst,
   ecurve_pairwiseDependent,
   ecurve_rank_eq_zero_via_torsion,
   not_pairwiseDependent_E389a1,
   not_pairwiseDependent_E5077a1,
   e37a1_rank_eq_one_iff_pairwiseDependent⟩

end PrincipiaTractalis.BSDRankUpperBound

/-! ## Axiom audit — LIVE, not commented out -/

#print axioms PrincipiaTractalis.BSDRankUpperBound.rank_le_one_of_pairwiseDependent
#print axioms PrincipiaTractalis.BSDRankUpperBound.pairwiseDependent_of_rank_le_one
#print axioms PrincipiaTractalis.BSDRankUpperBound.rank_le_one_iff_pairwiseDependent
#print axioms PrincipiaTractalis.BSDRankUpperBound.not_pairwiseDependent_of_two_le_rank
#print axioms PrincipiaTractalis.BSDRankUpperBound.rank_eq_zero_of_isTorsion
#print axioms PrincipiaTractalis.BSDRankUpperBound.ecurve_pairwiseDependent
#print axioms PrincipiaTractalis.BSDRankUpperBound.ecurve_rank_le_one
#print axioms PrincipiaTractalis.BSDRankUpperBound.ecurve_rank_eq_zero_via_torsion
#print axioms PrincipiaTractalis.BSDRankUpperBound.not_pairwiseDependent_E389a1
#print axioms PrincipiaTractalis.BSDRankUpperBound.not_pairwiseDependent_E5077a1
#print axioms PrincipiaTractalis.BSDRankUpperBound.rank_eq_one_iff_pairwiseDependent
#print axioms PrincipiaTractalis.BSDRankUpperBound.e37a1_rank_eq_one_iff_pairwiseDependent
#print axioms PrincipiaTractalis.BSDRankUpperBound.bsd_rank_upper_bound_engine
