/-
Copyright (c) 2026 Pablo Cohen. All rights reserved.
Released under Apache 2.0 license.

# Requirement (4), the limit: OBSTRUCTED -- and the four-item order is complete

`appendix_grothendieck.tex` sets out four requirements for
Theorem `thm:timeless_topos`, in order: define `C_FRO` as a category; verify the
Grothendieck-topology axioms for `J_fractal`; prove `A_k ≅ Sh(C_k, J_k)` at a
single finite level; and only then address the limit. The first three are
settled. This file settles the fourth, and it settles it with theorems the
corpus already had.

## The limit obstruction needs nothing new about the substrate

`T_infinity` is a real object here: `TimelessFieldCompletion`, the completion
`T_infinity_rigidity` lands in. And two facts about it were proved in
`PF/SubstrateNotCommutative_r217.lean` back at stage r217, both kernel-clean:

* `substrate_not_commutative` -- `∃ a b, a * b ≠ b * a`;
* `gelfandSpectrum_eq_empty` -- **`Spec(T_infinity) = ∅`**, unconditional. There
  is no nonzero multiplicative `ℂ`-linear functional on the substrate at all
  (`no_nonzero_multiplicative_functional`).

Neither is reproved here. They are cited and used, which is the point: the limit
obstruction was already in the corpus, sitting one file away from the appendix
that needed it.

## Two routes, and the second is the sharp one

**Commutativity.** `no_commutative_algEquiv_substrate`: no commutative
`ℂ`-algebra whatsoever is isomorphic to `TimelessFieldCompletion`. The site's
function algebra is commutative, so it is excluded.

**Pointlessness, and this is the real obstruction.**
`no_algEquiv_substrate`: the level-`m` site's function algebra has a character
for *every leaf* -- evaluation at that leaf is a nonzero multiplicative
functional -- while the substrate has **none**. A function algebra on a nonempty
set always has points; `T_infinity` has an empty character space. So no site can
be the Gelfand dual of the substrate, for a reason that has nothing to do with
dimensions, sizes, or how the topology is chosen.

## The contrast with requirement (3) is sharp, and it is informative

Requirement (3)'s obstruction needed `1 ≤ k`: at `k = 0` the level-0 site has one
leaf, `A_0 = M_1(ℂ) = ℂ`, and the claim is *true*. Requirement (4)'s obstruction
holds at **every** `m`, `m = 0` included -- because `ℂ` is a function algebra on
a point, while `T_infinity` is not a function algebra on anything. The finite
levels fail by a measurement (`3^k` against `9^k`); the limit fails by having no
points to measure.

## What the four-item order now says

1. **done** -- `C_FRO` is the poset of ternary words, forced by the UHF tower.
2. **done** -- `fractalJ` discharges the three axioms and *is* `J_fractal`
   (`fractalJ_eq_JFractal`), and the presheaf of coherent weights is a sheaf on
   it (`isSheaf_fractalJ`).
3. **obstructed** -- the site is the Gelfand dual of the diagonal MASA of `A_k`,
   not of `A_k`; the off-diagonal `9^k - 3^k` dimensions are absent.
4. **obstructed** -- the substrate has no characters, so it is not the function
   algebra of any site.

So `Theorem thm:timeless_topos` is not merely unproved: the route its own proof
sketch proposes is closed at both of its remaining steps, and closed
structurally rather than for want of effort. The theorem stays ASSERTED; what
this file removes is the possibility of reaching it this way.

**It does not refute the theorem.** `T_infinity ≃ Sh(C_FRO, J_fractal)` is a
claim about an equivalence of categories, and nothing here constructs or refutes
one; what is refuted is every comparison that goes through functions on points,
which is the only comparison the sketch offers and the only one under which the
two sides are comparable at all.

No proof gaps, no kernel-bypassing evaluation, no project axioms.
-/
import PF.Grothendieck.FractalLevelAlgebra_2026_11_30
import PF.SubstrateNotCommutative_r217

namespace PrincipiaTractalis.FractalSite

open CategoryTheory
open PrincipiaTractalis.SubstrateNotCommutative
open PrincipiaTractalis.SubstrateTimelessFieldCompletion

namespace TWord

/-! ## 1. Route one: commutativity -/

/-- **No commutative `ℂ`-algebra is the substrate.** Transport commutativity
across the isomorphism and contradict r217's `substrate_not_commutative`. Stated
for an arbitrary commutative algebra because the site's function algebra is only
one instance of it. -/
theorem no_commutative_algEquiv_substrate (C : Type) [CommRing C] [Algebra ℂ C] :
    IsEmpty (C ≃ₐ[ℂ] TimelessFieldCompletion) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, b, hab⟩ := substrate_not_commutative
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  exact hab (by rw [← map_mul, ← map_mul, mul_comm x y])

/-! ## 2. Route two: the site has points, the substrate has none -/

/-- Every level has at least one leaf, so the level-`m` function algebra has at
least one character. -/
instance nonempty_leaf (m : ℕ) : Nonempty (Leaf m) :=
  ⟨⟨List.replicate m 0, by simp⟩⟩

/-- **Evaluation at a leaf is a character.** Each conjunct is `rfl`: the algebra
operations on `LeafFun` are pointwise. -/
theorem leafFun_has_character (m : ℕ) (l : Leaf m) :
    (∀ f g : LeafFun m, (f + g) l = f l + g l)
      ∧ (∀ (c : ℂ) (f : LeafFun m), (c • f) l = c * f l)
      ∧ (∀ f g : LeafFun m, (f * g) l = f l * g l)
      ∧ (1 : LeafFun m) l = 1 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

/-- **The substrate is not the function algebra of any level of the site.**

Evaluation at a leaf, transported across an isomorphism, would be a nonzero
multiplicative `ℂ`-linear functional on `TimelessFieldCompletion`. By r217 there
are none -- `Spec(T_infinity) = ∅`. Note the hypothesis-free `m`: unlike the
finite-level obstruction, this holds at `m = 0` too. -/
theorem no_algEquiv_substrate (m : ℕ) :
    IsEmpty (LeafFun m ≃ₐ[ℂ] TimelessFieldCompletion) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨l⟩ := nonempty_leaf m
  -- the three properties, stated beta-reduced so the rewrites can fire
  have hadd : ∀ x y : TimelessFieldCompletion,
      (e.symm (x + y)) l = (e.symm x) l + (e.symm y) l := by
    intro x y; simp [map_add]
  have hsmul : ∀ (c : ℂ) (x : TimelessFieldCompletion),
      (e.symm (c • x)) l = c * (e.symm x) l := by
    intro c x; simp [map_smul]
  have hmul : ∀ x y : TimelessFieldCompletion,
      (e.symm (x * y)) l = (e.symm x) l * (e.symm y) l := by
    intro x y; simp [map_mul]
  have hzero := no_nonzero_multiplicative_functional
    (fun t => (e.symm t) l) hadd hsmul hmul
  have h0 : (e.symm (e 1) : LeafFun m) l = 0 := hzero (e 1)
  have h1 : (e.symm (e 1) : LeafFun m) l = 1 := by simp
  exact zero_ne_one (h0.symm.trans h1)

/-! ## 3. The four-item order, complete -/

/-- **The appendix's four-item work order, all four settled.**

Conjunct by conjunct: (1) the subdivision cover of the root generates a
`fractalJ`-covering sieve, so the site exists and is non-vacuous; (2) `fractalJ`
*is* `J_fractal` as the appendix specifies it; (2') the presheaf of coherent
weights is a sheaf on it, with no hypotheses; (3) at a finite level `k ≥ 1` the
site's function algebra is not `A_k`; (4) at *every* level the site's function
algebra is not the substrate.

The two positive items are about the site, which is forced by the UHF tower. The
two negative items are both the same obstruction seen twice: a site over a poset
carries commutative, pointed data, and the substrate is neither commutative nor
pointed. -/
theorem four_item_order_settled (k : ℕ) (hk : 1 ≤ k) :
    Sieve.generate (subdivision (TWord.mk [])) ∈ fractalJ.sieves (TWord.mk [])
      ∧ fractalJ = JFractal
      ∧ Presieve.IsSheaf fractalJ cohPresheaf
      ∧ IsEmpty (LeafFun k ≃ₐ[ℂ] Ak k)
      ∧ (∀ m : ℕ, IsEmpty (LeafFun m ≃ₐ[ℂ] TimelessFieldCompletion)) :=
  ⟨subdivision_generates_fractalJ _, fractalJ_eq_JFractal, isSheaf_fractalJ,
   no_algEquiv k hk, no_algEquiv_substrate⟩

end TWord

end PrincipiaTractalis.FractalSite

/-! ## Verification -/
#print axioms PrincipiaTractalis.FractalSite.TWord.no_commutative_algEquiv_substrate
#print axioms PrincipiaTractalis.FractalSite.TWord.leafFun_has_character
#print axioms PrincipiaTractalis.FractalSite.TWord.no_algEquiv_substrate
#print axioms PrincipiaTractalis.FractalSite.TWord.four_item_order_settled
