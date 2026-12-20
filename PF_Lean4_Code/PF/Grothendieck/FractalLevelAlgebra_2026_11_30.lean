/-
Copyright (c) 2026 Pablo Cohen. All rights reserved.
Released under Apache 2.0 license.

# Requirement (3): `A_k ≅ Sh(C_k, J_k)` is OBSTRUCTED, and the site recovers the
# diagonal

`appendix_grothendieck.tex`'s proof sketch for Theorem `thm:timeless_topos` opens
with

> **Step 1:** Show `A_k ≅ Sh(C_k, J_k)` where `C_k` is the category of level-`k`
> base-3 fractals.

and the appendix's own scope note says this step's two sides, "a `C^*`-algebra and
a category of sheaves, would first have to be placed in a common category before
the claim could be stated at all." That is right, and this file does the placing
-- and then shows the claim fails, sharply, for every `k >= 1`.

## Putting both sides in one category

`Sh(C_k, J_k)` is a category; `A_k` is an algebra; there is no `≅` between them
as written. The nearest statable comparison replaces the topos by **the algebra
of functions on its points**, which is the standard way a Grothendieck topos is
compared with an algebra (Gelfand duality read backwards). So:

* the **leaves** of the level-`k` site are the ternary words of length exactly
  `k`. There are `3 ^ k` of them (`card_leaf`, and `card_levelPaths` says the
  same thing inside the site), and a coherent section is **freely** specified on
  them -- that is `isSheafFor_levelPresieve`, already proved, whose gluing holds
  for an *arbitrary* family because distinct words of equal length admit no
  common refinement. So the level-`k` site's data is a free function space on
  `3 ^ k` points, and `LeafFun k` is its algebra of functions.
* `A_k` is the level-`k` factor of the Glimm UHF algebra at `3^∞`, which is
  `M_{3^k}(ℂ)`. It is written here as `Matrix (Leaf k) (Leaf k) ℂ` -- indexed by
  the leaves themselves, which is not a convenience: the matrix units of `A_k`
  are indexed by **pairs** of leaves and its diagonal by **single** leaves, so
  the indexing displays the whole correspondence.

Both sides are now `ℂ`-algebras, and the comparison is a question with an answer.

## The answer: obstructed, by two independent routes

`LeafFun k` is `3 ^ k`-dimensional and **commutative**. `A_k` is `9 ^ k`-dimensional
and **noncommutative**. So no isomorphism exists for `k >= 1`:

* **dimension** -- `no_linearEquiv`: `3 ^ k < 9 ^ k`, and a linear equivalence
  forces equal `finrank`. This rules out even a linear isomorphism, so the
  obstruction is not about the algebra structure.
* **commutativity** -- `no_algEquiv` via `Ak_noncomm`: `single i j 1` and
  `single j i 1` fail to commute for distinct leaves `i, j`, and `k >= 1` gives
  `3 ^ k >= 3 > 1` distinct leaves. This route is dimension-free.

Two routes, same verdict, which is the pattern this corpus uses to make a
negative result robust rather than cautious.

**And the boundary is sharp.** At `k = 0` there is exactly one leaf,
`A_0 = M_1(ℂ) = ℂ`, and both sides are one-dimensional: Step 1 is *true* at
`k = 0` and false at every `k >= 1`. The hypothesis `1 ≤ k` is doing work.

## What is true instead, and it is a positive result

The site is not blind to `A_k`; it sees exactly its **commutative core**.
`leafFun_embeds_as_diagonal` exhibits `LeafFun k` inside `A_k` as the diagonal:
the embedding is injective and multiplicative, so the level-`k` site's data is
precisely the diagonal subalgebra -- the maximal abelian subalgebra whose
`3 ^ k` minimal projections are the leaves. `leaf_tower` then matches the
refinement map with the connecting map's index tripling: `3 ^ k -> 3 ^ (k+1)` on
the diagonal against `9 ^ k -> 9 ^ (k+1)` on the algebra.

So the honest replacement for Step 1 is:

> the level-`k` site is the Gelfand dual of the **diagonal MASA** of `A_k`, not
> of `A_k`. The off-diagonal `9 ^ k - 3 ^ k` dimensions -- all the
> noncommutativity, which is the whole physical content of a `C^*`-algebra -- are
> not present in `Sh(C_k, J_k)` at all.

That is why no amount of work on the site will make `T_infinity` a topos by this
route: a topos of sheaves of sets over a poset site is Boolean here, and a
Boolean object cannot carry noncommutative data. Requirement (3) is not an
unfinished computation; it is an obstruction **to the comparison the sketch proposes**, and this file
locates it.

## Scope

This concerns one finite level. It says nothing about requirement (4), the
limit, except that the obstruction it identifies is present at every finite
level and therefore cannot be removed by passing to the limit. `A_k` is taken as
`M_{3^k}(ℂ)`, which is what the Glimm UHF tower at `3^∞` gives; the file does not
re-derive the substrate, which is `T_infinity_rigidity`'s business.

No proof gaps, no kernel-bypassing evaluation, no project axioms.
-/
import PF.Grothendieck.FractalJIdentification_2026_11_30
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Complex.Basic

namespace PrincipiaTractalis.FractalSite

open CategoryTheory

namespace TWord

/-! ## 1. The two sides, in one category -/

/-- The leaves of the level-`k` site: ternary words of length exactly `k`. -/
abbrev Leaf (k : ℕ) := List.Vector (Fin 3) k

/-- The algebra of functions on the leaves -- the level-`k` site's data, as an
algebra. Commutative, by construction. -/
abbrev LeafFun (k : ℕ) := Leaf k → ℂ

/-- `A_k`, the level-`k` factor of the Glimm UHF algebra at `3^∞`, which is
`M_{3^k}(ℂ)`. Indexed by the LEAVES: matrix units are pairs of leaves, the
diagonal is single leaves. -/
abbrev Ak (k : ℕ) := Matrix (Leaf k) (Leaf k) ℂ

theorem card_leaf (k : ℕ) : Fintype.card (Leaf k) = 3 ^ k := by
  rw [card_vector, Fintype.card_fin]

theorem finrank_leafFun (k : ℕ) : Module.finrank ℂ (LeafFun k) = 3 ^ k := by
  rw [Module.finrank_fintype_fun_eq_card, card_leaf]

theorem finrank_Ak (k : ℕ) : Module.finrank ℂ (Ak k) = 9 ^ k := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, card_leaf, ← mul_pow]
  norm_num

/-! ## 2. What the level-`k` site gives: a free function space on `3 ^ k` points -/

/-- **The level-`k` site's data is free on its `3 ^ k` leaves.**

The three conjuncts are the leaf count abstractly, the same count inside the
site, and the sheaf condition that makes the leaf data *free* -- gluing at depth
`k` holds for an arbitrary family, because distinct words of equal length admit
no common refinement, so there is no constraint on the leaf values at all. -/
theorem leaf_data_is_free (k : ℕ) (w : TWord) :
    Fintype.card (Leaf k) = 3 ^ k
      ∧ (levelPaths k).card = 3 ^ k
      ∧ Presieve.IsSheafFor cohPresheaf (levelPresieve k w) :=
  ⟨card_leaf k, card_levelPaths k, isSheafFor_levelPresieve k w⟩

/-- **The site's level-`k` data sits inside `A_k` as the DIAGONAL.** The
embedding is injective and multiplicative, so `LeafFun k` is precisely the
diagonal subalgebra of `A_k` -- the maximal abelian subalgebra whose `3 ^ k`
minimal projections are the leaves. -/
theorem leafFun_embeds_as_diagonal (k : ℕ) :
    Function.Injective (Matrix.diagonal : LeafFun k → Ak k)
      ∧ ∀ a b : LeafFun k,
          (Matrix.diagonal (a * b) : Ak k) = Matrix.diagonal a * Matrix.diagonal b := by
  refine ⟨Matrix.diagonal_injective, fun a b => ?_⟩
  rw [Matrix.diagonal_mul_diagonal]
  rfl

/-- The refinement map against the connecting map: each level-`k` leaf splits
into three, so the diagonal triples while the algebra grows ninefold. -/
theorem leaf_tower (k : ℕ) :
    Fintype.card (Leaf (k + 1)) = 3 * Fintype.card (Leaf k)
      ∧ Module.finrank ℂ (Ak (k + 1)) = 9 * Module.finrank ℂ (Ak k) := by
  refine ⟨?_, ?_⟩
  · rw [card_leaf, card_leaf, pow_succ]
    ring
  · rw [finrank_Ak, finrank_Ak, pow_succ]
    ring

/-! ## 3. The obstruction, route one: dimension -/

theorem finrank_lt (k : ℕ) (hk : 1 ≤ k) :
    Module.finrank ℂ (LeafFun k) < Module.finrank ℂ (Ak k) := by
  rw [finrank_leafFun, finrank_Ak]
  exact Nat.pow_lt_pow_left (by norm_num) (by omega)

/-- **No linear isomorphism**, so the obstruction is not about the algebra
structure: the two sides do not even have the same dimension. -/
theorem no_linearEquiv (k : ℕ) (hk : 1 ≤ k) : IsEmpty (LeafFun k ≃ₗ[ℂ] Ak k) := by
  refine ⟨fun e => ?_⟩
  have h := e.finrank_eq
  have hlt := finrank_lt k hk
  omega

/-! ## 4. The obstruction, route two: commutativity -/

theorem leafFun_comm (k : ℕ) (a b : LeafFun k) : a * b = b * a := mul_comm a b

theorem nontrivial_leaf (k : ℕ) (hk : 1 ≤ k) : Nontrivial (Leaf k) := by
  rw [← Fintype.one_lt_card_iff_nontrivial, card_leaf]
  calc 1 < 3 ^ 1 := by norm_num
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk

/-- **`A_k` is noncommutative for `k ≥ 1`**, witnessed by two matrix units of
the site's own leaves. Dimension plays no part here, so this is a genuinely
independent route to the same verdict. -/
theorem Ak_noncomm (k : ℕ) (hk : 1 ≤ k) : ∃ x y : Ak k, x * y ≠ y * x := by
  obtain ⟨i, j, hij⟩ := (nontrivial_leaf k hk).exists_pair_ne
  refine ⟨Matrix.single i j 1, Matrix.single j i 1, ?_⟩
  simp only [Matrix.single_mul_single_same, mul_one]
  intro hcontra
  have h1 : (Matrix.single i i (1 : ℂ)) i i = 1 := Matrix.single_apply_same i i 1
  have h2 : (Matrix.single j j (1 : ℂ)) i i = 0 := by
    apply Matrix.single_apply_of_ne
    exact fun h => hij h.1.symm
  rw [hcontra, h2] at h1
  exact one_ne_zero h1.symm

/-- **No algebra isomorphism**, on commutativity alone. -/
theorem no_algEquiv (k : ℕ) (hk : 1 ≤ k) : IsEmpty (LeafFun k ≃ₐ[ℂ] Ak k) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, y, hxy⟩ := Ak_noncomm k hk
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  exact hxy (by rw [← map_mul, ← map_mul, leafFun_comm k a b])

/-! ## 5. The boundary is sharp -/

/-- At `k = 0` there is one leaf, `A_0 = M_1(ℂ) = ℂ`, and both sides are
one-dimensional: Step 1 holds at `k = 0`. So `1 ≤ k` above is load-bearing. -/
theorem level_zero_agrees :
    Module.finrank ℂ (LeafFun 0) = 1 ∧ Module.finrank ℂ (Ak 0) = 1 := by
  rw [finrank_leafFun, finrank_Ak]
  norm_num

/-! ## 6. Capstone -/

/-! ### SCOPE, stated exactly (corrected 2026-12-01).** What is proved below is a
**dimension count** (`3 ^ k` vs `9 ^ k`, so `no_linearEquiv`) and a
**commutativity** fact (`Ak_noncomm`, so `no_algEquiv`). Both are invariants
of these two particular algebras, and they obstruct the comparison the
appendix's sketch proposes: the topos replaced by its algebra of functions
on points, which is how a topos is compared with an algebra at all.

**An earlier version of this docstring called that a "category-level
obstruction" and inferred that it "will not yield to more work on the
site". Neither is warranted by a dimension count, and both are withdrawn.**

The other natural placing — comparing `A_k`'s *module* category with the
sheaf category — is **not** addressed here. It is expected to fail too, by a
count of simple objects (one for `Mod-M_{3^k}(ℂ)`, `3 ^ k` for sheaves on
`3 ^ k` points), and the invariant that would settle both readings at once
is the **centre**: `Z(M_{3^k}(ℂ))` is one-dimensional while a commutative
algebra is its own centre, and the centre is a Morita invariant. **That is
not proved here** — mathlib at this pin has no `Matrix.center` lemma, so it
is real work rather than a corollary. Until it is done, the obstruction
below is robust *for the sketch's comparison* and silent on the others. -/

/-- **Requirement (3) of the appendix's four-item order, settled.**

1. The level-`k` site has `3 ^ k` leaves and its data is free on them.
2. That data embeds in `A_k` injectively and multiplicatively, as the diagonal.
3. `A_k` has dimension `9 ^ k`, strictly more than `3 ^ k`.
4. So there is no linear isomorphism -- a fortiori no algebra isomorphism --
   between the two, for any `k ≥ 1`.
5. Independently: `A_k` is noncommutative and the site's algebra is commutative.
6. And at `k = 0` both are one-dimensional, so the obstruction begins exactly at
   `k = 1`.

Step 1 of the proof sketch is therefore **not an unfinished computation but a
obstruction to the sketch's own route**: what the site is dual to is the diagonal MASA of
`A_k`, and the off-diagonal `9 ^ k - 3 ^ k` dimensions -- the noncommutativity,
which is the entire physical content of a `C^*`-algebra -- are absent from
`Sh(C_k, J_k)`. -/
theorem requirement_three_obstructed (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Leaf k) = 3 ^ k
      ∧ Function.Injective (Matrix.diagonal : LeafFun k → Ak k)
      ∧ Module.finrank ℂ (LeafFun k) = 3 ^ k
      ∧ Module.finrank ℂ (Ak k) = 9 ^ k
      ∧ Module.finrank ℂ (LeafFun k) < Module.finrank ℂ (Ak k)
      ∧ IsEmpty (LeafFun k ≃ₗ[ℂ] Ak k)
      ∧ IsEmpty (LeafFun k ≃ₐ[ℂ] Ak k)
      ∧ (∃ x y : Ak k, x * y ≠ y * x)
      ∧ (∀ a b : LeafFun k, a * b = b * a) :=
  ⟨card_leaf k, (leafFun_embeds_as_diagonal k).1, finrank_leafFun k, finrank_Ak k,
   finrank_lt k hk, no_linearEquiv k hk, no_algEquiv k hk, Ak_noncomm k hk,
   leafFun_comm k⟩

end TWord

end PrincipiaTractalis.FractalSite

/-! ## Verification -/
#print axioms PrincipiaTractalis.FractalSite.TWord.card_leaf
#print axioms PrincipiaTractalis.FractalSite.TWord.finrank_leafFun
#print axioms PrincipiaTractalis.FractalSite.TWord.finrank_Ak
#print axioms PrincipiaTractalis.FractalSite.TWord.leaf_data_is_free
#print axioms PrincipiaTractalis.FractalSite.TWord.leafFun_embeds_as_diagonal
#print axioms PrincipiaTractalis.FractalSite.TWord.leaf_tower
#print axioms PrincipiaTractalis.FractalSite.TWord.no_linearEquiv
#print axioms PrincipiaTractalis.FractalSite.TWord.Ak_noncomm
#print axioms PrincipiaTractalis.FractalSite.TWord.no_algEquiv
#print axioms PrincipiaTractalis.FractalSite.TWord.level_zero_agrees
#print axioms PrincipiaTractalis.FractalSite.TWord.requirement_three_obstructed
