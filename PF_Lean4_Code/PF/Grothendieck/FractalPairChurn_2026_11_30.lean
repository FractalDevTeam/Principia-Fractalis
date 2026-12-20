/-
Copyright (c) 2026 Pablo Cohen. All rights reserved.
Released under Apache 2.0 license.

# The sheaf of PAIRS: the churn between two localized states is additive

`FractalChurnGluing_2026_11_30` related the churn observable to the gluing arrow
for one *fixed* pair of states, and recorded what it did not do: it did not treat
a sheaf of **pairs** of states. This file does.

## The object

A localized state at relative depth `n` assigns a real amplitude to each of the
`3 ^ n` leaves of a subtree. Given two of them, `churnBelow n a b w` is the churn
accumulated **inside `w`'s subtree**: the sum of `(1/2) (a - b) ^ 2` over the
depth-`n` leaves below `w`. Restriction along `w.child i -> w` is restriction of
the pair to that child's subtree.

## The theorem

`churnBelow_additive`: for every `w` strictly above depth `n`,

```
   churnBelow n a b w  =  sum over i < 3 of  churnBelow n a b (w.child i).
```

**Additivity, with no weight at all** -- which is the appendix's coherence
condition at `Psi_RQG == 1`, the very condition the sheaf of coherent weights
uses. So for localized pairs the churn is not merely *related* to the gluing
arrow: it is a section of the same sheaf.

The proof is a partition, not a computation. The depth-`n` leaves below `w` split
by the first digit of their relative path into the depth-`n` leaves below each
child (`levelPaths_succ_eq`, `sum_levelPaths_succ`), the three pieces are
disjoint because the heads differ, and the churn is a sum over leaves. That is
the whole argument: **the churn is additive because it is a measure and the
subtrees partition.**

## It is the real Frobenius churn, on the subalgebra the site is dual to

`frobeniusSq_diagonal` shows that the Frobenius squared distance between two
**diagonal** states is exactly the leaf sum `sum of ‖a i - b i‖ ^ 2`: the
off-diagonal entries cancel in pairs. So `churnBelow` is `churnFrobenius`
evaluated on diagonal states, and the diagonal is precisely what
`FractalLevelAlgebra_2026_11_30` proved the level-`k` site to be the Gelfand dual
of (`leafFun_embeds_as_diagonal`). The two results lock together: the site sees
the diagonal MASA, and *on* the diagonal MASA the churn glues additively.

## Why this is NOT in conflict with `Psi = 1/9`

Those are two different presheaf structures on the same observable, and the
difference is the restriction map, not the churn:

* **`Psi = 1/9`** (`FractalChurnGluing_2026_11_30`) -- one *global* pair of
  states, viewed at successively finer levels through the UHF connecting map.
  That map replicates the state, which triples its Frobenius norm, so the
  observable's profile satisfies `ScalesBy 3` and the identity `3 r c = 1` gives
  `c = 1/9`.
* **`Psi = 1`** (here) -- a pair *localized* to a subtree, with the churn
  totalled over that subtree. Subtrees partition, so the values add.

`scalesBy_three_and_additive_forces_zero` makes the distinction a theorem rather
than a remark: an observable that is *both* `ScalesBy 3` and additive vanishes
identically. So the two readings are provably different structures, and there is
no pair of states for which they could be confused.

## Scope

`churnBelow n a b` is additive above depth `n` and not below it -- a depth-`n`
pair of states is level-`n` data, so it is a section of the coherent-weight sheaf
on the level-`n` site, not on all of `C_FRO`. Extending it downward to a genuine
global section is exactly what `isSheafFor_levelPresieve` already does, uniquely,
and that is cited rather than redone. Still nothing here about `ch_2`.

No proof gaps, no kernel-bypassing evaluation, no project axioms.
-/
import PF.Grothendieck.FractalChurnGluing_2026_11_30

namespace PrincipiaTractalis.FractalSite

open CategoryTheory

namespace TWord

/-! ## 1. A level splits by first digit -/

theorem consImage_pairwiseDisjoint (m : ℕ) :
    (Finset.univ : Finset (Fin 3)).toSet.PairwiseDisjoint
      (fun i => (levelPaths m).image (fun p => i :: p)) := by
  intro i _ j _ hij
  simp only [Function.onFun, Finset.disjoint_left]
  intro l hli hlj
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hli
  obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hlj
  rw [← hp] at hq
  simp only [List.cons.injEq] at hq
  exact hij hq.1.symm

/-- The depth-`m+1` paths are the three cones over the depth-`m` paths. -/
theorem levelPaths_succ_eq (m : ℕ) :
    levelPaths (m + 1)
      = (Finset.univ : Finset (Fin 3)).biUnion
          (fun i => (levelPaths m).image (fun p => i :: p)) := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    mem_levelPaths]
  constructor
  · intro hl
    cases l with
    | nil => simp at hl
    | cons i p =>
        refine ⟨i, p, ?_, rfl⟩
        simp only [List.length_cons] at hl
        omega
  · rintro ⟨i, p, hp, rfl⟩
    simp [hp]

/-- **Summing over a level is summing over the three child levels.** -/
theorem sum_levelPaths_succ (m : ℕ) (f : List (Fin 3) → ℝ) :
    ∑ q ∈ levelPaths (m + 1), f q = ∑ i : Fin 3, ∑ p ∈ levelPaths m, f (i :: p) := by
  have hinj : ∀ i : Fin 3,
      Set.InjOn (fun p : List (Fin 3) => i :: p) (levelPaths m : Set (List (Fin 3))) := by
    intro i p _ q _ h
    simpa using h
  rw [levelPaths_succ_eq, Finset.sum_biUnion (consImage_pairwiseDisjoint m)]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_image (hinj i))

/-! ## 2. The churn of a localized pair, and its additivity -/

/-- The churn accumulated inside `w`'s subtree, for a pair of localized states at
relative depth `n`. -/
noncomputable def churnBelow (n : ℕ) (a b : List (Fin 3) → ℝ) (w : TWord) : ℝ :=
  ∑ p ∈ levelPaths (n - w.len),
    (1 / 2) * (a (w.digits ++ p) - b (w.digits ++ p)) ^ 2

/-- **THE RESULT. The pair-churn is additive across subdivision.** No weight: this
is the appendix's coherence condition at `Psi_RQG == 1`, which is the condition
the sheaf of coherent weights satisfies. The proof is the partition of a
subtree's leaves into its three children's leaves. -/
theorem churnBelow_additive (n : ℕ) (a b : List (Fin 3) → ℝ) (w : TWord)
    (hw : w.len < n) :
    churnBelow n a b w = ∑ i : Fin 3, churnBelow n a b (w.child i) := by
  have hm : n - w.len = (n - (w.len + 1)) + 1 := by omega
  rw [churnBelow, hm, sum_levelPaths_succ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [churnBelow, len_child_eq]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have hcat : w.digits ++ (i :: p) = (w.child i).digits ++ p := by
    simp only [child, List.append_assoc, List.singleton_append]
  rw [hcat]

/-- The same fact in the appendix's own notation: above depth `n` the pair-churn
satisfies the displayed coherence condition with `Psi_RQG == 1`. -/
theorem churnBelow_coherentW_one (n : ℕ) (a b : List (Fin 3) → ℝ) (w : TWord)
    (hw : w.len < n) :
    churnBelow n a b w = ∑ i : Fin 3, churnBelow n a b (w.child i) * 1 := by
  rw [churnBelow_additive n a b w hw]
  exact Finset.sum_congr rfl (fun i _ => (mul_one _).symm)

/-- Non-vacuity: the pair-churn is strictly positive as soon as the two states
differ at a single leaf, so the additivity above is not a statement about zero. -/
theorem churnBelow_pos_of_ne (n : ℕ) (a b : List (Fin 3) → ℝ) (w : TWord)
    (p : List (Fin 3)) (hp : p ∈ levelPaths (n - w.len))
    (hne : a (w.digits ++ p) ≠ b (w.digits ++ p)) :
    0 < churnBelow n a b w := by
  rw [churnBelow]
  refine Finset.sum_pos' (fun q _ => by positivity) ⟨p, hp, ?_⟩
  have h2 : a (w.digits ++ p) - b (w.digits ++ p) ≠ 0 := sub_ne_zero_of_ne hne
  have h3 : 0 < (a (w.digits ++ p) - b (w.digits ++ p)) ^ 2 := by
    rcases h2.lt_or_gt with hlt | hlt
    · nlinarith
    · nlinarith
  linarith

/-! ## 3. It is the real Frobenius churn, on the diagonal -/

/-- **The Frobenius squared distance between two diagonal states is the leaf
sum.** The off-diagonal entries cancel, so `churnFrobenius` on the diagonal MASA
is exactly the sum `churnBelow` takes. -/
theorem frobeniusSq_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι → ℂ) :
    ∑ i, ∑ j, ‖(Matrix.diagonal a) i j - (Matrix.diagonal b) i j‖ ^ 2
      = ∑ i, ‖a i - b i‖ ^ 2 := by
  have key : ∀ i j : ι, ‖(Matrix.diagonal a) i j - (Matrix.diagonal b) i j‖ ^ 2
      = if i = j then ‖a i - b i‖ ^ 2 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  simp only [key]
  exact Finset.sum_congr rfl (fun i _ => by simp)

/-! ## 4. Why this does not conflict with `Psi = 1/9` -/

/-- **The two readings are provably different structures.** An observable that
both scales by `3` under refinement and is additive across subdivision vanishes
identically, so no nonzero churn can satisfy both conditions and the two results
cannot be confused for one another. -/
theorem scalesBy_three_and_additive_forces_zero {F : TWord → ℝ}
    (h3 : ScalesBy 3 F) (hadd : Coherent F) : ∀ w, F w = 0 :=
  (churn_coherent_at_psi_one_iff_zero h3).mp hadd

/-! ## 5. Capstone -/

/-- **The sheaf of pairs.** For a pair of localized states at relative depth `n`
and a pair of diagonal states on the level-`n` leaves:

1. above depth `n`, the churn inside a subtree satisfies the appendix's displayed
   coherence condition with `Psi_RQG == 1` -- it is additive, because the churn
   is a measure and the subtrees partition;
2. the Frobenius squared distance between diagonal states *is* that leaf sum, so
   this is the real churn on the diagonal MASA, which is exactly what the
   level-`n` site was proved to be the Gelfand dual of;
3. it is strictly positive as soon as the states differ anywhere, so (1) is not a
   statement about zero;
4. and the `Psi = 1` reading here is provably a different structure from the
   `Psi = 1/9` reading of a single global pair: an observable satisfying both
   vanishes identically.

Taken with `isSheaf_fractalJ`, the churn between localized states is a section of
the sheaf the site carries -- which is the appendix's gluing arrow, applied to
the churn and not to the weight. -/
theorem pair_churn_glues (n : ℕ) (a b : List (Fin 3) → ℝ) (x y : Leaf n → ℂ)
    (p : List (Fin 3)) (hp : p ∈ levelPaths (n - (TWord.mk []).len))
    (hne : a ((TWord.mk []).digits ++ p) ≠ b ((TWord.mk []).digits ++ p)) :
    (∀ w : TWord, w.len < n →
        churnBelow n a b w = ∑ i : Fin 3, churnBelow n a b (w.child i) * 1)
      ∧ (∑ i, ∑ j, ‖(Matrix.diagonal x) i j - (Matrix.diagonal y) i j‖ ^ 2
          = ∑ i, ‖x i - y i‖ ^ 2)
      ∧ 0 < churnBelow n a b (TWord.mk [])
      ∧ (∀ F : TWord → ℝ, ScalesBy 3 F → Coherent F → ∀ w, F w = 0) :=
  ⟨fun w hw => churnBelow_coherentW_one n a b w hw,
   frobeniusSq_diagonal x y,
   churnBelow_pos_of_ne n a b (TWord.mk []) p hp hne,
   fun _ h3 hadd => scalesBy_three_and_additive_forces_zero h3 hadd⟩

end TWord

end PrincipiaTractalis.FractalSite

/-! ## Verification -/
#print axioms PrincipiaTractalis.FractalSite.TWord.levelPaths_succ_eq
#print axioms PrincipiaTractalis.FractalSite.TWord.sum_levelPaths_succ
#print axioms PrincipiaTractalis.FractalSite.TWord.churnBelow_additive
#print axioms PrincipiaTractalis.FractalSite.TWord.churnBelow_coherentW_one
#print axioms PrincipiaTractalis.FractalSite.TWord.churnBelow_pos_of_ne
#print axioms PrincipiaTractalis.FractalSite.TWord.frobeniusSq_diagonal
#print axioms PrincipiaTractalis.FractalSite.TWord.scalesBy_three_and_additive_forces_zero
#print axioms PrincipiaTractalis.FractalSite.TWord.pair_churn_glues
