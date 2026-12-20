/-
Copyright (c) 2026 Pablo Cohen. All rights reserved.
Released under Apache 2.0 license.

# The fractal site: `C_FRO` as a category, and a Grothendieck topology in which
the base-3 subdivision covers are covering sieves

`appendix_grothendieck.tex` asserts (Theorem `thm:timeless_topos`) that the
Timeless Field is equivalent to `Sh(C_FRO, J_fractal)`, and its own rev-2 scope
note records that neither `C_FRO` nor `J_fractal` is constructed there: "no
covering family is exhibited and the Grothendieck-topology axioms are not
verified". It then sets out exactly what would be required, in order:

  (1) define `C_FRO` as a category;
  (2) verify that `J_fractal` satisfies the Grothendieck-topology axioms;
  (3) prove `A_k` is the sheaf category at a single finite level;
  (4) only then address the limit.

**This file carries out (1) and (2), and nothing beyond them.**

(1) `C_FRO` is realised concretely. A level-`k` base-3 fractal structure is a
ternary word of length `k`; refinement is word extension. This is not a free
choice of model: the substrate is the Glimm UHF algebra at `3 ^ infinity`
(`PF/SubstrateRigidity.lean`), whose level-`k` factor is indexed by exactly the
ternary words of length `k`, so the word poset is the substrate tower read as a
site.

(2) `fractalTopology` is a genuine `CategoryTheory.GrothendieckTopology` on that
category: all three axioms (`top_mem'`, `pullback_stable'`, `transitive'`) are
discharged, and `subdivision_mem` exhibits the base-3 subdivision covering
family as a covering sieve. `bot_not_mem` shows the topology is not the trivial
one, so the construction is not vacuously satisfied.

## Scope -- what is NOT claimed

* `fractalTopology` is **not** proved equal to the appendix's `J_fractal`.
  `J_fractal` is specified there by the coherence condition on `R_f`; the
  topology built here is specified by refinement-density, and is proved only to
  *contain* the base-3 subdivision covers. Identifying the two is open.
* Steps (3) and (4) are untouched. No claim is made that any C-star algebra is a
  sheaf category, and nothing here concerns the projective limit. As the
  appendix's statement stands, step (3) also needs its two sides placed in a
  common category before it can be stated at all.
* `T_infinity` is not mentioned in this file. It is not shown to be a topos.

## The descent half, and why the weight is not a choice

`PF/Consciousness/ChurnUHFScaling_2026_11_26.lean` proves
`churn_scales_but_normalized_descends`: the Frobenius churn scales by exactly
`3` under the substrate's connecting map, so the `3 ^ (-k)`-weighted churn is
invariant and is the candidate that can live on the limit. That weight was found
operator-side, by hand.

Here the same weight arises from the site, independently: the appendix's
displayed coherence condition with `Psi = 1` is exact additivity across
subdivision, and `coherent_eq_uniformWeight` shows `3 ^ (-k)` is its **unique**
level-dependent normalised solution. `psi_one_forced` is the converse --
`Psi = 1` is the only constant weight the substrate weight satisfies.
`coherent_const_eq_zero` is the matching negative: no nonzero *constant*
assignment is coherent, which is the site-side reason the unnormalised churn
cannot descend.

The appendix's verification ledger records that "no chapter or appendix relates
the churn observable to the gluing arrow". This file supplies that relation at
the level of the weight, and only at that level: the quantity related is the
weight, not the churn itself, and no sheaf of churn values is constructed.

No proof gaps, no kernel-bypassing evaluation, no project axioms.
-/
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.List.Induction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PrincipiaTractalis.FractalSite

open CategoryTheory

/-! ## 1. `C_FRO`: the category of base-3 fractal structures -/

/-- A level-`k` base-3 fractal structure, realised as a ternary word of length
`k`. The level-`k` factor of the substrate's UHF tower at `3 ^ infinity` is
indexed by exactly these. -/
structure TWord where
  /-- The ternary digits, coarsest first. -/
  digits : List (Fin 3)
deriving DecidableEq

namespace TWord

/-- The level (depth) of a fractal structure. -/
def len (w : TWord) : ℕ := w.digits.length

@[simp] theorem len_mk (l : List (Fin 3)) : (TWord.mk l).len = l.length := rfl

/-- Refinement: `u ≤ w` means `u` refines `w`, i.e. `w` is a prefix of `u`.
Arrows of `C_FRO` point from finer to coarser, as restriction maps do. -/
instance : Preorder TWord where
  le u w := ∃ t : List (Fin 3), u.digits = w.digits ++ t
  le_refl _ := ⟨[], by simp⟩
  le_trans _ _ _ := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨t ++ s, by rw [hs, ht, List.append_assoc]⟩

/-- The `i`-th base-3 child of a fractal structure: one more digit of
resolution. -/
def child (w : TWord) (i : Fin 3) : TWord := ⟨w.digits ++ [i]⟩

@[simp] theorem len_child (w : TWord) (i : Fin 3) : (w.child i).len = w.len + 1 := by
  simp [child, len]

theorem child_le (w : TWord) (i : Fin 3) : w.child i ≤ w := ⟨[i], rfl⟩

/-- The site is thin, so a sieve's membership depends only on the source
object. Used throughout to move between parallel arrows. -/
theorem arrows_congr {w v : TWord} (S : Sieve w) (f g : v ⟶ w) :
    S.arrows f ↔ S.arrows g := by
  rw [Subsingleton.elim f g]

/-! ## 2. `J_fractal`: a Grothendieck topology containing the subdivision covers -/

/-- A sieve on `w` is *refinement-dense* if every refinement of `w` admits a
further refinement lying in the sieve. -/
def IsRefinementDense {w : TWord} (S : Sieve w) : Prop :=
  ∀ u : TWord, ∀ hu : u ≤ w, ∃ (v : TWord) (hv : v ≤ u),
    S.arrows (homOfLE (le_trans hv hu))

/-- **A Grothendieck topology on `C_FRO`.** All three axioms are verified; none
is inherited from a mathlib construction on a topological space. -/
def fractalTopology : GrothendieckTopology TWord where
  sieves w := {S | IsRefinementDense S}
  top_mem' _ := by
    intro u hu
    exact ⟨u, le_refl u, Sieve.top_apply _⟩
  pullback_stable' := by
    intro X Y S f hS u hu
    have hYX : Y ≤ X := leOfHom f
    obtain ⟨v, hv, hvS⟩ := hS u (le_trans hu hYX)
    refine ⟨v, hv, ?_⟩
    show S.arrows (homOfLE (le_trans hv hu) ≫ f)
    exact (arrows_congr S _ _).mp hvS
  transitive' := by
    intro X S hS R hR u hu
    obtain ⟨v, hv, hvS⟩ := hS u hu
    obtain ⟨x, hx, hxR⟩ := hR hvS v (le_refl v)
    refine ⟨x, le_trans hx hv, ?_⟩
    exact (arrows_congr R _ _).mp hxR

/-- The topology is **not** the trivial one: the empty sieve never covers. So
the construction above is not vacuously satisfied. -/
theorem bot_not_mem (w : TWord) : (⊥ : Sieve w) ∉ fractalTopology.sieves w := by
  intro h
  obtain ⟨v, hv, hvb⟩ := h w (le_refl w)
  simpa using hvb

/-- The base-3 subdivision family: the three children of `w`. This is the
covering family the appendix says is not exhibited. -/
def subdivision (w : TWord) : Presieve w := fun {v} _ => ∃ i : Fin 3, v = w.child i

/-- **The subdivision covers are covering sieves.** The sieve generated by the
three children of `w` lies in `fractalTopology`. -/
theorem subdivision_mem (w : TWord) :
    Sieve.generate (subdivision w) ∈ fractalTopology.sieves w := by
  intro u hu
  obtain ⟨t, ht⟩ := hu
  cases t with
  | nil =>
      refine ⟨w.child 0, ⟨[0], by rw [ht]; simp [child]⟩, ?_⟩
      refine ⟨w.child 0, 𝟙 _, homOfLE (child_le w 0), ⟨0, rfl⟩, ?_⟩
      apply Subsingleton.elim
  | cons i s =>
      refine ⟨u, le_refl u, ?_⟩
      have hui : u ≤ w.child i := ⟨s, by rw [ht]; simp [child]⟩
      refine ⟨w.child i, homOfLE hui, homOfLE (child_le w i), ⟨i, rfl⟩, ?_⟩
      apply Subsingleton.elim

/-! ## 3. The coherence condition, and the weight it forces -/

/-- The appendix's displayed fractal coherence condition, with a general weight
`Psi` on the three branches: `R_f(U) = sum over i of R_f(U_i) * Psi(U_i)`. -/
def CoherentW (Psi : Fin 3 → ℝ) (F : TWord → ℝ) : Prop :=
  ∀ w : TWord, F w = ∑ i : Fin 3, F (w.child i) * Psi i

/-- The unweighted coherence condition (`Psi = 1`): exact additivity across the
base-3 subdivision. -/
def Coherent (F : TWord → ℝ) : Prop := CoherentW (fun _ => 1) F

theorem coherent_iff (F : TWord → ℝ) :
    Coherent F ↔ ∀ w : TWord, F w = ∑ i : Fin 3, F (w.child i) := by
  simp [Coherent, CoherentW]

/-- The substrate weight: `3 ^ (-k)` at level `k`. This is the weight that
`ChurnUHFScaling` found operator-side. -/
noncomputable def uniformWeight (w : TWord) : ℝ := (3 : ℝ) ^ (-(w.len : ℤ))

@[simp] theorem uniformWeight_nil : uniformWeight ⟨[]⟩ = 1 := by
  show (3 : ℝ) ^ (-((TWord.mk []).len : ℤ)) = 1
  norm_num [len]

/-- The substrate weight satisfies the coherence condition. -/
theorem uniformWeight_coherent : Coherent uniformWeight := by
  rw [coherent_iff]
  intro w
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hch : ∀ i : Fin 3, uniformWeight (w.child i) = (3 : ℝ) ^ (-((w.len : ℤ) + 1)) := by
    intro i
    show (3 : ℝ) ^ (-((w.child i).len : ℤ)) = (3 : ℝ) ^ (-((w.len : ℤ) + 1))
    rw [len_child]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl (fun i _ => hch i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp : (3 : ℝ) ^ (-((w.len : ℤ) + 1)) * 3 = (3 : ℝ) ^ (-(w.len : ℤ)) := by
    have hk : (-(w.len : ℤ)) = -((w.len : ℤ) + 1) + 1 := by ring
    rw [hk, zpow_add₀ h3, zpow_one]
  rw [uniformWeight, ← hexp]
  ring

/-- **No nonzero constant assignment is coherent.** `c = 3 * c` forces `c = 0`.
This is the site-side reason the *unnormalised* churn cannot descend: a quantity
left unchanged by subdivision cannot satisfy the gluing condition unless it
vanishes. -/
theorem coherent_const_eq_zero (c : ℝ) (h : Coherent (fun _ => c)) : c = 0 := by
  have h0 := (coherent_iff _).mp h ⟨[]⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
  push_cast at h0
  linarith

/-- **Uniqueness, with a general constant weight.** For `Psi = c` nonzero, the
unique level-dependent normalised solution of the coherence condition is
`(3 * c) ^ (-k)`. -/
theorem coherentW_const_unique (c : ℝ) (hc : c ≠ 0) (F : TWord → ℝ)
    (hC : CoherentW (fun _ => c) F)
    (hlen : ∀ u v : TWord, u.len = v.len → F u = F v)
    (hnorm : F ⟨[]⟩ = 1) :
    ∀ w : TWord, F w = (3 * c) ^ (-(w.len : ℤ)) := by
  have h3c : (3 * c) ≠ 0 := mul_ne_zero (by norm_num) hc
  intro w
  obtain ⟨l⟩ := w
  refine List.reverseRecOn (motive := fun l : List (Fin 3) =>
      F ⟨l⟩ = (3 * c) ^ (-((l.length : ℕ) : ℤ))) l ?_ ?_
  · simpa using hnorm
  · intro L b ih
    have hall : ∀ i : Fin 3, F ((TWord.mk L).child i) = F ⟨L ++ [b]⟩ :=
      fun i => hlen _ _ (by simp [child, len])
    have hco := hC ⟨L⟩
    rw [Finset.sum_congr rfl (fun i _ => by rw [hall i])] at hco
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hco
    have hco' : F (TWord.mk L) = (3 * c) * F (TWord.mk (L ++ [b])) := by
      rw [hco]; ring
    have hstep : (3 * c) * F (TWord.mk (L ++ [b])) = (3 * c) ^ (-((L.length : ℕ) : ℤ)) := by
      rw [← hco', ih]
    have hzp : (3 * c) ^ (-(((L ++ [b]).length : ℕ) : ℤ)) * (3 * c)
        = (3 * c) ^ (-((L.length : ℕ) : ℤ)) := by
      have hlenab : (((L ++ [b]).length : ℕ) : ℤ) = ((L.length : ℕ) : ℤ) + 1 := by simp
      rw [hlenab]
      have hk : (-((L.length : ℕ) : ℤ)) = -(((L.length : ℕ) : ℤ) + 1) + 1 := by ring
      rw [hk, zpow_add₀ h3c, zpow_one]
    refine mul_left_cancel₀ h3c ?_
    rw [hstep, ← hzp]
    ring

/-- **The substrate weight is the unique coherent weight.** At `Psi = 1` the
unique level-dependent normalised solution of the appendix's coherence condition
is exactly `3 ^ (-k)`. -/
theorem coherent_eq_uniformWeight (F : TWord → ℝ) (hC : Coherent F)
    (hlen : ∀ u v : TWord, u.len = v.len → F u = F v) (hnorm : F ⟨[]⟩ = 1) :
    ∀ w : TWord, F w = uniformWeight w := by
  intro w
  have h := coherentW_const_unique 1 one_ne_zero F hC hlen hnorm w
  simpa [uniformWeight] using h

/-- **The converse: `Psi = 1` is forced.** If the substrate's own `3 ^ (-k)`
weight satisfies the coherence condition for a constant weight `Psi = c`, then
`c = 1`. So the unweighted condition is not a simplifying choice -- it is the
one the substrate weight selects. -/
theorem psi_one_forced (c : ℝ) (h : CoherentW (fun _ => c) uniformWeight) : c = 1 := by
  have h0 := h ⟨[]⟩
  have hch : ∀ i : Fin 3, uniformWeight ((TWord.mk []).child i) = (3 : ℝ)⁻¹ := by
    intro i
    show (3 : ℝ) ^ (-(((TWord.mk []).child i).len : ℤ)) = (3 : ℝ)⁻¹
    rw [len_child]
    norm_num [len]
  rw [Finset.sum_congr rfl (fun i _ => by rw [hch i])] at h0
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
  push_cast at h0
  rw [uniformWeight_nil] at h0
  field_simp at h0
  linarith

/-- Non-vacuity of the weight: it genuinely varies with level, so
`coherent_eq_uniformWeight` is not a statement about a constant. -/
theorem uniformWeight_ne : uniformWeight ⟨[0]⟩ ≠ uniformWeight ⟨[]⟩ := by
  rw [uniformWeight_nil]
  show (3 : ℝ) ^ (-((TWord.mk [0]).len : ℤ)) ≠ 1
  norm_num [len]

/-! ## 4. What this file establishes, assembled -/

/-- **Steps (1) and (2) of the appendix's own work order, discharged.**
`C_FRO` is a category; `fractalTopology` is a Grothendieck topology on it; the
base-3 subdivision families are covering sieves; the topology is non-trivial;
and the substrate's `3 ^ (-k)` weight is the unique level-dependent normalised
solution of the appendix's coherence condition, with `Psi = 1` forced.

Steps (3) and (4) -- the level-`k` sheaf-category identification and the limit
-- are NOT addressed, and `T_infinity` is not claimed to be a topos. -/
theorem fractal_site_constructed :
    (⊥ : Sieve (TWord.mk [])) ∉ fractalTopology.sieves (TWord.mk [])
      ∧ (∀ w : TWord, Sieve.generate (subdivision w) ∈ fractalTopology.sieves w)
      ∧ Coherent uniformWeight
      ∧ (∀ F : TWord → ℝ, Coherent F →
          (∀ u v : TWord, u.len = v.len → F u = F v) → F ⟨[]⟩ = 1 →
          ∀ w, F w = uniformWeight w)
      ∧ (∀ c : ℝ, CoherentW (fun _ => c) uniformWeight → c = 1) :=
  ⟨bot_not_mem _, subdivision_mem, uniformWeight_coherent,
   fun F h1 h2 h3 => coherent_eq_uniformWeight F h1 h2 h3, psi_one_forced⟩

/-! ### The topology has content: an incomplete subdivision does not cover -/

/-- The refinement order is non-trivial: the empty word does not refine a
longer one. -/
theorem not_le_nil_child : ¬ (TWord.mk [] ≤ TWord.mk [0]) := by
  rintro ⟨t, ht⟩
  simp at ht

/-- The family consisting of the *first* child alone. -/
def firstChildOnly (w : TWord) : Presieve w := fun {v} _ => v = w.child 0

/-- **An incomplete subdivision does not cover.** The sieve generated by one
child alone is NOT in `fractalTopology`, because the second child admits no
common refinement with the first. Together with `subdivision_mem` this shows the
topology genuinely separates a complete base-3 subdivision from an incomplete
one: it is not the total topology in disguise, and `subdivision_mem` is not a
statement that every family covers. -/
theorem firstChildOnly_not_mem (w : TWord) :
    Sieve.generate (firstChildOnly w) ∉ fractalTopology.sieves w := by
  intro h
  obtain ⟨v, hv, hvS⟩ := h (w.child 1) (child_le w 1)
  obtain ⟨Y, hY, g, hg, _⟩ := hvS
  have hvY : v ≤ Y := leOfHom hY
  rw [show Y = w.child 0 from hg] at hvY
  obtain ⟨s, hs⟩ := hvY
  obtain ⟨t, ht⟩ := hv
  rw [hs] at ht
  simp only [child] at ht
  rw [List.append_assoc, List.append_assoc] at ht
  have hcons := List.append_cancel_left ht
  simp at hcons

/-! ### Sharpness: what coherence pins, and what it does not -/

/-- A Bernoulli product assignment on the fractal site: a weight `p i` per
branch, multiplied along the word. -/
noncomputable def prodWeight (p : Fin 3 → ℝ) (w : TWord) : ℝ := (w.digits.map p).prod

@[simp] theorem prodWeight_nil (p : Fin 3 → ℝ) : prodWeight p ⟨[]⟩ = 1 := by
  simp [prodWeight]

theorem prodWeight_child (p : Fin 3 → ℝ) (w : TWord) (i : Fin 3) :
    prodWeight p (w.child i) = prodWeight p w * p i := by
  simp [prodWeight, child]

/-- **Every Bernoulli product of total mass one is coherent.** So the coherence
condition alone does not pin the weight -- it pins the *class*. -/
theorem prodWeight_coherent (p : Fin 3 → ℝ) (hp : ∑ i : Fin 3, p i = 1) :
    Coherent (prodWeight p) := by
  rw [coherent_iff]
  intro w
  rw [Finset.sum_congr rfl (fun i _ => prodWeight_child p w i), ← Finset.mul_sum, hp, mul_one]

/-- The substrate weight is the symmetric member of that class. -/
theorem uniformWeight_eq_prodWeight :
    uniformWeight = prodWeight (fun _ => (3 : ℝ)⁻¹) := by
  funext w
  obtain ⟨l⟩ := w
  show (3 : ℝ) ^ (-((TWord.mk l).len : ℤ)) = ((TWord.mk l).digits.map _).prod
  simp only [len_mk, List.map_const', List.prod_replicate]
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- **Level-symmetry is load-bearing.** An asymmetric Bernoulli weight is
coherent and normalised yet is not the substrate weight, so the symmetry
hypothesis of `coherent_eq_uniformWeight` cannot be dropped. The uniqueness
claim is therefore sharp, not an artefact of over-strong hypotheses. -/
theorem asymmetric_coherent_not_uniform :
    Coherent (prodWeight (fun i => if i = 2 then (0 : ℝ) else 2⁻¹))
      ∧ prodWeight (fun i => if i = 2 then (0 : ℝ) else 2⁻¹) ⟨[]⟩ = 1
      ∧ prodWeight (fun i => if i = 2 then (0 : ℝ) else 2⁻¹) ⟨[0]⟩
          ≠ uniformWeight ⟨[0]⟩ := by
  refine ⟨prodWeight_coherent _ ?_, prodWeight_nil _, ?_⟩
  · simp [Fin.sum_univ_three]
    norm_num
  · have h1 : prodWeight (fun i => if i = 2 then (0 : ℝ) else 2⁻¹) ⟨[0]⟩ = 2⁻¹ := by
      simp [prodWeight]
    have h2 : uniformWeight (TWord.mk [0]) = 3⁻¹ := by
      show (3 : ℝ) ^ (-((TWord.mk [0]).len : ℤ)) = 3⁻¹
      norm_num [len]
    rw [h1, h2]
    norm_num

/-- The normalisation hypothesis is load-bearing too: the zero assignment is
coherent and symmetric, but is not the substrate weight. -/
theorem zero_coherent_not_uniform :
    Coherent (fun _ => (0 : ℝ)) ∧ (0 : ℝ) ≠ uniformWeight ⟨[]⟩ := by
  refine ⟨?_, ?_⟩
  · rw [coherent_iff]; intro w; simp
  · rw [uniformWeight_nil]; norm_num

end TWord

end PrincipiaTractalis.FractalSite

/-! ## Verification -/
section Verification
#print axioms PrincipiaTractalis.FractalSite.TWord.fractalTopology
#print axioms PrincipiaTractalis.FractalSite.TWord.subdivision_mem
#print axioms PrincipiaTractalis.FractalSite.TWord.bot_not_mem
#print axioms PrincipiaTractalis.FractalSite.TWord.uniformWeight_coherent
#print axioms PrincipiaTractalis.FractalSite.TWord.coherent_eq_uniformWeight
#print axioms PrincipiaTractalis.FractalSite.TWord.psi_one_forced
#print axioms PrincipiaTractalis.FractalSite.TWord.coherent_const_eq_zero
#print axioms PrincipiaTractalis.FractalSite.TWord.fractal_site_constructed
end Verification
#print axioms PrincipiaTractalis.FractalSite.TWord.firstChildOnly_not_mem
#print axioms PrincipiaTractalis.FractalSite.TWord.not_le_nil_child
#print axioms PrincipiaTractalis.FractalSite.TWord.prodWeight_coherent
#print axioms PrincipiaTractalis.FractalSite.TWord.uniformWeight_eq_prodWeight
#print axioms PrincipiaTractalis.FractalSite.TWord.asymmetric_coherent_not_uniform
#print axioms PrincipiaTractalis.FractalSite.TWord.zero_coherent_not_uniform
