/-
Copyright (c) 2026 Pablo Cohen. All rights reserved.
Released under Apache 2.0 license.

# `ch_2` on the fractal site: the PURITY glues, `ch_2` does not, and the 0.95
# gate is a sublevel set of a sheaf section

Every other result in this family ended with the same disclaimer: "nothing here
concerns `ch_2`". This file is that line's removal condition, and the answer has
a precise shape -- one half positive, one half an obstruction whose size is a
universal constant.

## WHICH `ch_2`. This matters more than the theorem.

The 2026-10-05 settlement (`ch06`, `rem:ch2-matrix-range-2026-10-03`) names
**five** forms of `ch_2`, and the earlier, finer
`codex/CH2_SEMANTIC_DISAMBIGUATION_LEDGER_2026-09-14.md` names **seven**
classes. The settlement **splits** them:

* the **name** `ch_2` goes to the normalised Chern-Weil density. That form
  **cannot carry a number as written** -- `Tr(F∧F)` is not sign-definite
  (`ChernWeilDegree4SignIndefinite_2026_11_26`), the normaliser is a *family*
  indexed by the rank (`ChernWeilDensityInvariantUnbounded_2026_11_26`), and
  `Ch_2 ≥ 0` is open. **Never attach 0.95 to it.**
* the **threshold 0.95** goes to the **entanglement form**, `1 - Tr(ρ_A²)`,
  which is the only one that is rigorous, lands in `[0,1]`, and attains `0.95`.

**This file is about the entanglement form and nothing else.** It uses
`PF/Ch2ThresholdSelection.lean`'s own `ch2OfPurity p = 1 - p` and its
`threshold_iff_purity`, and reproves neither.

Two standing cautions reproduced so they are not lost here: "0.95 is not a free
parameter" was **withdrawn as overstated** -- every threshold in `(8/9, 26/27]`
has the same first-crossing level -- and the clinical chapters compute **none**
of the five forms, so their `≥ 0.95` findings are a different observable.

## The positive half: purity is a measure, so it is a sheaf section

For the diagonal states the site carries -- and the site provably carries
exactly those, being the Gelfand dual of the diagonal MASA
(`leafFun_embeds_as_diagonal`) -- the purity of a state is a sum of squares over
leaves. `purityBelow n p w` is the contribution of `w`'s subtree, and
`purityBelow_additive` shows it is **additive across subdivision**, by the same
partition argument as the churn: the depth-`n` leaves below `w` split into those
below each child, so the purity is a measure and measures add. It is therefore a
section of the coherent-weight sheaf -- the appendix's condition at
`Psi_RQG ≡ 1`.

## The obstruction: `ch_2` itself fails additivity by exactly `2`

`ch_2 = 1 - p` is an **affine** function of that section, and the constant
offset is precisely what breaks the gluing. `ch2Below_defect`:

```
   (sum over the three children of ch_2)  -  ch_2(w)  =  2,
```

for **every** state and **every** word above depth `n`. The defect is a
universal constant: it carries no information about the state at all. So `ch_2`
is never a coherent section (`ch2Below_not_coherent`), and the reason is not
subtle -- summing three copies of the `1` triples a constant that additivity
requires to vanish. This is the same fact as `coherent_const_eq_zero`, which
says a nonzero constant is never coherent, seen through the affine offset.

**The normalisation that makes `ch_2` a number in `[0,1]`, and so lets it carry
a threshold at all, is exactly what takes it off the sheaf.** That is the honest
statement of why the site relates to weights and not to `ch_2`.

## But the GATE is a condition on the sheaf

The threshold does not need `ch_2` to be a section, because
`threshold_iff_purity` turns it into a statement about the purity:

```
   0.95 ≤ ch_2   ⟺   purity ≤ 1/20,
```

and the purity *is* a section. So `gate_iff_purity_section`: **the 0.95 gate is
a sublevel set of a coherent weight on the fractal site.** Not vacuous, and the
crossing depth is explicit -- the uniform state on the `3^n` leaves has purity
exactly `3^(-n)` (`purityBelow_uniform`), so the gate is attained at relative
depth **3**, on 27 leaves (`ch2_gate_attained_at_depth_three`). That is the
single-factor statement; the bipartite one, which forces tower level `≥ 6`, is
`bipartite_needs_both_factors` in the corpus already and is cited, not redone.

## Scope

The entanglement form only. Nothing here rehabilitates the Chern-Weil name form,
whose own obstructions are recorded in the files named above; nothing here
revives `0.95` as forced; and nothing here speaks to the clinical observable.
The gate is expressible on the site; `ch_2` is not a section of it.

No proof gaps, no kernel-bypassing evaluation, no project axioms.
-/
import PF.Grothendieck.FractalPairChurn_2026_11_30
import PF.Ch2ThresholdSelection

namespace PrincipiaTractalis.FractalSite

open CategoryTheory
open PrincipiaTractalis.Ch2Selection

namespace TWord

/-! ## 1. Purity is a measure on the site -/

/-- The contribution of `w`'s subtree to the purity of a diagonal state given by
leaf amplitudes `p` at relative depth `n`. -/
noncomputable def purityBelow (n : ℕ) (p : List (Fin 3) → ℝ) (w : TWord) : ℝ :=
  ∑ l ∈ levelPaths (n - w.len), (p (w.digits ++ l)) ^ 2

/-- **Purity is additive across subdivision**, hence a section of the
coherent-weight sheaf. Same partition argument as the pair-churn: the depth-`n`
leaves below `w` split by first digit into those below each child. -/
theorem purityBelow_additive (n : ℕ) (p : List (Fin 3) → ℝ) (w : TWord)
    (hw : w.len < n) :
    purityBelow n p w = ∑ i : Fin 3, purityBelow n p (w.child i) := by
  have hm : n - w.len = (n - (w.len + 1)) + 1 := by omega
  rw [purityBelow, hm, sum_levelPaths_succ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [purityBelow, len_child_eq]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hcat : w.digits ++ (i :: l) = (w.child i).digits ++ l := by
    simp only [child, List.append_assoc, List.singleton_append]
  rw [hcat]

/-- The uniform state on the `3 ^ n` leaves has purity exactly `3 ^ (-n)`. -/
theorem purityBelow_uniform (n : ℕ) :
    purityBelow n (fun _ => 1 / 3 ^ n) (TWord.mk []) = 1 / 3 ^ n := by
  have h3 : ((3 : ℝ) ^ n) ≠ 0 := by positivity
  simp only [purityBelow, len_mk, List.length_nil, Nat.sub_zero, Finset.sum_const,
    card_levelPaths, nsmul_eq_mul]
  push_cast
  field_simp

/-! ## 2. `ch_2` is an affine function of that section, and fails to glue -/

/-- The **entanglement form** of `ch_2` on `w`'s subtree -- the corpus's own
`ch2OfPurity`, applied to the purity the site carries. -/
noncomputable def ch2Below (n : ℕ) (p : List (Fin 3) → ℝ) (w : TWord) : ℝ :=
  ch2OfPurity (purityBelow n p w)

/-- **The additivity defect of `ch_2` is the universal constant `2`.** It does
not depend on the state, so it carries no information: three copies of the `1` in
`1 - p` triple a constant that additivity requires to vanish. -/
theorem ch2Below_defect (n : ℕ) (p : List (Fin 3) → ℝ) (w : TWord)
    (hw : w.len < n) :
    (∑ i : Fin 3, ch2Below n p (w.child i)) - ch2Below n p w = 2 := by
  have hadd := purityBelow_additive n p w hw
  rw [Fin.sum_univ_three] at hadd
  simp only [ch2Below, ch2OfPurity, Fin.sum_univ_three]
  linarith

/-- **So `ch_2` is never a section of the sheaf.** -/
theorem ch2Below_not_coherent (n : ℕ) (p : List (Fin 3) → ℝ) (w : TWord)
    (hw : w.len < n) :
    ch2Below n p w ≠ ∑ i : Fin 3, ch2Below n p (w.child i) := by
  intro h
  have hd := ch2Below_defect n p w hw
  rw [← h] at hd
  simp at hd

/-! ## 3. The gate, however, IS a condition on the sheaf -/

/-- **The 0.95 gate is a sublevel set of a coherent weight.** This is the
corpus's `threshold_iff_purity`, read on the site: the gate does not need `ch_2`
to be a section, only the purity, which is one. -/
theorem gate_iff_purity_section (n : ℕ) (p : List (Fin 3) → ℝ) (w : TWord) :
    (19 / 20 : ℝ) ≤ ch2Below n p w ↔ purityBelow n p w ≤ 1 / 20 :=
  threshold_iff_purity (purityBelow n p w)

/-- The gate is crossed by the uniform state at relative depth `3`: purity
`1/27 ≤ 1/20`. Twenty-seven leaves, which is `3 ^ 3`. -/
theorem gate_crossed_at_depth_three :
    purityBelow 3 (fun _ => 1 / 3 ^ 3) (TWord.mk []) ≤ 1 / 20 := by
  rw [purityBelow_uniform]
  norm_num

/-- **Not vacuous: the gate is attained on the site, at relative depth 3.** -/
theorem ch2_gate_attained_at_depth_three :
    (19 / 20 : ℝ) ≤ ch2Below 3 (fun _ => 1 / 3 ^ 3) (TWord.mk []) :=
  (gate_iff_purity_section 3 _ _).mpr gate_crossed_at_depth_three

/-! ## 4. Capstone -/

/-- **`ch_2` on the fractal site, settled for the entanglement form.**

1. the purity is additive across subdivision, so it is a section of the
   coherent-weight sheaf;
2. `ch_2 = 1 - purity` fails additivity by the universal constant `2`, for every
   state and every word -- the defect carries no information about the state;
3. hence `ch_2` is never a section;
4. but the 0.95 gate is equivalent to `purity ≤ 1/20`, a **sublevel set of a
   section**, so the threshold is expressible on the site even though `ch_2` is
   not;
5. and the gate is attained there: the uniform state at relative depth 3 -- 27
   leaves -- has purity `1/27`.

The normalisation that puts `ch_2` in `[0,1]`, and so lets it carry a threshold
at all, is exactly what takes it off the sheaf. That is why the site relates to
weights rather than to `ch_2`, stated as an identity rather than as an absence.

This is the **entanglement** form throughout, per the 2026-10-05 settlement. The
Chern-Weil name form is a different object with its own recorded obstructions and
is untouched here. -/
theorem ch2_gate_on_the_site (n : ℕ) (p : List (Fin 3) → ℝ) (w : TWord)
    (hw : w.len < n) :
    purityBelow n p w = ∑ i : Fin 3, purityBelow n p (w.child i)
      ∧ (∑ i : Fin 3, ch2Below n p (w.child i)) - ch2Below n p w = 2
      ∧ ch2Below n p w ≠ ∑ i : Fin 3, ch2Below n p (w.child i)
      ∧ ((19 / 20 : ℝ) ≤ ch2Below n p w ↔ purityBelow n p w ≤ 1 / 20)
      ∧ (19 / 20 : ℝ) ≤ ch2Below 3 (fun _ => 1 / 3 ^ 3) (TWord.mk []) :=
  ⟨purityBelow_additive n p w hw, ch2Below_defect n p w hw,
   ch2Below_not_coherent n p w hw, gate_iff_purity_section n p w,
   ch2_gate_attained_at_depth_three⟩

end TWord

end PrincipiaTractalis.FractalSite

/-! ## Verification -/
#print axioms PrincipiaTractalis.FractalSite.TWord.purityBelow_additive
#print axioms PrincipiaTractalis.FractalSite.TWord.purityBelow_uniform
#print axioms PrincipiaTractalis.FractalSite.TWord.ch2Below_defect
#print axioms PrincipiaTractalis.FractalSite.TWord.ch2Below_not_coherent
#print axioms PrincipiaTractalis.FractalSite.TWord.gate_iff_purity_section
#print axioms PrincipiaTractalis.FractalSite.TWord.gate_crossed_at_depth_three
#print axioms PrincipiaTractalis.FractalSite.TWord.ch2_gate_attained_at_depth_three
#print axioms PrincipiaTractalis.FractalSite.TWord.ch2_gate_on_the_site
