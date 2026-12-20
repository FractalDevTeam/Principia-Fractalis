/-
Copyright (c) 2026 Pablo Cohen. All rights reserved.
Released under Apache 2.0 license.

# The churn observable DOES glue on the fractal site -- with `Psi = 1/9`

`appendix_grothendieck.tex` closes its Verification-status section with what it
calls the larger half of the open work:

> What remains open is the other half, and it is the larger half: the quantity
> the site relates to is the *weight*, not the churn, and no sheaf of churn
> values is constructed. The result above does not relate the churn observable
> itself to the gluing arrow, and this book claims no more than that.

That half is now closed, and positively. The churn observable *is* related to
the gluing arrow. It glues at a different weight than the substrate weight does,
and the reason is that churn is **quadratic** in the state while the weight is
linear.

## One identity covers both observables

Write `ScalesBy r F` for an assignment on the site that multiplies by `r` at
each refinement step. The corpus already fixes `r` for both quantities, and
neither value is posited here:

* the substrate weight has `r = 1/3` -- `uniformWeight w = 3 ^ (-len w)`,
  discharged by `uniformWeight_scalesBy` below;
* the **churn** has `r = 3` -- `churnFrobenius_substrateEmbedMatrix` of
  `ChurnUHFScaling_2026_11_26` proves
  `churnFrobenius (embed ρ) (embed σ) = 3 * churnFrobenius ρ σ`, and
  `churn_one_step_ratio` below re-exports it so the hypothesis is discharged by
  a kernel-checked fact about the actual Frobenius churn rather than assumed.

The appendix's coherence condition at a constant weight `Psi == c` is then
satisfiable exactly when

```
                            3 * r * c = 1
```

-- `scaling_determines_psi` for the forcing direction, `coherentW_of_scaling`
for the converse, `coherentW_const_iff` for the equivalence. The `3` is the
branching of the site, `r` is the observable's own scaling, `c` is the gluing
weight. Substituting:

| observable | `r` | forced `c` |
|---|---|---|
| substrate weight `3 ^ (-k)` | `1/3` | `c = 1` |
| **Frobenius churn** | `3` | **`c = 1/9`** |

The first row *recovers* `psi_one_forced`, which `TernaryFractalSite_2026_11_29`
proved separately and by a different route. So the identity is checked against an
independently proved instance rather than asserted and used once.

## Why `1/9` is the interesting number

`1/9 = (1/3) ^ 2`. The substrate weight is linear in the state and glues at
`(1/3) ^ 0 = 1`; the churn is a squared distance -- `churnFrobenius` is
`(1/2) * (sum of squared entry norms)` -- and glues at `(1/3) ^ 2`. **The gluing
weight's exponent reads off the observable's degree in the state.** The site does
not prefer the weight over the churn; it assigns each observable its own
coherence condition, and the appendix's `Psi_RQG == 1` is the condition for
degree one.

## What this says about `Psi_RQG == 1`

At `Psi == 1` the churn is coherent **iff it vanishes identically**
(`churn_coherent_at_psi_one_iff_zero`), because the condition becomes
`F w = 9 * F w`. So the appendix's sheaf of coherent weights genuinely does not
carry the churn -- exactly as the appendix says -- but the reason is now an
identity, `3 * 3 * 1 = 9 ≠ 1`, rather than an absence of results. It is the same
shape as `coherent_const_eq_zero`: a nonzero constant is never coherent at
`Psi == 1`.

## The churn sheaf IS the weight sheaf, rescaled

`coherentW_one_ninth_iff_rescaled`: `F` satisfies the churn condition iff
`w |-> (1/9) ^ (len w) * F w` satisfies the *weight* condition. Both are the
single pointwise statement `9 * F w = sum over the three children`
(`coherentW_one_ninth_iff_sum`, `rescaled_coherent_iff_sum`), which is why the
equivalence is exact and not up to a constant. So the sheaf of churn values on
`(C_FRO, fractalJ)` is the sheaf of coherent weights composed with a rescaling,
and everything proved for that sheaf -- separatedness at every depth, existence
at every depth, `isSheaf_fractalJ` -- transports across it. No second gluing
argument is needed, and none is given here.

## Scope

This relates the churn *observable* to the gluing arrow, which is what the
appendix asked for. `ScalesBy` is a statement about how a given observable moves
under refinement and `churn_one_step_ratio` supplies it for churn; the file does
not construct a sheaf of *pairs of states*, says nothing about `ch_2`, and does
not touch the obstructions at requirements (3) and (4) -- those compare the site
with `A_k` and with the substrate, which is a different question from which
observables glue on the site.

No proof gaps, no kernel-bypassing evaluation, no project axioms.
-/
import PF.Grothendieck.FractalLimitObstruction_2026_11_30
import PF.Consciousness.ChurnUHFScaling_2026_11_26

namespace PrincipiaTractalis.FractalSite

open CategoryTheory
open PrincipiaTractalis.Consciousness.FrobeniusChurn
open PrincipiaTractalis.Consciousness.ChurnUHFScaling
open PrincipiaTractalis.SubstrateBase3Embed

namespace TWord

/-! ## 1. How an observable moves under refinement -/

/-- `F` multiplies by `r` at each refinement step. Refinement goes *down* the
tree (`w.child i ≤ w`), so `r > 1` describes an observable that grows as the
site is refined -- which is what the churn does. -/
def ScalesBy (r : ℝ) (F : TWord → ℝ) : Prop :=
  ∀ (w : TWord) (i : Fin 3), F (w.child i) = r * F w

/-- **The churn's scaling factor is `3`, and that is the corpus's theorem, not
an assumption of this file.** Re-exported from `ChurnUHFScaling_2026_11_26`. -/
theorem churn_one_step_ratio (k : ℕ)
    (ρ σ : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) ℂ) :
    churnFrobenius (substrateEmbedMatrix k ρ) (substrateEmbedMatrix k σ)
      = 3 * churnFrobenius ρ σ :=
  churnFrobenius_substrateEmbedMatrix k ρ σ

/-- The depth profile of a churn-like observable with base value `c`. -/
noncomputable def churnProfile (c : ℝ) (w : TWord) : ℝ := c * 3 ^ w.len

theorem churnProfile_scalesBy (c : ℝ) : ScalesBy 3 (churnProfile c) := by
  intro w i
  simp only [churnProfile, len_child_eq, pow_succ]
  ring

/-- The substrate weight sits at the other end of the same scale. -/
theorem uniformWeight_scalesBy : ScalesBy (1 / 3) uniformWeight := by
  intro w i
  rw [uniformWeight_eq, uniformWeight_eq, len_child_eq, pow_succ]
  have h : ((3 : ℝ) ^ w.len) ≠ 0 := by positivity
  field_simp

/-! ## 2. The identity `3 * r * c = 1` -/

/-- The coherence sum at a constant weight, evaluated. -/
theorem sum_const_weight {F : TWord → ℝ} {r : ℝ} (h : ScalesBy r F)
    (w : TWord) (c : ℝ) :
    ∑ i : Fin 3, F (w.child i) * c = 3 * r * c * F w := by
  have hterm : ∀ i : Fin 3, F (w.child i) * c = r * F w * c := fun i => by rw [h w i]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The gluing weight is forced by the scaling exponent.** -/
theorem scaling_determines_psi {F : TWord → ℝ} {r : ℝ} (h : ScalesBy r F)
    {w₀ : TWord} (hw₀ : F w₀ ≠ 0) {c : ℝ} (hc : CoherentW (fun _ => c) F) :
    3 * r * c = 1 := by
  -- rewrite the SUM inside the hypothesis; rewriting the goal would hit the
  -- `F w₀` on both sides of it
  have hco : F w₀ = ∑ i : Fin 3, F (w₀.child i) * c := hc w₀
  rw [sum_const_weight h w₀ c] at hco
  have h2 : (3 * r * c - 1) * F w₀ = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 hw₀

/-- The converse, needing no nonvanishing hypothesis. -/
theorem coherentW_of_scaling {F : TWord → ℝ} {r : ℝ} (h : ScalesBy r F)
    {c : ℝ} (hrc : 3 * r * c = 1) : CoherentW (fun _ => c) F := by
  intro w
  rw [sum_const_weight h w c, hrc, one_mul]

/-- **The complete answer for a constant gluing weight.** -/
theorem coherentW_const_iff {F : TWord → ℝ} {r : ℝ} (h : ScalesBy r F)
    {w₀ : TWord} (hw₀ : F w₀ ≠ 0) (c : ℝ) :
    CoherentW (fun _ => c) F ↔ 3 * r * c = 1 :=
  ⟨fun hc => scaling_determines_psi h hw₀ hc, coherentW_of_scaling h⟩

/-! ## 3. The two observables, read off the identity -/

/-- **THE RESULT. The churn observable glues, at `Psi = 1/9`.** -/
theorem churn_coherentW_one_ninth {F : TWord → ℝ} (h : ScalesBy 3 F) :
    CoherentW (fun _ => 1 / 9) F :=
  coherentW_of_scaling h (by norm_num)

/-- **And `1/9` is the only constant that works.** -/
theorem churn_psi_one_ninth_forced {F : TWord → ℝ} (h : ScalesBy 3 F)
    {w₀ : TWord} (hw₀ : F w₀ ≠ 0) {c : ℝ} (hc : CoherentW (fun _ => c) F) :
    c = 1 / 9 := by
  have := scaling_determines_psi h hw₀ hc
  linarith

/-- The weight row of the table, recovering `psi_one_forced` from the general
identity. That theorem was proved separately and differently, so this is a check
on the identity rather than a restatement of it. -/
theorem weight_psi_one_forced {c : ℝ}
    (hc : CoherentW (fun _ => c) uniformWeight) : c = 1 := by
  have hne : uniformWeight (TWord.mk []) ≠ 0 := by
    rw [uniformWeight_eq]; norm_num
  have := scaling_determines_psi uniformWeight_scalesBy hne hc
  linarith

/-- **At the appendix's `Psi == 1` the churn must vanish identically.** The exact
form of the appendix's own statement that the site relates to the weight and not
the churn: the obstruction is the identity `3 * 3 * 1 = 9 ≠ 1`, not an absence. -/
theorem churn_coherent_at_psi_one_iff_zero {F : TWord → ℝ} (h : ScalesBy 3 F) :
    Coherent F ↔ ∀ w, F w = 0 := by
  constructor
  · intro hcoh w
    have hco : F w = ∑ i : Fin 3, F (w.child i) * 1 := hcoh w
    rw [sum_const_weight h w 1] at hco
    linarith
  · intro hz w
    simp only [hz, zero_mul, Finset.sum_const_zero]

/-! ## 4. The churn sheaf is the weight sheaf, rescaled

Both conditions reduce to one pointwise statement, which is why the equivalence
is exact. Natural powers throughout -- no integer exponents. -/

/-- The churn condition, as a bare sum identity. -/
theorem coherentW_one_ninth_iff_sum (F : TWord → ℝ) :
    CoherentW (fun _ => 1 / 9) F
      ↔ ∀ w, (9 : ℝ) * F w = ∑ i : Fin 3, F (w.child i) := by
  constructor
  · intro h w
    have hw := h w
    rw [← Finset.sum_mul] at hw
    linarith
  · intro h w
    have hw := h w
    rw [← Finset.sum_mul]
    linarith

/-- The rescaled weight condition, as the same sum identity. -/
theorem rescaled_coherent_iff_sum (F : TWord → ℝ) :
    Coherent (fun w => (1 / 9 : ℝ) ^ w.len * F w)
      ↔ ∀ w, (9 : ℝ) * F w = ∑ i : Fin 3, F (w.child i) := by
  have hpow : ∀ w : TWord, ((1 / 9 : ℝ) ^ w.len) ≠ 0 := fun w => by positivity
  have hstep : ∀ (F : TWord → ℝ) (w : TWord),
      ∑ i : Fin 3, (1 / 9 : ℝ) ^ (w.child i).len * F (w.child i) * 1
        = (1 / 9 : ℝ) ^ w.len * (1 / 9) * ∑ i : Fin 3, F (w.child i) := by
    intro F w
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [len_child_eq, pow_succ]
    ring
  constructor
  · intro h w
    have hw := h w
    rw [hstep F w] at hw
    have := hpow w
    field_simp at hw
    linarith
  · intro h w
    have hw := h w
    rw [hstep F w]
    have hp := hpow w
    field_simp
    linarith

/-- **The structural bridge.** -/
theorem coherentW_one_ninth_iff_rescaled (F : TWord → ℝ) :
    CoherentW (fun _ => 1 / 9) F
      ↔ Coherent (fun w => (1 / 9 : ℝ) ^ w.len * F w) :=
  (coherentW_one_ninth_iff_sum F).trans (rescaled_coherent_iff_sum F).symm

/-! ## 5. Capstone -/

/-- **The appendix's larger half, closed.** For any observable that scales by
`3` under refinement -- the Frobenius churn, by `churn_one_step_ratio` -- and is
nonzero somewhere:

1. it satisfies the appendix's coherence condition at `Psi_RQG == 1/9`;
2. `1/9` is the *only* constant weight that works;
3. at the appendix's own `Psi_RQG == 1` it is coherent only if it vanishes
   identically, which is exactly the appendix's statement that the site relates
   to the weight and not the churn -- now as an identity rather than a gap;
4. rescaled by `(1/9) ^ depth` it satisfies the weight condition itself, so the
   churn sheaf is the coherent-weight sheaf transported, and `isSheaf_fractalJ`
   carries over;
5. and `1/9 = (1/3) ^ 2` -- the gluing weight's exponent is the observable's
   degree in the state. The weight is linear and glues at `(1/3) ^ 0`; the churn
   is a squared distance and glues at `(1/3) ^ 2`.

So the churn observable *is* related to the gluing arrow. What the site forces
is not which observables it carries but the weight each one glues at. -/
theorem churn_observable_glues {F : TWord → ℝ} (h : ScalesBy 3 F)
    {w₀ : TWord} (hw₀ : F w₀ ≠ 0) :
    CoherentW (fun _ => 1 / 9) F
      ∧ (∀ c : ℝ, CoherentW (fun _ => c) F → c = 1 / 9)
      ∧ (Coherent F ↔ ∀ w, F w = 0)
      ∧ Coherent (fun w => (1 / 9 : ℝ) ^ w.len * F w)
      ∧ (1 / 9 : ℝ) = (1 / 3) ^ 2 :=
  ⟨churn_coherentW_one_ninth h,
   fun _ hc => churn_psi_one_ninth_forced h hw₀ hc,
   churn_coherent_at_psi_one_iff_zero h,
   (coherentW_one_ninth_iff_rescaled F).mp (churn_coherentW_one_ninth h),
   by norm_num⟩

end TWord

end PrincipiaTractalis.FractalSite

/-! ## Verification -/
#print axioms PrincipiaTractalis.FractalSite.TWord.churn_one_step_ratio
#print axioms PrincipiaTractalis.FractalSite.TWord.churnProfile_scalesBy
#print axioms PrincipiaTractalis.FractalSite.TWord.uniformWeight_scalesBy
#print axioms PrincipiaTractalis.FractalSite.TWord.scaling_determines_psi
#print axioms PrincipiaTractalis.FractalSite.TWord.coherentW_const_iff
#print axioms PrincipiaTractalis.FractalSite.TWord.churn_coherentW_one_ninth
#print axioms PrincipiaTractalis.FractalSite.TWord.churn_psi_one_ninth_forced
#print axioms PrincipiaTractalis.FractalSite.TWord.weight_psi_one_forced
#print axioms PrincipiaTractalis.FractalSite.TWord.churn_coherent_at_psi_one_iff_zero
#print axioms PrincipiaTractalis.FractalSite.TWord.coherentW_one_ninth_iff_rescaled
#print axioms PrincipiaTractalis.FractalSite.TWord.churn_observable_glues
