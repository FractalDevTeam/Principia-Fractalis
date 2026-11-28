/-
# The Chern-Weil form and the entanglement form share no domain, and the
# matrix form carries no Chern-Weil information

**Date**: 2026-11-28 (Legion). Joins `ChernWeilDegree4SignIndefinite_2026_11_26`
to `Ch2FormsAgreeOnDensityShape_2026_11_26`, the two halves shipped two days
ago, and reports that the natural join is **obstructed**.

## The chain this is about, and the one link that was missing

`PF/LambdaEffFromAction.lean` records the fact that makes the dark-energy
mechanism possible at all: of the five quantities the corpus calls `ch_2`,
**exactly one** can appear in a covariant local action. `Tr(F /\ F)` *is* the
Pontryagin density, so `phi . ch_2` is the standard axion coupling --- local,
gauge-invariant, already a top form. Its own table is explicit that the
alternative cannot play that role:

| form | what it is | admissible in the action? |
| Chern-Weil `(1/8 pi^2)Tr(F /\ F)` | a local 4-form on the base | **yes** |
| entanglement `1 - Tr(rho^2)` | a nonlinear functional of the *state* | no |

But the entanglement form is the one the churn / EEG programme measures, and
the one the `0.95` gate was assigned to by the 2026-10-05 settlement. So the
mechanism is sourced by one quantity and tested by another, and the chain
needs a link between them:

    Chern-Weil `pf(theta)`   <-- MISSING LINK -->   matrix form `ch2Matrix(W)`
                                        ||  proved 2026-11-26
                                        \/
                             entanglement form `1 - Tr(rho^2)`

`Ch2FormsAgreeOnDensityShape_2026_11_26` proved the **lower** half:
`matrix_form_eq_entanglement_form_scaled` identifies the matrix form with the
entanglement form, up to a strictly monotone Moebius reparametrisation, on a
**symmetric trace-one** argument. So only the upper link was owed, and that
file says so in its own words: it "does not touch the Chern-Weil form".

## What this file proves: the upper link is obstructed, two ways

**(1) The two hypothesis classes intersect only at `0`, where neither
theorem applies.** The Chern-Weil invariant is pinned on **skew** matrices
(`theta^T = -theta`); the identification above needs **symmetric**
(`W^T = W`) with `Tr W = 1`. A matrix that is both is its own negative, hence
zero (`skew_and_symm_imp_zero`), and `Tr 0 = 0` is not `1`
(`no_density_shape_is_skew`). The intersection also has `frobSq = 0`
(`frobSq_eq_zero_on_the_overlap`), so `ch2Matrix` is `0/0` there and the
identification's own `0 < frobSq W` hypothesis fails too. There is therefore
no matrix on which both halves of the chain can be evaluated.

**(2) Worse, and this is the sharp statement: on the Chern-Weil class the
matrix form is a CONSTANT.** For every skew `W` with nonzero Frobenius norm,
`ch2Matrix W = -1/2` identically (`ch2Matrix_eq_neg_half_of_skew`), because
skew matrices are traceless and satisfy `Tr(W^2) = -||W||_F^2`. Meanwhile
`pf` attains **every real value** on that same class (`pf_surjective`,
2026-11-26). A surjection cannot factor through a constant, so

  **`pf_is_not_a_function_of_ch2Matrix`** --- there is **no** function
  `g : R -> R` with `pf theta = g (ch2Matrix theta)` for all nonzero skew
  `theta`.

So the obstruction is not merely that the domains miss each other. Even where
`ch2Matrix` *is* defined on Chern-Weil data it carries **zero** information
about the Chern-Weil invariant. The two witnesses are the book's own
`e_12 ± e_34`: same determinant, same `ch2Matrix` (both `-1/2`), opposite
`pf` (`+1` and `-1`).

**(3) And the converse direction holds for an empty reason**, stated so that
(2) is not misread as "the two are unrelated". `ch2Matrix` *is* trivially a
function of `pf` on the skew class --- witnessed by the constant function
(`ch2Matrix_is_trivially_a_function_of_pf`). That asymmetry is the content:
one direction is impossible, the other is vacuous, and neither is a link.
For contrast, `matrix_form_is_not_constant_on_density_class` records that the
matrix form does separate states on the density class, so its constancy is a
fact about the skew class and not about the formula being degenerate
everywhere.

## Scope, stated exactly

**This does NOT prove that no bridge between the two forms exists.** Both `pf`
and `ch2Matrix` are formally total on `4 x 4` matrices; what is proved is about
the **hypothesis classes the two existing identification theorems require**,
which are the classes on which each form means what the physics needs it to
mean. A bridge by a *map* --- some `rho` sending a skew curvature `theta` to a
density-shaped `rho(theta)` --- is **not** excluded by anything here, and
asserting otherwise would be the error `feedback_impossibility_vs_absence`
names.

What this does establish is where such a map would have to carry its weight.
By (1) the map cannot be an inclusion, a restriction, or the identity: the
classes are disjoint. By (2) it cannot recover the Chern-Weil invariant from
the matrix form's *value*, so the information has to be carried by the map
itself and not by either form. The free function `ch_2(a)` that the cosmology
route map identifies as the dark-energy mechanism's entire fitting freedom is
therefore now **named**: it is this missing map, and it is the load-bearing
open object, not a normalisation choice.

Nothing here is withdrawn, renamed or weakened. Nothing is claimed about
physics: these are theorems about two formulas and the classes they live on.
The sign and normaliser questions for the Chern-Weil form remain exactly where
`ChernWeilDegree4SignIndefinite_2026_11_26` left them.

**Negative control.** Replacing `thetaMinus` by `thetaPlus` in
`pf_is_not_a_function_of_ch2Matrix` must break the build: with equal witnesses
there is no contradiction to derive.
-/

import PF.ChernWeilDegree4SignIndefinite_2026_11_26
import PF.Ch2FormsAgreeOnDensityShape_2026_11_26
import Mathlib.LinearAlgebra.Matrix.Symmetric

set_option autoImplicit false

namespace PrincipiaTractalis.Ch2ChernWeilJoin

open Matrix
open PrincipiaTractalis.ChernWeilDegree4Sign
open PrincipiaTractalis.Cosmology.VortexCavitationBridge
open PrincipiaTractalis.Ch2FormsAgree

/-! ## §1 The two hypothesis classes intersect only at zero

Stated for an arbitrary finite index type, not just `Fin 4`: the obstruction is
not a feature of dimension four. `IsSkew` of the Chern-Weil module is
definitionally `W^T = -W`, so these apply to it directly.
-/

variable {n : Type*}

/-- Entrywise skew relation, for an arbitrary index type. The `Fin 4` case is
    `skew_apply` upstream. -/
theorem skew_apply_gen {W : Matrix n n ℝ} (hskew : W.transpose = -W) (i j : n) :
    W j i = -W i j := by
  have h := congrFun (congrFun hskew i) j
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using h

/-- **★ A matrix that is both skew and symmetric is zero. ★** It equals its own
    negative. This is the whole obstruction in one line: the class on which the
    Chern-Weil invariant is pinned and the class on which the matrix form is the
    entanglement form meet only here. -/
theorem skew_and_symm_imp_zero {W : Matrix n n ℝ}
    (hskew : W.transpose = -W) (hsym : W.IsSymm) : W = 0 := by
  have h : W = -W := hsym.eq.symm.trans hskew
  ext i j
  have hij := congrFun (congrFun h i) j
  rw [Matrix.neg_apply] at hij
  simp only [Matrix.zero_apply]
  linarith

-- `Matrix.trace`, `frobSq` and `ch2Matrix` need a finite index type; the two
-- theorems above do not, so the instance enters only here rather than being
-- carried unused (which the `unusedSectionVars` linter correctly flags).
variable [Fintype n]

/-- **★ No density-shaped matrix is skew. ★** The identification of the matrix
    form with the entanglement form requires `Tr W = 1`; the single matrix in
    the intersection has trace `0`. So the two halves of the `ch_2` chain can be
    evaluated on no common argument. -/
theorem no_density_shape_is_skew :
    ¬ ∃ W : Matrix n n ℝ, W.transpose = -W ∧ W.IsSymm ∧ W.trace = 1 := by
  rintro ⟨W, hskew, hsym, htr⟩
  rw [skew_and_symm_imp_zero hskew hsym] at htr
  simp at htr

/-- And the identification's *other* hypothesis fails in the intersection too:
    the Frobenius norm vanishes, so `ch2Matrix` is `0/0` there. The overlap is
    not merely trace-wrong, it is outside the formula's domain of definition. -/
theorem frobSq_eq_zero_on_the_overlap {W : Matrix n n ℝ}
    (hskew : W.transpose = -W) (hsym : W.IsSymm) : frobSq W = 0 := by
  rw [skew_and_symm_imp_zero hskew hsym]
  unfold frobSq
  simp

/-! ## §2 On the Chern-Weil class the matrix form is a constant -/

/-- Skew matrices are traceless: `Tr W = Tr W^T = Tr(-W) = -Tr W`. -/
theorem trace_eq_zero_of_skew {W : Matrix n n ℝ} (hskew : W.transpose = -W) :
    W.trace = 0 := by
  have h : W.trace = -W.trace := by
    calc W.trace = W.transpose.trace := (Matrix.trace_transpose W).symm
      _ = (-W).trace := by rw [hskew]
      _ = -W.trace := Matrix.trace_neg W
  linarith

/-- **`Tr(W^2) = -||W||_F^2` for skew `W`** --- the exact mirror of
    `trace_mul_self_eq_frobSq_of_symm`, which gives `+` for symmetric `W`. This
    single sign is what makes the matrix form constant below. -/
theorem trace_mul_self_eq_neg_frobSq_of_skew {W : Matrix n n ℝ}
    (hskew : W.transpose = -W) : (W * W).trace = -frobSq W := by
  have hs := skew_apply_gen hskew
  rw [trace_mul_self]
  unfold frobSq
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs i j]
  ring

/-- **★ THE MATRIX FORM IS IDENTICALLY `-1/2` ON THE SKEW CLASS. ★** For every
    skew `W` with nonzero Frobenius norm. It therefore distinguishes nothing
    there and carries no information about `W` at all.

    This is the general theorem behind `ch2Matrix_pureRotation = -(1/2)`
    upstream, which exhibited the value at one `2 x 2` witness, and it sharpens
    `neg_half_le_ch2Matrix_of_trace_eq_zero`'s bound to an equality on this
    class. It is the exact counterpart of
    `matrix_form_const_on_symmetric_traceless`, which gives `+1/2` on the
    symmetric traceless class. -/
theorem ch2Matrix_eq_neg_half_of_skew {W : Matrix n n ℝ}
    (hskew : W.transpose = -W) (hp : 0 < frobSq W) : ch2Matrix W = -(1 / 2) := by
  have h : (2 : ℝ) * frobSq W ≠ 0 := by positivity
  unfold ch2Matrix
  rw [trace_mul_self_eq_neg_frobSq_of_skew hskew, trace_eq_zero_of_skew hskew,
    show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero, div_eq_iff h]
  ring

/-- Immediate: the matrix form cannot tell two skew matrices apart. -/
theorem ch2Matrix_const_on_skew {V W : Matrix n n ℝ}
    (hV : V.transpose = -V) (hVp : 0 < frobSq V)
    (hW : W.transpose = -W) (hWp : 0 < frobSq W) : ch2Matrix V = ch2Matrix W := by
  rw [ch2Matrix_eq_neg_half_of_skew hV hVp, ch2Matrix_eq_neg_half_of_skew hW hWp]

/-! ## §3 The impossibility, on the book's own two witnesses -/

theorem thetaPlus_isSkew : IsSkew thetaPlus := blockSkew_isSkew 1 1

theorem thetaMinus_isSkew : IsSkew thetaMinus := blockSkew_isSkew 1 (-1)

theorem frobSq_thetaPlus : frobSq thetaPlus = 4 := by
  unfold frobSq thetaPlus blockSkew skewOf
  simp [Fin.sum_univ_four]
  norm_num

theorem frobSq_thetaMinus : frobSq thetaMinus = 4 := by
  unfold frobSq thetaMinus blockSkew skewOf
  simp [Fin.sum_univ_four]
  norm_num

theorem frobSq_thetaPlus_pos : 0 < frobSq thetaPlus := by
  rw [frobSq_thetaPlus]; norm_num

theorem frobSq_thetaMinus_pos : 0 < frobSq thetaMinus := by
  rw [frobSq_thetaMinus]; norm_num

/-- The two witnesses agree on the matrix form. -/
theorem ch2Matrix_thetaPlus : ch2Matrix thetaPlus = -(1 / 2) :=
  ch2Matrix_eq_neg_half_of_skew thetaPlus_isSkew frobSq_thetaPlus_pos

theorem ch2Matrix_thetaMinus : ch2Matrix thetaMinus = -(1 / 2) :=
  ch2Matrix_eq_neg_half_of_skew thetaMinus_isSkew frobSq_thetaMinus_pos

/-- **★ Same matrix form, opposite Chern-Weil invariant. ★** The book's own
    witnesses `e_12 ± e_34`: both skew, both with Frobenius norm squared `4`,
    both with `ch2Matrix = -1/2`, and with `pf` equal to `+1` and `-1`. The
    matrix form provably cannot tell them apart; the Chern-Weil invariant
    separates them. -/
theorem witnesses_agree_on_matrix_form_and_differ_on_pf :
    ch2Matrix thetaPlus = ch2Matrix thetaMinus ∧ pf thetaPlus ≠ pf thetaMinus := by
  refine ⟨by rw [ch2Matrix_thetaPlus, ch2Matrix_thetaMinus], ?_⟩
  rw [pf_thetaPlus, pf_thetaMinus]
  norm_num

/-- **★ THE CHERN-WEIL INVARIANT IS NOT A FUNCTION OF THE MATRIX `ch_2`. ★**

    There is no `g : R -> R` with `pf theta = g (ch2Matrix theta)` for every
    nonzero skew `theta`. Since the matrix form IS the entanglement form up to a
    strictly monotone reparametrisation on the density class
    (`matrix_form_eq_entanglement_form_scaled`), the natural route from the
    action-admissible form to the measured one --- reading one off the other ---
    is closed.

    Not an absence argument: the two witnesses are exhibited and the
    contradiction is derived. -/
theorem pf_is_not_a_function_of_ch2Matrix :
    ¬ ∃ g : ℝ → ℝ, ∀ θ : Matrix (Fin 4) (Fin 4) ℝ,
        IsSkew θ → 0 < frobSq θ → pf θ = g (ch2Matrix θ) := by
  rintro ⟨g, hg⟩
  have h1 := hg thetaPlus thetaPlus_isSkew frobSq_thetaPlus_pos
  have h2 := hg thetaMinus thetaMinus_isSkew frobSq_thetaMinus_pos
  rw [pf_thetaPlus, ch2Matrix_thetaPlus] at h1
  rw [pf_thetaMinus, ch2Matrix_thetaMinus] at h2
  rw [← h1] at h2
  norm_num at h2

/-! ## §4 The converse holds, and holds for an empty reason -/

/-- **The other direction is vacuous**, recorded so that §3 is not misread as
    "the two quantities are unrelated". `ch2Matrix` *is* a function of `pf` on
    the skew class --- the constant function. One direction is impossible, the
    other carries no information, and neither is a link. -/
theorem ch2Matrix_is_trivially_a_function_of_pf :
    ∃ g : ℝ → ℝ, ∀ θ : Matrix (Fin 4) (Fin 4) ℝ,
      IsSkew θ → 0 < frobSq θ → ch2Matrix θ = g (pf θ) :=
  ⟨fun _ => -(1 / 2), fun _ hskew hp => ch2Matrix_eq_neg_half_of_skew hskew hp⟩

/-- For contrast: on the density class the matrix form **does** separate, so its
    constancy on the skew class is a fact about that class and not about the
    formula being degenerate everywhere. Immediate from
    `matrix_form_strictMono_in_purity`. -/
theorem matrix_form_is_not_constant_on_density_class {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    (1 / 2 - 1 / (2 * p)) ≠ (1 / 2 - 1 / (2 * q)) :=
  ne_of_lt (matrix_form_strictMono_in_purity hp hpq)

/-! ## §5 Capstone -/

/-- **★ THE CHERN-WEIL / ENTANGLEMENT JOIN IS OBSTRUCTED ON A SHARED DOMAIN. ★**

    Five conjuncts, every one proved above or upstream, none a hypothesis:
    the classes meet only at zero; no density-shaped matrix is skew; the matrix
    form is identically `-1/2` on the skew class; the Chern-Weil invariant is
    not a function of it there; and the Chern-Weil invariant is surjective on
    that same class, which is why the obstruction is sharp rather than
    incidental.

    Read with the docstring's scope note: this closes the *shared-domain* route,
    not every route. -/
theorem chern_weil_entanglement_join_is_obstructed :
    (∀ W : Matrix (Fin 4) (Fin 4) ℝ, W.transpose = -W → W.IsSymm → W = 0)
      ∧ (¬ ∃ W : Matrix (Fin 4) (Fin 4) ℝ,
            W.transpose = -W ∧ W.IsSymm ∧ W.trace = 1)
      ∧ (∀ W : Matrix (Fin 4) (Fin 4) ℝ,
            W.transpose = -W → 0 < frobSq W → ch2Matrix W = -(1 / 2))
      ∧ (¬ ∃ g : ℝ → ℝ, ∀ θ : Matrix (Fin 4) (Fin 4) ℝ,
            IsSkew θ → 0 < frobSq θ → pf θ = g (ch2Matrix θ))
      ∧ (∀ c : ℝ, ∃ θ : Matrix (Fin 4) (Fin 4) ℝ, IsSkew θ ∧ pf θ = c) :=
  ⟨fun _ hskew hsym => skew_and_symm_imp_zero hskew hsym,
   no_density_shape_is_skew,
   fun _ hskew hp => ch2Matrix_eq_neg_half_of_skew hskew hp,
   pf_is_not_a_function_of_ch2Matrix,
   pf_surjective⟩

/-! ## §6 Kernel receipts -/

#check @skew_and_symm_imp_zero
#check @no_density_shape_is_skew
#check @frobSq_eq_zero_on_the_overlap
#check @trace_mul_self_eq_neg_frobSq_of_skew
#check @ch2Matrix_eq_neg_half_of_skew
#check @ch2Matrix_const_on_skew
#check @witnesses_agree_on_matrix_form_and_differ_on_pf
#check @pf_is_not_a_function_of_ch2Matrix
#check @ch2Matrix_is_trivially_a_function_of_pf
#check @matrix_form_is_not_constant_on_density_class
#check @chern_weil_entanglement_join_is_obstructed

#print axioms skew_and_symm_imp_zero
#print axioms no_density_shape_is_skew
#print axioms frobSq_eq_zero_on_the_overlap
#print axioms trace_mul_self_eq_neg_frobSq_of_skew
#print axioms ch2Matrix_eq_neg_half_of_skew
#print axioms ch2Matrix_const_on_skew
#print axioms witnesses_agree_on_matrix_form_and_differ_on_pf
#print axioms pf_is_not_a_function_of_ch2Matrix
#print axioms ch2Matrix_is_trivially_a_function_of_pf
#print axioms matrix_form_is_not_constant_on_density_class
#print axioms chern_weil_entanglement_join_is_obstructed

end PrincipiaTractalis.Ch2ChernWeilJoin
