/-
# Beta-Reality Forces Rational α — discharging a docstring into the kernel

★ 2026-12-16 ★

## Why this file exists

`WeightedDigitalSumGeneratingFunction.lean` (2026-06-06) proves, axiom-free,

    `betaIm_zero_iff : betaIm α = 0 ↔ sin (π·α) = 0 ∨ cos (π·α) = -1/2`

and `bare_route_structural_finding` restates the forward direction. Both are
in `PF.lean`'s closure with oleans on the warm tree. **That part is done and
this file does not redo it.**

What is NOT in the kernel is everything those files assert *in their
docstrings* beyond those statements:

  * `bare_route_structural_finding`'s docstring: "(i) `sin(π·α) = 0` — forces
    `α` to be an integer; (ii) `cos(π·α) = -1/2` — forces `α = 2/3 + 2k` or
    `α = 4/3 + 2k` ... Neither sub-case includes `α = √2` (irrational) or
    `α = φ + 1/4` (irrational)."
  * `AlphaLayerSeparation.lean`'s prose: the bare route "forces `α ∈ ℚ`, which
    excludes every member of the twisted triple."

Those three steps — integrality, the 2/3-4/3 classification, and the exclusion
of the two α-values — are the load-bearing ones for the layer-separation
capstone, and they are currently comment text citing a theorem whose statement
does not contain them. This file states and proves them.

## What this file adds

NECESSARY DIRECTION (the exclusions, now theorems not prose):
  * `sin_pi_mul_eq_zero_iff`      : `sin (π·α) = 0 ↔ ∃ n : ℤ, α = n`
  * `cos_pi_mul_eq_neg_half_imp`  : `cos (π·α) = -1/2 → ∃ k : ℤ, 3*α = 2*k`
  * `betaIm_zero_imp_three_mul_int` : `betaIm α = 0 → ∃ m : ℤ, 3*α = m`
  * `irrational_imp_betaIm_ne_zero` : `Irrational α → betaIm α ≠ 0`
  * `betaIm_sqrt_two_ne_zero`, `betaIm_alphaNP_ne_zero`

SUFFICIENT DIRECTION (the positive half — absent corpus-wide before this file):
  * `betaIm_intCast_eq_zero` : `betaIm (n : ℤ) = 0`
  * `betaIm_one_eq_zero`     : α_Poincaré = 1 SATISFIES the criterion
  * `betaIm_two_eq_zero`     : α_YM = 2 SATISFIES the criterion

## A correction carried in this file

An earlier pass of mine recorded "reality at every truncation K forces α ∈ ℤ".
That is FALSE and is not stated here. On the `cos (π·α) = -1/2` branch
`β = 0`, and `0 ^ K = 0` is real for every `K`, so the second branch survives
all truncations. The correct necessary condition is `3·α ∈ ℤ`, which both
branches satisfy and which is what `betaIm_zero_imp_three_mul_int` states.
The criterion's solution set is `ℤ ∪ ({2/3, 4/3} + 2ℤ)`, not `ℤ`.

## Scope — what this does NOT say

It does NOT close the framework's reduction to `16α² − 24α − 11 = 0`, and it
does NOT say that reduction is impossible. It closes the BARE generating-
function route only, which `WeightedDigitalSumGeneratingFunction` already
identified as the wrong locus; the fractal-metric kernel
`V_P(x,y) = Σ a^{-n} cos(π·α^n·d(x,y))`, with `α^n` INSIDE the cosine, is a
different object and is untouched here. In particular no transcendence
argument against that route is asserted: a sum of transcendentals may be
algebraic.

It also says nothing about the PROVENANCE of α_P and α_NP, which are measured
values. A derivation gap is not a provenance defect.

## Axiom budget

Target: zero project axioms, `[propext, Classical.choice, Quot.sound]`.

## VERIFICATION STATUS

**ELABORATED 2026-12-16, zero errors, zero warnings.** Checked with direct
`lean` (NOT lake) against the warm olean tree at
`/Storage 2TB/home/xluxx/Principia-Fractalis-ACTIVE/PF_Lean4_Code` on
192.168.0.94, toolchain `leanprover/lean4:v4.24.0-rc1` commit
`919e297292280cdb27598edd4e03437be5850221`; 4.46 s wall, 2.37 GB peak RSS.
All eleven theorems report

    depends on axioms: [propext, Classical.choice, Quot.sound]

per the `#print axioms` block in §8. Zero project axioms, zero `sorry`,
zero `admit`.

It is deliberately **not yet imported by `PF.lean`**: a multi-day
`lake build PFClosure` has been in flight on the verification box since
2026-12-09 and adding an import would change that build's target. The import
line is the only remaining step, and it belongs after that build reports.
-/

import PF.TuringEncoding.WeightedDigitalSumGeneratingFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Irrational

namespace PrincipiaTractalis.TuringEncoding

open Real

/-! ## §1 — The sine branch: integrality -/

/-- **`sin (π·α) = 0 ↔ α` is an integer.**  This is step (i) of
    `bare_route_structural_finding`'s docstring, which that theorem does not
    state. -/
theorem sin_pi_mul_eq_zero_iff (α : ℝ) :
    Real.sin (Real.pi * α) = 0 ↔ ∃ n : ℤ, α = (n : ℝ) := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    -- hn : (n : ℝ) * π = π * α.  Cancel π on the left; there is no division
    -- here, which is why `field_simp` had nothing to do.
    have h' : Real.pi * α = Real.pi * (n : ℝ) := by rw [← hn]; ring
    exact mul_left_cancel₀ hpi h'
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-! ## §2 — The cosine branch: `3α` is an even integer

The classification `α ∈ {2/3, 4/3} + 2ℤ` is obtained without any
`cos`-inversion lemma, via the triple-angle identity: at `cos θ = -1/2`,
`cos 3θ = 4(-1/2)³ - 3(-1/2) = -1/2 + 3/2 = 1`. -/

/-- **`cos (π·α) = -1/2 → 3·α` is an even integer.**  Step (ii) of the
    docstring, now a theorem. -/
theorem cos_pi_mul_eq_neg_half_imp (α : ℝ) (h : Real.cos (Real.pi * α) = -1/2) :
    ∃ k : ℤ, 3 * α = 2 * (k : ℝ) := by
  have h3 : Real.cos (3 * (Real.pi * α)) = 1 := by
    rw [Real.cos_three_mul, h]; norm_num
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h3
  refine ⟨n, ?_⟩
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  -- hn : (n : ℝ) * (2 * π) = 3 * (π * α)
  have : (n : ℝ) * 2 * Real.pi = 3 * α * Real.pi := by linarith [hn]
  have := mul_right_cancel₀ hpi this
  linarith [this]

/-! ## §3 — The combined necessary condition -/

/-- **`betaIm α = 0 → 3·α ∈ ℤ`.**  The union of the two branches. This is the
    tight necessary condition; it is NOT `α ∈ ℤ`, because the cosine branch
    contributes `2/3` and `4/3` mod 2. -/
theorem betaIm_zero_imp_three_mul_int (α : ℝ) (h : betaIm α = 0) :
    ∃ m : ℤ, 3 * α = (m : ℝ) := by
  rcases (betaIm_zero_iff α).mp h with hs | hc
  · obtain ⟨n, rfl⟩ := (sin_pi_mul_eq_zero_iff α).mp hs
    exact ⟨3 * n, by push_cast; ring⟩
  · obtain ⟨k, hk⟩ := cos_pi_mul_eq_neg_half_imp α hc
    exact ⟨2 * k, by push_cast; linarith [hk]⟩

/-- **The criterion forces `α` rational.**  The statement
    `AlphaLayerSeparation.lean` makes in prose. -/
theorem betaIm_zero_imp_not_irrational (α : ℝ) (h : betaIm α = 0) :
    ¬ Irrational α := by
  obtain ⟨m, hm⟩ := betaIm_zero_imp_three_mul_int α h
  intro hirr
  have : α = ((m : ℚ) / 3 : ℚ) := by push_cast; linarith [hm]
  exact (hirr ⟨(m : ℚ) / 3, this.symm⟩)

/-- **Contrapositive: an irrational `α` never satisfies the criterion.** -/
theorem irrational_imp_betaIm_ne_zero (α : ℝ) (h : Irrational α) :
    betaIm α ≠ 0 := fun hz => betaIm_zero_imp_not_irrational α hz h

/-! ## §4 — The two α-values, excluded as theorems rather than as prose -/

/-- **α_P = √2 does not satisfy the reality criterion.** -/
theorem betaIm_sqrt_two_ne_zero : betaIm (Real.sqrt 2) ≠ 0 :=
  irrational_imp_betaIm_ne_zero _ irrational_sqrt_two

/-- **α_NP = φ + 1/4 does not satisfy the reality criterion.**
    `φ + 1/4 = 3/4 + (1/2)·√5`, irrational since `√5` is. -/
theorem betaIm_alphaNP_ne_zero :
    betaIm ((1 + Real.sqrt 5) / 2 + 1/4) ≠ 0 := by
  refine irrational_imp_betaIm_ne_zero _ ?_
  have h5 : Irrational (Real.sqrt 5) := (Nat.prime_five).irrational_sqrt
  have : ((1 + Real.sqrt 5) / 2 + 1/4) = (3/4 : ℚ) + (1/2 : ℚ) * Real.sqrt 5 := by
    push_cast; ring
  rw [this]
  exact ((h5.ratCast_mul (by norm_num)).ratCast_add _)

/-! ## §5 — The SUFFICIENT direction: which α DO satisfy it

Absent corpus-wide before this file. The corpus had only the exclusions. -/

/-- **Every integer `α` satisfies the reality criterion.** -/
theorem betaIm_intCast_eq_zero (n : ℤ) : betaIm ((n : ℝ)) = 0 := by
  rw [reality_criterion]
  have : Real.sin (Real.pi * (n : ℝ)) = 0 :=
    (sin_pi_mul_eq_zero_iff _).mpr ⟨n, rfl⟩
  rw [this]; ring

/-- **α_Poincaré = 1 satisfies the criterion.** -/
theorem betaIm_one_eq_zero : betaIm 1 = 0 := by
  have := betaIm_intCast_eq_zero 1
  norm_num at this
  exact this

/-- **α_YM = 2 satisfies the criterion.** -/
theorem betaIm_two_eq_zero : betaIm 2 = 0 := by
  have := betaIm_intCast_eq_zero 2
  norm_num at this
  exact this

/-! ## §6 — What the criterion's solution set actually is -/

/-- **The criterion holds at `α` iff `α ∈ ℤ` or `3α` is an even integer
    arising from the cosine branch.**  Recorded so that no later reading
    contracts the solution set to `ℤ`: the `2/3` and `4/3` points are genuine
    solutions, at which `β = 0` and the generating function vanishes
    identically — degenerate, but admitted by the criterion as stated. -/
theorem betaIm_zero_iff_branches (α : ℝ) :
    betaIm α = 0 ↔ ((∃ n : ℤ, α = (n : ℝ)) ∨ Real.cos (Real.pi * α) = -1/2) := by
  rw [betaIm_zero_iff]
  constructor
  · rintro (hs | hc)
    · exact Or.inl ((sin_pi_mul_eq_zero_iff α).mp hs)
    · exact Or.inr hc
  · rintro (hn | hc)
    · exact Or.inl ((sin_pi_mul_eq_zero_iff α).mpr hn)
    · exact Or.inr hc

/-! ## §7 — Referee scope -/

/-- **Referee scope.** This file discharges three docstring claims of
    `WeightedDigitalSumGeneratingFunction` and `AlphaLayerSeparation` into the
    kernel, and adds the sufficient direction. It closes the BARE route only.
    It makes no claim about the fractal-metric kernel route, about
    `16α² − 24α − 11 = 0` being underivable, or about the provenance of the
    measured α-values. -/
theorem BetaRealityForcesRationalAlpha_RefereeScope : True := trivial

/-! ## §8 — Axiom bar -/

#print axioms PrincipiaTractalis.TuringEncoding.sin_pi_mul_eq_zero_iff
#print axioms PrincipiaTractalis.TuringEncoding.cos_pi_mul_eq_neg_half_imp
#print axioms PrincipiaTractalis.TuringEncoding.betaIm_zero_imp_three_mul_int
#print axioms PrincipiaTractalis.TuringEncoding.betaIm_zero_imp_not_irrational
#print axioms PrincipiaTractalis.TuringEncoding.irrational_imp_betaIm_ne_zero
#print axioms PrincipiaTractalis.TuringEncoding.betaIm_sqrt_two_ne_zero
#print axioms PrincipiaTractalis.TuringEncoding.betaIm_alphaNP_ne_zero
#print axioms PrincipiaTractalis.TuringEncoding.betaIm_intCast_eq_zero
#print axioms PrincipiaTractalis.TuringEncoding.betaIm_one_eq_zero
#print axioms PrincipiaTractalis.TuringEncoding.betaIm_two_eq_zero
#print axioms PrincipiaTractalis.TuringEncoding.betaIm_zero_iff_branches

end PrincipiaTractalis.TuringEncoding
