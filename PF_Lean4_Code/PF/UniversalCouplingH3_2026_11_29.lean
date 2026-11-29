/-
# The universal coupling, H3-parametrised — removing the unexplained `1/5`

* 2026-11-29 — Pablo Cohen + Claude Opus 5 *

## The defect this repairs

`PF/Operators/VAlphaExplicit.lean:361` defines the framework coupling as a
literal:

    noncomputable def groundStateValue (a : R) : R := Real.pi / (10 * a)

and `PF/Analytic/BCleanPhaseIdentity.lean:235` proves, axiom-free,

    b_clean_phase_identity : pi/(10*a) = (1/5) * (pi/2 - Im R_f_principal a)

The proven analytic content is the RECTANGLE INVARIANT, `b_clean_rectangle`:

    a * (pi/2 - Im R_f_principal a) = pi/2

Note what that invariant contains: **no 10, and no 5.** The corpus states this
in its own proof script at `BCleanPhaseIdentity.lean:58-60` --

    Step 3:  Im R_f^princ(a) = pi/2 - pi/(2a)
    Step 5:  (1/5)*(pi/2 - (pi/2 - pi/(2a))) = (1/5)*(pi/(2a)) = pi/(10*a)

So Step 3 is the theorem and Step 5 introduces the `1/5` purely to turn
`pi/(2a)` into `pi/(10*a)`. The `10` of the universal coupling is NOT carried by
the analytic identity; it enters through that definitional `1/5`, whose
justification was the literal spectral reading `lambda_0(arxivHalpha a) =
pi/(10*a)` -- and that reading is **REFUTED** (Wave 17,
`spectral_reading_refuted_at_sqrt2/phi_quarter`, bundled in
`PolylogResonanceOrthogonalityCapstone`). An unexplained constant whose only
story has been refuted is exactly what a referee removes.

## What this file does

The needed factor is not arbitrary:

    1/5 = 2/10 = 2 / h(H3)

and `h(H3)` is **derived**, not stipulated: `PF/H3CoxeterDiagramDerivation.lean`
builds the H3 Coxeter data from mathlib own `CoxeterMatrix.H3` classification
datum and proves `H3_coxeterElement ^ 5 = -1`, pinning the order-10 Coxeter
element. So define

    lambda0_H3 a := (2 / h(H3)) * (pi/2 - Im R_f_principal a)

Then `lambda0_H3 = groundStateValue` on the B-clean domain `a > 1/2`, and the
universal coupling becomes a THEOREM in which the only H3 input appears once:

    lambda0_H3 a * a = pi / h(H3)

**All H3 dependence of the universal coupling is thereby localised in the single
derived integer `h(H3) = 10`,** replacing a free `1/5` and a refuted spectral
narrative with one citable constant.

## Honest scope — what this does NOT do

* It does **NOT** prove the framework `H_a` operator inherits the H3 Coxeter
  structure. That is the operator-theoretic origin of the closed form and it
  remains **OPEN** -- the open question stated in `H3CoxeterOrigin.lean` own
  header. Nothing here touches it.
* It does **NOT** revive the refuted spectral reading. `lambda0_H3` is defined
  from the monodromy phase deficit, which is algebraic; no eigenvalue claim is
  made or needed.
* It is **NOT** a derivation of `h(H3) = 10` from the analytic side. The
  identification `1/5 = 2/h(H3)` is exact arithmetic, and `h(H3) = 10` is
  derived from the Coxeter diagram, but **no theorem here forces the analytic
  normalisation to be the icosahedral one.** Writing the coupling this way
  removes an arbitrary constant and makes the H3 dependence explicit and
  single-sourced; it does not by itself establish that H3 is the cause. That is
  the same distinction `codex/LEAD_CH2_FROM_H3_2026-11-01.md` draws for
  `ch2 = 19/20`, and it is drawn the same way here deliberately.

Axiom budget: `[propext, Classical.choice, Quot.sound]`. Zero sorries, zero
project axioms, zero `native_decide`.
-/
import PF.Analytic.BCleanPhaseIdentity
import PF.H3CoxeterOrigin
import PF.Operators.VAlphaExplicit

namespace PrincipiaFractalis.UniversalCouplingH3

open PrincipiaTractalis.Analytic
open PrincipiaFractalis.H3CoxeterOrigin

/-! ## The H3-parametrised coupling -/

/-- **The universal coupling, written with its H3 dependence explicit.**
    `(2 / h(H3))` is the normalisation that the B-clean rectangle invariant
    leaves free; `h(H3) = 10` is derived from mathlib `CoxeterMatrix.H3`. -/
noncomputable def lambda0_H3 (a : ℝ) : ℝ :=
  (2 / (H3_Coxeter_number : ℝ)) * (Real.pi / 2 - (R_f_principal a).im)

/-- The Coxeter number is `10`, as a real. -/
theorem coxeter_number_real : (H3_Coxeter_number : ℝ) = 10 := by
  norm_num [H3_Coxeter_number]

/-- **The unexplained `1/5` IS `2 / h(H3)`.** The whole arithmetic content of
    the reparametrisation, isolated so it can be cited alone. -/
theorem two_div_coxeter_eq_one_fifth :
    (2 / (H3_Coxeter_number : ℝ)) = 1 / 5 := by
  rw [coxeter_number_real]; norm_num

/-- **`lambda0_H3` agrees with the framework `groundStateValue`** on the B-clean
    domain. So this is a reparametrisation of the existing coupling, not a new
    object. -/
theorem lambda0_H3_eq_groundStateValue (a : ℝ) (ha : 1 / 2 < a) :
    lambda0_H3 a = Real.pi / (10 * a) := by
  rw [lambda0_H3, two_div_coxeter_eq_one_fifth]
  exact (b_clean_phase_identity a ha).symm

/-- **THE UNIVERSAL COUPLING AS AN H3 THEOREM**

    For every `a > 1/2`,

        lambda0_H3 a * a = pi / h(H3)

    The `10` appears exactly once, as the derived Coxeter number. -/
theorem universal_coupling_H3 (a : ℝ) (ha : 1 / 2 < a) :
    lambda0_H3 a * a = Real.pi / (H3_Coxeter_number : ℝ) := by
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha; norm_num at ha
  rw [lambda0_H3_eq_groundStateValue a ha, coxeter_number_real]
  field_simp

/-- The same statement with the Coxeter number evaluated, for downstream
    consumers that expect the literal. -/
theorem universal_coupling_H3_literal (a : ℝ) (ha : 1 / 2 < a) :
    lambda0_H3 a * a = Real.pi / 10 := by
  rw [universal_coupling_H3 a ha, coxeter_number_real]

/-- **The coupling is the phase deficit scaled by `2/h(H3)`** -- stated directly
    so the dependence on the analytic side is visible without the `10`. -/
theorem lambda0_H3_eq_deficit_scaled (a : ℝ) :
    lambda0_H3 a = (2 / (H3_Coxeter_number : ℝ)) *
      (Real.pi / 2 - (R_f_principal a).im) := rfl

/-- **The deficit reaches the Coxeter half-argument at `a = h(H3)/2 = 5`.**
    `pi/10` is exactly the half-argument of the primitive Coxeter eigenvalue
    `exp(2*pi*I/h)` (`H3_Coxeter_half_arg`). Recorded as a located structural
    fact, NOT as a derivation: for any target value one can solve for `a`. -/
theorem deficit_hits_coxeter_half_arg :
    Real.pi / 2 - (R_f_principal 5).im = Real.pi / 10 := by
  have h := b_clean_phase_identity 5 (by norm_num)
  have h5 : Real.pi / (10 * (5 : ℝ)) = Real.pi / 50 := by norm_num
  rw [h5] at h
  linarith [h]

end PrincipiaFractalis.UniversalCouplingH3
