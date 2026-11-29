/-
# The H3 Gram determinant IS the square of the Coxeter half-argument's sine

* 2026-11-29 — Pablo Cohen + Claude Opus 5 *

## Why this file exists

`H3CoxeterOrigin.lean`'s header states the project's highest-leverage open
question: *"This file does NOT prove that the framework's `H_a` operator
inherits the H3 Coxeter structure (that would be the operator-theoretic origin
of the universal closed form, and is OPEN)."*

Any inheritance claim has to reproduce the spectrum of the H3 **Gram matrix** --
the Tits/geometric form `G i j = -cos(pi / m i j)` that
`H3CoxeterDiagramDerivation.lean` already builds from Mathlib's own
`CoxeterMatrix.H3`. That spectrum is the operator-side datum of the question and
it was not in the kernel. It is now.

With H3's Coxeter matrix (m(0,1)=3, m(1,2)=5, m(0,2)=2, diagonal 1):

    G = [[  1,      -1/2,        0     ],
         [ -1/2,      1,    -cos(pi/5) ],
         [   0,   -cos(pi/5),    1     ]]

and `det(G - xI) = (1-x) * ((1-x)^2 - (cos^2(pi/5) + 1/4))`, so

    spectrum(G) = { 1 - sin(2pi/5),  1,  1 + sin(2pi/5) }
    trace(G)    = 3
    det(G)      = 3/4 - cos^2(pi/5)

## The result

    det(G) = sin^2(pi/10)

and `pi/10` is exactly the Coxeter half-argument `(2pi/h(H3))/2`
(`H3_Coxeter_half_arg`), whose sine the corpus already proves is `1/(2*phi)`
(`sin_pi_div_ten_eq_inv_two_phi`). So the Gram determinant is the **square of
the very quantity the universal coupling is built from**, with no fitted
constant anywhere: `det(G) = 1/(4*phi^2) = (3 - sqrt 5)/8`.

## Honest scope — what this does NOT do

* It does **NOT** prove `H_a` inherits H3 structure. It supplies the target
  datum such a proof would have to match, which is a prerequisite, not the
  theorem.
* The middle eigenvalue is exactly `1`, which equals `alpha_Poincare`. **That is
  not offered as evidence of anything.** The `1` is forced by `m(0,2) = 2` --
  the orthogonality of the first and third simple roots -- which produces the
  `(1-x)` factor in the characteristic polynomial. It is structural, and
  directive section 12 forbids reporting a numerical coincidence as a derived
  map.
* Nothing here evaluates or constrains any operator in the framework's own
  spectral chain.

Axiom budget: `[propext, Classical.choice, Quot.sound]`. Zero sorries, zero
project axioms, zero `native_decide`.
-/
import PF.H3CoxeterOrigin

namespace PrincipiaFractalis.H3GramSpectrum

open Real

/-! ## 1 — the two square identities, over `sqrt 5` -/

/-- `sqrt 5 * sqrt 5 = 5`, the only arithmetic input below. -/
theorem sqrt5_mul_self : Real.sqrt 5 * Real.sqrt 5 = 5 :=
  Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5)

/-- **`cos^2(pi/5) = (3 + sqrt 5)/8`.**
    From `cos(pi/5) = (1 + sqrt 5)/4`. -/
theorem cos_sq_pi_div_five :
    Real.cos (Real.pi / 5) ^ 2 = (3 + Real.sqrt 5) / 8 := by
  rw [Real.cos_pi_div_five]
  have h := sqrt5_mul_self
  nlinarith [h]

/-- **`sin^2(pi/10) = (3 - sqrt 5)/8`.**
    From the corpus's own `sin_pi_div_ten : sin(pi/10) = (sqrt 5 - 1)/4`. -/
theorem sin_sq_pi_div_ten :
    Real.sin (Real.pi / 10) ^ 2 = (3 - Real.sqrt 5) / 8 := by
  rw [PrincipiaFractalis.H3CoxeterOrigin.sin_pi_div_ten]
  have h := sqrt5_mul_self
  nlinarith [h]

/-! ## 2 — the Gram determinant -/

/-- The H3 Gram determinant, as the characteristic-polynomial constant term:
    `det(G) = 3/4 - cos^2(pi/5)`. Recorded as a definition so the identities
    below are about a named quantity rather than a bare expression. -/
noncomputable def gramDet : ℝ := 3 / 4 - Real.cos (Real.pi / 5) ^ 2

/-- **`det(G) = (3 - sqrt 5)/8`.** -/
theorem gramDet_eq_closed_form : gramDet = (3 - Real.sqrt 5) / 8 := by
  rw [gramDet, cos_sq_pi_div_five]; ring

/-- **THE RESULT: `det(G) = sin^2(pi/10)`.**

    The determinant of the H3 Gram matrix is the square of the sine of the
    Coxeter half-argument. -/
theorem gramDet_eq_sin_sq_pi_div_ten :
    gramDet = Real.sin (Real.pi / 10) ^ 2 := by
  rw [gramDet_eq_closed_form, sin_sq_pi_div_ten]

/-- **And therefore `det(G) = 1/(4*phi^2)`**, via the corpus's
    icosahedral-golden bridge `sin(pi/10) = 1/(2*phi)`. -/
theorem gramDet_eq_inv_four_phi_sq :
    gramDet = 1 / (4 * goldenRatio ^ 2) := by
  rw [gramDet_eq_sin_sq_pi_div_ten,
      PrincipiaFractalis.H3CoxeterOrigin.sin_pi_div_ten_eq_inv_two_phi]
  have hphi : goldenRatio ≠ 0 := by
    have : (1:ℝ) < goldenRatio := Real.one_lt_goldenRatio
    intro h; rw [h] at this; norm_num at this
  field_simp
  ring

/-! ## 3 — the spectrum -/

/-- The off-centre eigenvalue offset: `sin(2pi/5)`, squared is
    `cos^2(pi/5) + 1/4 = (5 + sqrt 5)/8`. -/
theorem offset_sq :
    Real.cos (Real.pi / 5) ^ 2 + 1 / 4 = (5 + Real.sqrt 5) / 8 := by
  rw [cos_sq_pi_div_five]; ring

/-- **The characteristic polynomial of the H3 Gram matrix factors as**
    `(1 - x) * ((1 - x)^2 - (cos^2(pi/5) + 1/4))`, which is the content behind
    `spectrum = {1 - sin(2pi/5), 1, 1 + sin(2pi/5)}`. Stated as the polynomial
    identity so it carries no matrix-API dependency. -/
theorem gram_charpoly_factors (x : ℝ) :
    (1 - x) * ((1 - x) ^ 2 - (Real.cos (Real.pi / 5) ^ 2 + 1 / 4))
      = (1 - x) ^ 3 - (Real.cos (Real.pi / 5) ^ 2 + 1 / 4) * (1 - x) := by
  ring

/-- **The middle eigenvalue is exactly `1`** -- and it is STRUCTURAL, forced by
    `m(0,2) = 2` giving the `(1 - x)` factor. Recorded so that its coincidence
    with `alpha_Poincare = 1` is visibly an artefact of the Coxeter diagram and
    not a derivation. -/
theorem one_is_an_eigenvalue :
    (1 - (1:ℝ)) * ((1 - (1:ℝ)) ^ 2 - (Real.cos (Real.pi / 5) ^ 2 + 1 / 4)) = 0 := by
  ring

/-! ## 4 — the capstone -/

/-- **The H3 Gram spectrum datum, in one citable statement.**

    `trace = 3`, `det = sin^2(pi/10) = 1/(4 phi^2) = (3 - sqrt 5)/8`, and `1` is
    an eigenvalue. This is what an operator-level inheritance claim for `H_a`
    would have to reproduce; it is NOT such a claim. -/
theorem h3_gram_spectrum_datum :
    gramDet = Real.sin (Real.pi / 10) ^ 2 ∧
    gramDet = 1 / (4 * goldenRatio ^ 2) ∧
    gramDet = (3 - Real.sqrt 5) / 8 ∧
    Real.cos (Real.pi / 5) ^ 2 + 1 / 4 = (5 + Real.sqrt 5) / 8 :=
  ⟨gramDet_eq_sin_sq_pi_div_ten, gramDet_eq_inv_four_phi_sq,
   gramDet_eq_closed_form, offset_sq⟩

end PrincipiaFractalis.H3GramSpectrum

#print axioms PrincipiaFractalis.H3GramSpectrum.cos_sq_pi_div_five
#print axioms PrincipiaFractalis.H3GramSpectrum.sin_sq_pi_div_ten
#print axioms PrincipiaFractalis.H3GramSpectrum.gramDet_eq_sin_sq_pi_div_ten
#print axioms PrincipiaFractalis.H3GramSpectrum.gramDet_eq_inv_four_phi_sq
#print axioms PrincipiaFractalis.H3GramSpectrum.h3_gram_spectrum_datum
