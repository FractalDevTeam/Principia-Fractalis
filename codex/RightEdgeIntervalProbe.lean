/-
# RightEdgeIntervalProbe — one focused pass, 2026-12-20

Isolated lane probe. Elaborated READ-ONLY against the warm tree's oleans with
the pinned toolchain v4.24.0-rc1; writes nothing into any tree, imports nothing
from the citation work, touches no `RiemannXiTopEdge_r331c`.

Question: can the existing enclosure machinery certify a sign for
`Re ξ(1 + it)` on a CLOSED INTERVAL OF POSITIVE WIDTH around t = 29/2 (14.5)?

Two routes exist and they differ exactly in whether the width is explicit:

  (A) continuity route    EdgeSignNeighborhoods_2026_10_13.R3_both_of
      point sign  ->  ∃ δ > 0 with the sign on Icc (c-δ) (c+δ).
      Width POSITIVE but NOT explicit; carries no margin.

  (B) centered-form route CenteredFormBridge_2026_10_13.R3_box_centered
      (point value Mc, derivative modulus bound L, radius r, margin Mc < -(L·r))
      ->  the sign on Icc (c-r) (c+r), r EXPLICIT.
      Needs `hbound : ∀ x ∈ Icc (c-r) (c+r), |deriv edgeRe x| ≤ L`.

This probe closes (A) unconditionally, states the certified point margin, and
exhibits (B)'s exact open obligation as a checked object.

NOTE: `EdgeSignNeighborhoods` provides `R3_left_of` and `R3_both_of` but NOT
`R3_right_of`. The rightward half — the side R3 actually needs on [29/2, 15] —
is derived here from `R3_both_of` by restriction.
-/

import PF.Analytic.Box900Bridge_t14p5
import PF.Analytic.CenteredFormBridge_2026_10_13

set_option autoImplicit false

open PrincipiaTractalis
open PrincipiaTractalis.RiemannXiEntire

namespace RightEdgeIntervalProbe

/-! ## A. the certified POINT this lane already owns (unconditional) -/

#check @PrincipiaTractalis.RiemannXiBox900Bridge14p5.re_xi_14p5_neg_unconditional
#print axioms PrincipiaTractalis.RiemannXiBox900Bridge14p5.re_xi_14p5_neg_unconditional

/-! ## B. the two ONE-SIDED Λ₀ lower bounds that produced it.
Both are lower bounds only, despite the name "enclosure". -/

#check @PrincipiaTractalis.RiemannXiBox900Bridge14p5.box14p5_re_enclosure
#check @PrincipiaTractalis.RiemannXiBox900Bridge14p5.box14p5_im_enclosure

/-- **The certified margin at the point.** From the two lower bounds and the
closed form `Re ξ(1+it) = (1 - t²·Re Λ₀ - t·Im Λ₀)/2`:
`(29/2)² · 47357/10⁷ = 39827237/40000000` and `(29/2) · 3/10⁴ = 87/20000`,
so the certified value is at most `-1237/80000000 ≈ -1.546e-5`.
(The true value is ≈ -5.59e-4, so the certificate carries ≈36× slack.) -/
theorem re_xi_14p5_margin :
    (riemannXiEntire (⟨1, (29 : ℝ) / 2⟩ : ℂ)).re ≤ -(1237 / 80000000 : ℝ) := by
  rw [PrincipiaTractalis.RightEdgeSignsProof20261009.re_xi_edge ((29 : ℝ) / 2)]
  have hre := PrincipiaTractalis.RiemannXiBox900Bridge14p5.box14p5_re_enclosure
  have him := PrincipiaTractalis.RiemannXiBox900Bridge14p5.box14p5_im_enclosure
  nlinarith [hre, him]

#print axioms re_xi_14p5_margin

/-! ## C. THE DELIVERABLE — a sign certificate on a closed interval of
positive width around t = 29/2, unconditional. -/

theorem r3_sign_on_closed_interval_around_14p5 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc ((29 : ℝ) / 2 - δ) ((29 : ℝ) / 2 + δ),
      (riemannXiEntire (⟨1, t⟩ : ℂ)).re < 0 :=
  PrincipiaTractalis.EdgeSignNeighborhoods20261013.R3_both_of ((29 : ℝ) / 2)
    PrincipiaTractalis.RiemannXiBox900Bridge14p5.re_xi_14p5_neg_unconditional

#print axioms r3_sign_on_closed_interval_around_14p5

/-- Rightward half — the side R3 needs on `[29/2, 15]`. Derived from the
symmetric neighbourhood by restriction, since `R3_right_of` does not exist. -/
theorem r3_sign_right_of_14p5 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc ((29 : ℝ) / 2) ((29 : ℝ) / 2 + δ),
      (riemannXiEntire (⟨1, t⟩ : ℂ)).re < 0 := by
  obtain ⟨δ, hδ, hsign⟩ := r3_sign_on_closed_interval_around_14p5
  refine ⟨δ, hδ, fun t ht => hsign t ⟨?_, ht.2⟩⟩
  linarith [ht.1, hδ]

#print axioms r3_sign_right_of_14p5

/-! ## D. the EXPLICIT-width route, and precisely what it still wants.
Instantiated at `c = 29/2`, every argument of `R3_box_centered` is discharged
by what this lane owns EXCEPT `hbound`. Stated as a hypothesis so the gap is a
kernel-checked object rather than a claim in prose. -/

theorem r3_explicit_box_14p5_modulo_derivative_bound
    {r L Mc : ℝ}
    (hr : 0 ≤ r)
    (hvalue : (riemannXiEntire (⟨1, (29 : ℝ) / 2⟩ : ℂ)).re = Mc)
    (hbound : ∀ x ∈ Set.Icc ((29 : ℝ) / 2 - r) ((29 : ℝ) / 2 + r),
        |deriv PrincipiaTractalis.R1Neighborhood20261009.edgeRe x| ≤ L)
    (hmargin : Mc < -(L * r)) :
    ∀ t ∈ Set.Icc ((29 : ℝ) / 2 - r) ((29 : ℝ) / 2 + r),
      (riemannXiEntire (⟨1, t⟩ : ℂ)).re < 0 :=
  PrincipiaTractalis.CenteredFormBridge20261013.R3_box_centered
    hr hvalue hbound hmargin

#print axioms r3_explicit_box_14p5_modulo_derivative_bound

end RightEdgeIntervalProbe
