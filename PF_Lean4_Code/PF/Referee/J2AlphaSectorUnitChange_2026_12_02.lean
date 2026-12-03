/-
# J2 (α → sector) answered: the edge exists, and it is a change of units

**Date**: 2026-12-02 (Legion). `codex/UNIFIED_THEORY_PROOF_PROGRAM.md` §2 lists
three missing joins and marks this one **"narrative only"**. That label is
wrong in both directions, and this file replaces it with a measurement and four
theorems.

## What J2 asks

J1 (substrate → α) is closed negatively by `r332`. J3 (encoding → Clay) is
`O-CORR`. **J2 is the middle edge: does an α-value determine anything about its
sector's standard object?** The test, by exact analogy with H3's:

> exhibit a nonvacuous theorem whose statement mentions both an α-value and a
> standard object of the corresponding sector, and whose proof uses the α-value.

H3 ran that test for the **substrate** and found the vocabularies never meet:
"not one line in the tree has the substrate and a standard object together"
(`H3Resolution_2026_12_01`). **J2 had never been run.** It is a different edge —
α-value against standard object, not substrate against standard object.

## The measurement, 2026-12-02, over 10,921 `PF/**/*.lean` sources

Comments and docstrings stripped first, statements separated from proofs.

| | |
|---|---|
| files naming an α identifier | **258** |
| theorem **statements** naming an α identifier *and* a standard object | **94** |
| …of those, via the **opaque** `alpha_of_class` only | **64** |
| …carrying a **real α-value** | **30**, across 13 files |

So, unlike H3, **J2's vocabularies do meet** — in 94 statements. The 64
`alpha_of_class` ones are `AlphaRealizationNoGo` territory: that function is
opaque and any realisation on the canonical pair is *equivalent* to
`ClassP ≠ ClassNP`, so they carry the no-go, not an edge.

Of the 30 real-α statements, most co-mention inside a **conjunction** whose
individual conjuncts do not relate the two — `bsd_rank_blind_universal_concordance`
is the pattern: (U1) quantifies over `WeierstrassCurve ℚ`, (U3) compares
`bsd_distinguished_eigenvalue` to `alpha_RH`, and **no conjunct contains both a
curve and an α**. Where an α-relation does appear as a *hypothesis* to a sector
conclusion — `wave57BSD_cascade_into_wave56BSD` takes
`(α_RH * α_NS = α_NS + α_BSD) → BSD_RankZero_E32a3_Statement` — the hypothesis
is a provable identity among defined constants (`3/2 · 3π/2 = 3π/2 + 3π/4`,
both sides `9π/4`), hence inert by O-DET's `provable_antecedent_is_inert`.

## The real edge, and it is in `PF/QuantumGravity.lean`

One file does produce theorems whose single statement holds a real α-value and a
genuine mathlib object:

```lean
theorem riemannZeta_two_eq_alpha_QG_fourth_div_24 :
    riemannZeta 2 = (alpha_QG : ℂ) ^ 4 / 24
theorem riemannZeta_four_eq_alpha_QG_eighth_div_1440 :
    riemannZeta 4 = (alpha_QG : ℂ) ^ 8 / 1440
```

These are correct, non-vacuous theorems about mathlib's `riemannZeta`. **So J2 is
not "narrative only".** The file's docstring draws the J2 conclusion explicitly:

> "The framework's QG sector (substrate-rigid `α_QG = √(2π)`) **algebraically
> determines** the RH sector's even-integer ζ-values up to rational constants."

and, for the three π-built axes:

> "This is structural OVER-DETERMINATION: any one of the three axes fixes ζ(2).
> The three witnesses must be MUTUALLY CONSISTENT — and their consistency is
> exactly the substrate-rigidity of the α-skeleton."

**Both sentences are refuted below, and the theorems they describe are not.**

## What this file proves

* §1 **The bridge contains no ζ.** `alpha_QG ^ 4 / 24 = π² / 6` is an identity
  of real numbers. `alpha_QG` is *defined* as `Real.sqrt (2 * Real.pi)`
  (`QuantumGravity.lean:76`), so the α-side of the bridge is arithmetic. The
  ζ-side is **Euler's**, and it is mathlib's `riemannZeta_two`. The bridge
  factors as *(a mathlib closed form)* ∘ *(an arithmetic identity)*, and neither
  factor mentions the substrate.
* §2 **THE FAMILY — the parameter is free.** For *every* `c > 0`, the constant
  `√(cπ)` witnesses ζ(2) by the same identity. `α_QG = √(2π)` is `c = 2`.
  Nothing distinguishes it.
* §3 **A counterfeit axis.** `√(3π)` witnesses ζ(2) exactly as well. So
  "α_QG determines ζ(2)" has precisely the content of
  "`√(3π)` determines ζ(2)" — none. This is the same shape as
  `AlphaWebDegreesOfFreedom_r124`'s one-parameter solution variety, and the same
  shape as the α-peaks being lattice points.
* §4 **The "over-determination" is one fact with three substitutions.** For
  every `r ≠ 0`, `ζ(2) = (rπ)² / (6r²)`. The three "independent witnesses"
  (`α_QG`, `α_BSD = 3π/4`, `α_NS = 3π/2`) are `r = ` their own value; their
  mutual consistency is division, not rigidity.
* §5 **Direction.** The corpus proves `ζ(2) = α_QG⁴/24` *and*
  `α_QG⁴ = 24·ζ(2)` — both are theorems in that file. A determination is not
  symmetric with its own inverse; two mutually derivable equalities are one
  fact in two notations. §5 re-exports both so the symmetry is on the record.

## The verdict, and it is an upgrade, not a demotion

**J2's row should read "PRESENT BUT UNIT-CHANGE", not "narrative only".** The
edge exists and is machine-checked; what it carries is a renaming. An α-value
that is *defined* as a multiple of a power of π cannot inform a π-closed-form,
because the closed form is what fixes the constant, not the reverse.

That is strictly more informative than "narrative only", and it is also a
sharper negative: H3 found the substrate and the standard objects never meet;
J2 finds that where α-values and standard objects *do* meet, the meeting is an
identity whose parameter is free.

## What this does NOT say

It does **not** withdraw a single theorem in `PF/QuantumGravity.lean`. Every one
of them is true, correctly proved, and `ζ(2) = α_QG⁴/24` is a pleasant way to
write Euler's result. §1–§4 are about what such a theorem can be *evidence
for*.

It does **not** say the α-values are arbitrary: `α_P` and `α_NP` are
IBM-Quantum measurements and `entry_alpha_values` registers the set `.posit`.
Auditing a measurement as a defect is a different error.

It does **not** touch J1 or J3, and it does not claim the 30 real-α statements
are all of the same kind — 13 files were read, the dominant patterns are named
above, and the two `Attempt`/`Scaffold` files say so in their own names.

ADDITIVE ONLY. Nothing renamed, reproved or weakened.
-/
import PF.QuantumGravity
import PF.Referee.ODetImpossibility_2026_11_29

namespace PF.Referee.J2UnitChange

open PrincipiaTractalis
open PrincipiaTractalis.ODetImpossibility

/-! ## §1 — The bridge contains no ζ

`alpha_QG` is *defined* to be `Real.sqrt (2 * Real.pi)`. The α-side of the
"cross-axis bridge" is therefore an arithmetic identity, with no ζ in it. -/

theorem bridge_is_arithmetic_not_zeta :
    (alpha_QG : ℝ) ^ 4 / 24 = Real.pi ^ 2 / 6 := by
  have h : (alpha_QG : ℝ) ^ 2 = 2 * Real.pi := alpha_QG_sq
  have h4 : (alpha_QG : ℝ) ^ 4 = ((alpha_QG : ℝ) ^ 2) ^ 2 := by ring
  rw [h4, h]; ring

theorem bridge_at_four_is_arithmetic_not_zeta :
    (alpha_QG : ℝ) ^ 8 / 1440 = Real.pi ^ 4 / 90 := by
  have h : (alpha_QG : ℝ) ^ 2 = 2 * Real.pi := alpha_QG_sq
  have h8 : (alpha_QG : ℝ) ^ 8 = ((alpha_QG : ℝ) ^ 2) ^ 4 := by ring
  rw [h8, h]; ring

/-! ## §2 — The family: the parameter is free

For every positive `c`, the constant `√(cπ)` stands in the same relation to
ζ(2) that `α_QG = √(2π)` does. `α_QG` is the instance `c = 2`. -/

theorem every_axis_witnesses_zeta_two (c : ℝ) (hc : 0 < c) :
    riemannZeta 2 = ((Real.sqrt (c * Real.pi) : ℂ)) ^ 4 / (6 * (c : ℂ) ^ 2) := by
  rw [riemannZeta_two]
  have hcp : (0 : ℝ) ≤ c * Real.pi := by positivity
  have hsq : (Real.sqrt (c * Real.pi)) ^ 2 = c * Real.pi := Real.sq_sqrt hcp
  have hC : ((Real.sqrt (c * Real.pi) : ℂ)) ^ 2 = (c : ℂ) * (Real.pi : ℂ) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hsq
    push_cast at this ⊢
    simpa using this
  have h4 : ((Real.sqrt (c * Real.pi) : ℂ)) ^ 4
      = (((Real.sqrt (c * Real.pi) : ℂ)) ^ 2) ^ 2 := by ring
  rw [h4, hC]
  have hc0 : (c : ℂ) ≠ 0 := by simpa using (ne_of_gt hc)
  field_simp

/-- `α_QG` is the `c = 2` member, and nothing in §2 distinguishes it. -/
theorem alpha_QG_is_the_c_eq_two_member :
    alpha_QG = Real.sqrt (2 * Real.pi) := rfl

/-! ## §3 — A counterfeit axis does the same work -/

/-- **★ `√(3π)` witnesses ζ(2) exactly as `α_QG` does.** A constant with no
    place in the framework, no substrate derivation and no IBM measurement
    behind it produces an equally valid "cross-axis bridge". -/
theorem counterfeit_axis_witnesses_zeta_two :
    riemannZeta 2 = ((Real.sqrt (3 * Real.pi) : ℂ)) ^ 4 / 54 := by
  have h := every_axis_witnesses_zeta_two 3 (by norm_num)
  norm_num at h ⊢
  exact h

/-! ## §4 — The "three-axis over-determination" is one fact with three
substitutions

`QuantumGravity.lean` presents ζ(2) witnessed via `α_QG`, `α_BSD = 3π/4` and
`α_NS = 3π/2` as *structural over-determination* whose consistency "is exactly
the substrate-rigidity of the α-skeleton". It is division. -/

theorem every_pi_multiple_witnesses_zeta_two (r : ℝ) (hr : r ≠ 0) :
    riemannZeta 2 = ((r : ℂ) * (Real.pi : ℂ)) ^ 2 / (6 * (r : ℂ) ^ 2) := by
  rw [riemannZeta_two]
  have hr0 : (r : ℂ) ≠ 0 := by simpa using hr
  field_simp

/-! ## §5 — Direction: the corpus proves both ways

`riemannZeta_two_eq_alpha_QG_fourth_div_24` and `alpha_QG_fourth_eq_24_zeta_two`
are both theorems in `QuantumGravity.lean`. Re-exported together here, because a
determination is not symmetric with its own inverse: two mutually derivable
equalities are one fact in two notations, and "α_QG determines ζ(2)" cannot be
read off them. -/

theorem the_bridge_runs_both_ways :
    riemannZeta 2 = (alpha_QG : ℂ) ^ 4 / 24
    ∧ (alpha_QG : ℂ) ^ 4 = 24 * riemannZeta 2 :=
  ⟨riemannZeta_two_eq_alpha_QG_fourth_div_24, alpha_QG_fourth_eq_24_zeta_two⟩

/-! ## §6 — The inert α-premise found in the BSD cascade

`wave57BSD_cascade_into_wave56BSD` takes `α_RH * α_NS = α_NS + α_BSD` as a
hypothesis on the way to `BSD_RankZero_E32a3_Statement`. The identity is
provable, so by O-DET the premise is inert: the implication holds for every
conclusion whatever. -/

theorem alpha_cross_millennium_identity :
    CrossMillenniumSharedInvariants.α_RH * CrossMillenniumSharedInvariants.α_NS
      = CrossMillenniumSharedInvariants.α_NS + CrossMillenniumSharedInvariants.α_BSD := by
  unfold CrossMillenniumSharedInvariants.α_RH CrossMillenniumSharedInvariants.α_NS
         CrossMillenniumSharedInvariants.α_BSD
  ring

theorem alpha_cross_millennium_premise_is_inert (Q : Prop) :
    ((CrossMillenniumSharedInvariants.α_RH * CrossMillenniumSharedInvariants.α_NS
        = CrossMillenniumSharedInvariants.α_NS + CrossMillenniumSharedInvariants.α_BSD)
      → Q) ↔ Q :=
  provable_antecedent_is_inert alpha_cross_millennium_identity Q

/-! ## §7 — J2's verdict as one citable statement -/

theorem j2_is_a_unit_change :
    -- the bridge's content is arithmetic, no ζ,
    ((alpha_QG : ℝ) ^ 4 / 24 = Real.pi ^ 2 / 6)
    -- it is one member of a free family,
    ∧ (∀ c : ℝ, 0 < c →
        riemannZeta 2 = ((Real.sqrt (c * Real.pi) : ℂ)) ^ 4 / (6 * (c : ℂ) ^ 2))
    -- a counterfeit axis works identically,
    ∧ (riemannZeta 2 = ((Real.sqrt (3 * Real.pi) : ℂ)) ^ 4 / 54)
    -- it runs in both directions,
    ∧ (riemannZeta 2 = (alpha_QG : ℂ) ^ 4 / 24
        ∧ (alpha_QG : ℂ) ^ 4 = 24 * riemannZeta 2)
    -- and the BSD cascade's α-premise is inert.
    ∧ (((CrossMillenniumSharedInvariants.α_RH * CrossMillenniumSharedInvariants.α_NS
          = CrossMillenniumSharedInvariants.α_NS + CrossMillenniumSharedInvariants.α_BSD)
        → False) ↔ False) :=
  ⟨bridge_is_arithmetic_not_zeta,
   every_axis_witnesses_zeta_two,
   counterfeit_axis_witnesses_zeta_two,
   the_bridge_runs_both_ways,
   alpha_cross_millennium_premise_is_inert False⟩

#print axioms bridge_is_arithmetic_not_zeta
#print axioms bridge_at_four_is_arithmetic_not_zeta
#print axioms every_axis_witnesses_zeta_two
#print axioms alpha_QG_is_the_c_eq_two_member
#print axioms counterfeit_axis_witnesses_zeta_two
#print axioms every_pi_multiple_witnesses_zeta_two
#print axioms the_bridge_runs_both_ways
#print axioms alpha_cross_millennium_identity
#print axioms alpha_cross_millennium_premise_is_inert
#print axioms j2_is_a_unit_change

end PF.Referee.J2UnitChange
