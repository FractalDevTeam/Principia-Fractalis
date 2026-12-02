/-
# Verification status for the α-identity bundle family

**Date**: 2026-12-02 (Legion). The Lean-side counterpart to the book's
per-chapter verification blocks, for the largest claim-making family in the
closure that carried no scope declaration.

## The measurement that prompted it

The book now carries a `Verification status` block in every chapter and
appendix. Asking the same question of the Lean side, over `PF.lean`'s closure
(1,381 modules, measured 2026-12-02):

| | |
|---|---|
| modules declaring a capstone/discharge-shaped theorem | **722** |
| …of those carrying scope or status language | **499** |
| …of those carrying **none** | **223** |
| of that 223, the `Alpha*Bundle` family | **58** |

Scope language was counted generously — any of `Scope`, `Status`,
`Honest scope`, `What this does not`, `NOT a discharge`, `VACUITY BANNER`,
`Removal condition`, `remains open`, `ADDITIVE ONLY`. So 499 of 722 claim-making
modules already declare themselves, which is the majority; this file closes the
single largest undeclared cluster.

## What the corpus ALREADY proves about this family — cited, not restated

**The honest family-level analysis exists and is strong.** It is not repeated
here; it is cited, and §3 re-exports it by name so a bundle has a citation
target:

* `PF/AlphaWebDegreesOfFreedom_r124.lean` proves the α-web is a **rank-8 system
  in nine unknowns** whose solution set is one-dimensional, and says so in its
  own capstone docstring: *"Calling it 'rigid' is not accurate; 'consistent, and
  pinning seven of nine up to one scale' is."* It proves `α_BSD` is **not
  pinned** by the invariants, that the `1/4` offset is a **free parameter**, and
  that three of the eleven invariants are **redundant**.
* `PF/AlphaArchitecturalIdentities.lean` states it in prose at the top:
  *"These identities hold of the chosen values; they are not derivations of
  them. The eight structural laws are independently postulated and form a
  triangular, non-over-determined system."*

**So the gap was never the analysis.** It is that a referee reading
`AlphaArctanStrassnitzkyBundle` meets "★★★★ STRASSNITZKY IN FRAMEWORK FORM"
and "ZERO project axioms. Kernel-only", with no pointer to either of the two
results above.

## What §2 demonstrates, by proof rather than assertion

Take that bundle as the family's representative. Its theorem is

```
arctan(1/α_YM) + arctan(α_Poincaré/(α_RH·α_YM)) = α_BSD/3
```

and the α-values are `α_YM = 2`, `α_RH = 3/2`, `α_Poincaré = 1`,
`α_BSD = 3π/4`. Substituting: `1/α_YM = 1/2`, `α_Poincaré/(α_RH·α_YM) = 1/3`,
`α_BSD/3 = π/4`. Each is proved below by unfolding the definitions, and then
`strassnitzky_framework_form_is_the_classical_identity` proves the framework
statement **equivalent to** `arctan(1/2) + arctan(1/3) = π/4` — Strassnitzky's
classical identity, which mathlib already has as
`Real.arctan_inv_2_add_arctan_inv_3`.

**That is the family's status in one sentence: the framework form is a classical
identity after substituting definitions, and the substitution is the whole of
the framework's contribution.** It is a true theorem, it is correctly proved,
and it is not evidence for the α-values, because it holds *of* them.

## What this does NOT say

It does **not** say the α-values are arbitrary. They are empirical inputs — the
P and NP values are IBM-Quantum measurements, not stipulations — and the ledger
registers them `.posit`, "DEFINITIONS, not derivations". Auditing a measurement
as though it were a defect is a separate error and is not committed here.

It does **not** withdraw any identity. Every bundle's theorem stands, including
this one. What is added is the scope: an identity among the α-values cannot
corroborate the α-values, because the system they satisfy is rank-8 in nine
unknowns and admits every positive `α_BSD`.

It does **not** cover the other 165 unscoped claim-making modules (223 − 58).
They are a measured list, not a claim, and they are named in
`codex/LEAN_MODULE_STATUS_COVERAGE_2026-12-02.md` for whoever takes them next.

ADDITIVE ONLY. No bundle is renamed, reproved or weakened.
-/
import PF.AlphaArctanStrassnitzkyBundle
import PF.AlphaWebDegreesOfFreedom_r124

namespace PF.Referee.AlphaIdentityFamilyStatus

open PrincipiaTractalis
open PrincipiaTractalis.CrossMillenniumSharedInvariants
open PrincipiaTractalis.AlphaWebDegreesOfFreedom

/-! ## §1 — The three substitutions, each by unfolding a definition -/

/-- `α_BSD / 3 = π/4`, because `α_BSD` is *defined* as `3π/4`. -/
theorem alpha_BSD_div_three_eq_pi_div_four : α_BSD / 3 = Real.pi / 4 := by
  unfold α_BSD
  ring

/-- `1/α_YM = 1/2`, because `α_YM` is *defined* as `2`. -/
theorem one_div_alpha_YM_eq_half : 1 / α_YM = 1 / 2 := by
  unfold α_YM
  norm_num

/-- `α_Poincaré/(α_RH·α_YM) = 1/3`, by the three definitions. -/
theorem alpha_Poincare_div_alpha_RH_mul_alpha_YM_eq_one_third :
    α_Poincare / (α_RH * α_YM) = 1 / 3 := by
  unfold α_Poincare α_RH α_YM
  norm_num

/-! ## §2 — The representative bundle IS a classical identity relabelled -/

/-- **★★★ The framework form is Strassnitzky's identity after substitution.**

    The left side of the bundle's theorem is `arctan(1/2) + arctan(1/3)` and the
    right side is `π/4`, by §1. So the bundle proves a classical identity in
    framework notation; the notation is the framework's contribution to it. -/
theorem strassnitzky_framework_form_is_the_classical_identity :
    (Real.arctan (1 / α_YM) + Real.arctan (α_Poincare / (α_RH * α_YM))
       = α_BSD / 3)
    ↔ (Real.arctan (1 / 2) + Real.arctan (1 / 3) = Real.pi / 4) := by
  rw [one_div_alpha_YM_eq_half, alpha_Poincare_div_alpha_RH_mul_alpha_YM_eq_one_third,
      alpha_BSD_div_three_eq_pi_div_four]

/-! ## §3 — The family-level facts, re-exported from where they are proved

Not restated: these are the statements of `AlphaWebDegreesOfFreedom_r124`,
re-exported under names a bundle can cite. Importing this module therefore makes
the dependency real — deleting either result breaks compilation here. -/

/-- The α-web does not determine its own values: two solutions of the full
    invariant system disagree on both `α_BSD` and `α_NS`. -/
theorem alpha_web_is_underdetermined :
    ∃ W₁ W₂ : AlphaWeb, W₁.αBSD ≠ W₂.αBSD ∧ W₁.αNS ≠ W₂.αNS :=
  alpha_web_underdetermined

/-- No value of `α_BSD` is forced by the invariants. -/
theorem alpha_BSD_is_not_pinned : ¬ ∃ v : ℝ, ∀ W : AlphaWeb, W.αBSD = v :=
  alpha_BSD_not_pinned

/-! ## §4 — The family's verification status, as one citable statement -/

/-- **★ Verification status of the α-identity bundle family.**

    Three facts together, each proved rather than asserted: the representative
    bundle's framework form is equivalent to a classical identity; the α-web is
    underdetermined; and `α_BSD` is not pinned by the invariant system. A
    referee who has these three has the family's scope. -/
theorem alpha_identity_family_status :
    ((Real.arctan (1 / α_YM) + Real.arctan (α_Poincare / (α_RH * α_YM))
        = α_BSD / 3)
      ↔ (Real.arctan (1 / 2) + Real.arctan (1 / 3) = Real.pi / 4))
    ∧ (∃ W₁ W₂ : AlphaWeb, W₁.αBSD ≠ W₂.αBSD ∧ W₁.αNS ≠ W₂.αNS)
    ∧ (¬ ∃ v : ℝ, ∀ W : AlphaWeb, W.αBSD = v) :=
  ⟨strassnitzky_framework_form_is_the_classical_identity,
   alpha_web_is_underdetermined, alpha_BSD_is_not_pinned⟩

#print axioms alpha_BSD_div_three_eq_pi_div_four
#print axioms one_div_alpha_YM_eq_half
#print axioms strassnitzky_framework_form_is_the_classical_identity
#print axioms alpha_web_is_underdetermined
#print axioms alpha_BSD_is_not_pinned
#print axioms alpha_identity_family_status

end PF.Referee.AlphaIdentityFamilyStatus
