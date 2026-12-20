/-
# PF.Analytic.RiemannXiT15Endgame

**The T = 15 endgame: top-edge union -> boundary zero-free -> count identity.**

**BUILT AND VERIFIED.**  The "STAGED, NOT YET BUILT" notice this header carried
until 2026-11-28 was true when it was written (2026-09-05) and is false now; it
has been corrected rather than left standing, because a load-bearing file that
understates its own status is as much a defect as one that overstates it.

Measured 2026-11-28 against committed source, nothing dirty in the working tree:

| check | result |
|---|---|
| elaborates from committed source | RC=0, zero errors, zero warnings |
| `#check @xi_T15_zero_count_identity_unconditional` | **no binders at all** |
| `#print axioms` (all three theorems) | `[propext, Classical.choice, Quot.sound]` |
| the proof-gap axiom / `ofReduceBool` | **absent** |
| proof gaps / kernel-bypassing evaluation in the 43-file chain, comments stripped | 0 / 0 |
| git parity across the 43 chain files | 43 tracked, 0 dirty, 0 untracked |

This module consumes `RiemannXiTopUnion.H_TOP_discharged`, which exists only once
EVERY box in the partition of [1/2, 1] has a kernel-green capstone.  Building it
before then will fail at the import, by design -- it must never appear to succeed
on a partial union.  That guard is unchanged and still correct.

**WHAT THIS IS, AND WHAT IT IS NOT.**  It is the argument-principle identity for
the classical entire Riemann xi on the single rectangle `[0,1] x [0,15]`,
unconditionally.  It is **NOT** the Riemann Hypothesis, and it is not evidence
for it: a zero *count* on one bounded rectangle says nothing about the location
of zeros outside it, and nothing about infinitely many zeros.  See
`codex/RELEASE_GATE_r331b.md` item F8, whose own words are that "any release text
implying more is the failure mode this project has already been audited for."

**AND "ZERO-COUNT" OVERSTATES IT, including in this theorem's own name.**
Nothing here is counted.  The left-hand side is an **unevaluated** contour
integral and the right-hand side an **unevaluated** multiplicity sum over the
set `finite_zeros_rectangle` produces.  No value is computed -- not 1, not 2,
not anything -- and nothing is proved about where the interior zeros lie.
`RiemannXiFullRectangleBoundary_r331e`'s own docstring states the same four
non-claims for its rectangle: not an evaluation of the contour integer, not a
proof that the multiplicity sum equals the on-line count, not a proof that all
interior zeros lie on the critical line, not `riemannHypothesis_below_15`.  The
name is kept -- renaming a proved theorem is not the repair -- but it must never
be quoted without this paragraph.

**FRESHNESS, measured rather than assumed, and it resolves cleanly.**
`lake build --no-build` reports `r331b`, `RiemannXiTopUnion` and this module
out-of-date, which would make the table above rest on stale artifacts.  It does
not, and the reason is a timestamp:

* `RiemannXiTopUnion.lean`'s olean is dated 2026-09-04 while its source is dated
  2026-09-25, so Lake invalidates it -- but the source was **touched**
  (checkout/copy), not edited.
* Re-elaborating that **current** source today: exit 0, zero errors, zero
  warnings, 23.5 s, 5.6 GB peak.
* The olean it produces is **md5-identical** to the one on disk
  (`04837f46e152d90977edd8db588c8258`).
* This module then elaborates against a 10,058-olean farm carrying that freshly
  built artifact: exit 0, all three theorems on the three-axiom bar, zero
  the proof-gap axiom, zero `ofReduceBool`.

So Lake's verdict is an artifact of modification times, and the verification
above is current, not historical.  What is still NOT claimed is a full-chain
rebuild from scratch: the 18 box bridges and 4,343 panel modules were loaded
from oleans, not re-elaborated, and doing that is days of compute.

**AUTHORISATION, unchanged by this edit.**  The release gate's **G4** (Pablo
reviews the endgame chain live -- the referee step) and **G5** (explicit
go-ahead to push) are NOT satisfied by this correction and are not claimed to be.
This module is also NOT yet imported from `PF.lean`, so it sits outside the
`PFClosure` CI gate; bringing it inside is part of the referee step, not a
side effect of fixing a stale sentence.

## What this module needs, exactly

Reading the literal r327/r328/r329b statements, the entire downstream chain requires
exactly ONE hypothesis:

    hTop : ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1 → riemannXiEntire ⟨σ, 15⟩ ≠ 0

Everything else is already discharged unconditionally in the repository:

| piece | source | status |
|---|---|---|
| right vertical `ξ⟨1,t⟩ ≠ 0` | `r328.riemannXiEntire_ne_zero_on_re_one` | proved, no hypotheses |
| left vertical `ξ⟨0,t⟩ ≠ 0` | `r328.riemannXiEntire_ne_zero_on_re_zero` | proved, no hypotheses |
| corners `ξ(0) = ξ(1) = 1/2` | `r328.riemannXiEntire_zero/one_ne_zero` | proved |
| top edge left half `[0,1/2]` | `r328.top_edge_nonvanishing_of_right_half` | proved from r326 reflection |
| bottom edge `[0,1]` | `r329b.bottomEdgeZeroFree_proved` | **DISCHARGED unconditionally** |
| SW-corner witness | `r328.riemannXiEntire_z15_ne_zero` | proved |
| argument principle | `r327.rectangleZeroCount_riemannXiEntire_self_contained` | proved |

So the top half-edge is the sole residual, and the r331b box campaign discharges it.

## Note on r330

`RiemannXiTopEdgeScaffolding_r330` reaches the same `hTop` shape
(`H_TOP_of_taylor_hypotheses`) but only CONDITIONALLY: it still requires an unproven
uniform second-derivative bound `|f''| ≤ 1/1000` on `[1/2, 1]` as the hypothesis
`hTaylor`.  The r331b box route needs no such hypothesis.  r330 is therefore an
alternative route that this module does NOT use, and after this lands it is
superseded scaffolding rather than a load-bearing dependency.  It should not be
deleted without a separate decision, but the release notes must not present it as
part of the proved chain.

SPDX-License-Identifier: Apache-2.0
-/

import PF.Analytic.RiemannXiTopUnion
import PF.Analytic.RiemannXiBottomEdgeUnconditional_r329b

namespace PrincipiaTractalis.RiemannXiT15Endgame

open Complex Set MeasureTheory
open scoped Real
open PrincipiaTractalis.RiemannXiEntire
open PrincipiaTractalis.RiemannXiRectangleCount
open PrincipiaTractalis.RiemannXiBoundaryT15
open PrincipiaTractalis.RiemannXiBottomEdgeUnconditional
-- `finite_zeros_rectangle`, `RectangleIntegral'` and
-- `rectangleBorder_subset_rectangle` live in `Zeta23.Analytic`;
-- r328 (line 73) and r329b (line 83) both open it.
open Zeta23.Analytic

/-! ## §1 — H_TOP, discharged by the r331b box campaign -/

/-- **H_TOP** — the sole residual of the r328/r329b boundary reduction, now
discharged unconditionally by the 18-box certified partition of `[1/2, 1]`. -/
theorem H_TOP :
    ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1 → riemannXiEntire (⟨σ, 15⟩ : ℂ) ≠ 0 :=
  PrincipiaTractalis.RiemannXiTopUnion.H_TOP_discharged

/-! ## §2 — Full rectangle boundary zero-free -/

/-- **`boundary_zero_free_T15`** — `ξ` does not vanish anywhere on the border of
the `T = 15` rectangle `[0,1] × [0,15]`.  Unconditional. -/
theorem boundary_zero_free_T15 :
    ∀ s ∈ RectangleBorder z15 w15, riemannXiEntire s ≠ 0 :=
  boundary_zero_free_of_top_right_half H_TOP

/-! ## §3 — The unconditional exact zero-count identity -/

/-- **★★★ `xi_T15_zero_count_identity_unconditional` ★★★** — the exact zero-count
identity for the classical entire Riemann ξ on the `T = 15` rectangle, with NO
remaining hypotheses.

The statement is copied verbatim from
`RiemannXiBottomEdgeUnconditional.xi_T15_exact_zero_count_identity_top_only` so that
any drift in that statement is a build error here rather than a silent mismatch. -/
theorem xi_T15_zero_count_identity_unconditional :
    RectangleIntegral' (fun s => logDeriv riemannXiEntire s) z15 w15
      = ∑ ρ ∈ (finite_zeros_rectangle
              (riemannXiEntire_analyticOnNhd _)
              (rectangleBorder_subset_rectangle z15 w15 z15_mem_RectangleBorder)
              (boundary_zero_free_of_top_right_half H_TOP z15
                  z15_mem_RectangleBorder)).toFinset,
          (analyticOrderNatAt riemannXiEntire ρ : ℂ) :=
  xi_T15_exact_zero_count_identity_top_only H_TOP

end PrincipiaTractalis.RiemannXiT15Endgame

/-! ## §Axiom check -/

#print axioms PrincipiaTractalis.RiemannXiT15Endgame.H_TOP
#print axioms PrincipiaTractalis.RiemannXiT15Endgame.boundary_zero_free_T15
#print axioms PrincipiaTractalis.RiemannXiT15Endgame.xi_T15_zero_count_identity_unconditional
