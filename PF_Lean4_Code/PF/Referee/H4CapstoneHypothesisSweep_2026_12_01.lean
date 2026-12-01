/-
# PF.Referee.H4CapstoneHypothesisSweep_2026_12_01

**Date**: 2026-12-01
**Landing**: countermodel risk **H4** — the systematic unused-hypothesis sweep
over the capstone set — carried out, with its findings in the kernel.

## What H4 asked

`codex/UNIFICATION_COUNTERMODEL_LEDGER.md`: *"**H4** — Systematic
unused-hypothesis sweep across all capstones | Lean's unused-variable linter
over the capstone set | mechanical"*. Unprobed since written; the last of the
four risks.

## The sweep, and a correction to its own method

`linter.unusedVariables` is **never disabled anywhere in this tree** (checked),
and the tree elaborates clean, so a genuinely unused binder can only survive by
being marked unused by the author — an `_`-prefixed name. Sweeping 10,913
sources for capstone-shaped declarations (`capstone`, `_established`,
`_settled`, `_resolved`, `_verdict`, `refereeScope`, `_holds`, `_closure`,
`_bundle`, `_complete`) gives **1,341** declarations, of which **7** carry
`_`-marked binders — **8** binders in total.

**But an `_` prefix does not mean unused; it only suppresses the warning.**
Testing whether each binder actually occurs in its proof body cuts 8 to **6**:
`hs_sigma_scaffolds_imply_wave56_named_gap_closure`'s two `_`-marked scaffolds
are both *used*, as the first two components of its conjunction. A sweep on the
prefix alone over-reports by a quarter. The six that survive:

| capstone | binder | verdict |
|---|---|---|
| `perelman_anchor_yields_simultaneous_clay_closure` | `_anchor` | unused **and** inert — §1 |
| `PF_BSD_capstone_yields_Clay_BSD_standardV2_conditional` | `_h` | unused; not conditional — §2 |
| `…V3_conditional` | `_h` | same |
| `…V4_conditional` | `_h` | same |
| `…V5_conditional` | `_h` | same |
| `yang_mills_construction_complete` | `_hN` | unused; already disclosed — §3 |

So 1,335 of 1,341 capstones use every hypothesis they declare. The sweep's value
is the six, and four of them are one defect inherited four times.

## §1 — the Perelman anchor hypothesis is doubly empty

`perelman_anchor_yields_simultaneous_clay_closure` takes
`(_anchor : PerelmanAnchorInput)` and never uses it; its proof draws everything
from the `SimultaneousClayClosureBundle` fields. That alone would be a naming
defect, the theorem's name advertising a dependency its proof does not have.

It is worse than unused, and the reason is instructive.
`PerelmanAnchorInput : Prop := (framework_alpha).a_Poincare = 1`, and
`α_Poincare` is **defined** to be `1` — `perelmanAnchorInput_holds` proves it by
`unfold α_Poincare; norm_num`. So the hypothesis is **provable**, and by
`provable_antecedent_is_inert` it transmits nothing *whether or not it is used*.
§1 states both facts.

**This is not a claim about Perelman's theorem.** Perelman's result is real and
Clay-awarded, and it is the corpus's one settled external anchor. What is empty
is this *encoding* of it: an assertion about a definition the corpus wrote down.
`entry_alpha_values` already registers the α-values as `.posit` — "DEFINITIONS,
not derivations" — so a Prop asserting that one of them equals its definition is
a tautology by construction. Same defect class as the eight refuted oracle Props
and `HilbertPolyaProgramConjecture`: the mathematics named is real, the Lean
encoding of it is not load-bearing.

## §2 — four capstones named `_conditional` are not conditional

Each of `…standardV2_conditional` through `…V5_conditional` has, as its entire
proof, the corresponding *unconditional* theorem sitting directly above it, with
the hypothesis discarded. By `provable_consequent_is_inert` each is therefore
equivalent to `True`: the consequent is already available, so the implication
holds for every antecedent and says nothing. §2 proves that for all four.

They are strictly redundant with the unconditional versions. **Nothing is
deleted here** — deletion is Pablo's call, and the names are cited — but the
kernel now records that the four add no content. Note also what the
unconditional versions rest on: `algebraicRankV5` **is** `analyticRankV5`, which
the ledger already discloses, so off the 20-curve set the Clay equality is
`0 = 0`.

## §3 — the Yang-Mills one is corroboration, not a new finding

`yang_mills_construction_complete (N : ℕ) (_hN : N ≥ 2)` does not use `_hN`, and
its docstring already carries a ⚠ caveat that the proof runs against the zero
placeholder (`Q = 0`, so the exponential is `1` and the Dirac integral is `1`).
The unused gauge-rank hypothesis is *evidence for that caveat*: a construction
that cannot depend on `N` is not constructing a gauge theory. Recorded as
corroboration; the file was already honest.

## Scope

A sweep plus three findings. It proves nothing about Yang–Mills, BSD or
Poincaré, and withdraws no result — what it establishes is that six declared
hypotheses carry no weight, and that two of the eight flagged binders were my
own method's false positives.

## Kernel status

Zero project axioms; only `propext, Classical.choice, Quot.sound`.
-/

import PF.Referee.PerelmanAnchoredSimultaneousClosure
import PF.Referee.BSDCapstoneTypedBridgeV2
import PF.Referee.BSDCapstoneTypedBridgeV3
import PF.Referee.BSDCapstoneTypedBridgeV4
import PF.Referee.BSDCapstoneTypedBridgeV5
import PF.Referee.ODetImpossibility_2026_11_29
import PF.Analytic.ExternalRHBridge_2026_11_30

namespace PF.Referee.H4CapstoneHypothesisSweep

open PrincipiaTractalis.ODetImpossibility
open PrincipiaTractalis.ExternalRHBridge

/-! ## §1 — The Perelman anchor hypothesis: provable, hence inert -/

/-- **The anchor input is equivalent to `True`.** It says
    `(framework_alpha).a_Poincare = 1` where `α_Poincare` is *defined* to be
    `1`, and `perelmanAnchorInput_holds` discharges it by unfolding. -/
theorem perelman_anchor_input_iff_true :
    PF.Referee.PerelmanAnchoredSimultaneousClosure.PerelmanAnchorInput ↔ True :=
  iff_true_intro
    PF.Referee.PerelmanAnchoredSimultaneousClosure.perelmanAnchorInput_holds

/-- **★ Therefore the anchor hypothesis is inert in every capstone that takes
    it.** For every `Q` whatsoever, assuming the anchor and concluding `Q` is
    logically the same as asserting `Q` — so the measured fact that
    `perelman_anchor_yields_simultaneous_clay_closure` never uses `_anchor` is
    not an oversight to be repaired by using it. There is nothing to use. -/
theorem perelman_anchor_input_is_inert (Q : Prop) :
    (PF.Referee.PerelmanAnchoredSimultaneousClosure.PerelmanAnchorInput → Q) ↔ Q :=
  provable_antecedent_is_inert
    PF.Referee.PerelmanAnchoredSimultaneousClosure.perelmanAnchorInput_holds Q

/-- And so the anchor is never `Informative`, in O-DET's sense. -/
theorem perelman_anchor_never_informative (Q : Prop) :
    ¬ Informative
        PF.Referee.PerelmanAnchoredSimultaneousClosure.PerelmanAnchorInput Q :=
  fun h => h (perelman_anchor_input_is_inert Q)

/-! ## §2 — The four `_conditional` BSD capstones are equivalent to `True` -/

/-- **V2's "conditional" capstone is inert** — its consequent is already
    proved unconditionally directly above it, so the implication holds for
    every antecedent and carries no information. -/
theorem bsdV2_conditional_is_inert (A : Prop) :
    (A → PF.Referee.StandardClayStatements.Clay_BSD_Standard
      PF.Referee.BSDCapstoneTypedBridgeV2.PF_BSDEncodingV2) ↔ True :=
  provable_consequent_is_inert
    PF.Referee.BSDCapstoneTypedBridgeV2.PF_BSD_capstone_yields_Clay_BSD_standardV2 A

/-- V3, same. -/
theorem bsdV3_conditional_is_inert (A : Prop) :
    (A → PF.Referee.StandardClayStatements.Clay_BSD_Standard
      PF.Referee.BSDCapstoneTypedBridgeV3.PF_BSDEncodingV3) ↔ True :=
  provable_consequent_is_inert
    PF.Referee.BSDCapstoneTypedBridgeV3.PF_BSD_capstone_yields_Clay_BSD_standardV3 A

/-- V4, same. -/
theorem bsdV4_conditional_is_inert (A : Prop) :
    (A → PF.Referee.StandardClayStatements.Clay_BSD_Standard
      PF.Referee.BSDCapstoneTypedBridgeV4.PF_BSDEncodingV4) ↔ True :=
  provable_consequent_is_inert
    PF.Referee.BSDCapstoneTypedBridgeV4.PF_BSD_capstone_yields_Clay_BSD_standardV4 A

/-- V5, same. -/
theorem bsdV5_conditional_is_inert (A : Prop) :
    (A → PF.Referee.StandardClayStatements.Clay_BSD_Standard
      PF.Referee.BSDCapstoneTypedBridgeV5.PF_BSDEncodingV5) ↔ True :=
  provable_consequent_is_inert
    PF.Referee.BSDCapstoneTypedBridgeV5.PF_BSD_capstone_yields_Clay_BSD_standardV5 A

/-! ## §3 — Capstone -/

/-- **★★ H4 CARRIED OUT. ★★**

    The measurement is in the header — 1,341 capstone-shaped declarations, 7
    with `_`-marked binders, 8 binders, **2 of them my own method's false
    positives**, 6 genuinely unused. What the kernel adds:

    1. The Perelman anchor input is `True` and therefore **inert for every
       consequent**, so its unusedness in the simultaneous-closure capstone is
       not a repairable oversight.
    2. All four BSD `_conditional` capstones are **equivalent to `True`**, their
       consequents being unconditionally available.

    Nothing is withdrawn and nothing is deleted. The Yang–Mills case (§3 of the
    header) was already disclosed by its own docstring. -/
theorem h4_sweep_carried_out :
    (PF.Referee.PerelmanAnchoredSimultaneousClosure.PerelmanAnchorInput ↔ True)
    ∧ (∀ Q : Prop,
        ¬ Informative
          PF.Referee.PerelmanAnchoredSimultaneousClosure.PerelmanAnchorInput Q)
    ∧ (∀ A : Prop, (A → PF.Referee.StandardClayStatements.Clay_BSD_Standard
        PF.Referee.BSDCapstoneTypedBridgeV2.PF_BSDEncodingV2) ↔ True)
    ∧ (∀ A : Prop, (A → PF.Referee.StandardClayStatements.Clay_BSD_Standard
        PF.Referee.BSDCapstoneTypedBridgeV3.PF_BSDEncodingV3) ↔ True)
    ∧ (∀ A : Prop, (A → PF.Referee.StandardClayStatements.Clay_BSD_Standard
        PF.Referee.BSDCapstoneTypedBridgeV4.PF_BSDEncodingV4) ↔ True)
    ∧ (∀ A : Prop, (A → PF.Referee.StandardClayStatements.Clay_BSD_Standard
        PF.Referee.BSDCapstoneTypedBridgeV5.PF_BSDEncodingV5) ↔ True) :=
  ⟨perelman_anchor_input_iff_true,
   perelman_anchor_never_informative,
   bsdV2_conditional_is_inert,
   bsdV3_conditional_is_inert,
   bsdV4_conditional_is_inert,
   bsdV5_conditional_is_inert⟩

end PF.Referee.H4CapstoneHypothesisSweep

/-! ## Axiom audit — LIVE, not commented out -/

#print axioms PF.Referee.H4CapstoneHypothesisSweep.perelman_anchor_input_iff_true
#print axioms PF.Referee.H4CapstoneHypothesisSweep.perelman_anchor_input_is_inert
#print axioms PF.Referee.H4CapstoneHypothesisSweep.perelman_anchor_never_informative
#print axioms PF.Referee.H4CapstoneHypothesisSweep.bsdV2_conditional_is_inert
#print axioms PF.Referee.H4CapstoneHypothesisSweep.bsdV3_conditional_is_inert
#print axioms PF.Referee.H4CapstoneHypothesisSweep.bsdV4_conditional_is_inert
#print axioms PF.Referee.H4CapstoneHypothesisSweep.bsdV5_conditional_is_inert
#print axioms PF.Referee.H4CapstoneHypothesisSweep.h4_sweep_carried_out
