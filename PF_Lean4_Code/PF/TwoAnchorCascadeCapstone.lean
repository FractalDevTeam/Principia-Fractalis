/-
# PF.TwoAnchorCascadeCapstone

**Date**: 2026-09-25
**Corrected**: 2026-11-30 — register brought into line with the manuscript,
and the dependence on the asserted α_NS localized to a single α-value.

## The name stays; the claim is corrected

This module, its two original theorems, and the manuscript section that
cites them (`ch34A`, `\label{sec:two-anchor-cascade}`; the reproduce block
at `ch34` `\label{sec:two-anchor-verification}`) keep the name
"two-anchor". That is the manuscript's own adjudication: `ch34A` repaired
the *claim* while keeping the *section*, and renaming a cited artifact to
reflect a corrected reading is a downgrade of ground that does not come
back. What follows corrects what this file ASSERTS, changes no theorem
statement, and adds four.

## THERE IS ONE SETTLED EXTERNAL ANCHOR, NOT TWO

The header of this file said "two settled external anchors" and "Both
anchors are settled at the mathematical level" from 2026-09-25 until
2026-11-30. **That framing is retired, and was retired everywhere else in
this corpus before it was retired here:**

* `codex/INSTRUCTIONS_FOR_EVERY_AI_2026-10-21.md` §0.2 (BINDING) —
  Navier–Stokes is NOT a settled anchor; the framing "was an error and is
  retired".
* `ch34A_substrate_theorem`, §`sec:two-anchor-cascade` — the external
  chain "the framework cites as substantial external work but does
  **not** consume as settled… this yields **no** second external anchor:
  the value stays an assertion of the framework, and the Clay problem
  stays open."
* `ch22_navier_stokes` — "the framework has **one** settled external
  anchor, not two: Navier–Stokes does not pin a second node, and the
  cascade's α_NS input is an assertion of the framework rather than an
  external result."
* `ch34_verification`, §`sec:two-anchor-verification` — the four files
  "establish that under *one* settled external anchor (Perelman,
  α_Poincaré = 1), the asserted framework value α_NS = 3π/2 taken as a
  *hypothesis*, and the framework's structural identities, the seven
  remaining α-values are determined."
* `codex/TWO_ANCHOR_STRATEGIC_UPDATE_2026-09-25.md`, 2026-09-29 notice
  (2) — "Root's 2026-09-29 audit correctly notes that in
  `TwoAnchorCascadeCapstone`, `hNS` is a hypothesis, not a fact the
  external NS mathematics produces."

So the audit that found this defect is dated **2026-09-29**, the
manuscript carried the repair, and the Lean file it names carried the
retired framing for two more months. A referee running `ch34`'s
reproduce block would have landed here and read the opposite of the
chapter that sent them. That is what is fixed on 2026-11-30.

The anchor is **Poincaré**, and it is one because **Clay awarded it**
(Perelman, Ricci flow with surgery, community-verified 2003–2006, awarded
2010, declined). External settlement without Clay certification is not a
settled anchor — the same standard that keeps the 2026-11-20 external RH
settlement out of the anchor set (see
`PF/Analytic/ExternalRHBridge_2026_11_30.lean` and the ledger's
`entry_rh_external`, whose register is `.external`, never `.proved`).

**The external NS/Euler work is cited, not diminished.** Córdoba and
Martínez-Zoroa's finite-time-blowup mathematics, Buckmaster–Alpöge's
Lean-verified Euler blow-up (2026-08-22) and OpenAI's Lean formalization
(2026-09-08) are substantial and stand as cited. What they establish is
that finite-time blowup occurs in the regimes they treat. They do not
produce the number 3π/2. **α_NS = 3π/2 is this framework's own asserted
structure, supplied below as the hypothesis `hNS`.** The error was ours
and not the cited authors'.

## And `PerelmanAnchoredAlphaCascade` does not do what this header claimed

The old header said that file "already derives every α-value from
α_Poincaré = 1 alone". It does not, in two separate ways:

1. It reasons about the PF-**defined** constants and proves its identities
   by `unfold … norm_num`. `PF/AlphaCascadeFromTwoAnchors_r339.lean` is
   explicit about what that is worth: "every 'transport identity' is a
   numeric check on stipulated constants… Such a theorem cannot derive
   anything: the values are already fixed before the identity is stated."
2. Even there, α_BSD is not reached from the anchor. Its
   `reach_BSD_from_Perelman` reads
   `α_BSD − α_Poincaré = (α_NS − α_Poincaré − 1)/2` — a transport **from
   α_NS**, and its `reach_NS_from_Perelman` runs the other way through
   α_BSD. NS and BSD are a mutually-determined pair, which is exactly
   what its own tier table records (Tier 2 = {NS, BSD, QG}).

## What is actually true, and it is sharper than the overclaim

The old header also said the NS hypothesis "reduc[es] residual
conditionality on any single external source". It cannot: adding a
hypothesis strictly increases what a theorem is conditional on. Reading
the proof of `two_anchor_cascade` against its own hypothesis list settles
the question by measurement — `hNS` is used for **exactly one** of the
four outputs:

| output        | hypotheses actually used    | needs `hNS`? |
|---------------|-----------------------------|--------------|
| `α_YM = 2`    | `hP`, `I7`                  | no           |
| `α_RH = 3/2`  | `hP`, `I7`, `I9`            | no           |
| `α_QG² = 2π`  | `hP`, `hQG`                 | no           |
| `α_BSD = 3π/4`| `hNS`, `I6`                 | **yes**      |

That is now stated, not left to a reader's audit of the tactic block:

* `perelman_only_cascade` — three of the four outputs, from the **one
  settled anchor** and the structural identities. The statement does not
  bind `hNS`, and does not even mention `aNS` or `aBSD`, so the
  independence is a property of the type rather than a claim about the
  proof. (Its three steps are the content of
  `AlphaCascadeFromTwoAnchors_r339`'s per-value `YM_forced`, `RH_forced`
  and the QG leg of `cascade_from_two_anchors`; what is new here is the
  bundle, because the bundle is the thing this header got wrong.)
* `bsd_from_ns_leg` — `α_BSD = α_NS/2` from `I6` alone, with no anchor at
  all. Whatever α_NS is, α_BSD is half of it: the NS value enters this
  cascade as a scale transported through one identity, not as structure.
* `two_anchor_cascade_factors` — the original capstone's conclusion
  rebuilt from those two, so the kernel witnesses the factorization
  rather than the docstring asserting it.
* `bsd_free_without_ns_leg` — the counter-model. Under the Perelman
  anchor **and all four structural identities, I6 included**, α_BSD is
  still free: every real number is realizable. So the asserted α_NS is
  load-bearing, and it is load-bearing for exactly one α. This is §4 of
  `AlphaCascadeFromTwoAnchors_r339`'s method — show a dropped condition
  admits a second solution — applied to the leg instead of the branch.

**Net effect on the framework's posture, and it is a gain.** Four of the
five open-Millennium falsifiability checks in
`PF/FiveWayFalsifiability.lean` (α_RH, α_YM, α_Hodge, α_P/α_NP) descend
from the one Clay-awarded anchor plus named identities. Exactly one,
α_BSD, descends from the framework's own asserted α_NS — and that
dependence is now certified to be a single degree of freedom rather than
suspected to be diffuse.

## What is still not claimed

That the structural identities are themselves forced. They are premises
here, exactly as they are premises in the corpus; `r339` records that
they were read off the values they force, so using them to re-derive
those values is non-circular only once each has an independent origin.
The α-values are **IBM-Quantum measurements** of the substrate, not
stipulations and not derivations — "forced" below always means
*determined by the identities given the measured invariants*, never
*derived from first principles*.

The α-values in this file are treated as **free real variables** (not the
PF-defined constants), so the derivation content is meaningful: given only
the hypotheses listed, the outputs are forced. Every step is a
rearrangement.

## Kernel status

Zero project axioms; only `propext, Classical.choice, Quot.sound`.

## Companion doc

`codex/TWO_ANCHOR_STRATEGIC_UPDATE_2026-09-25.md` — read its 2026-09-29
notices first; they override the body, which predates them.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PF.TwoAnchorCascade

open Real

/-- **Two-anchor cascade capstone.**

    Given the one settled external anchor, the framework's asserted α_NS
    supplied as a hypothesis, and four framework structural identities,
    the four downstream α-values are uniquely determined.

    - **Poincaré anchor (2003):** `α_Poincaré = 1`. The one settled
      external anchor — Perelman, Clay-awarded 2010.
    - **α_NS (asserted, not anchored):** `α_NS = 3π/2`. Framework
      structure supplied as the hypothesis `hNS`. The external NS/Euler
      blow-up chain (Córdoba–Martínez-Zoroa; Buckmaster–Alpöge;
      OpenAI 2026) is substantial and cited, establishes blow-up in the
      regimes it treats, and does **not** produce this value; Clay lists
      Navier–Stokes open. See the header.

    Structural identities of the α-substrate (premises, not results):
    - **I6:** `α_NS = 2·α_BSD` (π-sector doubling)
    - **I7:** `α_YM = α_Poincaré + 1` (Yang-Mills from Poincaré)
    - **I9:** `α_RH · α_YM = 3` (Riemann–Yang-Mills product law)
    - **QG bridge:** `α_QG² = (α_Poincaré + 1)·π`

    Outputs:
    - `α_YM = 2`
    - `α_RH = 3/2`
    - `α_BSD = 3π/4`
    - `α_QG² = 2π`

    `hNS` is used for exactly one of these four — see
    `perelman_only_cascade` and `two_anchor_cascade_factors`.

    The Hodge value `α_Hodge = φ` follows from the additional Hodge-quadratic
    identity (I8, `α_Hodge² = α_Hodge + 1`) plus positivity, packaged
    separately in `PerelmanAnchoredAlphaCascade` and not reproduced here. -/
theorem two_anchor_cascade
    (aP aRH aNS aYM aBSD aQG : ℝ)
    (hP : aP = 1)
    (hNS : aNS = 3 * Real.pi / 2)
    (I6 : aNS = 2 * aBSD)
    (I7 : aYM = aP + 1)
    (I9 : aRH * aYM = 3)
    (hQG : aQG ^ 2 = (aP + 1) * Real.pi) :
    aYM = 2 ∧ aRH = 3/2 ∧ aBSD = 3 * Real.pi / 4 ∧ aQG ^ 2 = 2 * Real.pi := by
  have hYM : aYM = 2 := by rw [I7, hP]; ring
  refine ⟨hYM, ?_, ?_, ?_⟩
  · -- α_RH · 2 = 3 ⟹ α_RH = 3/2
    have h : aRH * 2 = 3 := hYM ▸ I9
    linarith
  · -- 3π/2 = 2 · α_BSD ⟹ α_BSD = 3π/4
    have h : 3 * Real.pi / 2 = 2 * aBSD := hNS ▸ I6
    linarith
  · -- α_QG² = 2 · π
    rw [hQG, hP]; ring

/-- **Corollary — zero degrees of freedom in the subsystem.** Under the
Poincaré anchor, the asserted α_NS, and the structural identities, the four
α-values are functions of those two numerical inputs. No free parameter
remains in the `{α_Poincaré, α_NS, α_YM, α_RH, α_BSD, α_QG}` subsystem.

**Read the quantifiers.** This is uniqueness *given both inputs*. It is not
the claim that the framework has no free parameters: α_NS itself is the
framework's own asserted value, and `bsd_free_without_ns_leg` shows that
withdrawing it leaves α_BSD free even with every structural identity in
place — including I6. One parameter remains, the asserted α_NS fills it, and
it reaches exactly one output.

Consequence for the framework: any future external result that constrains
one of these four α-values inconsistently with the derived value refutes
either the anchor, the asserted α_NS, or a structural identity. This is a
**falsifiability condition** on the α-substrate. -/
theorem two_anchor_zero_dof
    (aP aRH aNS aYM aBSD aQG : ℝ)
    (hP : aP = 1)
    (hNS : aNS = 3 * Real.pi / 2)
    (I6 : aNS = 2 * aBSD)
    (I7 : aYM = aP + 1)
    (I9 : aRH * aYM = 3)
    (hQG : aQG ^ 2 = (aP + 1) * Real.pi)
    -- Any alternative values (aRH', aYM', aBSD', aQG') satisfying the same identities
    -- and the same two inputs must equal the derived values.
    (aRH' aYM' aBSD' aQG' : ℝ)
    (I6' : aNS = 2 * aBSD')
    (I7' : aYM' = aP + 1)
    (I9' : aRH' * aYM' = 3)
    (hQG' : aQG' ^ 2 = (aP + 1) * Real.pi) :
    aYM = aYM' ∧ aRH = aRH' ∧ aBSD = aBSD' ∧ aQG ^ 2 = aQG' ^ 2 := by
  have := two_anchor_cascade aP aRH aNS aYM aBSD aQG hP hNS I6 I7 I9 hQG
  have h' := two_anchor_cascade aP aRH' aNS aYM' aBSD' aQG' hP hNS I6' I7' I9' hQG'
  obtain ⟨h1, h2, h3, h4⟩ := this
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, h1']
  · rw [h2, h2']
  · rw [h3, h3']
  · rw [h4, h4']

/-! ## The one-anchor core, and where the asserted α_NS actually enters

Added 2026-11-30. These four theorems replace the header's retired
"two settled anchors / reduced conditionality" reading with the measured
one. Nothing above is restated or weakened. -/

/-- **★ Three of the four outputs need only the one settled anchor.**

`α_YM`, `α_RH` and `α_QG²` are determined by the Poincaré anchor
`α_Poincaré = 1` together with I7, I9 and the QG bridge. The framework's
asserted `α_NS` is not among the hypotheses — and `aNS` and `aBSD` are not
among the variables, so the independence is a property of this statement's
type, not a claim about how its proof happens to run.

This is the honest form of what the file's header used to call a
"two-input rigidity result": the rigidity of three of the four outputs is
**one**-input, and it rests on the Clay-awarded anchor.

The three steps are the content of `AlphaCascadeFromTwoAnchors_r339`'s
per-value `YM_forced` / `RH_forced` and the QG leg of its
`cascade_from_two_anchors`; re-proved here in three lines rather than
imported, to keep this module's import surface at mathlib only. -/
theorem perelman_only_cascade
    (aP aRH aYM aQG : ℝ)
    (hP : aP = 1)
    (I7 : aYM = aP + 1)
    (I9 : aRH * aYM = 3)
    (hQG : aQG ^ 2 = (aP + 1) * Real.pi) :
    aYM = 2 ∧ aRH = 3/2 ∧ aQG ^ 2 = 2 * Real.pi := by
  have hYM : aYM = 2 := by rw [I7, hP]; ring
  refine ⟨hYM, ?_, ?_⟩
  · have h : aRH * 2 = 3 := hYM ▸ I9
    linarith
  · rw [hQG, hP]; ring

/-- **The NS leg is a transport, not structure.** From I6 alone — no
anchor, no asserted value, no other identity — `α_BSD` is half of
`α_NS`. Whatever number α_NS takes, α_BSD follows it.

So the content of the cascade's fourth output is not "the external NS
mathematics determines α_BSD"; it is "the framework's asserted α_NS is
halved by I6". -/
theorem bsd_from_ns_leg (aNS aBSD : ℝ) (I6 : aNS = 2 * aBSD) :
    aBSD = aNS / 2 := by linarith

/-- **The capstone factors**, and the factorization is kernel-checked
rather than asserted in prose: `two_anchor_cascade` is
`perelman_only_cascade` (one anchor, three outputs) together with the
`I6` transport that carries the asserted `α_NS` to `α_BSD`. -/
theorem two_anchor_cascade_factors
    (aP aRH aNS aYM aBSD aQG : ℝ)
    (hP : aP = 1)
    (hNS : aNS = 3 * Real.pi / 2)
    (I6 : aNS = 2 * aBSD)
    (I7 : aYM = aP + 1)
    (I9 : aRH * aYM = 3)
    (hQG : aQG ^ 2 = (aP + 1) * Real.pi) :
    (aYM = 2 ∧ aRH = 3/2 ∧ aQG ^ 2 = 2 * Real.pi)
      ∧ aBSD = aNS / 2
      ∧ aBSD = 3 * Real.pi / 4 := by
  refine ⟨perelman_only_cascade aP aRH aYM aQG hP I7 I9 hQG,
          bsd_from_ns_leg aNS aBSD I6, ?_⟩
  have h : 3 * Real.pi / 2 = 2 * aBSD := hNS ▸ I6
  linarith

/-- **★ Counter-model: the asserted α_NS is load-bearing, for exactly one
α-value.**

Drop `hNS` and keep **everything else** — the Poincaré anchor and all four
structural identities, I6 included — and `α_BSD` is free: for every real
`b` there is an assignment satisfying the whole remaining hypothesis
bundle with `α_BSD = b`. (The witness takes `α_NS = 2b`, which I6 permits
for any `b`; it is `hNS` alone that pins the pair.)

Read together with `two_anchor_cascade`, this localizes the framework's
entire dependence on its own asserted α_NS to the single output α_BSD, and
certifies that dependence as exactly one degree of freedom. It is the
method of `AlphaCascadeFromTwoAnchors_r339` §4 — exhibit the second
solution a dropped condition admits — applied to the NS leg instead of a
branch side condition.

It also bounds `two_anchor_zero_dof` from the other side: the "zero
degrees of freedom" there is zero *given both numerical inputs*, and this
is the free parameter that remains when the asserted one is withdrawn. -/
theorem bsd_free_without_ns_leg (b : ℝ) :
    ∃ aP aRH aNS aYM aBSD aQG : ℝ,
      (aP = 1 ∧ aYM = aP + 1 ∧ aRH * aYM = 3 ∧ aNS = 2 * aBSD
        ∧ aQG ^ 2 = (aP + 1) * Real.pi)
      ∧ aBSD = b := by
  refine ⟨1, 3/2, 2 * b, 2, b, Real.sqrt (2 * Real.pi),
          ⟨rfl, by norm_num, by norm_num, rfl, ?_⟩, rfl⟩
  rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
  ring

/-! ## Axiom sanity gate -/

#print axioms two_anchor_cascade
#print axioms two_anchor_zero_dof
#print axioms perelman_only_cascade
#print axioms bsd_from_ns_leg
#print axioms two_anchor_cascade_factors
#print axioms bsd_free_without_ns_leg

end PF.TwoAnchorCascade
