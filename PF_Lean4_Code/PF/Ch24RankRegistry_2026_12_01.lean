/-
# PF.Ch24RankRegistry_2026_12_01

**Date**: 2026-12-01
**Landing**: ch24's Mordell–Weil rank claims, in ONE kernel-checked theorem.

## Why this file exists

`ch24` lists, as kernel-verified, **sixteen** curves with
`1 ≤ Module.rank ℤ E(ℚ)`, two **exact** ranks, and two strengthenings —
and it corrects its own earlier counts of "five" and "eleven" to sixteen.
Every one of those claims is true. **Nothing checked the list.** The
existing bundle, `BSDSubstratePositionFullRankOneBundle_2026_11_16`,
covers **ten**; the chapter's sixteen was asserted in prose only, and the
ledger's `entry_bsd_rank_ge_one` note still said "fifteen such curves
… by the 2026-11-16 count" while pointing at a single curve's theorem.

`ch24_rank_registry` below is the whole chapter-24 rank picture as one
declaration with **no hypotheses**: sixteen lower bounds, two
strengthenings, two exact values. A single `#print axioms` on it now
covers the entire set, so a referee gets the count and the axiom bar in
one line instead of twenty file visits.

## What was actually wrong, and it was the GATE, not the mathematics

Five of the sixteen were **outside `PF.lean`'s closure** — `E_80b`,
`E_91a1`, `E_102a1`, `E_131a1`, `E_141a1`. Their oleans existed, their
theorems were unconditional, and the chapter counted them; but the
aggregator that defines "gated" did not import them, so the chapter's
claim rested on five modules no gate covered. That is the
`PF.lean`-aggregator trap, and the repair is the import, not a weaker
claim. This file imports all sixteen, so importing *it* gates the set.

A second, benign one: `E80b_RankOneCapstonePartial_2026_11_11`'s header
listed "the final `E_80b_rank_ge_one` theorem" under **"NOT yet delivered
(future sessions)"** while proving it at line 392. A header that denies
its own file. Corrected in place; the filename keeps "Partial" because
other listed items genuinely are outstanding.

## TWO NAMING TRAPS, both load-bearing, both visible in the statement

1. **`E43a1` and `E_43a1` are different Lean objects** for the same LMFDB
   curve — `E43a1RankOne_r135` defines `⟨0,1,1,0,0⟩`, while
   `BSD_HeegnerRank1ProofE43a1` defines its own `E_43a1` by a `where`
   block. `appK` already records that the rank-≥1 discharges run "across
   two naming patterns", and this is it. The registry uses, for each
   curve, the object its *genuine* theorem is about.
2. **The two exact-rank theorems are both about an object called
   `Ecurve`, and they are DIFFERENT CURVES** —
   `Ch24DescentRatBridge20261017.Ecurve` is `y² = x³ + x` (conductor 64)
   and `Ch24DescentSubRatBridge20261114.Ecurve` is `y² = x³ − x`
   (32a2). The second theorem is *named* `Ecurve32a2_rank_eq_zero` but
   there is no object called `Ecurve32a2`. Read unqualified, the two
   conjuncts would look like the same claim twice.

Every name below is therefore written **fully qualified**. Nothing is
`open`ed. The verbosity is the point.

## What this is NOT

Not BSD, and not progress toward it. These are **algebraic**
(Mordell–Weil) ranks on mathlib's `Module.rank`; mathlib has no
`L(E,s)`, so no analytic rank is involved anywhere and the Clay equality
is untouched. Sixteen of the twenty are **lower bounds only** — "rank
exactly n" remains unreachable for those, independently of the
L-function gap. The two exact values are rank 0, obtained by 2-descent
whose engine is mathlib's own `not_fermat_42` (and this corpus's
`not_fermat_42_sub`), and the method does **not** transfer to the
rank-≥1 family, which has trivial 2-torsion.

## Kernel status

Zero project axioms; only `propext, Classical.choice, Quot.sound`.
-/

import PF.E37a1RankOne_r134
import PF.E43a1RankOne_r135
import PF.E53a1RankOne_r136
import PF.E61a1RankOne_r137
import PF.E79a1RankOne_r138
import PF.E80b_RankOneCapstonePartial_2026_11_11
import PF.E83a1RankOne_r139
import PF.E89a1RankOne_r140
import PF.E91a1RankOneCapstone_2026_10_22
import PF.E101a1RankOne_r141
import PF.E102a1RankOneCapstone_2026_11_11
import PF.E106a1RankOne_r142
import PF.E131a1RankOneCapstone_2026_11_11
import PF.E141a1RankOneCapstone_2026_11_11
import PF.E389a1RankOne_r143
import PF.E5077a1RankOne_r144
import PF.E389a1RankTwo_r154
import PF.E5077a1RankThree_r169
import PF.Ch24Descent2TorsionRatBridge_2026_10_17
import PF.Ch24DescentSub2TorsionRatBridge_2026_11_14

namespace PrincipiaTractalis.Ch24RankRegistry

/-! ## §1 — The sixteen rank-≥1 curves, exactly ch24's list

Conductor order, as the chapter prints them: 37a1, 43a1, 53a1, 61a1,
79a1, 80b, 83a1, 89a1, 91a1, 101a1, 102a1, 106a1, 131a1, 141a1, 389a1,
5077a1. -/

/-- **The sixteen lower bounds, as one Prop.** No hypotheses. -/
theorem sixteen_rank_ge_one :
    (1 ≤ Module.rank ℤ
      PrincipiaTractalis.DuplicationFormula37a1.E37a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E43a1RankOne.E43a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E53a1RankOne.E53a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E61a1RankOne.E61a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E79a1RankOne.E79a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E80b_RankOne20261111.E_80b.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E83a1RankOne.E83a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E89a1RankOne.E89a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.BSD_HeegnerRank1ProofE91a1.E_91a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E101a1RankOne.E101a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.BSD_HeegnerRank1ProofE102a1.E_102a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E106a1RankOne.E106a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.BSD_HeegnerRank1ProofE131a1.E_131a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.BSD_HeegnerRank1ProofE141a1.E_141a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E389a1RankOne.E389a1.toAffine.Point)
    ∧ (1 ≤ Module.rank ℤ
      PrincipiaTractalis.E5077a1RankOne.E5077a1.toAffine.Point) :=
  ⟨PrincipiaTractalis.E37a1RankOne.E37a1_rank_ge_one,
   PrincipiaTractalis.E43a1RankOne.E43a1_rank_ge_one,
   PrincipiaTractalis.E53a1RankOne.E53a1_rank_ge_one,
   PrincipiaTractalis.E61a1RankOne.E61a1_rank_ge_one,
   PrincipiaTractalis.E79a1RankOne.E79a1_rank_ge_one,
   PrincipiaTractalis.E80b_RankOneCapstonePartial20261111.E_80b_rank_ge_one,
   PrincipiaTractalis.E83a1RankOne.E83a1_rank_ge_one,
   PrincipiaTractalis.E89a1RankOne.E89a1_rank_ge_one,
   PrincipiaTractalis.E91a1RankOneCapstone20261022.E91a1_rank_ge_one,
   PrincipiaTractalis.E101a1RankOne.E101a1_rank_ge_one,
   PrincipiaTractalis.E102a1RankOneCapstone20261111.E102a1_rank_ge_one,
   PrincipiaTractalis.E106a1RankOne.E106a1_rank_ge_one,
   PrincipiaTractalis.E131a1RankOneCapstone20261111.E131a1_rank_ge_one,
   PrincipiaTractalis.E141a1RankOneCapstone20261111.E141a1_rank_ge_one,
   PrincipiaTractalis.E389a1RankOne.E389a1_rank_ge_one,
   PrincipiaTractalis.E5077a1RankOne.E5077a1_rank_ge_one⟩

/-! ## §2 — The two strengthenings

Two of the sixteen carry more than `≥ 1`: 389a1 reaches 2 by a regulator
determinant, 5077a1 reaches 3. Both still lower bounds. -/

/-- **The sharp bounds for 389a1 and 5077a1.** -/
theorem two_strengthenings :
    (2 ≤ Module.rank ℤ
      PrincipiaTractalis.E389a1RankOne.E389a1.toAffine.Point)
    ∧ (3 ≤ Module.rank ℤ
      PrincipiaTractalis.E5077a1RankOne.E5077a1.toAffine.Point) :=
  ⟨PrincipiaTractalis.E389a1RankTwo.E389a1_rank_ge_two,
   PrincipiaTractalis.E5077a1RankThree.E5077a1_rank_ge_three⟩

/-! ## §3 — The two EXACT ranks, and they are different curves

`y² = x³ + x` (conductor 64) and `y² = x³ − x` (32a2). Both named
`Ecurve` in their own files; see the header. These are the only exact
Mordell–Weil ranks in the corpus. -/

/-- **Both exact rank-0 values, with the two curves visibly distinct.** -/
theorem two_exact_rank_zero :
    (Module.rank ℤ
      PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve.toAffine.Point = 0)
    ∧ (Module.rank ℤ
      PrincipiaTractalis.Ch24DescentSubRatBridge20261114.Ecurve.toAffine.Point
        = 0) :=
  ⟨PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve_rank_eq_zero,
   PrincipiaTractalis.Ch24DescentSubRatBridge20261114.Ecurve32a2_rank_eq_zero⟩

/-! ## §4 — The registry -/

/-- **★ ch24's Mordell–Weil rank registry, in one declaration. ★**

Sixteen lower bounds, two strengthenings, two exact values — twenty
claims, no hypotheses, one axiom print. This is the object a referee
should be pointed at when the chapter says "sixteen": the count is now
checkable from the type.

Algebraic ranks only. No `L(E,s)` exists at this pin, so no analytic
rank appears here and the Birch–Swinnerton-Dyer equality is untouched. -/
theorem ch24_rank_registry :
    ((1 ≤ Module.rank ℤ
        PrincipiaTractalis.DuplicationFormula37a1.E37a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E43a1RankOne.E43a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E53a1RankOne.E53a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E61a1RankOne.E61a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E79a1RankOne.E79a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E80b_RankOne20261111.E_80b.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E83a1RankOne.E83a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E89a1RankOne.E89a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.BSD_HeegnerRank1ProofE91a1.E_91a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E101a1RankOne.E101a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.BSD_HeegnerRank1ProofE102a1.E_102a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E106a1RankOne.E106a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.BSD_HeegnerRank1ProofE131a1.E_131a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.BSD_HeegnerRank1ProofE141a1.E_141a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E389a1RankOne.E389a1.toAffine.Point)
      ∧ (1 ≤ Module.rank ℤ
        PrincipiaTractalis.E5077a1RankOne.E5077a1.toAffine.Point))
    ∧ ((2 ≤ Module.rank ℤ
        PrincipiaTractalis.E389a1RankOne.E389a1.toAffine.Point)
      ∧ (3 ≤ Module.rank ℤ
        PrincipiaTractalis.E5077a1RankOne.E5077a1.toAffine.Point))
    ∧ ((Module.rank ℤ
        PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve.toAffine.Point
          = 0)
      ∧ (Module.rank ℤ
        PrincipiaTractalis.Ch24DescentSubRatBridge20261114.Ecurve.toAffine.Point
          = 0)) :=
  ⟨sixteen_rank_ge_one, two_strengthenings, two_exact_rank_zero⟩

end PrincipiaTractalis.Ch24RankRegistry

/-! ## Axiom audit — LIVE, not commented out -/

#print axioms PrincipiaTractalis.Ch24RankRegistry.sixteen_rank_ge_one
#print axioms PrincipiaTractalis.Ch24RankRegistry.two_strengthenings
#print axioms PrincipiaTractalis.Ch24RankRegistry.two_exact_rank_zero
#print axioms PrincipiaTractalis.Ch24RankRegistry.ch24_rank_registry
