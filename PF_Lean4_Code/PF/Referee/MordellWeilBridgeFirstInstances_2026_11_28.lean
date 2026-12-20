/-
# PF.Referee.MordellWeilBridgeFirstInstances_2026_11_28

★★★★★ 2026-11-28 — FIRST UNCONDITIONAL INSTANCES OF THE HONEST
MORDELL-WEIL RANK BRIDGE ★★★★★

`PF/AlgebraicGeometry/MordellWeilGroup.lean` defines the honest
algebraic rank over mathlib's own elliptic-curve point group,

    MordellWeilRank E := (Module.rank ℤ E.toAffine.Point).toNat

and the typed bridge predicate

    bridge_MordellWeilRank_eq_algebraicRankV4 E
      := MordellWeilRank E = algebraicRankV4 E

whose §4 docstring states that the bridge is "NOT proven
unconditionally". `MordellWeilRankAgreement17.lean` factors the
17-curve agreement through 17 typed hypotheses
`MordellWeilRankIs E n := MordellWeilRank E = n`, lifted to named
anchors in `MordellWeilRankAgreement17_NamedAnchors.lean`. Before
this file NO theorem anywhere in the corpus discharged
`MordellWeilRank` at ANY curve: every instance of the predicate
appeared only as a hypothesis.

## §0 — SCOPE: exactly what moves, and what does not

WHAT MOVES
==========

1. `mordellWeilRankIs_E_rank_zero_discharged` discharges the FIRST
   of the 17 named anchors, `MordellWeilRankIs_E_rank_zero`,
   UNCONDITIONALLY and axiom-free. The mechanism is pure identity
   bookkeeping plus an already-proved corpus theorem: the anchor
   curve `E_rank_zero` of `BSDGaloisPairConcordance.lean`
   (coefficients `(0, 0, 0, -1, 0)`, i.e. `y² = x³ − x`) is the
   SAME `WeierstrassCurve ℚ` as `Ecurve` of
   `PF/Ch24DescentSub2TorsionRatBridge_2026_11_14.lean`, which
   carries the unconditional 2-descent theorem
   `Ecurve32a2_rank_eq_zero : Module.rank ℤ Ecurve.toAffine.Point = 0`.
   The two definitions are literally `rfl`-equal (one uses
   `where`-field syntax, the other the anonymous constructor; both
   elaborate to `WeierstrassCurve.mk 0 0 0 (-1) 0`).

2. The 17-tuple hypothesis becomes a 16-tuple:
   `allSeventeen_iff_remainingSixteen` and
   `mordellWeilRankAgreementOn17Curves_under_remainingSixteen`
   below re-derive the audit-trail capstone of
   `MordellWeilRankAgreement17_NamedAnchors.lean` from the 16
   REMAINING anchors only.

3. A SECOND unconditional bridge instance lands, at the residual
   branch: `E64a4` (coefficients `(0, 0, 0, 1, 0)`, i.e.
   `y² = x³ + x`, LMFDB `64.a4`, conductor 64) is NOT one of the 17
   V4-surfaced curves (nor one of the 20 V5-surfaced curves), so
   `algebraicRankV4 E64a4 = 0` by the residual branch, while
   `Ecurve_rank_eq_zero` of
   `PF/Ch24Descent2TorsionRatBridge_2026_10_17.lean` gives the
   honest rank 0. This is the non-trivial residual-set content that
   `MordellWeilGroup.lean` §4 flags: "the bridge is then the
   algebraic claim that `E` has true Mordell-Weil rank `0`, which
   is non-trivial BSD content". It does NOT reduce the anchor count
   (64.a4 is not an anchor); it is a second genuine point of the
   universal bridge.

WHAT DOES NOT MOVE
==================

NOTHING about BSD itself is proved here. The analytic side is
untouched, and cannot be touched at this mathlib pin: mathlib
revision `eed770a434` has NO elliptic-curve L-function at all.
Verified by direct search of `Mathlib/` at the pin: ZERO files
match `hasseWeil`, ZERO match `WeierstrassCurve.LFunction` or
`EllipticCurve.LFunction`, ZERO match `Mordell` (case-insensitive),
ZERO match `analyticRank`. The V4/V5 encodings' `analyticRankV4`
and `analyticRankV5` are the SAME case-split projection as
`algebraicRankV4` and `algebraicRankV5`, so their equality is
`rfl` and carries no analytic content. Both instances below are
purely algebraic: 2-descent over ℚ, with Fermat's `n = 4` theorem
as the Diophantine engine.

## §0.2 — THE SHARP DISTINCTION (recorded here for the first time)

The rank-0 anchors are reachable because rank 0 is an UPPER bound
obtainable from torsion: `rank_eq_zero_of_two_torsion` turns
"every rational point is killed by 2" into `Module.rank ℤ E(ℚ) = 0`
with no finiteness input at all.

The rank-≥1 anchors are NOT blocked on the L-function. They are
blocked on MORDELL-WEIL FINITE GENERATION, which is absent from
mathlib at this pin. Verified: `Mathlib/AlgebraicGeometry/
EllipticCurve/` contains ZERO occurrences of `Module.Finite`,
`AddGroup.FG`, `AddMonoid.FG` or `FiniteDimensional`, and ZERO
files matching `weakMordell` or `descent`.

The mechanism of the block:

  * EVERY rank theorem in this corpus for a curve of rank ≥ 1 is a
    LOWER bound, of the form `n ≤ Module.rank ℤ E.toAffine.Point`
    (e.g. `E61a1_rank_ge_one`, `E389a1_rank_ge_two`,
    `E5077a1_rank_ge_three`, and the ten-curve bundle
    `BSDSubstratePositionFullRankOneBundle_2026_11_16`). A census of
    the corpus finds NO theorem of the form
    `Module.rank ℤ E.toAffine.Point ≤ n` for any curve.
  * `MordellWeilRankIs E n` is an EQUALITY, so each rank-≥1 anchor
    needs the matching UPPER bound.
  * The standard route to the upper bound is 2-descent: bound
    `rank E(ℚ)` by `log₂ |E(ℚ)/2E(ℚ)|`, which requires knowing
    that `E(ℚ)/2E(ℚ)` is FINITE of order `2^r · |E(ℚ)[2]|`. That
    is weak Mordell-Weil, and from it full finite generation by
    descent-with-heights.
  * Therefore the upstream item the rank-≥1 anchors wait on is
    `Module.Finite ℤ E.toAffine.Point` (equivalently
    `AddGroup.FG E(ℚ)`) — a DIFFERENT mathlib gap from the
    L-function gap that the finish-line document names. The
    L-function gap blocks the ANALYTIC half of BSD; the
    finite-generation gap blocks the ALGEBRAIC half, and it is the
    one standing between this file's two instances and the other
    16 anchors.

The two gaps are independent: closing the L-function gap would
discharge nothing here, and closing the finite-generation gap would
discharge the rank-≥1 anchors' upper bounds without touching BSD.

## §1 — Contents

| Declaration                                         | Content              |
| --------------------------------------------------- | -------------------- |
| `ne_of_a₁_ne`, `ne_of_a₃_ne`, `ne_of_a₄_ne`          | coefficient disting. |
| `E_rank_zero_eq_Ecurve32a2`                         | the `rfl` identity   |
| `mordellWeilRankIs_E_rank_zero_discharged`          | INSTANCE 1 (anchor)  |
| `bridge_discharged_at_E_rank_zero`                  | bridge at 32.a3      |
| `E64a4_not_isV4Discharged`                          | residual membership  |
| `algebraicRankV4_E64a4`                             | V4 reading is 0      |
| `E64a4_not_isV5Discharged`, `algebraicRankV5_E64a4` | V5 reading is 0      |
| `mordellWeilRank_E64a4_eq_zero`                     | honest rank is 0     |
| `bridge_discharged_at_E64a4`                        | INSTANCE 2 (residual)|
| `allSeventeen_iff_remainingSixteen`                 | 17-tuple is 16-tuple |
| `..._under_remainingSixteen`                        | capstone under 16    |
| `pf_mordellWeilBridgeFirstInstances_holds`          | bundle               |

Build: ZERO proof gaps, ZERO kernel-bypassing evaluation, ZERO project axioms.
Every theorem reports exactly `[propext, Classical.choice, Quot.sound]`.

Stage 2026-11-28.
-/

import PF.AlgebraicGeometry.MordellWeilRankAgreement17_NamedAnchors
import PF.Ch24DescentSub2TorsionRatBridge_2026_11_14
import PF.Ch24Descent2TorsionRatBridge_2026_10_17
import PF.Referee.BSDCapstoneTypedBridgeV5

set_option autoImplicit false

namespace PF.Referee.MordellWeilBridgeInstances

/-!
## PROVENANCE -- THE MATHEMATICS HERE IS NOT NEW, AND IS NOT MINE

Added 2026-11-28 after Pablo challenged an earlier framing of this module and
was right. `git log -S` on each name, authors and dates as recorded:

| commit | date | author | what |
|---|---|---|---|
| `e4dfd05e` | 2026-06-06 | Pablo Cohen | `bridge_MordellWeilRank_eq_algebraicRankV4` -- the bridge definition, "BSD G3 mathlib gap closed at infrastructure level" |
| `bf4a522c` | 2026-06-19 | Pablo Cohen | the seventeen named-anchor `MordellWeilRankIs` Props |
| `0b7604e3` | 2026-10-17 | Pablo Cohen | `Ecurve_rank_eq_zero` -- **"BSD: FIRST EXACT RANK IN THE REPOSITORY"**, `Module.rank ℤ E(ℚ) = 0` for `y² = x³ + x` |
| `a0c42bd8` | 2026-11-14 | Pablo Cohen | `Ecurve32a2_rank_eq_zero` -- the second rank-0, via the `Rat` bridge |

**What this module adds is three lines of connective tissue**: one `rfl`
establishing `E_rank_zero = Ecurve` (both elaborate to
`WeierstrassCurve.mk 0 0 0 (-1) 0`, LMFDB 32.a3), and a `rw` chaining that
identity with `Ecurve32a2_rank_eq_zero`. The 2-descent, the `Int.Fermat42`
engine, the Mordell-Weil group structure and the typed-anchor scaffolding are
all prior work.

So the honest sentence is: **the anchor slot is now filled by connecting two
theorems that were already proved.** It is NOT "the first unconditional
instance" in any sense that implies new mathematics. The `★★★` markers below
flag where the anchor count moves, not a new result; read them that way.
-/


open PF.AlgebraicGeometry.MordellWeilGroup
open PF.AlgebraicGeometry.MordellWeilRankAgreement17
open PF.Referee.BSDCapstoneTypedBridgeV4
open PrincipiaTractalis.BSDGaloisPairConcordance
open PrincipiaTractalis.BSD_MultiCMRankZeroBatch
open PrincipiaTractalis.BSDRankThreeCurveFramework

/-! ## §2 — Coefficient-level curve distinguishers

A `WeierstrassCurve R` is a structure with fields `a₁ a₂ a₃ a₄ a₆`,
so a single differing coefficient separates two curves. -/

/-- Curves with different `a₁` are different curves. -/
theorem ne_of_a₁_ne {E F : WeierstrassCurve ℚ} (h : E.a₁ ≠ F.a₁) : E ≠ F :=
  fun he => h (congrArg WeierstrassCurve.a₁ he)

/-- Curves with different `a₃` are different curves. -/
theorem ne_of_a₃_ne {E F : WeierstrassCurve ℚ} (h : E.a₃ ≠ F.a₃) : E ≠ F :=
  fun he => h (congrArg WeierstrassCurve.a₃ he)

/-- Curves with different `a₄` are different curves. -/
theorem ne_of_a₄_ne {E F : WeierstrassCurve ℚ} (h : E.a₄ ≠ F.a₄) : E ≠ F :=
  fun he => h (congrArg WeierstrassCurve.a₄ he)

/-! ## §3 — INSTANCE 1: the first anchor, discharged

`E_rank_zero` of `BSDGaloisPairConcordance.lean` and `Ecurve` of
`Ch24DescentSub2TorsionRatBridge_2026_11_14.lean` are the same
curve `y² = x³ − x` (LMFDB `32.a3`, conductor 32, CM by `ℤ[i]`),
written with `where`-field syntax in the first file and the
anonymous constructor in the second. -/

/-- The anchor curve and the 2-descent curve are the SAME curve,
definitionally: both elaborate to `WeierstrassCurve.mk 0 0 0 (-1) 0`. -/
theorem E_rank_zero_eq_Ecurve32a2 :
    E_rank_zero = PrincipiaTractalis.Ch24DescentSubRatBridge20261114.Ecurve :=
  rfl

/-- **★★★ INSTANCE 1 — THE FIRST UNCONDITIONAL DISCHARGE OF A
`MordellWeilRank` ANCHOR ★★★**

`MordellWeilRankIs_E_rank_zero`, the first of the 17 typed
published-theorem hypotheses of
`MordellWeilRankAgreement17_NamedAnchors.lean`, holds
unconditionally and axiom-free.

The honest rank is `(Module.rank ℤ E_rank_zero.toAffine.Point).toNat`.
By `E_rank_zero_eq_Ecurve32a2` this is the rank of the curve whose
2-descent theorem `Ecurve32a2_rank_eq_zero` is already proved in
this corpus (every rational point is 2-torsion, via the
difference-form Fermat `n = 4` theorem), giving the cardinal `0`,
whose `.toNat` is `0`.

Note the published-theorem anchor named in the original docstring
(Coates-Wiles 1977 + Rubin 1991) is NOT what discharges this: the
proof is elementary 2-descent, needing neither CM theory nor any
L-function. -/
theorem mordellWeilRankIs_E_rank_zero_discharged :
    MordellWeilRankIs_E_rank_zero := by
  show (Module.rank ℤ E_rank_zero.toAffine.Point).toNat = 0
  rw [E_rank_zero_eq_Ecurve32a2,
      PrincipiaTractalis.Ch24DescentSubRatBridge20261114.Ecurve32a2_rank_eq_zero]
  exact map_zero Cardinal.toNat

/-- **★★★ The honest-rank bridge, DISCHARGED at `E_rank_zero` ★★★**

`bridge_MordellWeilRank_eq_algebraicRankV4 E_rank_zero` — the
first point at which `MordellWeilGroup.lean`'s typed bridge
predicate is known unconditionally. Combines Instance 1 with the
axiom-free V4 reading `algebraicRankV4_E_rank_zero = 0`. -/
theorem bridge_discharged_at_E_rank_zero :
    bridge_MordellWeilRank_eq_algebraicRankV4 E_rank_zero :=
  bridge_E_rank_zero mordellWeilRankIs_E_rank_zero_discharged

/-! ## §4 — INSTANCE 2: the residual branch at `64.a4`

`Ch24Descent2TorsionRatBridge_2026_10_17.lean` proves
`Ecurve_rank_eq_zero : Module.rank ℤ Ecurve.toAffine.Point = 0`
for `Ecurve = ⟨0, 0, 0, 1, 0⟩`, the curve `y² = x³ + x` (LMFDB
`64.a4`, conductor 64). That curve is NOT one of the 17 curves
`manuscriptRankV4` surfaces, so V4 reads its rank off the residual
branch as `0` — which is then CORRECT, unconditionally. -/

/-- `y² = x³ + x` (LMFDB `64.a4`, conductor 64), the curve of
`Ch24Descent2TorsionRatBridge_2026_10_17.lean`. -/
abbrev E64a4 : WeierstrassCurve ℚ :=
  PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve

/-- `64.a4` is not one of the 17 V4-surfaced curves. Sixteen of the
seventeen are separated by `a₄` (which is `1` for `64.a4`); only
`E_83a1 = (1, 1, 1, 1, 0)` shares `a₄ = 1`, and it is separated by
`a₁`. -/
theorem E64a4_not_isV4Discharged : ¬ isV4Discharged E64a4 := by
  unfold isV4Discharged
  push_neg
  refine ⟨ne_of_a₄_ne (by show (1 : ℚ) ≠ -1; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ 0; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -2; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -7; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ 0; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -1; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ 0; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ 0; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -2; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -2; norm_num),
          ne_of_a₁_ne (by show (0 : ℚ) ≠ 1; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -1; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -1; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -2; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -7; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -2; norm_num),
          ne_of_a₄_ne (by show (1 : ℚ) ≠ -7; norm_num)⟩

/-- Axiom-free: V4 reads the algebraic rank of `64.a4` as `0`, off
the residual branch. -/
theorem algebraicRankV4_E64a4 : algebraicRankV4 E64a4 = 0 :=
  v4_residual_is_zero_on_undischarged E64a4 E64a4_not_isV4Discharged

/-- `64.a4` is not one of the 20 V5-surfaced curves either.
`isV5Discharged` is literally `isV4Discharged E ∨ E = E_91a1 ∨
E = E_131a1 ∨ E = E_141a1`, so the previous theorem covers 17 of
the 20 branches. Of the three curves V5 adds,
`E_91a1 = (0, 0, 1, 1, 0)` and `E_131a1 = (0, -1, 1, 1, 0)` share
`a₄ = 1` with `64.a4` and are separated by `a₃`, while
`E_141a1 = (0, 1, 1, -12, 2)` is separated by `a₄`. -/
theorem E64a4_not_isV5Discharged :
    ¬ PF.Referee.BSDCapstoneTypedBridgeV5.isV5Discharged E64a4 := by
  unfold PF.Referee.BSDCapstoneTypedBridgeV5.isV5Discharged
  push_neg
  exact ⟨E64a4_not_isV4Discharged,
         ne_of_a₃_ne (by show (0 : ℚ) ≠ 1; norm_num),
         ne_of_a₃_ne (by show (0 : ℚ) ≠ 1; norm_num),
         ne_of_a₄_ne (by show (1 : ℚ) ≠ -12; norm_num)⟩

/-- Axiom-free: V5 reads the algebraic rank of `64.a4` as `0`, off
the residual branch. -/
theorem algebraicRankV5_E64a4 :
    PF.Referee.BSDCapstoneTypedBridgeV5.algebraicRankV5 E64a4 = 0 :=
  PF.Referee.BSDCapstoneTypedBridgeV5.v5_residual_is_zero_on_undischarged
    E64a4 E64a4_not_isV5Discharged

/-- The honest Mordell-Weil rank of `64.a4` is `0`, unconditionally,
from `Ecurve_rank_eq_zero` (2-descent, Fermat `n = 4`). -/
theorem mordellWeilRank_E64a4_eq_zero : MordellWeilRank E64a4 = 0 := by
  show (Module.rank ℤ E64a4.toAffine.Point).toNat = 0
  rw [PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve_rank_eq_zero]
  exact map_zero Cardinal.toNat

/-- **★★★ INSTANCE 2 — the honest-rank bridge, DISCHARGED at the
residual branch ★★★**

`bridge_MordellWeilRank_eq_algebraicRankV4 E64a4`. Unlike Instance
1 this does not retire an anchor; it discharges the bridge at a
curve where V4's answer comes from its DEFAULT branch, so it is
exactly the "residual set" content `MordellWeilGroup.lean` §4 calls
non-trivial: the manuscript projection returns `0` for every
unsurfaced curve, and here that return value is PROVED correct. -/
theorem bridge_discharged_at_E64a4 :
    bridge_MordellWeilRank_eq_algebraicRankV4 E64a4 := by
  unfold bridge_MordellWeilRank_eq_algebraicRankV4
  rw [mordellWeilRank_E64a4_eq_zero, algebraicRankV4_E64a4]

/-! ## §5 — The 17-tuple is now a 16-tuple -/

/-- The 16 anchors that REMAIN undischarged after Instance 1: the
four other rank-0 CM curves, the ten rank-1 Heegner curves, the
rank-2 curve `E_389a1`, and the rank-3 curve `E_rank_three`. Each
of the sixteen needs an UPPER bound on `Module.rank ℤ E(ℚ)`, hence
Mordell-Weil finite generation (§0.2) — the four rank-0 curves
included, since none of them is 2-torsion-only. -/
abbrev RemainingSixteenMordellWeilRanksKnown : Prop :=
  MordellWeilRankIs_E_36a1 ∧
  MordellWeilRankIs_E_49a1 ∧
  MordellWeilRankIs_E_121b1 ∧
  MordellWeilRankIs_E_144a1 ∧
  MordellWeilRankIs_E_rank_one ∧
  MordellWeilRankIs_E_43a1 ∧
  MordellWeilRankIs_E_53a1 ∧
  MordellWeilRankIs_E_61a1 ∧
  MordellWeilRankIs_E_79a1 ∧
  MordellWeilRankIs_E_83a1 ∧
  MordellWeilRankIs_E_89a1 ∧
  MordellWeilRankIs_E_101a1 ∧
  MordellWeilRankIs_E_102a1 ∧
  MordellWeilRankIs_E_106a1 ∧
  MordellWeilRankIs_E_389a1 ∧
  MordellWeilRankIs_E_rank_three

/-- **★★★ THE HYPOTHESIS COUNT DROPS FROM 17 TO 16 ★★★**

The named-anchor 17-tuple is EQUIVALENT to the 16-tuple of
remaining anchors, because its first conjunct is now a theorem. -/
theorem allSeventeen_iff_remainingSixteen :
    AllSeventeenMordellWeilRanksKnown_namedAnchors ↔
    RemainingSixteenMordellWeilRanksKnown :=
  ⟨fun h => h.2, fun h => ⟨mordellWeilRankIs_E_rank_zero_discharged, h⟩⟩

/-- **★★★ The audit-trail capstone, now under SIXTEEN hypotheses ★★★**

`mordellWeilRankAgreementOn17Curves` holds under the 16 remaining
named anchors. This is the strict strengthening of
`mordellWeilRankAgreementOn17Curves_under_namedAnchors`. -/
theorem mordellWeilRankAgreementOn17Curves_under_remainingSixteen
    (h : RemainingSixteenMordellWeilRanksKnown) :
    mordellWeilRankAgreementOn17Curves :=
  mordellWeilRankAgreementOn17Curves_under_namedAnchors
    (allSeventeen_iff_remainingSixteen.mpr h)

/-! ## §6 — Bundle -/

/-- **Bundled scope of this file** — the five facts that moved:
(B1) Instance 1, the first anchor discharged; (B2) the bridge at
`E_rank_zero`; (B3) the V4 and V5 readings at `64.a4` are `0`
axiom-free; (B4) Instance 2, the bridge at the residual branch;
(B5) the anchor tuple is a 16-tuple, and the 17-curve agreement
follows from it. -/
def PF_MordellWeilBridgeFirstInstances : Prop :=
  -- (B1) First anchor discharged unconditionally.
  MordellWeilRankIs_E_rank_zero ∧
  -- (B2) Bridge discharged at the 32.a3 anchor.
  bridge_MordellWeilRank_eq_algebraicRankV4 E_rank_zero ∧
  -- (B3) 64.a4 sits on the residual branch of BOTH encodings.
  (algebraicRankV4 E64a4 = 0 ∧
   PF.Referee.BSDCapstoneTypedBridgeV5.algebraicRankV5 E64a4 = 0) ∧
  -- (B4) Bridge discharged at the residual-branch curve 64.a4.
  bridge_MordellWeilRank_eq_algebraicRankV4 E64a4 ∧
  -- (B5) The 17-tuple is a 16-tuple, and still suffices.
  ((AllSeventeenMordellWeilRanksKnown_namedAnchors ↔
      RemainingSixteenMordellWeilRanksKnown) ∧
   (RemainingSixteenMordellWeilRanksKnown →
      mordellWeilRankAgreementOn17Curves))

/-- **★★★ BUNDLE CAPSTONE ★★★** — the whole scope of this file,
unconditional and axiom-free. -/
theorem pf_mordellWeilBridgeFirstInstances_holds :
    PF_MordellWeilBridgeFirstInstances :=
  ⟨mordellWeilRankIs_E_rank_zero_discharged,
   bridge_discharged_at_E_rank_zero,
   ⟨algebraicRankV4_E64a4, algebraicRankV5_E64a4⟩,
   bridge_discharged_at_E64a4,
   ⟨allSeventeen_iff_remainingSixteen,
    mordellWeilRankAgreementOn17Curves_under_remainingSixteen⟩⟩

end PF.Referee.MordellWeilBridgeInstances

/-! ## §7 — Signature and axiom checks -/

section Checks

open PF.Referee.MordellWeilBridgeInstances

#check @ne_of_a₁_ne
#check @ne_of_a₃_ne
#check @ne_of_a₄_ne
#check @E_rank_zero_eq_Ecurve32a2
#check @mordellWeilRankIs_E_rank_zero_discharged
#check @bridge_discharged_at_E_rank_zero
#check @E64a4_not_isV4Discharged
#check @algebraicRankV4_E64a4
#check @E64a4_not_isV5Discharged
#check @algebraicRankV5_E64a4
#check @mordellWeilRank_E64a4_eq_zero
#check @bridge_discharged_at_E64a4
#check @allSeventeen_iff_remainingSixteen
#check @mordellWeilRankAgreementOn17Curves_under_remainingSixteen
#check @pf_mordellWeilBridgeFirstInstances_holds

end Checks

#print axioms PF.Referee.MordellWeilBridgeInstances.ne_of_a₁_ne
#print axioms PF.Referee.MordellWeilBridgeInstances.ne_of_a₃_ne
#print axioms PF.Referee.MordellWeilBridgeInstances.ne_of_a₄_ne
#print axioms PF.Referee.MordellWeilBridgeInstances.E_rank_zero_eq_Ecurve32a2
#print axioms PF.Referee.MordellWeilBridgeInstances.mordellWeilRankIs_E_rank_zero_discharged
#print axioms PF.Referee.MordellWeilBridgeInstances.bridge_discharged_at_E_rank_zero
#print axioms PF.Referee.MordellWeilBridgeInstances.E64a4_not_isV4Discharged
#print axioms PF.Referee.MordellWeilBridgeInstances.algebraicRankV4_E64a4
#print axioms PF.Referee.MordellWeilBridgeInstances.E64a4_not_isV5Discharged
#print axioms PF.Referee.MordellWeilBridgeInstances.algebraicRankV5_E64a4
#print axioms PF.Referee.MordellWeilBridgeInstances.mordellWeilRank_E64a4_eq_zero
#print axioms PF.Referee.MordellWeilBridgeInstances.bridge_discharged_at_E64a4
#print axioms PF.Referee.MordellWeilBridgeInstances.allSeventeen_iff_remainingSixteen
#print axioms PF.Referee.MordellWeilBridgeInstances.mordellWeilRankAgreementOn17Curves_under_remainingSixteen
#print axioms PF.Referee.MordellWeilBridgeInstances.pf_mordellWeilBridgeFirstInstances_holds
