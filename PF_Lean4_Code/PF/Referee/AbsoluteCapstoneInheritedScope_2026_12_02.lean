/-
# The absolute capstone inherited four caveats and repeats none of them

**Date**: 2026-12-02 (Legion). Last of the thirteen undeclared claim-makers
from `codex/LEAN_MODULE_STATUS_COVERAGE_2026-12-02.md`, and the finding is not
that anything is wrong downstream. It is that the **composition dropped the
scope its parts carry.**

## The two modules this closes, and what reading them found

`PF/PrincipiaFractalisMillenniumPositionAtHEAD_r302.lean` and
`...Uniqueness_r303.lean` need **nothing**, and that is the honest verdict
rather than manufactured work. r302 is a repackaging module: both of its
theorems take one `ClayClosureBundleUniversal`, destructure
`principia_fractalis_millennium_supreme_capstone_universal_at_HEAD h`, and
assemble eleven projections into a named structure. No new mathematics is
claimed and none is asserted. Its header says so ("names the framework's TOTAL
Millennium POSITION at HEAD … as a single named structure whose fields ARE the
framework's total position"). Its "two alternative routes converge on the SAME
output structure" is explained by **r303**, which proves the structure is a
`Subsingleton` and states in its own header why: "All 11 fields … are
`Prop`-typed. By Lean 4's definitional proof irrelevance, any two inhabitants
… agree component-wise." The convergence is automatic, and r303 says so. Both
are also **O-CIRC clean** — 4 theorems, 0 findings, 11 premises
(`codex/OCIRC_MECHANICAL_2026-11-28.md`).

`PF/Referee/PFFrameworkAbsoluteCapstone.lean` is different, and it is the one
place in this chain with no scope language of any kind.

## What its dependencies already declare — all of it, already in the corpus

The capstone's (C1) conjunct is
`perelman_anchor_yields_simultaneous_clay_closure`, and **that theorem is
well-declared.** It carries an `HONEST SCOPE` paragraph:

> "the SIX Clay-Standards bundle holds as stated; the RH + P≠NP halves of the
> conjunction CONSUME the corresponding bundle fields … **The NS, YM, BSD, Hodge
> halves are independent of any bundle hypothesis** (they hold axiom-free on
> their canonical/V4 encodings). **NOT a Clay discharge of RH or P≠NP at the
> literal mathlib tier.**"

and, immediately above it, an `H4 FINDING, 2026-12-01` on its own anchor
hypothesis:

> "the `_anchor` hypothesis below is **doubly empty**. **Unused:** the proof
> draws everything from the `SimultaneousClayClosureBundle` fields and never
> mentions `_anchor` … **And inert**: `PerelmanAnchorInput` is
> `(framework_alpha).a_Poincare = 1` while `α_Poincare` is *defined* to be `1`
> … **This says nothing against Perelman's theorem**, which is real,
> Clay-awarded, and this corpus's one settled external anchor. What is empty is
> this *encoding* of it."

Two more sit one import away: `BSDCapstoneTypedBridgeV4.lean` states that
"`algebraicRankV4 = analyticRankV4` is provable by `rfl`" and carries its own
H4 finding; and `Clay_PvsNP_Standard_at_canonical_iff_classes_distinct` is
stated as an **equivalence**, which is the corpus being faithful rather than
defective — it says plainly that the Clay statement on the canonical encoding
*is* `ClassP ≠ ClassNP`.

**Nothing above is a defect and nothing above is repaired here.** Each is an
accurate, self-authored declaration.

## The finding

`PF_framework_absolute_capstone` composes all of it and declares none of it. Its
header says "the framework's COMPLETE machine-checked content", "the
substrate-as-TOE thesis made explicit", and — the sentence that matters —
"**A referee can verify this via one `#print axioms` command.**"

A clean axiom bar does not distinguish *proved* from *true by how the encoding
was defined*. A referee citing this one theorem receives the composition and
none of the four caveats its parts carry. That is the gap, and it is a scope
gap at the top of the corpus's most-cited single theorem, reachable directly
from `PF.lean`.

## What is proved below, so the caveats are citable at the capstone's own level

* §1 **four of the six Clay-Standards hold with no bundle hypothesis at all** —
  the upstream `HONEST SCOPE` sentence, in the kernel.
* §2 therefore the headline needs **three** of the bundle's **seven** fields.
  The two unused content-bearing fields are named: `ns_bootstrap` (the
  Leray–Hopf local-to-global bootstrap, which appears nowhere in the corpus
  outside its own declaration) and `bsd_universal_bridge` (the MordellWeil
  bridge, used only in the §5/§6 variants). The remaining two are `True` by
  construction.
* §3 **why the BSD conjunct is unconditional**, as a general law about
  encodings plus its instantiation: if an encoding's two rank projections are
  the same function, the Clay BSD statement on it holds by substitution.
  `PF_BSDEncodingV4` sets both to `manuscriptRankV4`.
* §4 the P-vs-NP conjunct **is** `ClassP ≠ ClassNP` — the existing equivalence,
  re-exported so the dependency is real.
* §5 the anchor hypothesis is inert — the existing H4 theorem, re-exported.

**On the axiom bars.** `clay_BSD_holds_when_rank_projections_coincide` prints
an EMPTY bar: it is a substitution law over an arbitrary encoding with
`ℕ`-valued rank projections, so no real number enters its statement. That is
correct, and it is *not* the `Prop := True` signal (an empty bar on a statement
that mentions `ℝ`). `pnp_conjunct_is_equivalent_to_P_ne_NP` carries
`[propext, Quot.sound]` without `Classical.choice`, inherited from the
equivalence it re-exports. The other six carry the three axioms.

## What this does NOT say

It does **not** withdraw the capstone or any conjunct. Every one of the six
Clay-Standards holds as stated on its named encoding, and §1–§2 *prove* four of
them outright. The composition is correct.

It does **not** say the V4/canonical encodings are worthless. §3's point is
narrow and precise: on `PF_BSDEncodingV4` the Clay BSD statement is true by
substitution, so it is evidence about that encoding and not about elliptic
curves — which is exactly why the bundle's unused `bsd_universal_bridge` field
(honest mathlib `MordellWeilRank` = framework `algebraicRankV4`) is the field
that would give it content.

It does **not** reach the literal mathlib tier for RH or P≠NP, and says so
because its dependency says so.

## CORRECTED 2026-12-03 — it is TWO fields, not three

§2 below says three of the bundle's seven fields suffice, and §4 presents the
P-vs-NP conjunct as the half that is *assumed*. **`pnp_classes_distinct` is not
assumed — it is provable.** `ClassP ≠ ClassNP` is a theorem with no hypothesis
(`InClassPRepair_2026_10_08.lean:524`), because the legacy `InClassP`'s
trailing-input clause at `x := []` forces the decider's accept predicate to be
constant and `ClassP = {∅, univ}`. So **two** fields suffice, both of them RH
residuals, one documented at its own definition site as "PUBLISHED CONJECTURE;
not a theorem".

§2's theorem is correct as stated and is not changed; what was wrong was my
count and my description of the P-vs-NP half. See
`J3PNPCorrespondence_2026_12_03.simultaneous_closure_from_two_fields`, which
derives this file's §2 conclusion from two fields by supplying the third.

ADDITIVE ONLY. Nothing renamed, reproved or weakened.
-/
import PF.Referee.PerelmanAnchoredSimultaneousClosure
import PF.Referee.H4CapstoneHypothesisSweep_2026_12_01

namespace PF.Referee.AbsoluteCapstoneInheritedScope

-- Mirror the dependency's own `open` list so every bare name below resolves
-- exactly as it does in `PerelmanAnchoredSimultaneousClosure`.
open PF.Referee.ClayMasterTheorem
open PF.Referee.CrossMillenniumCascadeParameterized
open PF.Referee.UnifiedClayClosureLinkage
open PF.Referee.PNPCanonicalEncoding
open PF.Referee.RHCapstoneTypedBridgeV4
open PF.Referee.BSDCapstoneTypedBridgeV4
open PF.NavierStokes.NS3DRegularitySolutionV4
open PF.NavierStokes.LerayHopfGlobalExistenceBootstrap
open PrincipiaTractalis
open PrincipiaTractalis.Mayer1991TransferOperatorFormalization
open PrincipiaTractalis.HilbertPolyaIdentificationPrecise
open PrincipiaTractalis.TuringEncoding
open PrincipiaTractalis.YM_ContinuumWightmanV4
open PrincipiaTractalis.AlgebraicGeometry.HodgeAlgRepV4
open PrincipiaTractalis.AlgebraicGeometry.HodgeClayLiteralClosureAttempt
open PrincipiaTractalis.Capstone
open PF.AlgebraicGeometry.MordellWeilGroup
open PrincipiaTractalis.CrossMillenniumSharedInvariants
open PF.Referee.PerelmanAnchoredSimultaneousClosure

/-! ## §1 — Four of the six need no bundle hypothesis

The upstream `HONEST SCOPE` sentence as a theorem: NS, YM, BSD and Hodge on
their canonical/V4 encodings hold with nothing assumed. -/

theorem four_of_six_need_no_bundle :
    PF.Referee.StandardClayStatements.Clay_NavierStokes_Standard
      PF_NS3DEncodingV4
    ∧ PF.Referee.StandardClayStatements.Clay_YangMillsMassGap_Standard
      PF_YMEncodingV4
    ∧ PF.Referee.StandardClayStatements.Clay_BSD_Standard
      PF_BSDEncodingV4
    ∧ PF.Referee.StandardClayStatements.Clay_Hodge_Standard
      PrincipiaTractalis.AlgebraicGeometry.Voisin2007GeneralQuinticPrecision.PF_HodgeEncoding_FullGeneral :=
  ⟨PF_NS_capstone_yields_Clay_NavierStokes_standardV4,
   PF_YM_capstone_yields_Clay_YangMillsMassGap_standardV4,
   PF_BSD_capstone_yields_Clay_BSD_standardV4,
   pf_hodgeEncoding_FullGeneral_clay_substrate_closure⟩

/-! ## §2 — So three of the bundle's seven fields suffice

`SimultaneousClayClosureBundle` has seven fields. This is the headline
conclusion of `perelman_anchor_yields_simultaneous_clay_closure` with the
anchor and four of the fields removed: two are `True` by construction
(`ym_unconditional_marker`, `hodge_unconditional_marker`) and two carry real
mathematics that the headline never consumes — `ns_bootstrap` and
`bsd_universal_bridge`. -/

theorem simultaneous_closure_from_three_fields
    (h_mayer : Mayer1991_SymmetricQuotientHasZetaSpectrum)
    (h_hp : HilbertPolyaProgramConjecture)
    (h_pnp : ClassP ≠ ClassNP) :
    PF.Referee.StandardClayStatements.Clay_RiemannHypothesis_Standard
    ∧ PF.Referee.StandardClayStatements.Clay_PvsNP_Standard
      PF_CanonicalComplexityEncoding
    ∧ PF.Referee.StandardClayStatements.Clay_NavierStokes_Standard
      PF_NS3DEncodingV4
    ∧ PF.Referee.StandardClayStatements.Clay_YangMillsMassGap_Standard
      PF_YMEncodingV4
    ∧ PF.Referee.StandardClayStatements.Clay_BSD_Standard
      PF_BSDEncodingV4
    ∧ PF.Referee.StandardClayStatements.Clay_Hodge_Standard
      PrincipiaTractalis.AlgebraicGeometry.Voisin2007GeneralQuinticPrecision.PF_HodgeEncoding_FullGeneral :=
  ⟨PF_RH_capstone_via_Mayer1991_T3sym h_mayer h_hp,
   Clay_PvsNP_Standard_at_canonical_iff_classes_distinct.mpr h_pnp,
   four_of_six_need_no_bundle.1,
   four_of_six_need_no_bundle.2.1,
   four_of_six_need_no_bundle.2.2.1,
   four_of_six_need_no_bundle.2.2.2⟩

/-! ## §3 — Why the BSD conjunct is unconditional

A general law about encodings, then the instantiation. The Clay BSD statement
asks that analytic rank equal algebraic rank for every curve; if an encoding
supplies the *same function* for both projections, that is substitution. -/

/-- **The law.** Any encoding whose two rank projections coincide satisfies the
    Clay BSD statement, whatever those ranks are. -/
theorem clay_BSD_holds_when_rank_projections_coincide
    (E : PF.Referee.StandardClayStatements.StandardBSDEncoding)
    (h : E.analyticRank = E.algebraicRank) :
    PF.Referee.StandardClayStatements.Clay_BSD_Standard E := by
  intro Ec
  rw [h]

/-- **The instantiation.** `PF_BSDEncodingV4` sets `algebraicRank` and
    `analyticRank` to the same `manuscriptRankV4`, which is what
    `BSDCapstoneTypedBridgeV4` means by "provable by `rfl`". Proved through
    that file's own `algebraicRankV4_eq_analyticRankV4`. -/
theorem bsdV4_rank_projections_coincide :
    PF_BSDEncodingV4.analyticRank = PF_BSDEncodingV4.algebraicRank :=
  funext fun E => (algebraicRankV4_eq_analyticRankV4 E).symm

/-- So the BSD conjunct of the headline follows from the law, not from
    arithmetic about elliptic curves. -/
theorem bsdV4_clay_standard_is_substitution :
    PF.Referee.StandardClayStatements.Clay_BSD_Standard PF_BSDEncodingV4 :=
  clay_BSD_holds_when_rank_projections_coincide
    PF_BSDEncodingV4 bsdV4_rank_projections_coincide

/-! ## §4 — The P-vs-NP conjunct is `ClassP ≠ ClassNP`

Re-exported, not restated, so that deleting `PNPCanonicalEncoding` breaks this
file. The corpus states this as an equivalence itself; it is a faithful
encoding, and the point of repeating it here is that the capstone's reader
should see it. -/

theorem pnp_conjunct_is_equivalent_to_P_ne_NP :
    PF.Referee.StandardClayStatements.Clay_PvsNP_Standard
      PF_CanonicalComplexityEncoding
      ↔ ClassP ≠ ClassNP :=
  Clay_PvsNP_Standard_at_canonical_iff_classes_distinct

/-! ## §5 — The anchor hypothesis is inert

The H4 theorem, re-exported at this level so a reader of the absolute capstone
meets it without following two imports. -/

theorem anchor_hypothesis_is_inert (Q : Prop) :
    (PerelmanAnchorInput → Q) ↔ Q :=
  PF.Referee.H4CapstoneHypothesisSweep.perelman_anchor_input_is_inert Q

/-! ## §6 — One citable statement for the absolute capstone's own level -/

theorem absolute_capstone_inherited_scope :
    -- four of the six are unconditional,
    (PF.Referee.StandardClayStatements.Clay_NavierStokes_Standard PF_NS3DEncodingV4
      ∧ PF.Referee.StandardClayStatements.Clay_YangMillsMassGap_Standard PF_YMEncodingV4
      ∧ PF.Referee.StandardClayStatements.Clay_BSD_Standard PF_BSDEncodingV4
      ∧ PF.Referee.StandardClayStatements.Clay_Hodge_Standard
          PrincipiaTractalis.AlgebraicGeometry.Voisin2007GeneralQuinticPrecision.PF_HodgeEncoding_FullGeneral)
    -- the BSD one by substitution on coinciding rank projections,
    ∧ (PF_BSDEncodingV4.analyticRank = PF_BSDEncodingV4.algebraicRank)
    -- the P-vs-NP one is P ≠ NP itself,
    ∧ (PF.Referee.StandardClayStatements.Clay_PvsNP_Standard PF_CanonicalComplexityEncoding
        ↔ ClassP ≠ ClassNP)
    -- and the anchor hypothesis is inert.
    ∧ ((PerelmanAnchorInput → False) ↔ False) :=
  ⟨four_of_six_need_no_bundle,
   bsdV4_rank_projections_coincide,
   pnp_conjunct_is_equivalent_to_P_ne_NP,
   anchor_hypothesis_is_inert False⟩

#print axioms four_of_six_need_no_bundle
#print axioms simultaneous_closure_from_three_fields
#print axioms clay_BSD_holds_when_rank_projections_coincide
#print axioms bsdV4_rank_projections_coincide
#print axioms bsdV4_clay_standard_is_substitution
#print axioms pnp_conjunct_is_equivalent_to_P_ne_NP
#print axioms anchor_hypothesis_is_inert
#print axioms absolute_capstone_inherited_scope

end PF.Referee.AbsoluteCapstoneInheritedScope
