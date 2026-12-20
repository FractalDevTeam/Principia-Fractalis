/-
# B-N51: the dual-citation aggregate audited, and the informative core extracted

* 2026-11-29 — Pablo Cohen *

Closes **B-N51**, the last open item of
`codex/UNIFIED_THEORY_PROOF_PROGRAM.md` 5b: *"close B-N51 by auditing the eight
fields of `ClayClosureBundleDualCitationAggregate` (r299:116) -- still open,
still the last unaudited premise bundle feeding r301."*

The obligation is **O-CIRC** (program 3.1): every premise of a candidate
central theorem must be checked against every conjunct of its conclusion for
DEFINITIONAL containment, and the check must be mechanical, not editorial.

## Finding 1 — eight fields, FOUR distinct propositions

Each of the four "legs" carries two fields, and the two are the **same Prop**
under two citation names. r299 says so itself ("Per-leg consistency proved via
`Iff.rfl`"), but the consequence is worth stating plainly: the bundle is a
FOUR-hypothesis record wearing eight labels. Dual anchoring is bibliographic
provenance, not logical strength.

    dirichlet1858_original_lectures  = titchmarsh1951_s21_modern_classical
      = Dirichlet1858_PowerSeriesLimit_EqualsProductForm
    odlyzko1987_foundational         = platt2011_rigorous_verified
      = Xi_Positive_At_15
    riemann1859_original_conjecture  = bombieri2000_clay_official
      = PrincipiaTractalis.RiemannHypothesis
    cohen2025_ch21_s4_manuscript     = ibm_quantum_2025_empirical
      = AlphaOfClass_CanonicalPair

## Finding 2 — one of the four IS the conclusion's first conjunct

`Clay_RiemannHypothesis_Standard` is, at
`PF/Referee/StandardClayStatements.lean:36`, definitionally
`PrincipiaTractalis.RiemannHypothesis`, which is in turn the literal

    forall s : C, 0 < s.re -> s.re < 1 -> riemannZeta s = 0 -> s.re = 1/2

and two of the bundle's eight fields have exactly that type. So the premise set
**contains the conclusion** on the RH axis. The headline implication is valid
and carries **no information** there: the RH conjunct is obtained by projecting
the hypothesis.

This containment is one `def` deep and therefore invisible to a text search of
the conclusion -- which is precisely why 3.1 requires the check to be
mechanical. It is recorded below as a theorem, not a comment, so it cannot
drift back out of the prose.

## Finding 3 — the other five axes ARE informative

`Clay_PvsNP_Standard`, `Clay_NavierStokes_Standard`,
`Clay_YangMillsMassGap_Standard`, `Clay_BSD_Standard` and `Clay_Hodge_Standard`
are each parameterised on a PF encoding, and none of the four hypotheses has
any of their types. The implication from the bundle to those five is not
circular. That is the part of r299 that survives the audit intact, and it is
extracted below as the informative core.

## What this file does NOT do

* It does not delete, weaken or rename anything. r299 stands exactly as it is;
  this is additive, in the manner of r216.
* It does not claim the five remaining axes are *discharged*. They are
  conditional interfaces on PF encodings (provenance class C5), which is what
  `StandardClayStatements` says of them: each is parameterised because mathlib
  lacks the relevant classical theory. A referee reads the encoding, not a Clay
  discharge.
* It does not assert the three non-contained hypotheses are PROVED. They are
  open inputs; the point is only that they are not the conclusion.

Axiom budget: `[propext, Classical.choice, Quot.sound]`. Zero proof gaps, zero
project axioms, zero kernel-bypassing evaluation.
-/
import PF.Analytic.UnifiedClayClosureDualCitationAggregate_r299

namespace PrincipiaTractalis.BN51

open PrincipiaTractalis.UnifiedClayClosureDualCitationAggregate

/-! ## 1 — the four pairwise collapses -/

/-- **The Dirichlet leg's two fields are the same Prop.** -/
theorem dirichlet_leg_is_one_prop
    (h : ClayClosureBundleDualCitationAggregate) :
    h.dirichlet1858_original_lectures = h.titchmarsh1951_s21_modern_classical :=
  rfl

/-- **The Xi-witness leg's two fields are the same Prop.** -/
theorem xi_leg_is_one_prop
    (h : ClayClosureBundleDualCitationAggregate) :
    h.odlyzko1987_foundational = h.platt2011_rigorous_verified :=
  rfl

/-- **The RH leg's two fields are the same Prop.** -/
theorem rh_leg_is_one_prop
    (h : ClayClosureBundleDualCitationAggregate) :
    h.riemann1859_original_conjecture = h.bombieri2000_clay_official :=
  rfl

/-- **The canonical-α-pair leg's two fields are the same Prop.** -/
theorem alpha_leg_is_one_prop
    (h : ClayClosureBundleDualCitationAggregate) :
    h.cohen2025_ch21_s4_manuscript = h.ibm_quantum_2025_empirical :=
  rfl

/-! ## 2 — the containment, in the kernel -/

/-- **O-CIRC FINDING: the bundle's RH field IS the conclusion's RH conjunct.**

    Two of the eight fields have type `PrincipiaTractalis.RiemannHypothesis`,
    and `Clay_RiemannHypothesis_Standard` is definitionally that same Prop. So
    the premise set contains this conjunct of the conclusion. -/
theorem rh_field_is_the_rh_axis
    (h : ClayClosureBundleDualCitationAggregate) :
    PF.Referee.StandardClayStatements.Clay_RiemannHypothesis_Standard :=
  h.riemann1859_original_conjecture

/-- **And by the other citation name, identically.** The duplication buys
    nothing: either field discharges the axis alone. -/
theorem rh_axis_also_from_bombieri
    (h : ClayClosureBundleDualCitationAggregate) :
    PF.Referee.StandardClayStatements.Clay_RiemannHypothesis_Standard :=
  h.bombieri2000_clay_official

/-- **The RH axis needs only ONE field, not the bundle.** Stated to make the
    strength of the real dependency visible: a reader might take the eight-field
    record to be doing eight fields of work on this axis. -/
theorem rh_axis_needs_only_the_rh_field
    (hrh : PrincipiaTractalis.RiemannHypothesis) :
    PF.Referee.StandardClayStatements.Clay_RiemannHypothesis_Standard :=
  hrh

/-! ## 3 — the informative core: the five axes that are NOT inputs -/

/-- **THE SURVIVING CONTENT OF r299.**

    The five Clay-Standard axes other than RH, from the bundle. None of the
    bundle's four distinct hypotheses has any of these types, so this
    implication is not circular -- unlike the six-axis form, whose RH conjunct
    is returned from the premises.

    This is the statement a referee should be shown: it is what r299 proves
    that r299's premises do not already contain.

    **Correction (2026-12-03).** r299 no longer carries an RH conjunct at all:
    its conclusion is exactly these five axes. So this theorem now restates
    r299's full conclusion rather than projecting five axes out of a six-axis
    form, and the separation described above has moved upstream into r299
    itself. The proof is correspondingly the aggregate theorem applied
    directly. It had been five conjunction projections that each skipped a
    leading RH conjunct; when that conjunct went away upstream the projections
    went off by one, the last two ran past the end of the chain, and the
    resulting elaboration errors carried the proof-gap axiom into this theorem and into
    `bn51_audit_capstone`, failing the closure build. -/
theorem five_axes_without_rh
    (h : ClayClosureBundleDualCitationAggregate) :
    PF.Referee.StandardClayStatements.Clay_PvsNP_Standard
      PF.Referee.PNPCapstoneTypedBridge.PF_ComplexityEncoding ∧
    PF.Referee.StandardClayStatements.Clay_NavierStokes_Standard
      PF.NavierStokes.NSPDETypedUpgradeV2.PF_NS3DEncodingV2 ∧
    PF.Referee.StandardClayStatements.Clay_YangMillsMassGap_Standard
      PrincipiaTractalis.YangMills.Bridge5_YM_SubstrateDischarge.PF_YMEncodingBridge5 ∧
    PF.Referee.StandardClayStatements.Clay_BSD_Standard
      PF.Referee.BSDCapstoneTypedBridgeV5.PF_BSDEncodingV5 ∧
    PF.Referee.StandardClayStatements.Clay_Hodge_Standard
      PF.Referee.HodgeCapstoneTypedBridge.PF_HodgeEncoding :=
  unified_clay_closure_via_dual_citation_aggregate_r299 h

/-! ## 4 — the audit capstone -/

/-- **B-N51 CLOSED.**

    (1) the four legs each collapse to one Prop, so the eight-field record
        carries four hypotheses;
    (2) one of those four is definitionally the conclusion's RH conjunct, so
        that axis is returned from the premises and carries no information;
    (3) the remaining five axes follow from the bundle without containment, and
        that is r299's surviving content. -/
theorem bn51_audit_capstone
    (h : ClayClosureBundleDualCitationAggregate) :
    (h.dirichlet1858_original_lectures = h.titchmarsh1951_s21_modern_classical) ∧
    (h.odlyzko1987_foundational = h.platt2011_rigorous_verified) ∧
    (h.riemann1859_original_conjecture = h.bombieri2000_clay_official) ∧
    (h.cohen2025_ch21_s4_manuscript = h.ibm_quantum_2025_empirical) ∧
    PF.Referee.StandardClayStatements.Clay_RiemannHypothesis_Standard ∧
    (PF.Referee.StandardClayStatements.Clay_PvsNP_Standard
       PF.Referee.PNPCapstoneTypedBridge.PF_ComplexityEncoding ∧
     PF.Referee.StandardClayStatements.Clay_NavierStokes_Standard
       PF.NavierStokes.NSPDETypedUpgradeV2.PF_NS3DEncodingV2 ∧
     PF.Referee.StandardClayStatements.Clay_YangMillsMassGap_Standard
       PrincipiaTractalis.YangMills.Bridge5_YM_SubstrateDischarge.PF_YMEncodingBridge5 ∧
     PF.Referee.StandardClayStatements.Clay_BSD_Standard
       PF.Referee.BSDCapstoneTypedBridgeV5.PF_BSDEncodingV5 ∧
     PF.Referee.StandardClayStatements.Clay_Hodge_Standard
       PF.Referee.HodgeCapstoneTypedBridge.PF_HodgeEncoding) :=
  ⟨dirichlet_leg_is_one_prop h, xi_leg_is_one_prop h, rh_leg_is_one_prop h,
   alpha_leg_is_one_prop h, rh_field_is_the_rh_axis h, five_axes_without_rh h⟩

end PrincipiaTractalis.BN51

#print axioms PrincipiaTractalis.BN51.rh_leg_is_one_prop
#print axioms PrincipiaTractalis.BN51.rh_field_is_the_rh_axis
#print axioms PrincipiaTractalis.BN51.rh_axis_needs_only_the_rh_field
#print axioms PrincipiaTractalis.BN51.five_axes_without_rh
#print axioms PrincipiaTractalis.BN51.bn51_audit_capstone
