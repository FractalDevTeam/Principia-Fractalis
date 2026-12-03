/-
# The book-claim ledger — coverage and register, in the kernel

**2026-11-21.** Additive. Nothing existing is renamed, weakened or removed.

## The problem this solves

Two requirements that look like they conflict:

* **Coverage** — nothing in the book may be absent from the Lean.
* **Pristine** — nothing in the Lean may claim more than it proves.

They only conflict if the one honest register is "proved". It is not.
`codex/FRAMEWORK_CLAIMS_GAP_INVENTORY_2026-11-15.md` already assigns every
claim an honest register — KERNEL-VERIFIED / CONDITIONAL REDUCTION /
ASSERTED / EMPIRICAL — and its Route 2 names each encoding gap together
with its cost. That document is more honest than the ToE synthesis is.

**The defect is that the registers live in markdown.** Markdown goes
stale and does not travel with a `git clone`. Both failure modes are on
the record: `codex/TRUE_PROP_TRIAGE_2026-11-04.tsv` misdirected a repair
twice on 2026-11-21 because three of its findings had been fixed since,
and the ToE synthesis overclaims relative to the inventory it postdates.

So: lift the register into the kernel, where it is checked and where it
ships with the files.

## How it works

`Register` names the honest ways a book claim can appear. `Obligation`
turns each register into a **proof obligation the kernel checks**:

| register | what the entry must supply |
|---|---|
| `proved` | a proof of the statement |
| `conditional` | named hypotheses `H` and a proof of `H → statement` |
| `openStatement` | the faithful statement, written, unproved |
| `analogue` | **a `Q` and a proof that the claim as encoded is `↔ Q`** |
| `posit` | nothing — it is a definition, and says so |
| `refuted` | a proof of the negation |
| `unstatable` | nothing — not expressible at this pin, reason in `note` |
| `external` | nothing — settled outside PF, which PF cites |
| `empirical` | nothing — a measurement, not a theorem |

The load-bearing row is **`analogue`**. A claim encoded onto a
substituted carrier cannot be entered without exhibiting, in the kernel,
what the encoded predicate is actually equivalent to. A relabeling
therefore cannot be filed as the thing it was named after — and nothing
has to be deleted to keep it honest.

`posit` matters nearly as much: it is the register for the α-values,
which the inventory already records as *definitions, not derivations*.

## What the mechanism does NOT do — stated plainly

It does **not** automatically detect a mislabeled claim. `proved` asks
only for a proof of the `statement` field, and
`Clay_Poincare_Standard PF_PoincareEncoding` *is* provable — so nothing
in the kernel stops someone filing that entry as `proved` instead of
`analogue`. Detecting that requires reading the encoding, which is human
work and was done on 2026-11-21.

What the ledger does is make the verdict of that reading **visible,
kernel-checked, and shipped with the files** instead of resident in a
codex markdown that goes stale. Three things carry the weight:

* `analogue_carriers_substituted` — the carrier substitutions, by `rfl`.
* `analogue_entries_disclosed` — what each encoded claim reduces to.
* `ledger_registers` — one `rfl` per entry, so changing a register
  without changing its obligation breaks the build.

That is a real guarantee and it is narrower than "the ledger proves the
corpus is honest." It does not prove that. It makes dishonesty have to
be committed on purpose, in a file whose whole subject is the question.

## What this file does not do

It does not populate all ~32 inventory claims — this is the mechanism
plus the entries verified by reading the Lean on 2026-11-21. Populating
the rest is mechanical once the shape is fixed, and the shape is the part
that needed deciding.

**Nothing here proves any Clay problem, and nothing here is a new
mathematical claim.** Every obligation below is discharged by a theorem
that already existed, or by an equivalence that is new only in being
stated.
-/

import PF.Referee.PoincareCapstoneTypedBridge
import PF.Referee.NavierStokesCapstoneDisclosure_2026_11_21
import PF.Referee.FermatCapstoneTypedBridge
import PF.AlphaL5PiScalingObstruction_r332
import PF.CrossMillenniumSharedInvariants
import PF.SubstrateRigidity
import PF.SubstrateTraceUniqueness
import PF.Analytic.HilbertPolyaIdentificationPrecise
import PF.Referee.RHCapstoneTypedBridgeV2
import PF.SpectralGap
import PF.YangMills.WilsonFubiniClosed_r385
import PF.YangMills.WilsonRPL2ExtensionCapstone_2026_11_12
import PF.Ch20Ch25NumericObstructions
import PF.NS3DVortexStretchingBoundedDischarge
import PF.NavierStokes.Fefferman2000_Faithful_SteadyTransport_2026_11_21
import PF.Ch24Descent2TorsionRatBridge_2026_10_17
import PF.Ch24DescentSub2TorsionRatBridge_2026_11_14
import PF.BSD_HeegnerHypothesis_Faithful_2026_11_21
import PF.Analytic.Hardy1914_Faithful_2026_11_21
import PF.Ch2ThresholdSelection
import PF.TuringEncoding.PNPClassSeparationCarrierV2
import PF.NavierStokes.NS3DRegularitySolutionV4
import PF.Referee.BSDCapstoneTypedBridgeV5
import PF.Referee.HodgeCapstoneTypedBridge
import PF.AlgebraicDeRhamD1Leibniz_r356
import PF.E91a1RankOneCapstone_2026_10_22
import PF.CantorFunction_r207
import PF.TernaryNetCompleteness_r354
import PF.TernaryNetAdditivity_r353
import PF.H3CoxeterOrigin
import PF.SubstrateNotCommutative_r217
import PF.TwoAnchorCascadeCapstone
import PF.FiveWayFalsifiability
import PF.Referee.MinimalSubstrateRigidityAnchorNecessity
import PF.Referee.MinimalSubstrateRigidityIndependence
import PF.Cosmology.VortexCavitationBridgeChecks
import PF.Grothendieck.TernaryFractalSite_2026_11_29
import PF.Grothendieck.FractalSheafCondition_2026_11_29
import PF.Grothendieck.FractalLevel_2026_11_29
import PF.Grothendieck.FractalLevelSheaf_2026_11_29
import PF.Referee.BN51DualCitationAggregateAudit_2026_11_29
import PF.Referee.ODetImpossibility_2026_11_29
import PF.Referee.H3Resolution_2026_12_01
import PF.Referee.H4CapstoneHypothesisSweep_2026_12_01
import PF.Referee.H1Resolution_2026_11_30
import PF.Grothendieck.FractalJ_2026_11_30  -- 2026-11-29 GATED HERE: B-N51 landed with no olean and outside PF.lean's closure, so nothing checked it. The ledger is in the closure, so importing it here gates the module without touching PF.lean (whose trailing doc block makes appends hazardous).
import PF.Grothendieck.FractalJSheaf_2026_11_30
import PF.Grothendieck.FractalJIdentification_2026_11_30
import PF.Grothendieck.FractalLevelAlgebra_2026_11_30
import PF.Grothendieck.FractalLimitObstruction_2026_11_30
import PF.Grothendieck.FractalChurnGluing_2026_11_30
import PF.Grothendieck.FractalPairChurn_2026_11_30
import PF.Grothendieck.FractalCh2Gate_2026_11_30
import PF.Analytic.ExternalRHBridge_2026_11_30
import PF.Analytic.RHConditionalChainClosure_2026_11_30
import PF.Ch24RankRegistry_2026_12_01
import PF.BSDRankUpperBound_2026_12_01
import PF.BSDRankOneFromGenerator_2026_12_01
import PF.Referee.AggregatorBundleVacuity_2026_12_01
import PF.Referee.PrioritySubstrateDischargeVacuity_2026_12_01
import PF.Referee.Wave56CascadeCollapse_2026_12_02
import PF.Referee.AlphaIdentityFamilyStatus_2026_12_02
import PF.Referee.MinimalRigidityFamilyStatus_2026_12_02
import PF.Referee.PNPSpectralVariationalInputVacuity_2026_12_02
import PF.Referee.AbsoluteCapstoneInheritedScope_2026_12_02
import PF.Referee.J2AlphaSectorUnitChange_2026_12_02
import PF.Referee.J3PNPCorrespondence_2026_12_03
import PF.Referee.ThreeJoinsVerdict_2026_12_03

namespace PF.Referee.BookClaimLedger

open PF.Referee.PoincareCapstoneTypedBridge
open PF.Referee.NavierStokesCapstoneDisclosure
open PF.Referee.NavierStokesCapstoneTypedBridgeSubstrate
open PF.Referee.FermatCapstoneTypedBridge
open PF.Referee.StandardPoincareStatement
open PF.Referee.StandardFermatStatement
open PF.Referee.StandardClayStatements
open PrincipiaFractalis.PerelmanBackwardUnifiedAttack
open PrincipiaTractalis.CrossMillenniumSharedInvariants
open PrincipiaTractalis.AlphaL5PiScalingObstruction
open PrincipiaTractalis.AlphaFromSubstrateKTheory
open PrincipiaTractalis.SubstrateRigidity
open PrincipiaTractalis.SubstrateTimelessFieldCompletion

/-! ## §1 — Registers and their obligations -/

/-- The honest ways a book claim can appear in the Lean corpus. -/
inductive Register
  /-- PF proves the faithful statement. -/
  | proved
  /-- PF proves `H → statement` for named, faithfully-stated `H`. -/
  | conditional
  /-- The faithful statement is written down and not proved here. -/
  | openStatement
  /-- The claim as encoded reduces to something else, which must be
      exhibited. -/
  | analogue
  /-- A definition or a choice, not a derivation. -/
  | posit
  /-- PF proves the negation. -/
  | refuted
  /-- Not expressible at this toolchain pin; reason required. -/
  | unstatable
  /-- Settled outside PF; PF cites and does not prove. -/
  | external
  /-- A measurement, not a theorem. -/
  | empirical
  /-- The chapter makes claims and there is NO Lean counterpart at
      all -- zero citations in the per-file audit. Distinct from
      `openStatement` (a faithful statement written and unproved) and
      from `unstatable` (not expressible at this pin). -/
  | unformalised
  /-- Proved in the corpus, verified by name on disk, and CITED here
      rather than kernel-linked. Distinct from `proved`, which carries
      the term. Upgrading one of these to `proved` is a matter of adding
      an import, so the remaining work is a measurable list in the Lean
      rather than a note in a markdown file. -/
  | provedElsewhere
  deriving DecidableEq, Repr

/-- The proof obligation each register imposes. This is the whole
    mechanism: the register is part of the entry's *type*, so it cannot
    drift from the prose. -/
def Obligation : Register → Prop → Type
  | .proved,        P => PLift P
  | .conditional,   P => Σ' H : Prop, PLift (H → P)
  | .openStatement, _ => PUnit
  | .analogue,      P => Σ' Q : Prop, PLift (P ↔ Q)
  | .posit,         _ => PUnit
  | .refuted,       P => PLift (¬ P)
  | .unstatable,    _ => PUnit
  | .external,      _ => PUnit
  | .empirical,     _ => PUnit
  | .provedElsewhere, _ => PUnit
  | .unformalised,    _ => PUnit

/-- One book claim, with its register and the discharged obligation. -/
structure ClaimEntry where
  /-- Stable identifier, `chapter-topic` shaped. -/
  id : String
  /-- Where in the book the claim is made. -/
  source : String
  /-- Which honest register the claim sits in — i.e. what THIS entry
      kernel-checks. -/
  register : Register
  /-- The verdict `codex/FRAMEWORK_CLAIMS_GAP_INVENTORY_2026-11-15.md`
      records for the claim. Orthogonal to `register`: an entry may be
      `provedElsewhere` here while the inventory says KERNEL-VERIFIED,
      and that pair is exactly what is true. -/
  inventoryStatus : String
  /-- The Lean name or file the claim lives at. Verified present on disk
      2026-11-21 for every entry that names one. -/
  leanName : String
  /-- The claim, as a Lean proposition. For `unstatable` entries this is
      `True` and the real content is in `note`. -/
  statement : Prop
  /-- Why this register, and what is missing if anything. -/
  note : String
  /-- The kernel-checked obligation for `register`. -/
  obligation : Obligation register statement

/-! ## §2 — The equivalences the `analogue` register requires

Each of these says what a framework-encoded Clay predicate actually is.
Two were already proved; the Poincaré one is new here. -/

/-- **★ What the Clay Poincaré predicate says at PF's encoding.**

    `PF_PoincareEncoding` sets `SmoothThreeManifold := ℝ`,
    `isClosed a := 0 < a`, `isSimplyConnected a := a = α_Poincare`, and
    `isDiffeomorphicToS3 a := ∑' n, W_alpha_level a n = 3`. So the Clay
    predicate at that encoding is exactly the cascade sum at `1` — a
    statement about one real number, with no manifolds in it, since the
    carrier type is `ℝ`.

    And the cascade sum is a geometric series: `W_alpha_level α n
    = α * (Z_cascade / S_cascade) ^ n` with `Z_cascade = 2`,
    `S_cascade = 3`, so the value `3` is `(1 - 2/3)⁻¹` — as the source
    comment on `cascade_geometric_series_value` says in as many words.

    This theorem is the disclosure. It takes nothing away: the original
    capstone remains true and unrenamed. -/
theorem clay_poincare_at_pf_encoding_iff :
    Clay_Poincare_Standard PF_PoincareEncoding
      ↔ (∑' n : ℕ, W_alpha_level (1 : ℝ) n = 3) := by
  constructor
  · intro h
    exact h (1 : ℝ) (by norm_num : (0 : ℝ) < 1) rfl
  · intro h a _hpos hsc
    show ∑' n : ℕ, W_alpha_level a n = 3
    rw [hsc]
    exact h

/-- **What the typed Fermat predicate says at PF's encoding.**
    `PF_FermatEncoding` sets `holds _ := True`, so the contract is
    `∀ n, 3 ≤ n → True`. -/
theorem standard_fermat_at_pf_encoding_iff :
    Standard_FermatLastTheorem_Standard PF_FermatEncoding ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ => trivial⟩

/-! ## §3 — The ledger

Entries verified by reading the Lean on 2026-11-21. -/

/-- Claim: the substrate is forced, not chosen — Glimm's UHF
    classification at `3^∞`. Inventory Claim 1. -/
def entry_substrate_rigidity : ClaimEntry where
  id := "substrate-rigidity"
  source := "ch34A + ch17 / inventory Claim 1"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.SubstrateRigidity.T_infinity_rigidity"
  statement := ∀ (A : Type) [CStarAlgebra A],
    Substrate3Inf A → Nonempty (A ≃⋆ₐ[ℂ] TimelessFieldCompletion)
  note := "Glimm 1960 UHF classification specialised to the supernatural \
    number 3^infinity. First Lean 4 formalisation. r337 strengthened it: \
    unique traciality was a FIELD of Substrate3Inf, no proof consumed it, \
    so the hypothesis was removed and is recovered by transport along the \
    rigidity isomorphism -- a dense ternary matrix tower alone forces the \
    substrate."
  obligation := PLift.up (fun A _ h => T_infinity_rigidity A h)

/-- Claim: `π` cannot come from the substrate's trace channel.
    Inventory Claim 3. -/
def entry_pi_obstruction : ClaimEntry where
  id := "substrate-pi-obstruction"
  source := "ch34A + ch17 / inventory Claim 3"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.AlphaL5PiScalingObstruction.l5_not_derivable_from_ktheoretic_ratio"
  statement := ∀ a b : ℝ, MemZ13 a → MemZ13 b → a ≠ 0 → b / a ≠ Real.pi
  note := "The trace range of the substrate is Z[1/3]; a quotient of two \
    of its elements is rational and pi is not. A tight NEGATIVE result: it \
    is what makes the alpha-values posits rather than derivations, and the \
    inventory says so."
  obligation := PLift.up l5_not_derivable_from_ktheoretic_ratio

/-- Claim: the α-values. Inventory Claim 4 — **definitions, not
    derivations**, which the inventory already states. -/
def entry_alpha_values : ClaimEntry where
  id := "alpha-values"
  source := "ch34A + ch09 / inventory Claim 4"
  register := .posit
  inventoryStatus := "DEFINITIONS, not derivations"
  leanName := "PF/CrossMillenniumSharedInvariants.lean"
  statement := True
  note := "alpha_Poincare = 1, alpha_P = sqrt 2, alpha_RH = 3/2, \
    alpha_NS = 3pi/2, alpha_YM = 2, alpha_BSD = 3pi/4, \
    alpha_Hodge = phi, alpha_QG = sqrt(2pi). These are `noncomputable \
    def`s. Derivation from the substrate is not merely absent -- it is \
    obstructed through the trace channel by entry_pi_obstruction. \
    Corroboration is a single IBM dataset, EMPIRICAL."
  obligation := PUnit.unit

/-- Claim: the cross-Millennium identities. Inventory Claim 5. -/
def entry_alpha_identity : ClaimEntry where
  id := "alpha-identity-RH-YM"
  source := "ch34A + ch09 / inventory Claim 5.9"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.CrossMillenniumSharedInvariants.α_RH_mul_YM_eq_three"
  statement := α_RH * α_YM = 3
  note := "Representative of the fifteen identities. Each is kernel-clean \
    and each is algebra on the posited values -- true, and no stronger \
    than the definitions it relates."
  obligation := PLift.up α_RH_mul_YM_eq_three

/-- Claim: the Poincaré conjecture itself. **Not expressible here.** -/
def entry_poincare_faithful : ClaimEntry where
  id := "poincare-faithful"
  source := "ch34A_substrate_theorem / inventory addendum XI"
  register := .unstatable
  inventoryStatus := "not expressible at this pin"
  leanName := ""
  statement := True
  note := "The Poincare conjecture cannot be stated at this pin: mathlib \
    has no smooth-3-manifold diffeomorphism classification apparatus, and \
    PF formalises neither Ricci flow nor W-entropy on 3-manifolds. \
    PerelmanSurgeryProcedure is `Prop := True` and its own docstring says \
    so. Settled externally by Perelman 2003 (Clay-awarded 2010) and \
    formalised by nobody."
  obligation := PUnit.unit

/-- Claim: PF's Clay-Poincaré discharge. **`analogue`** — this is the
    entry that the mechanism exists for. -/
def entry_poincare_encoding : ClaimEntry where
  id := "poincare-pf-encoding"
  source := "ch34A_substrate_theorem / inventory XII.A.7"
  register := .analogue
  inventoryStatus := "KERNEL-VERIFIED on PF_PoincareEncoding"
  leanName := "PF.Referee.PoincareCapstoneTypedBridge.PF_Poincare_capstone_yields_Clay_Poincare_standard"
  statement := Clay_Poincare_Standard PF_PoincareEncoding
  note := "TRUE, and NOT the Poincare conjecture. The encoding sets \
    SmoothThreeManifold := R, isClosed a := 0 < a, isSimplyConnected \
    a := a = 1, isDiffeomorphicToS3 a := (cascade sum = 3). So the \
    predicate is the cascade sum at 1, and that sum is the geometric \
    series with ratio Z_cascade/S_cascade = 2/3, whose value 3 is \
    (1 - 2/3)^{-1}. The 3 does not come from the dimension of a sphere; \
    it comes from the chosen ratio."
  obligation := ⟨_, PLift.up clay_poincare_at_pf_encoding_iff⟩

/-- Claim: PF's Clay-NS substrate discharge. **`analogue`**, and the
    sharpest case: the predicate is `True`. -/
def entry_ns_encoding : ClaimEntry where
  id := "ns-pf-substrate-encoding"
  source := "ch22_navier_stokes / inventory Claim 18"
  register := .analogue
  inventoryStatus := "KERNEL-VERIFIED on PF_NSEncodingSubstrate"
  leanName := "PF.Referee.NavierStokesCapstoneDisclosure.clay_standard_substrate_is_vacuous"
  statement := Clay_NavierStokes_Standard PF_NSEncodingSubstrate
  note := "The encoding sets Velocity := Unit and InitialData := Unit, so \
    the Clay predicate at it is equivalent to True -- proved 2026-11-21 in \
    the disclosure file. The faithful carrier is PF_NSEncodingFaithful, \
    which is NOT discharged."
  obligation := ⟨_, PLift.up clay_standard_substrate_is_vacuous⟩

/-- Claim: PF's typed Fermat contract. **`analogue`** — `holds _ := True`. -/
def entry_fermat_encoding : ClaimEntry where
  id := "fermat-pf-encoding"
  source := "ch24_birch_swinnerton_dyer / inventory addendum XI"
  register := .analogue
  inventoryStatus := "KERNEL-VERIFIED on PF_FermatEncoding"
  leanName := "PF.Referee.FermatCapstoneTypedBridge.PF_Fermat_capstone_yields_Standard_FermatLastTheorem_standard"
  statement := Standard_FermatLastTheorem_Standard PF_FermatEncoding
  note := "The encoding sets holds _ := True, and the capstone's proof is \
    `intro _n _h; trivial`. The real Fermat content in the corpus is \
    elsewhere and is genuine: mathlib's not_fermat_42 for n = 4 sum form, \
    and PF's own not_fermat_42_sub for the difference form."
  obligation := ⟨_, PLift.up standard_fermat_at_pf_encoding_iff⟩

/-- Claim: Fermat for `n = 4`, difference form — PF's own, and real. -/
def entry_fermat_n4_diff : ClaimEntry where
  id := "fermat-n4-difference"
  source := "ch24_birch_swinnerton_dyer / inventory addendum XI"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PF.not_fermat_42_sub"
  statement := type_of% @PF.not_fermat_42_sub
  note := "PF.not_fermat_42_sub proves a^4 - b^4 != c^2, which mathlib \
    does not carry (it has only the sum form). Load-bearing: it unlocks \
    the second exact rank-0 curve by Fermat descent. Entered as `proved` \
    with the statement held at the citation level because the theorem \
    lives outside this file's import set."
  obligation := PLift.up @PF.not_fermat_42_sub

/-- Claim: the Riemann Hypothesis. **`external`** as of 2026-11-20. -/
def entry_rh_external : ClaimEntry where
  id := "rh-external-settlement"
  source := "ch20_riemann_hypothesis / anchor set"
  register := .external
  inventoryStatus := "external settlement 2026-11-20"
  leanName := ""
  statement := True
  note := "Alpoege released a 175,187-file Lean 4 archive claiming RH and \
    GRH on 2026-11-20; the Lean and Mathlib communities, endorsed by the \
    Lean FRO and the Mathlib Initiative, stated full confidence in the \
    classical-RH proof on 2026-11-21. NOT Clay-certified (publication, two \
    years, general acceptance still required). PF's own RH route is \
    independent and remains CONDITIONAL -- see rh_below_15_conditional, \
    which is conditional on three right-edge sign facts."
  obligation := PUnit.unit

/-! ## §5 — The remaining inventory claims

Entries 11–35, covering inventory Claims 2 and 6–32. Every theorem name
was verified present on disk on 2026-11-21 before being cited here —
the inventory is dated 2026-11-15 and a stale name misdirected two
repairs earlier the same day.

`type_of% @Name` names each statement instead of transcribing it, so an
upstream change breaks this file rather than silently diverging. `@`
blocks implicit insertion so the full `∀`-type is taken.

Two orthogonal fields now carry the honesty:

* `register` — what **this entry** kernel-checks.
* `inventoryStatus` — the inventory's own verdict for the claim.

So `provedElsewhere` + `"KERNEL-VERIFIED"` says exactly what is true: the
claim is proved in the corpus, verified by name on disk, and *this* entry
cites rather than links it. Upgrading such an entry to `proved` is a
matter of adding one import, which makes the remaining work a measurable
list inside the Lean rather than a note in a markdown file. -/

/-! ### Substrate -/

/-- Claim 2 — the substrate's trace is unique, and derived not assumed. -/
def entry_trace_unique : ClaimEntry where
  id := "substrate-trace-unique"
  source := "ch34A + ch17 / inventory Claim 2"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.SubstrateTraceUniqueness.substrate_UHF_trace_unique"
  statement := type_of% @PrincipiaTractalis.SubstrateTraceUniqueness.substrate_UHF_trace_unique
  note := "Uniqueness of the continuous unital tracial functional. r337 \
    showed this was a REDUNDANT field of Substrate3Inf -- no proof \
    consumed it -- so it was removed as a hypothesis and recovered by \
    transport along the rigidity isomorphism."
  obligation := PLift.up @PrincipiaTractalis.SubstrateTraceUniqueness.substrate_UHF_trace_unique

/-! ### Riemann Hypothesis -/

/-- Claim 6 — the four Hilbert–Pólya formulations, and HP ⇒ RH. -/
def entry_hp_implies_rh : ClaimEntry where
  id := "rh-hp-implies-rh"
  source := "ch20_riemann_hypothesis / inventory Claim 6"
  register := .proved
  inventoryStatus := "CONDITIONAL REDUCTION"
  leanName := "PrincipiaTractalis.HilbertPolyaIdentificationPrecise.hilbert_polya_implies_RH"
  statement := type_of% @PrincipiaTractalis.HilbertPolyaIdentificationPrecise.hilbert_polya_implies_RH
  note := "CORRECTED 2026-11-30, twice over. (1) The antecedents named here \
    were the WRONG ONES: hilbert_polya_implies_RH takes \
    PF_T3SymIsHilbertPolyaOperator and HilbertPolyaProgramConjecture (the \
    UNRESTRICTED forms), not HilbertPolyaProgramConjecture_Positive, and \
    RHSpectralSurjectivityConjecture does not appear in it at all. (2) Those \
    antecedents are not `open` -- the first is FALSE, refuted in this tree on \
    2026-10-06 (entry_positive_complete_oracle_refuted), and the second is \
    therefore PROVABLE, discharged in three tokens by \
    RHConditionalChainClosure.hp_program_conjecture_is_provable. So this \
    theorem is VACUOUS: ledger_hp_theorem_needs_only_the_refuted_front shows \
    its whole content is the refuted front. The register stays `proved` \
    because the Lean implication IS proved -- a true statement about an empty \
    hypothesis class -- and that is exactly why the note has to say so. Use \
    the _Positive variants in HilbertPolyaIdentificationBulletproof for the \
    live form; ch20 records that their operator premise is discharged \
    unconditionally, leaving the positive program conjecture equivalent to RH \
    itself."
  obligation := PLift.up @PrincipiaTractalis.HilbertPolyaIdentificationPrecise.hilbert_polya_implies_RH

/-- **★ EIGHT positive-complete oracle Props are FALSE** — the corpus
refuting its own RH-axis hypothesis class, axiom-free, from two results it
already held. -/
def entry_positive_complete_oracle_refuted : ClaimEntry where
  id := "rh-positive-complete-oracle-refuted"
  source := "ch20_riemann_hypothesis / 2026-10-06 landing"
  register := .refuted
  inventoryStatus := "KERNEL-VERIFIED (negation)"
  leanName :=
    "PrincipiaTractalis.PositiveCompleteOracleRefutation.not_PF_T3SymIsHilbertPolyaOperator"
  statement :=
    PrincipiaTractalis.HilbertPolyaIdentificationPrecise.PF_T3SymIsHilbertPolyaOperator
  note := "The Prop that fronts this corpus's RH-axis headline theorems is \
    FALSE, and so are seven siblings: StripCompletePositiveOracleExists, \
    OnLineOrdinateOracleExists, BerryKeatingHamiltonianHypothesis, \
    ConnesTraceFormulaHypothesis, BostConnesKMSPhaseTransition, \
    Mayer_T3Sym_CanonicalSpectrum_HitsAllZetaZeros and \
    Mayer1991_SymmetricQuotientHasZetaSpectrum. One argument kills all eight: \
    r324 gives an unconditional on-line zero with 1 < t < 15, \
    XiRealWitness.riemannZeta_conj turns it into a zero at 1/2 - i t, and no \
    all-positive oracle can enumerate a zero of negative ordinate. NOTHING \
    TRUE BECAME FALSE: no theorem in the corpus PROVES any of the eight, so \
    every occurrence is a hypothesis or one side of a biconditional between \
    two false Props -- this is the removal of a vacuity, not the withdrawal \
    of a result, and it says nothing whatever about RH. Two files diagnosed \
    it in prose in June 2026 and the response was to add repaired _Positive \
    variants while leaving the eight originals standing with their \
    published-conjecture docstrings intact; the _Positive variants are \
    untouched and the module proves it \
    (refutation_witness_is_outside_the_positive_form). Entered in the ledger \
    2026-11-30, having had no ledger row and no manuscript surface for eight \
    weeks."
  obligation := PLift.up
    PrincipiaTractalis.PositiveCompleteOracleRefutation.not_PF_T3SymIsHilbertPolyaOperator

/-- **★ The RH-conditional chain is closed from BOTH ends** — for two
independent reasons, neither of which is a proof of RH. -/
def entry_rh_chain_closed_both_ends : ClaimEntry where
  id := "ch20-rh-conditional-chain-closed"
  source := "ch20_riemann_hypothesis / 2026-11-30 landing"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (2026-11-30)"
  leanName :=
    "PrincipiaTractalis.RHConditionalChainClosure.rh_conditional_chain_closed_from_both_ends"
  statement := type_of%
    @PrincipiaTractalis.RHConditionalChainClosure.rh_conditional_chain_closed_from_both_ends
  note := "ANTECEDENT END: the unrestricted HP front is false, so everything \
    fronted by it is vacuous -- and PF's HilbertPolyaProgramConjecture, whose \
    docstring read 'Status: PUBLISHED CONJECTURE', is therefore a THEOREM, \
    discharged in three tokens. That is a fact about this ENCODING, not about \
    the published Hilbert-Polya conjecture, which is untouched: the encoding \
    demands an oracle simultaneously line-complete and everywhere positive. \
    CONSEQUENT END: given mathlib's externally proved RH, every PF \
    implication concluding in PF's strip statement is inert \
    (every_rh_conditional_is_inert). The two ends are INDEPENDENT -- the \
    first is arithmetic internal to this corpus, established 2026-10-06 and \
    needing nothing external; the second rests on the 2026-11-20 settlement. \
    THE ONE LIVE DIRECTION, bridged: RH -> X for X other than RH is neither \
    vacuous nor inert, and the spectral route's strip/line gap now collapses \
    from an externally verified theorem -- strip-surjectivity and on-line \
    surjectivity coincide, with the forward half needing no hypothesis at \
    all, so what remains open on that route is OnLineSurjectivityConjecture \
    alone. Claims nothing about RH, and the anchor set remains one."
  obligation := PLift.up
    @PrincipiaTractalis.RHConditionalChainClosure.rh_conditional_chain_closed_from_both_ends

/-- Claim 7 — `ξ` has no off-line zeros in `|t| ≤ 15`, conditional on
    three right-edge sign facts. -/
def entry_rh_below_15 : ClaimEntry where
  id := "rh-below-15-conditional"
  source := "ch20_riemann_hypothesis / inventory Claim 7"
  register := .provedElsewhere
  inventoryStatus := "CONDITIONAL REDUCTION"
  leanName := "PrincipiaTractalis.RHBelow15Conditional.rh_below_15_conditional"
  statement := True
  note := "Conditional on R1 and R2 and R3, the three sign facts for \
    xi(1+it) on sub-intervals of [0,15]. Those are NUMERICALLY confirmed \
    and not Lean-verified -- they are the open antecedents. Real analytic \
    content and the statement matches the intention. \
    CITED rather than kernel-linked ON PURPOSE: the module transitively \
    imports PF.Analytic.RightEdgeSigns_2026_10_08, which PF.lean's own \
    2026-11-02 closure-repair note records as deliberately OUTSIDE the \
    closure because it pulls 4,847 modules of which 4,104 are \
    RiemannXiBox0Panels. Linking it here would silently reverse that \
    decision. AND THE COST IS NOW MEASURED, not inherited: timed \
    2026-11-21, a build of that module ran 600 s wall over only 193 \
    modules and was still actively elaborating, unfinished. So the \
    2026-11-02 decision is confirmed rather than taken on trust. Every \
    other provedElsewhere entry was upgraded to kernel-linked `proved` \
    on 2026-11-21; these two are the deliberate exceptions."
  obligation := PUnit.unit

/-- Claim 8 — the unconditional box march. -/
def entry_rh_box_march : ClaimEntry where
  id := "rh-box-march"
  source := "ch20_riemann_hypothesis / inventory Claim 8"
  register := .provedElsewhere
  inventoryStatus := "KERNEL-VERIFIED, UNCONDITIONAL (per-panel)"
  leanName := "PF/Analytic/FourierPanels/*"
  statement := True
  note := "Per-panel interval arithmetic giving no zeros of xi in \
    {0 <= sigma <= 1, 0 <= t <= 829/64}. UNCONDITIONAL, which the \
    [0,15] result is not. Blocked at the next panel: gate lhs = 1.108 > 1 \
    at D = 1, and NOT r-tunable (checked at r = 1/64 and 1/128). Cited \
    rather than linked for two independent reasons: there is no single \
    capstone theorem -- the content is per-segment panel files, \
    Seg*Range_c829_64_* -- and importing that tree costs over 600 s of \
    elaboration, measured 2026-11-21. Every other provedElsewhere entry \
    was upgraded to kernel-linked `proved` the same day."
  obligation := PUnit.unit

/-- Claim 9 — Clay RH reduced to one named hypothesis. The Clay
    predicate here is wired to mathlib's real `riemannZeta`. -/
def entry_rh_clay_capstone : ClaimEntry where
  id := "rh-clay-capstone-v2"
  source := "ch20_riemann_hypothesis / inventory Claim 9"
  register := .proved
  inventoryStatus := "CONDITIONAL REDUCTION of the LITERAL Clay statement"
  leanName := "PF.Referee.RHCapstoneTypedBridgeV2.PF_RH_capstone_yields_Clay_RH_standardV2"
  statement := type_of% @PF.Referee.RHCapstoneTypedBridgeV2.PF_RH_capstone_yields_Clay_RH_standardV2
  note := "NOT an analogue: Clay_RiemannHypothesis_Standard is wired to \
    the real riemannZeta, so this is a genuine reduction of literal Clay \
    RH to the named `surjectivity` hypothesis (RH_OpenFrontierV2). \
    Whether that frontier is more tractable than RH is for an analytic \
    number theorist to judge. Since 2026-11-20 RH is externally settled \
    -- see entry_rh_external -- so the reduction is now a parallel route \
    to a known theorem."
  obligation := PLift.up @PF.Referee.RHCapstoneTypedBridgeV2.PF_RH_capstone_yields_Clay_RH_standardV2

/-! ### P vs NP -/

/-- Claim 10 — the spectral gap is nonzero. Note the theorem's NAME. -/
def entry_spectral_gap : ClaimEntry where
  id := "pnp-spectral-gap"
  source := "ch21_p_vs_np / inventory Claim 10"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.P_neq_NP"
  statement := type_of% @PrincipiaTractalis.P_neq_NP
  note := "The theorem is named P_neq_NP and its statement is \
    `spectral_gap != 0` -- a real-number inequality, NOT the class \
    separation. The inventory says so explicitly. The name is the kind \
    of thing a referee will grep; this entry puts the real statement \
    beside it."
  obligation := PLift.up @PrincipiaTractalis.P_neq_NP

/-- Claim 11 — the class-separation bridge. -/
def entry_pnp_bridge : ClaimEntry where
  id := "pnp-separation-bridge"
  source := "ch21_p_vs_np / inventory Claim 11"
  register := .proved
  inventoryStatus := "CONDITIONAL REDUCTION"
  leanName := "PrincipiaTractalis.PNPClassSeparationCarrierV2.enum_to_class_separation_bridge_V2_iff_literal_P_neq_NP_V2"
  statement := type_of% @PrincipiaTractalis.PNPClassSeparationCarrierV2.enum_to_class_separation_bridge_V2_iff_literal_P_neq_NP_V2
  note := "Bridges spectral_gap != 0 to literal P != NP conditional on a \
    faithful-separator premise, which the inventory's Route 2 records as \
    EQUIVALENT TO CLAY P vs NP. The PF_ComplexityEncoding itself is \
    genuinely faithful (real Turing machines, certificates, Cook 1971, \
    and Clay_PvsNP_Standard as non-surjectivity of the inclusion) -- \
    this axis is the one whose encoding does NOT substitute its carrier."
  obligation := PLift.up @PrincipiaTractalis.PNPClassSeparationCarrierV2.enum_to_class_separation_bridge_V2_iff_literal_P_neq_NP_V2

/-- Claim 12 — the IBM run. -/
def entry_ibm_coherence : ClaimEntry where
  id := "pnp-ibm-143"
  source := "ch21_p_vs_np / inventory Claim 12"
  register := .empirical
  inventoryStatus := "EMPIRICAL — single dataset"
  leanName := ""
  statement := True
  note := "100% coherence on a 2026-05-23 IBM Quantum run over 143 Smale \
    1998 / DARPA 2008 problems. CSV and script in ARCHIVE. NOT reproduced \
    on another machine. This is the sole corroboration offered for the \
    alpha-values, which entry_alpha_values registers as posits."
  obligation := PUnit.unit

/-! ### Yang–Mills -/

/-- Claim 13 — Wilson lattice reflection positivity, continuous test
    functions. Real gauge theory: `GaugeField L := LatticeLink L → SU2`. -/
def entry_wilson_rp_cont : ClaimEntry where
  id := "ym-wilson-rp-continuous"
  source := "ch23_yang_mills / inventory Claim 13"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED, UNCONDITIONAL"
  leanName := "PF.YangMills.wilson_reflection_positivity_of_continuous"
  statement := type_of% @PF.YangMills.wilson_reflection_positivity_of_continuous
  note := "For finite even periodic lattices the theta-crossed Gram \
    matrix of continuous test functions supported on the non-negative \
    half is PosSemidef, with gauge fields valued in SU2. Genuine lattice \
    gauge theory and genuinely unconditional -- one of the corpus's real \
    assets, independent of the alpha-skeleton."
  obligation := PLift.up @PF.YangMills.wilson_reflection_positivity_of_continuous

/-- Claim 14 — the same, extended to `L²`. -/
def entry_wilson_rp_l2 : ClaimEntry where
  id := "ym-wilson-rp-l2"
  source := "ch23_yang_mills / inventory Claim 14"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED, UNCONDITIONAL"
  leanName := "PF.YangMills.wilson_reflection_positivity_of_L2_strong"
  statement := type_of% @PF.YangMills.wilson_reflection_positivity_of_L2_strong
  note := "Claim 13 for StronglyMeasurable + MemLp 2 test functions. The \
    L2 extension is the harder half and it is closed."
  obligation := PLift.up @PF.YangMills.wilson_reflection_positivity_of_L2_strong

/-- Claim 15 — the Clay YM capstone. **`analogue`**. -/
def entry_ym_clay_capstone : ClaimEntry where
  id := "ym-clay-capstone-v4"
  source := "ch23_yang_mills / inventory Claim 15"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED on PF_YMEncodingV4; NOT a Clay discharge"
  leanName := "PrincipiaTractalis.YM_ContinuumWightmanV4.PF_YM_capstone_yields_Clay_YangMillsMassGap_standardV4"
  statement := type_of% @PrincipiaTractalis.YM_ContinuumWightmanV4.PF_YM_capstone_yields_Clay_YangMillsMassGap_standardV4
  note := "Discharged with mass gap 3/2 on an encoding whose carrier is \
    finite-dimensional Fin 2 -> R, not the infinite-dimensional Clay \
    setting; no continuum limit and no SU(3). The author labels it NOT a \
    Clay discharge in-file. The sibling PF_YMEncoding is sharper still: \
    GaugeGroup := Unit, QYM := Matrix (Fin 2) (Fin 2) R, and \
    massGap _ := 1/2 as a literal constant. Belongs in `analogue` once \
    its reduction is written; cited here pending that."
  obligation := PLift.up @PrincipiaTractalis.YM_ContinuumWightmanV4.PF_YM_capstone_yields_Clay_YangMillsMassGap_standardV4

/-- Claim 16 — the chapter's own mass-gap formula, refuted in-chapter. -/
def entry_ym_massgap_refuted : ClaimEntry where
  id := "ym-massgap-formula-refuted"
  source := "ch23_yang_mills / inventory Claim 16"
  register := .proved
  inventoryStatus := "REFUTED — kernel-verified negative content"
  leanName := "PrincipiaTractalis.Ch20Ch25Numerics.formula_output_ne_printed"
  statement := type_of% @PrincipiaTractalis.Ch20Ch25Numerics.formula_output_ne_printed
  note := "The chapter's own Delta = hbar c omega_c pi/10 = 420.43 MeV is \
    REFUTED by three independent routes inside the chapter: the resonance \
    zero does not exist, the displayed product is 132.148 not 420.43, and \
    the corrected formula caps at 62.3 MeV over every alpha. Honestly \
    recorded, and a refutation of PF's own claim being kernel-verified is \
    evidence the process has teeth."
  obligation := PLift.up @PrincipiaTractalis.Ch20Ch25Numerics.formula_output_ne_printed

/-! ### Navier–Stokes -/

/-- Claim 17 — the vortex-stretching hypothesis at every Galerkin cutoff. -/
def entry_ns_vortex_all_n : ClaimEntry where
  id := "ns-vortex-stretching-all-n"
  source := "ch22_navier_stokes / inventory Claim 17"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED, UNCONDITIONAL per-n"
  leanName := "PrincipiaTractalis.NS3DVortexStretchingObstruction.vortexStretchingBoundedHypothesis_holds"
  statement := type_of% @PrincipiaTractalis.NS3DVortexStretchingObstruction.vortexStretchingBoundedHypothesis_holds
  note := "Holds for every n. The UNIFORM-in-n bound is the gap and is \
    explicitly named, not closed -- and the 2026-11-21 reading found the \
    per-n bound is free at K = 1, so the cascade route to the uniform \
    bound carries no content."
  obligation := PLift.up @PrincipiaTractalis.NS3DVortexStretchingObstruction.vortexStretchingBoundedHypothesis_holds

/-- Claim 18 — the Clay NS capstone V4. -/
def entry_ns_clay_v4 : ClaimEntry where
  id := "ns-clay-capstone-v4"
  source := "ch22_navier_stokes / inventory Claim 18"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED on PF_NS3DEncodingV4; NOT a Clay discharge"
  leanName := "PF.NavierStokes.NS3DRegularitySolutionV4.PF_NS_capstone_yields_Clay_NavierStokes_standardV4"
  statement := type_of% @PF.NavierStokes.NS3DRegularitySolutionV4.PF_NS_capstone_yields_Clay_NavierStokes_standardV4
  note := "The encoding uses `smoothness := True`, not literal C^infty, \
    and NS_LocalToGlobalBootstrap (Leray 1934 + Hopf 1951, absent from \
    mathlib) remains open. Author labels it NOT a Clay discharge in-file. \
    The substrate sibling is entry_ns_encoding, whose predicate is \
    PROVED equivalent to True."
  obligation := PLift.up @PF.NavierStokes.NS3DRegularitySolutionV4.PF_NS_capstone_yields_Clay_NavierStokes_standardV4

/-- Claim 19 — Route A, the remaining classical-analysis bar. -/
def entry_ns_route_a : ClaimEntry where
  id := "ns-route-a"
  source := "ch22_navier_stokes / inventory Claim 19"
  register := .openStatement
  inventoryStatus := "OPEN"
  leanName := ""
  statement := True
  note := "Three ordered items: Schwartz dense in L2 by mollification; \
    Galerkin to weak formulation; direct Young for L1 * L2 -> L2. The \
    third landed 2026-11-15 as convolution_squared_le_L1_sq_mul_L2_sq and \
    the L1*L1 corner landed 2026-11-18."
  obligation := PUnit.unit

/-- The steady vorticity transport equation, derived 2026-11-21. -/
def entry_ns_steady_transport : ClaimEntry where
  id := "ns-steady-vorticity-transport"
  source := "ch22_navier_stokes / 2026-11-21 landing"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (post-dates the inventory)"
  leanName := "PF.NavierStokes.FeffermanFaithful.steady_vorticity_transport_of_contDiff"
  statement := type_of% @PF.NavierStokes.FeffermanFaithful.steady_vorticity_transport_of_contDiff
  note := "(u.grad)omega_3 = (omega.grad)u_3 + nu Lap omega_3 DERIVED \
    from the steady momentum equation and div u = 0, with no \
    differentiability side conditions. Two witnesses make it non-vacuous: \
    plane Couette satisfies the hypotheses with omega_3 = -1, and for the \
    strain-rotation field the conclusion reads 0 = 4. STEADY ONLY and no \
    part of the Clay problem."
  obligation := PLift.up @PF.NavierStokes.FeffermanFaithful.steady_vorticity_transport_of_contDiff

/-! ### Birch–Swinnerton-Dyer -/

/-- Claim 20a — an exact rank-0 curve by Fermat descent. -/
def entry_bsd_rank0_a : ClaimEntry where
  id := "bsd-rank0-y2x3plusx"
  source := "ch24_birch_swinnerton_dyer / inventory Claim 20"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve_rank_eq_zero"
  statement := type_of% @PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve_rank_eq_zero
  note := "Module.rank Z Ecurve.toAffine.Point = 0 for y^2 = x^3 + x, \
    conductor 64, by classical Fermat infinite descent through mathlib's \
    not_fermat_42. An EXACT rank, not a bound -- real BSD-adjacent \
    arithmetic."
  obligation := PLift.up @PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve_rank_eq_zero

/-- Claim 20b — the second exact rank-0 curve, via PF's own difference
    form. -/
def entry_bsd_rank0_b : ClaimEntry where
  id := "bsd-rank0-y2x3minusx"
  source := "ch24_birch_swinnerton_dyer / inventory Claim 20"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.Ch24DescentSubRatBridge20261114.Ecurve32a2_rank_eq_zero"
  statement := type_of% @PrincipiaTractalis.Ch24DescentSubRatBridge20261114.Ecurve32a2_rank_eq_zero
  note := "y^2 = x^3 - x, LMFDB 32.a3, conductor 32 -- the \
    congruent-number curve E_1. Depends on PF's own not_fermat_42_sub \
    (difference form a^4 - b^4 != c^2), which mathlib does not carry. \
    That is the load-bearing original contribution on this axis."
  obligation := PLift.up @PrincipiaTractalis.Ch24DescentSubRatBridge20261114.Ecurve32a2_rank_eq_zero

/-- Claim 21 — rank-≥1 curves by explicit witnesses. -/
def entry_bsd_rank_ge_one : ClaimEntry where
  id := "bsd-rank-ge-one"
  source := "ch24_birch_swinnerton_dyer / inventory Claim 21"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.Ch24RankRegistry.sixteen_rank_ge_one"
  statement := type_of% @PrincipiaTractalis.Ch24RankRegistry.sixteen_rank_ge_one
  note := "REPOINTED 2026-12-01 from one curve's theorem to the whole set, \
    and the count corrected. Multi-smul non-torsion points give the lower \
    bound. SIXTEEN curves -- 37a1 43a1 53a1 61a1 79a1 80b 83a1 89a1 91a1 \
    101a1 102a1 106a1 131a1 141a1 389a1 5077a1 -- matching ch24's own \
    corrected count, and now checkable from this entry's TYPE rather than \
    asserted in prose; the note previously said fifteen by a 2026-11-16 \
    count while pointing at E91a1 alone. Five of the sixteen (80b, 91a1, \
    102a1, 131a1, 141a1) were outside PF.lean's closure until the registry \
    was imported. Lower bounds, not exact ranks, and no analytic rank -- \
    mathlib has no L(E,s) -- so the Clay equality is not touched."
  obligation := PLift.up @PrincipiaTractalis.Ch24RankRegistry.sixteen_rank_ge_one

/-- **★ ch24's whole Mordell-Weil rank picture in one declaration.** -/
def entry_ch24_rank_registry : ClaimEntry where
  id := "ch24-rank-registry"
  source := "ch24_birch_swinnerton_dyer / 2026-12-01 landing"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (2026-12-01)"
  leanName := "PrincipiaTractalis.Ch24RankRegistry.ch24_rank_registry"
  statement := type_of% @PrincipiaTractalis.Ch24RankRegistry.ch24_rank_registry
  note := "Twenty claims, no hypotheses, one axiom print: the sixteen \
    rank-ge-1 lower bounds, the two strengthenings (389a1 >= 2 by a \
    regulator determinant, 5077a1 >= 3) and the two EXACT rank-0 values. \
    The chapter asserted the count in prose and nothing checked it; the \
    pre-existing bundle covered ten. TWO NAMING TRAPS are written into the \
    statement because unqualified they mislead: E43a1 and E_43a1 are \
    DIFFERENT Lean objects for the same LMFDB curve (appK's 'two naming \
    patterns'), and the two exact-rank theorems are both about an object \
    called Ecurve -- y^2 = x^3 + x in one file, y^2 = x^3 - x (32a2) in the \
    other -- so read unqualified the two conjuncts look like one claim \
    twice, and there is no object named Ecurve32a2 despite the theorem \
    name. ALGEBRAIC ranks only. Sixteen of the twenty are lower bounds, so \
    'rank exactly n' stays unreachable for those independently of the \
    L-function gap; the two exact values are rank 0 by 2-descent over \
    mathlib's not_fermat_42 and this corpus's not_fermat_42_sub, and that \
    method does NOT transfer to the rank-ge-1 family, which has trivial \
    2-torsion. Not BSD and not progress toward it."
  obligation := PLift.up @PrincipiaTractalis.Ch24RankRegistry.ch24_rank_registry

/-- **★ The rank UPPER-bound engine, and the frontier as one elementary Prop.** -/
def entry_bsd_rank_upper_engine : ClaimEntry where
  id := "ch24-rank-upper-bound-engine"
  source := "ch24_birch_swinnerton_dyer / 2026-12-01 landing"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (2026-12-01)"
  leanName := "PrincipiaTractalis.BSDRankUpperBound.bsd_rank_upper_bound_engine"
  statement := type_of% @PrincipiaTractalis.BSDRankUpperBound.bsd_rank_upper_bound_engine
  note := "The tree's only upper-bound tool was rank_eq_zero_of_two_torsion \
    (rank 0 from every point being 2-torsion) and there was NOTHING for \
    rank <= n. This supplies the general machinery from mathlib's rank_le and \
    proves PairwiseDependent M -- every two elements satisfy a nontrivial \
    integral relation -- EQUIVALENT to Module.rank Z M <= 1, both directions. \
    Hence for any curve with a known lower bound of 1, rank = 1 iff \
    PairwiseDependent. THIS REFORMULATES THE GAP AND DOES NOT SHRINK IT: the \
    equivalence is exact so the mathematics is as hard as before, but the open \
    content no longer needs INFRASTRUCTURE -- no descent map, no Selmer group, \
    no local-solubility machinery, none of which exists at this pin. Same move \
    as ExternalRHBridge's NoZerosOutsideStrip. Non-vacuity AND sharpness are \
    proved on real curves: y^2 = x^3 + x satisfies the Prop (every point \
    2-torsion) and the engine returns rank <= 1 end to end; 389a1 and 5077a1 \
    provably do NOT satisfy it, from the corpus's own regulator-determinant \
    bounds. Also generalises the rank-0 engine from 2-torsion to arbitrary \
    finite order -- the dual of the ~IsOfFinAddOrder certificates carrying all \
    sixteen lower bounds -- and re-derives Ecurve_rank_eq_zero through it, a \
    second independent route to an existing headline. NO curve's rank is newly \
    determined and nothing touches L(E,s)."
  obligation := PLift.up @PrincipiaTractalis.BSDRankUpperBound.bsd_rank_upper_bound_engine

/-- **★ The E_37a1 frontier reduced to one classical fact about one point.** -/
def entry_bsd_rank_one_generator : ClaimEntry where
  id := "ch24-rank-one-from-generator"
  source := "ch24_birch_swinnerton_dyer / 2026-12-01 landing"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (2026-12-01)"
  leanName := "PrincipiaTractalis.BSDRankOneFromGenerator.bsd_rank_one_from_generator"
  statement := type_of% @PrincipiaTractalis.BSDRankOneFromGenerator.bsd_rank_one_from_generator
  note := "A Z-module generated by ONE element is pairwise dependent, hence has \
    rank <= 1. For E_37a1 the corpus already carries the candidate generator -- \
    P37 = (0,0), the LMFDB 37.a1 generator, proved non-torsion here and the \
    basis of E37a1_rank_ge_one -- so the open content becomes the single \
    sentence '(0,0) generates E_37a1(Q)', and \
    e37a1_rank_eq_one_of_generator turns it into rank = 1 in one line against \
    that lower bound. THE GENERATOR FACT IS NOT PROVED, HERE OR ANYWHERE IN \
    THIS CORPUS, and this is NOT progress toward proving it: PairwiseDependent \
    is EQUIVALENT to rank <= 1, so the hypothesis carries the full weight of \
    the open problem and is no easier for being shorter to write. What improves \
    is statability and checkability -- it is the fact a number theorist would \
    look up, about a specific point, rather than a quantification over pairs. \
    Chain verified end to end on the rank-0 curve (ecurve_cyclicZ, from the \
    corpus's own two-element description of that group) and provably FAILS on \
    389a1 (not_cyclicZ_E389a1), so the hypothesis is neither vacuous nor \
    trivially available."
  obligation := PLift.up @PrincipiaTractalis.BSDRankOneFromGenerator.bsd_rank_one_from_generator

/-- **★ Countermodel risk H3 — the program's only edge test — settled
NEGATIVELY.** -/
def entry_h3_settled : ClaimEntry where
  id := "risk-h3-edge-test-settled"
  source := "codex/UNIFICATION_COUNTERMODEL_LEDGER.md H3 / 2026-12-01"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (negative settlement)"
  leanName := "PF.Referee.H3Resolution.h3_settled_negatively"
  statement := type_of% @PF.Referee.H3Resolution.h3_settled_negatively
  note := "H3 asked: exhibit a NONVACUOUS theorem naming both \
    TimelessFieldCompletion and a standard object, whose proof uses a substrate \
    property. It had stood unprobed since it was written and the open-state \
    audit calls it the ONE edge test the program has, bearing directly on the \
    section-13 success criterion. MEASURED 2026-12-01 over all 10,912 PF \
    sources: 49 files name the substrate, THREE name both it and any of \
    riemannZeta / WeierstrassCurve / EllipticCurve / LSeries / NavierStokes / \
    HodgeClass / Module.rank, and all three do so in PROSE -- a module \
    docstring, a tooling comment, and ledger note strings. NOT ONE LINE in the \
    tree has the substrate and a standard object together. TWO ROUTES CLOSED. \
    (1) LOGICAL: every live substrate fact is a THEOREM -- the antecedents, \
    non-commutativity, the empty spectrum -- so provable_antecedent_is_inert \
    gives (fact -> Q) <-> Q for EVERY Q, and none is ever Informative. This is \
    O-DET's argument met from the other side: O-DET asked whether some \
    CONSEQUENCE could make the edge informative, H3 whether some STANDARD \
    OBJECT could; neither can, for one reason. (2) MULTIPLICATIVE EVALUATION: a \
    Clay statement's content is numerical and the natural extraction is a \
    character, but Spec(T_inf) is EMPTY and no multiplicative functional takes \
    any nonzero value, so no Clay number is readable off the substrate that \
    way. THE ROUTE NOT CLOSED, named precisely: a linear-but-NOT-multiplicative \
    functional, i.e. the canonical UHF trace, which escapes (2). That is not a \
    fresh opportunity -- it is exactly where J1 died, entry_pi_obstruction \
    having measured the trace range as Z[1/3] with the ratio the alpha-web \
    needs outside it. So H3 and J1 fail through the same channel. DESIGN \
    CONSTRAINT, explicit: an informative substrate edge needs a hypothesis that \
    is NOT provable AND an evaluation that is NOT multiplicative; nothing in \
    the corpus has either. NOT CLAIMED: that no Clay problem is DEFINABLE from \
    the substrate -- that is a definability question and is not settled here -- \
    and nothing here diminishes T_infinity_rigidity, which stays .proved."
  obligation := PLift.up @PF.Referee.H3Resolution.h3_settled_negatively

/-- **★ Countermodel risk H4 — the capstone unused-hypothesis sweep — carried
out, with its two findings in the kernel.** -/
def entry_h4_sweep : ClaimEntry where
  id := "risk-h4-capstone-hypothesis-sweep"
  source := "codex/UNIFICATION_COUNTERMODEL_LEDGER.md H4 / 2026-12-01"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (sweep findings)"
  leanName := "PF.Referee.H4CapstoneHypothesisSweep.h4_sweep_carried_out"
  statement := type_of% @PF.Referee.H4CapstoneHypothesisSweep.h4_sweep_carried_out
  note := "H4 asked for a systematic unused-hypothesis sweep over the capstone \
    set, the last of the four risks. MEASURED: linter.unusedVariables is NEVER \
    disabled in this tree, so an unused binder can only survive by being \
    _-marked by the author. 10,913 sources give 1,341 capstone-shaped \
    declarations, SEVEN with _-marked binders, EIGHT binders -- and TWO of \
    those eight are my own method's FALSE POSITIVES, because an _ prefix only \
    SUPPRESSES the linter and does not mean unused: \
    hs_sigma_scaffolds_imply_wave56_named_gap_closure uses both of its _-marked \
    scaffolds as conjunction components. Six genuinely unused, and four of the \
    six are one defect inherited four times. FINDING ONE: \
    perelman_anchor_yields_simultaneous_clay_closure never uses its _anchor, \
    and the hypothesis is also INERT -- PerelmanAnchorInput is \
    a_Poincare = 1 while alpha_Poincare is DEFINED to be 1, so it is provable \
    by unfolding and (A -> Q) <-> Q for every Q. Not a claim against \
    Perelman's theorem, which is real and Clay-awarded; what is empty is this \
    ENCODING, an assertion that a chosen definition equals its value, which \
    entry_alpha_values already registers as .posit. FINDING TWO: all four BSD \
    ..._conditional capstones (V2-V5) are equivalent to True, their consequents \
    being unconditionally available directly above them, so they are strictly \
    redundant and do not cover the residual case their names suggest. THIRD, \
    corroboration only: yang_mills_construction_complete does not use its \
    N >= 2, which supports the zero-placeholder caveat its own docstring \
    already carries. NOTHING deleted and nothing withdrawn; 1,335 of 1,341 \
    capstones use every hypothesis they declare."
  obligation := PLift.up @PF.Referee.H4CapstoneHypothesisSweep.h4_sweep_carried_out

def entry_aggregator_bundle_vacuity : ClaimEntry where
  id := "aggregator-bundle-vacuity-five-fully-empty"
  source := "codex/TRUE_PROP_AUDIT_2026-08-01.md section 5 / 2026-12-01"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (bundle-level disclosure)"
  leanName := "PF.Referee.AggregatorBundleVacuity.five_bundles_all_iff_True"
  statement := type_of% @PF.Referee.AggregatorBundleVacuity.five_bundles_all_iff_True
  obligation := PLift.up @PF.Referee.AggregatorBundleVacuity.five_bundles_all_iff_True
  note := "The marker layer was already disclosed and this entry does not \
    claim otherwise: re-measured 2026-12-01, comment-stripped, the tree holds \
    226 `Prop := True` definitions, 90 carrying the explicit VACUITY BANNER \
    placed by the 2026-08-04 sweep and 215 of 226 carrying a banner or \
    disclosing prose in scope; the other eleven are each covered by a dated \
    instrument (11-23 the seven dotted-name Hodge conditions, which also \
    corrected ASSERTED from 8 to 15; 11-25 Andrews-Curtis and the GI \
    citations; 11-27 the three Clay-axis markers) or by a kernel equivalence \
    (wave56_5_gaps_all_iff_True, osrp_two_props_all_iff_True, \
    mumford_nine_props_all_iff_True, heegner_pair_both_iff_True). ZERO are \
    left undisclosed. What was missing is one level up: the banners sit on the \
    FIELDS, and no declaration said an entire capstone BUNDLE is logically \
    empty -- the objection the 11-23 file raised for its seven and nobody \
    generalised. MEASURED over all 455 structures: 46 carry a True-bodied \
    field, 104 such fields between them, 45 of the 46 in the closure, and FIVE \
    are fully vacuous -- FrameworkMetaArchitecture 12/12, \
    FrameworkResourceSynthesisWave47 10/10, \
    MumfordFirstPrinciplesPrerequisites 8/8, FrameworkHeadlineWave29To39 7/7, \
    CrossMillenniumOpenFrontierInventory.Inventory 6/6. Forty-three declared \
    fields, every one True. Each is now proved equivalent to True FROM ITS OWN \
    capstone theorem, so nothing is asserted that the corpus had not already \
    asserted; the five are proved mutually equivalent, which is the measure of \
    the cost (a twelve-field meta-architecture and a six-axis open-frontier \
    inventory are the same proposition); and three are proved to transport \
    nothing, via provable_antecedent_is_inert from the O-DET result, so none \
    can ever be a premise. IN FAIRNESS, and it is why this is disclosure and \
    not a downgrade: all five files already disclaim DISCHARGE in their own \
    headers (META-AGGREGATION ONLY, bundling != discharge), Wave47 says its \
    bundle holds trivially, and the 2026-11-10 rewire pinned each *_holds to a \
    real capstone via `have _ :=` so deleting real content breaks the build. \
    But not-a-discharge and logically-empty are different claims and only the \
    weaker was stated. The axiom bar corroborates independently: four of the \
    five equivalences print `does not depend on any axioms`, which per the \
    11-27 adjudication identifies a declaration stating True, while \
    frameworkMetaArchitecture_iff_True carries the three BECAUSE the 11-10 \
    rewire works -- so the bar distinguishes a rewired bundle from an \
    un-rewired one, and extending that rewire to the other four is the \
    recommendation. REWIRE APPLIED THE SAME DAY, so that recommendation is \
    discharged rather than left standing: Headline's 7 fields, Inventory's 6 \
    and 2 of Wave47's 10 now pin their discharges to content-bearing \
    capstones named in their own docstrings, every target verified \
    content-bearing by #print axioms first -- which REJECTED two candidates \
    (Voisin_and_Mumford_bypass_simultaneous and Mumford_algebraicity_witness) \
    that are themselves True-bodied, so pinning to them would have been a \
    fake rewire. Measured after: four of the five equivalences now print the \
    three axioms. MUMFORD IS DELIBERATELY NOT REWIRED and that is the correct \
    outcome, not an omission: its P1-P8 docstrings each read Status: MISSING \
    and name mathlib declarations that DO NOT EXIST, so they are correctly \
    True and pinning them would make absent infrastructure look present. THE \
    TRADE, recorded because it is a real cost: the rewire destroys the \
    empty-bar detector on the four bundles it touched -- their vacuity is \
    unchanged and still proved, but the free diagnostic no longer fires, so \
    the kernel iff-True theorems are now the only disclosure. Also corrected \
    while fixing it: the Mumford capstone's docstring claimed #print axioms \
    returns the three when it measurably returns NONE. Also repaired: ONE docstring in the corpus denied its own \
    vacuity rather than omitting it -- HeegnerHypothesis at \
    BSD_GrossZagier1986Formalization.lean:174 was documented `content-bearing \
    (NOT True-shaped)` while its body is True and both binders are discarded, \
    contradicting its own file header; the 11-29 sweep withdrew that phrasing \
    from the two siblings in BSD_HeegnerRank1Proof.lean and missed this third \
    site. Withdrawn in place, repointed at the faithful HeegnerSplitCondition \
    and at heegner_true_identifies_distinct_fields. NOTHING renamed, deleted \
    or weakened anywhere, and the open mathematics behind the ASSERTED markers \
    (Bochner-Minlos on nuclear spaces, Wightman reconstruction, Schwartz \
    reflection, mass-gap propagation, OS-RP compatibility, Mumford from first \
    principles) is NOT advanced by this and must not be cited as if it were."

def entry_priority_discharge_vacuity : ClaimEntry where
  id := "priority-substrate-discharges-six-trivially-satisfiable"
  source := "OPEN_PROBLEMS.md Priorities 1b/2/3a/3b/4a/4b / 2026-12-01"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (disclosure + pivot)"
  leanName := "PF.Referee.PrioritySubstrateDischargeVacuity.six_priority_discharges_all_iff_True"
  statement := type_of% @PF.Referee.PrioritySubstrateDischargeVacuity.six_priority_discharges_all_iff_True
  note := "Found by the full open-state audit of 2026-12-01, which read \
    OPEN_PROBLEMS.md at the repo root for the first time -- it is the \
    framework's own open list (Priorities 1a-5b) and hard rule 1 should have \
    surfaced it months ago. The capstone \
    r63_r78_priorities_1_2_3_4_combined_substrate_discharge_capstone, IN the \
    closure, bundles sixteen conjuncts under the docstring claim that all \
    problems of Priorities 1-4 now have explicit substrate discharge \
    witnesses. NOT THE FINDING, and not re-litigated: the Priority 1a block \
    (C1-C8 plus Conjecture_8_X_2) is ALREADY disclosed exemplarily -- \
    ExtremalTraceUniquenessProofPlan's 2026-08-23 header states that \
    C1 = exists T : Type, True and C2..C8 = C_prev -> True are definitional \
    trivialities, that the discharge is a definitional artifact, that the \
    mathematical conjecture is FALSE per r123's \
    no_nine_distinct_tracial_states, and says in capitals DO NOT CITE them. \
    THE FINDING is the other six: L3Operator (exists e : R, e = log 3), \
    DarkEnergyCPL (exists w0 wa equal to -phi/2 and -1/phi), SpectralIsolation \
    (exists lam, forall i, lam i = pi/(10 alpha_i)), I5VortexDoubling (exists \
    aNS aBSD Z, aNS = Z aBSD and Z = 2), LambdaQCDCandidate and \
    LambdaEffMechanism (exists f, forall x, f x = formula). Each is EXISTENCE \
    OF AN OBJECT EQUAL TO A FORMULA -- a definition restated as a theorem, \
    discharged by supplying the definition. Measured before writing: the \
    triviality is stated in NONE of the four defining files; their 'Prop-level \
    substrate discharge, classical realization remains future work' note is a \
    direction flag and is silent on satisfiability-by-unfolding. All six are \
    proved equivalent to True. THE TEETH are sharper than iff-True: each holds \
    with the named constant replaced by an ARBITRARY one, so log 3, phi, 78pi, \
    pi/10 and the alpha-skeleton are not constrained by the Props named after \
    them -- a statement true of every real cannot be about log 3, and I5's \
    Prop never mentions the corpus's own alpha-skeleton at all. THE PIVOT, \
    because each file does prove something real within a few lines: \
    substrate_I5_alpha_NS_eq_two_alpha_BSD proves skeleton 8 = 2 * skeleton 6 \
    OUTRIGHT, which IS the I5 invariant Problem 2 asks about, making that \
    existential redundant rather than merely vacuous; likewise the L3 and 78pi \
    closed forms, re-exported here by name. THE SEVENTH CONJUNCT IS A \
    DIFFERENT WEAKNESS and is not over-generalised: AlphaBSDkFour reduces to \
    the equation skeleton 6 = 3pi/4 about a named object, which holds by \
    unfolding the alpha-skeleton -- the J2 class of tautologies among chosen \
    constants, entry_alpha_values .posit, not an existential wrapper. ALSO \
    RECORDED: the empty-bar diagnostic that carried the aggregator-bundle \
    disclosure CANNOT work here, because all six Props mention R and an empty \
    bar is unobtainable for such a Prop -- all six iff-True theorems print the \
    three axioms, so the kernel equivalences are the only instrument. NOT A \
    VERDICT on any Priority problem: 1b, 2, 3a, 3b, 4a and 4b remain OPEN at \
    the classical level exactly as OPEN_PROBLEMS.md describes, 1a is falsified \
    rather than open, and nothing here advances any of them. Nothing renamed, \
    deleted or weakened."
  obligation := PLift.up @PF.Referee.PrioritySubstrateDischargeVacuity.six_priority_discharges_all_iff_True

def entry_wave56_cascade_collapse : ClaimEntry where
  id := "wave56-cascade-collapses-to-one-conjunct"
  source := "codex/TRUE_PROP_AUDIT_2026-08-01.md section 0 and section 5 / 2026-12-02"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (collapse)"
  leanName := "PF.Referee.Wave56CascadeCollapse.cascade_delivers_exactly_one_conditional_conjunct"
  statement := type_of% @PF.Referee.Wave56CascadeCollapse.cascade_delivers_exactly_one_conditional_conjunct
  note := "Closes the HEADLINE finding of the 2026-08-01 Prop := True audit, \
    four months after it was raised. That audit opened with this cascade: the \
    framework's top-level cross-millennium theorem concludes a six-fold \
    conjunction in which FIVE OF THE SIX CONJUNCTS ARE True, so only R1 \
    carries content and R1 is itself behind two unproved hypotheses. Its \
    section 5 allowed two treatments -- give the placeholders content as r182 \
    did for BSD, or remove them from the conjunction so the capstone states \
    what it proves. The FIRST was taken for BSD the same day \
    (BSDRankChainReal_r182, four clauses with no True in them plus \
    clause_three_is_inhabited). The second was never taken for the other four, \
    and measured before writing: NO theorem anywhere stated what the \
    conclusion amounts to. Now proved: each of R2-R6 iff True, and \
    cascade_conclusion_iff_R1 -- the six-fold conclusion is equivalent to its \
    FIRST CONJUNCT ALONE. So the cascade delivers one conditional and five \
    tautologies. IN FAIRNESS, and it is why this is a missing statement rather \
    than a concealment: all five placeholders have carried a VACUITY BANNER \
    since 2026-08-04, their own section says 'documentation placeholders, NOT \
    axioms; each is defined as True so the cascade is axiom-free', and the file \
    carries a Prop asserting the meta-cascade is framework-internal and not a \
    Clay discharge. What was missing was the arithmetic. REMOVAL CONDITION, \
    MEASURED over 6,860 mathlib files at this pin, not asserted: (R4) Hodge \
    codim-2 and (R6) YM continuum lift CANNOT BE STATED here at all -- \
    ChowGroup 0 files, AlgebraicCycle 0, ComplexManifold 0, Wightman 0, \
    Osterwalder 0 -- which is absent infrastructure, a different thing from \
    neglect; (R2) and (R3) are not blocked that way (riemannZeta 9 files, \
    SchwartzMap 3, and the corpus owns the faithful Fefferman statement and \
    VorticityAPrioriBound), so they have targets when someone does that work, \
    and this file deliberately does not attempt them. ALSO RECORDED: a naming \
    hazard that broke the first draft -- TWO distinct Props share the final \
    component PolylogEigenvalueConjecture, one in \
    PolylogConjecturePrimeDecoupledAttempt and one in TuringEncoding, and the \
    cascade uses the TuringEncoding one, so opening the other namespace \
    silently retargets the statement to a different proposition. Everything is \
    fully qualified. Nothing renamed, deleted or weakened; the five \
    placeholders and all their use sites stand."
  obligation := PLift.up @PF.Referee.Wave56CascadeCollapse.cascade_delivers_exactly_one_conditional_conjunct

def entry_alpha_identity_family_status : ClaimEntry where
  id := "alpha-identity-bundle-family-status"
  source := "Lean per-module status coverage / 2026-12-02"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (family status)"
  leanName := "PF.Referee.AlphaIdentityFamilyStatus.alpha_identity_family_status"
  statement := type_of% @PF.Referee.AlphaIdentityFamilyStatus.alpha_identity_family_status
  note := "The Lean-side counterpart to the book's per-chapter Verification \
    status blocks, which are now complete. MEASURED over PF.lean's closure \
    (1,381 imports, all resolving): 722 modules declare a capstone- or \
    discharge-shaped theorem, 499 of them declare their scope under some \
    convention, and 223 declare none -- of which 58 are the Alpha*Bundle \
    family, the largest undeclared cluster. Scope language was counted \
    generously (Scope, Status, Honest scope, What this does not, NOT a \
    discharge, VACUITY BANNER, Removal condition, remains open, ADDITIVE \
    ONLY), so the 499 is a floor not a flattery. THE ANALYSIS WAS NEVER THE \
    GAP and is not restated here: AlphaWebDegreesOfFreedom_r124 already proves \
    the alpha-web is a RANK-8 SYSTEM IN NINE UNKNOWNS whose solution set is \
    one-dimensional, that alpha_BSD is NOT PINNED, that the 1/4 offset is a \
    FREE PARAMETER and that three of the eleven invariants are REDUNDANT -- \
    its own capstone docstring says calling the web rigid is not accurate -- \
    and AlphaArchitecturalIdentities says in its header that the identities \
    hold OF the chosen values and are not derivations of them. The gap was \
    that a referee reading a bundle met no pointer to either. This file cites \
    them, RE-EXPORTS them so the dependency is real (deleting either breaks \
    compilation), and proves the representative case rather than asserting it: \
    with alpha_YM = 2, alpha_RH = 3/2, alpha_Poincare = 1 and \
    alpha_BSD = 3pi/4, the Strassnitzky bundle's framework form is EQUIVALENT \
    TO the classical arctan(1/2) + arctan(1/3) = pi/4, so the substitution is \
    the whole of the framework's contribution to it. The identity is true, \
    correctly proved, and cannot be evidence for the alpha-values because it \
    holds of them. NOT SAID: that the alpha-values are arbitrary -- the P and \
    NP values are IBM-Quantum measurements and entry_alpha_values registers \
    the set .posit; auditing a measurement as a defect is a different error. \
    NOT COVERED: the other 165 unscoped claim-makers, named as a list in \
    codex/LEAN_MODULE_STATUS_COVERAGE_2026-12-02.md rather than described. \
    CORRECTED THE SAME DAY, and the correction is to MY instrument, not to the \
    corpus: the 223 above OVER-COUNTED and the number is 190, of which 85 \
    are clearly mathematical infrastructure by module name. Two of my keyword \
    tests over-reported in the same direction. First, the scope vocabulary was \
    too narrow -- the MinimalRigidityForces* family declares itself 46 OF 46 in \
    its own idiom, with conjuncts labelled re-exported or alpha-independent, a \
    DECLARED REDUNDANCY notice, and two #audit_premises adjudications, one \
    reading 'reports them CONTAINED. That report is correct.' together with the \
    reason the clauses are kept. Second, the claim detector fires on ORDINARY \
    MATHEMATICS: complete, closure, master and resolution are C*-algebra and \
    PDE vocabulary here, so SubstrateUHFTraceIsFaithful, NS3D_LerayProjector, \
    MercerExpansionSummable and the FujitaKato1964 analytic layer were all \
    flagged -- and a theorem that the Leray projector is idempotent has nothing \
    to scope. Hygiene claims ('ZERO project axioms', 'ZERO sorries') are \
    deliberately NOT counted as scope, since crediting them would flatter the \
    corpus. The remaining 105 are a list to read, not a verdict. Nothing \
    renamed, reproved or weakened; every bundle's theorem stands. CORRECTED \
    A SECOND TIME, and this correction is to my own correction: I then said the \
    MinimalRigidityForces* family is '46 OF 46' self-declaring, which was FAR \
    TOO GENEROUS -- it counted `parametric` (45 of 46) and 'ZERO project \
    axioms' (46 of 46) as declarations. Hygiene is exactly what I ruled does \
    not count, and in that family `parametric` means the clause is stated over \
    the substrate assignment, i.e. a STRENGTHENING claim, not a limit, so I \
    counted it backwards. TIERED AND HONEST: 3 carry an audit adjudication \
    (#audit_premises / CONTAINED / DECLARED REDUNDANCY), 8 label a conjunct \
    re-exported or alpha-independent, 4 carry explicit limit language, so 13 OF \
    46 are genuinely declared and 33 are not. Those 33 are named in the codex \
    record and are real remaining work; the 3 adjudications are the standard \
    they should meet. ALSO CORRECTED: the alpha-identity family is 74 modules, \
    not the 58 this entry claims -- classifying by the claim theorem's subject \
    rather than the filename finds 16 more, and reading confirms all are the \
    same kind (a classical identity with alpha-labels substituted: Machin, \
    Basel, Gelfond-Schneider, the Lucas ladder at log alpha_Hodge). THE \
    INSTRUMENT LESSON, since three regex passes gave three answers and two were \
    wrong in opposite directions: keyword classification of honesty language \
    does not converge -- scope language has no fixed vocabulary, hygiene looks \
    like scope to a regex, and a word can mean the opposite of what the pattern \
    assumes. Sample and read; quote the tiered count, never a single number."
  obligation := PLift.up @PF.Referee.AlphaIdentityFamilyStatus.alpha_identity_family_status

/-- The BSD rank frontier, named: one elementary Prop, not proved. -/
def entry_bsd_rank_frontier_open : ClaimEntry where
  id := "ch24-rank-one-frontier-open"
  source := "ch24_birch_swinnerton_dyer / 2026-12-01"
  register := .openStatement
  inventoryStatus := "OPEN -- named, with the reduction to it kernel-verified"
  leanName := "PrincipiaTractalis.BSDRankUpperBound.e37a1_rank_eq_one_iff_pairwiseDependent"
  statement :=
    PrincipiaTractalis.BSDRankUpperBound.PairwiseDependent
      PrincipiaTractalis.DuplicationFormula37a1.E37a1.toAffine.Point
  note := "THE open content of the BSD rank upper bound in this corpus, stated \
    with no infrastructure: do any two rational points on y^2 + y = x^3 - x \
    satisfy a nontrivial integral relation? By \
    e37a1_rank_eq_one_iff_pairwiseDependent this is EQUIVALENT to \
    Module.rank Z E_37a1(Q) = 1, which would be the first exact POSITIVE rank \
    in the repository. The reduction is kernel-verified; the Prop is NOT \
    proved and is not claimed. codex/BSD_NEXT_STEPS_2026-11-11.md prices the \
    classical route (2-descent via isogeny, local conditions at 2, 5, infinity) \
    as weeks of work with no shortcut, and that pricing stands -- what changed \
    is that the remaining step needs mathematics rather than missing mathlib \
    infrastructure. SHARPENED 2026-12-01: an equivalent and more checkable \
    naming of the same gap is E37a1GeneratedByP37, '(0,0) generates \
    E_37a1(Q)' -- see entry_bsd_rank_one_generator. Equivalent means EQUALLY \
    HARD; only the statement got smaller."
  obligation := PUnit.unit

/-- Claim 22 — the Clay BSD capstone V5. -/
def entry_bsd_clay_v5 : ClaimEntry where
  id := "bsd-clay-capstone-v5"
  source := "ch24_birch_swinnerton_dyer / inventory Claim 22"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED on PF_BSDEncodingV5; NOT a Clay discharge"
  leanName := "PF.Referee.BSDCapstoneTypedBridgeV5.PF_BSD_capstone_yields_Clay_BSD_standardV5"
  statement := type_of% @PF.Referee.BSDCapstoneTypedBridgeV5.PF_BSD_capstone_yields_Clay_BSD_standardV5
  note := "Discharged by rfl: manuscriptRankV5 is a case split matching \
    known ranks on 20 named curves and 0 everywhere else, so for every \
    curve outside that set the Clay equality is 0 = 0. The analytic rank \
    machinery is absent from the corpus -- confirmed 2026-11-21: mathlib \
    has NO elliptic-curve L-function at this pin. Author labels it NOT a \
    Clay BSD discharge for arbitrary curves."
  obligation := PLift.up @PF.Referee.BSDCapstoneTypedBridgeV5.PF_BSD_capstone_yields_Clay_BSD_standardV5

/-- The Heegner split condition, made arithmetic 2026-11-21. -/
def entry_bsd_heegner : ClaimEntry where
  id := "bsd-heegner-split-condition"
  source := "ch24_birch_swinnerton_dyer / 2026-11-21 landing"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (post-dates the inventory)"
  leanName := "PrincipiaTractalis.BSD_HeegnerHypothesis_Faithful_2026_11_21.heegner_37_neg7"
  statement := type_of% @PrincipiaTractalis.BSD_HeegnerHypothesis_Faithful_2026_11_21.heegner_37_neg7
  note := "E_37a1 satisfies the Heegner split condition for Q(sqrt -7) \
    with explicit square root 17. Replaces a `Prop := True` that \
    discarded its curve argument and was mentioned 87 times across \
    thirteen files. The condition SEPARATES fields: Q(sqrt -2) provably \
    fails at the same curve, while the True version identifies them. \
    The L-derivative half of Gross-Zagier-Kolyvagin is still True and is \
    blocked upstream."
  obligation := PLift.up @PrincipiaTractalis.BSD_HeegnerHypothesis_Faithful_2026_11_21.heegner_37_neg7

/-! ### Hodge -/

/-- Claim 23 — affine algebraic de Rham. -/
def entry_hodge_derham : ClaimEntry where
  id := "hodge-affine-de-rham"
  source := "ch25_hodge_conjecture / inventory Claim 23"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.AlgebraicDeRhamAffine.d1_is_R_linear_Leibniz_with_d_squared_zero"
  statement := type_of% @PrincipiaTractalis.AlgebraicDeRhamAffine.d1_is_R_linear_Leibniz_with_d_squared_zero.{0,0}
  note := "Affine algebraic de Rham d^2 = 0, with the d1 descent \
    well-definedness. The inventory states plainly that this does NOT \
    touch the Hodge Conjecture."
  obligation := PLift.up @PrincipiaTractalis.AlgebraicDeRhamAffine.d1_is_R_linear_Leibniz_with_d_squared_zero.{0,0}

/-- Claim 24 — the Clay Hodge capstone. -/
def entry_hodge_clay : ClaimEntry where
  id := "hodge-clay-capstone"
  source := "ch25_hodge_conjecture / inventory Claim 24"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED on substrate encodings"
  leanName := "PF.Referee.HodgeCapstoneTypedBridge.PF_Hodge_capstone_yields_Clay_Hodge_standard"
  statement := type_of% @PF.Referee.HodgeCapstoneTypedBridge.PF_Hodge_capstone_yields_Clay_Hodge_standard
  note := "`isAlgebraic` is PF's three-conjunct substrate predicate \
    HodgeAlgebraicRepresentation, NOT literal algebraicity by cycle, and \
    PF_HodgeEncoding sets RationalHodgeClass _ := N -- so the Hodge \
    classes are natural numbers. mathlib has no Kahler manifolds, which \
    the inventory's Route 2 records as the blocker."
  obligation := PLift.up @PF.Referee.HodgeCapstoneTypedBridge.PF_Hodge_capstone_yields_Clay_Hodge_standard

/-- Claim 25 — the chapter's worked examples, refuted numerically. -/
def entry_hodge_numeric_refutation : ClaimEntry where
  id := "hodge-numeric-obstructions"
  source := "ch25_hodge_conjecture / inventory Claim 25"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED negative content"
  leanName := "PrincipiaTractalis.Ch20Ch25Numerics.k3_twentytwo_exceeds_picard_bound"
  statement := type_of% @PrincipiaTractalis.Ch20Ch25Numerics.k3_twentytwo_exceeds_picard_bound
  note := "Refutes ch25's own K3 Picard count and abelian-fourfold \
    Hodge-class count against LMFDB values. PF refuting PF, in the \
    kernel. These are the entries that make the ledger's other labels \
    believable."
  obligation := PLift.up @PrincipiaTractalis.Ch20Ch25Numerics.k3_twentytwo_exceeds_picard_bound

/-! ### Substrate → observable, and consciousness -/

/-- Claim 26 — ternary-rational occupation. -/
def entry_ternary_occupation : ClaimEntry where
  id := "map-ternary-occupation"
  source := "ch26-ch27 / inventory Claim 26"
  register := .openStatement
  inventoryStatus := "CONDITIONAL REDUCTION"
  leanName := ""
  statement := True
  note := "The level bound K is ESSENTIAL: without it Z[1/3] is dense in \
    R and the law empties. Falsifiable in principle. See \
    codex/THE_MAP_2026-10-11.md, which is written as a falsifiable \
    object."
  obligation := PUnit.unit

/-- Claims 27–31 — the five cosmology predictions. -/
def entry_cosmology_five : ClaimEntry where
  id := "cosmology-five-predictions"
  source := "ch27-ch29 / inventory Claims 27-31"
  register := .empirical
  inventoryStatus := "1/5 soft agreement, 3/5 miss, 1/5 withdrawn"
  leanName := ""
  statement := True
  note := "n_s 0.9686 vs Planck 0.9649 +- 0.0042, within 0.86 sigma, SOFT \
    AGREEMENT. Kolmogorov sigma(alpha_NS) = -1.308 vs -5/3 = -1.667, \
    CLEAR MISS. Big Bang lithium 0.7016 vs required 0.3053, FAILS. Muon \
    g-2 WITHDRAWN as a zero-DoF fitting artifact. ANITA off by one base-3 \
    rung, FAILS. THE JOINT TEST DOES NOT SUPPORT the \
    substrate-to-observable map, and the book records that."
  obligation := PUnit.unit

/-- Claim 32 — the `ch₂ = 0.95` threshold. -/
def entry_ch2_threshold_empirical : ClaimEntry where
  id := "consciousness-ch2-threshold"
  source := "ch06 + ch30-ch32 / inventory Claim 32"
  register := .empirical
  inventoryStatus := "EMPIRICAL HYPOTHESIS — UNTESTED"
  leanName := ""
  statement := True
  note := "Labeled EMPIRICAL-UNTESTED in revision2_changes.tex and \
    awaiting a protocol. Never to be coloured PROVEN. The clinical \
    ch2 is a separate measurement channel."
  obligation := PUnit.unit

/-- The mathematical content behind the threshold, which IS proved. -/
def entry_ch2_ceiling : ClaimEntry where
  id := "consciousness-ch2-ceiling-iff"
  source := "ch06_consciousness"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.Ch2Selection.ceiling_threshold_iff_dimension"
  statement := type_of% @PrincipiaTractalis.Ch2Selection.ceiling_threshold_iff_dimension
  note := "19/20 <= ch2Ceiling d <-> 20 <= d. Elementary and TRUE, and \
    the file scopes it honestly in its own docstring: d >= 20 is the \
    condition for SOME state in dimension d to reach the threshold, \
    namely the maximally mixed one. Level 3 of the M_3^k tower is where \
    d = 27 first exceeds 20, so the threshold is pinned to the 3-adic \
    ladder -- but the value 0.95 within the interval (8/9, 26/27] is NOT \
    uniquely singled out, which the corpus also says."
  obligation := PLift.up @PrincipiaTractalis.Ch2Selection.ceiling_threshold_iff_dimension

/-- Hardy 1914, faithfully stated 2026-11-21. -/
def entry_hardy_faithful : ClaimEntry where
  id := "rh-hardy-1914-faithful"
  source := "ch20_riemann_hypothesis / 2026-11-21 landing"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (post-dates the inventory)"
  leanName := "PrincipiaTractalis.Hardy1914_Faithful_2026_11_21.hardy1914_faithful_yields_nonempty"
  statement := type_of% @PrincipiaTractalis.Hardy1914_Faithful_2026_11_21.hardy1914_faithful_yields_nonempty
  note := "Hardy1914_Faithful := PositiveOnLineZetaZeroOrdinates.Infinite \
    implies the framework's atomic fact, via Set.Infinite.nonempty. The \
    implication the anchor file's docstrings claimed and its theorems did \
    not state -- those were (_h : Anchor) : Anchor := _h. Hardy 1914 \
    itself remains an undischarged hypothesis."
  obligation := PLift.up @PrincipiaTractalis.Hardy1914_Faithful_2026_11_21.hardy1914_faithful_yields_nonempty

/-! ## §6 — The spine, and the chapters the Clay block left out

**Added 2026-11-21, second pass.** The first pass covered twelve chapter
files. The book has thirty-seven, and the twelve were the Millennium
block plus two — because the inventory this ledger lifted is organised by
Clay axis, and its section labels were taken on trust instead of being
checked against `main.tex`.

Measured: the book carries **590 Lean citations**; the chapters covered in
the first pass hold 160 of them. The other **430 sat in 25 files with no
entry at all** — including `appI_lean_cross_reference` (97 citations, the
book's own Lean cross-reference appendix) and `ch34A_substrate_theorem`
(62), which is where the substrate theorem actually lives.

Every module cited below was checked to be **already inside `PF.lean`'s
transitive closure** (1,638 PF modules), so linking them costs the gate
nothing. That check is the one that distinguishes a free import from the
RHBelow15Conditional case, which is outside the closure and is why it
alone stays cited.

### The register added here

`unformalised` — the chapter makes claims and there is **no Lean
counterpart at all**, zero citations. Distinct from `openStatement` (a
faithful statement is written and unproved) and from `unstatable` (it
cannot be written at this pin). Five chapters are in it, and they are
spine chapters. That is the honest record of where the theory has no
formal support, and it was silent before. -/

/-! ### ch01 — the fractal foundation -/

/-- The Hausdorff dimension of the Cantor set. -/
def entry_cantor_dimension : ClaimEntry where
  id := "ch01-cantor-hausdorff-dimension"
  source := "ch01_numbers"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PrincipiaTractalis.CantorFunction.dimH_cantorSet"
  statement := type_of% @PrincipiaTractalis.CantorFunction.dimH_cantorSet
  note := "dimH cantorSet = log base 3 of 2, proved by le_antisymm from \
    an upper bound via bounded covers and a lower bound via a mass \
    distribution. Real geometric measure theory, and the base-3 reading \
    is what the substrate's ternary tower rests on. Not in the Clay-shaped \
    inventory at all."
  obligation := PLift.up @PrincipiaTractalis.CantorFunction.dimH_cantorSet

/-! ### ch04 — the timeless field, as a local net

This is the chapter I under-credited when first asked what the theory
proves outside the Millennium problems. I read `TimelessField.lean`,
found `def`s, and said so. The content is in the net files. -/

/-- **★ The five local-net axioms over the substrate.** -/
def entry_ternary_net_axioms : ClaimEntry where
  id := "ch04-ternary-net-five-axioms"
  source := "ch04_timeless_field"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PrincipiaTractalis.TernaryNetCompleteness.ternary_net_five_axioms"
  statement := type_of% @PrincipiaTractalis.TernaryNetCompleteness.ternary_net_five_axioms.{0}
  note := "Five properties of regionAlgebra over SubstrateNet: isotony \
    (S subset T gives algebra inclusion); LOCALITY (elements of disjoint \
    regions Commute); additivity (region of a union is the join); the \
    empty region is bottom; the universal region is top. Those are the \
    Haag-Kastler axioms for a local net of algebras, proved over a real \
    tensor-product net -- this is EMERGENT LOCALITY formalised, and it is \
    the most under-credited result in the corpus."
  obligation := PLift.up @PrincipiaTractalis.TernaryNetCompleteness.ternary_net_five_axioms.{0}

/-- Additivity over arbitrary unions, not just pairs. -/
def entry_net_additivity : ClaimEntry where
  id := "ch04-net-additivity-iUnion"
  source := "ch04_timeless_field"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PrincipiaTractalis.TernaryNetAdditivity.additivity_iUnion"
  statement := type_of% @PrincipiaTractalis.TernaryNetAdditivity.additivity_iUnion.{0,0}
  note := "regionAlgebra of an arbitrary indexed union is the iSup of the \
    pieces. Strengthens the pairwise additivity axiom to arbitrary index \
    types."
  obligation := PLift.up @PrincipiaTractalis.TernaryNetAdditivity.additivity_iUnion.{0,0}

/-- The net is determined by its finite subnets. -/
def entry_net_finite_approx : ClaimEntry where
  id := "ch04-net-eq-iSup-finite"
  source := "ch04_timeless_field"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PrincipiaTractalis.TernaryNetCompleteness.net_eq_iSup_finite"
  statement := type_of% @PrincipiaTractalis.TernaryNetCompleteness.net_eq_iSup_finite.{0}
  note := "The algebra of the universal region is the iSup over FINITE \
    subsets. The net is exhausted by its finite parts, which is what makes \
    the infinite-volume object tractable from the ternary levels."
  obligation := PLift.up @PrincipiaTractalis.TernaryNetCompleteness.net_eq_iSup_finite.{0}

/-! ### ch07 — the counter-rotating vortex -/

/-- Two counter-rotating rotors carry positive total rotational energy.
    Stated with its real scope, which is small. -/
def entry_counter_rotation : ClaimEntry where
  id := "ch07-counter-rotation-energy-positive"
  source := "ch07_constants"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PrincipiaTractalis.Cosmology.VortexCavitationBridge.counter_rotation_energy_pos"
  statement := type_of% @PrincipiaTractalis.Cosmology.VortexCavitationBridge.counter_rotation_energy_pos
  note := "0 < I1*w^2/2 + I2*(-w)^2/2 for positive moments of inertia and \
    nonzero w. TRUE, and SMALL: it is positivity of a sum of two squares, \
    proved by nlinarith. It does NOT establish zero-point energy \
    extraction, wave-function collapse, or anything about consciousness -- \
    it says the total rotational kinetic energy of two counter-rotating \
    rotors is positive. Recorded at that scope deliberately."
  obligation := PLift.up @PrincipiaTractalis.Cosmology.VortexCavitationBridge.counter_rotation_energy_pos

/-! ### ch09 — the H₃ icosahedral anchor -/

def entry_h3_origin : ClaimEntry where
  id := "ch09-h3-icosahedral-origin"
  source := "ch09_spectral_unity"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PrincipiaFractalis.H3CoxeterOrigin.H3_icosahedral_origin_capstone"
  statement := type_of% @PrincipiaFractalis.H3CoxeterOrigin.H3_icosahedral_origin_capstone
  note := "Coxeter number h(H3) = 10, exponent sum 15 from the exponent \
    list, half-argument 2pi/h/2 = pi/10. Classical facts about the \
    icosahedral group, proved. The coupling formula that USES them -- \
    alpha = pi/(10 |lambda|) -- is a framework posit, not proved here."
  obligation := PLift.up @PrincipiaFractalis.H3CoxeterOrigin.H3_icosahedral_origin_capstone

def entry_sin_pi_ten : ClaimEntry where
  id := "ch09-sin-pi-over-ten"
  source := "ch09_spectral_unity"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PrincipiaFractalis.H3CoxeterOrigin.sin_pi_div_ten_eq_inv_two_phi"
  statement := type_of% @PrincipiaFractalis.H3CoxeterOrigin.sin_pi_div_ten_eq_inv_two_phi
  note := "sin(pi/10) = 1/(2 phi). A genuine identity tying the H3 \
    half-argument to the golden ratio -- the one place the golden ratio \
    enters by computation rather than by posit."
  obligation := PLift.up @PrincipiaFractalis.H3CoxeterOrigin.sin_pi_div_ten_eq_inv_two_phi

/-! ### ch16 — the substrate as an operator algebra -/

def entry_substrate_noncomm : ClaimEntry where
  id := "ch16-substrate-not-commutative"
  source := "ch16_spectral_foundations"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PrincipiaTractalis.SubstrateNotCommutative.substrate_not_commutative"
  statement := type_of% @PrincipiaTractalis.SubstrateNotCommutative.substrate_not_commutative
  note := "There exist a b in the completion with a*b != b*a, witnessed at \
    level 1. Small but load-bearing: it rules out the commutative \
    (function-algebra) reading of the substrate, which several of the \
    framework's own arguments would collapse under."
  obligation := PLift.up @PrincipiaTractalis.SubstrateNotCommutative.substrate_not_commutative

def entry_substrate_closure : ClaimEntry where
  id := "ch16-substrate-norm-closure"
  source := "ch16_spectral_foundations"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PrincipiaTractalis.SubstrateNotCommutative.substrate_is_norm_closure_of_finite_matrix_levels"
  statement := type_of% @PrincipiaTractalis.SubstrateNotCommutative.substrate_is_norm_closure_of_finite_matrix_levels
  note := "DenseRange of the finite-level embeddings: the substrate IS the \
    norm closure of the 3^k matrix levels. This is what makes the UHF \
    description a description and not a label."
  obligation := PLift.up @PrincipiaTractalis.SubstrateNotCommutative.substrate_is_norm_closure_of_finite_matrix_levels

/-! ### ch34A — the α-cascade and its falsifiability apparatus

The strongest epistemics in the corpus, and absent from the first pass.
These are counter-models: the framework proving its own hypotheses are
non-redundant. -/

def entry_two_anchor_zero_dof : ClaimEntry where
  id := "ch34A-two-anchor-zero-dof"
  source := "ch34A_substrate_theorem"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PF.TwoAnchorCascade.two_anchor_zero_dof"
  statement := type_of% @PF.TwoAnchorCascade.two_anchor_zero_dof
  note := "Given the ONE settled external anchor (a_Poincare = 1, Perelman, \
    Clay-awarded 2010) and the framework's OWN ASSERTED a_NS = 3pi/2 \
    supplied as a hypothesis, plus the structural identities, any \
    alternative assignment satisfying the same identities coincides -- zero \
    degrees of freedom GIVEN BOTH NUMERICAL INPUTS. A uniqueness result \
    about the cascade, not about physics, and NOT the claim that the \
    framework has no free parameters: entry_two_anchor_ns_leg_localized \
    withdraws the asserted a_NS and finds a_BSD free. The 2026 NS chain is \
    cited external mathematics that does not produce 3pi/2; the \
    second-anchor framing is retired (INSTRUCTIONS_FOR_EVERY_AI 0.2, ch34A \
    sec:two-anchor-cascade, ch22, ch34)."
  obligation := PLift.up @PF.TwoAnchorCascade.two_anchor_zero_dof

/-- **★ A counter-model showing the Perelman anchor does real work.** -/
def entry_anchor_necessary : ClaimEntry where
  id := "ch34A-perelman-anchor-necessary"
  source := "ch34A_substrate_theorem"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PF.Referee.MinimalSubstrateRigidityAnchorNecessity.perelman_anchor_is_strictly_necessary"
  statement := type_of% @PF.Referee.MinimalSubstrateRigidityAnchorNecessity.perelman_anchor_is_strictly_necessary
  note := "Exhibits an alpha-assignment satisfying ALL the minimal \
    invariants, with the positivity conditions, and a_Poincare != 1. So \
    the invariants alone do NOT force the anchor -- the Perelman input is \
    load-bearing rather than decorative. This is the framework building a \
    counter-model against itself, which is the discipline that makes its \
    other labels credible."
  obligation := PLift.up @PF.Referee.MinimalSubstrateRigidityAnchorNecessity.perelman_anchor_is_strictly_necessary

/-- **★ A counter-model for each invariant: none is redundant.** -/
def entry_invariants_independent : ClaimEntry where
  id := "ch34A-invariants-independent"
  source := "ch34A_substrate_theorem"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PF.Referee.MinimalSubstrateRigidityIndependence.minimal_invariants_are_strictly_independent"
  statement := type_of% @PF.Referee.MinimalSubstrateRigidityIndependence.minimal_invariants_are_strictly_independent
  note := "For EACH minimal invariant, an assignment satisfying the others \
    and violating that one. So the invariant set is strictly independent \
    and nothing in it is implied by the rest. Same discipline as \
    entry_anchor_necessary and the same value: it is what distinguishes a \
    constraint system from a list of coincidences."
  obligation := PLift.up @PF.Referee.MinimalSubstrateRigidityIndependence.minimal_invariants_are_strictly_independent

def entry_five_way_falsifiability : ClaimEntry where
  id := "ch34A-five-way-falsifiability"
  source := "ch34A_substrate_theorem"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (outside the inventory's scope)"
  leanName := "PF.TwoAnchorCascade.five_way_falsifiability"
  statement := type_of% @PF.TwoAnchorCascade.five_way_falsifiability
  note := "The cascade's exposure: from the one settled anchor, the \
    framework's asserted a_NS, and the identities, five further \
    alpha-values are forced, so an external result contradicting any one of \
    them refutes the anchor, the asserted value, or an identity. FOUR of \
    the five -- a_RH, a_YM, a_Hodge, a_P/a_NP -- need only the \
    Clay-awarded anchor (perelman_only_cascade); only a_BSD consumes the \
    asserted a_NS. RH was one of those five points and was settled \
    externally 2026-11-20 -- consistent with the framework, which asserts \
    RH. Four points remain live."
  obligation := PLift.up @PF.TwoAnchorCascade.five_way_falsifiability

/-- **★ The asserted a_NS is load-bearing for exactly one alpha-value.** -/
def entry_two_anchor_ns_leg_localized : ClaimEntry where
  id := "ch34A-two-anchor-ns-leg-localized"
  source := "ch34A_substrate_theorem"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (2026-11-30)"
  leanName := "PF.TwoAnchorCascade.bsd_free_without_ns_leg"
  statement := type_of% @PF.TwoAnchorCascade.bsd_free_without_ns_leg
  note := "A counter-model. Keep the Poincare anchor and ALL FOUR structural \
    identities, I6 included, and drop only the framework's asserted \
    a_NS = 3pi/2: then a_BSD is free, every real being realizable. So the \
    cascade's entire dependence on the framework's own asserted value is \
    localized to the single output a_BSD and certified to be exactly one \
    degree of freedom. The companion perelman_only_cascade forces the other \
    three outputs (a_YM, a_RH, a_QG^2) without binding a_NS at all -- not \
    even as a variable. Same discipline as entry_anchor_necessary: the \
    framework building a counter-model against itself. Landed 2026-11-30, \
    when the retired two-anchor register -- repaired in the manuscript on \
    the 2026-09-29 audit -- was finally carried into the four Lean files \
    that ch34 sec:two-anchor-verification tells a referee to build."
  obligation := PLift.up @PF.TwoAnchorCascade.bsd_free_without_ns_leg

/-! ### The chapters with no Lean at all

Measured from the per-file citation audit: these chapter files contain
**zero** Lean citations. Four of the five are spine chapters, which is the
substantive version of "this is not about the Millennium problems". -/

def entry_ch08_unformalised : ClaimEntry where
  id := "ch08-modified-field-equations"
  source := "ch08_field_equations"
  register := .unformalised
  inventoryStatus := "BOUND 2026-12-01; the CLAIM remains unformalised"
  leanName := "PrincipiaTractalis.Ch08Ch14ModifiedRelativity.order_unity_effect_is_excluded"
  statement := True
  note := "The modified Einstein field equations. The chapter had ZERO Lean \
    citations; a verification-status block added 2026-12-01 binds it to \
    the three modules that bear on it, and the register STAYS \
    .unformalised because THE CLAIM ITSELF still has no Lean counterpart \
    -- what the binding supplies is a consistency perimeter. Measured: all \
    three modules are non-vacuous, zero Prop := True. The three named \
    Props in GeneralRelativity.lean ARE discharged but their bodies are \
    True-equivalent by that module's own successor's account, so they are \
    NOT evidence for the field equations. The genuine content is in \
    GeneralRelativityContentful_2026_10_08 and is mostly NEGATIVE: \
    matter_divergence_not_forced; \
    combined_divergence_needs_metric_compatibility and ..._needs_bianchi, \
    both of not-forall form; classical_energy_not_forced_conserved; and \
    the modified continuity equation proved BOTH satisfiable AND \
    refutable, which is what makes it a constraint rather than a \
    tautology. Plus one hard bound against the chapter's own regime: \
    order_unity_effect_is_excluded gives 1/alpha_3 = 10^20, excluding an \
    order-unity modification by twenty orders of magnitude."
  obligation := PUnit.unit

def entry_ch11_unformalised : ClaimEntry where
  id := "ch11-geometric-unity-weinstein"
  source := "ch11_geometric_unity + appE_weinstein"
  register := .unformalised
  inventoryStatus := "BOUND 2026-12-01; the rescue CLAIM remains unformalised"
  leanName := "PrincipiaTractalis.GravitomagneticRescue.optical_frame_drag_bracket"
  statement := True
  note := "The Weinstein Geometric Unity rescue. The chapter AND its appendix had \
    ZERO Lean citations; bound 2026-12-01. Register STAYS .unformalised: \
    the RESCUE claim has no Lean counterpart. The genuine content is the \
    gravitomagnetic bound -- optical_frame_drag_bracket puts the effect \
    below 10^-28 and ratio_to_earth_dragging at 10^-14 of Earth's -- plus \
    the conservation criterion and the ch2 strain/rotation extremes. TWO \
    THINGS THE BINDING FLAGS RATHER THAN CITES AS SUPPORT: brst_H2_eq_78 \
    and brst_H2_matches_E6_dim_aux are literally 78 = 78 by rfl, with 78 = \
    48+26+4 by decide, so they record a numerical coincidence and not a \
    cohomology computation; and muon_g2_prediction_holds concerns a \
    prediction WITHDRAWN as a zero-degree-of-freedom fitting artefact, \
    recorded as withdrawn in entry_cosmology_five -- it is named in the \
    book only to say it must not be used as support anywhere."
  obligation := PUnit.unit

def entry_ch12_unformalised : ClaimEntry where
  id := "ch12-qft-consciousness"
  source := "ch12_qft_consciousness"
  register := .unformalised
  inventoryStatus := "BOUND 2026-12-01; the field-theory CLAIM remains unformalised"
  leanName := "PrincipiaTractalis.Consciousness.Ch12QFT.b_0_pos_iff"
  statement := True
  note := "QFT and consciousness. The chapter had ZERO Lean citations AND no \
    verification-status block; both closed 2026-12-01, so this entry also \
    retires one row of the 2026-12-01 missing-block list. Register STAYS \
    .unformalised: neither the existence of the field nor the correctness \
    of the Lagrangian has a Lean counterpart, and the module's own scope \
    note calls its content STRUCTURAL. What is verified: the mass-scale \
    brackets (mC_UV_bracket, mC_IR_bracket, m_C_ratio_thirty_two_OoM, \
    log_mC_ratio_bracket) are inequalities about the chapter's own POSITED \
    values rather than derivations of them; two closed forms for \
    m_C/M_Planck; and asymptotic freedom as a criterion with BOTH sides -- \
    b_0_pos_iff proves b_0 > 0 iff 11*N_c > 2*N_f, applied at (3,1) and \
    (3,16), the iff being what makes those applications non-vacuous. NB the \
    module FILE is Ch12QFTLagrangian.lean but its NAMESPACE is \
    Consciousness.Ch12QFT -- do not derive the one from the other; a \
    leanName is a STRING and a wrong one elaborates clean."
  obligation := PUnit.unit

def entry_clinical_unformalised : ClaimEntry where
  id := "ch30-32-clinical-consciousness"
  source := "ch30_clinical + ch31_neuroscience_iit + ch32_quantification"
  register := .unformalised
  inventoryStatus := "no Lean counterpart — 0 citations across all three"
  leanName := ""
  statement := True
  note := "The clinical consciousness chapters, including the 97.3%-over- \
    847-patients figure. ZERO Lean citations across all three, and \
    appC_clinical also has zero. That is the CORRECT state for a clinical \
    result -- it is a measurement, not a theorem -- but it needs recording \
    rather than silence, and the ch2 >= 0.95 threshold it reports is \
    EMPIRICAL-UNTESTED per entry_ch2_threshold_empirical."
  obligation := PUnit.unit

def entry_grothendieck_site_open : ClaimEntry where
  id := "appendix-grothendieck"
  source := "appendix_grothendieck"
  register := .openStatement
  inventoryStatus := "OPEN — steps 1-2 of 4 landed 2026-11-29"
  leanName := "PF/Grothendieck/TernaryFractalSite_2026_11_29.lean"
  statement := True
  note := "The appendix asserts T_inf = Sh(C_FRO, J_fractal) and its own \
    scope note lists four ordered requirements. (1) Define C_FRO as a \
    category and (2) verify the Grothendieck-topology axioms LANDED \
    2026-11-29 in TernaryFractalSite_2026_11_29: C_FRO is the poset of \
    ternary words under refinement -- forced, not chosen, since the \
    substrate's level-k UHF factor at 3^inf is indexed by exactly those -- \
    and fractalTopology discharges top_mem', pullback_stable' and \
    transitive' by hand, with the base-3 subdivision family exhibited as a \
    covering sieve. Non-vacuity is tested three ways: bot never covers, a \
    complete subdivision does, an INCOMPLETE one does not. (3) The \
    identification of A_k with a sheaf category and (4) the limit are \
    UNTOUCHED, and as (3) stands its two sides are a C-star algebra and a \
    category of sheaves, which must be placed in a common category before \
    the claim can be stated at all. ALSO NOT CLAIMED: fractalTopology is \
    NOT proved equal to J_fractal. J_fractal is specified in the book by \
    the coherence condition on R_f; fractalTopology is specified by \
    refinement-density and is proved only to CONTAIN the subdivision \
    covers. T_inf is not shown to be a topos and the appendix's theorem \
    stays ASSERTED. This entry's earlier verdict -- ZERO Lean citations, no \
    formal anchor for the spine's gluing arrow -- is superseded as to the \
    SITE, and stands as to the THEOREM."
  obligation := PUnit.unit

/-- The weight the gluing arrow forces. Kernel-linked: the obligation below
    carries the term, so this cannot drift from the prose. -/
def entry_grothendieck_weight_forced : ClaimEntry where
  id := "appendix-grothendieck-weight"
  source := "appendix_grothendieck"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.FractalSite.TWord.fractal_site_constructed"
  statement :=
    PrincipiaTractalis.FractalSite.TWord.Coherent
        PrincipiaTractalis.FractalSite.TWord.uniformWeight
      ∧ (∀ c : ℝ, PrincipiaTractalis.FractalSite.TWord.CoherentW (fun _ => c)
          PrincipiaTractalis.FractalSite.TWord.uniformWeight → c = 1)
  note := "ChurnUHFScaling_2026_11_26 proved operator-side that the \
    Frobenius churn scales by exactly 3 under the substrate's connecting \
    map, so the 3^(-k)-weighted churn is the quantity that can live on the \
    limit. The fractal site reaches the SAME weight by an independent \
    route: the appendix's own coherence condition at Psi = 1 is additivity \
    across subdivision, which pins the CLASS to the Bernoulli products of \
    total mass one, and level-symmetry plus normalisation then picks \
    3^(-k) UNIQUELY. Psi = 1 is forced in turn -- it is the only constant \
    weight that 3^(-k) satisfies, and that is the second conjunct carried \
    here. Both hypotheses of the uniqueness are shown load-bearing (an \
    asymmetric Bernoulli weight, and the zero assignment), so the result \
    is sharp rather than an artefact of over-strong hypotheses. SCOPE: the \
    quantity the site relates to is the WEIGHT, not the churn. No sheaf of \
    churn values is constructed and the churn observable itself is still \
    not related to the gluing arrow."
  obligation := PLift.up
    ⟨PrincipiaTractalis.FractalSite.TWord.uniformWeight_coherent,
     PrincipiaTractalis.FractalSite.TWord.psi_one_forced⟩

/-- The sheaf condition on the fractal site. Kernel-linked: the obligation
    carries both directions, so neither can drift from the prose. -/
def entry_grothendieck_sheaf : ClaimEntry where
  id := "appendix-grothendieck-sheaf"
  source := "appendix_grothendieck"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.FractalSite.TWord.sheaf_condition_established"
  statement :=
    CategoryTheory.Presieve.IsSheafFor PrincipiaTractalis.FractalSite.TWord.cohPresheaf
        (PrincipiaTractalis.FractalSite.TWord.subdivision (PrincipiaTractalis.FractalSite.TWord.mk []))
      ∧ ¬ CategoryTheory.Presieve.IsSheafFor PrincipiaTractalis.FractalSite.TWord.allPresheaf
        (PrincipiaTractalis.FractalSite.TWord.subdivision (PrincipiaTractalis.FractalSite.TWord.mk []))
  note := "The appendix DEFINES a presheaf of consciousness fields and lists \
    gluing among its coherence AXIOMS, so its 'consciousness is a sheaf' is \
    posited of that definition, not derived. One level down the analogous \
    statement is now PROVED, for weights: the presheaf of coherent weight \
    assignments satisfies Presieve.IsSheafFor for the base-3 subdivision \
    cover. The proof locates the content -- gluing is FREE (the three \
    children admit no common refinement, so Compatible is vacuous and is \
    never used, recorded as isSheafFor_subdivision_of_any_family), while \
    UNIQUENESS is exactly additivity, which forces the root value. The \
    converse is the second conjunct here and it is proved, not asserted: \
    drop coherence, keep everything else, and the sheaf property FAILS -- \
    for the presheaf of all assignments one family has two amalgamations \
    differing exactly at the root. Non-vacuity: cohUniform is a section, \
    and cohUniform != cohZero, so sections are not a one-point type. \
    SCOPE: IsSheafFor for ONE presieve (equivalently, via mathlib's \
    isSheafFor_iff_generate, the sieve it generates, which subdivision_mem \
    puts in fractalTopology) -- NOT IsSheaf for the whole topology, which \
    would need every refinement-dense sieve. A sheaf of WEIGHTS, not of \
    ch_2 and not of the churn observable. Says nothing about A_k, the \
    limit, or T_inf being a topos."
  obligation := PLift.up
    ⟨PrincipiaTractalis.FractalSite.TWord.isSheafFor_subdivision (PrincipiaTractalis.FractalSite.TWord.mk []),
     PrincipiaTractalis.FractalSite.TWord.not_isSheafFor_allPresheaf (PrincipiaTractalis.FractalSite.TWord.mk [])⟩

/-- Iterated subdivision: the fractal site at every depth. Kernel-linked. -/
def entry_grothendieck_level : ClaimEntry where
  id := "appendix-grothendieck-level"
  source := "appendix_grothendieck"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.FractalSite.TWord.level_separatedness_established"
  statement :=
    (∀ n : ℕ, CategoryTheory.Presieve.IsSeparatedFor PrincipiaTractalis.FractalSite.TWord.cohPresheaf
        (PrincipiaTractalis.FractalSite.TWord.levelPresieve n (PrincipiaTractalis.FractalSite.TWord.mk [])))
      ∧ (∀ (n : ℕ) (s t : PrincipiaTractalis.FractalSite.TWord.Coh),
          (∀ r : List (Fin 3), n ≤ r.length → s.val r = t.val r) → s = t)
  note := "The fractal structure is not one level, so the depth-1 sheaf \
    result is carried to EVERY depth n. coh_determined_by_depth_ge: a \
    coherent weight assignment is determined by its values at relative \
    depths >= n. The proof is pure additivity run DOWNWARD -- each node is \
    the sum of its three children, so agreement from depth n onward forces \
    depth n-1, then n-2, up to the root. Consequence: the coherent-weight \
    presheaf is SEPARATED (mathlib Presieve.IsSeparatedFor) for the depth-n \
    cover at every n, i.e. amalgamations over an iterated subdivision are \
    unique. levelPresieve_one proves the depth-1 cover IS the base-3 \
    subdivision family, so depth 1 here is the uniqueness half of the sheaf \
    theorem in FractalSheafCondition_2026_11_29. \
    WHY 'depth >= n' AND NOT 'depth = n', which is mathematics and not a \
    technicality: values at one depth determine everything ABOVE them and \
    nothing BELOW -- two coherent assignments can agree at depth n and \
    differ at depth n+1 by redistributing mass between siblings while \
    keeping each sibling-sum fixed. A section over a depth-n word carries \
    its whole subtree, which is exactly the right hypothesis. \
    SCOPE: SEPARATEDNESS only at general n -- EXISTENCE of an amalgamation \
    at depth n is NOT proved here (only depth 1 has it), so this is not the \
    full sheaf condition at depth n; mathlib's IsSeparatedFor.isSheafFor is \
    the remaining step and needs that existence. No statement about any \
    Grothendieck topology: fractalTopology (refinement-density) was a \
    CONVENIENCE CHOICE for discharging the axioms cheaply and is recorded as \
    NOT proved equal to J_fractal, which the book generates from the \
    subdivision covers; the depth-n covers here are those iterated \
    subdivision families, and relating the two is open. Nothing about \
    T_inf, a topos, A_k, ch_2 or the churn observable."
  obligation := PLift.up
    ⟨fun n => PrincipiaTractalis.FractalSite.TWord.isSeparatedFor_levelPresieve n (PrincipiaTractalis.FractalSite.TWord.mk []),
     fun n _ _ h => PrincipiaTractalis.FractalSite.TWord.coh_determined_by_depth_ge n h⟩

/-- The sheaf condition at EVERY depth. Kernel-linked. -/
def entry_grothendieck_level_sheaf : ClaimEntry where
  id := "appendix-grothendieck-level-sheaf"
  source := "appendix_grothendieck"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.FractalSite.TWord.level_sheaf_condition_established"
  statement :=
    ∀ n : ℕ, CategoryTheory.Presieve.IsSheafFor PrincipiaTractalis.FractalSite.TWord.cohPresheaf
      (PrincipiaTractalis.FractalSite.TWord.levelPresieve n (PrincipiaTractalis.FractalSite.TWord.mk []))
  note := "Existence of amalgamations at every depth, which closes the sheaf \
    condition for EVERY iterated base-3 subdivision cover and not just the \
    one-level cover. Construction: aggregate the depth-n data UPWARD by \
    additivity, recursing on the DEFICIT n - |r| rather than on |r|, which \
    is what removes any case split from the definition -- deficit 0 reads \
    the datum off the depth-n truncation, deficit k+1 sums the three \
    children. Uniqueness comes from FractalLevel's \
    coh_determined_by_depth_ge. CROSS-CHECKED, not just rc=0: \
    glueLevel_one_eq_glue proves that at n = 1 this construction REPRODUCES \
    the independently written three-way glue of \
    FractalSheafCondition_2026_11_29, which a wrong aggregation would break. \
    Compatibility is never used at any depth -- words of equal length admit \
    no common refinement, so the cover is disjoint and the hypothesis \
    carries no information; recorded as \
    isSheafFor_levelPresieve_of_any_family. \
    SCOPE: IsSheafFor for the depth-n PRESIEVES, one per n (and for the \
    sieves they generate). NOT IsSheaf for any Grothendieck topology. \
    fractalTopology (refinement-density) was a convenience choice for \
    discharging the axioms and is NOT proved equal to J_fractal, which the \
    book generates from the subdivision covers; these depth-n covers ARE \
    those iterated subdivision families, and relating the two is open. A \
    sheaf of WEIGHTS -- nothing about ch_2, the churn observable, A_k, the \
    projective limit, or T_inf being a topos."
  obligation := PLift.up (fun n => PrincipiaTractalis.FractalSite.TWord.isSheafFor_levelPresieve n (PrincipiaTractalis.FractalSite.TWord.mk []))

/-- O-DET: unsatisfiable, not merely unattempted. Kernel-linked. -/
def entry_odet_impossibility : ClaimEntry where
  id := "program-odet-impossibility"
  source := "codex/UNIFIED_THEORY_PROOF_PROGRAM (O-DET)"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED — supersedes the program's \"O-DET open, not attempted\""
  leanName := "PrincipiaTractalis.ODetImpossibility.odet_impossibility_established"
  statement := ∀ Q : Prop, ¬ PrincipiaTractalis.ODetImpossibility.Informative PF.Referee.PrincipiaFractalisSubstrateTheorem.PFSubstrateAntecedents Q
  note := "The program asks O-DET to exhibit one consequence whose derivation \
    NEEDS the substrate antecedents -- remove the antecedent and elaboration \
    should fail -- and records it as OPEN and 'not attempted'. Three \
    successive audits repeated that wording. IT IS WRONG, for a mathematical \
    reason rather than an editorial one: O-DET cannot be satisfied by ANY \
    choice of consequence, because the antecedent is itself a PROVED \
    proposition (r216's substrate_antecedents_hold_unconditionally). If A is \
    provable then (A -> Q) <-> Q for EVERY Q, so the implication form conveys \
    nothing about A no matter what is placed on the right, and searching the \
    twenty-five consequences for a witness is searching for something that \
    provably is not there. provable_antecedent_is_inert and \
    informative_edge_requires_unprovable_antecedent are AXIOM-FREE -- pure \
    logic, no Classical.choice. \
    THE CONSTRUCTIVE PAYLOAD, and it is the design constraint the program \
    needs: an informative edge requires an antecedent that is NOT provable. \
    That is why the open-condition markers matter and why reshuffling the \
    consequence set cannot help -- a genuine join needs a genuinely open \
    hypothesis on the LEFT. Informative is shown satisfiable so the \
    constraint is not vacuous. \
    SCOPE, deliberately modest: this is about logical FORM, not about the \
    content of either side. Both sides are inhabited (both_sides_inhabited) \
    and r216's consequences_contain_real_analysis stands. It says only that \
    the implication BETWEEN them carries no information, and that no right \
    hand side repairs that while the left is a theorem."
  obligation := PLift.up PrincipiaTractalis.ODetImpossibility.odet_unsatisfiable_for_every_consequence

/-- H1 (YM encoding inhabitability) resolved. Kernel-linked. -/
def entry_h1_ym_inhabitable : ClaimEntry where
  id := "countermodel-h1-ym-inhabitable"
  source := "codex/UNIFICATION_COUNTERMODEL_LEDGER (risk H1)"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED — H1 answered NEGATIVELY (no inconsistency)"
  leanName := "PrincipiaTractalis.H1Resolution.h1_resolved"
  statement :=
    PF.Referee.StandardClayStatements.Clay_YangMillsMassGap_Standard
      PrincipiaTractalis.YangMills.Bridge5_YM_SubstrateDischarge.PF_YMEncodingBridge5
  note := "Risk H1 asked whether the YM encoding is INCONSISTENT rather than \
    merely vacuous: satisfiesClayAxioms demands 0 < D and 1 <= D and D != 1 \
    alongside twelve analytic conjuncts, and if the fifteen-fold conjunction \
    were uninhabitable then the existential is FALSE and the YM sector is \
    refuted on its own encoding. The register asked for an inhabitant of \
    Bridge5SubstrateQYM or a proof that none exists. \
    ANSWERED NEGATIVELY: an inhabitant already existed in the kernel and the \
    register never checked. pfBridge5Witness discharges all fifteen clauses \
    and PF_YM_bridge5_yields_Clay_YangMillsMassGap_substrate proves the \
    existential, so the sector is CONSISTENT, not refuted. H1's specific \
    worry also dissolves -- the three D conditions are jointly satisfiable \
    and D = 3/2 satisfies them. \
    AND THE ANSWER IS THE OPPOSITE OF REASSURING, which is the point of \
    filing it here. FOUR of the fifteen clauses are literally True, proved \
    by rfl so it is definitional and not an interpretation: \
    OSRP_Compatible_Interacting_Ham_Open, GlimmJaffe_OS_SU2_TypedAnchor, \
    StreaterWightman_SU2_TypedAnchor, OsterwalderSchrader_SU2_TypedAnchor. \
    Of the rest, eight are properties of the fixed 2x2 matrix \
    !![1, 1/2; 1/2, 1], two of a chosen Gaussian, three inequalities at \
    D = 3/2. The two clauses whose NAMES carry the hard mathematics are \
    weaker than they read: BochnerMinlosR4TypedStatement asks for an \
    atomless probability measure on R^4, NOT on the nuclear space S'(R^4), \
    so it is not an instance of Bochner-Minlos at all; and \
    ContinuumMassGapInfDimTypedStatement has NO infinite-dimensionality \
    hypothesis despite InfDim in its name -- it is inhabited here by H := R, \
    one-dimensional. In fairness the corpus's own witness uses lp 2, a \
    genuine infinite-dimensional space, which is the honest choice; the \
    point is that nothing downstream may RELY on infinite-dimensionality. \
    That predicate also asks for only ONE eigenvector with eigenvalue D, \
    and a mass gap is a statement about the whole spectrum \
    (spec(H) subset 0 union [D, infinity)), so an eigenvalue bounded \
    below by 1 is not a gap. \
    CONSEQUENCE: H1 moves out of 'live risks not yet probed'. The YM axis is \
    vacuous rather than contradictory, which is where this ledger's \
    entry_ym_clay_capstone already places it, and this supplies the \
    mechanical half of the reduction that entry says it is waiting for. \
    Nothing here proves or disproves Clay Yang-Mills, and the genuine \
    finite-dimensional content (symmetric PSD 2x2 facts, propagator \
    analysis) is untouched and correctly scoped in its own files."
  obligation := PLift.up PrincipiaTractalis.H1Resolution.h1_encoding_is_inhabitable

/-- J_fractal built faithfully, as iterated subdivision. Kernel-linked. -/
def entry_grothendieck_j_fractal : ClaimEntry where
  id := "appendix-grothendieck-j-fractal"
  source := "appendix_grothendieck"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.FractalSite.TWord.fractalJ_constructed"
  statement :=
    CategoryTheory.Sieve.generate (PrincipiaTractalis.FractalSite.TWord.subdivision (PrincipiaTractalis.FractalSite.TWord.mk []))
        ∈ PrincipiaTractalis.FractalSite.TWord.fractalJ.sieves (PrincipiaTractalis.FractalSite.TWord.mk [])
      ∧ (⊥ : CategoryTheory.Sieve (PrincipiaTractalis.FractalSite.TWord.mk [])) ∉ PrincipiaTractalis.FractalSite.TWord.fractalJ.sieves (PrincipiaTractalis.FractalSite.TWord.mk [])
  note := "The appendix specifies J_fractal as the topology GENERATED by the \
    base-3 subdivision covers. TernaryFractalSite_2026_11_29 built a \
    topology by REFINEMENT-DENSITY instead -- a convenience choice taken \
    because it made the three axioms cheap, and recorded there as NOT equal \
    to J_fractal. fractalJ replaces that scaffolding with the faithful \
    object: its covering sieves are exactly those containing a full LEVEL of \
    refinements, which is what iterating the subdivision cover produces. \
    THE ONE IDEA THAT MADE IT TRACTABLE: transitivity is the hard axiom, and \
    the obvious route needs a Finset.sup over all 3^n words at depth n. \
    Running the induction on the DEPTH instead reduces it to a maximum over \
    the THREE children -- levelCover_transitive. \
    Non-vacuity re-checked against the new object, same three ways as \
    before: bot never covers, the complete subdivision generates a cover, \
    and an INCOMPLETE subdivision does not (the all-ones word of depth n+1 \
    refines child 1 and never child 0). \
    SCOPE: fractalJ is NOT proved identical to J_fractal as the appendix \
    words it, since the appendix specifies J_fractal through a coherence \
    condition on R_f while fractalJ is specified through iterated \
    subdivision. They agree on the GENERATING FAMILIES, which is the part \
    the appendix pins down -- and the earlier fractalTopology did not even \
    agree on those. Nothing here concerns T_inf, a topos, A_k or the limit."
  obligation := PLift.up ⟨PrincipiaTractalis.FractalSite.TWord.subdivision_generates_fractalJ _,
    PrincipiaTractalis.FractalSite.TWord.fractalJ_bot_not_mem _⟩

/-- The sheaf condition for the WHOLE topology, not for one cover.
Kernel-linked. -/
def entry_grothendieck_j_sheaf : ClaimEntry where
  id := "appendix-grothendieck-issheaf-fractalj"
  source := "appendix_grothendieck"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.FractalSite.TWord.isSheaf_fractalJ"
  statement :=
    CategoryTheory.Presieve.IsSheaf PrincipiaTractalis.FractalSite.TWord.fractalJ PrincipiaTractalis.FractalSite.TWord.cohPresheaf
      ∧ ¬ CategoryTheory.Presieve.IsSheaf PrincipiaTractalis.FractalSite.TWord.fractalJ PrincipiaTractalis.FractalSite.TWord.allPresheaf
  note := "Everything before this entry proved IsSheafFor for ONE cover at a \
    time -- the base-3 subdivision cover, then the depth-n iterated cover for \
    every n. The appendix said so explicitly and called out the gap: NOT \
    IsSheaf for the topology as a whole. This closes it. \
    WHY THE GAP WAS REAL AND NOT BOOKKEEPING: IsSheafFor is not monotone \
    upward in the presieve. Enlarging the presieve adds compatibility \
    hypotheses on a family, which helps uniqueness, but it also demands the \
    amalgamation agree with more arrows, which hurts existence. Neither half \
    transports for free, so 'sheaf for the generators' does not give 'sheaf \
    for the topology' by any formal step. \
    THE TWO INGREDIENTS. (1) generate_levelPresieve_eq_levelSieve: the sieve \
    GENERATED by the depth-exactly-n cover IS the depth-at-least-n sieve, \
    because a refinement at depth >= n factors through its own truncation at \
    depth exactly n. That identifies the appendix's generating families with \
    fractalJ's covering sieves. (2) isSeparatedFor_pullback_levelSieve: the \
    presheaf is SEPARATED for every pullback of a level sieve along every \
    arrow. Mathlib's isSheafFor_subsieve_aux (Elephant C2.1.6) needs exactly \
    that and nothing more, and it is arithmetic rather than categorical -- \
    the pullback along f : Y -> w is the refinements of Y deep enough \
    measured from w, so two amalgamations agree from relative depth \
    len w + n - len Y onward, and coh_determined_by_depth_ge turns \
    agreement-from-some-depth-down into equality. No gluing is redone. \
    NON-VACUITY, re-run at the level of the whole topology: allPresheaf -- \
    every real assignment, coherence dropped, same restriction maps -- is NOT \
    a fractalJ-sheaf. So the theorem separates the coherent presheaf from the \
    one that differs from it only by dropping coherence; the topology is fine \
    enough to see the fractal relation rather than coarse enough to make the \
    condition cheap. \
    SCOPE, unchanged from the fractalJ entry: this is a sheaf of WEIGHTS on \
    the ternary site. It does not identify fractalJ with J_fractal as the \
    appendix words it (they agree on the generating families), and it says \
    nothing about T_inf, a topos, A_k or the limit."
  obligation := PLift.up ⟨PrincipiaTractalis.FractalSite.TWord.isSheaf_fractalJ, PrincipiaTractalis.FractalSite.TWord.not_isSheaf_allPresheaf⟩

/-- `fractalJ` IS the appendix's `J_fractal`, once the appendix's own arithmetic
is read as the measure identity it is. Kernel-linked. -/
def entry_grothendieck_j_identified : ClaimEntry where
  id := "appendix-grothendieck-j-fractal-identified"
  source := "appendix_grothendieck"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.FractalSite.TWord.fractalJ_eq_JFractal"
  statement := PrincipiaTractalis.FractalSite.TWord.fractalJ = PrincipiaTractalis.FractalSite.TWord.JFractal
  note := "The appendix specifies J_fractal as the topology GENERATED BY covers \
    {U_i -> U} satisfying R_f(a,s,U) = SUM_i R_f(a,s,U_i) * Psi(U_i). Every \
    previous entry in this family recorded that fractalJ was NOT proved \
    identical to that object, only to agree with it on the generating \
    families. This closes it. JFractal is defined here exactly as the \
    appendix words it -- sInf of the topologies in which every coherent cover \
    generates a covering sieve, which IS 'generated by' -- and it equals \
    fractalJ. \
    THE MATHEMATICAL CONTENT IS KRAFT EQUALITY, proved in \
    FractalKraft_2026_11_30 (complete_of_mass_one; Kraft is not in mathlib). A \
    prefix-free family of relative paths whose weights sum to EXACTLY one is a \
    COMPLETE ternary prefix code. Non-overlapping parts are prefix-free, and \
    the appendix's coherence condition is the Kraft equality, so a coherent \
    cover must exhaust a whole level -- which is fractalJ's covering \
    condition. Conversely a full level is prefix-free of weight sum one \
    (levelCover), so every fractalJ cover comes from a coherent cover. The \
    weight identity is not a side constraint ON the covers; it IS the \
    covering condition. \
    Psi == 1 is not a free specialisation: psi_one_forced proves it is the \
    only constant weight the substrate's own 3^(-k) admits. \
    SCOPE: this settles requirement (2) of the appendix's own four-item \
    order, and sharpens it -- the question was never only whether the axioms \
    hold, but which object they held for. Requirements (3) A_k and (4) the \
    limit are untouched, T_inf is still not shown to be a topos, and the \
    sections are weights, not ch_2 and not the churn observable."
  obligation := PLift.up PrincipiaTractalis.FractalSite.TWord.fractalJ_eq_JFractal

/-- The appendix's specification READ LITERALLY admits no nontrivial topology.
Kernel-linked, and the reason the repaired specification needs its side
condition. -/
def entry_grothendieck_literal_degenerate : ClaimEntry where
  id := "appendix-grothendieck-literal-spec-degenerate"
  source := "appendix_grothendieck"
  register := .refuted
  inventoryStatus := "KERNEL-VERIFIED (negation)"
  leanName := "PrincipiaTractalis.FractalSite.TWord.literal_reading_forces_trivial"
  statement :=
    ∃ J : CategoryTheory.GrothendieckTopology PrincipiaTractalis.FractalSite.TWord,
      (∀ (w : PrincipiaTractalis.FractalSite.TWord) (S : Finset PrincipiaTractalis.FractalSite.TWord), PrincipiaTractalis.FractalSite.TWord.LiterallyCoherent w S →
        CategoryTheory.Sieve.generate (PrincipiaTractalis.FractalSite.TWord.asPresieve S) ∈ J.sieves w) ∧ J ≠ ⊤
  note := "A BOOK DEFECT, found by formalising the appendix's own words and \
    proved rather than suspected. The displayed condition \
    R_f(U) = SUM_i R_f(U_i) * Psi(U_i) is a MEASURE identity, and it silently \
    presupposes that the pieces do not overlap. Dropped, it admits redundant \
    families that omit a whole branch and pay for it out of the redundancy: \
    on any w the family {w1, w2, w10, w11, w12} has weights \
    1/3 + 1/3 + 3*(1/9) = 1, satisfies the condition exactly, and contains \
    neither w0 nor any refinement of w0. Pulling its generated sieve back \
    along w0 -> w leaves the EMPTY sieve. \
    Keeping digits m+1 and m+2 for arbitrary m gives the empty sieve on every \
    child of every word, and one application of transitivity along the \
    complete subdivision cover carries it to every object. A topology in \
    which the empty sieve covers is the DISCRETE topology, in which every \
    sieve covers -- so Sh(C_FRO, J_fractal) read literally is the TRIVIAL \
    topos and thm:timeless_topos would be vacuous under it. \
    THE REPAIR, not a downgrade: add the non-overlap condition the arithmetic \
    was already assuming, and the specification becomes EXACT -- see \
    entry_grothendieck_j_identified, where the repaired reading is proved \
    equal to fractalJ. fractalJ itself is not trivial \
    (fractalJ_bot_not_mem), so the two readings differ by the whole distance \
    between a topology that sees the fractal structure and one in which \
    everything covers. \
    WHAT IS REFUTED is the literal specification's usability, not the \
    appendix's intent, and not the topos theorem, which remains ASSERTED on \
    its own separate grounds."
  obligation := PLift.up (by
    rintro ⟨J, hJ, hne⟩
    exact hne (PrincipiaTractalis.FractalSite.TWord.literal_reading_forces_trivial J hJ))

/-- Requirement (3) of the appendix's four-item order -- the sketch's Step 1,
`A_k iso Sh(C_k, J_k)` -- is OBSTRUCTED, not merely unproved. Kernel-linked. -/
def entry_grothendieck_level_algebra_obstructed : ClaimEntry where
  id := "appendix-grothendieck-requirement-three-obstructed"
  source := "appendix_grothendieck"
  register := .refuted
  inventoryStatus := "KERNEL-VERIFIED (negation)"
  leanName := "PrincipiaTractalis.FractalSite.TWord.requirement_three_obstructed"
  statement :=
    ∃ k : ℕ, 1 ≤ k ∧ Nonempty (PrincipiaTractalis.FractalSite.TWord.LeafFun k ≃ₐ[ℂ] PrincipiaTractalis.FractalSite.TWord.Ak k)
  note := "The appendix's proof sketch opens 'Step 1: Show A_k iso \
    Sh(C_k, J_k)', and the appendix's own scope note says the two sides -- a \
    C*-algebra and a category of sheaves -- 'would first have to be placed in \
    a common category before the claim could be stated at all'. That is \
    correct, and doing the placing settles it NEGATIVELY. \
    UNSTATABLE AS WRITTEN: Sh(C_k, J_k) is a category and A_k is an algebra, \
    so there is no iso between them to assert. The nearest statable \
    comparison replaces the topos by its algebra of functions on points, \
    which is how a topos is compared with an algebra at all. \
    WHAT THE SITE GIVES: the leaves of the level-k site are the ternary words \
    of length exactly k, 3^k of them (card_leaf), and a coherent section is \
    FREELY specified on them -- that is isSheafFor_levelPresieve, already \
    proved, whose gluing holds for an ARBITRARY family because distinct words \
    of equal length admit no common refinement. So the level-k data is the \
    algebra of functions on 3^k points. A_k is M_{3^k}(C), the level-k \
    factor of Glimm UHF at 3^inf. \
    OBSTRUCTED BY TWO INDEPENDENT ROUTES. Dimension: 3^k vs 9^k, so not even \
    a LINEAR isomorphism exists (no_linearEquiv) -- the obstruction is not \
    about algebra structure. Commutativity: functions on a set commute, \
    M_{3^k}(C) does not, witnessed by two matrix units indexed by the \
    site's own leaves (Ak_noncomm, no_algEquiv). Same pattern as the 3^(-k) \
    weight verdict: two methods, same answer, so the result is robust rather \
    than cautious. \
    SHARP AT THE BOUNDARY: at k = 0 there is one leaf and A_0 = C, both sides \
    one-dimensional, so the claim is TRUE at k=0 and fails at every k >= 1 \
    (level_zero_agrees). The hypothesis 1 <= k is load-bearing. \
    THE POSITIVE RESULT, and it is the repair: the site sees exactly the \
    COMMUTATIVE CORE. leafFun_embeds_as_diagonal exhibits the level-k data \
    inside A_k as the DIAGONAL, injectively and multiplicatively -- the \
    maximal abelian subalgebra whose 3^k minimal projections are the leaves -- \
    and leaf_tower matches the site's refinement map to the connecting map's \
    index tripling. So the level-k site is the Gelfand dual of the diagonal \
    MASA of A_k, NOT of A_k; the off-diagonal 9^k - 3^k dimensions, all the \
    noncommutativity, are absent from the topos. \
    SCOPE, corrected 2026-12-01: what is proved is a DIMENSION count (3^k vs \
    9^k) and a COMMUTATIVITY fact, both invariants of these two particular \
    algebras, obstructing the comparison the sketch proposes -- the topos \
    replaced by its algebra of functions on points. An earlier version of \
    this note called it a category-level obstruction that would not yield to \
    more work on the site; neither follows from a dimension count and both \
    are WITHDRAWN. The module-category placing is not addressed, and the \
    invariant that would settle every placing at once is the CENTRE (a \
    Morita invariant: dim 1 for a matrix algebra, 3^k for a commutative \
    one), which is NOT proved -- mathlib has no Matrix.center lemma at this \
    pin. It is it is present at EVERY finite level, so the natural \
    limit argument inherits it. It does NOT refute thm:timeless_topos, which \
    is about T_inf and not about A_k -- it removes the only route the sketch \
    proposed. Requirement (4), the limit, remains untouched."
  obligation := PLift.up (by
    rintro ⟨k, hk, ⟨e⟩⟩
    exact (PrincipiaTractalis.FractalSite.TWord.no_algEquiv k hk).false e)

/-- Requirement (4) of the appendix's four-item order -- the limit -- is
OBSTRUCTED, by r217's empty Gelfand spectrum. Kernel-linked. -/
def entry_grothendieck_limit_obstructed : ClaimEntry where
  id := "appendix-grothendieck-requirement-four-obstructed"
  source := "appendix_grothendieck"
  register := .refuted
  inventoryStatus := "KERNEL-VERIFIED (negation)"
  leanName := "PrincipiaTractalis.FractalSite.TWord.no_algEquiv_substrate"
  statement :=
    ∃ m : ℕ, Nonempty (PrincipiaTractalis.FractalSite.TWord.LeafFun m ≃ₐ[ℂ] PrincipiaTractalis.SubstrateTimelessFieldCompletion.TimelessFieldCompletion)
  note := "The appendix's fourth and last requirement is 'only then address \
    the limit'. It is obstructed, and the obstruction needed nothing new \
    about the substrate -- the facts were proved at stage r217 and sat one \
    file away from the appendix that needed them. \
    WHAT r217 ALREADY HAD, kernel-clean and unconditional: \
    substrate_not_commutative (exists a b, a*b != b*a) and, sharper, \
    gelfandSpectrum_eq_empty -- Spec(T_inf) = EMPTY, i.e. there is NO nonzero \
    multiplicative C-linear functional on the substrate at all \
    (no_nonzero_multiplicative_functional). Neither is reproved here; both \
    are cited and used. \
    ROUTE ONE, commutativity: no_commutative_algEquiv_substrate shows no \
    commutative C-algebra WHATSOEVER is isomorphic to the substrate, so the \
    site's function algebra is excluded along with every other. \
    ROUTE TWO, and this is the real obstruction: the site HAS POINTS and the \
    substrate has NONE. Evaluation at a leaf is a character \
    (leafFun_has_character, every conjunct rfl since the operations are \
    pointwise), so the level-m function algebra has one character per leaf; \
    transported across any isomorphism it would be a nonzero multiplicative \
    functional on T_inf, and there are none. A function algebra on a \
    nonempty set always has characters. So no site can be the Gelfand dual \
    of the substrate -- for a reason with nothing to do with dimensions, \
    sizes, or the choice of topology. \
    THE CONTRAST WITH REQUIREMENT (3) IS INFORMATIVE. That obstruction needs \
    k >= 1 and the claim is TRUE at k = 0. This one holds at EVERY m, m = 0 \
    included, because C is the function algebra on a point while T_inf is \
    the function algebra on nothing. The finite levels fail by a \
    measurement; the limit fails by having nothing to measure. \
    SCOPE: this does NOT refute thm:timeless_topos, which asserts an \
    equivalence of CATEGORIES; nothing here constructs or refutes one. What \
    is refuted is every comparison routed through functions on points, which \
    is the only comparison the sketch offers and the only one under which \
    the two sides are comparable at all. With this, all four of the \
    appendix's own requirements are settled: (1) and (2) positively, (3) and \
    (4) by located obstructions. See four_item_order_settled."
  obligation := PLift.up (by
    rintro ⟨m, ⟨e⟩⟩
    exact (PrincipiaTractalis.FractalSite.TWord.no_algEquiv_substrate m).false e)

/-- The CHURN observable glues on the fractal site, at Psi = 1/9. The appendix's
own "larger half". Kernel-linked. -/
def entry_grothendieck_churn_glues : ClaimEntry where
  id := "appendix-grothendieck-churn-observable-glues"
  source := "appendix_grothendieck"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.FractalSite.TWord.churn_observable_glues"
  statement :=
    ∀ F : PrincipiaTractalis.FractalSite.TWord → ℝ, PrincipiaTractalis.FractalSite.TWord.ScalesBy 3 F →
      PrincipiaTractalis.FractalSite.TWord.CoherentW (fun _ => 1 / 9) F
  note := "The appendix's Verification-status section closes: 'What remains \
    open is the other half, and it is the larger half: the quantity the site \
    relates to is the WEIGHT, not the churn, and no sheaf of churn values is \
    constructed.' This closes it, and POSITIVELY -- the churn observable IS \
    related to the gluing arrow; it glues at a different weight. \
    ONE IDENTITY COVERS BOTH OBSERVABLES. For an observable scaling by r \
    under refinement and nonzero somewhere, the appendix's coherence \
    condition at a constant Psi = c is satisfiable iff 3*r*c = 1 \
    (scaling_determines_psi, coherentW_of_scaling, coherentW_const_iff). The \
    3 is the branching of the site, r the observable's own scaling, c the \
    gluing weight. Substituting: the substrate weight 3^(-k) has r = 1/3 and \
    forces c = 1; the Frobenius churn has r = 3 and forces c = 1/9. \
    NEITHER r IS POSITED. r = 3 for churn is churnFrobenius_substrateEmbedMatrix \
    of ChurnUHFScaling_2026_11_26, re-exported as churn_one_step_ratio so the \
    hypothesis is discharged by a corpus theorem about the actual Frobenius \
    churn. r = 1/3 for the weight is uniformWeight_scalesBy. \
    AND THE IDENTITY IS CROSS-CHECKED: weight_psi_one_forced derives \
    psi_one_forced from it, and psi_one_forced was proved separately and by a \
    different route in TernaryFractalSite_2026_11_29. So the identity is \
    checked against an independently proved instance, not asserted and used \
    once. \
    WHY 1/9 IS THE INTERESTING NUMBER: 1/9 = (1/3)^2. churnFrobenius is \
    (1/2)*(sum of squared entry norms) -- QUADRATIC in the state -- while the \
    weight is linear. The gluing weight's exponent reads off the observable's \
    DEGREE in the state: degree one glues at (1/3)^0 = 1, degree two at \
    (1/3)^2. The site does not prefer the weight; it assigns each observable \
    its own coherence condition, and Psi_RQG == 1 is the condition for degree \
    one. \
    THE APPENDIX'S GAP, NOW AN IDENTITY: at Psi == 1 the churn is coherent \
    IFF it vanishes identically (churn_coherent_at_psi_one_iff_zero), because \
    the condition becomes F w = 9 * F w. Same shape as coherent_const_eq_zero. \
    So the weight sheaf genuinely does not carry the churn -- for the reason \
    3*3*1 = 9 != 1, not for want of results. \
    STRUCTURAL: coherentW_one_ninth_iff_rescaled -- F satisfies the churn \
    condition iff (1/9)^depth * F satisfies the WEIGHT condition. Both reduce \
    to the single pointwise statement 9*F w = sum over the three children, \
    which is why the equivalence is exact. So the churn sheaf is the \
    coherent-weight sheaf transported by a rescaling, and isSheaf_fractalJ \
    carries over -- no second gluing argument is needed and none is given. \
    SCOPE: this relates the churn OBSERVABLE to the gluing arrow at a fixed \
    pair of states. It does not construct a sheaf of PAIRS of states, says \
    nothing about ch_2, and does not touch the requirement (3) and (4) \
    obstructions, which compare the site with A_k and with the substrate -- a \
    different question from which observables glue on the site."
  obligation := PLift.up (fun _ h => PrincipiaTractalis.FractalSite.TWord.churn_coherentW_one_ninth h)

/-- The sheaf of PAIRS: the churn between two localized states is ADDITIVE
across subdivision, i.e. coherent at Psi = 1. Kernel-linked. -/
def entry_grothendieck_pair_churn : ClaimEntry where
  id := "appendix-grothendieck-pair-churn-additive"
  source := "appendix_grothendieck"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.FractalSite.TWord.churnBelow_additive"
  statement :=
    ∀ (n : ℕ) (a b : List (Fin 3) → ℝ) (w : PrincipiaTractalis.FractalSite.TWord),
      w.len < n →
        PrincipiaTractalis.FractalSite.TWord.churnBelow n a b w
          = ∑ i : Fin 3, PrincipiaTractalis.FractalSite.TWord.churnBelow n a b (w.child i)
  note := "FractalChurnGluing_2026_11_30 related the churn to the gluing arrow \
    for one FIXED pair of states, and recorded that it did not treat a sheaf \
    of PAIRS. This does. \
    THE OBJECT: a localized state at relative depth n assigns an amplitude to \
    each of the 3^n leaves of a subtree; churnBelow n a b w is the churn \
    accumulated INSIDE w's subtree, and restriction along w.child i -> w is \
    restriction of the pair to that child's subtree. \
    THE THEOREM: above depth n the pair-churn is ADDITIVE, with NO weight -- \
    which is the appendix's coherence condition at Psi_RQG == 1, the very \
    condition the sheaf of coherent weights satisfies. So for localized pairs \
    the churn is not merely RELATED to the gluing arrow; it is a section of \
    the same sheaf. \
    THE PROOF IS A PARTITION, NOT A COMPUTATION. The depth-n leaves below w \
    split by the first digit of their relative path into the depth-n leaves \
    below each child (levelPaths_succ_eq, sum_levelPaths_succ); the three \
    pieces are disjoint because the heads differ; and the churn is a sum over \
    leaves. The churn is additive BECAUSE IT IS A MEASURE and the subtrees \
    partition. \
    IT IS THE REAL FROBENIUS CHURN, ON THE SUBALGEBRA THE SITE IS DUAL TO. \
    frobeniusSq_diagonal: the Frobenius squared distance between two DIAGONAL \
    states is exactly the leaf sum, the off-diagonal entries cancelling. And \
    the diagonal is precisely what FractalLevelAlgebra_2026_11_30 proved the \
    level-k site to be the Gelfand dual of (leafFun_embeds_as_diagonal). The \
    two results lock together: the site sees the diagonal MASA, and ON the \
    diagonal MASA the churn glues additively. \
    NON-VACUOUS: churnBelow_pos_of_ne -- strictly positive as soon as the \
    states differ at a single leaf, so the additivity is not a statement \
    about zero. \
    NO CONFLICT WITH Psi = 1/9, AND THAT IS A THEOREM NOT A REMARK. Those are \
    two presheaf structures on the same observable, differing in the \
    restriction map: Psi = 1/9 is ONE GLOBAL pair viewed at finer levels \
    through the UHF connecting map, which replicates the state and triples \
    its Frobenius norm (ScalesBy 3, so 3*r*c = 1 gives c = 1/9); Psi = 1 is a \
    pair LOCALIZED to a subtree with the churn totalled over it, and subtrees \
    partition. scalesBy_three_and_additive_forces_zero proves an observable \
    satisfying BOTH vanishes identically, so the two readings are provably \
    distinct structures and cannot be confused. \
    SCOPE: churnBelow is additive ABOVE depth n and not below it -- a depth-n \
    pair is level-n data, so this is a section of the coherent-weight sheaf \
    on the level-n site, not on all of C_FRO. Extending it downward to a \
    global section is exactly what isSheafFor_levelPresieve already does, \
    uniquely, and that is cited rather than redone. Still nothing about ch_2."
  obligation := PLift.up (fun n a b w hw => PrincipiaTractalis.FractalSite.TWord.churnBelow_additive n a b w hw)

/-- ch_2 on the site, ENTANGLEMENT form: the purity glues, ch_2 does not (defect
= the universal constant 2), but the 0.95 gate is a sublevel set of a section.
Kernel-linked. -/
def entry_grothendieck_ch2_gate : ClaimEntry where
  id := "appendix-grothendieck-ch2-gate-on-the-site"
  source := "appendix_grothendieck"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED"
  leanName := "PrincipiaTractalis.FractalSite.TWord.ch2_gate_on_the_site"
  statement :=
    ∀ (n : ℕ) (p : List (Fin 3) → ℝ) (w : PrincipiaTractalis.FractalSite.TWord),
      w.len < n →
        ((19 / 20 : ℝ) ≤ PrincipiaTractalis.FractalSite.TWord.ch2Below n p w
          ↔ PrincipiaTractalis.FractalSite.TWord.purityBelow n p w ≤ 1 / 20)
  note := "Every other entry in this family ended 'nothing here concerns \
    ch_2'. This is that line's removal condition. \
    WHICH ch_2 -- THIS MATTERS MORE THAN THE THEOREM. The 2026-10-05 \
    settlement names FIVE forms and the finer \
    CH2_SEMANTIC_DISAMBIGUATION_LEDGER_2026-09-14 names SEVEN classes, and \
    the settlement SPLITS them: the NAME ch_2 goes to the normalised \
    Chern-Weil density, which CANNOT CARRY A NUMBER as written (Tr(F wedge F) \
    not sign-definite, normaliser a family indexed by rank, Ch_2 >= 0 open) -- \
    never attach 0.95 to it; the THRESHOLD 0.95 goes to the ENTANGLEMENT form \
    1 - Tr(rho^2). THIS ENTRY IS THE ENTANGLEMENT FORM AND NOTHING ELSE, and \
    it uses Ch2ThresholdSelection's own ch2OfPurity and threshold_iff_purity \
    rather than reproving them. \
    POSITIVE HALF: for the diagonal states the site carries -- and it carries \
    exactly those, being the Gelfand dual of the diagonal MASA by \
    leafFun_embeds_as_diagonal -- the purity is a sum of squares over leaves, \
    and purityBelow_additive shows it is ADDITIVE across subdivision by the \
    same partition argument as the pair-churn. Purity is a measure, measures \
    add, so the purity IS a section of the coherent-weight sheaf. \
    THE OBSTRUCTION, AND ITS SIZE IS A UNIVERSAL CONSTANT: ch_2 = 1 - p is an \
    AFFINE function of that section, and ch2Below_defect proves the additivity \
    defect is exactly 2, for EVERY state and EVERY word. It carries no \
    information about the state at all -- three copies of the 1 triple a \
    constant that additivity requires to vanish. So ch_2 is never a section \
    (ch2Below_not_coherent). Same fact as coherent_const_eq_zero seen through \
    the affine offset. THE NORMALISATION THAT PUTS ch_2 IN [0,1], AND SO LETS \
    IT CARRY A THRESHOLD AT ALL, IS EXACTLY WHAT TAKES IT OFF THE SHEAF. \
    BUT THE GATE IS A CONDITION ON THE SHEAF: threshold_iff_purity turns \
    0.95 <= ch_2 into purity <= 1/20, and the purity is a section. So the gate \
    is a SUBLEVEL SET of a coherent weight (gate_iff_purity_section). Not \
    vacuous: the uniform state on 3^n leaves has purity exactly 3^(-n) \
    (purityBelow_uniform), so the gate is attained at relative depth 3, on 27 \
    leaves (ch2_gate_attained_at_depth_three). That is the single-factor \
    statement; the bipartite one forcing tower level >= 6 is \
    bipartite_needs_both_factors, already in the corpus and cited. \
    STANDING CAUTIONS REPRODUCED so they are not lost: '0.95 is not a free \
    parameter' was WITHDRAWN as overstated -- every threshold in (8/9, 26/27] \
    has the same first-crossing level; and the clinical chapters compute NONE \
    of the five forms, so their >= 0.95 findings are a different observable \
    and are not evidence about this gate."
  obligation := PLift.up (fun n p w _ => PrincipiaTractalis.FractalSite.TWord.gate_iff_purity_section n p w)

/-- The external-RH bridge: mathlib's `RiemannHypothesis` implies PF's.
Kernel-linked. NOT an anchor and NOT a proof of PF's RH at this pin. -/
def entry_rh_external_bridge : ClaimEntry where
  id := "ch20-external-rh-bridge"
  source := "ch20_riemann_hypothesis"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (implication)"
  leanName := "PrincipiaTractalis.ExternalRHBridge.mathlib_rh_implies_pf_rh"
  statement :=
    _root_.RiemannHypothesis → PrincipiaTractalis.RiemannHypothesis
  note := "Alpoege 2026-11-20, endorsed by the Lean FRO and the Mathlib \
    Initiative 2026-11-21, proves MATHLIB's RiemannHypothesis. This corpus \
    has its own RiemannHypothesis and IT IS NOT THE SAME PROP -- which is the \
    whole reason this entry exists. \
    mathlib: forall s, zeta s = 0 -> not(exists n, s = -2(n+1)) -> s != 1 -> \
    re s = 1/2, quantified over the WHOLE PLANE with the trivial zeros \
    excluded BY NAME. PF: forall s, 0 < re s -> re s < 1 -> zeta s = 0 -> \
    re s = 1/2, restricted to the OPEN STRIP. Mathlib's is STRICTLY \
    STRONGER; the two are classically equivalent only via \
    no-zeros-outside-the-closed-strip, a theorem and not a definitional \
    unfolding. So the external result does NOT discharge PF's RH by rfl. \
    pf_rh_unfolds and mathlib_rh_unfolds pin both statements by rfl so the \
    comparison is machine-checked rather than asserted. \
    THE BRIDGE: a zero strictly inside the strip discharges both of mathlib's \
    side conditions from the strip bounds alone -- a trivial zero -2(n+1) has \
    real part <= -2 < 0, and s = 1 has real part 1, not < 1. Hence also \
    Clay_RiemannHypothesis_Standard, which StandardClayStatements defines to \
    BE PF's RiemannHypothesis. \
    THE CONVERSE IS NOT AVAILABLE, and is named rather than hand-waved: \
    NoZerosOutsideStrip is the one classical input it needs, and \
    pf_rh_implies_mathlib_rh_of_noZerosOutsideStrip proves the converse FROM \
    it. That Prop is not proved anywhere in this corpus. \
    THE HONEST COST, as a theorem not a caveat: provable_consequent_is_inert \
    (AXIOM-FREE, the dual of ODetImpossibility's \
    provable_antecedent_is_inert) gives (A -> Q) iff True whenever Q holds. \
    So hp_program_inert_given_mathlib_rh: given mathlib's RH the published \
    Hilbert-Polya program conjecture is simply TRUE and says nothing about \
    the operator; and every_rh_conditional_is_inert generalises it to EVERY \
    PF implication concluding in PF's RH. The RH-axis work -- the box march, \
    rh_below_15_conditional, the HP operator route -- remains valid \
    mathematics but is no longer a contribution to an open problem. \
    WHAT THIS IS NOT. It is NOT a proof of PF's RH at this pin: Alpoege's \
    library needs current mathlib and this corpus pins eed770a4, so \
    _root_.RiemannHypothesis has NO PROOF TERM available here. This is a \
    REDUCTION. And THE ANCHOR SET IS UNCHANGED AND REMAINS ONE, Poincare -- \
    the external settlement is not Clay-certified (publication, two years, \
    general acceptance), which is why entry_rh_external's register is \
    .external and never .proved. Nothing here is an anchor and nothing here \
    is this corpus's result. \
    ALSO REPAIRED BY THIS: SpectralBijection.lean's RH docstring asserted \
    that mathlib 'does not currently expose it as a named predicate'. False, \
    and false AT THIS PIN -- mathlib has it at RiemannZeta.lean:156. The \
    docstring now records the two-Props relation and points at the bridge."
  obligation := PLift.up PrincipiaTractalis.ExternalRHBridge.mathlib_rh_implies_pf_rh

/-- Family status for the 46 `MinimalRigidityForces*` modules: `parametric`
    is cosmetic, because the standard hypothesis set pins all ten axes. -/
def entry_rigidity_family_status : ClaimEntry where
  id := "minimal-rigidity-family-status"
  source := "Lean per-module status coverage / 2026-12-02"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (family status)"
  leanName := "PF.Referee.MinimalRigidityFamilyStatus.minimal_rigidity_family_status"
  statement := type_of% @PF.Referee.MinimalRigidityFamilyStatus.minimal_rigidity_family_status
  note := "The MinimalRigidityForces* family's status, and it corrects MY OWN \
    FIGURE TWICE. I first folded this family into a '223 modules declare no \
    scope' count, then said it is '46 OF 46 self-declaring, nothing to fix'. \
    The second was worse: it counted `parametric` (45 of 46) and 'ZERO \
    project axioms' (46 of 46) as scope declarations. Hygiene is not scope. \
    TIERED AND HONEST: 3 carry an audit adjudication (#audit_premises / \
    CONTAINED / DECLARED REDUNDANCY), 8 label a conjunct re-exported or \
    alpha-independent, 4 carry explicit limit language -- so 13 OF 46 are \
    genuinely declared and 33 are not. The 33 are named in \
    codex/LEAN_MODULE_STATUS_COVERAGE_2026-12-02.md. WHAT READING THE PROOFS \
    FOUND, which no docstring in the family says, and it is why `parametric` \
    was counted backwards. The standard hypothesis set PINS ALL TEN \
    ALPHA-AXES to named constants -- that is \
    unified_alpha_skeleton_forced_by_minimal_invariants, already in the \
    corpus -- so a clause written over the substrate assignment u is NOT a \
    general statement about assignments satisfying the invariants. The \
    parameter ranges over a singleton. MinimalRigidityForcesBSDConcordance \
    shows the mechanism in its own proof: it advertises four conjuncts as \
    parametric, then its first move destructures the skeleton theorem to get \
    u.sector1.a_RH = 3/2 and discharges each one as `rw [h_RH_match]; exact \
    <unconditional lemma>`. The parameter is eliminated, not used. THIS FILE \
    PROVES THAT IN FULL GENERALITY, once: for ANY ten-place predicate Q, the \
    parametric clause and its constant instance are EQUIVALENT under the \
    standard hypotheses (parametric_clause_is_its_constant_instance). That \
    is the theorem the other 33 can cite in place of the word parametric. It \
    is then INSTANTIATED ON THE REAL CLAUSES rather than asserted: (B1) and \
    (B3) are shown equivalent to closed statements about 3/2, and those \
    closed statements are proved with NO substrate hypothesis at all, from \
    the alpha-independent rank-blind bracket alone -- so the clause's \
    content does not come from the rigidity hypothesis. Two further \
    mechanisms are made provable rather than asserted: a conjunct holding \
    unconditionally is not forced by any hypothesis, instantiated on (B5), \
    the clause BSDConcordance itself labels 're-exported, \
    alpha-independent'; and the CONTAINED case by projection -- three \
    clauses are literally FIELDS of UnifiedMinimalInvariants, and the \
    one-line field accesses are the demonstration that they are returned, \
    not derived. WHAT THIS IS NOT. It is NOT a claim that the family is \
    empty, wrong or unproved: every capstone is a real theorem on the \
    three-axiom bar, and the pinning it rests on \
    (framework_alpha_unique_under_perelman_anchor_minimal) is substantial \
    mathematics this file neither touches nor claims credit for. The finding \
    is about REPORTING -- a clause over u reads as more general than it is. \
    NOTHING IS WITHDRAWN: per the exemplar's own reasoning, dropping true \
    clauses to quiet an instrument would be the wrong trade, and that \
    exemplar's DECLARED REDUNDANCY notice is quoted in the file as the \
    standard the other 33 should meet. NOT ASSERTED: any formal link between \
    UnifiedMinimalInvariants (ten axes) and the eleven-invariant AlphaWeb of \
    AlphaWebDegreesOfFreedom_r124 -- distinct objects, and borrowing that \
    file's rank-8-in-nine-unknowns result for this one would be the \
    overreach this record exists to prevent. ON THE AXIOM BAR: twelve of the \
    thirteen theorems carry the three axioms; \
    unconditional_conjunct_is_not_forced prints an EMPTY bar, which is \
    correct because it is pure propositional logic with no real number in \
    its statement, and is NOT the diagnostic signal of a Prop := True marker \
    (that is an empty bar on a statement mentioning the reals). The file \
    says so in place."
  obligation := PLift.up @PF.Referee.MinimalRigidityFamilyStatus.minimal_rigidity_family_status

/-- The P-vs-NP spectral axis: one of the two named open inputs is provable,
    hence inert, and the refuted value is the one the anchors cite. -/
def entry_pnp_spectral_variational_input : ClaimEntry where
  id := "pnp-spectral-variational-input-provable"
  source := "Lean per-module status coverage / 2026-12-02"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (named open input is provable)"
  leanName :=
    "PF.Referee.PNPSpectralVariationalInput.pnp_spectral_variational_input_status"
  statement := type_of%
    @PF.Referee.PNPSpectralVariationalInput.pnp_spectral_variational_input_status
  note := "THE P-vs-NP SPECTRAL AXIS: A NAMED OPEN INPUT THAT IS PROVABLE. This \
    came out of reading the last 13 undeclared claim-makers and it is not a \
    reporting finding, it is a content finding. \
    PF/Operators/VAlphaExplicit.lean names two remaining mathlib gaps as \
    open Props. ONE OF THEM IS NOT A GAP. GroundStateVariationalInput's \
    docstring says it packages the arxiv's variational analysis -- 'the \
    variational infimum over unit vectors equals groundStateValue alpha, inf \
    over unit psi of re <H psi, psi> = pi/(10*alpha)'. THE PROP DOES NOT \
    STATE THAT. Its conclusion is 'exists lam0, lam0 = groundStateValue \
    alpha and 0 < lam0', which NEVER MENTIONS H. Take lam0 := \
    groundStateValue alpha: the equation is rfl and the positivity is pi/(10 \
    alpha) > 0. So the operator quantifiers are inert and the whole Prop \
    reduces to 'pi/(10 alpha) is positive', true for every alpha > 0. This \
    file PROVES it; the docstring and the Prop disagree and the Prop is what \
    the kernel checks. THREE CONSEQUENCES, each proved: (1) the conditional \
    spectral capstone H_alpha_ground_state_eq_pi_10_alpha is NOT conditional \
    on the variational analysis -- a provable hypothesis is inert by O-DET's \
    provable_antecedent_is_inert, which this file CITES rather than \
    restates, and its full conclusion is re-derived from KatoRellichInput \
    ALONE. CORRECTED THE SAME DAY, and this one changes the verdict: I wrote \
    here that KatoRellichInput is NOT provable and is a real gap. THAT WAS \
    WRONG -- it is PROVED FALSE, and the corpus had already settled it. \
    PF/Operators/KatoRellichDischarge.lean proves KatoRellichInput_false for \
    EVERY alpha > 1/2 by Hellinger-Toeplitz (a symmetric map on a complete \
    space is continuous hence bounded, while the diagonal coefficients are \
    unbounded), with named instances at BOTH P-vs-NP alpha-values and \
    KatoRellichInput_iff_alpha_nonpos showing the Prop holds only when its \
    own antecedent is vacuous. So the two named 'open inputs' are closed in \
    OPPOSITE directions -- one PROVABLE hence inert, one REFUTED hence \
    vacuous -- and NEITHER leaves a live conditional: the conditional \
    spectral capstone has no content at any alpha > 1/2. The module's new \
    section 2b states it in the kernel: refuted_antecedent_is_vacuous gives \
    (A -> Q) <-> True for every Q when A is false, the mirror of O-DET's \
    inertness law for a provable A. (2) The conclusion NEVER \
    LINKS lam0 TO H -- it is equivalent to (exists H with the arxiv matrix \
    coefficients) and (0 < groundStateValue alpha), a conjunction with the \
    lam0 clause separable, and the split needs no hypothesis at all. The \
    theorem named ..._ground_state_eq_pi_10_alpha does not say pi/(10 alpha) \
    is H's ground-state energy. (3) The 'spectral-gap consequence' \
    H_alpha_spectral_gap_positive needs NO hypotheses -- all four of its \
    named open inputs are inert; what survives is the arithmetic pi/(10 sqrt \
    2) - pi/(10 (phi + 1/4)) > 0. AND THE INTENDED CLAIM IS REFUTED AT \
    EXACTLY THE TWO VALUES CITED: r347 is instantiated here at alpha_P = \
    sqrt 2 and alpha_NP = phi + 1/4, both of which exceed 1/2 and so sit \
    inside its refuted range -- at each, an explicit unit vector has \
    Rayleigh quotient strictly below pi/(10 alpha) AND strictly negative \
    while pi/(10 alpha) > 0. THE REASON THIS MATTERS rather than being \
    bookkeeping: Cohen2026_GroundStateLambdaHP_Anchor names lambda_0(H_P) = \
    pi/(10 sqrt 2) as 'Main Theorem clause (a)' and is def _ : Prop := True, \
    so THE ANCHOR AND THE REFUTATION OF ITS OWN CONTENT HOLD SIMULTANEOUSLY \
    -- proved. A vacuous citation cannot be falsified by refuting what it \
    cites. WHAT WAS ALREADY HONEST and is cited, not restated: \
    VAlphaExplicit is AMENDED 2026-10-24 in its own header ('that closed \
    form is not lambda_0(H_alpha)'), carries a SCOPE paragraph and names the \
    repair direction; r347 and r348 are the refutations of the value and of \
    the FORM (V_alpha has a bounded infinite level set, so no ground state \
    is attained); and ClayAxisSubstratePositionMarkerDisclosure_2026_11_27 \
    already proves the seven Cohen anchors are each True hence all one \
    proposition. What none of them records is WHICH HYPOTHESIS CARRIES THE \
    WEIGHT, so the named-gap list could be read as two gaps when it is one. \
    WHAT THIS IS NOT: not a claim that P != NP is unproved because of this \
    -- AlphaRealizationNoGo already makes alpha_of_class opaque and \
    VAlphaExplicit's own header says only a proof of P != NP could discharge \
    the conjecture. Nothing renamed, reproved or weakened; no theorem \
    withdrawn. ON THE AXIOM BAR: twelve of the thirteen theorems carry the \
    three axioms. groundStateLambdaHP_anchor_iff_True prints an EMPTY bar \
    and here that IS the finding -- the anchor's statement mentions no real \
    number because the anchor IS True -- whereas section 1's equivalence \
    carries the three axioms because GroundStateVariationalInput genuinely \
    is about reals and operators: it is provable, but it is not True by \
    definition."
  obligation := PLift.up
    @PF.Referee.PNPSpectralVariationalInput.pnp_spectral_variational_input_status

/-- The absolute capstone's inherited scope: four of the six Clay-Standards
    need no bundle hypothesis, and the BSD one is substitution. -/
def entry_absolute_capstone_scope : ClaimEntry where
  id := "absolute-capstone-inherited-scope"
  source := "Lean per-module status coverage / 2026-12-02"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (inherited scope made citable)"
  leanName :=
    "PF.Referee.AbsoluteCapstoneInheritedScope.absolute_capstone_inherited_scope"
  statement := type_of%
    @PF.Referee.AbsoluteCapstoneInheritedScope.absolute_capstone_inherited_scope
  note := "THE ABSOLUTE CAPSTONE INHERITED FOUR CAVEATS AND REPEATED NONE OF THEM. \
    Last of the thirteen undeclared claim-makers, and the finding is not \
    that anything downstream is wrong -- it is that the COMPOSITION DROPPED \
    THE SCOPE ITS PARTS CARRY. Every dependency of \
    PF_framework_absolute_capstone declares itself: \
    perelman_anchor_yields_simultaneous_clay_closure carries an HONEST SCOPE \
    paragraph ('the NS, YM, BSD, Hodge halves are independent of any bundle \
    hypothesis ... NOT a Clay discharge of RH or P != NP at the literal \
    mathlib tier') and an H4 FINDING 2026-12-01 on its own anchor ('doubly \
    empty' -- unused AND inert); BSDCapstoneTypedBridgeV4 states that \
    'algebraicRankV4 = analyticRankV4 is provable by rfl'; and \
    Clay_PvsNP_Standard_at_canonical_iff_classes_distinct is stated as an \
    EQUIVALENCE, which is the corpus being faithful, not defective. THE \
    CAPSTONE ITSELF CARRIED NO SCOPE LANGUAGE OF ANY KIND -- measured, zero \
    matches -- while its header said 'the framework's COMPLETE \
    machine-checked content', 'the substrate-as-TOE thesis made explicit', \
    and the sentence that matters: 'A referee can verify this via one #print \
    axioms command.' A CLEAN AXIOM BAR DOES NOT DISTINGUISH PROVED FROM TRUE \
    BY HOW THE ENCODING WAS DEFINED. REPAIRED AT THE CAUSE, not disclosed \
    elsewhere: an HONEST SCOPE block now sits in \
    PFFrameworkAbsoluteCapstone.lean itself carrying all four inherited \
    caveats, with the original wording and the original claims preserved and \
    nothing deleted. PROVED HERE so the caveats are citable at the \
    capstone's own level: (1) FOUR OF THE SIX Clay-Standards hold with NO \
    bundle hypothesis at all -- the upstream HONEST SCOPE sentence, in the \
    kernel; (2) therefore the headline needs THREE of the bundle's SEVEN \
    -- CORRECTED 2026-12-03 TO TWO: pnp_classes_distinct is PROVABLE, not \
    assumed, since ClassP != ClassNP is a theorem (the legacy InClassP \
    specification defect forces ClassP = {empty, univ}); see \
    entry_j3_pnp_correspondence and \
    J3PNPCorrespondence_2026_12_03.simultaneous_closure_from_two_fields -- \
    fields (simultaneous_closure_from_three_fields), and the two unused \
    content-bearing fields are NAMED: ns_bootstrap, the Leray-Hopf \
    local-to-global bootstrap, which appears nowhere in the corpus outside \
    its own declaration, and bsd_universal_bridge, the honest mathlib \
    MordellWeilRank = algebraicRankV4 bridge, used only in the section 5/6 \
    variants -- the remaining two fields are True by construction; (3) WHY \
    the BSD conjunct is unconditional, as a GENERAL LAW about encodings plus \
    its instantiation -- any encoding whose two rank projections are the \
    same function satisfies Clay_BSD_Standard by substitution, and \
    PF_BSDEncodingV4 sets both to manuscriptRankV4, so it is evidence about \
    that encoding and not about elliptic curves, which is exactly why the \
    UNUSED bsd_universal_bridge is the field that would give it content; (4) \
    the P-vs-NP conjunct IS ClassP != ClassNP, re-exported so the dependency \
    is real; (5) the anchor hypothesis is inert, the H4 theorem re-exported \
    at this level. ALSO CLOSED, AND THE HONEST VERDICT IS THAT THEY NEED \
    NOTHING: r302 and r303. r302 is a REPACKAGING module -- both theorems \
    take one ClayClosureBundleUniversal, destructure the \
    supreme-capstone-universal theorem, and assemble eleven projections into \
    a named structure; no new mathematics is claimed or asserted, and its \
    header says so. Its 'two alternative routes converge on the SAME output \
    structure' is explained by r303, which proves the structure is a \
    Subsingleton and states why in its own header: all 11 fields are \
    Prop-typed, so by Lean's definitional PROOF IRRELEVANCE any two \
    inhabitants agree. The convergence is automatic and r303 says so. Both \
    are also O-CIRC CLEAN per codex/OCIRC_MECHANICAL_2026-11-28.md -- 4 \
    theorems, 0 findings, 11 premises. WHAT THIS IS NOT: nothing in \
    (P1)-(P7) or (C1) is withdrawn, and four of the six Clay-Standards are \
    PROVED OUTRIGHT here. The composition is correct. What is withdrawn is \
    the READING that one #print axioms on that theorem certifies six Clay \
    discharges at the literal mathlib tier -- it does not, and no dependency \
    ever claimed it did; the capstone claimed it only by omission. Not a \
    claim that the V4/canonical encodings are worthless. ON THE AXIOM BARS: \
    clay_BSD_holds_when_rank_projections_coincide prints an EMPTY bar \
    because it is a substitution law over an arbitrary encoding with \
    natural-number rank projections, so no real number enters its statement \
    -- correct, and NOT the Prop := True signal, which is an empty bar on a \
    statement mentioning the reals. pnp_conjunct_is_equivalent_to_P_ne_NP \
    carries [propext, Quot.sound] without Classical.choice, inherited from \
    the equivalence it re-exports."
  obligation := PLift.up
    @PF.Referee.AbsoluteCapstoneInheritedScope.absolute_capstone_inherited_scope

/-- J2 answered: the alpha-to-sector edge exists and is a change of units.
    The zeta bridge is one member of a free one-parameter family. -/
def entry_j2_unit_change : ClaimEntry where
  id := "j2-alpha-sector-unit-change"
  source := "codex/UNIFIED_THEORY_PROOF_PROGRAM.md / 2026-12-02"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (J2 present but unit-change)"
  leanName :=
    "PF.Referee.J2UnitChange.j2_is_a_unit_change"
  statement := type_of%
    @PF.Referee.J2UnitChange.j2_is_a_unit_change
  note := "J2 (alpha -> sector) ANSWERED, and the program's own label was wrong in \
    BOTH directions. codex/UNIFIED_THEORY_PROOF_PROGRAM.md section 2 marks \
    J2 'narrative only'. THE EDGE EXISTS. MEASURED 2026-12-02 over 10,921 \
    PF/**/*.lean sources, comments stripped and statements separated from \
    proofs: 258 files name an alpha identifier; 94 theorem STATEMENTS name \
    an alpha identifier AND a standard object; 64 of those go through the \
    OPAQUE alpha_of_class (AlphaRealizationNoGo territory -- any realisation \
    on the canonical pair is EQUIVALENT to ClassP != ClassNP, so they carry \
    the no-go, not an edge); 30 carry a REAL alpha-value, across 13 files. \
    Compare H3, which ran the same test for the SUBSTRATE and found the \
    vocabularies never meet at all. J2 had never been run -- it is a \
    different edge. OF THE 30, most co-mention inside a CONJUNCTION whose \
    individual conjuncts do not relate the two: \
    bsd_rank_blind_universal_concordance quantifies over WeierstrassCurve in \
    (U1) and compares bsd_distinguished_eigenvalue to alpha_RH in (U3), and \
    NO conjunct holds both a curve and an alpha. Where an alpha-relation IS \
    a hypothesis to a sector conclusion -- wave57BSD_cascade_into_wave56BSD \
    takes (alpha_RH * alpha_NS = alpha_NS + alpha_BSD) -> \
    BSD_RankZero_E32a3_Statement -- the identity is PROVABLE (3/2 * 3pi/2 = \
    3pi/2 + 3pi/4, both 9pi/4), hence INERT by O-DET; this file proves both \
    the identity and the inertness. THE REAL EDGE IS IN \
    PF/QuantumGravity.lean, and it is genuine: riemannZeta 2 = alpha_QG^4/24 \
    and riemannZeta 4 = alpha_QG^8/1440 are correct non-vacuous theorems \
    about MATHLIB's riemannZeta. So J2 is NOT narrative only. BUT THE BRIDGE \
    IS A CHANGE OF UNITS, and the file's own docstring makes the J2 claim \
    this file refutes: 'the framework's QG sector (substrate-rigid alpha_QG \
    = sqrt(2pi)) ALGEBRAICALLY DETERMINES the RH sector's even-integer \
    zeta-values', and the three pi-built axes are 'structural \
    OVER-DETERMINATION ... their consistency is exactly the \
    substrate-rigidity of the alpha-skeleton'. PROVED HERE: (1) the bridge \
    CONTAINS NO ZETA -- alpha_QG^4/24 = pi^2/6 is an identity of reals, and \
    alpha_QG is DEFINED as Real.sqrt (2 * Real.pi), so the alpha side is \
    arithmetic while the zeta side is EULER's, in mathlib as \
    riemannZeta_two; the bridge factors as (a mathlib closed form) composed \
    with (an arithmetic identity) and neither factor mentions the substrate; \
    same for zeta(4) = pi^4/90. (2) THE FAMILY, and the parameter is FREE: \
    for EVERY c > 0, sqrt(c*pi) witnesses zeta(2) by the same identity, and \
    alpha_QG is merely the instance c = 2. (3) A COUNTERFEIT AXIS does the \
    same work -- sqrt(3*pi) witnesses zeta(2) exactly as well, so 'alpha_QG \
    determines zeta(2)' has precisely the content of 'sqrt(3pi) determines \
    zeta(2)', which is none; same shape as AlphaWebDegreesOfFreedom_r124's \
    one-parameter solution variety and as the alpha-peaks being lattice \
    points. (4) THE 'THREE-AXIS OVER-DETERMINATION' IS ONE FACT WITH THREE \
    SUBSTITUTIONS: for every r != 0, zeta(2) = (r*pi)^2/(6r^2); the three \
    'independent witnesses' are r = their own value, and their mutual \
    consistency is DIVISION, not rigidity. (5) DIRECTION: the corpus proves \
    zeta(2) = alpha_QG^4/24 AND alpha_QG^4 = 24*zeta(2) -- both are theorems \
    there -- and a determination is not symmetric with its own inverse; two \
    mutually derivable equalities are one fact in two notations, so 'alpha \
    determines zeta' cannot be read off them. THE VERDICT IS AN UPGRADE, NOT \
    A DEMOTION: J2's row should read 'PRESENT BUT UNIT-CHANGE', not \
    'narrative only'. The edge is machine-checked; what it carries is a \
    renaming. An alpha-value DEFINED as a multiple of a power of pi cannot \
    inform a pi-closed-form, because the closed form is what fixes the \
    constant. That is strictly more informative than 'narrative only' and \
    also a sharper negative: H3 found the substrate and the standard objects \
    never meet; J2 finds that where alpha-values and standard objects DO \
    meet, the meeting is an identity whose parameter is free. WHAT THIS IS \
    NOT: NOT a withdrawal of any theorem in PF/QuantumGravity.lean -- every \
    one is true, correctly proved, and zeta(2) = alpha_QG^4/24 is a pleasant \
    way to write Euler's result; the finding is about what such a theorem \
    can be EVIDENCE FOR. NOT a claim that the alpha-values are arbitrary -- \
    alpha_P and alpha_NP are IBM-Quantum measurements and entry_alpha_values \
    registers the set .posit. NOT a claim about J1 (closed negatively by \
    r332) or J3 (O-CORR)."
  obligation := PLift.up
    @PF.Referee.J2UnitChange.j2_is_a_unit_change

/-- J3 / O-CORR for the P-vs-NP sector: the Clay statement there is a theorem
    about a specification defect, and the faithful carrier is proper. -/
def entry_j3_pnp_correspondence : ClaimEntry where
  id := "j3-pnp-correspondence-and-classp-step-proper"
  source := "codex/UNIFIED_THEORY_PROOF_PROGRAM.md 3.3 / 2026-12-03"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (sector not faithful; ClassP_Step proper)"
  leanName :=
    "PF.Referee.J3PNPCorrespondence.j3_pnp_sector_status"
  statement := type_of%
    @PF.Referee.J3PNPCorrespondence.j3_pnp_sector_status
  note := "J3 / O-CORR FOR THE P-vs-NP SECTOR, and the program record's row for it \
    was WRONG. codex/UNIFIED_THEORY_PROOF_PROGRAM.md section 3.3 marks \
    P-vs-NP 'YES, apparently. Statement shape is faithful; needs a dedicated \
    audit of Machine/turingTimeComplexity.' THE AUDIT WAS ALREADY DONE, on \
    2026-10-08, in PF/TuringEncoding/InClassPRepair_2026_10_08.lean -- two \
    months before that row was written -- and its verdict is the opposite. \
    THE SECTOR'S CLAY STATEMENT IS A THEOREM, NOT A HYPOTHESIS. \
    Clay_PvsNP_Standard on PF_CanonicalComplexityEncoding is EQUIVALENT to \
    ClassP != ClassNP (the corpus states that biconditional itself), and \
    ClassP != ClassNP is proved outright with no hypothesis at \
    InClassPRepair_2026_10_08.lean:524, because the legacy InClassP carries \
    a SPECIFICATION DEFECT: its trailing-input clause (forall x c, M.accepts \
    (x ++ c) <-> M.accepts x) at x := [] forces the decider's accept \
    predicate to be CONSTANT, so legacy_ClassP_eq_pair gives ClassP = \
    {empty, univ}; Lfirst is in ClassNP and not in ClassP and the separation \
    follows in one line. The repair file's author said it plainly: 'the P != \
    NP statement is not merely about a proxy, it is a one-line consequence \
    of the specification defect. Nothing in the fractal-operator route is \
    doing any work.' O-CORR VERDICT FOR THIS SECTOR: NOT FAITHFUL -- ClassP \
    != ClassNP here is a fact about a mis-stated definition, not about \
    complexity classes. A CORRECTION TO THIS SESSION'S OWN WORK, two days \
    running: entry_absolute_capstone_scope said THREE of the bundle's seven \
    fields suffice and described pnp_classes_distinct as the P-vs-NP half \
    being ASSUMED. It is not assumed, it is PROVABLE, so TWO fields suffice, \
    and both survivors are RH residuals one of which \
    (HilbertPolyaProgramConjecture) its own definition site documents as \
    'PUBLISHED CONJECTURE; not a theorem'. The six-axis simultaneous closure \
    therefore reduces to: assume two RH residuals, get RH; the other five \
    axes are unconditional on their encodings. Proved here as \
    simultaneous_closure_from_two_fields. THE NEW MATHEMATICS, and it closes \
    the repair file's OWN named gap (2) ('so P is a nontrivial class is \
    EXHIBITED, NOT PROVED in the strong sense'): ClassP_Step IS A PROPER \
    SUBCLASS of the languages. The argument: (1) TM is COUNTABLE -- states \
    is a natural number and every other field is a function between finite \
    types, so TM injects into a sigma over n of finite fibres; (2) A \
    MACHINE'S LANGUAGE DOES NOT DEPEND ON ITS TIME BOUND, which is the \
    mathematical content and exactly what the legacy carrier could not \
    express -- halting states are FIXED POINTS of step, so once halted the \
    verdict is stable (run_of_le_halted), hence DecidesInTime M L T for any \
    admissible T forces L = langOf M where langOf M is the bound-free set of \
    accepted strings; the time bound CERTIFIES halting, it does not SELECT \
    the language; (3) therefore ClassP_Step is contained in the range of \
    langOf, a countable set of languages; (4) and Set BinString is \
    uncountable (2^aleph0 > aleph0 via Cardinal.cantor, with BinString \
    infinite by the all-zero strings), so ClassP_Step != univ and SOME \
    LANGUAGE IS NOT IN ClassP_Step. WHAT THIS DOES NOT SETTLE: it does NOT \
    bear on PvsNP_Step and brings it no closer -- the repair file's \
    deliberate silence there is correct and preserved, since properness of \
    ClassP_Step inside ALL languages is not separation of ClassP_Step from \
    ClassNP_Step. It does NOT name a language outside ClassP_Step: the \
    argument is CARDINALITY, not diagonalisation. Gap (3) of the repair file \
    (no reductions, no Cook-Levin, no complete problem) is untouched and \
    stays open. It withdraws NO theorem -- legacy_ClassP_ne_ClassNP and the \
    unconditional Clay P-vs-NP discharge are TRUE; what is added is that \
    they are true for a reason that is not complexity theory. And it does \
    NOT connect ClassP_Step to H_alpha, alpha_P = sqrt 2 or alpha_NP = phi + \
    1/4 -- that the faithful carrier is ALPHA-WEB-INDEPENDENT is its chief \
    virtue, and J2's verdict is why: the alpha layer reaches a sector only \
    by renaming."
  obligation := PLift.up
    @PF.Referee.J3PNPCorrespondence.j3_pnp_sector_status

/-- The three joins as one citable verdict, with the taxonomy of how each
    fails: unreachable antecedent, provable antecedent, provable consequent. -/
def entry_three_joins_settled : ClaimEntry where
  id := "three-joins-settled-with-failure-modes"
  source := "codex/UNIFIED_THEORY_PROOF_PROGRAM.md 2 / 2026-12-03"
  register := .proved
  inventoryStatus := "KERNEL-VERIFIED (all three joins, three failure modes)"
  leanName :=
    "PF.Referee.ThreeJoinsVerdict.three_joins_settled"
  statement := type_of%
    @PF.Referee.ThreeJoinsVerdict.three_joins_settled
  note := "THE THREE JOINS, AS ONE CITABLE VERDICT, AND THEY FAIL THREE DIFFERENT \
    WAYS. codex/UNIFIED_THEORY_PROOF_PROGRAM.md section 2 says 'THE THREE \
    MISSING JOINS J1, J2, J3 ARE THE WHOLE PROGRAM. Layers 1-4 each contain \
    real work. No edge between them is established in the kernel.' All three \
    are now settled, across three days and three modules; this is the single \
    citation point. THIS FILE'S OWN SCOPE FIRST, since the same session \
    documented compositions that dropped their parts' scope: sections 1-4 \
    are RE-EXPORTS, no new mathematics is claimed there, and every conjunct \
    is another file's theorem cited by name so deleting it breaks \
    compilation. The ONE new thing is the TAXONOMY. An implication carries \
    information only when its antecedent is not already settled -- \
    H3Resolution_2026_12_01 proves the general form, 'for all A Q, \
    Informative A Q implies not A', an informative edge REQUIRES AN \
    UNPROVABLE ANTECEDENT. Each join fails that test DIFFERENTLY. J1 \
    substrate -> alpha: THE ANTECEDENT IS UNREACHABLE. L5 (alpha_NS = \
    alpha_RH * pi) is the law that pins the alpha-web's last free parameter, \
    and r332 proves pi is not a ratio of substrate trace-range quantities -- \
    the identity is TRUE OF THE CHOSEN NUMERALS and UNREACHABLE from the \
    substrate's classifying invariant, which is r332's own phrase for \
    target-encoded; r124 supplies the other half, that without L5 the \
    eleven-invariant web is a one-parameter family, not a point. J2 alpha -> \
    sector: THE ANTECEDENT IS PROVABLE. The alpha-relations appearing as \
    premises to sector conclusions are identities among defined constants \
    (alpha_RH * alpha_NS = alpha_NS + alpha_BSD, both sides 9pi/4), hence \
    inert; and the one genuine alpha-to-standard-object bridge is a change \
    of units whose parameter is free. J3 encoding -> Clay: THE CONSEQUENT IS \
    PROVABLE. On the P-vs-NP encoding Clay_PvsNP_Standard IS ClassP != \
    ClassNP, and that holds outright because the legacy InClassP forces \
    ClassP = {empty, univ}; a conclusion that already holds cannot be \
    evidence for the route that reaches it. THREE FAILURE MODES -- \
    unreachable antecedent, provable antecedent, provable consequent -- and \
    they exhaust the ways a kernel-checked implication can carry no \
    information, which is why the program's 'no edge exists' is a VERDICT \
    and not a to-do list. the_three_modes_are_distinct exhibits rather than \
    asserts that no two of the blocking facts are the same proposition: one \
    is about pi and Z[1/3], one an identity among the alpha-values, one a \
    statement about languages. WHAT THIS DOES NOT SAY, AND IT MATTERS MOST \
    HERE. It does NOT say the mathematics is worthless, and the program \
    record says so first: 'The r331b endpoint is real unconditional \
    analysis. The substrate tower is a real construction. The negative \
    results are real theorems.' Add T_infinity_rigidity -- the substrate is \
    FORCED, NOT CHOSEN, Glimm UHF at 3^infinity, three-axiom bar, \
    O-CIRC-clean -- a genuine theorem inside Layer 1 untouched by any of \
    this. It does NOT say any join is IMPOSSIBLE: J1 is closed on the \
    substrate's K-THEORETIC ROUTE, the only route the corpus has, and a \
    substrate whose invariant range exceeds Z[1/3] is not excluded, merely \
    absent; J2's bridge EXISTS and is machine-checked, it is a renaming not \
    a nullity; J3's P-vs-NP sector has a FAITHFUL CARRIER ALREADY BUILT \
    (ClassP_Step, alpha-web-independent, now proved a proper subclass) and \
    five of six sectors could in principle be restated on standard objects, \
    which is exactly what O-CORR says. It retracts no theorem, renames \
    nothing, and touches no .tex. AND IT DOES NOT SETTLE SECTION 13: the \
    directive's success criterion is a closed Lean theorem that independent \
    foundations DETERMINE the common structure and sector interfaces, and \
    the three joins say no such edge is in the kernel today. WHETHER THAT \
    READING IS PUBLISHED, AND IN WHAT WORDS, IS PABLO'S ALONE -- this entry \
    records the measurement, not a decision."
  obligation := PLift.up
    @PF.Referee.ThreeJoinsVerdict.three_joins_settled

/-- The ledger. -/
def ledger : List ClaimEntry :=
  [ -- substrate layer
    entry_substrate_rigidity, entry_trace_unique, entry_pi_obstruction,
    entry_alpha_values, entry_alpha_identity,
    -- Riemann Hypothesis
    entry_hp_implies_rh, entry_rh_below_15, entry_rh_box_march,
    entry_positive_complete_oracle_refuted, entry_rh_chain_closed_both_ends,
    entry_rh_clay_capstone, entry_hardy_faithful, entry_rh_external,
    -- P vs NP
    entry_spectral_gap, entry_pnp_bridge, entry_ibm_coherence,
    -- Yang-Mills
    entry_wilson_rp_cont, entry_wilson_rp_l2, entry_ym_clay_capstone,
    entry_ym_massgap_refuted,
    -- Navier-Stokes
    entry_ns_vortex_all_n, entry_ns_clay_v4, entry_ns_route_a,
    entry_ns_steady_transport, entry_ns_encoding,
    -- Birch-Swinnerton-Dyer
    entry_bsd_rank0_a, entry_bsd_rank0_b, entry_bsd_rank_ge_one,
    entry_ch24_rank_registry, entry_bsd_rank_upper_engine,
    entry_bsd_rank_frontier_open, entry_bsd_rank_one_generator,
    entry_h3_settled, entry_h4_sweep,
    entry_aggregator_bundle_vacuity, entry_priority_discharge_vacuity,
    entry_wave56_cascade_collapse, entry_alpha_identity_family_status,
    entry_bsd_clay_v5, entry_bsd_heegner,
    -- Hodge
    entry_hodge_derham, entry_hodge_clay, entry_hodge_numeric_refutation,
    -- Poincare and Fermat
    entry_poincare_faithful, entry_poincare_encoding,
    entry_fermat_encoding, entry_fermat_n4_diff,
    -- substrate to observable, and consciousness
    entry_ternary_occupation, entry_cosmology_five,
    entry_ch2_threshold_empirical, entry_ch2_ceiling,
    -- the spine and the chapters the Clay block left out (2026-11-21, pass 2)
    entry_cantor_dimension,
    entry_ternary_net_axioms, entry_net_additivity, entry_net_finite_approx,
    entry_counter_rotation,
    entry_h3_origin, entry_sin_pi_ten,
    entry_substrate_noncomm, entry_substrate_closure,
    entry_two_anchor_zero_dof, entry_anchor_necessary,
    entry_invariants_independent, entry_five_way_falsifiability,
    entry_two_anchor_ns_leg_localized,
    entry_ch08_unformalised, entry_ch11_unformalised,
    entry_ch12_unformalised, entry_clinical_unformalised,
    entry_grothendieck_site_open, entry_grothendieck_weight_forced,
    entry_grothendieck_sheaf, entry_grothendieck_level,
    entry_grothendieck_level_sheaf, entry_odet_impossibility,
    entry_h1_ym_inhabitable, entry_grothendieck_j_fractal,
    entry_grothendieck_j_sheaf,
    entry_grothendieck_j_identified, entry_grothendieck_literal_degenerate,
    entry_grothendieck_level_algebra_obstructed,
    entry_grothendieck_limit_obstructed,
    entry_grothendieck_churn_glues,
    entry_grothendieck_pair_churn,
    entry_grothendieck_ch2_gate,
    entry_rh_external_bridge,
    entry_rigidity_family_status,
    entry_pnp_spectral_variational_input,
    entry_absolute_capstone_scope,
    entry_j2_unit_change,
    entry_j3_pnp_correspondence,
    entry_three_joins_settled ]

/-! ## §4 — The gates

These are what make coverage and pristineness *checkable* rather than
asserted. They are deliberately cheap, so they can run in CI. -/

/-- Coverage gate: the ledger has the expected number of entries. Bump
    this deliberately when an entry is added, so a silent deletion fails
    the build. -/
theorem ledger_coverage : ledger.length = 92 := rfl

/-- **The honesty gate.** Twelve of these forty-six entries are *not* in the
    `proved` register, and the type system has already forced each to
    discharge its own obligation — in particular the three `analogue`
    entries each exhibit, in the kernel, what the encoded claim is
    actually equivalent to.

    Stated per entry rather than by `List.filter` so that each row is a
    `rfl` on a concrete projection: a register changed in an entry
    breaks this theorem immediately, which is the point. -/
theorem ledger_registers :
    entry_substrate_rigidity.register = .proved ∧
    entry_pi_obstruction.register = .proved ∧
    entry_alpha_values.register = .posit ∧
    entry_alpha_identity.register = .proved ∧
    entry_poincare_faithful.register = .unstatable ∧
    entry_poincare_encoding.register = .analogue ∧
    entry_ns_encoding.register = .analogue ∧
    entry_fermat_encoding.register = .analogue ∧
    entry_fermat_n4_diff.register = .proved ∧
    entry_rh_external.register = .external ∧
    entry_grothendieck_site_open.register = .openStatement ∧
    entry_grothendieck_weight_forced.register = .proved ∧
    entry_grothendieck_sheaf.register = .proved ∧
    entry_grothendieck_level.register = .proved ∧
    entry_grothendieck_level_sheaf.register = .proved ∧
    entry_odet_impossibility.register = .proved ∧
    entry_h1_ym_inhabitable.register = .proved ∧
    entry_grothendieck_j_fractal.register = .proved ∧
    entry_grothendieck_j_sheaf.register = .proved ∧
    entry_grothendieck_j_identified.register = .proved ∧
    entry_grothendieck_literal_degenerate.register = .refuted ∧
    entry_grothendieck_level_algebra_obstructed.register = .refuted ∧
    entry_grothendieck_limit_obstructed.register = .refuted ∧
    entry_grothendieck_churn_glues.register = .proved ∧
    entry_grothendieck_pair_churn.register = .proved ∧
    entry_grothendieck_ch2_gate.register = .proved ∧
    entry_rh_external_bridge.register = .proved ∧
    entry_two_anchor_ns_leg_localized.register = .proved ∧
    entry_positive_complete_oracle_refuted.register = .refuted ∧
    entry_rh_chain_closed_both_ends.register = .proved ∧
    entry_ch24_rank_registry.register = .proved ∧
    entry_bsd_rank_upper_engine.register = .proved ∧
    entry_bsd_rank_frontier_open.register = .openStatement ∧
    entry_bsd_rank_one_generator.register = .proved ∧
    entry_h3_settled.register = .proved ∧
    entry_h4_sweep.register = .proved ∧
    entry_aggregator_bundle_vacuity.register = .proved ∧
    entry_priority_discharge_vacuity.register = .proved ∧
    entry_wave56_cascade_collapse.register = .proved ∧
    entry_alpha_identity_family_status.register = .proved ∧
    entry_rigidity_family_status.register = .proved ∧
    entry_pnp_spectral_variational_input.register = .proved ∧
    entry_absolute_capstone_scope.register = .proved ∧
    entry_j2_unit_change.register = .proved ∧
    entry_j3_pnp_correspondence.register = .proved ∧
    entry_three_joins_settled.register = .proved :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **★ The carriers, by `rfl`.**

    The most direct statement of what the `analogue` register is for. The
    type standing in for *smooth 3-manifolds* is `ℝ`; the types standing
    in for *velocity fields* and *initial data* are both `Unit`. Each is
    `rfl`.

    A reader who sees only `Clay_Poincare_Standard PF_PoincareEncoding`
    has to go and open the encoding to learn this. This theorem puts it
    where a grep will land. -/
theorem analogue_carriers_substituted :
    PF_PoincareEncoding.SmoothThreeManifold = ℝ ∧
    PF_NSEncodingSubstrate.Velocity = Unit ∧
    PF_NSEncodingSubstrate.InitialData = Unit :=
  ⟨rfl, rfl, rfl⟩

/-- The three `analogue` entries, with what each encoded claim reduces
    to, as a single citable record. This is the row a referee should be
    pointed at. -/
theorem analogue_entries_disclosed :
    (Clay_Poincare_Standard PF_PoincareEncoding
      ↔ (∑' n : ℕ, W_alpha_level (1 : ℝ) n = 3)) ∧
    (Clay_NavierStokes_Standard PF_NSEncodingSubstrate ↔ True) ∧
    (Standard_FermatLastTheorem_Standard PF_FermatEncoding ↔ True) :=
  ⟨clay_poincare_at_pf_encoding_iff, clay_standard_substrate_is_vacuous,
   standard_fermat_at_pf_encoding_iff⟩

#print axioms clay_poincare_at_pf_encoding_iff
#print axioms standard_fermat_at_pf_encoding_iff
#print axioms entry_substrate_rigidity
#print axioms entry_pi_obstruction
#print axioms entry_poincare_encoding
#print axioms entry_ns_encoding
#print axioms ledger_coverage
#print axioms ledger_registers
#print axioms analogue_entries_disclosed
#print axioms entry_grothendieck_site_open
#print axioms entry_grothendieck_weight_forced
#print axioms entry_grothendieck_sheaf
#print axioms entry_grothendieck_level
#print axioms entry_grothendieck_level_sheaf
#print axioms entry_odet_impossibility
#print axioms entry_h1_ym_inhabitable
#print axioms entry_grothendieck_j_fractal
#print axioms entry_grothendieck_j_sheaf
#print axioms entry_grothendieck_j_identified
#print axioms entry_grothendieck_literal_degenerate
#print axioms entry_grothendieck_level_algebra_obstructed
#print axioms entry_grothendieck_limit_obstructed
#print axioms entry_grothendieck_churn_glues
#print axioms entry_grothendieck_pair_churn
#print axioms entry_grothendieck_ch2_gate
#print axioms entry_rh_external_bridge
#print axioms entry_two_anchor_ns_leg_localized
#print axioms entry_positive_complete_oracle_refuted
#print axioms entry_rh_chain_closed_both_ends
#print axioms entry_ch24_rank_registry
#print axioms entry_bsd_rank_upper_engine
#print axioms entry_bsd_rank_frontier_open
#print axioms entry_bsd_rank_one_generator
#print axioms entry_h3_settled
#print axioms entry_h4_sweep
#print axioms entry_aggregator_bundle_vacuity
#print axioms entry_priority_discharge_vacuity
#print axioms entry_wave56_cascade_collapse
#print axioms entry_alpha_identity_family_status

end PF.Referee.BookClaimLedger
