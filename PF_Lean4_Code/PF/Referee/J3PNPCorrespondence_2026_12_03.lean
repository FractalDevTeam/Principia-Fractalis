/-
# J3 / O-CORR for the P-vs-NP sector, and `ClassP_Step` is a PROPER subclass

**Date**: 2026-12-03 (Legion). Third and last of the three joins.
`codex/UNIFIED_THEORY_PROOF_PROGRAM.md` §3.3 tabulates the correspondence
obligation sector by sector and marks P-vs-NP:

> "**YES, apparently.** Statement shape is faithful; needs a dedicated audit of
> `Machine`/`turingTimeComplexity`."

**That row is wrong, and the audit it asks for was already done** — on
2026-10-08, in `PF/TuringEncoding/InClassPRepair_2026_10_08.lean`, two months
before the row was written. This file states the verdict in the kernel and then
closes that file's own remaining gap.

## §3.3's row is wrong: the sector's Clay statement is a THEOREM

`Clay_PvsNP_Standard PF_CanonicalComplexityEncoding` is **equivalent** to
`ClassP ≠ ClassNP` (`Clay_PvsNP_Standard_at_canonical_iff_classes_distinct`, an
honest biconditional the corpus states itself). And `ClassP ≠ ClassNP` is
**proved outright**, with no hypothesis, at
`InClassPRepair_2026_10_08.lean:524` — because the legacy `InClassP` carries a
specification defect:

```lean
theorem legacy_accepts_const (M) (hinv : ∀ x c, M.accepts (x ++ c) ↔ M.accepts x) :
    ∀ s, M.accepts s ↔ M.accepts []          -- take x := [], use [] ++ c = c
theorem legacy_ClassP_eq_pair : ClassP = {∅, Set.univ}
```

The trailing-input clause at `x := []` forces the decider's accept predicate to
be **constant**, so `ClassP` has exactly two members. `Lfirst` (strings starting
with `1`) is in `ClassNP` and not in `ClassP`, and the separation follows in one
line. The repair file's author put it plainly:

> "the P≠NP statement is not merely about a proxy, it is a one-line consequence
> of the specification defect. Nothing in the fractal-operator route is doing
> any work."

**O-CORR verdict for this sector: NOT faithful.** `ClassP ≠ ClassNP` here is a
fact about a mis-stated definition, not about complexity classes. §1 records it
in the kernel.

## A correction to this session's own work, two days running

`AbsoluteCapstoneInheritedScope_2026_12_02` proved that three of
`SimultaneousClayClosureBundle`'s seven fields suffice, and described
`pnp_classes_distinct` as the P-vs-NP half being *assumed*. **It is not
assumed — it is provable.** §2 derives the full six-axis conclusion from
**two** fields, and both survivors are RH residuals, one of which
(`HilbertPolyaProgramConjecture`) its own definition site documents as
"PUBLISHED CONJECTURE; not a theorem". So the six-axis simultaneous closure
reduces to: *assume two RH residuals, get RH; the other five axes are
unconditional on their encodings.*

## §3 — the new mathematics: `ClassP_Step` is a proper subclass

The repair file also supplies the **faithful** carrier — a real machine model
with time *derived* rather than a free field, `CertBlind` as a condition on the
program, `IsPolyBound f := ∃ c k, f n ≤ c(n+1)^k` (fixing the legacy
`T 0 = 0` bug), and a textbook Cook-1971 `VerifiesInTime`. It proves
`ClassP_Step ⊆ ClassNP_Step`, exhibits `Lfirst ∈ ClassP_Step`, and leaves
`PvsNP_Step` **deliberately open** ("No theorem in this file bears on it").
It also names its own remaining gap (2):

> "So 'P is a nontrivial class' is **exhibited, not proved in the strong
> sense**."

§3 closes that gap. The argument:

1. **`TM` is countable.** `states : ℕ` and every other field is a function
   between finite types, so `TM` injects into `Σ n : ℕ, TMData n` with each
   fibre finite.
2. **A machine's language does not depend on its time bound** — this is the
   mathematical content, and it is exactly what the legacy carrier could not
   express. Halting states are *fixed points* of `step`, so once halted the
   verdict is stable (`run_of_le_halted`); hence if `DecidesInTime M L T` holds
   for any admissible `T`, then `L = langOf M` where
   `langOf M = {x | ∃ t, M halted after t ∧ verdict = true}`. The time bound
   **certifies** halting; it does not **select** the language.
3. Therefore `ClassP_Step ⊆ Set.range langOf`, a countable set of languages.
4. `Set BinString` is uncountable (`2^ℵ₀ > ℵ₀`, via `Cardinal.cantor`), so
   `ClassP_Step ≠ Set.univ`: **some language is not in `ClassP_Step`**.

## What this does NOT settle

It does **not** bear on `PvsNP_Step`, and nothing here brings it closer. The
repair file's deliberate silence on that is correct and is preserved: properness
of `ClassP_Step` inside *all* languages is not separation of `ClassP_Step` from
`ClassNP_Step`.

It does **not** give a *named* language outside `ClassP_Step` — the argument is
cardinality, not diagonalisation, so it is non-constructive in that specific
sense. Gap (3) of the repair file (no reductions, no Cook–Levin, no complete
problem) is untouched and stays open.

It does **not** withdraw any theorem. `legacy_ClassP_ne_ClassNP` and the
unconditional Clay-P-vs-NP discharge are *true*; what §1 adds is that they are
true for a reason that is not complexity theory.

It does **not** connect `ClassP_Step` to `H_α`, `α_P = √2` or `α_NP = φ + 1/4`.
That the faithful carrier is **α-web-independent is its chief virtue**, and
[[J2]]'s verdict is why: the α-layer reaches a sector only by renaming.

ADDITIVE ONLY. Nothing renamed, reproved or weakened.
-/
import PF.TuringEncoding.InClassPRepair_2026_10_08
import PF.Referee.PNPCanonicalEncoding
import PF.Referee.AbsoluteCapstoneInheritedScope_2026_12_02
import Mathlib.Data.Set.Countable
import Mathlib.Data.Countable.Basic
import Mathlib.SetTheory.Cardinal.Basic

namespace PF.Referee.J3PNPCorrespondence

open PrincipiaTractalis.TuringEncoding
open PrincipiaTractalis.TuringEncoding.Repair20261008

/-! ## §1 — The sector's Clay statement is a theorem, not a hypothesis -/

/-- **The legacy separation, re-exported** so the dependency is real: deleting
    `InClassPRepair_2026_10_08` breaks this file. -/
theorem legacy_classes_distinct_without_hypothesis : ClassP ≠ ClassNP :=
  legacy_ClassP_ne_ClassNP

/-- **★ The P-vs-NP sector's Clay statement holds with NO hypothesis.** So
    `Clay_PvsNP_Standard` on the canonical encoding is not a conditional
    discharge of anything — it is a consequence of `ClassP = {∅, univ}`. -/
theorem clay_pnp_at_canonical_is_unconditional :
    PF.Referee.StandardClayStatements.Clay_PvsNP_Standard
      PF.Referee.PNPCanonicalEncoding.PF_CanonicalComplexityEncoding :=
  PF.Referee.PNPCanonicalEncoding.Clay_PvsNP_Standard_at_canonical_iff_classes_distinct.mpr
    legacy_ClassP_ne_ClassNP

/-- And therefore the bundle field that advertises it is inert: implying it adds
    nothing, because it already holds. -/
theorem pnp_bundle_field_is_inert (Q : Prop) :
    ((ClassP ≠ ClassNP) → Q) ↔ Q :=
  ⟨fun h => h legacy_ClassP_ne_ClassNP, fun q _ => q⟩

/-! ## §2 — So TWO bundle fields suffice, not three

Correcting `AbsoluteCapstoneInheritedScope_2026_12_02`, which needed three. The
third was `pnp_classes_distinct`, and §1 supplies it. Both survivors are RH
residuals. -/

theorem simultaneous_closure_from_two_fields
    (h_mayer : PrincipiaTractalis.Mayer1991TransferOperatorFormalization.Mayer1991_SymmetricQuotientHasZetaSpectrum)
    (h_hp : PrincipiaTractalis.HilbertPolyaIdentificationPrecise.HilbertPolyaProgramConjecture) :
    PF.Referee.StandardClayStatements.Clay_RiemannHypothesis_Standard
    ∧ PF.Referee.StandardClayStatements.Clay_PvsNP_Standard
      PF.Referee.PNPCanonicalEncoding.PF_CanonicalComplexityEncoding
    ∧ PF.Referee.StandardClayStatements.Clay_NavierStokes_Standard
      PF.NavierStokes.NS3DRegularitySolutionV4.PF_NS3DEncodingV4
    ∧ PF.Referee.StandardClayStatements.Clay_YangMillsMassGap_Standard
      PrincipiaTractalis.YM_ContinuumWightmanV4.PF_YMEncodingV4
    ∧ PF.Referee.StandardClayStatements.Clay_BSD_Standard
      PF.Referee.BSDCapstoneTypedBridgeV4.PF_BSDEncodingV4
    ∧ PF.Referee.StandardClayStatements.Clay_Hodge_Standard
      PrincipiaTractalis.AlgebraicGeometry.Voisin2007GeneralQuinticPrecision.PF_HodgeEncoding_FullGeneral :=
  PF.Referee.AbsoluteCapstoneInheritedScope.simultaneous_closure_from_three_fields
    h_mayer h_hp legacy_ClassP_ne_ClassNP

/-! ## §3 — `ClassP_Step` is a proper subclass

Closing gap (2) of `InClassPRepair_2026_10_08`. -/

/-! ### §3.1 — the alphabets are finite -/

instance : Fintype Sym :=
  ⟨{Sym.blank, Sym.zero, Sym.one}, by intro x; cases x <;> simp⟩

instance : Fintype Dir :=
  ⟨{Dir.left, Dir.right, Dir.stay}, by intro x; cases x <;> simp⟩

/-! ### §3.2 — `TM` is countable -/

/-- The payload of a `TM` with `n` states: every field is a function between
    finite types. -/
abbrev TMData (n : ℕ) : Type :=
  Fin n × (Fin n → Bool) × (Fin n → Bool) ×
    (Fin n → Sym → Sym → Fin n × Sym × Dir × Dir)

instance (n : ℕ) : Countable (TMData n) := Finite.to_countable

/-- Flatten a machine into its state count and payload. -/
def tmEncode (M : TM) : Σ n : ℕ, TMData n :=
  ⟨M.states, M.start, M.halt, M.acc, M.tr⟩

theorem tmEncode_injective : Function.Injective tmEncode := by
  rintro ⟨s1, st1, h1, a1, t1⟩ ⟨s2, st2, h2, a2, t2⟩ h
  simp only [tmEncode, Sigma.mk.injEq] at h
  obtain ⟨rfl, h'⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
  rfl

instance : Countable TM := tmEncode_injective.countable

/-! ### §3.3 — a machine's language does not depend on its time bound

This is the mathematical content. Halting states are fixed points of `step`, so
the verdict is stable after halting; the time bound therefore **certifies**
halting and does not **select** the language. -/

/-- The language a machine decides, defined without reference to any bound. -/
def langOf (M : TM) : Language :=
  {x : BinString | ∃ t : ℕ, M.haltedAfter t x [] ∧ M.verdict t x [] = true}

/-- **★ Any admissible bound gives the same language.** -/
theorem decides_langOf {M : TM} {L : Language} {T : ℕ → ℕ}
    (hD : DecidesInTime M L T) : L = langOf M := by
  ext x
  constructor
  · intro hx
    exact ⟨T (binLength x), (hD x).1, (hD x).2.mp hx⟩
  · rintro ⟨t, ht_halt, ht_acc⟩
    refine (hD x).2.mpr ?_
    rcases le_total t (T (binLength x)) with hle | hle
    · have e : M.run (T (binLength x)) (M.initCfg x []) = M.run t (M.initCfg x []) :=
        TM.run_of_le_halted hle ht_halt
      unfold TM.verdict at *
      rw [e]; exact ht_acc
    · have e : M.run t (M.initCfg x []) = M.run (T (binLength x)) (M.initCfg x []) :=
        TM.run_of_le_halted hle (hD x).1
      unfold TM.verdict at *
      rw [e] at ht_acc; exact ht_acc

/-! ### §3.4 — hence countable, hence proper -/

theorem classP_step_subset_range : ClassP_Step ⊆ Set.range langOf := by
  rintro L ⟨M, T, _hT, _hb, hD⟩
  exact ⟨M, (decides_langOf hD).symm⟩

theorem classP_step_countable : ClassP_Step.Countable :=
  (Set.countable_range langOf).mono classP_step_subset_range

/-- `BinString` is infinite: the all-zero strings have distinct lengths. -/
instance : Infinite BinString :=
  Infinite.of_injective (fun n : ℕ => List.replicate n BinSymbol.zero)
    (fun a b hab => by simpa using congrArg List.length hab)

/-- There are uncountably many languages: `2 ^ ℵ₀ > ℵ₀`. -/
theorem not_countable_language : ¬ Countable (Set BinString) := by
  intro h
  have h1 : Cardinal.mk (Set BinString) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr h
  rw [Cardinal.mk_set] at h1
  have h2 : Cardinal.aleph0 ≤ Cardinal.mk BinString :=
    Cardinal.infinite_iff.mp inferInstance
  have h3 : (2 : Cardinal) ^ Cardinal.aleph0 ≤ (2 : Cardinal) ^ Cardinal.mk BinString :=
    Cardinal.power_le_power_left (by norm_num) h2
  exact absurd (h3.trans h1) (not_le.mpr (Cardinal.cantor Cardinal.aleph0))

/-- **★★ `ClassP_Step` is a PROPER subclass of the languages.** Gap (2) of
    `InClassPRepair_2026_10_08` closed: nontriviality is now proved, not
    exhibited. -/
theorem classP_step_proper : ClassP_Step ≠ Set.univ := by
  intro h
  have hc : (Set.univ : Set Language).Countable := h ▸ classP_step_countable
  exact not_countable_language (Set.countable_univ_iff.mp hc)

/-- The same fact as an existence statement. -/
theorem exists_language_outside_classP_step : ∃ L : Language, L ∉ ClassP_Step := by
  by_contra hcon
  push_neg at hcon
  exact classP_step_proper (Set.eq_univ_of_forall hcon)

/-! ## §4 — J3's P-vs-NP row as one citable statement -/

theorem j3_pnp_sector_status :
    -- the sector's Clay statement needs no hypothesis,
    (PF.Referee.StandardClayStatements.Clay_PvsNP_Standard
        PF.Referee.PNPCanonicalEncoding.PF_CanonicalComplexityEncoding)
    -- because the legacy classes are separated outright,
    ∧ (ClassP ≠ ClassNP)
    -- the legacy P has exactly two members,
    ∧ (ClassP = {∅, Set.univ})
    -- the faithful carrier is a proper subclass,
    ∧ (ClassP_Step ≠ Set.univ)
    -- and it still satisfies P ⊆ NP.
    ∧ (ClassP_Step ⊆ ClassNP_Step) :=
  ⟨clay_pnp_at_canonical_is_unconditional,
   legacy_ClassP_ne_ClassNP,
   legacy_ClassP_eq_pair,
   classP_step_proper,
   ClassP_Step_subset_ClassNP_Step⟩

#print axioms legacy_classes_distinct_without_hypothesis
#print axioms clay_pnp_at_canonical_is_unconditional
#print axioms pnp_bundle_field_is_inert
#print axioms simultaneous_closure_from_two_fields
#print axioms tmEncode_injective
#print axioms decides_langOf
#print axioms classP_step_countable
#print axioms not_countable_language
#print axioms classP_step_proper
#print axioms exists_language_outside_classP_step
#print axioms j3_pnp_sector_status

end PF.Referee.J3PNPCorrespondence
