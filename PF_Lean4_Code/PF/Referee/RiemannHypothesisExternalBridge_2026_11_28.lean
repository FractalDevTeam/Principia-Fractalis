/-
# PF.Referee.RHExternalBridge — the external-RH to corpus-RH bridge

**r-tag: 2026-11-28 external RH bridge.**

## SCOPE — read this before citing anything in this file

This module makes **NO claim that the Riemann Hypothesis is proved here.**
Not one theorem below has `RiemannHypothesis` as a conclusion from nothing.
Every theorem in this file is an **implication** whose antecedent is
mathlib's own `RiemannHypothesis` predicate
(`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`), carried as a hypothesis.

What the module does is exactly one thing, and it has mathematical content
only in the first theorem:

  * it proves that mathlib's `RiemannHypothesis` — the strictly stronger,
    excluded-zeros form — **implies** the corpus's critical-strip predicate
    `PrincipiaTractalis.RiemannHypothesis` (`PF/SpectralBijection.lean`), and
  * it propagates that implication to every Prop in this corpus that is
    definitionally `PrincipiaTractalis.RiemannHypothesis`, or that is an
    implication with `PrincipiaTractalis.RiemannHypothesis` as its conclusion.

The consequence for the corpus is **not** that RH is discharged. It is that
the corpus's RH-conditional theorems stop being conditional on an *open
conjecture* and become conditional on the *statement of an externally
verified theorem*. That is a change in the character of the hypothesis, not
in its presence. The hypothesis is still visible in every signature.

### Why the hypothesis form, and not an import

An external Lean 4 library (Alpoege + Claude, announced 2026-11-20;
certification by the Lean FRO and the Mathlib Initiative announced
2026-11-21) establishes **mathlib's own** `RiemannHypothesis`, with the
statement matched against mathlib's predicate by two independent tools. That
library depends on Mathlib but **is not merged into mathlib**. This corpus
pins mathlib at `eed770a4` (2025-09-15); that pin predates the external
library and cannot import it. Therefore the hypothesis form here is
**deliberate**, not a hedge: it is the only form available at the pin, and it
is the form that stays correct whether or not the external library is ever
merged.

### What is NOT established about the external result

No complete human-readable mathematical account of the external proof has
been published. This module therefore asserts nothing about the external
proof's correctness, only about what follows **if** its statement holds. A
referee who rejects the external result loses nothing in this corpus: every
theorem here degrades to the RH-conditional statement the corpus already had.

### Rigor conditions actually enforced here

  * `set_option autoImplicit false` — no silent fresh type variables.
  * `theorem` throughout, never `lemma`.
  * no proof gaps, no kernel-bypassing evaluation, no project axiom, no `Prop := True`.
  * `#check @` and `#print axioms` for every theorem at the foot of the file;
    all must report exactly `[propext, Classical.choice, Quot.sound]`.

## The two predicates and why they differ

mathlib (`RiemannZeta.lean`):

  `forall (s : C) (_ : riemannZeta s = 0) (_ : not exists n : N, s = -2 * (n + 1))`
  `  (_ : s != 1), s.re = 1 / 2`

PF (`PF/SpectralBijection.lean`):

  `forall s : C, 0 < s.re -> s.re < 1 -> riemannZeta s = 0 -> s.re = 1/2`

mathlib's is **strictly stronger**: it constrains every zero that is not a
trivial zero and not the pole, including zeros with `s.re <= 0` or
`s.re >= 1`, whereas PF's constrains only zeros strictly inside the critical
strip. So the bridge direction mathlib ==> PF is the one that can be proved,
and it is the one proved here; the converse is NOT claimed and is NOT in this
file.

The proof of the forward direction is the only non-bookkeeping step: given a
strip zero `s`, `0 < s.re` rules out `s = -2 * (n + 1)` (whose real part is
`-2 * (n + 1) <= -2 < 0`) and `s.re < 1` rules out `s = 1`.

## Source anchors

  * `PF/SpectralBijection.lean` — `PrincipiaTractalis.RiemannHypothesis`.
  * `PF/Referee/StandardClayStatements.lean` —
    `Clay_RiemannHypothesis_Standard`, defined to be the PF predicate.
  * `PF/UnifiedTheoryPremiseAudit_r333.lean` — `clay_rh_standard_is_literal_RH`
    proves by `rfl` that the Clay-standard contract IS the literal
    critical-strip statement on mathlib's `riemannZeta`.
  * `PF/Analytic/UnifiedClayClosureViaBombieri2000ClayOfficialRH_r294.lean` —
    `Bombieri2000_ClayOfficialRH_Hypothesis`, definitionally the PF predicate
    (`bombieri2000_iff_rh`, `Iff.rfl`).
  * `PF/Analytic/UnifiedClayClosureViaRouteBSpecificXiAndRiemann1859AndFullPinning_r289.lean`
    — `Riemann1859_CriticalLineHypothesis`, definitionally the PF predicate.
  * `PF/Analytic/RH_ClayLiteralClosureAttempt.lean` —
    `LiteralClayRiemannHypothesis`, the unfolded critical-strip form.
  * `PF/Analytic/HilbertPolyaIdentificationPositive.lean` —
    `HilbertPolyaProgramConjecture_Positive`, an implication *into* RH.
  * `PF/Analytic/HilbertPolyaIdentificationPrecise.lean` —
    `HilbertPolyaProgramConjecture`, an implication *into* RH.
  * `PF/Analytic/HilbertPolyaProgram_Substrate_Anchors.lean` —
    `PublishedHPProgramImplicationContent`, an implication *into* RH.
  * `PF/NumberTheory/SmaleProblemsFrameworkAttack.lean` —
    `Smale_1_StructuralReductionInFramework`, a disjunction with the
    Clay-standard contract as its left disjunct.
-/

import Mathlib.NumberTheory.LSeries.RiemannZeta
import PF.Referee.StandardClayStatements
import PF.Analytic.UnifiedClayClosureViaBombieri2000ClayOfficialRH_r294
import PF.Analytic.RH_ClayLiteralClosureAttempt
import PF.Analytic.HilbertPolyaProgram_Substrate_Anchors
import PF.NumberTheory.SmaleProblemsFrameworkAttack

set_option autoImplicit false

namespace PF.Referee.RHExternalBridge

/-! ## Section 1 — the bridge: mathlib's RH implies PF's RH

The one theorem in this file with mathematical content. Everything after it is
definitional propagation.
-/

/-- **`mathlib_RH_implies_PF_RH`** — mathlib's `RiemannHypothesis` implies the
corpus's `PrincipiaTractalis.RiemannHypothesis`.

mathlib's predicate excludes the trivial zeros `-2 * (n + 1)` and the pole
`s = 1` by hypothesis; PF's restricts to the open critical strip
`0 < Re s < 1`. The strip bounds discharge both of mathlib's side conditions:

  * if `s = -2 * (n + 1)` then `Re s = -2 * (n + 1) <= -2`, contradicting
    `0 < Re s`;
  * if `s = 1` then `Re s = 1`, contradicting `Re s < 1`.

Hence mathlib's form is strictly stronger and transfers. The converse is not
claimed anywhere in this file. -/
theorem mathlib_RH_implies_PF_RH
    (h : _root_.RiemannHypothesis) :
    PrincipiaTractalis.RiemannHypothesis := by
  intro s hlo hhi hzero
  refine h s hzero ?_ ?_
  · rintro ⟨n, rfl⟩
    have : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at hlo
    have hn : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · rintro rfl
    simp at hhi

/-! ## Section 2 — the definitionally-RH family

Each Prop below is *definitionally* `PrincipiaTractalis.RiemannHypothesis`
(or its unfolded body). The corpus already records each identity by `rfl` or
`Iff.rfl` at the cited site; the theorems here are the composition of that
identity with Section 1's bridge. They are therefore one-liners by design —
the content is in `mathlib_RH_implies_PF_RH`, and the point of restating them
is that each *named* corpus Prop now has a direct discharge from the external
statement, citable without the reader having to chase a definitional unfold.
-/

/-- **`mathlib_RH_implies_clay_standard`** — the Clay-standard RH contract
(`PF/Referee/StandardClayStatements.lean`) from mathlib's RH.

`Clay_RiemannHypothesis_Standard` is *defined* to be
`PrincipiaTractalis.RiemannHypothesis`, and r333's
`clay_rh_standard_is_literal_RH` proves by `rfl` that it is the literal
critical-strip statement on mathlib's `riemannZeta`. So this is the bridge
composed with a definitional identity. -/
theorem mathlib_RH_implies_clay_standard
    (h : _root_.RiemannHypothesis) :
    PF.Referee.StandardClayStatements.Clay_RiemannHypothesis_Standard :=
  mathlib_RH_implies_PF_RH h

/-- **`mathlib_RH_implies_bombieri2000_clay_official`** — the Clay Institute
official-statement named form (r294) from mathlib's RH.

`Bombieri2000_ClayOfficialRH_Hypothesis` is definitionally
`PrincipiaTractalis.RiemannHypothesis`; r294's own `bombieri2000_iff_rh` is
`Iff.rfl`. -/
theorem mathlib_RH_implies_bombieri2000_clay_official
    (h : _root_.RiemannHypothesis) :
    PrincipiaTractalis.UnifiedClayClosureViaBombieri2000ClayOfficialRH.Bombieri2000_ClayOfficialRH_Hypothesis :=
  mathlib_RH_implies_PF_RH h

/-- **`mathlib_RH_implies_riemann1859_critical_line`** — the Riemann 1859
historical named form (r289) from mathlib's RH.

`Riemann1859_CriticalLineHypothesis` is definitionally
`PrincipiaTractalis.RiemannHypothesis`; r294's `bombieri2000_iff_riemann1859`
is `Iff.rfl`. -/
theorem mathlib_RH_implies_riemann1859_critical_line
    (h : _root_.RiemannHypothesis) :
    PrincipiaTractalis.UnifiedClayClosureViaRouteBSpecificXiAndRiemann1859AndFullPinning.Riemann1859_CriticalLineHypothesis :=
  mathlib_RH_implies_PF_RH h

/-- **`mathlib_RH_implies_literal_clay_RH`** — the literal Clay form
(`PF/Analytic/RH_ClayLiteralClosureAttempt.lean`) from mathlib's RH.

`LiteralClayRiemannHypothesis` is written out as the critical-strip statement
rather than by reference, so it is the *unfolded* body of
`PrincipiaTractalis.RiemannHypothesis`; that file's
`LiteralClayRiemannHypothesis_iff_RH` is `Iff.rfl`. -/
theorem mathlib_RH_implies_literal_clay_RH
    (h : _root_.RiemannHypothesis) :
    PrincipiaTractalis.RH_ClayLiteralClosureAttempt.LiteralClayRiemannHypothesis :=
  mathlib_RH_implies_PF_RH h

/-! ## Section 3 — Props that are implications *into* RH

These are not definitionally RH. Each has the shape `A -> RiemannHypothesis`
for some framework antecedent `A`, so RH discharges them by discarding `A`:
`fun _ => bridge h`. This is exactly the step the 2026-11-28 O-CIRC repair
identified as the one genuine (non-circular) consequence of the RH residual
inside r294's consequences capstone — there it was conditional on RH as a
corpus residual; here the same step is conditional on the external statement
instead.
-/

/-- **`mathlib_RH_implies_hilbert_polya_program_positive`** — the published
Hilbert-Polya program conjecture, upper-half-plane convention
(`PF/Analytic/HilbertPolyaIdentificationPositive.lean`), from mathlib's RH.

`HilbertPolyaProgramConjecture_Positive` is
`PF_T3SymIsHilbertPolyaOperator_Positive -> RiemannHypothesis`, an
implication and **not** definitionally RH. RH discharges it by ignoring the
operator-identification antecedent. -/
theorem mathlib_RH_implies_hilbert_polya_program_positive
    (h : _root_.RiemannHypothesis) :
    PrincipiaTractalis.HilbertPolyaIdentificationPositive.HilbertPolyaProgramConjecture_Positive :=
  fun _ => mathlib_RH_implies_PF_RH h

/-- **`mathlib_RH_implies_hilbert_polya_program`** — the published
Hilbert-Polya program conjecture, precise form
(`PF/Analytic/HilbertPolyaIdentificationPrecise.lean`), from mathlib's RH.

`HilbertPolyaProgramConjecture` is
`PF_T3SymIsHilbertPolyaOperator -> RiemannHypothesis`. Same shape, different
antecedent (no positivity convention). -/
theorem mathlib_RH_implies_hilbert_polya_program
    (h : _root_.RiemannHypothesis) :
    PrincipiaTractalis.HilbertPolyaIdentificationPrecise.HilbertPolyaProgramConjecture :=
  fun _ => mathlib_RH_implies_PF_RH h

/-- **`mathlib_RH_implies_published_hp_program_content`** — the
substrate-anchor capsule form of the same published content
(`PF/Analytic/HilbertPolyaProgram_Substrate_Anchors.lean`) from mathlib's RH.

`PublishedHPProgramImplicationContent` is literally
`PF_T3SymIsHilbertPolyaOperator_Positive -> RiemannHypothesis`, i.e. the same
Prop as `HilbertPolyaProgramConjecture_Positive` under a second name (that
file's `published_hp_program_implication_iff_conjecture_positive` is
`Iff.rfl`). Recorded separately because the two names are cited at different
referee surfaces. -/
theorem mathlib_RH_implies_published_hp_program_content
    (h : _root_.RiemannHypothesis) :
    PrincipiaTractalis.HilbertPolyaProgram_Substrate_Anchors.PublishedHPProgramImplicationContent :=
  fun _ => mathlib_RH_implies_PF_RH h

/-! ## Section 4 — the one disjunction

Recorded for completeness of the sweep, and explicitly **not** as a
strengthening: see the docstring.
-/

/-- **`mathlib_RH_implies_smale_1_structural_reduction`** — Smale Problem 1's
framework reduction (`PF/NumberTheory/SmaleProblemsFrameworkAttack.lean`) from
mathlib's RH, via the left disjunct.

**This adds no strength.** `Smale_1_StructuralReductionInFramework` is
`Clay_RiemannHypothesis_Standard or NamedExistsBound`, and that file already
proves it UNCONDITIONALLY as `Or.inr named_exists_bound_holds` (the right
disjunct is `exists n : N, n >= 1`). The theorem here is recorded only so the
sweep over Props discharged by RH is complete and auditable; the
unconditional `smale_1_structural_substrate` remains the citable form and is
strictly stronger than this one. Nothing downstream should cite this in
preference to it. -/
theorem mathlib_RH_implies_smale_1_structural_reduction
    (h : _root_.RiemannHypothesis) :
    PF.NumberTheory.SmaleProblemsFrameworkAttack.Smale_1_StructuralReductionInFramework :=
  Or.inl (mathlib_RH_implies_clay_standard h)

/-! ## Section 5 — the citable bundle -/

/-- **★ `mathlib_RH_discharges_corpus_RH_family` ★** — the single citable
theorem of this module.

From mathlib's `RiemannHypothesis` as a hypothesis, every Prop in this corpus
that is definitionally the critical-strip RH, or that is an implication whose
conclusion is the critical-strip RH, holds simultaneously.

Conjuncts, in order:

  1. `PrincipiaTractalis.RiemannHypothesis` — the corpus predicate.
  2. `Clay_RiemannHypothesis_Standard` — the typed Clay contract.
  3. `Bombieri2000_ClayOfficialRH_Hypothesis` — Clay-official named form.
  4. `Riemann1859_CriticalLineHypothesis` — Riemann 1859 named form.
  5. `LiteralClayRiemannHypothesis` — the unfolded literal form.
  6. `HilbertPolyaProgramConjecture_Positive` — HP program, positive form.
  7. `HilbertPolyaProgramConjecture` — HP program, precise form.
  8. `PublishedHPProgramImplicationContent` — HP program, anchor capsule.

`Smale_1_StructuralReductionInFramework` is deliberately **omitted** from the
bundle: it is already unconditional in the corpus, so including it here would
present a strictly weaker statement under a bundle name. See
`mathlib_RH_implies_smale_1_structural_reduction`.

**Scope restated, because this is the theorem that will be cited.** The
hypothesis is not discharged in this corpus. This theorem says: *if* the
statement that the external library proves holds, *then* these eight corpus
Props hold. It does not say they hold. -/
theorem mathlib_RH_discharges_corpus_RH_family
    (h : _root_.RiemannHypothesis) :
    PrincipiaTractalis.RiemannHypothesis ∧
    PF.Referee.StandardClayStatements.Clay_RiemannHypothesis_Standard ∧
    PrincipiaTractalis.UnifiedClayClosureViaBombieri2000ClayOfficialRH.Bombieri2000_ClayOfficialRH_Hypothesis ∧
    PrincipiaTractalis.UnifiedClayClosureViaRouteBSpecificXiAndRiemann1859AndFullPinning.Riemann1859_CriticalLineHypothesis ∧
    PrincipiaTractalis.RH_ClayLiteralClosureAttempt.LiteralClayRiemannHypothesis ∧
    PrincipiaTractalis.HilbertPolyaIdentificationPositive.HilbertPolyaProgramConjecture_Positive ∧
    PrincipiaTractalis.HilbertPolyaIdentificationPrecise.HilbertPolyaProgramConjecture ∧
    PrincipiaTractalis.HilbertPolyaProgram_Substrate_Anchors.PublishedHPProgramImplicationContent :=
  ⟨mathlib_RH_implies_PF_RH h,
   mathlib_RH_implies_clay_standard h,
   mathlib_RH_implies_bombieri2000_clay_official h,
   mathlib_RH_implies_riemann1859_critical_line h,
   mathlib_RH_implies_literal_clay_RH h,
   mathlib_RH_implies_hilbert_polya_program_positive h,
   mathlib_RH_implies_hilbert_polya_program h,
   mathlib_RH_implies_published_hp_program_content h⟩

/-! ## Section 6 — signatures and axiom audit

Every theorem in the module. All `#print axioms` lines must report exactly
`[propext, Classical.choice, Quot.sound]` — no project axiom, no the proof-gap axiom,
no `Lean.ofReduceBool` (which kernel-bypassing evaluation would introduce).
-/

#check @mathlib_RH_implies_PF_RH
#check @mathlib_RH_implies_clay_standard
#check @mathlib_RH_implies_bombieri2000_clay_official
#check @mathlib_RH_implies_riemann1859_critical_line
#check @mathlib_RH_implies_literal_clay_RH
#check @mathlib_RH_implies_hilbert_polya_program_positive
#check @mathlib_RH_implies_hilbert_polya_program
#check @mathlib_RH_implies_published_hp_program_content
#check @mathlib_RH_implies_smale_1_structural_reduction
#check @mathlib_RH_discharges_corpus_RH_family

#print axioms mathlib_RH_implies_PF_RH
#print axioms mathlib_RH_implies_clay_standard
#print axioms mathlib_RH_implies_bombieri2000_clay_official
#print axioms mathlib_RH_implies_riemann1859_critical_line
#print axioms mathlib_RH_implies_literal_clay_RH
#print axioms mathlib_RH_implies_hilbert_polya_program_positive
#print axioms mathlib_RH_implies_hilbert_polya_program
#print axioms mathlib_RH_implies_published_hp_program_content
#print axioms mathlib_RH_implies_smale_1_structural_reduction
#print axioms mathlib_RH_discharges_corpus_RH_family

end PF.Referee.RHExternalBridge
