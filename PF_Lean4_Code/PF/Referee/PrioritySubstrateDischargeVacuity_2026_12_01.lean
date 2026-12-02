/-
# The six Priority "substrate discharges" that are satisfied by writing the definition down

**Date**: 2026-12-01 (Legion). Found by the full open-state audit of the same day.

## What this is about

`OPEN_PROBLEMS.md` at the repository root is the framework's own open list:
Priority 1a (extremal-trace uniqueness), 1b (spectral isolation), 2 (I5
vortex doubling), 3a (Λ_QCD), 3b (the L₃ operator), 3c (α_BSD at k = 4),
4a (dark-energy CPL), 4b (Λ_eff/Λ_0). The capstone
`r63_r78_priorities_1_2_3_4_combined_substrate_discharge_capstone`
(`Priority4SubstrateDischarge.lean:241`, **inside `PF.lean`'s closure**) bundles
sixteen conjuncts and its docstring says *"All problems of `OPEN_PROBLEMS.md`
Priorities 1, 2, 3, and 4 now have explicit substrate discharge witnesses in
Lean 4."*

## What is NOT the finding — Priority 1a is exemplarily disclosed

The 1a block (`C1 … C8`, `Conjecture_8_X_2_ExtremalTraceUniqueness`) is
**already disclosed, in full, and this file does not re-litigate it.**
`ExtremalTraceUniquenessProofPlan.lean` carries a 2026-08-23 header stating that
`C1 := ∃ _T : Type, True` and `C2..C8 := C_prev → True` are *"definitional
trivialities"*, that *"the discharge here is a definitional artifact"*, that the
mathematical conjecture is **FALSE** per r123's `no_nine_distinct_tracial_states`,
and — in capitals — **DO NOT CITE** those two declarations as evidence.
`Priority4SubstrateDischarge.lean` repeats the reconciliation banner at its own
head. That is the standard the rest of this file is measured against.

## The finding: the other six conjuncts, and the shape they share

Six of the remaining seven conjuncts are **existence of an object equal to a
formula** — a definition, restated as a theorem:

| Prop | body | Priority |
|---|---|---|
| `L3OperatorSubstrateConjecture` | `∃ e : ℝ, e = Real.log 3` | 3b |
| `DarkEnergyCPLSubstrateConjecture` | `∃ w0 wa, w0 = -(φ/2) ∧ wa = -(1/φ)` | 4a |
| `SpectralIsolationConjecture` | `∃ lam, ∀ i, lam i = π/(10·α_i)` | 1b |
| `I5VortexDoublingConjecture` | `∃ aNS aBSD Z, aNS = Z·aBSD ∧ Z = 2` | 2 |
| `LambdaQCDCandidateSubstrateConjecture` | `∃ f, ∀ M s, f M s = M·exp(-10s/π)` | 3a |
| `LambdaEffMechanismSubstrateConjecture` | `(∃ p, p = 78π) ∧ (∃ m, ∀ f g, m f g = …)` | 4b |

Each is discharged by supplying the very definition it names. §2 proves all six
equivalent to `True`. **Measured before writing: the triviality is stated in
none of the four defining files.** Their scope notes say "Prop-level substrate
discharge" and "classical realization remains future substrate work" — honest
about direction, and silent on the fact that the Prop as written is satisfied by
unfolding.

§3 supplies the teeth, and they are sharper than `↔ True`: **each of the six
holds with the named constant replaced by an arbitrary one.** `log 3`, `φ`,
`78π`, `π/10` and the α-skeleton are *not constrained* by the Props named after
them. A statement that holds of every real cannot be about `log 3`.

## What this does NOT say — the real content, named

**Every one of these four files proves something real, and in each case it sits
within a few lines of the empty existential.** §4 names the genuine theorem per
Priority so a referee cites that instead. The strongest case is Priority 2:
`substrate_I5_alpha_NS_eq_two_alpha_BSD` proves
`substrate_alpha_skeleton 8 = 2 · substrate_alpha_skeleton 6` outright, which is
*exactly* the I5 invariant Problem 2 asks about — so the trivial existential
beside it is not merely empty, it is **redundant**. Nothing here is renamed,
deleted or weakened; the six definitions and all their use sites stand.

## The seventh is different, and §5 says how

`AlphaBSDkFourSubstrateConjecture` is **not** of this shape: it reduces to the
equation `substrate_alpha_skeleton 6 = 3π/4` about a named substrate object. It
is still not a derivation — the equation holds by unfolding the α-skeleton,
whose values `entry_alpha_values` registers as `.posit` ("DEFINITIONS, not
derivations"), so it belongs to the J2 class of *tautologies among chosen
constants* rather than to the existential-wrapper class. Two different
weaknesses; collapsing them would be the overclaim in the other direction.

## Scope

ADDITIVE ONLY, and this is **not** a verdict on any of the eight Priority
problems. Problems 1b, 2, 3a, 3b, 4a and 4b remain **open** at the classical
level exactly as `OPEN_PROBLEMS.md` describes them; what is settled here is only
that the Lean Props bearing their names do not close them. The classical work —
the spectral isolation theorem, the PDE derivation of I5 from `ω·∇u` on the
base-3 lattice, an RG mechanism for Λ_QCD, the L₃ operator, and c₂-independent
replacements in the Λ_eff prefactor — is untouched by this file and must not be
represented as advanced by it.
-/
import PF.ExtremalTraceUniquenessProofPlan
import PF.SpectralIsolationSubstrateDischarge
import PF.I5VortexDoublingSubstrateDischarge
import PF.Priority3SubstrateDischarge
import PF.Priority4SubstrateDischarge

namespace PF.Referee.PrioritySubstrateDischargeVacuity

open PrincipiaTractalis
-- `substrate_alpha_skeleton` is declared in
-- `PrincipiaTractalis.ExtremalTraceUniquenessProofPlan`, so opening the parent
-- namespace alone does not bring it into scope.
open PrincipiaTractalis.ExtremalTraceUniquenessProofPlan

/-! ## §1 — The two laws the whole file rests on

"An object equal to this formula exists" is a theorem of pure logic for *every*
formula. It is `Exists.intro` applied to the definition. -/

/-- `∃ x, x = c` is `True`, for every `c` in every type. -/
theorem exists_eq_is_True {α : Type*} (c : α) : (∃ x : α, x = c) ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨c, rfl⟩⟩

/-- `∃ f, ∀ x, f x = g x` is `True`, for every `g`. Naming a function by a
    formula and then asserting that such a function exists asserts nothing. -/
theorem exists_pointwise_eq_is_True {α β : Type*} (g : α → β) :
    (∃ f : α → β, ∀ x, f x = g x) ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨g, fun _ => rfl⟩⟩

/-- The two-argument form, for the Λ_QCD and Λ_eff mechanism Props. -/
theorem exists_pointwise2_eq_is_True {α β γ : Type*} (g : α → β → γ) :
    (∃ f : α → β → γ, ∀ x y, f x y = g x y) ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨g, fun _ _ => rfl⟩⟩

/-! ## §2 — All six are equivalent to `True` -/

/-- **Priority 3b.** `∃ e : ℝ, e = log 3`. -/
theorem l3Operator_iff_True :
    Priority3SubstrateDischarge.L3OperatorSubstrateConjecture ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨Real.log 3, rfl⟩⟩

/-- **Priority 4a.** `∃ w0 wa, w0 = -(φ/2) ∧ wa = -(1/φ)`. -/
theorem darkEnergyCPL_iff_True :
    Priority4SubstrateDischarge.DarkEnergyCPLSubstrateConjecture ↔ True :=
  ⟨fun _ => trivial,
   fun _ => ⟨-(Real.goldenRatio / 2), -(1 / Real.goldenRatio), rfl, rfl⟩⟩

/-- **Priority 1b.** `∃ lam, ∀ i, lam i = π/(10·α_i)`. -/
theorem spectralIsolation_iff_True :
    SpectralIsolationSubstrateDischarge.SpectralIsolationConjecture ↔ True :=
  ⟨fun _ => trivial,
   fun _ => ⟨fun i => Real.pi / (10 * substrate_alpha_skeleton i), fun _ => rfl⟩⟩

/-- **Priority 2.** `∃ aNS aBSD Z, aNS = Z·aBSD ∧ Z = 2`. -/
theorem i5VortexDoubling_iff_True :
    I5VortexDoublingSubstrateDischarge.I5VortexDoublingConjecture ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨2, 1, 2, by norm_num, rfl⟩⟩

/-- **Priority 3a.** `∃ f, ∀ M s, f M s = M·exp(-10s/π)`. -/
theorem lambdaQCD_iff_True :
    Priority3SubstrateDischarge.LambdaQCDCandidateSubstrateConjecture ↔ True :=
  ⟨fun _ => trivial,
   fun _ => ⟨fun M s => M * Real.exp (-10 * s / Real.pi), fun _ _ => rfl⟩⟩

/-- **Priority 4b.** A conjunction of two such existentials. -/
theorem lambdaEffMechanism_iff_True :
    Priority4SubstrateDischarge.LambdaEffMechanismSubstrateConjecture ↔ True :=
  ⟨fun _ => trivial,
   fun _ => ⟨⟨78 * Real.pi, rfl⟩,
             ⟨fun f g => Real.exp (-(78 * Real.pi) * f * g), fun _ _ => rfl⟩⟩⟩

/-- **★ The six together.** -/
theorem six_priority_discharges_all_iff_True :
    (Priority3SubstrateDischarge.L3OperatorSubstrateConjecture ↔ True)
    ∧ (Priority4SubstrateDischarge.DarkEnergyCPLSubstrateConjecture ↔ True)
    ∧ (SpectralIsolationSubstrateDischarge.SpectralIsolationConjecture ↔ True)
    ∧ (I5VortexDoublingSubstrateDischarge.I5VortexDoublingConjecture ↔ True)
    ∧ (Priority3SubstrateDischarge.LambdaQCDCandidateSubstrateConjecture ↔ True)
    ∧ (Priority4SubstrateDischarge.LambdaEffMechanismSubstrateConjecture ↔ True) :=
  ⟨l3Operator_iff_True, darkEnergyCPL_iff_True, spectralIsolation_iff_True,
   i5VortexDoubling_iff_True, lambdaQCD_iff_True, lambdaEffMechanism_iff_True⟩

/-! ## §3 — The teeth: the named constant is not constrained

`↔ True` says the Prop is provable. These say something sharper — the Prop does
not mention its own subject. Each holds with the constant replaced by an
arbitrary one, so no instance of it can be evidence about `log 3`, `φ`, `78π`,
`π/10`, or the α-skeleton. -/

/-- Priority 3b holds with `log 3` replaced by **any** real. So it is not a
    statement about `log 3`. -/
theorem l3_shape_holds_for_every_constant (c : ℝ) : (∃ e : ℝ, e = c) ↔ True :=
  exists_eq_is_True c

/-- Priority 4a holds for **any** CPL pair, so it carries no information about
    `(-φ/2, -1/φ)` and therefore none about the DESI comparison. -/
theorem cpl_shape_holds_for_every_pair (a b : ℝ) :
    (∃ w0 wa : ℝ, w0 = a ∧ wa = b) ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨a, b, rfl, rfl⟩⟩

/-- Priority 1b holds for **any** nine reals, so it says nothing about
    `π/(10·α_i)` nor about spectral isolation. -/
theorem spectral_shape_holds_for_every_family (g : Fin 9 → ℝ) :
    (∃ lam : Fin 9 → ℝ, ∀ i, lam i = g i) ↔ True :=
  exists_pointwise_eq_is_True g

/-- **The sharpest of the six.** Priority 2's Prop is satisfied with `aBSD`
    equal to an arbitrary real — in particular it never mentions the corpus's
    own `substrate_alpha_skeleton`. So it is not the I5 invariant; the I5
    invariant is `substrate_I5_alpha_NS_eq_two_alpha_BSD`, cited in §4. -/
theorem i5_shape_holds_with_any_alpha_BSD (c : ℝ) :
    ∃ (aNS aBSD : ℝ) (Z : ℕ), aNS = (Z : ℝ) * aBSD ∧ Z = 2 ∧ aBSD = c :=
  ⟨2 * c, c, 2, by norm_num, rfl, rfl⟩

/-- Priority 3a holds for **any** two-argument formula. -/
theorem lambdaQCD_shape_holds_for_every_formula (g : ℝ → ℝ → ℝ) :
    (∃ f : ℝ → ℝ → ℝ, ∀ M s, f M s = g M s) ↔ True :=
  exists_pointwise2_eq_is_True g

/-! ## §4 — THE PIVOT: the real theorem to cite for each Priority

Each defining file proves something genuine within a few lines of its empty
existential. These are re-exported by name so the citation path is the real one.
`substrate_I5_alpha_NS_eq_two_alpha_BSD` is the important one: it is the I5
invariant itself, proved outright, which makes Priority 2's existential
redundant rather than merely vacuous. -/

theorem priority2_real_content :
    substrate_alpha_skeleton 8 = 2 * substrate_alpha_skeleton 6 :=
  I5VortexDoublingSubstrateDischarge.substrate_I5_alpha_NS_eq_two_alpha_BSD

theorem priority3b_real_content :
    Priority3SubstrateDischarge.substrate_L3_cyclic_expectation = Real.log 3 :=
  Priority3SubstrateDischarge.substrate_L3_cyclic_expectation_eq_ln_three

theorem priority4b_real_content :
    Priority4SubstrateDischarge.substrate_78_pi = 78 * Real.pi :=
  Priority4SubstrateDischarge.substrate_78_pi_closed_form

/-! ## §5 — The seventh conjunct is a DIFFERENT weakness, not this one

`AlphaBSDkFourSubstrateConjecture` is not an existential wrapper: it reduces to
an equation about a named substrate object. Recorded here so that the six are
not over-generalised to seven. It is still not a derivation — the equation holds
by unfolding the α-skeleton, and `entry_alpha_values` registers those values as
`.posit`, "DEFINITIONS, not derivations" — so it sits in the J2 class of
tautologies among chosen constants. -/

theorem alphaBSDkFour_is_an_equation_not_an_existential_wrapper :
    Priority3SubstrateDischarge.AlphaBSDkFourSubstrateConjecture ↔
      substrate_alpha_skeleton 6 = 3 * Real.pi / 4 := by
  constructor
  · rintro ⟨k, h, rfl⟩
    simpa using h
  · intro h
    exact ⟨4, by simpa using h, rfl⟩

/-! ## §5b — Why the axiom bar is NO HELP here, unlike the bundle case

Worth stating because the 2026-12-01 aggregator-bundle disclosure leaned on it.
There, four of five vacuous bundles printed *"does not depend on any axioms"*,
and per the 2026-11-27 adjudication that empty bar is itself the diagnostic of a
`True`-bodied statement. **That instrument cannot work here.** Every one of these
six Props mentions `ℝ` — `Real.log 3`, `Real.goldenRatio`, `Real.pi`,
`Real.exp` — and an empty bar is unobtainable for a `Prop` mentioning `ℝ`,
because `#print axioms` traverses the statement as well as the proof. Measured:
all six `↔ True` theorems above print the full
`[propext, Classical.choice, Quot.sound]`.

So for this family there was never a cheap detector to lose, and the `↔ True`
theorems of §2 are the only instrument available. A referee who checks axiom
bars and finds the expected three learns nothing about these six. -/

/-! ## §6 — What is settled and what is not

Settled: the six Props above do not close their Priority problems, and the
constants they are named after are not constrained by them.

**NOT settled, and still open exactly as `OPEN_PROBLEMS.md` states:** Priority
1b's spectral isolation theorem for `T_3^sym`; Priority 2's classical PDE
derivation of I5 from `ω·∇u` on the base-3 fractal lattice; Priority 3a's RG
mechanism for Λ_QCD; Priority 3b's L₃ operator; Priority 4a's
consciousness-modified Friedmann derivation without `c₂ = 19/20`; Priority 4b's
`c₂`-independent replacements for the two remaining factors. Priority 1a is
**falsified**, not open. Nothing in this file advances any of them. -/

#print axioms exists_eq_is_True
#print axioms exists_pointwise_eq_is_True
#print axioms l3Operator_iff_True
#print axioms darkEnergyCPL_iff_True
#print axioms spectralIsolation_iff_True
#print axioms i5VortexDoubling_iff_True
#print axioms lambdaQCD_iff_True
#print axioms lambdaEffMechanism_iff_True
#print axioms six_priority_discharges_all_iff_True
#print axioms i5_shape_holds_with_any_alpha_BSD
#print axioms priority2_real_content
#print axioms alphaBSDkFour_is_an_equation_not_an_existential_wrapper

end PF.Referee.PrioritySubstrateDischargeVacuity
