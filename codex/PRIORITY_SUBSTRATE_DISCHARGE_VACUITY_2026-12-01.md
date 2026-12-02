# The six Priority "substrate discharges" that are satisfied by writing the definition down — 2026-12-01

Kernel module: `PF/Referee/PrioritySubstrateDischargeVacuity_2026_12_01.lean`
(19 theorems, rc=0, zero warnings). Ledger entry
`entry_priority_discharge_vacuity`, ledger 83 → 84.

## How this was found

The full open-state audit of 2026-12-01 applied hard rule 1 and read
**`OPEN_PROBLEMS.md` at the repository root** — the framework's own open list
(Priorities 1a–5b) — **for the first time**. It should have been read months
ago.

## NOT the finding: Priority 1a is disclosed exemplarily

`ExtremalTraceUniquenessProofPlan.lean` carries a 2026-08-23 header stating that
`C1 := ∃ _T : Type, True` and `C2..C8 := C_prev → True` are *"definitional
trivialities"*, that *"the discharge here is a definitional artifact"*, that the
mathematical conjecture is **FALSE** per r123's `no_nine_distinct_tracial_states`,
and — in capitals — **DO NOT CITE** `Conjecture_8_X_2_ExtremalTraceUniqueness`
or `conjecture_8X2_discharged_via_r41_r60`. `Priority4SubstrateDischarge.lean`
repeats the banner. **This is the standard; it is not re-litigated.**

## The finding: six of the other seven conjuncts

`r63_r78_priorities_1_2_3_4_combined_substrate_discharge_capstone`
(`Priority4SubstrateDischarge.lean:241`, **in `PF.lean`'s closure**) bundles
sixteen conjuncts and claims all of Priorities 1–4 have discharge witnesses.
Six are *existence of an object equal to a formula*:

| Prop | body | Priority |
|---|---|---|
| `L3OperatorSubstrateConjecture` | `∃ e : ℝ, e = Real.log 3` | 3b |
| `DarkEnergyCPLSubstrateConjecture` | `∃ w0 wa, w0 = -(φ/2) ∧ wa = -(1/φ)` | 4a |
| `SpectralIsolationConjecture` | `∃ lam, ∀ i, lam i = π/(10·α_i)` | 1b |
| `I5VortexDoublingConjecture` | `∃ aNS aBSD Z, aNS = Z·aBSD ∧ Z = 2` | 2 |
| `LambdaQCDCandidateSubstrateConjecture` | `∃ f, ∀ M s, f M s = M·exp(-10s/π)` | 3a |
| `LambdaEffMechanismSubstrateConjecture` | two such existentials | 4b |

Each is discharged by supplying the definition it names. **Measured before
writing: the triviality is stated in none of the four defining files** — their
"Prop-level substrate discharge / classical realization remains future substrate
work" note is a direction flag, silent on satisfiability-by-unfolding.

### The teeth, sharper than `↔ True`

Each holds with the named constant replaced by an **arbitrary** one. So
`log 3`, `φ`, `78π`, `π/10` and the α-skeleton are not constrained by the Props
named after them — a statement true of every real cannot be about `log 3`, and
Priority 2's Prop never mentions the corpus's own `substrate_alpha_skeleton`.

### The pivot — each file does prove something real

`substrate_I5_alpha_NS_eq_two_alpha_BSD` proves
`substrate_alpha_skeleton 8 = 2 · substrate_alpha_skeleton 6` **outright**, which
*is* the I5 invariant Problem 2 asks about — so that existential is **redundant**,
not merely vacuous. Likewise the L₃ and 78π closed forms. All re-exported by
name in §4 so the citation path is the real one.

### The seventh is a different weakness

`AlphaBSDkFourSubstrateConjecture` reduces to `substrate_alpha_skeleton 6 = 3π/4`,
an equation about a named object that holds by unfolding the α-skeleton — the
**J2** class of tautologies among chosen constants (`entry_alpha_values`
`.posit`), not an existential wrapper. Deliberately excluded from the six.

### The axiom bar is no help here

Unlike the aggregator bundles, where four of five vacuous bundles printed
*"does not depend on any axioms"*, **all six of these print the full three** —
they mention `ℝ`, and an empty bar is unobtainable for such a `Prop`. There was
never a cheap detector to lose, which is why the kernel `↔ True` theorems are
the only instrument.

## Not a verdict on any Priority problem

Priorities **1b, 2, 3a, 3b, 4a and 4b remain OPEN** at the classical level
exactly as `OPEN_PROBLEMS.md` describes them. Priority 1a is **falsified**, not
open. Nothing here advances any of them; the classical work (spectral isolation
for `T_3^sym`, the PDE derivation of I5 from `ω·∇u` on the base-3 lattice, an RG
mechanism for Λ_QCD, the L₃ operator, the consciousness-modified Friedmann
derivation without `c₂ = 19/20`, and `c₂`-independent replacements in the Λ_eff
prefactor) is untouched. Nothing renamed, deleted or weakened.
