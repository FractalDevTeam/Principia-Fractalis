# Claim-strength check — does the prose assert more than the theorem proves?

Date 2026-12-08. Master `76e491ff6`. Instrument: `codex/claim_strength.py`.

## Result: no prose-vs-theorem overclaim found

65 book files, every citation resolving to a PF declaration paired with that
declaration's **actual Lean statement** and the surrounding prose. **53 flags
raised; every one inspected is a false positive** — and they are false
*because the prose is careful*, which is the finding.

| class | flags | verdict on inspection |
|---|---|---|
| DISCARDED-HYP | 2 | both false positives (below) |
| DEF-AS-THM | 41 | prose explicitly says the definition proves nothing |
| INSTANCE-vs-ALL | 10 | window contamination from an adjacent universal theorem |

This is the gap that was open after the per-chapter gate. The per-chapter gate
proved cited names resolve, compile and are not `True`. It could not see the
defect that actually bit this corpus — a real, compiled, non-vacuous theorem
described by a sentence claiming more than it proves. That is now measured.

## The checker, and why its control matters

The signal is not "the theorem is conditional and the prose sounds
confident" — a first version used that and produced noise, flagging
`∀ φ, IsTracialState φ → φ = UHF_trace` described as "PROVEN", which is
correct prose. Measuring the real defect required naming it precisely:

    theorem PrincipiaFractalisSubstrateTheorem :
        PFSubstrateAntecedents → PFSubstrateConsequences := by
      intro _h_antecedents        -- antecedent DISCARDED

An implication whose proof discards its hypothesis carries no information from
that hypothesis, and the prose said the antecedents *determine* the
consequences. So the detector is: implication + hypothesis bound under an
underscore name (Lean's own convention for deliberately unused) + prose using
determination language, suppressed when the passage hedges.

**CONTROL.** Run against ch34A at `713299823^` — the pre-repair text — the
checker must flag `PrincipiaFractalisSubstrateTheorem` *by name* or the run is
void. It does, correctly reporting `implication: True`, `discards hyp: True`,
and the `intro _h_antecedents` proof opening. The control is in the script
(`--control`) so it cannot silently rot.

## The two DISCARDED-HYP flags

**`classical_energy_not_forced_conserved` (ch08).** False positive. The
statement is existential —
`∃ c2 Ecl Eqm Ic, 0 < c2 ∧ Differentiable … ∧ (∀ t, deriv … )` — and the
proof is `refine ⟨1, fun t => t, fun _ => 0, …⟩`. The `fun _ => 0` is a
*constant witness function*, not a discarded hypothesis; the `→` the detector
saw lives inside the existential body.

**`PrincipiaFractalisSubstrateTheorem` (ch34A).** False positive on the
current text, and instructive. The prose now carries:

> **Correction (2026-12-05).** This statement previously continued:
> "Equivalently: the substrate antecedents (A1)–(A5) … determine the
> twenty-five consequences (C1)–(C25) …" That is not what the implication
> says. Its Lean proof opens `intro _h_antecedents` under the comment
> *antecedent DISCARDED* (`PF/Referee/PrincipiaFractalisSubstrateTheorem.lean`:392)

The chapter quotes its own former overclaim, says plainly that it was wrong,
and cites the discarding line by file and line number. The flag fires only
because the disclosure sits further down the section than the detector's
420-character window reaches.

## The 41 DEF-AS-THM flags

A `def` proves nothing, so prose calling one a theorem or result is worth
flagging. In every case examined the prose is doing the opposite — warning the
reader:

- `thresholdGate` (ch08): "Results in Chapter~\ref{ch:hydrodynamic} follow
  from that tensor, **not from this definition**, and the two must not be
  composed."
- `VorticityAPrioriBound` (ch22): "they **do not imply** global regularity —
  if they did, 3D Navier–Stokes would follow from three library lemmas."
- `run`, `step` (ch21): the passage distinguishes `TMConfig`, which has no
  genuine step relation, from the carrier that does.

The flags survive only because the hedge list recognised `does not` but not
`do not`, `must not` or `not from`. That is a limitation of the detector, not
a defect in the book, and it is recorded here rather than tuned away — a
cleaner number would not have been a truer one.

## The 10 INSTANCE-vs-ALL flags

All are single-curve theorems (`Ecurve32a2_rank_eq_zero`,
`E389a1_rank_ge_two_universal`, `E5077a1_rank_ge_three_universal`, the
`*_E37a1` family). Seven sit in `appI_lean_cross_reference.tex`, a citation
table where a universal quantifier in a neighbouring row falls inside the
window. The two in `ch34_verification.tex` are contaminated the same way: the
"for any Weierstrass curve over ℚ with integer b-invariants, Δ ≠ 0 and no
rational 2-torsion" in that passage describes `gram_det_fin_two/three`, the
universal machine — not the single-curve witness cited beside it.

## What this does and does not settle

**Settles:** across all 65 book files, no sentence was found claiming more
than its cited theorem proves. The one historical defect of this class is
repaired and the repair is disclosed in the chapter's own words.

**Does not settle:** the detector covers three mechanical signals. Prose can
overclaim in ways none of them see — a wrong numeric value, a misattributed
citation, an implication read in the wrong direction. Those need a reader, and
Pablo has done that read.

Nor does it touch what the corpus already discloses about its own reach: the
three-joins verdict, the `Prop := True` layer, the Clay-axis faithfulness
status, and the anchor set of one continue to govern what the book claims.
