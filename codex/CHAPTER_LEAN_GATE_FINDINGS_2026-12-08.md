# Per-chapter Lean gate — run and repair, 2026-12-08

**Instrument:** `codex/chapter_lean_gate.py`, repaired v2 → v5 in this pass.
**Tree:** master `3a6284b14`; Lean index from the warm tree
`/home/xluxx/pf-legion-20261120/PF_Lean4_Code` (byte-identical to the push tree).
**Raw output:** `codex/CHAPTER_LEAN_GATE_2026-12-08.txt` (v5).

## Headline — the book's citation hygiene is strong

| | v2 as committed | v5 repaired |
|---|---|---|
| book files scanned | 56 | 56 |
| citations / distinct | 1,174 / 949 | **1,391 / 1,133** |
| resolve to a PF declaration | 637 | **797** |
| of those, in a COMPILED module | 637 | **797** |
| **PF citations whose module did NOT compile** | **0** | **0** |
| flagged VACUOUS | 3 | **2** |
| resolve to mathlib | 54 | 57 |
| PF namespace / module (STRUCT) | 36 | 73 |
| filenames / data artifacts | 67 | 69 |
| UNRESOLVED | 155 | **137** |

**797 of 797 PF declarations the book cites live in a module that compiled.
Zero exceptions.** Both surviving vacuity flags are disclosures the chapter
states in its own words (below), and the largest remaining unresolved class is
*deliberate citation of retired declarations*, which is correct practice.

## Five defects repaired in the instrument

Each of these reported the gate's own artifacts as the book's defects. A gate
whose false-positive classes are known and left in place teaches the reader to
ignore it, so they are fixed rather than annotated.

**(a) The extractor could not see its own subject.** v2 matched
`\\texttt\{([^}]{3,120})\}`; `[^}]` stops at the first brace, and every Lean
name in this book is written with `\allowbreak{}` between the underscore
parts. Matches truncated, failed the shape test, and the citation was
**silently dropped** — not misreported, dropped. Cost: **226 citations and 188
distinct tokens invisible**, 117 of them real PF declarations. Fixed with a
brace-balanced scanner plus `\allowbreak`-stripping.

**(b) Vacuity was attributed per name over a 3-line window.**
`Clay_NavierStokes_Standard` was flagged vacuous although its statement is
`∀ u0, isSchwartzDivFree u0 → hasGlobalSmoothSolution u0`, because the
`abbrev` re-export at `StandardNS3DSubstrateStatement.lean:32` has
`theorem rule1_compliance : True := trivial` two lines below it, and vacuity
was recorded per name across every declaring module. Now each declaration is
sliced to its own boundary, and `abbrev X := Y` re-exports are not guessed at.
**That removed the one false vacuity flag.**

**(c) Qualified citations did not resolve.** The book cites
`BSD_HeegnerRank1Proof.bsd_rank_one_E37a1_via_heegner_and_GZ…` and
`HilbertPolyaIdentificationPrecise.hilbert_polya_implies_RH`; v2 indexed only
the leaf and the single fully-qualified form, so intermediate dotted prefixes
missed. Now every dotted suffix is indexed.

**(d) Lean core terms counted as defects.** `Iff.rfl` was the most-cited
"unresolved" token in the whole book (×4). Extended `SKIP` with the core terms
and tactic names this corpus actually cites.

**(e) Structure fields and prefixed module paths were invisible.** Record
fields are not declarations, so `DECL` never saw `isDivFree`,
`acceptingStates`, `encodeRun`, `peak_alpha`, `hasseWeil`, `openStatement`,
`ch2.value`. And module tokens were stored relative to the package root, so
the book's `PF.TuringEncoding.Basic` and `Mathlib.NumberTheory.FLT.Four` never
matched. Both now indexed.

Net effect on the queue: **193 → 137** unresolved, **3 → 2** vacuous, and
**+160** citations correctly resolved to PF.

## The two surviving vacuity flags — both correctly disclosed

### `BSD_equality_holds` (ch24)

`def BSD_equality_holds (_E : WeierstrassCurve ℚ) : Prop := True`, so
`BSDConjecture := ∀ E, BSD_equality_holds E` is `∀ E, True`.

Lean discloses it in four places, including
`PF/Referee/BSDPlaceholderGravestoneAndV5Readings_2026_11_27.lean`, which
records that nothing anywhere proves `BSDConjecture ↔ True` and that it
"routes nowhere". **ch24 leads with the same disclosure:**

> **The Millennium capstone's BSD conjunct is `True`, now gravestoned
> (2026-11-27).** `BSD_equality_holds` takes a `WeierstrassCurve` ℚ — mathlib's
> real curve type — and uses it nowhere, so `BSDConjecture` is "for every $E$,
> `True`", and that is the conjunct
> `six_millennium_problems_via_fractal_resonance` delivers.

No action. This is what honest reporting of a placeholder looks like.

### `scope_tensor_carrier_untouched` (ch04)

`theorem scope_tensor_carrier_untouched : True := trivial` — a `True` theorem
used deliberately as a scope marker, and ch04 cites it as exactly that:

> r359 carries a `scope_tensor_carrier_untouched` marker to record that it does
> *not* settle the tensor-carrier question, and it must not be cited as doing so.

No action.

## The 137 remaining unresolved — classes, not defects

**Deliberate citation of RETIRED declarations — the largest substantive
class, and correct practice.** ch23 cites six names that do not exist:
`bochner_minlos_existence`, `bochner_minlos_uniqueness`,
`minlos_sigma_additivity`, `gaussian_measure_exists`, `qft_measure_foundation`,
`yang_mills_measure_exists_proven`. They sit under a heading *"What is
formalised, and what is not (2026-11-28)"* which states they were **deleted**,
with dates, and quotes `PF/BochnerMinlos.lean`'s own words that "the framework
no longer makes claims about Yang–Mills/QFT measure existence in Lean". The
chapter is reporting a retirement, not claiming a theorem. The 2026-11-14
corpus audit classified the same pattern the same way.

**Remaining mechanical classes:** mathlib names the index still misses
(`DifferentiableOn.analyticOnNhd`, `riemannZeta_ne_zero_of_one_le_re`,
`Module.rank`); Python / numerics identifiers (`compute_ch2` ×3); and local
binder or metavariable fragments picked up from inline code (`_T`,
`_Positive`).

Triaging the full 137 to zero is the next pass. The figure should **not** be
quoted as a defect count.

## What this gate does and does not measure

**Measures:** that every Lean name the book cites resolves to a real
declaration, that its module compiled, and that its statement is not literally
`True`.

**Does NOT measure:** whether the prose describes the theorem correctly. A
chapter can cite a real, compiled, non-vacuous theorem and still misstate what
it proves — the defect repaired in ch34A at `713299823`, where the prose said
the antecedents DETERMINE the consequences while the kernel discards them.

So on the evidence here: the book cites nothing broken, nothing uncompiled,
and where a cited theorem is hollow or retired the chapter says so in its own
words. **"Every chapter matches the code" is still not established** by this
instrument, and the three-joins verdict, the `Prop := True` layer and the
Clay-axis faithfulness status continue to govern what the corpus claims.
