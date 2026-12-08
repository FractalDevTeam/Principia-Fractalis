# Per-chapter Lean gate — run of 2026-12-08

**Instrument:** `codex/chapter_lean_gate.py` (repaired to v3 in this run — see
"The gate was partially blind" below).
**Tree:** master `811bda1be`; Lean index from the warm tree
`/home/xluxx/pf-legion-20261120/PF_Lean4_Code` (byte-identical to the push tree).
**Index sizes:** PF 383,944 names / 11,066 namespaces; mathlib 279,244 names.

## Headline

| | v2 as committed | v3 repaired |
|---|---|---|
| book files scanned | 56 | 56 |
| citations / unique | 1,174 / 949 | **1,400 / 1,137** |
| resolve to a PF declaration | 637 | **754** |
| of those, in a COMPILED module | 637 | **754** |
| **PF citations NOT compiled** | 0 | **0** |
| flagged VACUOUS (statement `True`) | 3 | **3** |
| resolve to mathlib | 54 | 56 |
| resolve to a PF namespace/module (STRUCT) | 36 | 65 |
| filenames / data artifacts | 67 | 69 |
| UNRESOLVED | 155 | **193** |

**Every PF declaration the book cites lives in a module that compiled. Zero
exceptions.**

## The gate was partially blind, and the repair is the main finding

v2 extracted citations with

    TOKEN = re.compile(r'\\(?:texttt|lstinline|lean|leanname)\{([^}]{3,120})\}')

`[^}]` stops at the first closing brace. **Every Lean name in this book is
written with `\allowbreak{}` between the underscore parts**, e.g.

    \texttt{substrate\_\allowbreak{}rigidity\_\allowbreak{}master\_\allowbreak{}capstone}

so the match truncated at `substrate\_\allowbreak{`, then failed the
`SHAPED` test because of the brace, and the citation was **silently dropped**
— not misreported, dropped. The gate therefore under-counted precisely the
citations it exists to check, and reported a smaller, cleaner number.

Measured cost of the blindness: **226 citations and 188 distinct tokens**
invisible to v2, including 117 that resolve to real PF declarations.

Repaired with a brace-balanced scanner plus `\allowbreak`-stripping. This is
the same defect class as the citation gate I wrote on 2026-12-06, which
returned "0 broken citations" for the same reason. **A citation gate here needs
a known-positive control that must survive the whole pipeline.**

## The three vacuity flags — all three resolve clean

### 1. `Clay_NavierStokes_Standard` (appJ) — GATE FALSE POSITIVE

Not vacuous. Its real statement is

    ∀ u0 : E.InitialData, E.isSchwartzDivFree u0 → E.hasGlobalSmoothSolution u0

The flag comes from the gate's vacuity heuristic, which scans a 3-line window
and attributes vacuity **per name across every module that declares it**. The
`abbrev` re-export at `PF/Referee/StandardNS3DSubstrateStatement.lean:32` has
`theorem rule1_compliance : True := trivial` two lines below it, and that
neighbour poisoned the name. Heuristic defect, not a corpus defect. Left
as-is rather than tuned, because narrowing it risks false negatives; recorded
here instead.

### 2. `BSD_equality_holds` (ch24) — genuinely `Prop := True`, and correctly disclosed

`def BSD_equality_holds (_E : WeierstrassCurve ℚ) : Prop := True`, and
`BSDConjecture := ∀ E, BSD_equality_holds E` — so the universal Prop is
`∀ E, True`.

The Lean layer discloses this at length: the declaration's own docstring calls
it "a structural placeholder ... that awaits these dependencies", three
BSD framework files state "**NOT** a discharge of the universal
`BSDConjecture` Prop", and
`PF/Referee/BSDPlaceholderGravestoneAndV5Readings_2026_11_27.lean` records
that nothing anywhere proves `BSDConjecture ↔ True` and that it "routes
nowhere".

**ch24 matches it.** The chapter leads with the disclosure:

> **The Millennium capstone's BSD conjunct is `True`, now gravestoned
> (2026-11-27).** `BSD_equality_holds` takes a `WeierstrassCurve` ℚ — mathlib's
> real curve type — and uses it nowhere, so `BSDConjecture` is "for every $E$,
> `True`", and that is the conjunct
> `six_millennium_problems_via_fractal_resonance` delivers.

No action. This is what honest reporting of a placeholder looks like.

### 3. `scope_tensor_carrier_untouched` (ch04) — vacuous BY DESIGN, cited correctly

`theorem scope_tensor_carrier_untouched : True := trivial` in
`PF/TernaryNetInfiniteCompleteness_r359.lean`. A `True` theorem used as a
scope marker, and ch04 cites it as exactly that:

> r359 carries a `scope_tensor_carrier_untouched` marker to record that it does
> *not* settle the tensor-carrier question, and it must not be cited as doing
> so.

No action.

## The 193 UNRESOLVED are a triage queue, not 193 defects

The same classes the 2026-11-14 corpus-wide citation audit filtered down to
zero real misses are present again:

- **Lean core** — `Iff.rfl` (×4) should be in the gate's `SKIP` set.
- **mathlib names the index missed** — `DifferentiableOn.analyticOnNhd`,
  `riemannZeta_ne_zero_of_one_le_re` (×2 each).
- **Fully-qualified forms** — e.g.
  `BSD_HeegnerRank1Proof.bsd_rank_one_E37a1_via_heegner_and_GZ_...`,
  `HilbertPolyaIdentificationPrecise.hilbert_polya_implies_RH`. The leaf name
  exists; the gate indexes `name` and `namespace.name` but not every
  intermediate dotted prefix.
- **Python / numerics identifiers** — `compute_ch2` (×3), `ch2.value`.

Triaging this queue is the obvious next pass. It is **not** done here, and the
193 figure should not be quoted as a defect count.

## What this gate does and does not measure

**Measures:** whether each Lean name the book cites resolves to a real
declaration, whether that declaration's module compiled, and whether its
statement is literally `True`.

**Does NOT measure:** whether the prose describes the theorem correctly. A
chapter can cite a real, compiled, non-vacuous theorem and still misstate what
it proves — the defect repaired in ch34A at `713299823`, where the prose said
the antecedents DETERMINE the consequences while the kernel discards them.

On the evidence here the book's citation hygiene is strong: 754 of 754 PF
citations compiled, and all three vacuity flags are either a gate artifact or
a disclosure the chapter states in its own words. But "every chapter matches
the code" remains **not established** by this instrument, and the three joins,
the `Prop := True` layer and the Clay-axis faithfulness status continue to
govern what the corpus claims.
