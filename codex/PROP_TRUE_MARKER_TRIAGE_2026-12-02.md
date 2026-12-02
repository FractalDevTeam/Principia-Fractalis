# `Prop := True` markers — the repointability triage, and what is actually left — 2026-12-02

Closes the question "do the markers that are left". **The answer is that the
residue is not a list of open items; it is four classes with a measured reason
each.** Instrument numbers re-measured today, comment-stripped.

## The count, settled

| | |
|---|---|
| markers, superset regex (accepts `{implicit}`, `[inst]`, dotted names) | **226** |
| the 11-21 instrument's own regex, same tree | 219 |
| my 2026-12-01 audit figure | ~~191~~ **discard it** |

219 vs 226 is the 7 dotted-name Hodge substrate conditions, which
`HodgeMarkerAndAnchorDisclosure_2026_11_23` had already identified as invisible
to `(\w+)` — and which it disclosed, correcting ASSERTED from 8 to 15.

## Disclosure: complete, by four dated campaigns

**90** carry an explicit `-- VACUITY BANNER (2026-08-04)`; **215 of 226** carry a
banner or disclosing prose in scope; the remaining 11 are each covered by
2026-11-23 (seven dotted Hodge), 2026-11-25 (Andrews–Curtis + GI citations),
2026-11-27 (three Clay-axis markers), or an existing kernel equivalence
(`wave56_5_gaps_all_iff_True`, `osrp_two_props_all_iff_True`,
`mumford_nine_props_all_iff_True`, `heegner_pair_both_iff_True`,
`hardy1914_anchor_is_True`). **Zero undisclosed.**

## The four classes, and why each is where it is

**A — BIBLIOGRAPHY (~55).** Named literature and empirical anchors. Their own
docstrings say it: the eight RH anchors each read "citation marker …
Bibliographic reference", and the empirical ones name measurements (CDF-II W
mass, DESI BAO, Fermilab g−2, IBM Quantum). The 2026-11-21 triage ruled this the
**correct** scope. **Repointing a bibliographic reference to a theorem changes
what the declaration is** — `Hadamard1893_NonVanishingReOne_Anchor` cites a
1893 paper; mathlib's `riemannZeta_ne_zero_of_one_le_re` is a different object,
and substituting it would be a category change, not a repair.

**B — BLOCKED BY MEASURED ABSENT API (~33).** Scanned over **6,860 mathlib
files** at `v4.24.0-rc1`:

| identifier | files | blocks |
|---|---|---|
| `Wightman`, `Osterwalder` | **0**, **0** | the YM continuum-lift markers |
| `ChowGroup`, `AlgebraicCycle`, `ComplexManifold` | **0**, **0**, **0** | the Hodge codim-2 markers |
| `canonicalBundle`/`canonicalDivisor` | **0** | the CY substrate conditions |
| `AbelianVariety` | **0** | Mumford P1–P8 |
| nuclear space, `Pfaffian`, EC L-function | **0**, **0**, **0** | Bochner–Minlos, the degree-4 pin, BSD analytic rank |

Present and therefore *not* an excuse elsewhere: `ZMod` 142, `lp` 139,
`Module.rank` 67, `WeierstrassCurve` 17, `FreeGroup` 12, `riemannZeta` 9,
`SchwartzMap` 3, `PresentedGroup` 2.

**C — AGGREGATOR FIELDS (~67).** Fields of the 46 bundle structures, handled at
the bundle level on 2026-12-01 (`AggregatorBundleVacuity_2026_12_01`: 5 fully
vacuous bundles proved `↔ True`, mutually equivalent, and inert) and the rewire
the same day.

**D — ALREADY REPOINTED, the repair class.** This is the one that shows the
pattern works, and it is where the genuinely repointable markers went:
`HeegnerHypothesisSatisfied` → `HeegnerSplitCondition` (11-21, nine curves
proved plus a non-example); `NavierStokesGlobalSmoothness` → the faithful
Fefferman statement (11-20); `NoBlowup3D` → `VorticityAPrioriBound` (11-21);
`fractalEmergenceNoBlowup` → repointed (11-27); `PresentsTrivialGroup` → a
faithful `PresentedGroup` carrier (11-25).

## What this session closed

The oldest named item in the layer: the **2026-08-01 audit's headline**. Its §5
allowed give-them-content or remove-them-from-the-conjunction; BSD got content
the same day (`BSDRankChainReal_r182`), the other four never did, and **no
theorem stated what the conclusion amounts to**.
`PF/Referee/Wave56CascadeCollapse_2026_12_02.lean` (9 theorems) proves R2–R6
each `↔ True` and `cascade_conclusion_iff_R1`: **the six-fold cross-millennium
conclusion is equivalent to its first conjunct alone** — one conditional, five
tautologies, with R1 itself behind two unproved antecedents. Ledger entry
`entry_wave56_cascade_collapse`, 84 → 85.

## Naming hazard, recorded

**Two distinct Props share the final component `PolylogEigenvalueConjecture`** —
one in `PolylogConjecturePrimeDecoupledAttempt`, one in
`PrincipiaTractalis.TuringEncoding`. The cascade uses the TuringEncoding one;
opening the other namespace silently retargets the statement to a different
proposition. It broke the first draft of the module. Fully qualify.
