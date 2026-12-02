# Aggregator-bundle vacuity census — 2026-12-01

**Supersedes nothing.** `codex/TRUE_PROP_AUDIT_2026-08-01.md` and
`codex/TRUE_PROP_TRIAGE_2026-11-04.tsv` are left exactly as written; the triage
has decayed (223 of its 425 rows no longer match the tree) but it is the record
of what was true then. This is a new measurement at a different unit.

All figures comment-stripped with the stripper from `pftools/pf_live_vacuity.py`,
Legion warm tree, 10914 `.lean` sources.

## 1. The marker layer is disclosed — this is NOT the finding

| | |
|---|---|
| `Prop := True` definitions (superset regex) | **226** |
| the 11-21 instrument's own count on the same tree | 219 |
| …carrying an explicit `-- VACUITY BANNER` | **90** |
| …carrying a banner or disclosing prose in scope | **215** |
| …left with no disclosure anywhere | **0** |

The 219-vs-226 gap is **method, not change**: the instrument's regex is
`(?:\(...\)\s*)*:\s*Prop\s*:=\s*True\s*$`, which cannot match `{implicit}`
or `[inst]` binders or a dotted name. The seven it misses are exactly the seven
dotted-name Hodge substrate conditions, and `HodgeMarkerAndAnchorDisclosure_2026_11_23`
had already identified that blind spot and corrected the ASSERTED count from 8
to 15. **My own 2026-12-01 audit figure of "191 markers" was a third, narrower
regex and should be discarded in favour of 226.**

Disclosure provenance, all dated and all in the kernel or in a banner:

* **2026-08-04** — the banner sweep, answering §5 of the 08-01 audit: a
  `-- VACUITY BANNER` line above each marker saying "a named marker, not a
  theorem; it carries no mathematical content".
* **2026-11-10** — the rewire: each `*_holds` discharge carries
  `have _ := <real capstone>`, so deleting real content breaks the build.
* **2026-11-23** — the seven dotted-name Hodge conditions, plus ASSERTED 8 → 15.
* **2026-11-25** — the Andrews–Curtis carrier and the three GI citations.
* **2026-11-27** — the three Clay-axis substrate-position markers.
* kernel equivalences already present: `wave56_5_gaps_all_iff_True`,
  `osrp_two_props_all_iff_True`, `mumford_nine_props_all_iff_True`,
  `heegner_pair_both_iff_True`, `hardy1914_anchor_is_True`.

## 2. The finding: the bundle level, which nothing had reached

The banners sit on the **fields**. No declaration in the corpus said that an
entire capstone **bundle** is logically empty. Measured over all **455**
`structure` declarations in the tree:

| | |
|---|---|
| structures with ≥ 1 `Prop := True` field | **46** |
| True-bodied fields between them | **104** |
| of those, in `PF.lean`'s closure | **45** |
| **fully vacuous — every field True-bodied** | **5** |

### The five fully vacuous bundles

| bundle | True / fields | file |
|---|---|---|
| `FrameworkMetaArchitecture` | **12 / 12** | `FrameworkMetaArchitectureWave29To43.lean` |
| `FrameworkResourceSynthesisWave47` | **10 / 10** | `FrameworkResourceSynthesisWave47.lean` |
| `MumfordFirstPrinciplesPrerequisites` | **8 / 8** | `HodgeMumfordAbelianFirstPrinciplesInventory.lean` |
| `FrameworkHeadlineWave29To39` | **7 / 7** | `FrameworkHeadlineWave29To39Update.lean` |
| `Inventory` | **6 / 6** | `CrossMillenniumOpenFrontierInventory.lean` |

43 declared fields, every one `True`. Each is now proved equivalent
to `True` **from its own capstone theorem** in
`PF/Referee/AggregatorBundleVacuity_2026_12_01.lean`; the five are proved
mutually equivalent; three are proved to transport nothing, via
`provable_antecedent_is_inert` from the O-DET result.

### In fairness

All five files already disclaim **discharge** in their own headers
("META-AGGREGATION ONLY", "bundling ≠ discharge", "Bundling² ≠ discharge"),
`FrameworkResourceSynthesisWave47` says its bundle "holds trivially", and the
11-10 rewire is a real engineering answer. But *not a discharge* and *logically
empty* are different claims and only the weaker one was ever stated.

### The axiom bar corroborates, and separates two cases

Four of the five equivalences print `does not depend on any axioms` — per the
11-27 adjudication an empty bar identifies a declaration stating `True`.
`frameworkMetaArchitecture_iff_True` carries the full three **because** the
11-10 rewire works, so the bar distinguishes a rewired bundle from an un-rewired
one.

### UPDATE, same day: the rewire was applied

`FrameworkHeadlineWave29To39` (7 fields), `Inventory` (6) and
`FrameworkResourceSynthesisWave47` (2 of 10) now pin each discharge to a
content-bearing capstone named in that field's own docstring. Every target was
verified content-bearing by `#print axioms` **first**, which rejected two
(`Voisin_and_Mumford_bypass_simultaneous`, `Mumford_algebraicity_witness`) that
are themselves `True`-bodied — pinning to those would have been a fake rewire.
Measured after: **four of the five equivalences now print the three axioms**;
only Mumford's still prints the empty bar.

**Mumford is deliberately not rewired.** Its P1–P8 docstrings each read
"Status: MISSING" and name mathlib declarations that do not exist
(`AbelianVariety.product`, `AbelianVariety.CycleClassMap`,
`AbelianVariety.Mumford1970`, …). Those are **correctly** `True`; pinning them
would make absent infrastructure look present.

**The trade — a real cost, recorded.** The rewire buys a genuine dependency and
pays for it by **destroying the empty-bar detector** on the four bundles it
touched. Their vacuity is unchanged and still proved by the `↔ True` theorems,
but the free diagnostic no longer fires. **Never rewire a vacuous bundle that
does not already have a kernel `↔ True` theorem**, or the vacuity becomes
invisible to both instruments at once.

One more correction found while doing it: the Mumford capstone's docstring
claimed `#print axioms` "returns only `[propext, Classical.choice, Quot.sound]`"
when it measurably returns **none at all**.

## 3. The other 41 structures

61 True-bodied fields alongside genuine content. No theorem per
structure: `true_conjunct_is_inert` is the whole story — each such field can be
deleted without changing the bundle, and no content-bearing field is affected.
Largest cases: `Wave22_23Additions` 4/11, `Wave55Additions` 4/20, `Wave27Additions` 3/5, `Wave36_37Additions` 3/5, `OSAxiomBundle` 3/7. The `WaveNNAdditions` family is where the pattern
recurs most — thirteen structures with one vacuous field each in the three-field
shape. Full table: `codex/AGGREGATOR_BUNDLE_VACUITY_2026-12-01.tsv`.

## 4. One repair, not a disclosure

Exactly one docstring in the corpus **denied** its own vacuity rather than
omitting it: `HeegnerHypothesis`
(`PF/BSD_GrossZagier1986Formalization.lean:174`), documented "content-bearing
(NOT `True`-shaped)" with body `True` and both binders discarded, contradicting
its own file's header. The 11-29 sweep withdrew that phrasing from the two
siblings in `BSD_HeegnerRank1Proof.lean` and missed this third site in a
different file. Withdrawn in place and repointed at the faithful
`HeegnerSplitCondition` and at `heegner_true_identifies_distinct_fields`
(`ℚ(√−7)` and `ℚ(√−2)` splitting at `E_37a1` are the same proposition by `rfl`).
The definition, its name and every use site are unchanged.

## 5. What is NOT advanced by any of this

The genuinely open mathematics behind the ASSERTED markers — Bochner–Minlos on
nuclear spaces, Wightman reconstruction, Schwartz reflection, mass-gap
propagation across reconstruction, OS-RP interacting compatibility, Mumford's
theorem from first principles. Those are formalisation projects. Disclosure is
not progress on them and must not be cited as if it were.
