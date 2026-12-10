# Second pass, same day: the residue is ZERO, and driving it there found two more defects

Date 2026-12-09, after `86a56d9b0`. Instruments: `codex/chapter_lean_gate.py`
(now the single citation gate, v7) and `codex/lean_index.py`.

## Result

```
TOTAL   56 files   1413 citations   1141 distinct   PF 846/846 compiled
                   VACUOUS 4 (all disclosed)        UNACCOUNTED 0
```

Every one of the 1,141 distinct citations now has an account, and each
account carries evidence:

| class | distinct | what it means |
|---|---|---|
| PF | **846** | exact PF declaration, all 846 in a compiled module |
| STRUCT | 78 | namespace, module or directory |
| FILE | 70 | filename or data artefact |
| MLIB | 66 | exact mathlib declaration |
| **ABSENCE** | **21** | the passage states the name is gone, and git agrees |
| TERM | 14 | a projection, not a declaration name |
| STEM | 13 | the distinguishing part of a real module or file |
| FRAGMENT | 8 | binder fragment or LaTeX-split token |
| EXTERNAL | 6 | third-party software the passage identifies |
| PY | 6 | Python declaration in this repo |
| L4L | 4 | Lean4Lean re-verification package |
| DATA | 3 | key in the numerics layer |
| CI | 3 | workflow key or commit range |
| COQ | 2 | Coq declaration |
| CORE | 1 | Lean core |
| **UNACCOUNTED** | **0** | the defect list |

**Why the old number was never a defect count.** The gate had two buckets:
resolves, or does not. A citation the book makes correctly and on purpose --
naming a symbol in order to report that the symbol is gone -- landed in the
same bucket as a citation that is simply wrong. 137 "unresolved" was mostly
the former. The 21 ABSENCE citations are the clearest case: ch23 names six
deleted Yang-Mills axioms with their deletion dates, appN names five and says
"no such declaration exists in the corpus, under any of" them, and
ch34_verification names five pre-2026-04-28 symbols "that no longer exist at
HEAD". A git pickaxe confirms each one, including that appN's five never
existed. **Counting those as defects would manufacture a regression out of
correct practice.**

## Two defects found by driving it to zero, both mine or near-mine

**(1) I wrote a false note into the book this morning.** Earlier today I
concluded from a git-pickaxe hit plus an index miss that appK's eight module
names were "renamed or absorbed by later waves" and "absent at HEAD", and I
added a dated currency note saying so. **They are not absent.** Each is the
distinguishing suffix of a module that exists right now:

    AlphaPowerTowers  ->  MinimalRigidityForcesAlphaPowerTowers.lean

and so for all eight, with `...Bundle.lean` / `...Capstone.lean` companions
for two of them. They failed to resolve only because the book names the stem
while the file carries a `MinimalRigidityForces` prefix. The false note is
replaced with the true mapping. A `find -iname` would have settled it in one
second; a pickaxe hit plus an index miss is not evidence of removal.

**(2) Two numeric claims in ch20 were off by one.** Measured over PF.lean's
real transitive import closure -- 1,810 PF modules plus PF.lean itself, which
reproduces the committed 2026-12-07 census of 1,811 and is therefore the
control for the walker:

* ch20 said "**Thirty-one** `DirichletEta` modules sit in `PF.lean`'s import
  closure". There are **30**. (A grep is not the measurement: PF.lean's
  import lines carry long trailing comments, several of which name a
  `DirichletEta` declaration while importing something else. That is how the
  count inflates to 32 if measured carelessly.)
* ch20 said "The **16** Lean modules under
  `PF/DirichletEta*_2026_11_18.lean`". There are **15**; the two other dated
  siblings are `_2026_11_16` and `_2026_11_17`, which the glob excludes.

## The gate tried to account for everything, and the negative probes stopped it

The first run of the new classifier left 20 UNACCOUNTED. Fourteen were the
detector's own fault: the disclosure check searched for the NORMALISED token
inside the RAW LaTeX, where every such name is written `bochner\_minlos\_%
existence` with `\_` and `\allowbreak{}` -- so it matched nothing and
reported correctly-disclosed retirements as defects. The window is now taken
around the citation's own offset.

Then, with DATA and STEM added, **the negative probe
`Qq_no_such_stem_anywhere_zzz` classified as DATA.** The DATA index scans
`.py`/`.json`/`.csv` for quoted identifiers, and `codex/` holds the
instruments themselves -- so every control-probe name quoted inside
`chapter_lean_gate.py` had become a "data key". **A gate that can read its own
source will account for anything.** `codex/` is now excluded from the DATA
pool and from the file half of the STEM pool.

That is the whole reason the control set carries three negatives
(`PF.ControlProbe_DoesNotExist`, `Qq_no_such_stem_anywhere_zzz`, and
`ConsciousnessField` presented with a passage that identifies nothing). A
permissive class is indistinguishable from a correct one until something that
*must* fail is run through it. All 17 controls pass on the run that produced
the numbers above.

## Book gate

`\allowdisplaybreaks` moved below the `amsmath` load (it sat five lines
above, undefined, erroring and ignored). The effect is exactly what the
comment beside it predicted:

| | before | after |
|---|---|---|
| hard errors | 1 | **0** |
| pages | 1,167 | **1,163** |
| overfull vbox | 3 | **2** |
| overfull hbox | 499 | 499 |
| undefined refs / cites | 0 / 0 | 0 / 0 |

**The book now builds with zero LaTeX errors**, four pages shorter because
tall displays break between rows instead of being set whole, and with one
fewer overfull vbox. The committed gate line "0 LaTeX errors" finally
reproduces -- it did not before.

## Superseded

`codex/citation_triage.py` and `codex/citation_residue_disclosed.py` are
folded into the gate and removed: three instruments answering one question
drift apart, and theirs would now report different numbers.
`codex/citation_evidence.py` stays as a diagnostic -- it answers a different
question (where does this token's text actually occur, and did it ever exist).
