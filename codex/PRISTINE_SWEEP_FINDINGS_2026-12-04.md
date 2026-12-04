# Pristine audit, re-run — findings

**Date:** 2026-12-04 (sweep ran 2026-12-03T22:12 → 2026-12-04T05:02;
regressions repaired and re-gated the same day).
**Authorization:** Pablo — "re-run the pristine-module audit behind the cover's
stale 2026-10-07 figure", then "fix the three regressions".
**Instrument:** the repo's own — `scripts/gate_sweep_1007.py` driving
`scripts/pristine_gate.sh`. No reimplementation; the only thing supplied from
outside is where the tree and output live.
**Baseline:** `codex/PRISTINE_SWEEP_2026-10-07.tsv` — 909 PRISTINE / 546 FAILED
of 1455, which is exactly the figure the cover page carried.
**Result:** `codex/PRISTINE_SWEEP_2026-12-03.tsv` — 1811 rows, 6.3 h of gate
time.

---

## 1. The measurement

| | 2026-10-07 | 2026-12-04 |
|---|---:|---:|
| closure size | 1455 | **1811** |
| PRISTINE | 909 | **1221** |
| FAILED | 546 | **589** |
| not gateable | 0 | 1 (the root, §4) |
| **PRISTINE share of gated** | **62.5%** | **67.5%** |

The share rose 5.0 points **while the corpus grew by 356 modules**.

## 2. What happened to the 1455 modules the baseline measured

| transition | count |
|---|---:|
| PRISTINE → PRISTINE | 905 |
| FAILED → **PRISTINE** | **69 repaired** |
| FAILED → FAILED | 480 |
| PRISTINE → FAILED | **0** |
| PRISTINE → not gateable | 1 |
| **left the closure** | **0** |

Nothing was dropped or hidden: every module the baseline measured is still in
the closure and still measured. **No module that was pristine in October has
fallen out of pristine** — across the O-CIRC repair campaign, the Grothendieck
work, the external-RH bridge, the BSD rank engine, and everything since.

The 356 modules added since October gate at **69.4% pristine** (247 / 109) —
slightly *better* than the legacy corpus, so new work is not diluting the
figure.

## 3. The three regressions: found, diagnosed, repaired

The sweep found 3 modules that were PRISTINE on 2026-10-07 and failed criterion
(d) — one unused binder each. All three were last touched by the **2026-11-10
"content burn / RESTATE" campaign**. All three are now repaired and re-gated
PRISTINE on every criterion.

### Wave50 / Wave51 — a vacuous universal, and the real defect

```lean
def Wave50HodgeCodim2CMCubeFirstPrinciplesProven : Prop :=
  ∀ class_idx : ℕ,                                    -- never used
    HodgeConjectureChow (CodimTwoAmbient …cy3Dim22) 2
```

Three facts settle this:

1. `HodgeConjectureChow X p` unfolds to
   `∀ ξ, IsHodgeClass ξ → ∃ a : ChowGroup X p, cycleClass a = ξ` — it **already
   quantifies over every Hodge class internally** and takes no class index.
2. The capstones *do* take `class_idx`, but only their conjunct **(4)**,
   `HodgeAlgebraicRepresentation … class_idx`, uses it. Conjunct **(1)** — the
   one these Props extract with `.1` — is constant in `class_idx`.
3. ℕ is nonempty, so `∀ n : ℕ, P` **is** `P`.

So the binder advertised parametricity over Hodge classes that the statement
does not have, on a Prop that already carried the universal it was pretending
to add. This is exactly the shape
`Referee/MinimalRigidityFamilyStatus_2026_12_02.parametric_clause_is_its_constant_instance`
names and proves — and the campaign whose purpose was to replace `Prop := True`
markers with real content introduced it.

**Repair:** the vacuous binder is removed and the capstone instantiated at `0`,
since the extracted conjunct ignores the index. Logically equivalent, and the
declaration no longer claims a parameter it ignores. Four sites per module: the
`def`, the structure field type, the field instantiation, and the standalone
`_holds` theorem. A dated `-- 2026-12-04 CORRECTION:` note records the reasoning
in place.

This is **not** a downgrade under the no-downgrades rule: no claim is weakened,
`(∀ n : ℕ, P) ↔ P`, and what is removed is a false impression of generality.

### Wave24 — benign by comparison

`PolylogResonanceOrthogonalityProven` *is* genuinely parametric
(`∀ {α : ℝ}, √2 ≤ α → …`, and the body uses `α` throughout). Only the proof
term over-bound: `fun {α} hα =>` where `α` is already determined by `hα`'s type.
Renamed to `_α`, which the linter exempts. **Zero semantic change.**

**Verification:** `Build completed successfully (3695 jobs)`, exit 0, capstones
on the three-axiom bar, and all three modules re-gate PRISTINE with every
criterion PASS — including (e), which now reports 5, 9 and 9 Prop definitions
each carrying a satisfiability witness.

## 4. The root module is not gateable, and why

`PF` is recorded `SKIPPED-GLOB`, not a verdict. `lake build PF` resolves to the
**globbing library target**, and the globs were added **2026-11-22 — after the
baseline**. Where October gated the root in 3.6 s, it now tries to rebuild the
**8561 out-of-closure modules** whose oleans the comment-only author-line pass
invalidated, with a parallelism Lake 5.0.0 provides no flag to cap. It timed out
at 900 s and exhausted a 21 GB box.

One module of 1811, excluded from the shares and named explicitly rather than
recorded as a meaningless `TIMEOUT`.

## 5. The instruments were broken, and one criterion was dead

**40 occurrences of `/Storage 2TB/home/xluxx/Principia-Fractalis-ACTIVE` across
31 scripts, and that path does not exist** — the repo changed machines and the
hardcoded roots did not follow. Repaired for the four scripts on the audit path
(`e1a10136f`), extending the `PF_TREE` convention `pristine_gate.sh` already
used, with the old value kept as the default.

**The consequence was not cosmetic.** `semantic_hygiene_gate.py` *is* criterion
(f). With a dead root it answered "module not found" for every module, so the
gate printed

    ----  (f) semantic hygiene: module source not resolvable -- skipped

and **criterion (f) was dead corpus-wide, on exit code 0**. The baseline's 468
`(f)` entries prove it worked in October, when that path was live. It works
again now.

The remaining 27 scripts are untouched: several target machines that are gone,
and a blind rewrite of untestable one-offs is how an instrument breaks silently.
They belong to the repo-reproducibility cleanup.

## 6. Criterion breakdown, and how to read it

Counts are from the sweep as recorded, before the §3 repair.

| criterion | 2026-10-07 | 2026-12-04 |
|---|---:|---:|
| (d) unused binders | 67 | 83 |
| (d2) PremiseAudit semantic | 275 | 302 |
| (e) Prop without witness | 372 | 360 |
| (f) *diagnostic echoes* | 468 | 412 |

PremiseAudit findings: DEAD 370 → 421, CONTAINED 375 → 437, VACUOUS 29 → 27.

Two cautions, both load-bearing:

- **(f) never caused a verdict** in either run. `pristine_gate.sh` treats it as
  diagnostic unless `--semantic-strict`, which the driver does not pass; it
  merely echoes the hygiene tool's own `FAIL (f)` lines, which the driver's
  regex then records. Counting them as failures would overstate both runs.
- **The absolute counts rise because the corpus grew by 356 modules.** The
  shares are what moved favourably. (d) and (d2) rising while the pristine share
  also rises is consistent arithmetic, not a contradiction.

## 7. Verification conditions of the run

- Warm tree synced to **master parity** before gating — 10,928 files identical,
  0 differing, `.lake` preserved — because criterion (a) uses lake's *content
  hash*, so the audit must run on the bytes being shipped. 4,366 warm files
  backed up to `warm_presync_20261203_214826`.
- Full closure rebuilt on those exact bytes first: **`Build completed
  successfully (5636 jobs)`, 0 errors, 0 `sorryAx`.**
- Two-sided control before trusting the gate, because one that answers the same
  way for everything is invisible in a tally:
  `HodgeMathlibBridges` → PRISTINE (baseline: PRISTINE),
  `Bridge4_Hodge_SubstrateDischarge` → FAILED on (d2) with 3 PremiseAudit
  findings (baseline: FAILED, same criteria).
- The sweep was killed four times by the box's low-memory watchdog and resumed
  each time; the driver skips modules already in the TSV, so each kill cost only
  the module in flight. Orphaned `probe_gate_*.lean` files were cleared from the
  tree root between resumes — the `PF` glob would otherwise try to compile them.
- One interim figure of my own had to be discarded: "gone since 10-07: 1187"
  was an artifact of reading an alphabetically-incomplete sweep. The true answer
  is **0**.

## 8. What the cover now says, and what it still does not claim

`frontmatter/title.tex` previously carried the 2026-10-07 figure. It now reads
the 2026-12-04 measurement, cites the baseline it improves on, and states the
root-aggregator exclusion rather than quietly dropping it.

**Still not claimed:** this is the six-criterion mechanical gate, not a
statement that the corpus is correct. **589 modules fail it**, and the largest
single cause remains (e) — a Prop-valued definition with no authored
satisfiability witness, which is an *unmet obligation*, not a proof that the
predicate is empty.
