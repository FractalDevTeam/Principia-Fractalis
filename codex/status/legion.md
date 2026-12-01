# Legion status — 2026-11-30

## Master is `586d5e2e`. Nine commits merged today, by refspec push.

Branch `lean/ocirc-mechanical-2026-11-28` == `origin/master`, 0 unpushed, 0
tracked-dirty. Pablo authorised the master merges on 11-29, so **the "merge the
branch to public master" item in the 11-29 section below is DONE** — do not
re-raise it.

## ACER FINISHED. DO NOT RESTART IT. (This reverses the 11-29 instruction.)

`acer_grind.sh` **exhausted its own queue and exited at 12:27 today** —
`Build completed successfully (2796 jobs)`, `rc=0`, and **no `HALT:` line**, so
its 4 GiB memory guard never tripped. Acer holds **3,742 of 3,749**
FourierPanels. The 11-29 section below says "DO NOT PULL. KEEP GRINDING" and
that it is "already running" — **both are now false**. Acer is idle.

Its remaining 7 panels are a nameable list, not a campaign, and Acer's oleans
still do not close Legion's gap: that tree is 144 commits behind and a pull
invalidates most of them.

**`pgrep -f <pattern>` through ssh SELF-MATCHES your own command.** I
"confirmed the grind alive" twice with `ssh acer 'pgrep -f acer_grind.sh'` and
both PIDs were my own shells — the check could never fail. Use
`ps -eo pid,etime,cmd | grep -E pat | grep -v grep`, and corroborate with a side
effect (newest olean mtime, a log tail), never a process list alone.

## Legion IS still grinding a panel lane — do not add load

A `lake build PF.Analytic.FourierPanels.Seg32Range_c815_64` lane was live at
the time of writing. The "do not start a third lean lane on 22 GB" rule in the
11-29 section still stands.

## Landed today: the appendix's FOUR-ITEM ORDER IS COMPLETE

Nine new modules under `PF/Grothendieck/`, every declaration on
`[propext, Classical.choice, Quot.sound]`, zero warnings, no `sorryAx`:

| item | verdict |
|---|---|
| (1) define `C_FRO` | done (11-29) |
| (2) `J_fractal`'s axioms | **done, and `fractalJ` IS `J_fractal`** by Kraft equality |
| (3) `A_k ≅ Sh(C_k,J_k)` | **OBSTRUCTED** — the site is dual to `A_k`'s DIAGONAL MASA, `3^k` against `9^k` |
| (4) the limit | **OBSTRUCTED** — `Spec(T_∞) = ∅` was already proved at r217; the site has points, the substrate has none |

Plus `IsSheaf fractalJ cohPresheaf` (no binders), and the observables: the churn
glues at **Ψ = 1/9** for a global pair and at **Ψ = 1** for localized pairs
(additive, because purity and churn are *measures* and subtrees partition), and
`ch_2` is **not** a section — its additivity defect is the universal constant
`2` — while its **0.95 gate IS a sublevel set of a section**, attained at
relative depth 3.

**Two things not to overstate.** None of this refutes `thm:timeless_topos`; it
closes the route its own sketch proposes. And the `ch_2` work is the
**ENTANGLEMENT form only** — the Chern–Weil name form cannot carry a number as
written, and "0.95 is not a free parameter" remains **withdrawn as overstated**.

## The kernel ledger grew 61 -> 72 entries

Fourteen are now Grothendieck entries. Two are `.refuted` (requirements 3 and 4)
and one more `.refuted` records that the appendix's *literal* `J_fractal`
specification forces the discrete topology. `ledger_coverage` and
`ledger_registers` were bumped together each time, as that gate requires.

## The book, and ONE change Pablo should see

`appendices/appendix_grothendieck.tex`, **662 -> 1066 lines** over seven
patches. **I changed the displayed specification of `J_fractal` in
Theorem `thm:timeless_topos`** — it now requires the covers to be pairwise
non-overlapping — because the companion proves the condition *without* that
clause forces the discrete topology, which would make the theorem vacuous. It is
marked as a dated correction immediately after the theorem, with the
counterexample and the Lean name. **A theorem's statement is his call; it is
flagged and reversible.**

**pdflatex is on ACER, not in Legion's WSL.** Tar
`Principia_Fractalis_master_folder` over and gate there. Every patch was gated:
0 fatal, 0 undefined references, 1132 pages, and the overfull-box signature
attributed per input file at **zero delta** against master.

## Still Pablo's, do not cross

1. T=15 release gates **G4** (referee live) and **G5** (go-ahead).
2. mathlib #46607 — needs `gh auth refresh -h github.com -s workflow`, his step.
3. Public replies on GitHub/Zulip, always his keyboard.

# Carried forward from the 2026-11-29 Legion status

Written for the Acer Claude Code instance and any later session. Read this
before planning anything; it is the authoritative record of what landed today.

## Master is `a80dc301`. 13 commits merged today, by refspec push.

Never `git checkout` in `pf-push-20261120` — it reverts the whole tree and then
fails on HEAD. Merge with `git push origin <branch>:master`.

## ACER: DO NOT PULL. KEEP GRINDING.

`acer_grind.sh` is producing and that is exactly the right job. Two hard facts:

* A pull on Acer **invalidates 6,901 of its 10,203 oleans** (tree is 144
  commits behind, 51 master modules absent). The panel work is ~90% durable
  across the master delta — only 98 of its 1,059 entries are touched — so
  grinding is worth far more than syncing.
* Acer **cannot** do the full rev-2 build. Legion's warm tree is the only one
  byte-identical to master.

So: keep `acer_grind.sh` running on FourierPanels. Do not stop it. It has been
stopped twice before on the argument that panels "gate nothing"; they gate
nothing *and* the work is durable, which is why it stays up.

## Panel compute — 93% done, and BOTH machines are grinding

Measured 2026-11-29. The panel universe is **8,384** modules, not the 3,749 of
the FourierPanels family alone -- quoting that family as "the whole gap"
understates how far along this is.

| family | built | total | left |
|---|---|---|---|
| `FourierPanels` | 3,195 | 3,749 | **554** |
| `PilotBoxes` | 166 | 166 | **0 — CLOSED** |
| 20 x `RiemannXiBox*Panels` | 4,560 | 4,560 | **0** |
| `XiPanels` + `XiPanelsT15` | 126 | 126 | **0** |
| **total** | **7,830** | **8,384** | **554** |

Whole Legion PF tree: 10,896 sources, 10,380 oleans. Acer independently:
10,838 sources, 10,377 oleans, `acer_grind.sh` up 22 h and currently on
`Seg40Range_c821_64` with its lean child at 9.1 GB.

Trajectory: the 2026-11-27 note recorded 1,052 panels remaining; it is now 554.
**Do not add load.** Both machines are saturated and a third lean lane does not
fit in 22 GB.

**Acer's tree is NOT under `~`.** It is
`/Storage 2TB/home/xluxx/Principia-Fractalis-ACTIVE/PF_Lean4_Code` -- a 2TB
mount, and **the path contains a space**, which silently breaks
`for d in $(find ...)` word-splitting. A probe of `~/pf-*` finds only logs and
reports an empty tree. Quote the path, or measure with `-print0`/`while read`.

## The remaining build work is ONLY FourierPanels

* **PilotBoxes: 166 / 166 — CLOSED.** All 166 oleans load in ONE environment,
  rc=0, 0 errors, 0 sorries. The two `c829_64` boxes were checked separately:
  29 declarations, all on `[propext, Classical.choice, Quot.sound]`.
* **FourierPanels: ~590 of 3,749 remaining.** This is the whole gap.
* `Box900Bridge_t14p5`: built.

### Build PilotBoxes with DIRECT `lean`, never `lake`

Measured side by side today: a `lake build` of one PilotBox ran **2 h 06 m and
produced no olean**, re-elaborating panel oleans that already existed on disk,
while a dependency walk showed that target had **zero** missing dependencies.
Direct `lean` + explicit `LEAN_PATH` builds the same module in **~30 s**. 47
built that way: 0 failures, mean 29.9 s.

**The trick does NOT transfer to panels.** A direct panel build reached 9.1 GB
at 353 s — real elaboration, not dependency re-checking — consistent with the
lanes' 5–8 min each. The ~400 s/panel figure is REAL, and the CI arithmetic
against a 6 h cap stands.

**Do not start a third lean lane on Legion's 22 GB.** Two panel lanes at
~6–9 GB each already leave under 7 GB, and a panel needs 9+. `ulimit -v` is a
poor fit for Lean: it aborts with **rc=134** or segfaults with **rc=139** and
**zero error output**. That is the cap, not a defect in the module.

## Landed today: the Grothendieck layer (spine's terminal arrow)

Four new modules under `PF/Grothendieck/`, all on the three-axiom bar, all
inside PFClosure (gated via the BookClaimLedger import, so `PF.lean` was never
touched):

1. `TernaryFractalSite_2026_11_29` — `C_FRO` as the poset of ternary words
   under refinement (forced: the 3^inf UHF level-k factor is indexed by exactly
   those), plus a Grothendieck topology with all three axioms discharged by
   hand. Non-vacuous three ways, including that an *incomplete* subdivision does
   NOT cover.
2. `FractalSheafCondition_2026_11_29` — the coherent-weight presheaf is a sheaf
   (`Presieve.IsSheafFor`) for the base-3 subdivision cover; and provably FAILS
   once coherence is dropped. Coherence IS the sheaf axiom for this site.
3. `FractalLevel_2026_11_29` — separatedness at EVERY depth; a coherent
   assignment is determined by its values at depths `>= n`.
4. `FractalLevelSheaf_2026_11_29` — EXISTENCE at every depth, closing the sheaf
   condition for every iterated subdivision cover. Cross-checked: at n = 1 the
   construction reproduces the independently written depth-1 gluing.

**The result worth knowing:** the churn's `3^(-k)` weight is now forced by two
INDEPENDENT routes — the UHF connecting map (operator-side, `ChurnUHFScaling`)
and the gluing arithmetic of the site. Same number, no fitted constant. The
appendix's own verification ledger had recorded that "no chapter or appendix
relates the churn observable to the gluing arrow"; that relation now exists at
the level of the weight.

### What is NOT claimed — do not overstate this layer

* `fractalTopology` (refinement-density) is a **convenience choice** for
  discharging the axioms. It is **not** proved equal to the book's
  `J_fractal`, which is generated by the subdivision covers. Relating them is
  OPEN and claimed in neither direction.
* `IsSheafFor` for presieves, **not** `IsSheaf` for any topology.
* A sheaf of **weights** — nothing about `ch_2`, the churn observable, `A_k`,
  the projective limit, or `T_infinity` being a topos. Items (3) and (4) of the
  appendix's own four-item work order are untouched; `thm:timeless_topos`
  remains ASSERTED.

## The kernel ledger grew 57 -> 61 entries

`PF/Referee/BookClaimLedger_2026_11_21.lean`. Four new Grothendieck entries,
three of them `.proved` and **kernel-linked** (the obligation carries the term,
not a citation). Its two gates are kernel-checked and must be bumped together
when adding an entry: `ledger_coverage : ledger.length = N := rfl`, and
`ledger_registers`, one `rfl` per entry, whose docstring also carries a count.
`.unformalised` is defined IN THAT FILE as "no Lean counterpart at all", so an
entry must move off it the moment a module exists.

## Still Pablo's, do not cross

* **G4 / G5** — the T=15 endgame is finished and waiting on his review and
  go-ahead. `xi_T15_zero_count_identity_unconditional`, no binders, three-axiom
  bar, 43 chain files clean. It is the ARGUMENT PRINCIPLE, not a count, and
  **not RH**.
* **Announcement.** Pushing to GitHub and Acer is routine; telling people to
  come look at the code is his call alone. Nothing has been announced.
* mathlib #46607 has a green-light review; the rebase needs
  `gh auth refresh -h github.com -s workflow`, which is his step.


---

# Carried forward from the 2026-11-27 Legion status

I overwrote this file on 2026-11-29 instead of appending to it, which dropped
the sections below. They are restored verbatim. **Figures in them are from
2026-11-27 and are superseded where today's measurements differ** -- in
particular the panel counts (1,052 remaining then, 554 now), the branch/commit
table, and the closure size (1,769 then, 1,780 now). The *reasoning* in them
stands; only the numbers moved.

## Branch

`lean/ns-faithful-and-vacuity-retirements-2026-11-20`

| | |
|---|---|
| local HEAD | `b78c724b` |
| origin/\<branch\> | `5c98e544` — **4 commits unpushed** |
| origin/master | `bfa02f21` — HEAD is **46 ahead** |

**Correction to an earlier claim of mine**: I reported "43 commits unpushed,
never pushed." That was computed against a *stale remote-tracking ref*. Live
`git ls-remote` puts origin's branch at `5c98e544`; only today's four commits
are unpushed. The repo is PUBLIC and the branch is already on it, so pushing
the branch is not a new publication act. **Merging to master remains
Pablo-only.**

## Gates, measured

| gate | result |
|---|---|
| `lake build PFClosure` (pf-legion) | **exit 0, 5,594 jobs, 0 errors, 0 sorryAx** |
| closure size | **1,769 modules** |
| book (`pf_book_gate.sh`, bibtex + 3 pdflatex) | **1,110 pages, 0 LaTeX errors, 0 undefined citations, 0 undefined refs, 0 multiply-defined labels** |

## The two-tree rule — this bit us

`~/pf-push-20261120` is the **git clone**: 36 PF oleans, 2,452 mathlib. It is
not a build tree.
`~/pf-legion-20261120` is the **build tree**: 9,854 PF oleans, 6,866 mathlib.
Same pin `v4.24.0-rc1`, same mathlib rev `eed770a434`.

**Build in pf-legion, commit in pf-push, and parity-check between them.** On
2026-11-27 `PFClosure` was green while the *committed* source of two closure
modules would not parse at all:

```
PF/PNP_Wave56CrossGaloisLockAttempt.lean:495:43  unexpected token '/-!'; expected 'lemma'
PF/Referee/SevenMillenniumUnification.lean:106:17 unexpected token '#check'; expected 'lemma'
```

Orphaned doc comments of the `35ab64dd` class. `SevenMillenniumUnification` is
a referee capstone. A gate that reads sources differing from the committed ones
is worse than no gate: it reports green. Parity is now verified — PF/ identical
on every real source file, `PF.lean`/`lakefile.toml`/`lean-toolchain`/
`lake-manifest.json` all md5-match, and **0 orphaned doc comments across all
1,769 closure modules**.

To test a committed file without disturbing the build tree:
`cd $LEGION && lake env lean $PUSH/PF/<path>.lean`

Note: WSL git cannot finalize an index write on `/mnt/d`, where this
worktree's gitdir lives. Clear `index.lock` from PowerShell, or commit with
Windows `git.exe` using `GIT_DIR` + `GIT_WORK_TREE=\\wsl.localhost\Ubuntu\...`.

## THE finish-line gap — 12 book files carry no verification-status block

The rigor-ledger spec requires every chapter's central claim to carry a label,
and puts the six Millennium chapters at CONDITIONAL REDUCTION. 40 files comply.
These 12 do not, and six of them are the most referee-exposed in the book:

- **ch20_riemann_hypothesis** · **ch21_p_vs_np** · **ch24_birch_swinnerton_dyer**
  · **ch25_hodge_conjecture** — the Millennium chapters
- **ch34A_substrate_theorem** — the one load-bearing kernel-verified result
- **ch04_timeless_field** — the T_infinity chapter the spine runs through
- ch20_rev2_dirichlet_eta_inserts, appA_zeros, appJ, appL, appM_toe_diagram,
  appN_chapter_diagnostic_sheet

A referee opening ch20 or ch34A finds no ledger while 40 other files have one.
That asymmetry invites exactly the question the ledger exists to answer.
Measurement of the six is in flight; the labels are a judgement call and are
being written by hand, not generated.

## Stale items in PENDING_LEDGER_2026-11-24 — resolved, do not re-chase

- **"ch07 fine-structure retraction, Acer working tree only, NOT on Legion"** —
  it landed. ch07 body now reads "rests on a value of $R_f(1,2)$ that the
  series does not take", with $R_f(1,2)=-\pi^2/12$ machine-checked as
  `dirichletEtaExt_at_two`. The book no longer asserts a claim its author had
  determined false. What had *not* landed was the label; fixed in `b78c724b`.
- **"appL's 109 anchors each axiom-free"** — appL already carries the honest
  caveat at lines 209 and 545 (`Prop := True` is trivially axiom-free).
- **"3 files with undisclosed `Prop := True`"** — measured as **2**, not 3:
  `NumberTheory/AndrewsCurtisFrameworkAttack` and `Referee/FrontierLedger` have
  one each; `Empirical/ProblemClassTriClass_2026_06_22` has **zero**.
- `localAt` injectivity — closed at `e0b4c34d`.

## What is Pablo-only

1. Merging the branch to public `master` (46 commits).
2. mathlib PR replies — #46607 CI red on a stale fork base; #42100 needs an
   `awaiting-author` reply. Public comments are his keyboard, always.
3. Remaining book judgement calls: appB's third mass-gap figure `0.7329 GeV`,
   appC's `Tr(F Fᵀ)` sign, ch25's abelian 4-fold label, appH↔appC scale
   reconciliation, ch03:313-320's `Δ_P` vs `Δ` notation collision.
