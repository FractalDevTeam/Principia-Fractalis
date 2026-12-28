# Closure module counts — three figures, unreconciled

**Opened 2026-12-23. CLOSED 2026-12-28 — see "Resolution" at the end. No
dedicated-hardware run was needed: the history already contained two Lake runs
to validate the cheap method against.**

## The problem

Three places in this repository state the module count of PF.lean's
transitive closure. They disagree, and all three describe the same thing.

| Source | Figure | Dated | How it was obtained |
|---|---|---|---|
| `PF_Lean4_Code/lakefile.toml` (comment on the `PFClosure` target) | 1,641 | — | not recorded |
| `verify.sh` (comment above the AxiomCheck build step) | 1,653 | 2026-11-26 | Lake, per commit `5d93eec2` |
| `README.md` + `codex/FULL_CLOSURE_BUILD_EVIDENCE_2026-12-07.txt` | 1,811 | 2026-12-07 | Lake, full closure run on Legion |

The same `verify.sh` comment states the AxiomCheck closure at **501
modules**, measured 2026-11-26 as "a clean SUBSET of the full 1,653 (30%
of it)". `verify.sh` prints that 501 at runtime:

```
[3/5] Building the AxiomCheck closure (501 modules)...
```

That printed figure is what `docs/index.html` and
`docs/REFEREE_QUICKSTART.md` quote, deliberately — a referee sees the
same number on their own terminal. But if the full closure grew from
1,653 to 1,811 between 11-26 and 12-07, 501 has probably drifted too.

## Why this was not resolved from a static read

> **This section's conclusion is wrong, and the Resolution below says why
> (marked 2026-12-28, not deleted — it is the reasoning that cost the time).
> The walk reproduces Lake exactly. The two columns of the table below were
> measured five days and one import apart.**

An import-following walk over `^import PF\.` does **not** reproduce
Lake's figures and should not be used as a proxy. Measured 2026-12-23:

| Target | Import-following walk | Lake |
|---|---|---|
| PF.lean closure | 6,658 | 1,811 |
| AxiomCheck closure | 542 | 501 |

Stripping Lean block and line comments before the walk changes nothing
(542 either way), so comment-embedded `import` lines are *not* the
explanation — that hypothesis was floated in commit `5681155c` and is
wrong. The 3.7x gap on PF.lean means the walk is reaching modules Lake
excludes from the target, or Lake is reporting something narrower than
"modules in the closure". Either way, static analysis cannot settle it.

## What closes this

One run on hardware that can finish the closure. From `PF_Lean4_Code/`:

```bash
lake exe cache get
lake build PFClosure
```

Then record, below, from that run's own output:

- `PFClosure` modules, 0 unbuilt: `______`
- `Build completed successfully (N jobs)`: `______`
- AxiomCheck closure modules, from a `./verify.sh` run on the same
  commit: `______`
- Commit the run was made at: `______`
- Date: `______`

## Then update, in this order

1. `verify.sh` — the 501 in both the comment and the `echo` on the
   build step. The `echo` is referee-visible; it matters most.
2. `PF_Lean4_Code/lakefile.toml` — the `PFClosure` comment (1,641, and
   the "~10,870 modules" / "1,265 standalone leaf panels" figures beside
   it, which are also stale against README's 10,928 / 8,296).
3. `README.md` — the build-state table, if the new run supersedes
   2026-12-07.
4. `docs/index.html` and `docs/REFEREE_QUICKSTART.md` — both quote 501
   and the 1,811 full-closure figure. They mirror the above; update them
   last so they mirror something correct.

Nothing in this file is load-bearing for any mathematical claim. It is
here so the next person to notice the discrepancy does not have to
re-derive it, and so the referee-facing numbers can be corrected from
evidence rather than from each other.

---

## Resolution (2026-12-28)

**The walk was never wrong. The two numbers were measured at different
commits, and an import landed between them.**

Commit `31489d1b2`, 2026-12-09, added exactly one line to `PF.lean`:

```
import PF.Analytic.RiemannXiT15Endgame
```

Its own message records what that did: *"Brings 4,846 previously unimported
modules into the closure (the Box900Panels / FourierPanels / PilotBoxes
certification tree), every one already kernel-checked."*

    1,811  (Lake, 2026-12-07, at 18d2ac659)
  + 4,846  (the import, 2026-12-09, per 31489d1b2)
  +     1  (RiemannXiT15Endgame itself)
  = 6,658  (the walk, 2026-12-23 and 2026-12-28)

The table above compared a post-import walk against a pre-import build. The
3.7x gap was two dates, not a broken method.

### The method, validated against Lake at two commits

Checked out into detached worktrees and re-walked, so this is not an argument
from arithmetic alone:

| Commit | Date | Walk | What Lake recorded |
|---|---|---|---|
| `8e1f08351` | 2026-11-26 | closure **1,654**, AxiomCheck **501** | `FULL_CLOSURE_BUILD_EVIDENCE_2026-11-26.txt` opens at "closure 1,654 -> 1,685 modules (+31 ...)", the +31 landing after this commit; and `verify.sh`'s 501 |
| `18d2ac659` | 2026-12-07 | closure **1,811**, XiPanels inside **126** | `FULL_CLOSURE_BUILD_EVIDENCE_2026-12-07.txt`: "modules in PF.lean's transitive closure 1811 (0 unbuilt)", "XiPanels/XiPanelsT15 panels inside closure 126" |

Both reproduce to the module, including the 126-panel subfigure. Stripping
Lean comments changes nothing at either commit, as the original note said.

**So an import-following walk over first-party modules IS Lake's closure**, and
closure figures can be re-measured from a checkout in seconds rather than hours.
`tools/` has no script for it; the walk is twenty lines (BFS from `PF`, follow
`^import` into modules that exist in the tree, strip comments first so a
commented-out import is not followed).

### The answers the ticket asked for

Measured at HEAD, 2026-12-28:

- `PFClosure` modules: **6,658**
- modules under `PF/`: **10,930**; outside the closure **4,272** = 4,154 panels
  (4 families) + 118 other
- panels in the tree: **8,321** across 22 families; **4,167** now inside the
  closure, the 126 `XiPanels`/`XiPanelsT15` among them
- AxiomCheck closure: **542** (it was 501 on 2026-11-26 — it drifted too, as
  this ticket predicted)
- `#print axioms` commands inside the AxiomCheck closure: **2,571**, against the
  `PASS: 2515` that `verify.sh` printed on 2026-12-03

**Not answered, and it needs the run:** "0 unbuilt" for the closure *as it now
stands*. The committed end-to-end evidence covers 1,811 of today's 6,658; the
4,846 that joined were kernel-checked individually but never as a closure.
That is now stated at every referee-facing site rather than left implied.

### Updated, in the order this ticket prescribed

1. `verify.sh` — the `echo` (referee-visible) and the comment: 501 -> 542.
   Also two misquotes found while here: the comment described
   `FULL_CLOSURE_BUILD_EVIDENCE_2026-11-26.txt` as "1,653 modules ... 5398
   jobs"; that file says **1,685** and **5,502**. 1,653 appears nowhere in the
   evidence it cites. `README.md` carried the same misquote.
2. `PF_Lean4_Code/lakefile.toml` — done 2026-12-28 in commit `a9dfa002b`
   (1,641 -> 6,658; "~10,870 modules" -> 10,930; "1,265 standalone leaf
   panels" -> 3,915).
3. `README.md` — the closure figures, the panel decomposition, and the
   misquote. The dated 2026-12-07 build-state table is left as the record of
   what that run printed.
4. `docs/index.html` and `docs/REFEREE_QUICKSTART.md` — 501 -> 542, 1,811 ->
   6,658, the evidence-scope note, and an attribution on the `PASS: 2515`
   sample so it reads as output rather than as a constant. **`index.html` had
   been left self-contradictory**: an earlier commit this session corrected one
   site to 6,658 and left two at 1,811 on the same page.
