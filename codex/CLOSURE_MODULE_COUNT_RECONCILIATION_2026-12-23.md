# Closure module counts — three figures, unreconciled

**Opened 2026-12-23. Status: OPEN. Needs one dedicated-hardware run to close.**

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
