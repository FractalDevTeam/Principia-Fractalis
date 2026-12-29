# REV2 CONTENT-COMPLETENESS AUDIT — 2026-12-20

**Verdict: Revision 2 is structurally sound. No content loss detected.**
The relocation mechanism the rebuild method prescribes is working. Two small
pre-existing defects found, neither caused by the rebuild.

Run read-only on the Acer (`~/pfaudit-20261220`) while the T=15 build held
Legion. Nothing in `codex/` covered this — no file there even named rev2.

## Why this was asked

Two instances of content apparently missing from rev2 were already known:
`ch34A_substrate_theorem.tex` (2,249 lines, master-only) and the ch04
"Emergent Locality: The Local Net" subsection, found 2026-12-20 by accident
while chasing a Lean citation. Nobody had checked systematically, and rev2 **is**
the submission.

## Method, and the trap it had to avoid

Compared `\label{}` anchors, master_folder/chapters vs pf-rev2-20261213.

**The first pass compared chapters to chapters and was WRONG.** The rebuild
method ([[project_revision2_rebuild_from_original_2026-12-13]]) is binding and
says *"All corrections and ledgers go to the BACK, in full. Nothing deleted."*
So a label absent from `rev2/chapters` but present in `rev2/backmatter` is the
method **working**. Only tree-wide absence counts. **Normalise before an absence
claim.** [[feedback_absence_needs_naming_sweep]]

## Numbers

| | |
|---|---|
| master_folder/chapters labels | 779 |
| rev2/chapters labels | 682 |
| absent from rev2/**chapters** | 122 |
| → resolve elsewhere in the rev2 tree | 7 |
| → absent from the **entire** rev2 tree | **115** |
| of the 115: heading text survives in rev2 | 35 (anchor-only) |
| of the 115: no heading trace | 80 |
| of the 115: `ch34A` (known, tracked separately) | 62 |

rev2 is 26,301 lines against master's 34,009 — but **shorter is explicitly
sanctioned** by the method (*"No new AI prose filling gaps… Shorter is fine."*).

## The label count is NOT a content count — content probes decided it

Eight high-value items were probed by distinctive **text**, not by label:

| item | where it actually is in rev2 |
|---|---|
| ternary local net (**spine**) | `backmatter/record/ch04.tex` + `revision_record.tex` |
| Haag–Kastler net axioms | `chapters/ch04_timeless_field.tex` **+** record |
| π·10 scaling law | `chapters/ch07`, `chapters/ch09` **+** record |
| w₀ dark-energy relation | `chapters/ch26` **+** record |
| OpenAI NS corroboration | `backmatter/record/ch22.tex` + record |
| Lean4Lean re-verification | `backmatter/record/ch34.tex` + record |
| "Emergent Locality" (as a heading) | absent — but its *content* (ternary net, Haag) is present |
| "Two-Anchor Cascade Verification" | absent — **and correctly so**, see below |

`revision_record.tex` is **1,257,014 bytes** across **47** per-chapter record
files. ch34 accounts fully: master 1,219 lines → rev2 778 (chapter) + 508
(record) = 1,286.

**So the 115 are LOST ANCHORS, not lost content.** What a dangling anchor costs
is `\ref` resolution and any external citation — not the argument.

## SOME ABSENCES ARE THE POINT, NOT A DEFECT

`sec:two-anchor-verification` is gone from rev2 and **must stay gone**.
`INSTRUCTIONS_FOR_EVERY_AI §0.2` retired the two-anchor framing outright: NS is
**not** a settled anchor, and *"the 'settled anchor' framing was an error and is
retired."* Perelman still appears in 6 rev2 files and Poincaré in 20, so the one
real anchor is intact. **Never 'restore' this section.**
[[project_anchor_set_is_one_2026-11-28]]

This is the audit's main methodological warning: **a diff against master
measures divergence, not correctness.** master_folder carries retired framings
that rev2 deliberately dropped. Every absence needs adjudication against §0
before anyone calls it a regression.

## The two real defects, neither caused by the rebuild

**1. Two Lean `\ref` citations point at labels that exist in NEITHER tree:**

    eq:f-n                        PF/NSBase3SelfSimilarity.lean
    eq:no-blowup-cascade-vs-crow  PF/NSCascadeCrowBound.lean

Absent from master_folder *and* rev2, so these are **pre-existing dangling
citations**, not rev2 breakage. Both in the NS lane. Actionable and small.

**2. `ch34A_substrate_theorem.tex` is in neither the book nor rev2** — 62 of the
115 lost labels are its. Already recorded at
[[project_ch34A_missing_from_the_book_2026-12-18]]; this audit confirms the
scope (`thm:pf-substrate-theorem`, `thm:strict-minimality`,
`thm:substrate-as-toe-form`, `cor:9-exactly-minimal`, the α-substrate reference
table, all six consequence groups). **Editorial decision, Pablo's.**

## What Lean is NOT exposed to

**0 of the 115 lost labels are cited by any Lean docstring.** The 12-17 citation
campaign repaired 2026-12-20 is unaffected — it cites 10 distinct labels, 8 of
which resolve in rev2, and the 2 that don't are defect 1 above.

## Reproduce

    ~/pfaudit-20261220/decompose_rev2_gaps.py      # classify C / R / D
    normalize_rev2_gaps.sh                          # normalise against whole tree

Inputs are text-only copies of both `chapters/` dirs (3.1 MB). Read-only.
