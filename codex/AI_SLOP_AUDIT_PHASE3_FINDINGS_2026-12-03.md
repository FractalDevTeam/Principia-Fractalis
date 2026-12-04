# AI-slop audit Phase 3 — the window Phase 1 never saw

**Date:** 2026-12-03.
**Authorization:** Pablo, "do the ai slop pass", 2026-12-03.
**Prior phases:** `codex/AI_SLOP_AUDIT_FULL_CORPUS_SCOPE_2026-11-14.md` (scope),
`AI_SLOP_AUDIT_PHASE1_FINDINGS_2026-11-14.md` (findings),
`AI_SLOP_AUDIT_LOG_2026-11-14.tsv` (150 rows), Phase 2 = `56a541c6`.
**Baseline:** `56a541c6..HEAD`, i.e. everything written after Phase 1 ran.
**Scope:** book only; **added lines only**.

> **PROVENANCE CORRECTION, 2026-12-04.** This scope was chosen on the reading
> that added lines are AI-authored *in contrast to* an earlier human baseline.
> That contrast does not exist. The audit's own baseline `1722ddfd`
> (2026-07-24) contains raw assistant chat text -- "the user said" x1,
> "Let me recalculate" x1, "Wait," x2; ch11's original line was
> *"Wait, the user said 78. Let me recalculate including all degrees of
> freedom:"* -- and all 75 pre-baseline book commits sit under Pablo's git
> identity, so **git author is not prose author**. `pre_AI=Y` means only
> "present before 2026-07-24".
>
> Pablo, 2026-12-04: *"You wrote the book for me, so it's very important that
> you understand that."* Essentially all the prose is AI-written and Pablo is
> the author of record, so stratifying by an AI/human boundary measures
> nothing. The only questions that survive per sentence are whether it is
> **true** and whether it **reads like a working mathematician wrote it**. The
> low hit count below is partly an artifact of looking only at added lines.

---

## 0. Why there was a Phase 3 at all

Phase 1 swept the manuscript as it stood on 2026-11-14. It has since taken **83
commits and +6,214 lines across 48 files** — a body comparable to what Phase 1
audited, written entirely by AI sessions, and never swept. That window is this
phase.

## 1. Keyword battery: 6,245 added prose lines, one hit

Eleven **structural** tells from `codex/GLIMM_PAPER_STYLE_CHARTER.md`
(self-praise verbs, "it is worth noting", adverb openers, section narration,
LLM diction, "plays a crucial role", "serves to highlight", not-X-but-Y,
em-dash chains, self-summary, "deep insight"):

| pattern | hits |
|---|---:|
| all eleven combined | **1** |

The single hit is `ch34A:2031`, "so that law is not merely underived but
[unreachable]" — my own text. **Judged correct usage and left alone:** it
carries the J1 escalation (underived → unreachable), which is the verdict
itself, not scaffolding. Six such constructions exist across 38 live chapters;
the charter's "not more than once" rule governs a single short paper.

Deliberately **excluded** from the battery, per
`feedback_pablos_voice_is_not_slop`: profound / comprehensive / robust /
crucial / critical (left alone as an EDITORIAL decision, which is Pablo's to
make -- the earlier justification, "measured pre-AI therefore the author's
voice", rests on the broken inference corrected above), the `✓`
checkmarks, and the difficulty-legend glyphs. Sweeping those would be editing
the author.

## 2. Repetition instrument: this is where the slop was

A keyword sweep asks whether a word smells like AI. The objective question is
whether the same sentence got stamped in more than one place.

| measure | value |
|---|---:|
| distinct added sentences (≥45 chars, markup stripped) | 3,469 |
| sentences appearing in **more than one file** | **117** |
| sentences added 3+ times | 37 |

The 117 collapse to essentially **one artifact**: the 2026-11-28 Chern–Weil
campaign stamped a 9-line `ch_2`-disambiguation preamble, **byte-identical
(md5 `f105686b3a6a`), into 12 chapters** — ch04, 07, 09, 11, 12, 13, 14, 15,
18, 19, 27, 32. A referee reads the same ~150 words twelve times.

**Repaired, information-preserving.** All four labels the preamble cites
(`rem:ch2-matrix-range-2026-10-03`, `def:ch2-hat-rigorous`,
`rem:range-rigorous`, `prop:quantum-consciousness`) already live in **one
canonical home, `ch06_consciousness.tex`**. So the preamble was a duplicated
*explanation*, not a claim. Each chapter now keeps:

- its `\paragraph` heading, so the per-chapter declaration keeps its anchor;
- the name-vs-threshold distinction and the five-forms fact, by reference;
- the requirement that a chapter say which form it means;
- **its own finding, untouched** — and these genuinely differ: ch04's form is
  "void as written" (no Haar measure on a non-locally-compact
  `Aut(T_∞)`), while ch07/09/11/12/13/14/15/18/19/27/32 each report their own
  measured count (ch_2 written 14, 29, 33, 3, 19, 11, 7, 59, 7, 23, 11 times).

Net **−60 duplicate lines**. Verified after: braces balanced in all 12, all 12
per-chapter findings present, and all four labels still referenced (42 / 11 / 8
/ 16 times) — no orphaned definitions.

## 3. Two corrections to Phase 1

**(a) Phase 2 did not finish Tier A.** `56a541c6` touched ch09, ch10, ch20,
ch21, ch22 only. Two of the nine Tier A lines were never addressed and still
stood verbatim:

- `ch24:436` "Success rate: 100\% in tested cases"
- `ch25:556` "Success rate: 100\% of tested Hodge classes have σ ≥ 0.95"

Both are now scope-qualified in place, nothing removed. ch25 is the stronger
defect: its own next paragraph reports a **mean concentration of 0.6310** with
maximum 0.9893 for the Calabi–Yau cases, and **a mean of 0.6310 cannot arise if
every tested class exceeds 0.95**. The qualification states that arithmetic
plainly, declines to invent which subset the 100% summarises (the run data
cannot settle it), and routes the resolution to the author, consistent with
note (2) in the same table.

**(b) Phase 1's one "actual AI tic" is a FALSE POSITIVE.** Phase 1 §5 called
the `🎯` at `frontmatter/howto.tex:175` "one actual AI tic" and made amending it
an action item. It is not a tic: `preamble.tex:497–505` **defines** the margin
icons

    \newcommand{\iconcode}{\iconlevel{💻}}      \newcommand{\icongraph}{\iconlevel{📊}}
    \newcommand{\iconimportant}{\iconlevel{🎯}}  \newcommand{\iconwarning}{\iconlevel{⚠️}}

and `howto.tex:170–180` is the legend documenting them. Amending the legend
while the macro definitions stand would have desynchronised the two. **No
change made.**

Likewise the 🟢/🟡/🔴 glyphs — 248 occurrences, which a naive emoji sweep
flags — are the book's declared reading-difficulty system (`howto.tex:10`,
"Level 1: Intuitive (Green)"), used at the head of nearly every chapter and
backed by `\iconintuitive` / `\icontechnical` / `\iconresearch`. Author's
pedagogy, not slop. **Untouched.**

## 4. Confirmed already done

- Phase 2 item 2, sync `mathlib_candidates/NotFermat42Sub.lean`: **done**,
  0 triple-star lines remain.
- Phase 2 item 4, Tier B template openers (4 occurrences): **kept**, per Phase
  1's own recommendation that the opener is accurate and functions as a
  disclaimer.

## 5. Open, and the author's call — not slop

The seven `\icon*` macros in `preamble.tex:497–505` are **defined but never
invoked** (0 uses each across chapters, frontmatter and appendices). So
`howto.tex` documents a margin-icon apparatus the book never uses. That is a
small accuracy defect about the book's own furniture, and both repairs — delete
the legend, or start using the icons — change the book's pedagogy rather than
remove AI residue. Flagged, not acted on.

## 6. Verdict

The un-audited window is **structurally clean of the classic AI tells** — one
hit in 6,245 added prose lines, and that one correct. Its single real defect
was mechanical repetition, now consolidated. This reproduces Phase 1's headline
reversal from the other side: the AI sessions' failure mode in this corpus is
not purple prose, it is **stamping an accurate paragraph too many times**.

**Not rebuilt:** the PDF. A 1,173-page pdflatex run competes for RAM with the
`PFClosure` Lean build still running on Legion
(`infrastructure_book_gate_ooms_lean_builds`), so the rebuild is deferred until
that finishes. All edits are verified at the source level: brace balance,
label/ref integrity, and per-chapter content retention.
