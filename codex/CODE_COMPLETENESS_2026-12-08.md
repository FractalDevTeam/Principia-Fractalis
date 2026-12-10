# Code completeness — items 1, 2, 5 closed, and one correction

Date: 2026-12-08. Master at time of writing: `db0fc6126`.

## Correction first: I reported "no empty axiom bars". There are 127.

The axiom census I ran on the `PFClosure` build counted only lines matching
`depends on axioms: [...]`. Lean prints the empty case differently —
`does not depend on any axioms` — so the census **structurally could not see
it** and returned a clean zero. Same failure shape as the `\allowbreak`
matcher and the `$`-anchored import walk: a check that cannot see its subject
reports good news.

Also correcting the rule I was carrying. My own note said an empty bar
"is DIAGNOSTIC, not stronger — identifies a `Prop := True` declaration". That
over-generalizes. An empty bar means the proof used **no axiom at all**, which
happens two ways. Measured split of the 127:

| | count | reading |
|---|---|---|
| statement is `True` | **21** | the diagnostic case — scope markers |
| real statement, no axiom needed | **103** | **stronger** than the three-axiom bar |
| statement not located by the indexer (struct fields) | 3 | — |

The 21 are almost entirely `*_referee_scope` and `*_substrate_position`
markers — the corpus's own convention for recording scope, consistent with the
disclosed `Prop := True` layer.

The 103 are real work and calling them vacuous would be a downgrade. They
include the audit layer that *proves* markers are hollow
(`true_conjunct_is_inert`, `provable_bundle_iff_True`,
`hodge_markers_and_anchors_disclosed`, `cy3_canonical_trivial_is_const_true`),
decidable arithmetic (`brown_4_5 : BrocardEquation 4 5`), and
`GIPredictionPredates_2026_06_24 : ∃ commit_date, …`.

A third blind pattern found the same way: my error grep was `error:`
throughout this session, and Lean also emits `error(lean.unknownIdentifier):`.
Re-checked the headline build against `error(`, bare `error`, `ERROR`,
`FAILED` — **the green verdict holds**. The only `error` hits in the log are
theorem names containing the word (`midpoint_rule_error`,
`omega_partial_error`), and the 12 `FAILED` hits are `info: Try this:` `ring`
tactic suggestions, pre-existing and benign.

## Item 1 — the 6,739 out-of-closure theorems

822 non-panel modules sit outside `PF.lean`'s closure (763 of them
`PF.Numerics`), carrying **6,739 theorem/lemma declarations** that no gate
reaches. `project_globs_hid_false_theorems_2026-11-22` records that this class
once hid three FALSE theorems, so it is the known-dangerous set.

**Bounded by construction, then spot-checked.** Measured across all 10,928
modules with comments stripped:

    project `axiom` declarations : 0
    native_decide               : 0
    real `sorry` / `admit`      : 0

The one `admit` hit is the English word inside a Lean string literal
("children admit no common refinement"). A theorem's axiom set can only
contain kernel axioms, `sorryAx`, `ofReduceBool` (from `native_decide`), or
project axioms — so with the last three at zero, every theorem in the tree, in
or out of the closure, can only reach
`[propext, Classical.choice, Quot.sound]`.

An argument is not evidence, so it was validated against the kernel: a
generated checker imported the 2 orphan modules plus **40 randomly sampled**
out-of-closure modules and ran **249 `#print axioms`**. Result:

    240  [propext, Classical.choice, Quot.sound]
      4  [propext]
      0  sorryAx
      0  empty bars
      3  my own bad namespace guesses (not corpus defects)

## Item 2 — the two modules verified by nothing

`PF.KMS.ModularFlowSeparationUnconditional_2026_11_28` (14 theorems) and
`PF.Referee.MordellWeilBridgeFirstInstances_2026_11_28` had **no olean at
all**. Both now elaborated directly against the pinned toolchain:

    rc=0  err=0  17s   ModularFlowSeparationUnconditional_2026_11_28
    rc=0  err=0   7s   MordellWeilBridgeFirstInstances_2026_11_28

Both are in the 249-declaration axiom check above and are clean.

## Item 5 — the README promised a verification that cannot run

It printed `cd PF_Lean4Lean && lake build` and described it as re-elaborating
"the substrate's load-bearing theorems". Measured: **41 `.lean` files, 0 build
artifacts**, and `PF_Lean4Lean/L4L_ARCHITECTURAL_DECISION.md` records
(2026-04-28) that the layer is **quarantined** — "not restored to active build
participation" — because restoring it would inflate the referee-visible axiom
count.

The decision is a real trade and documented. The README sentence was not: a
referee running that command would not get what it promised, and the structure
table described L4L as independent re-verification in the present tense. Both
now state the measured position — source present, build deliberately inactive,
re-verification **not claimed** — and cite the decision document.

## Acer — "make sure nothing's missing"

Acer (`192.168.0.94`) is on branch `lean/acer-runner-switch-2026-11-20` at
`21f7bf8b`, divergent from master, with 11 dirty paths. All of it was rescued
to `/home/xluxx/acer_rescue_20261208/` (115,860 bytes) **before** anything was
evaluated.

| item | verdict |
|---|---|
| 3 modified Lean files | **byte-identical to master** — nothing missing |
| ch07_constants.tex | **master is ahead** — 1,120 lines vs Acer's 1,039; master carries the 2026-11-29 "what that identification is, and is not" correction |
| ch09_spectral_unity.tex | **master is ahead** — 769 vs 725; master carries the "does not contain a complete proof … not offered as one" corrections |
| `codex/GITHUB_REPO_AUDIT_2026-11-16.md` | **already in master**; my first test read Acer's stale `origin/master` ref |
| `gravitational_reconnection_2026-11-10/paper_text.txt` | **genuinely missing — landed in this commit** (36,274 bytes) |
| `Makefile.gen`, `Makefile.gen.conf` | Coq build artifacts, not source |
| 2 `.before-*` files | local backups |

**One commit remains unmerged and is Pablo's decision:**
`21f7bf8b verify.yml: switch to self-hosted legion runner`. Master's workflow
still uses `runs-on: ubuntu-latest`. This is a material CI scope change — a
self-hosted Legion runner could gate more than the 501-module AxiomCheck
subset a free runner can finish — so it is not merged unilaterally. The patch
is preserved at `/home/xluxx/acer_rescue_20261208/acer_verifyyml.patch`.

## Remaining known gaps

1. ~~**Coq: 766 `.v` files, 0 `.vo`, no `coqc` and no `~/.opam` on this box.**
   Never compiled here. A third of the three-prover parity claim is
   unverified. Needs a toolchain install first; duration unmeasured.~~
   **CLOSED 2026-12-09.** Built on the Acer, which already had the toolchain
   TOOLCHAIN.md documents (Rocq 9.1.0 + mathcomp 2.5.0) -- no install was
   needed and none was done. **684 of 684 `_CoqProject` entries compile, 0
   errors, 1.6 min**; `PF_Real/` rebuilds from scratch in 20.4 s with **27
   `Print Assumptions` all reading "Closed under the global context" and zero
   `Axioms:` lines**. Note what it does and does not buy: 77.7% of `PF/`'s
   9,866 proofs are `exact I.`, and type-checking a proof of `True` is not
   mathematical content. See `codex/COQ_LAYER_COMPILED_2026-12-09.md`.
2. **8,296 panel modules** outside the closure (~48,000 theorems by sample
   extrapolation). Documented as gating nothing; auditing them is not
   proportionate, and the axiom bound above covers them by construction.
3. **Prose-to-theorem agreement** across the book remains unmeasured — the
   claim-strength check, not yet built. The per-chapter gate proves cited
   names resolve, compile and are not hollow; it does not prove the sentence
   around a citation describes the theorem correctly.
